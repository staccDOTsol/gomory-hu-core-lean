/-
  GomoryHuCore.lean
  Standalone zero-import Lean 4.37.1 formalization of weighted edge-cut
  algebra (symmetric difference, complement invariance, triangle inequality),
  submodularity, posimodularity, minimum-cut uncrossing, and Gomory–Hu
  tree existence for finite graphs with natural-number edge weights.
  The binary basis characterization, root construction and its executable
  implementation work with arbitrary weights satisfying WeightOrder.
  The end-to-end builder uses symmetric submodular costs, including
  nonnegative graph weights. Its finite oracle enumerates all shores.
  Based on arXiv:2612.45294v1 (Matt DeVos, Danielle Rogers, and Alexandra Wesolek,
  "A note on Gomory-Hu trees", December 28, 2026).

  No imports. All proofs use at most propext, Classical.choice and Quot.sound.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace GomoryHuCore

/-! ## Section 1: Weighted edge cuts and Boolean set operations -/

/-- Set operations on characteristic functions `α → Bool`. -/
def setInter {α : Type} (X Y : α → Bool) (v : α) : Bool := X v && Y v
def setUnion {α : Type} (X Y : α → Bool) (v : α) : Bool := X v || Y v
def setDiff  {α : Type} (X Y : α → Bool) (v : α) : Bool := X v && !Y v
def setSymm  {α : Type} (X Y : α → Bool) (v : α) : Bool := xor (X v) (Y v)
def setCompl {α : Type} (X : α → Bool)   (v : α) : Bool := !X v

/-- An undirected weighted edge with nonnegative integer weight `w : Nat`. -/
structure WEdge (α : Type) where
  u : α
  v : α
  w : Nat

/-- Indicator of whether edge `(u, v)` crosses the cut `delta(X)`. -/
def inCut {α : Type} (X : α → Bool) (u v : α) : Bool :=
  xor (X u) (X v)

/-- Contribution of a single weighted edge to `w(delta(X))`. -/
def edgeCutW {α : Type} (X : α → Bool) (e : WEdge α) : Nat :=
  if inCut X e.u e.v then e.w else 0

/-- Total cut weight `w(delta(X))` over an edge list `E`. -/
def cutWeight {α : Type} (E : List (WEdge α)) (X : α → Bool) : Nat :=
  E.foldl (fun acc e => acc + edgeCutW X e) 0

/-- Helper: unfolding `foldl` accumulator. -/
private theorem foldl_add_init {α : Type} (E : List (WEdge α)) (X : α → Bool) (init : Nat) :
    E.foldl (fun acc e => acc + edgeCutW X e) init = init + cutWeight E X := by
  induction E generalizing init with
  | nil =>
    unfold cutWeight; simp
  | cons e rest ih =>
    unfold cutWeight
    simp only [List.foldl_cons]
    rw [ih (init + edgeCutW X e), ih (0 + edgeCutW X e)]
    omega

private theorem cutWeight_cons {α : Type} (e : WEdge α) (E : List (WEdge α)) (X : α → Bool) :
    cutWeight (e :: E) X = edgeCutW X e + cutWeight E X := by
  unfold cutWeight
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_init E X (edgeCutW X e)

/-! ## Section 2: Cut homomorphism (`delta(X ⊕ Y) = delta(X) ⊕ delta(Y)` and `delta(V \ X) = delta(X)`) -/

/-- Exact cut-space homomorphism: `delta(X ⊕ Y) = delta(X) ⊕ delta(Y)`. -/
theorem inCut_symm {α : Type} (X Y : α → Bool) (u v : α) :
    inCut (setSymm X Y) u v = xor (inCut X u v) (inCut Y u v) := by
  unfold inCut setSymm
  cases X u <;> cases X v <;> cases Y u <;> cases Y v <;> rfl

/-- Exact complement invariance on every edge: `delta(V \ X) = delta(X)`. -/
theorem inCut_compl {α : Type} (X : α → Bool) (u v : α) :
    inCut (setCompl X) u v = inCut X u v := by
  unfold inCut setCompl
  cases X u <;> cases X v <;> rfl

/-- Exact complement invariance of total cut weight: `w(delta(V \ X)) = w(delta(X))`. -/
theorem cutWeight_compl {α : Type} (E : List (WEdge α)) (X : α → Bool) :
    cutWeight E (setCompl X) = cutWeight E X := by
  induction E with
  | nil => rfl
  | cons e rest ih =>
    rw [cutWeight_cons, cutWeight_cons, ih]
    unfold edgeCutW
    rw [inCut_compl]

/-! ## Section 3: Unconditional submodularity, posimodularity, and triangle inequality -/

/-- Single-edge submodularity (all `w : Nat`, all `X, Y`). -/
theorem edge_submodular {α : Type} (X Y : α → Bool) (e : WEdge α) :
    edgeCutW (setInter X Y) e + edgeCutW (setUnion X Y) e ≤
    edgeCutW X e + edgeCutW Y e := by
  unfold edgeCutW inCut setInter setUnion
  cases X e.u <;> cases X e.v <;> cases Y e.u <;> cases Y e.v <;> simp <;> omega

/-- Single-edge posimodularity (all `w : Nat`, all `X, Y`). -/
theorem edge_posimodular {α : Type} (X Y : α → Bool) (e : WEdge α) :
    edgeCutW (setDiff X Y) e + edgeCutW (setDiff Y X) e ≤
    edgeCutW X e + edgeCutW Y e := by
  unfold edgeCutW inCut setDiff
  cases X e.u <;> cases X e.v <;> cases Y e.u <;> cases Y e.v <;> simp <;> omega

/-- Single-edge triangle inequality for symmetric difference. -/
theorem edge_symm_le {α : Type} (X Y : α → Bool) (e : WEdge α) :
    edgeCutW (setSymm X Y) e ≤ edgeCutW X e + edgeCutW Y e := by
  unfold edgeCutW inCut setSymm
  cases X e.u <;> cases X e.v <;> cases Y e.u <;> cases Y e.v <;> simp <;> omega

/-- Unconditional submodularity of weighted graph cuts (equation `submodular` of arXiv:2612.45294v1):
    `w(X ∩ Y) + w(X ∪ Y) <= w(X) + w(Y)` for ALL nonnegative weighted graphs `E`. -/
theorem cutWeight_submodular {α : Type} (E : List (WEdge α)) (X Y : α → Bool) :
    cutWeight E (setInter X Y) + cutWeight E (setUnion X Y) ≤
    cutWeight E X + cutWeight E Y := by
  induction E with
  | nil => simp [cutWeight]
  | cons e rest ih =>
    rw [cutWeight_cons, cutWeight_cons, cutWeight_cons, cutWeight_cons]
    have he := edge_submodular X Y e
    omega

/-- Unconditional posimodularity of weighted graph cuts:
    `w(X \ Y) + w(Y \ X) <= w(X) + w(Y)` for ALL nonnegative weighted graphs `E`. -/
theorem cutWeight_posimodular {α : Type} (E : List (WEdge α)) (X Y : α → Bool) :
    cutWeight E (setDiff X Y) + cutWeight E (setDiff Y X) ≤
    cutWeight E X + cutWeight E Y := by
  induction E with
  | nil => simp [cutWeight]
  | cons e rest ih =>
    rw [cutWeight_cons, cutWeight_cons, cutWeight_cons, cutWeight_cons]
    have he := edge_posimodular X Y e
    omega

/-- Unconditional cut-weight triangle inequality: `w(X ⊕ Y) <= w(X) + w(Y)`. -/
theorem cutWeight_symm_le {α : Type} (E : List (WEdge α)) (X Y : α → Bool) :
    cutWeight E (setSymm X Y) ≤ cutWeight E X + cutWeight E Y := by
  induction E with
  | nil => simp [cutWeight]
  | cons e rest ih =>
    rw [cutWeight_cons, cutWeight_cons, cutWeight_cons]
    have he := edge_symm_le X Y e
    omega

/-! ## Section 4: Gomory-Hu minimum-cut uncrossing theorem -/

/-- A cut `X` separates `s` and `t` if `X s = true` and `X t = false`. -/
def separates {α : Type} (X : α → Bool) (s t : α) : Prop :=
  X s = true ∧ X t = false

/-- If both `X` and `Y` separate `s` and `t`, then BOTH `X ∩ Y` and `X ∪ Y` separate `s` and `t`. -/
theorem inter_union_separate {α : Type} (X Y : α → Bool) (s t : α)
    (hX : separates X s t) (hY : separates Y s t) :
    separates (setInter X Y) s t ∧ separates (setUnion X Y) s t := by
  obtain ⟨hXs, hXt⟩ := hX
  obtain ⟨hYs, hYt⟩ := hY
  unfold separates setInter setUnion
  simp [hXs, hXt, hYs, hYt]

/-- Gomory-Hu uncrossing equality: if `X` and `Y` are both minimum-weight `(s, t)`-cuts,
    then BOTH `X ∩ Y` and `X ∪ Y` are also minimum-weight `(s, t)`-cuts! -/
theorem min_cut_uncross_eq {α : Type} (E : List (WEdge α)) (X Y : α → Bool) (s t : α) (m : Nat)
    (hX_sep : separates X s t) (hY_sep : separates Y s t)
    (hX_min : cutWeight E X = m) (hY_min : cutWeight E Y = m)
    (hmin : ∀ Z : α → Bool, separates Z s t → m ≤ cutWeight E Z) :
    cutWeight E (setInter X Y) = m ∧ cutWeight E (setUnion X Y) = m := by
  have ⟨hI_sep, hU_sep⟩ := inter_union_separate X Y s t hX_sep hY_sep
  have hI_ge : m ≤ cutWeight E (setInter X Y) := hmin _ hI_sep
  have hU_ge : m ≤ cutWeight E (setUnion X Y) := hmin _ hU_sep
  have hsub := cutWeight_submodular E X Y
  omega

/-! ## Section 5: Zero-axiom witness on a weighted four-vertex graph -/

/-- A 4-vertex weighted graph (`0-1: 3`, `1-2: 2`, `2-3: 3`, `3-0: 2`, `0-2: 1`). -/
def exEdges : List (WEdge Nat) :=
  [⟨0, 1, 3⟩, ⟨1, 2, 2⟩, ⟨2, 3, 3⟩, ⟨3, 0, 2⟩, ⟨0, 2, 1⟩]

/-- Zero-axiom check of cut weights of the 3 uncrossed cuts `{0}`, `{3}`, `{0, 1}` on `exEdges`. -/
theorem example_uncrossed_cut_weights :
    cutWeight exEdges (fun v => v == 0) = 6 ∧
    cutWeight exEdges (fun v => v == 3) = 5 ∧
    cutWeight exEdges (fun v => v == 0 || v == 1) = 5 := by
  decide

/-! ## Section 6: Minimum cuts for different terminal pairs -/

/-- Unoriented minimum cut. Either side may contain the first terminal. -/
def Optimal {α : Type} (E : List (WEdge α)) (X : α → Bool) (s t : α) : Prop :=
  X s ≠ X t ∧ ∀ Y : α → Bool, Y s ≠ Y t → cutWeight E X ≤ cutWeight E Y

private theorem Optimal.compl {α : Type} {E : List (WEdge α)} {X : α → Bool} {s t : α}
    (h : Optimal E X s t) : Optimal E (setCompl X) s t := by
  refine ⟨by simpa [setCompl] using h.1, fun Y hy => ?_⟩
  rw [cutWeight_compl]
  exact h.2 Y hy

/-- The cut is minimum for at least one pair of terminals. -/
private def Certified {α : Type} (E : List (WEdge α)) (X : α → Bool) : Prop :=
  ∃ s t, Optimal E X s t

/-- Two bipartitions do not cross when one of the four corners is empty. -/
def Nested {α : Type} (X Y : α → Bool) : Prop :=
  ∃ b c : Bool, ∀ v, X v = b → Y v ≠ c

/-- Every two cuts in the list have an empty corner. -/
def Compatible {α : Type} (L : List (α → Bool)) : Prop :=
  ∀ X ∈ L, ∀ Y ∈ L, Nested X Y

private theorem Nested.swap {α : Type} {X Y : α → Bool} (h : Nested X Y) : Nested Y X := by
  obtain ⟨b, c, h⟩ := h
  exact ⟨c, b, fun v hv hx => h v hx hv⟩

/-- If X and Y cross, the sides of W witnessing nesting with X and Y must
    coincide. Both cuts, hence their intersection, are constant on that side. -/
private theorem uncross_inter {α : Type} {W X Y : α → Bool}
    (h : ¬ Nested X Y) (hX : Nested W X) (hY : Nested W Y) :
    Nested W (setInter X Y) := by
  obtain ⟨b, i, hi⟩ := hX
  obtain ⟨c, j, hj⟩ := hY
  have hbc : b = c := by
    apply Classical.byContradiction
    intro hne
    refine h ⟨i, j, fun v hv => hj v ?_⟩
    rw [Bool.eq_not_of_ne (show W v ≠ b from fun hw => hi v hw hv), Bool.not_eq]
    exact hne
  subst c
  refine ⟨b, !(!i && !j), fun v hv => Bool.not_eq_not.mpr ?_⟩
  unfold setInter
  rw [Bool.eq_not_of_ne (hi v hv), Bool.eq_not_of_ne (hj v hv)]

/-- Choose a side for a minimum cut without changing its nested partners. -/
private theorem uncross_orient {α : Type} {E : List (WEdge α)} {X : α → Bool}
    {s t : α} (hX : Optimal E X s t) (u v : α) (huv : X u = X v) (b : Bool) :
    ∃ U : α → Bool, U u = b ∧ U v = b ∧ Optimal E U s t ∧
      ∀ W, Nested W U ↔ Nested W X := by
  by_cases hu : X u = b
  · exact ⟨X, hu, huv.symm.trans hu, hX, fun _ => Iff.rfl⟩
  · refine ⟨setCompl X, Bool.not_eq.mpr hu, Bool.not_eq.mpr (huv ▸ hu), hX.compl, ?_⟩
    intro W
    constructor
    · rintro ⟨i, j, hj⟩
      exact ⟨i, !j, fun w hw he => hj w hw (Bool.not_eq_eq_eq_not.mpr he)⟩
    · rintro ⟨i, j, hj⟩
      refine ⟨i, !j, fun w hw => ?_⟩
      simpa [setCompl] using hj w hw

/-- A single mixed-terminal uncrossing. Orient U to contain s,t and V to
    exclude the outside terminal of U. The union still separates U's pair. -/
private theorem uncross_step {α : Type} {E : List (WEdge α)} {X Y : α → Bool}
    {s t : α} (hX : Certified E X) (hs : X s = X t) (hY : Optimal E Y s t) :
    ∃ Z : α → Bool, Optimal E Z s t ∧ Nested X Z ∧
      ∀ W, Nested W X → Nested W Y → Nested W Z := by
  by_cases h : Nested X Y
  · exact ⟨Y, hY, h, fun _ _ hW => hW⟩
  obtain ⟨a, b, hab⟩ := hX
  obtain ⟨U, us, ut, hu, nu⟩ := uncross_orient hab s t hs true
  have pair : ∃ p q, U p = true ∧ U q = false ∧ Optimal E U p q := by
    have hne := hu.1
    cases ha : U a
    · exact ⟨b, a, by simpa [ha] using hne, ha,
        hu.1.symm, fun D hd => hu.2 D hd.symm⟩
    · exact ⟨a, b, ha, by simpa [ha] using hne, hu⟩
  obtain ⟨p, q, up, uq, hpq⟩ := pair
  obtain ⟨V, vq, _, hv, nv⟩ := uncross_orient hY q q rfl false
  have hcross : ¬ Nested U V := fun hn => h ((nu Y).mp ((nv U).mp hn).swap).swap
  have hunion := hpq.2 (setUnion U V) (by simp [setUnion, up, uq, vq])
  have hsub := cutWeight_submodular E U V
  refine ⟨setInter U V, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [setInter, us, ut] using hv.1
  · intro D hd
    have := hv.2 D hd
    omega
  · apply Nested.swap
    apply (nu _).mp
    exact ⟨true, false, fun v hv => by simp [setInter] at hv; simp [hv.1]⟩
  · exact fun W wx wy => uncross_inter hcross ((nu W).mpr wx) ((nv W).mpr wy)

/-- Process the old cuts from right to left, keeping all earlier constraints. -/
private theorem uncross_family {α : Type} (E : List (WEdge α)) (L : List (α → Bool))
    (s t : α) (Y : α → Bool) (hL : Compatible L) (hmin : ∀ X ∈ L, Certified E X)
    (hagree : ∀ X ∈ L, X s = X t) (hY : Optimal E Y s t) :
    ∃ Z : α → Bool, Optimal E Z s t ∧ Compatible (Z :: L) := by
  suffices ∃ Z : α → Bool, Optimal E Z s t ∧ ∀ W ∈ L, Nested W Z by
    obtain ⟨Z, hz, hn⟩ := this
    refine ⟨Z, hz, ?_⟩
    intro U hu V hv
    rcases List.mem_cons.mp hu with rfl | huL <;> rcases List.mem_cons.mp hv with rfl | hvL
    · exact ⟨true, false, fun _ h => by simp [h]⟩
    · exact (hn V hvL).swap
    · exact hn U huL
    · exact hL U huL V hvL
  induction L with
  | nil => exact ⟨Y, hY, by simp⟩
  | cons X L ih =>
    have mem : ∀ W ∈ L, W ∈ X :: L := fun _ hw => List.mem_cons_of_mem X hw
    obtain ⟨D, hd, hn⟩ := ih
      (fun U hu V hv => hL U (mem U hu) V (mem V hv))
      (fun U hu => hmin U (mem U hu)) (fun U hu => hagree U (mem U hu))
    obtain ⟨Z, hz, hxz, keep⟩ := uncross_step (hmin X (.head L)) (hagree X (.head L)) hd
    refine ⟨Z, hz, ?_⟩
    intro W hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hxz
    · exact keep W (hL W (mem W hw) X (.head L)) (hn W hw)

/-! ## Section 7: Connecting the blocks of a compatible family -/

/-- Two vertices still in the same block of the partition induced by the cuts. -/
def Together {α : Type} (L : List (α → Bool)) (u v : α) : Prop :=
  ∀ X ∈ L, X u = X v

/-- The two blocks differ on exactly the cut X. -/
def Link {α : Type} (L : List (α → Bool)) (X : α → Bool) (u v : α) : Prop :=
  X u ≠ X v ∧ ∀ Y ∈ L, Y ≠ X → Y u = Y v

/-- Each cut labels a link, and the graph of blocks is connected. -/
private def Linked {α : Type} (L : List (α → Bool)) : Prop :=
  (∀ X ∈ L, ∃ u v, Link L X u v) ∧
  ∀ C : α → Bool, (∀ u v, Together L u v → C u = C v) →
    (∀ X ∈ L, ∀ u v, Link L X u v → C u = C v) → ∀ u v, C u = C v

private theorem bool_pair {a b : Bool} (h : a ≠ b) (c : Bool) : a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Two pairs split by Z must be on the same side of any compatible cut
    that keeps each pair together. Otherwise all four corners occur. -/
private theorem nested_same_side {α : Type} {Z Y : α → Bool} {x y s t : α}
    (hn : Nested Z Y) (hxy : Y x = Y y) (hst : Y s = Y t)
    (hz : Z s ≠ Z t) (h : Z x ≠ Z y) : Y x = Y s := by
  obtain ⟨b, c, hc⟩ := hn
  have avoids (u v : α) (hZ : Z u ≠ Z v) (hY : Y u = Y v) : Y u ≠ c := by
    rcases bool_pair hZ b with hu | hv
    · exact hc u hu
    · exact fun h' => hc v hv (hY.symm.trans h')
  exact Classical.byContradiction fun h' =>
    (bool_pair h' c).elim (avoids x y h hxy) (avoids s t hz hst)

/-- Each old link survives refinement, possibly with a different representative
    in one of its old blocks. -/
private theorem lift_link {α : Type} {L : List (α → Bool)} {Z X : α → Bool} {s t x y : α}
    (hc : Compatible (Z :: L)) (hst : Together L s t) (hz : Z s ≠ Z t)
    (hx : X ∈ L) (hxy : Link L X x y) :
    ∃ u v, Together L x u ∧ Together L y v ∧ Link (Z :: L) X u v := by
  suffices ∃ u v, Together L x u ∧ Together L y v ∧ Z u = Z v by
    obtain ⟨u, v, hu, hv, he⟩ := this
    refine ⟨u, v, hu, hv, ?_, ?_⟩
    · rw [← hu X hx, ← hv X hx]
      exact hxy.1
    · intro Y hY hne
      rcases List.mem_cons.mp hY with rfl | hy
      · exact he
      · exact (hu Y hy).symm.trans ((hxy.2 Y hy hne).trans (hv Y hy))
  have refl : ∀ a, Together L a a := fun _ _ _ => rfl
  by_cases he : Z x = Z y
  · exact ⟨x, y, refl x, refl y, he⟩
  have common : ∀ Y ∈ L, Y ≠ X → Y x = Y s := fun Y hY hne =>
    nested_same_side (hc Z (by simp) Y (by simp [hY])) (hxy.2 Y hY hne) (hst Y hY) hz he
  have pick (b : α) : ∃ r, Together L s r ∧ Z r = Z b := by
    by_cases hb : Z s = Z b
    · exact ⟨s, refl s, hb⟩
    · exact ⟨t, hst, (bool_pair hz (Z b)).resolve_left hb⟩
  by_cases hs : X x = X s
  · obtain ⟨u, hu, heq⟩ := pick y
    refine ⟨u, y, ?_, refl y, heq⟩
    intro Y hY
    apply Eq.trans _ (hu Y hY)
    by_cases h : Y = X
    · exact h ▸ hs
    · exact common Y hY h
  · obtain ⟨v, hv, heq⟩ := pick x
    refine ⟨x, v, refl x, ?_, heq.symm⟩
    intro Y hY
    apply Eq.trans _ (hv Y hY)
    by_cases h : Y = X
    · subst Y
      exact (bool_pair hxy.1 (X s)).resolve_left hs
    · exact (hxy.2 Y hY h).symm.trans (common Y hY h)

/-- Splitting a block adds a link inside it and preserves connectivity. -/
private theorem linked_cons {α : Type} (L : List (α → Bool)) (Z : α → Bool) (s t : α)
    (hL : Linked L) (hc : Compatible (Z :: L)) (hst : Together L s t)
    (hz : Z s ≠ Z t) : Linked (Z :: L) := by
  have split (x y : α) (ht : Together L x y) (he : Z x ≠ Z y) : Link (Z :: L) Z x y :=
    ⟨he, fun Y hY hne => ht Y ((List.mem_cons.mp hY).resolve_left hne)⟩
  constructor
  · intro X hX
    rcases List.mem_cons.mp hX with rfl | hx
    · exact ⟨s, t, split s t hst hz⟩
    · obtain ⟨x, y, hxy⟩ := hL.1 X hx
      obtain ⟨u, v, _, _, huv⟩ := lift_link hc hst hz hx hxy
      exact ⟨u, v, huv⟩
  · intro C hblock hlink
    have old (x y : α) (ht : Together L x y) : C x = C y := by
      by_cases he : Z x = Z y
      · apply hblock
        intro Y hY
        rcases List.mem_cons.mp hY with rfl | hy
        · exact he
        · exact ht Y hy
      · exact hlink Z (by simp) x y (split x y ht he)
    apply hL.2 C old
    intro X hX x y hxy
    obtain ⟨u, v, hu, hv, huv⟩ := lift_link hc hst hz hX hxy
    rw [old x u hu, old y v hv]
    exact hlink X (by simp [hX]) u v huv

/-! ## Section 8: Greedy refinement with optimal witnesses for every split pair -/

/-- Every pair already separated has an optimal witness in the family. -/
private structure Family {α : Type} (E : List (WEdge α)) (L : List (α → Bool)) : Prop where
  compatible : Compatible L
  certified : ∀ X ∈ L, Certified E X
  linked : Linked L
  covers : ∀ s t, ¬ Together L s t → ∃ X ∈ L, Optimal E X s t

/-- Minimize a natural-valued objective on a nonempty domain by descent. -/
private theorem least_value {β : Type} (f : β → Nat) (P : β → Prop) (x : β) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → f y ≤ f z := by
  by_cases h : ∃ z, P z ∧ f z < f x
  · obtain ⟨z, hz, hlt⟩ := h
    exact least_value f P z hz
  · exact ⟨x, hx, fun z hz => Nat.le_of_not_gt fun hlt => h ⟨z, hz, hlt⟩⟩
termination_by f x

/-- Minimize across *all* unresolved pairs before uncrossing. The new cut
    then witnesses optimality for every pair it separates for the first time. -/
private theorem refine_family {α : Type} {E : List (WEdge α)} {L : List (α → Bool)}
    (h : Family E L) (u v : α) (huv : Together L u v) (hne : u ≠ v) :
    ∃ Z : α → Bool, Family E (Z :: L) ∧ ∃ s t, Together L s t ∧ Z s ≠ Z t := by
  classical
  let splits := fun X : α → Bool => ∃ s t, Together L s t ∧ X s ≠ X t
  have start : splits (fun w => decide (u = w)) := ⟨u, v, huv, by simp [hne]⟩
  obtain ⟨Y, ⟨s, t, hst, hy⟩, hleast⟩ := least_value (cutWeight E) splits _ start
  have opt : Optimal E Y s t := ⟨hy, fun D hd => hleast D ⟨s, t, hst, hd⟩⟩
  obtain ⟨Z, hz, hc⟩ := uncross_family E L s t Y h.compatible h.certified hst opt
  refine ⟨Z, ⟨hc, ?_, linked_cons L Z s t h.linked hc hst hz.1, ?_⟩, s, t, hst, hz.1⟩
  · intro X hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, t, hz⟩
    · exact h.certified X hx
  · intro a b hab
    by_cases old : Together L a b
    · refine ⟨Z, .head L, ?_, fun D hd => Nat.le_trans (hz.2 Y hy) (hleast D ⟨a, b, old, hd⟩)⟩
      intro heq
      apply hab
      intro X hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact heq
      · exact old X hx
    · obtain ⟨X, hx, ho⟩ := h.covers a b old
      exact ⟨X, List.mem_cons_of_mem Z hx, ho⟩

/-- A list of pending pairs supplies the decreasing measure. It need only
    contain the distinct pairs that are still together. -/
private theorem finish_family {α : Type} {E : List (WEdge α)} {L : List (α → Bool)}
    (h : Family E L) (P : List (α × α))
    (pending : ∀ s t, Together L s t → s ≠ t → (s, t) ∈ P) :
    ∃ M : List (α → Bool), Family E M ∧ ∀ s t, Together M s t → s = t := by
  by_cases done : ∀ u v, Together L u v → u = v
  · exact ⟨L, h, done⟩
  simp only [Classical.not_forall] at done
  obtain ⟨u, v, huv, ne⟩ := done
  obtain ⟨Z, hZ, s, t, hst, hz⟩ := refine_family h u v huv ne
  refine finish_family hZ (P.filter fun p => Z p.1 == Z p.2) ?_
  intro a b hab hne
  exact List.mem_filter.mpr ⟨pending a b (fun X hx => hab X (List.mem_cons_of_mem Z hx)) hne,
    beq_iff_eq.mpr (hab Z (.head L))⟩
termination_by P.length
decreasing_by
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨(s, t), pending s t hst (fun h => hz (congrArg Z h)), fun eq => hz (beq_iff_eq.mp eq)⟩

/-! ## Section 9: Trees and fundamental cuts -/

/-- An undirected edge, allowing either order of its endpoints. -/
def SameEdge {α : Type} (a b u v : α) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

/-- Remove both orientations of a single edge. -/
def DeleteEdge {α : Type} (A : α → α → Prop) (a b u v : α) : Prop :=
  A u v ∧ ¬ SameEdge a b u v

/-- Reachability by a finite walk, including the length-zero walk. -/
inductive Reach {α : Type} (A : α → α → Prop) (s : α) : α → Prop
  | refl : Reach A s s
  | step {u v : α} : Reach A s u → A u v → Reach A s v

/-- A disconnected graph would have a nonconstant reachability cut with no crossing edge. -/
private theorem reach_of_connected {α : Type} (A : α → α → Prop)
    (hSymm : ∀ u v, A u v → A v u)
    (hConn : ∀ X : α → Bool, ∀ s t, X s ≠ X t → ∃ u v, A u v ∧ X u ≠ X v)
    (s t : α) : Reach A s t := by
  classical
  apply Classical.byContradiction
  intro h
  let C := fun v => decide (Reach A s v)
  have hst : C s ≠ C t := by simp [C, Reach.refl, h]
  obtain ⟨u, v, huv, hne⟩ := hConn C s t hst
  have heq : Reach A s u ↔ Reach A s v :=
    ⟨fun p => p.step huv, fun p => p.step (hSymm _ _ huv)⟩
  exact hne (by simp [C, heq])

/-- Deleting the unique crossing edge leaves precisely its first endpoint's side
    reachable from that endpoint. -/
private theorem component_of_unique {α : Type} (A : α → α → Prop)
    (connected : ∀ u v, Reach A u v)
    (a b : α) (X : α → Bool) (hab : X a ≠ X b)
    (honly : ∀ u v, A u v → X u ≠ X v → SameEdge a b u v) :
    ∀ v, Reach (DeleteEdge A a b) a v ↔ X v = X a := by
  have stays (u v : α) (h : DeleteEdge A a b u v) : X u = X v :=
    Classical.byContradiction fun hne => h.2 (honly u v h.1 hne)
  intro v
  constructor
  · intro p
    induction p with
    | refl => rfl
    | step _ h ih => exact (stays _ _ h).symm.trans ih
  · -- Each return across the deleted edge starts a fresh walk from a.
    induction connected a v with
    | refl => exact fun _ => .refl
    | @step u v _ h ih =>
      intro hv
      by_cases he : SameEdge a b u v
      · rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact False.elim (hab hv.symm)
        · exact .refl
      · have h' : DeleteEdge A a b u v := ⟨h, he⟩
        exact (ih ((stays u v h').trans hv)).step h'

/-- An undirected simple graph, connected and with every edge a bridge. -/
structure Tree (α : Type) where
  adj : α → α → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u
  connected : ∀ u v, Reach adj u v
  bridge : ∀ a b, adj a b → ¬ Reach (DeleteEdge adj a b) a b

/-- The fundamental side at a is its component after deleting the edge ab. -/
noncomputable def Tree.side {α : Type} (T : Tree α) (a b v : α) : Bool := by
  classical
  exact decide (Reach (DeleteEdge T.adj a b) a v)

private theorem Link.flip {α : Type} {L : List (α → Bool)} {X : α → Bool} {a b : α}
    (h : Link L X a b) : Link L X b a :=
  ⟨h.1.symm, fun Y hy ne => (h.2 Y hy ne).symm⟩

/-- Once all blocks are singletons, a cut labels only one undirected edge. -/
private theorem link_unique {α : Type} {L : List (α → Bool)} (hc : Compatible L)
    (sep : ∀ s t, Together L s t → s = t) {X : α → Bool} (hx : X ∈ L)
    {a b u v : α} (hab : Link L X a b) (huv : Link L X u v) : SameEdge a b u v := by
  have same {p q r s : α} (hp : Link L X p q) (hr : Link L X r s)
      (he : X p = X r) : p = r := by
    apply sep
    intro Y hy
    by_cases h : Y = X
    · exact h ▸ he
    · exact nested_same_side (hc X hx Y hy) (hp.2 Y hy h) (hr.2 Y hy h) hr.1 hp.1
  have both {p q : α} (hp : Link L X p q) (he : X p = X u) : u = p ∧ v = q := by
    refine ⟨same huv hp he.symm, same huv.flip hp.flip ?_⟩
    rw [Bool.eq_not_of_ne huv.1.symm, Bool.eq_not_of_ne hp.1.symm, he]
  exact (bool_pair hab.1 (X u)).imp (both hab) (both hab.flip)

/-- Joining vertices separated by exactly one family cut builds a tree.
    Deleting such an edge recovers the two sides of that cut. -/
private theorem build_link_tree {α : Type} {L : List (α → Bool)}
    (hc : Compatible L) (hl : Linked L) (sep : ∀ s t, Together L s t → s = t) :
    ∃ T : Tree α, (∀ u v, T.adj u v ↔ ∃ X ∈ L, Link L X u v) ∧
      (∀ X ∈ L, ∀ a b, Link L X a b → ∀ v, T.side a b v = true ↔ X v = X a) := by
  let A := fun u v => ∃ X ∈ L, Link L X u v
  have symm : ∀ u v, A u v → A v u := by
    rintro u v ⟨X, hx, he⟩
    exact ⟨X, hx, he.flip⟩
  have conn : ∀ C : α → Bool, ∀ s t, C s ≠ C t → ∃ u v, A u v ∧ C u ≠ C v := by
    intro C s t hst
    apply Classical.byContradiction
    intro no
    apply hst
    apply hl.2 C (fun u v huv => congrArg C (sep u v huv))
    intro X hx u v he
    exact Classical.byContradiction fun ne => no ⟨u, v, ⟨X, hx, he⟩, ne⟩
  have connected := reach_of_connected A symm conn
  have component {X : α → Bool} (hx : X ∈ L) {a b : α} (he : Link L X a b) :
      ∀ v, Reach (DeleteEdge A a b) a v ↔ X v = X a := by
    apply component_of_unique A connected a b X he.1
    rintro u v ⟨Y, hy, huv⟩ hne
    have eq : X = Y := Classical.byContradiction fun ne => hne (huv.2 X hx ne)
    subst Y
    exact link_unique hc sep hx he huv
  let T : Tree α := {
    adj := A
    symm := symm
    loopless := by rintro u ⟨_, _, he⟩; exact he.1 rfl
    connected := connected
    bridge := by
      rintro a b ⟨X, hx, he⟩ p
      exact he.1 ((component hx he b).mp p).symm
  }
  refine ⟨T, fun _ _ => Iff.rfl, ?_⟩
  intro X hx a b he v
  classical
  unfold Tree.side
  rw [decide_eq_true_eq]
  exact component hx he v

/-- Interpret the completed family as a graph on the original vertices. -/
private theorem realize_family {α : Type} {E : List (WEdge α)} {L : List (α → Bool)}
    (h : Family E L) (sep : ∀ s t, Together L s t → s = t) :
    ∃ T : Tree α, (∀ a b, T.adj a b → Optimal E (T.side a b) a b) ∧
      ∀ s t, s ≠ t → ∃ a b, T.adj a b ∧ Optimal E (T.side a b) s t := by
  obtain ⟨T, adj, component⟩ := build_link_tree h.compatible h.linked sep
  -- The component is the chosen side or its complement, with the same weight.
  have transfer {X : α → Bool} (hx : X ∈ L) {a b : α} (he : Link L X a b)
      {s t : α} (ho : Optimal E X s t) : Optimal E (T.side a b) s t := by
    have side := component X hx a b he
    cases ha : X a
    · have eq : T.side a b = setCompl X := by
        funext v
        exact Bool.eq_iff_iff.mpr (by simp [side, ha, setCompl])
      rw [eq]
      exact ho.compl
    · have eq : T.side a b = X := by
        funext v
        exact Bool.eq_iff_iff.mpr (by simp [side, ha])
      rw [eq]
      exact ho
  refine ⟨T, ?_, ?_⟩
  · intro a b hab
    obtain ⟨X, hx, he⟩ := (adj a b).mp hab
    obtain ⟨Y, hy, ho⟩ := h.covers a b (fun ht => he.1 (ht X hx))
    have eq : Y = X := Classical.byContradiction fun ne => ho.1 (he.2 Y hy ne)
    subst Y
    exact transfer hx he ho
  · intro s t hne
    obtain ⟨X, hx, ho⟩ := h.covers s t (fun ht => hne (sep s t ht))
    obtain ⟨a, b, he⟩ := h.linked.1 X hx
    exact ⟨a, b, (adj a b).mpr ⟨X, hx, he⟩, transfer hx he ho⟩

/-- Gomory–Hu existence for a finite vertex type and arbitrary natural edge
    weights. Every tree edge induces a minimum cut for its endpoints, and for
    every distinct pair some fundamental cut is minimum for that pair.
    The vertex list may contain duplicates. No connectivity assumption on E. -/
theorem gomory_hu {α : Type} (E : List (WEdge α)) (V : List α) (finite : ∀ v, v ∈ V) :
    ∃ T : Tree α, (∀ a b, T.adj a b → Optimal E (T.side a b) a b) ∧
      ∀ s t, s ≠ t → ∃ a b, T.adj a b ∧ Optimal E (T.side a b) s t := by
  have empty : Family E [] := by
    refine ⟨by simp [Compatible], by simp, ⟨by simp, ?_⟩, ?_⟩
    · exact fun _ h _ u v => h u v (by simp [Together])
    · exact fun s t h => False.elim (h (by simp [Together]))
  let pairs := V.flatMap fun u => V.map fun v => (u, v)
  have allPairs (s t : α) : (s, t) ∈ pairs :=
    List.mem_flatMap.mpr ⟨s, finite s, List.mem_map.mpr ⟨t, finite t, rfl⟩⟩
  obtain ⟨L, h, sep⟩ := finish_family empty pairs (fun s t _ _ => allPairs s t)
  exact realize_family h sep

/-! ## Binary cut bases

A coefficient is a single bit per listed shore. Evaluate a combination
on a pair of vertices by XOR of the corresponding cut indicators.
Both orientations give the same vector. -/

section
variable {α : Type}

/-- The value at uv of the binary sum of the cuts selected by f. -/
def cutSum (L : List (α → Bool)) (f : (α → Bool) → Bool) (u v : α) : Bool :=
  L.foldr (fun X b => xor (f X && inCut X u v) b) false

/-- A representation of the bipartition D, checked on every pair. -/
def Represents (L : List (α → Bool)) (f : (α → Bool) → Bool) (D : α → Bool) : Prop :=
  ∀ u v, cutSum L f u v = inCut D u v

/-- Only the empty selection has zero sum. -/
def Independent (L : List (α → Bool)) : Prop :=
  L.Nodup ∧ ∀ f, (∀ u v, cutSum L f u v = false) → ∀ X ∈ L, f X = false

/-- Independence and spanning in the binary space of bipartitions. -/
def CutBasis (L : List (α → Bool)) : Prop :=
  Independent L ∧ ∀ D, ∃ f, Represents L f D

variable {L M : List (α → Bool)} {X D : α → Bool}

private theorem cutSum_cons (f : (α → Bool) → Bool) (u v : α) :
    cutSum (X :: L) f u v = xor (f X && inCut X u v) (cutSum L f u v) := rfl

private theorem cutSum_perm (p : L.Perm M) (f : (α → Bool) → Bool) (u v : α) :
    cutSum L f u v = cutSum M f u v := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [cutSum_cons, cutSum_cons, ih]
  | swap => simp only [cutSum_cons, ← Bool.xor_assoc]; rw [Bool.xor_comm (_ && _) (_ && _)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem cutSum_congr {f g : (α → Bool) → Bool}
    (he : ∀ Y ∈ L, f Y = g Y) (u v : α) : cutSum L f u v = cutSum L g u v := by
  induction L with
  | nil => rfl
  | cons Y L ih =>
    rw [cutSum_cons, cutSum_cons, he Y (.head _), ih (fun Z hz => he Z (.tail Y hz))]

private theorem cutSum_add (f g : (α → Bool) → Bool) (u v : α) :
    cutSum L (setSymm f g) u v = xor (cutSum L f u v) (cutSum L g u v) := by
  induction L with
  | nil => rfl
  | cons Y L ih =>
    rw [cutSum_cons, cutSum_cons f, cutSum_cons g, ih]
    unfold setSymm
    cases f Y <;> cases g Y <;> cases inCut Y u v <;>
      cases cutSum L f u v <;> cases cutSum L g u v <;> rfl

private theorem cutSum_path (L : List (α → Bool)) (f : (α → Bool) → Bool) (u v w : α) :
    xor (cutSum L f u v) (cutSum L f v w) = cutSum L f u w := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    simp only [cutSum_cons, ← ih, inCut]
    cases f X <;> cases X u <;> cases X v <;> cases X w <;>
      cases cutSum L f u v <;> cases cutSum L f v w <;> rfl

private theorem cutSum_zero (f : (α → Bool) → Bool) {u v : α}
    (h : ∀ Y ∈ L, f Y = true → Y u = Y v) : cutSum L f u v = false := by
  induction L with
  | nil => rfl
  | cons Y L ih =>
    rw [cutSum_cons, ih (fun Z hz => h Z (.tail Y hz))]
    cases he : f Y
    · rfl
    · simp [inCut, h Y (.head _) he]

private theorem Represents.pick {f : (α → Bool) → Bool} (h : Represents L f D)
    {u v : α} (hne : D u ≠ D v) : ∃ X ∈ L, f X = true ∧ X u ≠ X v := by
  apply Classical.byContradiction
  intro no
  have z := cutSum_zero f (L := L) (u := u) (v := v) (fun Y hy hf =>
    Classical.byContradiction fun he => no ⟨Y, hy, hf, he⟩)
  rw [h] at z
  simp [inCut, hne] at z

theorem CutBasis.separates (h : CutBasis L)
    (s t : α) (hst : Together L s t) : s = t := by
  classical
  apply Classical.byContradiction
  intro ne
  obtain ⟨f, hf⟩ := h.2 (fun v => decide (v = s))
  obtain ⟨X, hx, _, hd⟩ := hf.pick (u := s) (v := t) (by simp [Ne.symm ne])
  exact hd (hst X hx)

private theorem CutBasis.perm (h : CutBasis L) (p : L.Perm M) : CutBasis M := by
  refine ⟨⟨p.nodup_iff.mp h.1.1, ?_⟩, ?_⟩
  · intro f hf X hx
    exact h.1.2 f (fun u v => (cutSum_perm p f u v).trans (hf u v)) X (p.mem_iff.mpr hx)
  · intro D
    obtain ⟨f, hf⟩ := h.2 D
    exact ⟨f, fun u v => (cutSum_perm p f u v).symm.trans (hf u v)⟩

theorem CutBasis.unique_coefficients (h : CutBasis L) {f g : (α → Bool) → Bool}
    (hf : Represents L f D) (hg : Represents L g D) : ∀ X ∈ L, f X = g X := by
  have zero (u v : α) : cutSum L (setSymm f g) u v = false := by
    rw [cutSum_add, hf, hg, Bool.xor_self]
  simpa [setSymm] using h.1.2 _ zero

end

/-! ## Binary incidence vectors on the actual graph edges -/

section
variable {α : Type}

/-- Edges may be traversed in either direction. -/
def ConnectedEdges (E : List (α × α)) : Prop :=
  ∀ s t, Reach (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) s t

/-- A binary representation tested only on the coordinates indexed by E. -/
def EdgeRepresents (E : List (α × α)) (L : List (α → Bool))
    (f : (α → Bool) → Bool) (D : α → Bool) : Prop :=
  ∀ e ∈ E, cutSum L f e.1 e.2 = inCut D e.1 e.2

/-- Every graph cut is the symmetric difference of a unique subcollection. -/
def EdgeBasis (E : List (α × α)) (L : List (α → Bool)) : Prop :=
  L.Nodup ∧ ∀ D, ∃ f, EdgeRepresents E L f D ∧
    ∀ g, EdgeRepresents E L g D → ∀ X ∈ L, f X = g X

/-- On a connected graph equality of incidence vectors propagates along walks. -/
theorem edgeRepresents_iff {E : List (α × α)} (conn : ConnectedEdges E)
    {L : List (α → Bool)} {f : (α → Bool) → Bool} {D : α → Bool} :
    EdgeRepresents E L f D ↔ Represents L f D := by
  constructor
  · intro h s t
    induction conn s t with
    | refl =>
      rw [cutSum_zero f (fun _ _ _ => rfl), inCut, Bool.xor_self]
    | @step u v _ edge ih =>
      have huv : cutSum L f u v = inCut D u v := by
        rcases edge with e | e
        · exact h (u, v) e
        · have symm : cutSum L f u v = cutSum L f v u := by
            have p := cutSum_path L f u v u
            rw [cutSum_zero f (u := u) (v := u) (fun _ _ _ => rfl)] at p
            simpa using p
          rw [symm, show cutSum L f v u = inCut D v u from h (v, u) e]
          exact Bool.xor_comm _ _
      rw [← cutSum_path L f s u v, ih, huv]
      simp [inCut]
  · exact fun h e _ => h e.1 e.2

/-- The all-pairs definition agrees with the paper's edge cut basis. -/
theorem edgeBasis_iff {E : List (α × α)} (conn : ConnectedEdges E)
    (L : List (α → Bool)) : EdgeBasis E L ↔ CutBasis L := by
  constructor
  · rintro ⟨nd, rep⟩
    refine ⟨⟨nd, ?_⟩, ?_⟩
    · intro f hf X hx
      obtain ⟨g, _, uniq⟩ := rep (fun _ => false)
      have z : EdgeRepresents E L (fun _ => false) (fun _ => false) :=
        fun _ _ => cutSum_zero _ (fun _ _ h => by contradiction)
      have h : EdgeRepresents E L f (fun _ => false) := fun e _ => hf e.1 e.2
      exact (uniq f h X hx).symm.trans (uniq _ z X hx)
    · intro D
      obtain ⟨f, hf, _⟩ := rep D
      exact ⟨f, (edgeRepresents_iff conn).mp hf⟩
  · intro h
    refine ⟨h.1.1, fun D => ?_⟩
    obtain ⟨f, hf⟩ := h.2 D
    exact ⟨f, (edgeRepresents_iff conn).mpr hf,
      fun _ hg => h.unique_coefficients hf ((edgeRepresents_iff conn).mp hg)⟩

end

/-! ## Binary basis exchange -/

section
variable {α : Type} {L M : List (α → Bool)} {X D : α → Bool}

private theorem cutSum_head (fresh : X ∉ L) (b : Bool) (f : (α → Bool) → Bool) :
    ∃ g, g X = b ∧ (∀ Y ∈ L, g Y = f Y) ∧
      ∀ u v, cutSum (X :: L) g u v = xor (b && inCut X u v) (cutSum L f u v) := by
  classical
  let g := fun Y => if Y = X then b else f Y
  have hx : g X = b := by simp [g]
  have he : ∀ Y ∈ L, g Y = f Y := by
    intro Y hy
    simp [g, show Y ≠ X from fun e => fresh (e ▸ hy)]
  exact ⟨g, hx, he, fun u v => by rw [cutSum_cons, hx, cutSum_congr he]⟩

private theorem independent_cons :
    Independent (X :: L) ↔ Independent L ∧ ¬ ∃ f, Represents L f X := by
  constructor
  · rintro ⟨nd, hi⟩
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    refine ⟨⟨nd, ?_⟩, ?_⟩
    · intro f hf Y hy
      obtain ⟨g, _, eq, hg⟩ := cutSum_head fresh false f
      rw [← eq Y hy]
      exact hi g (fun u v => by simp [hg, hf]) Y (.tail X hy)
    · rintro ⟨f, hf⟩
      obtain ⟨g, hx, _, hg⟩ := cutSum_head fresh true f
      have := hi g (fun u v => by simp [hg, hf u v]) X (.head _)
      simp [hx] at this
  · rintro ⟨⟨nd, hi⟩, out⟩
    have fresh : X ∉ L := by
      classical
      intro hx
      apply out
      refine ⟨fun Y => decide (Y = X), fun u v => ?_⟩
      rw [cutSum_perm (List.perm_cons_erase hx), cutSum_cons]
      have h0 : cutSum (L.erase X) (fun Y => decide (Y = X)) u v = false := by
        apply cutSum_zero
        intro Y hy eq
        have e : Y = X := of_decide_eq_true eq
        exact False.elim (nd.not_mem_erase (e ▸ hy))
      simp [h0]
    refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, ?_⟩
    intro f hf
    cases he : f X with
    | false =>
      have zero : ∀ u v, cutSum L f u v = false := fun u v => by
        simpa [cutSum_cons, he] using hf u v
      intro Y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact he
      · exact hi f zero Y hy
    | true =>
      apply False.elim
      apply out
      refine ⟨f, fun u v => ?_⟩
      have eq := hf u v
      simp [cutSum_cons, he] at eq
      exact eq.symm

/-- Replacing X by D preserves a basis whenever the coefficient of X
    in D is one. In binary arithmetic the same change undoes the pivot. -/
private theorem pivot_head (h : CutBasis (X :: L)) {q : (α → Bool) → Bool}
    (rel : ∀ u v, xor (inCut X u v) (cutSum L q u v) = inCut D u v) :
    CutBasis (D :: L) := by
  obtain ⟨hi, out⟩ := independent_cons.mp h.1
  have ind : Independent (D :: L) := by
    refine independent_cons.mpr ⟨hi, ?_⟩
    rintro ⟨f, hf⟩
    apply out
    refine ⟨setSymm f q, fun u v => ?_⟩
    rw [cutSum_add, hf, ← rel, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  refine ⟨ind, ?_⟩
  intro C
  obtain ⟨f, hf⟩ := h.2 C
  have fresh := (List.nodup_cons.mp ind.1).1
  cases he : f X with
  | false =>
    obtain ⟨g, _, _, hg⟩ := cutSum_head fresh false f
    exact ⟨g, fun u v => by rw [hg, ← hf, cutSum_cons, he]; rfl⟩
  | true =>
    obtain ⟨g, _, _, hg⟩ := cutSum_head fresh true (setSymm q f)
    refine ⟨g, fun u v => ?_⟩
    rw [hg, cutSum_add, ← rel, ← hf, cutSum_cons, he, Bool.true_and, Bool.true_and,
      Bool.xor_assoc, ← Bool.xor_assoc (cutSum L q u v), Bool.xor_self, Bool.false_xor]

private theorem pivot {f : (α → Bool) → Bool} (h : CutBasis L)
    (rep : Represents L f D) (p : L.Perm (X :: M)) (hx : f X = true) :
    CutBasis (D :: M) := by
  apply pivot_head (h.perm p) (q := f)
  intro u v
  rw [← rep, cutSum_perm p, cutSum_cons, hx, Bool.true_and]

end

/-! ## Fundamental partitions and their realizing tree -/

/-- One oriented representative per fundamental partition of the tree.
    Every entry is an actual deletion component and exactly one entry
    separates the endpoints of each edge. -/
def Realizes {α : Type} (T : Tree α) (L : List (α → Bool)) : Prop :=
  L.Nodup ∧ (∀ X ∈ L, ∃ a b, T.adj a b ∧ T.side a b = X) ∧
    (∀ a b, T.adj a b → ∃ X ∈ L, X a ≠ X b ∧ ∀ Y ∈ L, Y a ≠ Y b → Y = X)

/-- Exactly the deleted edge crosses its fundamental partition. -/
theorem Tree.side_cross {α : Type} (T : Tree α) {a b : α} (hab : T.adj a b) :
    T.side a b a ≠ T.side a b b ∧
    ∀ u v, T.adj u v → T.side a b u ≠ T.side a b v → SameEdge a b u v := by
  constructor
  · simp [Tree.side, Reach.refl, T.bridge a b hab]
  · intro u v huv hne
    apply Classical.byContradiction
    intro h
    have h' : ¬ SameEdge a b v u := by
      rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
      · exact h (.inr ⟨hu, hv⟩)
      · exact h (.inl ⟨hu, hv⟩)
    have heq : Reach (DeleteEdge T.adj a b) a u ↔ Reach (DeleteEdge T.adj a b) a v :=
      ⟨fun p => p.step ⟨huv, h⟩, fun p => p.step ⟨T.symm u v huv, h'⟩⟩
    exact hne (by simp [Tree.side, heq])

private theorem Realizes.only_edge {α : Type} {T : Tree α} {L : List (α → Bool)}
    (h : Realizes T L) {X : α → Bool} (hx : X ∈ L) {a b : α}
    (hab : T.adj a b) (hne : X a ≠ X b) :
    ∀ u v, T.adj u v → X u ≠ X v → SameEdge a b u v := by
  obtain ⟨s, t, hst, rfl⟩ := h.2.1 X hx
  have only := (T.side_cross hst).2
  intro u v huv hdiff
  rcases only a b hab hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact only u v huv hdiff
  · exact (only u v huv hdiff).symm

private theorem Realizes.edge_link {α : Type} {T : Tree α} {L : List (α → Bool)}
    (h : Realizes T L) (a b : α) (hab : T.adj a b) :
    ∃ X ∈ L, Link L X a b := by
  obtain ⟨X, hx, hne, uniq⟩ := h.2.2 a b hab
  exact ⟨X, hx, hne, fun Y hy ne => Classical.byContradiction fun hd => ne (uniq Y hy hd)⟩

/-- Fundamental partitions are pairwise uncrossed, separate every distinct
    pair and each has its own edge crossed by no other partition. -/
theorem Realizes.facts {α : Type} {T : Tree α} {L : List (α → Bool)}
    (h : Realizes T L) :
    Compatible L ∧ (∀ s t, Together L s t → s = t) ∧
      (∀ X ∈ L, ∃ a b, T.adj a b ∧ Link L X a b) := by
  have links (X : α → Bool) (hx : X ∈ L) : ∃ a b, T.adj a b ∧ Link L X a b := by
    obtain ⟨a, b, hab, rfl⟩ := h.2.1 X hx
    obtain ⟨Y, hy, hl⟩ := h.edge_link a b hab
    have eq : T.side a b = Y := Classical.byContradiction fun ne =>
      (T.side_cross hab).1 (hl.2 _ hx ne)
    exact ⟨a, b, hab, eq.symm ▸ hl⟩
  refine ⟨?_, ?_, links⟩
  · intro X hx Y hy
    by_cases he : X = Y
    · subst Y
      exact ⟨true, false, fun v hv => by simp [hv]⟩
    obtain ⟨a, b, hab, hl⟩ := links X hx
    obtain ⟨c, d, hcd, hm⟩ := links Y hy
    -- Y is constant on the side of X opposite the edge cd.
    have yab := hl.2 Y hy (Ne.symm he)
    have xcd := hm.2 X hx he
    refine ⟨!(X c), !(Y a), ?_⟩
    intro v hv
    suffices Y v = Y a by simp [this]
    induction T.connected a v with
    | refl => rfl
    | @step u v _ huv ih =>
      by_cases heq : X u = X v
      · have heq' : Y u = Y v := by
          apply Classical.byContradiction
          intro hdiff
          rcases h.only_edge hy hcd hm.1 u v huv hdiff with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · simp [← xcd] at hv
          · simp at hv
        exact heq'.symm.trans (ih (heq.trans hv))
      · rcases h.only_edge hx hab hl.1 u v huv heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact yab.symm
        · rfl
  · intro s t ht
    -- A walk ending away from s has a separating edge incident with s.
    have first : ∀ v, Reach T.adj s v → s ≠ v →
        ∃ u, T.adj s u ∧ ∃ X ∈ L, X s ≠ X u ∧ X u = X v := by
      intro v p
      induction p with
      | refl => exact fun ne => False.elim (ne rfl)
      | @step u v _ huv ih =>
        intro hne
        by_cases hu : s = u
        · subst u
          obtain ⟨X, hx, hl⟩ := h.edge_link s v huv
          exact ⟨v, huv, X, hx, hl.1, rfl⟩
        obtain ⟨w, hsw, X, hx, hdiff, eq⟩ := ih hu
        refine ⟨w, hsw, X, hx, hdiff, eq.trans ?_⟩
        apply Classical.byContradiction
        intro hdiff'
        rcases h.only_edge hx hsw hdiff u v huv hdiff' with ⟨e, _⟩ | ⟨_, e⟩
        · exact hu e.symm
        · exact hne e.symm
    apply Classical.byContradiction
    intro hne
    obtain ⟨_, _, X, hx, hdiff, eq⟩ := first t (T.connected s t) hne
    exact hdiff ((ht X hx).trans eq.symm)

/-- The fundamental partitions determine adjacency on the labelled vertices. -/
theorem Realizes.adj_iff {α : Type} {T : Tree α} {L : List (α → Bool)}
    (h : Realizes T L) (u v : α) : T.adj u v ↔ ∃ X ∈ L, Link L X u v := by
  refine ⟨h.edge_link u v, ?_⟩
  rintro ⟨X, hx, huv⟩
  obtain ⟨hc, sep, links⟩ := h.facts
  obtain ⟨a, b, hab, hl⟩ := links X hx
  rcases link_unique hc sep hx hl huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact T.symm _ _ hab

/-- A fixed collection of fundamental partitions determines the tree uniquely. -/
theorem Realizes.unique {α : Type} {L : List (α → Bool)} {T U : Tree α}
    (h : Realizes T L) (k : Realizes U L) : T = U := by
  have eq : T.adj = U.adj := by
    funext a b
    exact propext ((h.adj_iff a b).trans (k.adj_iff a b).symm)
  cases T
  cases U
  cases eq
  rfl

/-- Orient a uniquely crossed cut toward the first endpoint. -/
theorem Tree.side_iff_of_unique {α : Type} (T : Tree α) {X : α → Bool} {a b : α}
    (hab : X a ≠ X b) (honly : ∀ u v, T.adj u v → X u ≠ X v → SameEdge a b u v)
    (v : α) : T.side a b v = true ↔ X v = X a := by
  classical
  unfold Tree.side
  rw [decide_eq_true_eq]
  exact component_of_unique T.adj T.connected a b X hab honly v

/-- A link recovers the chosen side exactly when oriented from that side. -/
theorem Realizes.side_eq {α : Type} {L : List (α → Bool)} {T : Tree α}
    (h : Realizes T L) {X : α → Bool} (hx : X ∈ L) {a b : α}
    (hl : Link L X a b) (ha : X a = true) : T.side a b = X := by
  have hab := (h.adj_iff a b).mpr ⟨X, hx, hl⟩
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [T.side_iff_of_unique hl.1 (h.only_edge hx hab hl.1), ha]

/-- Every oriented deletion component is a listed cut up to complementation. -/
theorem Realizes.edge_side {α : Type} {L : List (α → Bool)} {T : Tree α}
    (h : Realizes T L) {a b : α} (hab : T.adj a b) :
    ∃ X ∈ L, T.side a b = X ∨ T.side a b = setCompl X := by
  obtain ⟨X, hx, hl⟩ := h.edge_link a b hab
  refine ⟨X, hx, ?_⟩
  cases ha : X a
  · right
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [T.side_iff_of_unique hl.1 (h.only_edge hx hab hl.1), ha, setCompl]
  · exact .inl (h.side_eq hx hl ha)

/-! ## Roots of the two sides of a cut -/

/-- The root belongs to side `b` and to no strictly smaller side of a
    family cut contained in it. Both orientations of every cut are allowed. -/
def IsRoot {α : Type} (L : List (α → Bool)) (X : α → Bool) (b : Bool) (x : α) : Prop :=
  X x = b ∧ ¬ ∃ Y ∈ L, ∃ c : Bool, Y x = c ∧ (∀ v, Y v = c → X v = b) ∧
    ∃ v, X v = b ∧ Y v ≠ c

/-- A smaller side containing one endpoint would also have to contain
    the opposite endpoint, because only `X` separates the endpoints. -/
theorem root_of_link {α : Type} {L : List (α → Bool)} {X : α → Bool} {x y : α}
    (h : Link L X x y) : IsRoot L X (X x) x := by
  refine ⟨rfl, ?_⟩
  rintro ⟨Y, hy, c, hxc, sub, v, hv, hvc⟩
  by_cases he : Y = X
  · subst Y
    exact hvc (hv.trans hxc)
  · exact h.1 (sub y ((h.2 Y hy he).symm.trans hxc)).symm

/-- A cut separating two proposed roots in the same side would, by
    nesting, have a side strictly inside it containing one of them. -/
theorem IsRoot.eq {α : Type} {L : List (α → Bool)} (hc : Compatible L)
    (sep : ∀ s t, Together L s t → s = t) {X : α → Bool} (hx : X ∈ L)
    {b : Bool} {x y : α} (rx : IsRoot L X b x) (ry : IsRoot L X b y) : x = y := by
  apply sep
  intro Y hy
  apply Classical.byContradiction
  intro ne
  obtain ⟨i, j, avoid⟩ := hc X hx Y hy
  have hbi : b ≠ i := by
    intro he
    exact (bool_pair ne j).elim (avoid x (rx.1.trans he)) (avoid y (ry.1.trans he))
  have sub (v : α) (hv : Y v = j) : X v = b :=
    (bool_pair hbi (X v)).resolve_right (fun he => avoid v he.symm hv) |>.symm
  rcases bool_pair ne j with he | he
  · exact rx.2 ⟨Y, hy, j, he, sub, y, ry.1, fun h => ne (he.trans h.symm)⟩
  · exact ry.2 ⟨Y, hy, j, he, sub, x, rx.1, fun h => ne (h.trans he.symm)⟩

/-- Every side of a linked cut in an uncrossed separating family has
    exactly one root. -/
theorem unique_root {α : Type} {L : List (α → Bool)} (hc : Compatible L)
    (sep : ∀ s t, Together L s t → s = t) {X : α → Bool} (hx : X ∈ L)
    (edge : ∃ x y, Link L X x y) (b : Bool) :
    ∃ x, IsRoot L X b x ∧ ∀ y, IsRoot L X b y → y = x := by
  obtain ⟨x, y, h⟩ := edge
  suffices ∃ x, IsRoot L X b x by
    obtain ⟨z, rz⟩ := this
    exact ⟨z, rz, fun _ r => IsRoot.eq hc sep hx r rz⟩
  rcases bool_pair h.1 b with he | he
  · exact ⟨x, he ▸ root_of_link h⟩
  · exact ⟨y, he ▸ root_of_link h.flip⟩

/-- Joining the two roots is exactly the rule of joining vertices
    separated by this cut alone. -/
theorem link_iff_roots {α : Type} {L : List (α → Bool)} (hc : Compatible L)
    (sep : ∀ s t, Together L s t → s = t) {X : α → Bool} (hx : X ∈ L)
    (edge : ∃ x y, Link L X x y) (u v : α) :
    Link L X u v ↔ (IsRoot L X true u ∧ IsRoot L X false v) ∨
      (IsRoot L X false u ∧ IsRoot L X true v) := by
  have endpoints {p q : α} (h : Link L X p q) :
      (IsRoot L X true p ∧ IsRoot L X false q) ∨
      (IsRoot L X false p ∧ IsRoot L X true q) := by
    have rp := root_of_link h
    have rq := root_of_link h.flip
    have ne := h.1
    cases hp : X p <;> cases hq : X q <;> simp [hp, hq] at ne rp rq
    · exact .inr ⟨rp, rq⟩
    · exact .inl ⟨rp, rq⟩
  refine ⟨endpoints, ?_⟩
  have oriented : ∃ x y, Link L X x y ∧ IsRoot L X true x ∧ IsRoot L X false y := by
    obtain ⟨x, y, h⟩ := edge
    rcases endpoints h with hr | hr
    · exact ⟨x, y, h, hr⟩
    · exact ⟨y, x, h.flip, hr.2, hr.1⟩
  obtain ⟨x, y, h, rx, ry⟩ := oriented
  rintro (⟨ru, rv⟩ | ⟨ru, rv⟩)
  · rw [IsRoot.eq hc sep hx ru rx, IsRoot.eq hc sep hx rv ry]
    exact h
  · rw [IsRoot.eq hc sep hx ru ry, IsRoot.eq hc sep hx rv rx]
    exact h.flip

/-- Choose each edge orientation so its deletion component is precisely
    the supplied representative, even when the family uses mixed orientations. -/
private theorem build_realization {α : Type} {L : List (α → Bool)}
    (nd : L.Nodup) (hc : Compatible L) (hl : Linked L)
    (sep : ∀ s t, Together L s t → s = t) : ∃ T : Tree α, Realizes T L := by
  obtain ⟨T, adj, side⟩ := build_link_tree hc hl sep
  refine ⟨T, nd, ?_, ?_⟩
  · intro X hx
    obtain ⟨a, b, h⟩ := hl.1 X hx
    have oriented : ∃ u v, Link L X u v ∧ X u = true := by
      rcases bool_pair h.1 true with ha | hb
      · exact ⟨a, b, h, ha⟩
      · exact ⟨b, a, h.flip, hb⟩
    obtain ⟨u, v, huv, hu⟩ := oriented
    refine ⟨u, v, (adj u v).mpr ⟨X, hx, huv⟩, ?_⟩
    funext z
    exact Bool.eq_iff_iff.mpr (by simpa only [hu] using side X hx u v huv z)
  · intro a b hab
    obtain ⟨X, hx, h⟩ := (adj a b).mp hab
    refine ⟨X, hx, h.1, ?_⟩
    exact fun Y hy ne => Classical.byContradiction fun diff => ne (h.2 Y hy diff)

/-- The graph in the paper's final algorithm joins the two roots of each cut. -/
def RootEdge {α : Type} (L : List (α → Bool)) (u v : α) : Prop :=
  ∃ X ∈ L, (IsRoot L X true u ∧ IsRoot L X false v) ∨
    (IsRoot L X false u ∧ IsRoot L X true v)

/-- Every realizing tree has precisely the edges produced by joining roots. -/
theorem Realizes.root_edges {α : Type} {L : List (α → Bool)} {T : Tree α}
    (h : Realizes T L) (u v : α) : T.adj u v ↔ RootEdge L u v := by
  obtain ⟨hc, sep, links⟩ := h.facts
  have edge (X : α → Bool) (hx : X ∈ L) : ∃ x y, Link L X x y := by
    obtain ⟨a, b, _, hab⟩ := links X hx
    exact ⟨a, b, hab⟩
  rw [h.adj_iff u v]
  constructor
  · rintro ⟨X, hx, hl⟩
    exact ⟨X, hx, (link_iff_roots hc sep hx (edge X hx) u v).mp hl⟩
  · rintro ⟨X, hx, hr⟩
    exact ⟨X, hx, (link_iff_roots hc sep hx (edge X hx) u v).mpr hr⟩

/-! ## Counting the cuts -/

/-- Count blocks using one representative per block. Dropping the head cut
    merges just the two blocks joined by its link, by pairwise nesting. -/
private theorem count_blocks {α : Type} (V : List α) (nd : V.Nodup)
    {L : List (α → Bool)} (hn : L.Nodup) (hc : Compatible L)
    (cover : ∀ u, ∃ x ∈ V, Together L u x)
    (sep : ∀ u ∈ V, ∀ v ∈ V, Together L u v → u = v)
    (he : ∀ X ∈ L, ∃ x y, Link L X x y) : L.length = V.length - 1 := by
  classical
  induction L generalizing V with
  | nil =>
    match V with
    | [] | [_] => rfl
    | u :: v :: V =>
      have huv := sep u (by simp) v (by simp) (by simp [Together])
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [huv]))
  | cons Z L ih =>
    obtain ⟨fresh, hnL⟩ := List.nodup_cons.mp hn
    have tailMem : ∀ Y ∈ L, Y ∈ Z :: L := fun _ hy => List.mem_cons_of_mem Z hy
    obtain ⟨a, b, hab⟩ := he Z (.head L)
    obtain ⟨x, hx, hax⟩ := cover a
    obtain ⟨y, hy, hby⟩ := cover b
    have hz : Z x ≠ Z y := by
      rw [← hax Z (.head L), ← hby Z (.head L)]
      exact hab.1
    have ht : Together L x y := by
      intro Y hY
      rw [← hax Y (tailMem Y hY), ← hby Y (tailMem Y hY)]
      exact hab.2 Y (tailMem Y hY) (fun h => fresh (h ▸ hY))
    have keep : y ∈ V.erase x := nd.mem_erase_iff.mpr ⟨fun e => hz (congrArg Z e.symm), hy⟩
    have coverL : ∀ u, ∃ v ∈ V.erase x, Together L u v := by
      intro u
      obtain ⟨v, hv, huv⟩ := cover u
      by_cases eq : v = x
      · subst v
        exact ⟨y, keep, fun Y hY => (huv Y (tailMem Y hY)).trans (ht Y hY)⟩
      · exact ⟨v, nd.mem_erase_iff.mpr ⟨eq, hv⟩, fun Y hY => huv Y (tailMem Y hY)⟩
    have sepL : ∀ u ∈ V.erase x, ∀ v ∈ V.erase x, Together L u v → u = v := by
      intro u hu v hv huv
      have same (w : α) (hw : w ∈ V.erase x) (heq : Z w = Z x)
          (hs : Together L w x) : False := by
        apply (nd.mem_erase_iff.mp hw).1
        apply sep w (List.mem_of_mem_erase hw) x hx
        intro Y hY
        rcases List.mem_cons.mp hY with rfl | hY
        · exact heq
        · exact hs Y hY
      apply sep u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv)
      intro Y hY
      rcases List.mem_cons.mp hY with eq | hY
      · subst Y
        apply Classical.byContradiction
        intro ne
        have hux : Together L u x := fun W hw =>
          nested_same_side (hc Z (.head L) W (tailMem W hw)) (huv W hw) (ht W hw) hz ne
        rcases bool_pair ne (Z x) with eq | eq
        · exact same u hu eq hux
        · exact same v hv eq (fun W hw => (huv W hw).symm.trans (hux W hw))
      · exact huv Y hY
    have edgesL : ∀ X ∈ L, ∃ u v, Link L X u v := by
      intro X hX
      obtain ⟨u, v, h⟩ := he X (tailMem X hX)
      exact ⟨u, v, h.1, fun Y hY => h.2 Y (tailMem Y hY)⟩
    have eq := ih (V.erase x) (nd.erase x) hnL
      (fun X hX Y hY => hc X (tailMem X hX) Y (tailMem Y hY)) coverL sepL edgesL
    have pos := List.length_pos_of_mem keep
    have len := List.length_erase_of_mem hx
    rw [List.length_cons]
    omega

/-- An uncrossed separating list with a link for every cut has exactly n−1
    entries when V enumerates the n vertices without repetition. -/
theorem cut_count {α : Type} (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    {L : List (α → Bool)} (hn : L.Nodup) (hc : Compatible L)
    (sep : ∀ s t, Together L s t → s = t)
    (he : ∀ X ∈ L, ∃ x y, Link L X x y) : L.length = V.length - 1 :=
  count_blocks V nd hn hc (fun u => ⟨u, fin u, fun _ _ => rfl⟩)
    (fun u _ v _ => sep u v) he

/-- Equality of the two sets of unordered partitions. Either orientation of
    a tree edge may be used. There is no distinctness condition on the list. -/
def SamePartitions {α : Type} (T : Tree α) (L : List (α → Bool)) : Prop :=
  (∀ X ∈ L, ∃ a b, T.adj a b ∧ T.side a b = X) ∧
    (∀ a b, T.adj a b → ∃ X ∈ L, T.side a b = X ∨ T.side a b = setCompl X)

/-- Keep only the last occurrence of a partition, ignoring orientation.
    Each edge covered by the original list has a unique cut in the sublist. -/
private theorem prune_sides {α : Type} {T : Tree α} (L : List (α → Bool))
    (sides : ∀ X ∈ L, ∃ a b, T.adj a b ∧ T.side a b = X) :
    ∃ M, List.Sublist M L ∧ M.Nodup ∧
      ∀ a b, T.adj a b → (∃ X ∈ L, X a ≠ X b) → ∃ X ∈ M, Link M X a b := by
  induction L with
  | nil => exact ⟨[], .slnil, by simp, by simp⟩
  | cons X L ih =>
    obtain ⟨M, sub, nd, keep⟩ := ih (fun Y hy => sides Y (List.mem_cons_of_mem X hy))
    obtain ⟨s, t, hst, rfl⟩ := sides X (.head L)
    obtain ⟨diff, only⟩ := T.side_cross hst
    by_cases old : ∃ Y ∈ M, Y s ≠ Y t
    · refine ⟨M, sub.cons _, nd, ?_⟩
      rintro a b hab ⟨Z, hz, hne⟩
      apply keep a b hab
      rcases List.mem_cons.mp hz with rfl | hz
      · obtain ⟨Y, hy, hyne⟩ := old
        refine ⟨Y, sub.subset hy, ?_⟩
        rcases only a b hab hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hyne
        · exact hyne.symm
      · exact ⟨Z, hz, hne⟩
    · refine ⟨T.side s t :: M, sub.cons_cons _, List.nodup_cons.mpr
        ⟨fun h => old ⟨_, h, diff⟩, nd⟩, ?_⟩
      rintro a b hab ⟨Z, hz, hne⟩
      by_cases eq : T.side s t a = T.side s t b
      · have mem : Z ∈ L := (List.mem_cons.mp hz).resolve_left (fun he => hne (he ▸ eq))
        obtain ⟨Y, hy, hl⟩ := keep a b hab ⟨Z, mem, hne⟩
        refine ⟨Y, List.mem_cons_of_mem _ hy, hl.1, ?_⟩
        intro W hw ne
        rcases List.mem_cons.mp hw with rfl | hw
        · exact eq
        · exact hl.2 W hw ne
      · refine ⟨_, .head M, eq, ?_⟩
        intro Y hy ne
        have mem := (List.mem_cons.mp hy).resolve_left ne
        apply Classical.byContradiction
        intro hyne
        rcases only a b hab eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact old ⟨Y, mem, hyne⟩
        · exact old ⟨Y, mem, Ne.symm hyne⟩

/-- For the n−1 input cuts of Theorem 1.2, set equality alone forces
    each fundamental partition to be represented exactly once. -/
theorem realizes_iff_samePartitions {α : Type} {T : Tree α} {L : List (α → Bool)}
    (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V) (len : L.length = V.length - 1) :
    Realizes T L ↔ SamePartitions T L := by
  refine ⟨fun h => ⟨h.2.1, fun _ _ hab => h.edge_side hab⟩, ?_⟩
  intro h
  obtain ⟨M, sub, nodup, keep⟩ := prune_sides L h.1
  have hm : Realizes T M := by
    refine ⟨nodup, fun X hx => h.1 X (sub.subset hx), ?_⟩
    intro a b hab
    obtain ⟨X, hx, eq⟩ := h.2 a b hab
    have ne : X a ≠ X b := by
      rcases eq with eq | eq <;> simpa [eq, setCompl] using (T.side_cross hab).1
    obtain ⟨Y, hy, hl⟩ := keep a b hab ⟨X, hx, ne⟩
    exact ⟨Y, hy, hl.1, fun Z hz hn => Classical.byContradiction fun e => hn (hl.2 Z hz e)⟩
  obtain ⟨hc, sep, links⟩ := hm.facts
  have count := cut_count V nd fin nodup hc sep (by
    intro X hx
    obtain ⟨a, b, _, hl⟩ := links X hx
    exact ⟨a, b, hl⟩)
  exact sub.eq_of_length (count.trans len.symm) ▸ hm

/-! ## From binary independence to links, and back -/

section
variable {α : Type} {L : List (α → Bool)} {X D : α → Bool}

private theorem cutSum_link (nd : L.Nodup) (hx : X ∈ L) {u v : α}
    (hl : Link L X u v) (f : (α → Bool) → Bool) : cutSum L f u v = f X := by
  classical
  rw [cutSum_perm (List.perm_cons_erase hx), cutSum_cons]
  have zero : cutSum (L.erase X) f u v = false := by
    apply cutSum_zero
    intro Y hy _
    exact hl.2 Y (List.mem_of_mem_erase hy) (nd.mem_erase_iff.mp hy).1
  simp [zero, inCut, hl.1]

/-- Read a coefficient on any link of its cut. Agreement on each block
    makes the choice of endpoints immaterial. Connectivity of the block
    graph then extends agreement from links to arbitrary pairs. -/
private theorem linked_span (nd : L.Nodup) (hc : Compatible L) (hl : Linked L)
    (hd : ∀ u v, Together L u v → D u = D v) : ∃ f, Represents L f D := by
  classical
  let f := fun Y => decide (∃ a b, Link L Y a b ∧ D a ≠ D b)
  have onLink (Y : α → Bool) (hy : Y ∈ L) (u v : α) (h : Link L Y u v) :
      cutSum L f u v = inCut D u v := by
    rw [cutSum_link nd hy h]
    apply Bool.eq_iff_iff.mpr
    simp [f, inCut]
    refine ⟨?_, fun ne => ⟨u, v, h, ne⟩⟩
    rintro ⟨a, b, hab, ne⟩ eq
    have same {p q : α} (hp : Link L Y p q) (he : Y a = Y p) : D a = D p ∧ D b = D q := by
      have rest (Z : α → Bool) (hz : Z ∈ L) (hzy : Z ≠ Y) : Z a = Z p :=
        nested_same_side (hc Y hy Z hz) (hab.2 Z hz hzy) (hp.2 Z hz hzy) hp.1 hab.1
      constructor
      · apply hd
        intro Z hz
        by_cases hzy : Z = Y
        · exact hzy ▸ he
        · exact rest Z hz hzy
      · apply hd
        intro Z hz
        by_cases hzy : Z = Y
        · subst Z
          rw [Bool.eq_not_of_ne hab.1.symm, Bool.eq_not_of_ne hp.1.symm, he]
        · exact (hab.2 Z hz hzy).symm.trans ((rest Z hz hzy).trans (hp.2 Z hz hzy))
    rcases bool_pair h.1 (Y a) with e | e
    · obtain ⟨ha, hb⟩ := same h e.symm
      exact ne (ha.trans (eq.trans hb.symm))
    · obtain ⟨ha, hb⟩ := same h.flip e.symm
      exact ne (ha.trans (eq.symm.trans hb.symm))
  refine ⟨f, fun s t => ?_⟩
  let C := fun v => xor (cutSum L f s v) (D v)
  have agree (u v : α) (he : cutSum L f u v = inCut D u v) : C u = C v := by
    unfold C
    rw [← cutSum_path L f s u v, he, Bool.xor_assoc]
    simp [inCut]
  have eq := hl.2 C (fun u v ht => agree u v (by
      rw [cutSum_zero f (fun Y hy _ => ht Y hy)]
      simp [inCut, hd u v ht]))
    (fun Y hy u v h => agree u v (onLink Y hy u v h)) s t
  have z : cutSum L f s s = false := cutSum_zero _ (fun _ _ _ => rfl)
  unfold C at eq
  rw [z, Bool.false_xor] at eq
  unfold inCut
  rw [eq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- If the next cut split no block, the previous links would give a
    binary representation of it, contradicting independence. -/
private theorem independent_linked (hi : Independent L) (hc : Compatible L) : Linked L := by
  induction L with
  | nil => exact ⟨by simp, fun _ h _ u v => h u v (by simp [Together])⟩
  | cons Z L ih =>
    obtain ⟨ht, out⟩ := independent_cons.mp hi
    have ct : Compatible L := fun X hx Y hy => hc X (.tail Z hx) Y (.tail Z hy)
    have hl := ih ht ct
    by_cases h : ∀ u v, Together L u v → Z u = Z v
    · exact False.elim (out (linked_span ht.1 ct hl h))
    simp only [Classical.not_forall] at h
    obtain ⟨u, v, huv, ne⟩ := h
    exact linked_cons L Z u v hl hc huv ne

/-- For fundamental partitions the edge incidence matrix on the tree
    is the identity. Walk connectivity supplies spanning. -/
theorem Realizes.basis {T : Tree α} (h : Realizes T L) : CutBasis L := by
  obtain ⟨hc, sep, links⟩ := h.facts
  have hl : Linked L := by
    constructor
    · intro Y hy
      obtain ⟨a, b, _, he⟩ := links Y hy
      exact ⟨a, b, he⟩
    · intro C _ step s t
      induction T.connected s t with
      | refl => rfl
      | @step u v _ huv ih =>
        obtain ⟨Y, hy, he⟩ := (h.adj_iff u v).mp huv
        exact ih.trans (step Y hy u v he)
  refine ⟨⟨h.1, ?_⟩, fun D => linked_span h.1 hc hl (fun u v ht => congrArg D (sep u v ht))⟩
  intro f zero Y hy
  obtain ⟨a, b, _, he⟩ := links Y hy
  exact (cutSum_link h.1 hy he f).symm.trans (zero a b)

end

/-! ## Minimum total weight and optimal terminal pairs -/

/-- The order and addition laws used below. In particular there is no
    sign condition on an edge weight or submodularity hypothesis. -/
class WeightOrder (R : Type) [Zero R] [Add R] [LE R] : Prop where
  refl (a : R) : a ≤ a
  trans {a b c : R} : a ≤ b → b ≤ c → a ≤ c
  total (a b : R) : a ≤ b ∨ b ≤ a
  zero_add (a : R) : 0 + a = a
  comm (a b : R) : a + b = b + a
  assoc (a b c : R) : a + b + c = a + (b + c)
  shift (a b c : R) : a + b ≤ a + c ↔ b ≤ c

instance : WeightOrder Nat where
  refl := Nat.le_refl
  trans := Nat.le_trans
  total := Nat.le_total
  zero_add := Nat.zero_add
  comm := Nat.add_comm
  assoc := Nat.add_assoc
  shift _ _ _ := Nat.add_le_add_iff_left

instance : WeightOrder Int where
  refl := Int.le_refl
  trans := Int.le_trans
  total := Int.le_total
  zero_add := Int.zero_add
  comm := Int.add_comm
  assoc := Int.add_assoc
  shift a _ _ := Int.add_le_add_iff_left a

section
variable {α R : Type}

/-- A minimum for one unordered pair, among all cuts. -/
def Cheapest [LE R] (w : (α → Bool) → R) (X : α → Bool) (s t : α) : Prop :=
  X s ≠ X t ∧ ∀ D, D s ≠ D t → w X ≤ w D

/-- The all-pairs condition in Theorem 1.1. -/
def GomoryHu [LE R] (w : (α → Bool) → R) (T : Tree α) : Prop :=
  ∀ s t, s ≠ t → ∃ a b, T.adj a b ∧ Cheapest w (T.side a b) s t

variable [Zero R] [Add R] [LE R]

/-- Sum of the costs of all members of the list. -/
def basisWeight (w : (α → Bool) → R) (L : List (α → Bool)) : R :=
  L.foldr (fun X r => w X + r) 0

/-- Competitors include crossing bases. -/
def MinimumBasis (w : (α → Bool) → R) (L : List (α → Bool)) : Prop :=
  CutBasis L ∧ ∀ B, CutBasis B → basisWeight w L ≤ basisWeight w B

variable [WeightOrder R] {w : (α → Bool) → R} {L B : List (α → Bool)}

private theorem weight_perm (w : (α → Bool) → R) (p : L.Perm B) :
    basisWeight w L = basisWeight w B := by
  unfold basisWeight
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, List.foldr_cons, ih]
  | swap =>
    simp only [List.foldr_cons, ← WeightOrder.assoc]
    rw [WeightOrder.comm (w _) (w _)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A cheapest listed separator exists whenever there is a separator. -/
private theorem cheapest_listed (w : (α → Bool) → R) (s t : α)
    (has : ∃ X ∈ L, X s ≠ X t) :
    ∃ X ∈ L, X s ≠ X t ∧ ∀ Y ∈ L, Y s ≠ Y t → w X ≤ w Y := by
  induction L with
  | nil => simp at has
  | cons X L ih =>
    by_cases old : ∃ Y ∈ L, Y s ≠ Y t
    · obtain ⟨Y, hy, ne, least⟩ := ih old
      by_cases good : X s ≠ X t ∧ w X ≤ w Y
      · refine ⟨X, .head _, good.1, ?_⟩
        intro Z hz hd
        rcases List.mem_cons.mp hz with rfl | hz
        · exact WeightOrder.refl _
        · exact WeightOrder.trans good.2 (least Z hz hd)
      · refine ⟨Y, .tail X hy, ne, ?_⟩
        intro Z hz hd
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (WeightOrder.total _ _).resolve_right (fun le => good ⟨hd, le⟩)
        · exact least Z hz hd
    · obtain ⟨Y, hy, hd⟩ := has
      have eq := (List.mem_cons.mp hy).resolve_right (fun h => old ⟨Y, h, hd⟩)
      subst Y
      refine ⟨X, .head _, hd, ?_⟩
      intro Z hz hne
      have eq := (List.mem_cons.mp hz).resolve_right (fun h => old ⟨Z, h, hne⟩)
      subst Z
      exact WeightOrder.refl _

/-- Section 3, part 3. Even a crossing minimum basis supplies all
    pair minima. Pivoting in an arbitrary separator cannot lower cost. -/
theorem MinimumBasis.all_pairs (h : MinimumBasis w L) (s t : α) (ne : s ≠ t) :
    ∃ X ∈ L, Cheapest w X s t := by
  classical
  have has : ∃ X ∈ L, X s ≠ X t := by
    apply Classical.byContradiction
    intro no
    apply ne
    exact h.1.separates s t (fun X hx => Classical.byContradiction fun d => no ⟨X, hx, d⟩)
  obtain ⟨X, hx, hd, least⟩ := cheapest_listed w s t has
  refine ⟨X, hx, hd, ?_⟩
  intro D hD
  obtain ⟨f, hf⟩ := h.1.2 D
  obtain ⟨Y, hy, one, diff⟩ := hf.pick hD
  have p := List.perm_cons_erase hy
  have le := h.2 _ (pivot h.1 hf p one)
  rw [weight_perm w p] at le
  change w Y + basisWeight w (L.erase Y) ≤ w D + basisWeight w (L.erase Y) at le
  rw [WeightOrder.comm (w Y), WeightOrder.comm (w D), WeightOrder.shift] at le
  exact WeightOrder.trans (least Y hy diff) le

private theorem basis_full {P B : List (α → Bool)} (h : CutBasis P)
    (k : CutBasis (P ++ B)) : B = [] := by
  have drop (U V : List (α → Bool)) (hi : Independent (U ++ V)) : Independent V := by
    induction U with
    | nil => exact hi
    | cons Y U ih => exact ih (independent_cons.mp hi).1
  cases B with
  | nil => rfl
  | cons X B =>
    have p : (P ++ X :: B).Perm (B ++ X :: P) :=
      List.perm_middle.trans ((List.Perm.cons X List.perm_append_comm).trans List.perm_middle.symm)
    have hi := drop B (X :: P) (k.perm p).1
    exact False.elim ((independent_cons.mp hi).2 (h.2 X))

/-- Keep a common prefix P. Every new cut has a pair kept together by P.
    In a competing basis, some remaining cut in its expansion separates
    that pair. Exchanging it for the new cut cannot increase the cost. -/
private theorem compare_bases (w : (α → Bool) → R) (P L B : List (α → Bool))
    (h : CutBasis (P ++ L)) (k : CutBasis (P ++ B))
    (cert : ∀ X ∈ L, ∃ a b, Link (P ++ L) X a b ∧ Cheapest w X a b) :
    basisWeight w L ≤ basisWeight w B := by
  classical
  induction L generalizing P B with
  | nil =>
    rw [List.append_nil] at h
    rw [basis_full h k]
    exact WeightOrder.refl _
  | cons X L ih =>
    obtain ⟨a, b, hl, ho⟩ := cert X (by simp)
    obtain ⟨f, hf⟩ := k.2 X
    obtain ⟨Y, hy, one, diff⟩ := hf.pick hl.1
    have fresh : X ∉ P := by
      have nd := (List.nodup_append.mp h.1.1).2.2
      exact fun hx => nd X hx X (.head _) rfl
    have old : Y ∈ B := by
      apply (List.mem_append.mp hy).resolve_left
      intro hp
      exact diff (hl.2 Y (List.mem_append_left _ hp) (fun eq => fresh (eq ▸ hp)))
    have p := List.perm_cons_erase old
    have q : (P ++ B).Perm (Y :: (P ++ B.erase Y)) :=
      (p.append_left P).trans List.perm_middle
    have step : (P ++ X :: L).Perm ((X :: P) ++ L) := List.perm_middle
    have rest := ih (X :: P) (B.erase Y) (h.perm step) (pivot k hf q one) (by
      intro Z hz
      obtain ⟨u, v, he, hc⟩ := cert Z (.tail X hz)
      exact ⟨u, v, ⟨he.1, fun W hw => he.2 W (step.mem_iff.mpr hw)⟩, hc⟩)
    rw [weight_perm w p]
    change w X + basisWeight w L ≤ w Y + basisWeight w (B.erase Y)
    apply WeightOrder.trans ((WeightOrder.shift (w X) _ _).mpr rest)
    rw [WeightOrder.comm (w X), WeightOrder.comm (w Y), WeightOrder.shift]
    exact ho.2 Y diff

/-- A binary cut basis whose members each optimally separate a pair
    separated by no other member has minimum total cost. -/
theorem CutBasis.minimum_of_links (h : CutBasis L)
    (cert : ∀ X ∈ L, ∃ a b, Link L X a b ∧ Cheapest w X a b) :
    MinimumBasis w L :=
  ⟨h, fun B k => compare_bases w [] L B h k cert⟩

end

/-! ## Reconstructing the tree and characterizing its fundamental cuts -/

section
variable {α R : Type} {L : List (α → Bool)} {T : Tree α}

/-- Lemma 1.3 and Theorem 3.1(1), for both sides of a listed cut. -/
theorem CutBasis.unique_root (h : CutBasis L) (hc : Compatible L)
    {X : α → Bool} (hx : X ∈ L) (b : Bool) :
    ∃ x, IsRoot L X b x ∧ ∀ y, IsRoot L X b y → y = x :=
  GomoryHuCore.unique_root hc h.separates hx ((independent_linked h.1 hc).1 X hx) b

/-- The length n−1 follows from the basis and nesting assumptions. -/
theorem CutBasis.length (h : CutBasis L) (hc : Compatible L)
    (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V) : L.length = V.length - 1 :=
  cut_count V nd fin h.1.1 hc h.separates (independent_linked h.1 hc).1

/-- Theorem 3.1(2). Joining the roots recovers the prescribed partitions
    with their chosen orientations. The labelled realizing tree is unique. -/
theorem CutBasis.reconstruct (h : CutBasis L) (hc : Compatible L) :
    ∃ T : Tree α, Realizes T L ∧ (∀ u v, T.adj u v ↔ RootEdge L u v) ∧
      (∀ X ∈ L, ∀ x y, IsRoot L X true x → IsRoot L X false y →
        T.adj x y ∧ T.side x y = X) ∧
      ∀ U : Tree α, Realizes U L → U = T := by
  have hl := independent_linked h.1 hc
  obtain ⟨T, ht⟩ := build_realization h.1.1 hc hl h.separates
  refine ⟨T, ht, ht.root_edges, ?_, fun _ hu => hu.unique ht⟩
  intro X hx x y rx ry
  have edge := (link_iff_roots hc h.separates hx (hl.1 X hx) x y).mpr (.inl ⟨rx, ry⟩)
  exact ⟨(ht.adj_iff x y).mpr ⟨X, hx, edge⟩, ht.side_eq hx edge rx.1⟩

/-- Characterization of the fundamental partitions of unweighted trees. -/
theorem tree_iff_uncrossed_basis (L : List (α → Bool)) :
    (∃ T : Tree α, Realizes T L) ↔ Compatible L ∧ CutBasis L := by
  constructor
  · rintro ⟨T, h⟩
    exact ⟨h.facts.1, h.basis⟩
  · rintro ⟨hc, h⟩
    obtain ⟨T, ht, _⟩ := h.reconstruct hc
    exact ⟨T, ht⟩

variable [Zero R] [Add R] [LE R] [WeightOrder R] {w : (α → Bool) → R}

/-- Theorem 3.1(3). A tree realizing a minimum basis is Gomory–Hu. -/
theorem Realizes.gomory_hu (h : Realizes T L) (hm : MinimumBasis w L) : GomoryHu w T := by
  intro s t ne
  obtain ⟨X, hx, ho⟩ := hm.all_pairs s t ne
  obtain ⟨a, b, hab, eq⟩ := h.2.1 X hx
  exact ⟨a, b, hab, by rw [eq]; exact ho⟩

/-- Theorem 1.2 for an arbitrary cost on unordered bipartitions.
    Only the all-pairs property is required of the realizing tree. -/
theorem gomory_hu_iff_uncrossed_minimum_basis (w : (α → Bool) → R)
    (sym : ∀ X, w (setCompl X) = w X) (L : List (α → Bool)) :
    (∃ T : Tree α, Realizes T L ∧ GomoryHu w T) ↔ Compatible L ∧ MinimumBasis w L := by
  constructor
  · rintro ⟨T, h, gh⟩
    refine ⟨h.facts.1, h.basis.minimum_of_links ?_⟩
    intro X hx
    obtain ⟨a, b, _, hl⟩ := h.facts.2.2 X hx
    obtain ⟨u, v, huv, ho⟩ := gh a b (fun eq => hl.1 (congrArg X eq))
    obtain ⟨Y, hy, he⟩ := h.edge_side huv
    have diff : Y a ≠ Y b := by
      rcases he with he | he <;> simpa [he, setCompl] using ho.1
    have eq : Y = X := Classical.byContradiction fun ne => diff (hl.2 Y hy ne)
    subst Y
    have wt : w (T.side u v) = w X := by
      rcases he with he | he
      · rw [he]
      · rw [he, sym]
    exact ⟨a, b, hl, hl.1, fun D hd => wt ▸ ho.2 D hd⟩
  · rintro ⟨hc, hm⟩
    obtain ⟨T, h, _⟩ := hm.1.reconstruct hc
    exact ⟨T, h, h.gomory_hu hm⟩

/-- Specialization with exactly the graph, cut weight, and Optimal
    predicate used by gomory_hu. Here bases are of bipartitions. -/
theorem gomory_hu_iff_minimum_basis (E : List (WEdge α)) (L : List (α → Bool)) :
    (∃ T : Tree α, Realizes T L ∧
      ∀ s t, s ≠ t → ∃ a b, T.adj a b ∧ Optimal E (T.side a b) s t) ↔
      Compatible L ∧ MinimumBasis (cutWeight E) L :=
  gomory_hu_iff_uncrossed_minimum_basis (cutWeight E) (cutWeight_compl E) L

end

/-! ## The graph formulation of Theorem 1.2 -/

section
variable {α R : Type} [Zero R] [Add R]

/-- Each undirected edge is recorded once with a chosen orientation.
    The weight function is evaluated on that stored edge. -/
def graphCutWeight (E : List (α × α)) (w : α × α → R) (X : α → Bool) : R :=
  E.foldr (fun e r => (if inCut X e.1 e.2 then w e else 0) + r) 0

theorem graphCutWeight_compl (E : List (α × α)) (w : α × α → R) (X : α → Bool) :
    graphCutWeight E w (setCompl X) = graphCutWeight E w X := by
  unfold graphCutWeight
  simp only [inCut_compl]

variable [LE R]

/-- Compare sums against every basis of the graph's binary cut space. -/
def MinimumEdgeBasis (E : List (α × α)) (w : α × α → R) (L : List (α → Bool)) : Prop :=
  EdgeBasis E L ∧ ∀ B, EdgeBasis E B →
    basisWeight (graphCutWeight E w) L ≤ basisWeight (graphCutWeight E w) B

theorem minimumEdgeBasis_iff {E : List (α × α)} (conn : ConnectedEdges E)
    (w : α × α → R) (L : List (α → Bool)) :
    MinimumEdgeBasis E w L ↔ MinimumBasis (graphCutWeight E w) L := by
  simp only [MinimumEdgeBasis, MinimumBasis, edgeBasis_iff conn]

/-- DeVos–Rogers–Wesolek, Theorem 1.2 (ghmceq). For a connected graph
    with arbitrary edge weights in the given ordered additive domain,
    the prescribed fundamental partitions of a Gomory–Hu tree are exactly
    the uncrossed minimum bases of the binary edge cut space. -/
theorem ghmceq [WeightOrder R] {E : List (α × α)} (conn : ConnectedEdges E)
    (w : α × α → R) (L : List (α → Bool)) :
    (∃ T : Tree α, Realizes T L ∧ GomoryHu (graphCutWeight E w) T) ↔
      Compatible L ∧ MinimumEdgeBasis E w L := by
  rw [minimumEdgeBasis_iff conn]
  exact gomory_hu_iff_uncrossed_minimum_basis _ (graphCutWeight_compl E w) L

end

/-- The paper's n−1 formulation. No hypothesis rules out repetitions or
    a cut and its complement in the input list. -/
theorem ghmceq_set {α R : Type} [Zero R] [Add R] [LE R] [WeightOrder R]
    {E : List (α × α)} (conn : ConnectedEdges E) (w : α × α → R)
    (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (L : List (α → Bool)) (len : L.length = V.length - 1) :
    (∃ T : Tree α, SamePartitions T L ∧ GomoryHu (graphCutWeight E w) T) ↔
      Compatible L ∧ MinimumEdgeBasis E w L := by
  simp only [← realizes_iff_samePartitions V nd fin len, ghmceq conn w L]

/-! ## Executing the root-pair construction -/

/-- For each candidate `x`, the only side of `Y` to inspect is the one
    containing `x`. Test containment and strictness on the vertex list. -/
def rootTest {α : Type} (V : List α) (L : List (α → Bool))
    (X : α → Bool) (b : Bool) (x : α) : Bool :=
  X x == b && !(L.any fun Y =>
    V.all (fun v => decide (Y v = Y x → X v = b)) &&
    V.any (fun v => X v == b && Y v != Y x))

theorem rootTest_iff {α : Type} (V : List α) (fin : ∀ v, v ∈ V)
    (L : List (α → Bool)) (X : α → Bool) (b : Bool) (x : α) :
    rootTest V L X b x = true ↔ IsRoot L X b x := by
  simp only [rootTest, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.any_eq_false, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨hb, hn⟩
    refine ⟨hb, ?_⟩
    rintro ⟨Y, hy, _, rfl, sub, v, hv, ne⟩
    exact hn Y hy ⟨fun w _ => sub w, v, fin v, hv, ne⟩
  · rintro ⟨hb, hn⟩
    refine ⟨hb, ?_⟩
    rintro Y hy ⟨sub, v, _, hv, ne⟩
    exact hn ⟨Y, hy, Y x, rfl, fun w => sub w (fin w), v, hv, ne⟩

private def findRoots {α : Type} (V : List α) (L : List (α → Bool))
    (X : α → Bool) : Option (α × α) := do
  let x ← V.find? (rootTest V L X true)
  let y ← V.find? (rootTest V L X false)
  return (x, y)

/-- Output one ordered pair per input cut, or fail if a root is missing.
    This runs without any equality test on vertices. -/
def rootPairs {α : Type} (V : List α) (L : List (α → Bool)) : Option (List (α × α)) :=
  L.mapM (findRoots V L)

/-- On any realizing family, the executable searches succeed. Reading off
    deletion components recovers the input cuts in order, and the returned
    pairs exhaust the edges of the realizing tree in either orientation. -/
theorem Realizes.rootPairs {α : Type} {T : Tree α} {L : List (α → Bool)}
    (h : Realizes T L) (V : List α) (fin : ∀ v, v ∈ V) :
    ∃ P, GomoryHuCore.rootPairs V L = some P ∧ P.map (fun e => T.side e.1 e.2) = L ∧
      (∀ e ∈ P, IsRoot L (T.side e.1 e.2) true e.1 ∧ IsRoot L (T.side e.1 e.2) false e.2) ∧
      (∀ a b, T.adj a b ↔ (a, b) ∈ P ∨ (b, a) ∈ P) := by
  obtain ⟨hc, sep, links⟩ := h.facts
  let valid := fun e : α × α => T.adj e.1 e.2 ∧
    IsRoot L (T.side e.1 e.2) true e.1 ∧ IsRoot L (T.side e.1 e.2) false e.2
  have one (X : α → Bool) (hx : X ∈ L) :
      ∃ e, findRoots V L X = some e ∧ T.side e.1 e.2 = X ∧ valid e := by
    obtain ⟨a, b, _, hab⟩ := links X hx
    have edge : ∃ a b, Link L X a b := ⟨a, b, hab⟩
    have found (c : Bool) :
        ∃ x, V.find? (rootTest V L X c) = some x ∧ IsRoot L X c x := by
      cases he : V.find? (rootTest V L X c) with
      | none =>
        obtain ⟨x, rx, _⟩ := unique_root hc sep hx edge c
        exact False.elim (List.find?_eq_none.mp he x (fin x) ((rootTest_iff V fin L X c x).mpr rx))
      | some x => exact ⟨x, rfl, (rootTest_iff V fin L X c x).mp (List.find?_some he)⟩
    obtain ⟨x, fx, rx⟩ := found true
    obtain ⟨y, fy, ry⟩ := found false
    have hl := (link_iff_roots hc sep hx edge x y).mpr (.inl ⟨rx, ry⟩)
    have side := h.side_eq hx hl rx.1
    refine ⟨(x, y), by simp [findRoots, fx, fy], side, ?_⟩
    exact ⟨(h.adj_iff x y).mpr ⟨X, hx, hl⟩, side.symm ▸ rx, side.symm ▸ ry⟩
  have loop (M : List (α → Bool)) (sub : ∀ X ∈ M, X ∈ L) :
      ∃ P, M.mapM (findRoots V L) = some P ∧ P.map (fun e => T.side e.1 e.2) = M ∧
        ∀ e ∈ P, valid e := by
    induction M with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons X M ih =>
      obtain ⟨e, he, hs, hv⟩ := one X (sub X (.head M))
      obtain ⟨P, hp, hm, hw⟩ := ih (fun Y hy => sub Y (List.mem_cons_of_mem _ hy))
      refine ⟨e :: P, by simp [List.mapM_cons, he, hp], by simp [hs, hm], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hv
      · exact hw z hz
  obtain ⟨P, hp, hm, hv⟩ := loop L (fun _ hx => hx)
  refine ⟨P, hp, hm, fun e he => (hv e he).2, ?_⟩
  intro a b
  constructor
  · intro hab
    obtain ⟨X, hx, hl⟩ := h.edge_link a b hab
    have mem : X ∈ P.map (fun e => T.side e.1 e.2) := hm.symm ▸ hx
    obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp mem
    have huv : T.adj u v := (hv _ he).1
    rcases (T.side_cross huv).2 a b hab hl.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl he
    · exact .inr he
  · rintro (he | he)
    · exact (hv _ he).1
    · exact T.symm b a (hv _ he).1

/-- Correctness of the paper's final algorithm on the graph incidence
    definition of a minimum basis. The executable output has n−1 pairs.
    It represents exactly the required tree, with the input cuts in order. -/
theorem rootPairs_correct {α R : Type} [Zero R] [Add R] [LE R] [WeightOrder R]
    {E : List (α × α)} (conn : ConnectedEdges E) {w : α × α → R}
    (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    {L : List (α → Bool)} (hc : Compatible L) (hm : MinimumEdgeBasis E w L) :
    ∃ P, rootPairs V L = some P ∧ P.length = V.length - 1 ∧
      ∃ T : Tree α, Realizes T L ∧ GomoryHu (graphCutWeight E w) T ∧
        (∀ a b, T.adj a b ↔ (a, b) ∈ P ∨ (b, a) ∈ P) ∧
        P.map (fun e => T.side e.1 e.2) = L ∧
        (∀ e ∈ P, IsRoot L (T.side e.1 e.2) true e.1 ∧ IsRoot L (T.side e.1 e.2) false e.2) ∧
        ∀ U : Tree α, Realizes U L → U = T := by
  obtain ⟨T, h, gh⟩ := (ghmceq conn w L).mpr ⟨hc, hm⟩
  obtain ⟨P, success, sides, roots, adj⟩ := h.rootPairs V fin
  refine ⟨P, success, ?_, T, h, gh, adj, sides, roots, fun _ hu => hu.unique h⟩
  rw [← h.basis.length hc V nd fin, ← sides, List.length_map]

/-! ## Theorem 2.1. Minimum weight bases by arbitrary closed-set choices -/

/-- Finite span, specified by containment, substitution and Steinitz exchange.
    The ground type models the full ambient space. -/
structure SpanSpace (α : Type) where
  span : List α → α → Prop
  member : ∀ {L x}, x ∈ L → span L x
  bind : ∀ {L P x}, (∀ y ∈ L, span P y) → span L x → span P x
  exchange : ∀ {L x y}, span (y :: L) x → ¬ span L x → span (x :: L) y

section
variable {α R : Type} {M : SpanSpace α} {E P B : List α} {W : α → Prop} {x : α}

/-- A subspace contains the span of every list of its elements. -/
def SpanSpace.Closed (M : SpanSpace α) (W : α → Prop) : Prop :=
  ∀ L, (∀ y ∈ L, W y) → ∀ z, M.span L z → W z

def SpanSpace.Free (M : SpanSpace α) : List α → Prop
  | [] => True
  | x :: L => ¬ M.span L x ∧ M.Free L

def SpanSpace.Basis (M : SpanSpace α) (E B : List α) : Prop :=
  B ⊆ E ∧ M.Free B ∧ ∀ z, M.span B z

private theorem SpanSpace.mono (h : P ⊆ B) (hx : M.span P x) : M.span B x :=
  M.bind (fun _ hy => M.member (h hy)) hx

private theorem SpanSpace.Free.nodup (h : M.Free B) : B.Nodup := by
  induction B with
  | nil => exact List.nodup_nil
  | cons y B ih =>
    exact List.nodup_cons.mpr ⟨fun hy => h.1 (M.member hy), ih h.2⟩

/-- Independence is invariant under reordering, by a single adjacent exchange. -/
theorem SpanSpace.Free.perm (h : M.Free P) (p : P.Perm B) : M.Free B := by
  induction p with
  | nil => exact h
  | cons x p ih => exact ⟨fun hx => h.1 (mono p.symm.subset hx), ih h.2⟩
  | swap x y L =>
    have small : ¬ M.span L y := fun hy => h.1 (mono (List.subset_cons_self x L) hy)
    exact ⟨fun hx => h.1 (M.exchange hx h.2.1), small, h.2.2⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

/-- A vector outside W needs an essential basis element outside W.
    P is a protected prefix inside W. No coordinate oracle is assumed. -/
private theorem SpanSpace.essential (closed : M.Closed W) (out : ¬ W x)
    (inside : ∀ y ∈ P, W y) (free : M.Free (P ++ B)) (has : M.span (P ++ B) x) :
    ∃ y C, B.Perm (y :: C) ∧ ¬ W y ∧ ¬ M.span (P ++ C) x := by
  induction B generalizing P with
  | nil =>
    rw [List.append_nil] at has
    exact False.elim (out (closed P inside x has))
  | cons y B ih =>
    have p : (P ++ y :: B).Perm (y :: (P ++ B)) := List.perm_middle
    have f := free.perm p
    by_cases hy : W y
    · have inc : ∀ z ∈ y :: P, W z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hy
        · exact inside z hz
      obtain ⟨z, C, q, hz, need⟩ := ih inc f (mono p.subset has)
      exact ⟨z, y :: C, (q.cons y).trans (.swap z y C), hz,
        fun hs => need (mono List.perm_middle.subset hs)⟩
    by_cases keep : M.span (P ++ B) x
    · obtain ⟨z, C, q, hz, need⟩ := ih inside f.2 keep
      refine ⟨z, y :: C, (q.cons y).trans (.swap z y C), hz, ?_⟩
      intro hs
      have dep := M.exchange (mono List.perm_middle.subset hs) need
      apply f.1
      apply M.bind _ dep
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact keep
      · exact M.member ((q.append_left P).symm.subset
          (List.perm_middle.symm.subset (.tail z hv)))
    · exact ⟨y, B, .refl _, hy, keep⟩

variable [LE R]

def SpanSpace.cost [Zero R] [Add R] (w : α → R) (B : List α) : R :=
  B.foldr (fun x r => w x + r) 0

/-- A run stores the most recently selected element first. Any proper
    closed W containing the previous choices is allowed, including ties. -/
inductive SpanSpace.Run (M : SpanSpace α) (E : List α) (w : α → R) : List α → Prop
  | start : M.Run E w []
  | step {P : List α} {W : α → Prop} {x : α} : M.Run E w P → M.Closed W → (∀ y ∈ P, W y) →
      x ∈ E → ¬ W x → (∀ y ∈ E, ¬ W y → w x ≤ w y) → M.Run E w (x :: P)

variable {w : α → R}

theorem SpanSpace.Run.independent (h : M.Run E w P) : P ⊆ E ∧ M.Free P := by
  induction h with
  | start => exact ⟨List.nil_subset _, trivial⟩
  | step _ closed inside mem out _ ih =>
    refine ⟨?_, fun hs => out (closed _ inside _ hs), ih.2⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact mem
    · exact ih.1 hy

theorem SpanSpace.Run.bound (h : M.Run E w P) : P.length ≤ E.length :=
  h.independent.2.nodup.length_le_of_subset h.independent.1

variable [Zero R] [Add R] [WeightOrder R]

private theorem SpanSpace.cost_perm (w : α → R) (p : P.Perm B) :
    cost w P = cost w B := by
  unfold cost
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, List.foldr_cons, ih]
  | swap =>
    simp only [List.foldr_cons, ← WeightOrder.assoc]
    rw [WeightOrder.comm (w _) (w _)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Preserve any given competitor's budget while forcing the selected prefix. -/
theorem SpanSpace.Run.extend_basis (h : M.Run E w P) (k : M.Basis E B) :
    ∃ C, M.Basis E (P ++ C) ∧ cost w (P ++ C) ≤ cost w B := by
  induction h with
  | start => exact ⟨B, k, WeightOrder.refl _⟩
  | @step P W x _ closed inside mem out cheap ih =>
    obtain ⟨D, hd, le⟩ := ih
    obtain ⟨y, C, q, hy, need⟩ := essential closed out inside hd.2.1 (hd.2.2 x)
    have p : (P ++ D).Perm (y :: (P ++ C)) := (q.append_left P).trans List.perm_middle
    have sub := p.symm.subset.trans hd.1
    have swap := M.exchange (mono p.subset (hd.2.2 x)) need
    refine ⟨C, ⟨?_, ⟨need, (hd.2.1.perm p).2⟩, ?_⟩, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact mem
      · exact sub (.tail _ hz)
    · intro z
      apply M.bind _ (mono p.subset (hd.2.2 z))
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact swap
      · exact M.member (.tail _ hv)
    · apply WeightOrder.trans _ le
      rw [cost_perm w p]
      change w x + cost w (P ++ C) ≤ w y + cost w (P ++ C)
      rw [WeightOrder.comm (w x), WeightOrder.comm (w y), WeightOrder.shift]
      exact cheap y (sub (.head _)) hy

/-- Theorem 2.1. Every completed execution gives a basis of minimum weight
    among all bases drawn from the candidate set, even with signed costs. -/
theorem SpanSpace.Run.minimum_weight_basis (h : M.Run E w P) (done : ∀ z, M.span P z) :
    M.Basis E P ∧ ∀ B, M.Basis E B → cost w P ≤ cost w B := by
  refine ⟨⟨h.independent.1, h.independent.2, done⟩, ?_⟩
  intro B k
  obtain ⟨C, g, le⟩ := h.extend_basis k
  cases C with
  | nil => rwa [List.append_nil] at le
  | cons y C =>
    have f : M.Free (y :: (P ++ C)) := g.2.1.perm List.perm_middle
    exact False.elim (f.1 (mono (fun _ hz => List.mem_append_left C hz) (done y)))

private theorem SpanSpace.least_outside (w : α → R)
    (ex : ∃ y ∈ E, ¬ W y) :
    ∃ x ∈ E, ¬ W x ∧ ∀ y ∈ E, ¬ W y → w x ≤ w y := by
  induction E with
  | nil => simp at ex
  | cons x E ih =>
    by_cases old : ∃ y ∈ E, ¬ W y
    · obtain ⟨y, mem, out, best⟩ := ih old
      by_cases good : ¬ W x ∧ w x ≤ w y
      · refine ⟨x, .head _, good.1, ?_⟩
        intro z hz hn
        rcases List.mem_cons.mp hz with rfl | hz
        · exact WeightOrder.refl _
        · exact WeightOrder.trans good.2 (best z hz hn)
      · refine ⟨y, .tail _ mem, out, ?_⟩
        intro z hz hn
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (WeightOrder.total _ _).resolve_right (fun le => good ⟨hn, le⟩)
        · exact best z hz hn
    · obtain ⟨y, hy, hn⟩ := ex
      have eq := (List.mem_cons.mp hy).resolve_right (fun mem => old ⟨y, mem, hn⟩)
      subst y
      refine ⟨x, .head _, hn, ?_⟩
      intro z hz hout
      have eq := (List.mem_cons.mp hz).resolve_right (fun mem => old ⟨z, mem, hout⟩)
      subst z
      exact WeightOrder.refl _

/-- No legal choice of proper subspace can leave the algorithm stuck. -/
theorem SpanSpace.Run.progress (h : M.Run E w P) (full : ∀ z, M.span E z)
    (closed : M.Closed W) (inside : ∀ y ∈ P, W y) (proper : ¬ ∀ z, W z) :
    ∃ x ∈ E, ¬ W x ∧ (∀ y ∈ E, ¬ W y → w x ≤ w y) ∧ M.Run E w (x :: P) := by
  have ex : ∃ y ∈ E, ¬ W y := by
    apply Classical.byContradiction
    intro no
    apply proper
    exact fun z => closed E (fun y hy => Classical.byContradiction fun hn => no ⟨y, hy, hn⟩)
      z (full z)
  obtain ⟨x, mem, out, best⟩ := SpanSpace.least_outside w ex
  exact ⟨x, mem, out, best, h.step closed inside mem out best⟩

/-- Every prefix can be completed. Each step consumes one unit of the
    finite budget from Run.bound. The span of the prefix is a legal W. -/
theorem SpanSpace.Run.finish (h : M.Run E w P) (full : ∀ z, M.span E z) :
    ∃ D, M.Run E w (D ++ P) ∧ ∀ z, M.span (D ++ P) z := by
  suffices go : ∀ fuel, E.length < P.length + fuel →
      ∃ D, M.Run E w (D ++ P) ∧ ∀ z, M.span (D ++ P) z by
    exact go (E.length + 1) (by omega)
  intro fuel
  induction fuel generalizing P with
  | zero =>
    intro impossible
    have := h.bound
    omega
  | succ fuel ih =>
    intro budget
    by_cases done : ∀ z, M.span P z
    · exact ⟨[], h, done⟩
    have closed : M.Closed (M.span P) := fun _ hs _ => M.bind hs
    obtain ⟨x, _, _, _, next⟩ := h.progress full closed (fun _ hy => M.member hy) done
    obtain ⟨D, hd⟩ := ih next (by rw [List.length_cons]; omega)
    exact ⟨D ++ [x], by rw [List.append_assoc]; exact hd⟩

end

/-! ## Vector-space specialization of Theorem 2.1 -/

/-- Only these elementary identities of scalars K and vectors V are used.
    They suffice to derive exchange. -/
structure VectorLaws (K V : Type) [Zero K] [One K] [Neg K] [Add K] [Mul K]
    [Zero V] [Add V] [SMul K V] : Prop where
  scalar_neg : (1 : K) + (-1) = 0
  inverse : ∀ a : K, a ≠ 0 → ∃ b, b * a = 1
  assoc : ∀ x y z : V, (x + y) + z = x + (y + z)
  comm : ∀ x y : V, x + y = y + x
  zero_add : ∀ x : V, 0 + x = x
  zero_smul : ∀ x : V, (0 : K) • x = 0
  one_smul : ∀ x : V, (1 : K) • x = x
  add_smul : ∀ (a b : K) (x : V), (a + b) • x = a • x + b • x
  smul_add : ∀ (a : K) (x y : V), a • (x + y) = a • x + a • y
  mul_smul : ∀ (a b : K) (x : V), (a * b) • x = a • (b • x)

/-- Finite linear combinations, generated by addition and scalar multiplication. -/
inductive LinearSpan (K : Type) {V : Type} [Zero V] [Add V] [SMul K V]
    (L : List V) : V → Prop
  | zero : LinearSpan K L 0
  | mem {x : V} : x ∈ L → LinearSpan K L x
  | add {x y : V} : LinearSpan K L x → LinearSpan K L y → LinearSpan K L (x + y)
  | scale (a : K) {x : V} : LinearSpan K L x → LinearSpan K L (a • x)

section
variable {K V : Type} [Zero V] [Add V] [SMul K V] {L P : List V} {x y : V}

theorem LinearSpan.bind (inc : ∀ z ∈ L, LinearSpan K P z) (hx : LinearSpan K L x) :
    LinearSpan K P x := by
  induction hx with
  | zero => exact .zero
  | mem h => exact inc _ h
  | add _ _ hu hv => exact .add hu hv
  | scale a _ hu => exact .scale a hu

variable [Zero K] [One K] [Neg K] [Add K] [Mul K]

/-- Collect the coefficient of a single generator. -/
theorem VectorLaws.split (h : VectorLaws K V) (hx : LinearSpan K (y :: L) x) :
    ∃ a : K, ∃ z, LinearSpan K L z ∧ x = a • y + z := by
  induction hx with
  | zero => exact ⟨0, 0, .zero, by rw [h.zero_smul, h.zero_add]⟩
  | @mem v hv =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨1, 0, .zero, by rw [h.one_smul, h.comm, h.zero_add]⟩
    · exact ⟨0, v, .mem hv, by rw [h.zero_smul, h.zero_add]⟩
  | add _ _ hu hv =>
    obtain ⟨a, u, hu, rfl⟩ := hu
    obtain ⟨b, v, hv, rfl⟩ := hv
    refine ⟨a + b, u + v, .add hu hv, ?_⟩
    rw [h.add_smul, h.assoc, ← h.assoc u, h.comm u, h.assoc, h.assoc]
  | scale a _ hu =>
    obtain ⟨b, u, hu, rfl⟩ := hu
    exact ⟨a * b, a • u, .scale a hu, by rw [h.smul_add, h.mul_smul]⟩

/-- Solve for y by subtracting the residual and inverting the nonzero coefficient of y. -/
theorem VectorLaws.exchange (h : VectorLaws K V) (hx : LinearSpan K (y :: L) x)
    (need : ¬ LinearSpan K L x) : LinearSpan K (x :: L) y := by
  obtain ⟨a, z, hz, rfl⟩ := h.split hx
  have ne : a ≠ 0 := by
    intro eq
    rw [eq, h.zero_smul, h.zero_add] at need
    exact need hz
  obtain ⟨b, inv⟩ := h.inverse a ne
  have neg : z + (-1 : K) • z = 0 := by
    calc
      _ = (1 : K) • z + (-1 : K) • z := by rw [h.one_smul]
      _ = 0 := by rw [← h.add_smul, h.scalar_neg, h.zero_smul]
  have hz' : LinearSpan K ((a • y + z) :: L) z :=
    hz.bind (fun _ hv => .mem (.tail _ hv))
  have dep := LinearSpan.scale b (LinearSpan.add (.mem (.head _)) (.scale (-1 : K) hz'))
  rw [h.assoc, neg, h.comm _ 0, h.zero_add, ← h.mul_smul, inv, h.one_smul] at dep
  exact dep

def VectorLaws.space (h : VectorLaws K V) : SpanSpace V where
  span := LinearSpan K
  member := LinearSpan.mem
  bind := LinearSpan.bind
  exchange := h.exchange

/-- The admissible closed sets are precisely the linear subspaces. -/
theorem VectorLaws.closed_iff (h : VectorLaws K V) (W : V → Prop) :
    h.space.Closed W ↔ W 0 ∧ (∀ u v, W u → W v → W (u + v)) ∧
      ∀ (a : K) v, W v → W (a • v) := by
  constructor
  · intro closed
    refine ⟨closed [] (by simp) _ LinearSpan.zero, ?_, ?_⟩
    · intro u v hu hv
      apply closed [u, v]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hu
        · rwa [List.mem_singleton.mp hz]
      · exact LinearSpan.add (.mem (.head _)) (.mem (.tail _ (.head _)))
    · intro a v hv
      apply closed [v]
      · intro z hz
        rwa [List.mem_singleton.mp hz]
      · exact LinearSpan.scale a (.mem (.head _))
  · rintro ⟨zero, add, scale⟩ L inc z hz
    change LinearSpan K L z at hz
    induction hz with
    | zero => exact zero
    | mem hv => exact inc _ hv
    | add _ _ hu hv => exact add _ _ hu hv
    | scale a _ hv => exact scale a _ hv

/-- The vector-space algorithm from §2. Every legal prefix extends to a
    minimum basis. Taking the prefix to be empty gives existence. -/
theorem VectorLaws.minimum_weight_basis {R : Type} [Zero R] [Add R] [LE R] [WeightOrder R]
    (h : VectorLaws K V) {E : List V} {w : V → R} (spans : ∀ z, LinearSpan K E z)
    (run : h.space.Run E w P) :
    ∃ D, h.space.Run E w (D ++ P) ∧ (D ++ P).length ≤ E.length ∧
      h.space.Basis E (D ++ P) ∧ ∀ B, h.space.Basis E B →
        SpanSpace.cost w (D ++ P) ≤ SpanSpace.cost w B := by
  obtain ⟨D, done, full⟩ := run.finish spans
  exact ⟨D, done, done.bound, done.minimum_weight_basis full⟩

end

/-! ## Section 4. Uncrossing a minimum basis by four-corner exchanges -/

section
variable {α : Type} {L : List (α → Bool)} {X Y : α → Bool}

private def oriented (X : α → Bool) (b : Bool) (v : α) : Bool := X v == b

/-- The region of vertices with the specified two side labels. -/
def corner (X Y : α → Bool) (b c : Bool) : α → Bool :=
  setInter (oriented X b) (oriented Y c)

/-- Flipping the second label adds the first cut, and conversely.
    Two flips may complement the shore, which leaves incidence unchanged. -/
private theorem corner_code (X Y : α → Bool) (b c : Bool) (u v : α) :
    xor (c && inCut X u v) (xor (b && inCut Y u v) (inCut (corner X Y b c) u v)) =
      inCut (corner X Y false false) u v := by
  unfold inCut corner setInter oriented
  cases b <;> cases c <;> cases X u <;> cases X v <;> cases Y u <;> cases Y v <;> rfl

/-- The four-corner span claim of Section 4. Place the two distinguished
    cuts first by permutation. Only one region's cut lies in the span
    of the remaining basis members, even without assuming a crossing. -/
theorem CutBasis.unique_corner (h : CutBasis (X :: Y :: L)) :
    ∃ b c : Bool, (∃ f, Represents L f (corner X Y b c)) ∧
      ∀ i j : Bool, (∃ g, Represents L g (corner X Y i j)) → i = b ∧ j = c := by
  obtain ⟨f, hf⟩ := h.2 (corner X Y false false)
  refine ⟨f Y, f X, ⟨f, ?_⟩, ?_⟩
  · intro u v
    have eq := hf u v
    rw [cutSum_cons, cutSum_cons, ← corner_code X Y (f Y) (f X)] at eq
    simpa using eq
  · rintro i j ⟨g, hg⟩
    obtain ⟨nx, nd⟩ := List.nodup_cons.mp h.1.1
    obtain ⟨p, py, _, hp⟩ := cutSum_head (List.nodup_cons.mp nd).1 i g
    obtain ⟨q, qx, qp, hq⟩ := cutSum_head nx j p
    have rep : Represents (X :: Y :: L) q (corner X Y false false) := by
      intro u v
      rw [hq, hp, hg, corner_code]
    have same := h.unique_coefficients rep hf
    exact ⟨py.symm.trans ((qp Y (.head _)).symm.trans (same Y (.tail _ (.head _)))),
      qx.symm.trans (same X (.head _))⟩

private theorem corner_switch (X Y : α → Bool) (b c : Bool) (u v : α) :
    xor (inCut X u v) (inCut (corner X Y b c) u v) = inCut (corner X Y b (!c)) u v := by
  unfold inCut corner setInter oriented
  cases b <;> cases c <;> cases X u <;> cases X v <;> cases Y u <;> cases Y v <;> rfl

private theorem corner_swap (X Y : α → Bool) (b c : Bool) :
    corner X Y b c = corner Y X c b := by
  funext v
  exact Bool.and_comm _ _

private theorem corner_pivot (h : CutBasis (X :: Y :: L)) {b c : Bool}
    (span : ∃ f, Represents L f (corner X Y b c)) :
    CutBasis (corner X Y b (!c) :: Y :: L) := by
  obtain ⟨f, hf⟩ := span
  obtain ⟨g, _, _, hg⟩ := cutSum_head (List.nodup_cons.mp (List.nodup_cons.mp h.1.1).2).1 false f
  apply pivot_head h (q := g)
  intro u v
  rw [hg, hf, Bool.false_and, Bool.false_xor, corner_switch]

private theorem oriented_weight (E : List (WEdge α)) (X : α → Bool) (b : Bool) :
    cutWeight E (oriented X b) = cutWeight E X := by
  cases b
  · rw [show oriented X false = setCompl X by funext v; simp [oriented, setCompl]]
    exact cutWeight_compl E X
  · rw [show oriented X true = X by funext v; simp [oriented]]

private theorem oriented_nested (X Y : α → Bool) (b : Bool) :
    Nested X (oriented Y b) ↔ Nested X Y := by
  constructor
  · rintro ⟨i, j, h⟩
    refine ⟨i, (j == b), fun v hv he => h v hv ?_⟩
    unfold oriented
    rw [he]
    cases b <;> cases j <;> rfl
  · rintro ⟨i, j, h⟩
    refine ⟨i, (j == b), fun v hv he => h v hv ?_⟩
    unfold oriented at he
    cases b <;> simpa using he

private theorem corner_bound (E : List (WEdge α)) (X Y : α → Bool) (b c : Bool) :
    cutWeight E (corner X Y b (!c)) + cutWeight E (corner X Y (!b) c) ≤
      cutWeight E X + cutWeight E Y := by
  have eq (U W : α → Bool) (i j : Bool) :
      setDiff (oriented U i) (oriented W j) = corner U W i (!j) := by
    funext v
    unfold setDiff corner setInter oriented
    cases j <;> cases W v <;> rfl
  have h := cutWeight_posimodular E (oriented X b) (oriented Y c)
  rw [eq, eq, corner_swap Y X, oriented_weight, oriented_weight] at h
  exact h


variable {E : List (WEdge α)}

/-- The two pivots adjacent to the spanned corner both preserve cost and
    minimality. The posimodular inequality is submodularity with one shore
    complemented. -/
theorem MinimumBasis.corner_exchange (h : MinimumBasis (cutWeight E) (X :: Y :: L)) :
    ∃ b c : Bool, (∃ f, Represents L f (corner X Y b c)) ∧
      cutWeight E (corner X Y b (!c)) = cutWeight E X ∧
      cutWeight E (corner X Y (!b) c) = cutWeight E Y ∧
      MinimumBasis (cutWeight E) (corner X Y b (!c) :: Y :: L) ∧
      MinimumBasis (cutWeight E) (corner X Y (!b) c :: X :: L) := by
  obtain ⟨b, c, span, _⟩ := h.1.unique_corner
  have hx := corner_pivot h.1 span
  have span' : ∃ f, Represents L f (corner Y X c b) := by rw [corner_swap]; exact span
  have hy := corner_pivot (h.1.perm (List.Perm.swap _ _ _)) span'
  rw [corner_swap Y X] at hy
  have lower₁ := h.2 _ hx
  have lower₂ := h.2 _ hy
  have upper := corner_bound E X Y b c
  simp only [basisWeight, List.foldr_cons] at lower₁ lower₂
  refine ⟨b, c, span, by omega, by omega, ⟨hx, ?_⟩, ⟨hy, ?_⟩⟩ <;>
    intro B hb <;> have bound := h.2 B hb <;>
    simp only [basisWeight, List.foldr_cons] at bound ⊢ <;> omega

private theorem min_corner_step (h : MinimumBasis (cutWeight E) (X :: Y :: L)) :
    ∃ Z, MinimumBasis (cutWeight E) (Z :: Y :: L) ∧ Nested Y Z ∧
      ∀ W, Nested W X → Nested W Y → Nested W Z := by
  by_cases cross : Nested X Y
  · exact ⟨X, h, cross.swap, fun _ hw _ => hw⟩
  obtain ⟨b, c, _, _, _, hm, _⟩ := h.corner_exchange
  refine ⟨_, hm, ⟨c, true, ?_⟩, ?_⟩
  · intro v hv
    simp [corner, setInter, oriented, hv]
  · intro W wx wy
    refine uncross_inter ?_ ((oriented_nested W X b).mpr wx) ((oriented_nested W Y (!c)).mpr wy)
    intro hn
    exact cross ((oriented_nested X Y (!c)).mp
      ((oriented_nested (oriented Y (!c)) X b).mp hn.swap).swap)

private theorem min_corner_perm {M : List (α → Bool)}
    (h : MinimumBasis (cutWeight E) L) (p : L.Perm M) :
    MinimumBasis (cutWeight E) M :=
  ⟨h.1.perm p, fun B hb => by rw [← weight_perm _ p]; exact h.2 B hb⟩

/-- Extend an uncrossed subfamily by one exchange-adjusted member,
    retaining the tail as well as the previously fixed cuts. -/
theorem MinimumBasis.extend_compatible {P F : List (α → Bool)}
    (h : MinimumBasis (cutWeight E) (X :: (P ++ F))) (hc : Compatible P) :
    ∃ Z, MinimumBasis (cutWeight E) (Z :: (P ++ F)) ∧ Compatible (Z :: P) := by
  suffices ∃ Z, MinimumBasis (cutWeight E) (Z :: (P ++ F)) ∧ ∀ W ∈ P, Nested W Z by
    obtain ⟨Z, hm, hn⟩ := this
    refine ⟨Z, hm, ?_⟩
    intro U hu W hw
    rcases List.mem_cons.mp hu with rfl | huP <;> rcases List.mem_cons.mp hw with rfl | hwP
    · exact ⟨true, false, fun _ hv => by simp [hv]⟩
    · exact (hn W hwP).swap
    · exact hn U huP
    · exact hc U huP W hwP
  induction P generalizing F with
  | nil => exact ⟨X, h, by simp⟩
  | cons Y P ih =>
    have mv : (P ++ Y :: F).Perm (Y :: (P ++ F)) := List.perm_middle
    have tail : Compatible P := fun U hu W hw => hc U (.tail _ hu) W (.tail _ hw)
    obtain ⟨D, hd, hn⟩ := ih (min_corner_perm h (.cons X mv.symm)) tail
    obtain ⟨Z, hz, hy, keep⟩ := min_corner_step (min_corner_perm hd (.cons D mv))
    refine ⟨Z, hz, ?_⟩
    intro W hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hy
    · exact keep W (hn W hw) (hc W (.tail _ hw) Y (.head _))

/-- Section 4 iterated to completion, with the size of the unprocessed
    tail as the induction parameter. No choice of terminal pairs is used. -/
theorem MinimumBasis.uncross (h : MinimumBasis (cutWeight E) L) :
    ∃ M, MinimumBasis (cutWeight E) M ∧ Compatible M := by
  suffices ∀ P F, MinimumBasis (cutWeight E) (P ++ F) → Compatible P →
      ∃ M, MinimumBasis (cutWeight E) M ∧ Compatible M from this [] L h (by simp [Compatible])
  intro P F
  induction F generalizing P with
  | nil =>
    intro hm hc
    exact ⟨P, by simpa using hm, hc⟩
  | cons D F ih =>
    intro hm hc
    obtain ⟨Z, hz, hcz⟩ := (min_corner_perm hm List.perm_middle).extend_compatible hc
    exact ih (Z :: P) hz hcz

end

section
variable {α : Type}

/-- Omit one singleton to get a starting basis without minimizing cuts
    or constructing a Gomory–Hu tree. -/
private theorem singleton_basis (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V) :
    ∃ L : List (α → Bool), CutBasis L ∧ Compatible L := by
  classical
  cases V with
  | nil =>
    refine ⟨[], ⟨⟨by simp, by simp⟩, fun D => ⟨fun _ => false, ?_⟩⟩, by simp [Compatible]⟩
    intro s _
    exact False.elim (List.not_mem_nil (fin s))
  | cons r V =>
    let point := fun x v : α => decide (v = x)
    have singletons (W : List α) (hw : (r :: W).Nodup) : Independent (W.map point) := by
      induction W with
      | nil => exact ⟨by simp, by simp⟩
      | cons x W ih =>
        obtain ⟨fresh, hn⟩ := List.nodup_cons.mp hw
        obtain ⟨rx, rw'⟩ : r ≠ x ∧ r ∉ W := by simpa using fresh
        obtain ⟨xw, ndW⟩ := List.nodup_cons.mp hn
        refine independent_cons.mpr ⟨ih (List.nodup_cons.mpr ⟨rw', ndW⟩), ?_⟩
        rintro ⟨f, hf⟩
        have split : point x r ≠ point x x := by simp [point, rx]
        obtain ⟨D, hd, _, ne⟩ := hf.pick split
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
        exact ne (by simp [point, show r ≠ y from fun e => rw' (e ▸ hy),
          show x ≠ y from fun e => xw (e ▸ hy)])
    have hi := singletons V nd
    have hc : Compatible (V.map point) := by
      intro X hx Y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
      refine ⟨true, !(Y x), fun v hv => ?_⟩
      have eq : v = x := of_decide_eq_true hv
      simp [eq]
    have sep : ∀ u v, Together (V.map point) u v → u = v := by
      intro u v huv
      have agree (x : α) (hx : x ∈ V) : u = x ↔ v = x := by
        simpa [point] using huv (point x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      rcases List.mem_cons.mp (fin u) with hu | hu
      · rcases List.mem_cons.mp (fin v) with hv | hv
        · exact hu.trans hv.symm
        · exact (agree v hv).mpr rfl
      · exact ((agree u hu).mp rfl).symm
    refine ⟨_, ⟨hi, ?_⟩, hc⟩
    exact fun D => linked_span hi.1 hc (independent_linked hi hc)
      (fun u v h => congrArg D (sep u v h))

/-- Independent existence proof from Section 4. Minimize over all binary
    bases by natural-number descent, then uncross by pairwise pivots. -/
theorem gomory_hu_by_exchange (E : List (WEdge α)) (V : List α)
    (nd : V.Nodup) (fin : ∀ v, v ∈ V) :
    ∃ T : Tree α, GomoryHu (cutWeight E) T := by
  obtain ⟨B, hb, _⟩ := singleton_basis V nd fin
  obtain ⟨L, hl⟩ := least_value (basisWeight (cutWeight E)) CutBasis B hb
  obtain ⟨M, hm, hc⟩ := (show MinimumBasis (cutWeight E) L from hl).uncross
  obtain ⟨T, ht, _⟩ := hm.1.reconstruct hc
  exact ⟨T, ht.gomory_hu hm⟩

end

/-! ## Incidence kernel and cocycle dimension (Introduction) -/

section
variable {α : Type} {E : List (α × α)} {L : List (α → Bool)}

/-- Two shores have the same edge incidence vector precisely when they
    agree up to complementation on a connected graph. -/
theorem same_incidence_iff (conn : ConnectedEdges E) (X Y : α → Bool) :
    (∀ e ∈ E, inCut X e.1 e.2 = inCut Y e.1 e.2) ↔ X = Y ∨ X = setCompl Y := by
  constructor
  · intro eq
    have rep : EdgeRepresents E [X] (fun _ => true) Y := by
      intro e he
      simpa [cutSum] using eq e he
    have same (s t : α) : inCut X s t = inCut Y s t := by
      simpa [cutSum] using (edgeRepresents_iff conn).mp rep s t
    by_cases h : ∀ s, X s = Y s
    · exact .inl (funext h)
    · simp only [Classical.not_forall] at h
      obtain ⟨s, ne⟩ := h
      right
      funext t
      have hst := same s t
      unfold inCut at hst
      unfold setCompl
      cases hs : X s <;> cases ht : X t <;> cases ks : Y s <;> cases kt : Y t <;>
        simp [hs, ht, ks, kt] at ne hst ⊢
  · rintro (rfl | rfl) e _
    · rfl
    · exact inCut_compl _ _ _

theorem incidence_kernel (conn : ConnectedEdges E) (X : α → Bool) :
    (∀ e ∈ E, inCut X e.1 e.2 = false) ↔ X = (fun _ => false) ∨ X = (fun _ => true) :=
  same_incidence_iff conn X (fun _ => false)

/-- Any binary cut basis has size n−1, whether or not its members cross.
    The singleton basis minimizes both constant +1 and constant −1 costs
    by the link exchange theorem, so both length inequalities follow. -/
theorem CutBasis.rank (h : CutBasis L) (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V) :
    L.length = V.length - 1 := by
  obtain ⟨A, ha, hc⟩ := singleton_basis V nd fin
  have bound (n : Int) :
      basisWeight (fun _ => n) A ≤ basisWeight (fun _ => n) L := by
    apply (ha.minimum_of_links (w := fun _ => n) ?_).2 L h
    intro X hx
    obtain ⟨u, v, he⟩ := (independent_linked ha.1 hc).1 X hx
    exact ⟨u, v, he, he.1, fun _ _ => Int.le_refl _⟩
  have count (B : List (α → Bool)) :
      basisWeight (fun _ => (1 : Int)) B = B.length ∧
      basisWeight (fun _ => (-1 : Int)) B = -(B.length : Int) := by
    induction B with
    | nil => exact ⟨rfl, rfl⟩
    | cons X B ih =>
      simp only [basisWeight, List.foldr_cons, List.length_cons] at ih ⊢
      omega
  have lower := bound 1
  have upper := bound (-1)
  rw [(count A).1, (count L).1] at lower
  rw [(count A).2, (count L).2] at upper
  rw [← ha.length hc V nd fin]
  omega

theorem EdgeBasis.rank (conn : ConnectedEdges E) (h : EdgeBasis E L)
    (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V) :
    L.length = V.length - 1 :=
  ((edgeBasis_iff conn L).mp h).rank V nd fin

end

/-! ## Executable minimum cut basis algorithm (Section 2)

Use a symmetric submodular cost. The oracle scores all Boolean shores once.
The uncrossing loop accepts any minimum separator. -/

section
variable {α R : Type} [Zero R] [Add R] [LE R] [WeightOrder R]

private theorem add_le_both {a b c d : R} (h : a ≤ b) (k : c ≤ d) :
    a + c ≤ b + d := by
  apply WeightOrder.trans _ ((WeightOrder.shift b c d).mpr k)
  rw [WeightOrder.comm a, WeightOrder.comm b, WeightOrder.shift]
  exact h

/-- Equation (1), with the sign hypothesis on stored edges only. -/
theorem graphCutWeight_submodular (E : List (α × α)) (w : α × α → R)
    (pos : ∀ e ∈ E, 0 ≤ w e) (X Y : α → Bool) :
    graphCutWeight E w (setInter X Y) + graphCutWeight E w (setUnion X Y) ≤
    graphCutWeight E w X + graphCutWeight E w Y := by
  induction E with
  | nil => exact WeightOrder.refl _
  | cons e E ih =>
    let c := fun Z => if inCut Z e.1 e.2 then w e else 0
    have single : c (setInter X Y) + c (setUnion X Y) ≤ c X + c Y := by
      have nn := pos e (.head E)
      have two := add_le_both nn nn
      rw [WeightOrder.zero_add] at two
      have rz : w e + 0 = w e := (WeightOrder.comm _ _).trans (WeightOrder.zero_add _)
      unfold c inCut setInter setUnion
      cases X e.1 <;> cases X e.2 <;> cases Y e.1 <;> cases Y e.2 <;>
        simp [WeightOrder.zero_add, rz] <;> first | exact WeightOrder.refl _ | exact two
    have shuffle (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
      rw [WeightOrder.assoc, ← WeightOrder.assoc b, WeightOrder.comm b c,
        WeightOrder.assoc c, WeightOrder.assoc]
    change (c (setInter X Y) + graphCutWeight E w (setInter X Y)) +
      (c (setUnion X Y) + graphCutWeight E w (setUnion X Y)) ≤
      (c X + graphCutWeight E w X) + (c Y + graphCutWeight E w Y)
    rw [shuffle, shuffle (c X)]
    exact add_le_both single (ih fun e he => pos e (.tail _ he))

end

/-- A stored cut keeps its original witnesses for subsequent uncrossings. -/
structure Split (α : Type) where
  s : α
  t : α
  shore : α → Bool

section
variable {α R : Type}

def shoresOf (H : List (Split α)) := H.map Split.shore

def nestedTest (V : List α) (X Y : α → Bool) : Bool :=
  [true, false].any fun b => [true, false].any fun c =>
    V.all fun v => decide (X v = b → Y v ≠ c)

theorem nestedTest_iff (V : List α) (fin : ∀ v, v ∈ V) (X Y : α → Bool) :
    nestedTest V X Y = true ↔ Nested X Y := by
  have both (b : Bool) : b ∈ [true, false] := by cases b <;> simp
  simp only [nestedTest, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, both, true_and]
  exact ⟨fun ⟨b, c, h⟩ => ⟨b, c, fun v => h v (fin v)⟩,
    fun ⟨b, c, h⟩ => ⟨b, c, fun v _ => h v⟩⟩

private def orientAt (X : α → Bool) (s : α) (b : Bool) :=
  if X s = b then X else setCompl X

/-- Orient the old cut towards s. Its outside witness determines
    the orientation of the new cut. -/
def adjustSplit (V : List α) (s : α) (d : Split α) (Y : α → Bool) : α → Bool :=
  if nestedTest V d.shore Y then Y else
    let U := orientAt d.shore s true
    let q := if U d.s then d.t else d.s
    setInter U (orientAt Y q false)

/-- Newest first in storage, oldest first in the inner loop. -/
def uncrossAll (V : List α) (s : α) (H : List (Split α)) (Y : α → Bool) :=
  H.foldr (adjustSplit V s) Y

variable [LE R] {w : (α → Bool) → R}

private theorem orientAt_spec (sym : ∀ X, w (setCompl X) = w X)
    {X : α → Bool} {x y : α} (h : Cheapest w X x y) (s : α) (b : Bool) :
    orientAt X s b s = b ∧ Cheapest w (orientAt X s b) x y ∧
    (∀ v, X v = X s → orientAt X s b v = b) ∧
    ∀ W, Nested W (orientAt X s b) ↔ Nested W X := by
  unfold orientAt
  split
  · rename_i he
    exact ⟨he, h, fun _ eq => eq.trans he, fun _ => Iff.rfl⟩
  · rename_i he
    refine ⟨Bool.not_eq.mpr he, ⟨by simpa [setCompl] using h.1, ?_⟩,
      fun v eq => Bool.not_eq.mpr (eq ▸ he), ?_⟩
    · rw [sym]
      exact h.2
    intro W
    constructor
    · rintro ⟨i, j, hj⟩
      exact ⟨i, !j, fun v hv ev => hj v hv (Bool.not_eq_eq_eq_not.mpr ev)⟩
    · rintro ⟨i, j, hj⟩
      exact ⟨i, !j, fun v hv => by simpa [setCompl] using hj v hv⟩

/-- Abstract traces of the outer loop. Pair choice and ties are unrestricted. -/
inductive CutRun (w : (α → Bool) → R) : List (Split α) → Prop where
  | nil : CutRun w []
  | step {H : List (Split α)} {s t : α} {X : α → Bool} :
      CutRun w H → Together (shoresOf H) s t → Cheapest w X s t →
      (∀ D ∈ shoresOf H, Nested D X) → CutRun w (⟨s,t,X⟩ :: H)

variable {H : List (Split α)}

theorem CutRun.compatible (h : CutRun w H) : Compatible (shoresOf H) := by
  induction h with
  | nil => simp [Compatible, shoresOf]
  | @step H s t X _ _ _ hn ih =>
    intro A ha B hb
    rcases List.mem_cons.mp ha with rfl | hav <;> rcases List.mem_cons.mp hb with rfl | hbv
    · exact ⟨true, false, fun _ hv => by simp [hv]⟩
    · exact (hn B hbv).swap
    · exact hn A hav
    · exact ih A hav B hbv

theorem CutRun.independent (h : CutRun w H) : Independent (shoresOf H) := by
  induction h with
  | nil => simp [Independent, shoresOf]
  | @step H s t X _ ht ho _ ih =>
    refine independent_cons.mpr ⟨ih, ?_⟩
    rintro ⟨f, hf⟩
    obtain ⟨D, hd, _, ne⟩ := hf.pick ho.1
    exact ne (ht D hd)

variable [Zero R] [Add R] [WeightOrder R]

structure CutLaws (w : (α → Bool) → R) : Prop where
  sym : ∀ X, w (setCompl X) = w X
  sub : ∀ X Y, w (setInter X Y) + w (setUnion X Y) ≤ w X + w Y

theorem adjustSplit_correct (law : CutLaws w) (V : List α) (fin : ∀ v, v ∈ V)
    {d : Split α} {s t : α} {Y : α → Bool}
    (old : Cheapest w d.shore d.s d.t) (same : d.shore s = d.shore t)
    (opt : Cheapest w Y s t) :
    Cheapest w (adjustSplit V s d Y) s t ∧ Nested d.shore (adjustSplit V s d Y) ∧
      ∀ W, Nested W d.shore → Nested W Y → Nested W (adjustSplit V s d Y) := by
  unfold adjustSplit
  split
  · rename_i hn
    exact ⟨opt, (nestedTest_iff _ fin _ _).mp hn, fun _ _ h => h⟩
  rename_i hn
  let U := orientAt d.shore s true
  let q := if U d.s then d.t else d.s
  let Z := orientAt Y q false
  obtain ⟨us, hu, other, nu⟩ := orientAt_spec law.sym old s true
  have ut := other t same.symm
  obtain ⟨zq, hz, _, nz⟩ := orientAt_spec law.sym opt q false
  have cross : ¬ Nested U Z := fun h =>
    hn ((nestedTest_iff _ fin _ _).mpr ((nu Y).mp ((nz U).mp h).swap).swap)
  have diff : U d.s ≠ U d.t := hu.1
  have union : w U ≤ w (setUnion U Z) := by
    apply hu.2
    change Z (if U d.s then d.t else d.s) = false at zq
    unfold setUnion
    cases hs : U d.s <;> cases ht : U d.t <;> simp [hs, ht] at diff zq ⊢
    · exact zq
    · exact zq
  change Cheapest w (setInter U Z) s t ∧ Nested d.shore (setInter U Z) ∧ _
  refine ⟨⟨?_, ?_⟩, ?_, fun W a b => uncross_inter cross ((nu W).mpr a) ((nz W).mpr b)⟩
  · simpa [setInter, U, us, ut, Z] using hz.1
  · intro D hd
    apply WeightOrder.trans _ (hz.2 D hd)
    apply (WeightOrder.shift (w U) _ _).mp
    rw [WeightOrder.comm (w U) (w (setInter U Z))]
    exact WeightOrder.trans (add_le_both (WeightOrder.refl _) union) (law.sub U Z)
  · apply Nested.swap
    apply (nu _).mp
    exact ⟨true, false, fun v hv => by simp [setInter] at hv; simp [U] at hv; simp [hv.1]⟩

/-- Lemma 2.2. Every prefix has the invariant, including every inner iteration. -/
theorem CutRun.uncross (law : CutLaws w) (V : List α) (fin : ∀ v, v ∈ V)
    {s t : α} {Y : α → Bool} (h : CutRun w H) (ht : Together (shoresOf H) s t)
    (ho : Cheapest w Y s t) :
    Cheapest w (uncrossAll V s H Y) s t ∧
      ∀ D ∈ shoresOf H, Nested D (uncrossAll V s H Y) := by
  induction h with
  | nil => exact ⟨ho, by simp [shoresOf]⟩
  | @step H a b X _ _ old hn ih =>
    obtain ⟨opt, nest⟩ := ih (fun D hd => ht D (.tail _ hd))
    obtain ⟨hz, hx, keep⟩ := adjustSplit_correct law V fin (d := ⟨a,b,X⟩)
      old (ht X (.head _)) opt
    refine ⟨hz, fun D hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hx
    · exact keep D (hn D hd) (nest D hd)

/-- Exchange into an arbitrary competing basis in chronological order.
    Only previously chosen shores must agree on the current pair. -/
theorem CutRun.extend_basis (h : CutRun w H) {B : List (α → Bool)} (hb : CutBasis B) :
    ∃ C, CutBasis (shoresOf H ++ C) ∧ basisWeight w (shoresOf H ++ C) ≤ basisWeight w B := by
  classical
  induction h with
  | nil => exact ⟨B, hb, WeightOrder.refl _⟩
  | @step H s t X _ ht ho _ ih =>
    obtain ⟨C, hc, le⟩ := ih
    obtain ⟨f, hf⟩ := hc.2 X
    obtain ⟨Y, hy, one, diff⟩ := hf.pick ho.1
    have mem := (List.mem_append.mp hy).resolve_left (fun hY => diff (ht Y hY))
    have p : (shoresOf H ++ C).Perm (Y :: (shoresOf H ++ C.erase Y)) :=
      ((List.perm_cons_erase mem).append_left _).trans List.perm_middle
    refine ⟨C.erase Y, pivot hc hf p one, WeightOrder.trans ?_ le⟩
    rw [weight_perm w p]
    exact add_le_both (ho.2 Y diff) (WeightOrder.refl (basisWeight w (shoresOf H ++ C.erase Y)))

/-- Theorem 2.3 for every legal run, including all choices of tied minima. -/
theorem CutRun.correct (h : CutRun w H) (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (len : H.length = V.length - 1) :
    Compatible (shoresOf H) ∧ MinimumBasis w (shoresOf H) := by
  have cost (B : List (α → Bool)) (hb : CutBasis B) :
      CutBasis (shoresOf H) ∧ basisWeight w (shoresOf H) ≤ basisWeight w B := by
    obtain ⟨C, hc, le⟩ := h.extend_basis hb
    have l := hc.rank V nd fin
    simp only [List.length_append, shoresOf, List.length_map, len] at l
    have empty : C = [] := List.length_eq_zero_iff.mp (by omega)
    rw [empty, List.append_nil] at hc le
    exact ⟨hc, le⟩
  obtain ⟨B, hb, _⟩ := singleton_basis V nd fin
  exact ⟨h.compatible, (cost B hb).1, fun A ha => (cost A ha).2⟩

omit [Zero R] [Add R] [WeightOrder R] in
theorem CutRun.progress (h : CutRun w H) (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (lt : H.length < V.length - 1) :
    ∃ s t, s ≠ t ∧ Together (shoresOf H) s t := by
  apply Classical.byContradiction
  intro stuck
  have sep : ∀ s t, Together (shoresOf H) s t → s = t :=
    fun s t ht => Classical.byContradiction fun ne => stuck ⟨s,t,ne,ht⟩
  have len := cut_count V nd fin h.independent.1 h.compatible sep
    (independent_linked h.independent h.compatible).1
  simp only [shoresOf, List.length_map] at len
  exact (Nat.ne_of_lt lt) len

end

/-! ## Finite minimum-cut oracle -/

section
variable {α R : Type} [DecidableEq α]

def enumerateShores : List α → List (α → Bool)
  | [] => [fun _ => false]
  | x :: V =>
    let tail := enumerateShores V
    tail.map (fun X v => if v = x then false else X v) ++
      tail.map (fun X v => if v = x then true else X v)

theorem enumerateShores_length (V : List α) :
    (enumerateShores V).length = 2 ^ V.length := by
  induction V with
  | nil => rfl
  | cons x V ih =>
    simp only [enumerateShores, List.length_append, List.length_map, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_two]

theorem enumerateShores_complete (V : List α) (fin : ∀ v, v ∈ V) (D : α → Bool) :
    D ∈ enumerateShores V := by
  suffices ∃ X ∈ enumerateShores V, ∀ v ∈ V, X v = D v by
    obtain ⟨X, hx, h⟩ := this
    rwa [← show X = D from funext fun v => h v (fin v)]
  clear fin
  induction V with
  | nil => exact ⟨_, .head _, by simp⟩
  | cons x V ih =>
    obtain ⟨X, hx, h⟩ := ih
    refine ⟨fun v => if v = x then D x else X v, ?_, ?_⟩
    · rw [enumerateShores]
      cases D x
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨X, hx, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨X, hx, rfl⟩)
    · intro u hu
      change (if u = x then D x else X u) = D u
      split
      · next e => rw [e]
      · next e => exact h u ((List.mem_cons.mp hu).resolve_left e)

def scoreTable (V : List α) (w : (α → Bool) → R) :=
  (enumerateShores V).map fun X => (X, w X)

theorem scoreTable_length (V : List α) (w : (α → Bool) → R) :
    (scoreTable V w).length = 2 ^ V.length := by
  rw [scoreTable, List.length_map, enumerateShores_length]

end

section
variable {α R : Type} [LE R] [DecidableLE R]

/-- A full scan. Prefer the earlier row in a tie. -/
def bestSplit (s t : α) : List ((α → Bool) × R) → Option ((α → Bool) × R)
  | [] => none
  | (X, x) :: C =>
    let prev := bestSplit s t C
    if X s = X t then prev else
    match prev with
    | none => some (X, x)
    | some (Y, y) => if x ≤ y then some (X, x) else some (Y, y)

variable [Zero R] [Add R] [WeightOrder R]

theorem bestSplit_spec (s t : α) (w : (α → Bool) → R) (L : List (α → Bool)) :
    let ans := bestSplit s t (L.map fun X => (X, w X))
    (ans = none ∧ Together L s t) ∨
    ∃ X ∈ L, ans = some (X, w X) ∧ X s ≠ X t ∧ ∀ D ∈ L, D s ≠ D t → w X ≤ w D := by
  induction L with
  | nil => exact .inl ⟨rfl, by simp [Together]⟩
  | cons X L ih =>
    simp only [List.map_cons, bestSplit]
    rcases ih with ⟨eq, ht⟩ | ⟨Y, hy, eq, diff, least⟩
    · rw [eq]
      by_cases e : X s = X t
      · refine .inl ⟨by simp [e], fun D hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact e
        · exact ht D hd
      · refine .inr ⟨X, .head _, by simp [e], e, fun D hd hne => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact WeightOrder.refl _
        · exact False.elim (hne (ht D hd))
    · rw [eq]
      apply Or.inr
      by_cases good : X s ≠ X t ∧ w X ≤ w Y
      · refine ⟨X, .head _, by simp [good.1, good.2], good.1, fun D hd hne => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact WeightOrder.refl _
        · exact WeightOrder.trans good.2 (least D hd hne)
      · refine ⟨Y, .tail _ hy, ?_, diff, fun D hd hne => ?_⟩
        · by_cases e : X s = X t
          · simp [e]
          · simp [e, show ¬ w X ≤ w Y from fun le => good ⟨e,le⟩]
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact (WeightOrder.total _ _).resolve_right (fun le => good ⟨hne,le⟩)
          · exact least D hd hne

variable [DecidableEq α]

theorem bestSplit_correct (V : List α) (fin : ∀ v, v ∈ V)
    (w : (α → Bool) → R) {s t : α} (ne : s ≠ t) :
    ∃ X, bestSplit s t (scoreTable V w) = some (X, w X) ∧ Cheapest w X s t := by
  rcases bestSplit_spec s t w (enumerateShores V) with ⟨_, ht⟩ | ⟨X, _, eq, diff, least⟩
  · have same := ht _ (enumerateShores_complete V fin (fun v => decide (s = v)))
    simp [ne] at same
  · exact ⟨X, eq, diff, fun D => least D (enumerateShores_complete V fin D)⟩

end

section
variable {α R : Type} [DecidableEq α]

def pairList (V : List α) : List (α × α) :=
  V.flatMap fun x => V.map fun y => (x, y)

omit [DecidableEq α] in
theorem pairList_length (V : List α) : (pairList V).length = V.length * V.length := by
  suffices ∀ L : List α, (L.flatMap fun x => V.map fun y => (x, y)).length = L.length * V.length
      from this V
  intro L
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Nat.succ_mul, Nat.add_comm]

def pendingPair (P : List (α × α)) (H : List (Split α)) :=
  P.find? fun p => decide (p.1 ≠ p.2) &&
    (shoresOf H).all fun X => X p.1 == X p.2

theorem pendingPair_correct (V : List α) (fin : ∀ v, v ∈ V) (H : List (Split α))
    (has : ∃ s t, s ≠ t ∧ Together (shoresOf H) s t) :
    ∃ s t, pendingPair (pairList V) H = some (s,t) ∧ s ≠ t ∧ Together (shoresOf H) s t := by
  unfold pendingPair
  let p := fun e : α × α => decide (e.1 ≠ e.2) &&
    (shoresOf H).all fun X => X e.1 == X e.2
  change ∃ s t, (pairList V).find? p = some (s, t) ∧ _
  have spec (s t : α) : p (s,t) = true ↔ s ≠ t ∧ Together (shoresOf H) s t := by
    simp [p, Together]
  cases he : (pairList V).find? p with
  | none =>
    obtain ⟨s,t,hn⟩ := has
    have mem : (s,t) ∈ pairList V :=
      List.mem_flatMap.mpr ⟨s, fin s, List.mem_map.mpr ⟨t, fin t, rfl⟩⟩
    exact False.elim (List.find?_eq_none.mp he _ mem ((spec s t).mpr hn))
  | some e => exact ⟨e.1, e.2, rfl, (spec _ _).mp (List.find?_some he)⟩

/-- Logical work counts. A scan visits every score, and the fold visits
    one prior cut per adjustment test, including already nested cuts. -/
structure CutWork (α : Type) where
  history : List (Split α)
  rows : Nat
  tests : Nat

variable [LE R] [DecidableLE R]

def buildRounds (V : List α) (P : List (α × α)) (C : List ((α → Bool) × R)) :
    Nat → Option (CutWork α)
  | 0 => some ⟨[], 0, 0⟩
  | k+1 => do
    let prev ← buildRounds V P C k
    let pair ← pendingPair P prev.history
    let best ← bestSplit pair.1 pair.2 C
    let X := uncrossAll V pair.1 prev.history best.1
    return ⟨⟨pair.1, pair.2, X⟩ :: prev.history, prev.rows + C.length,
      prev.tests + prev.history.length⟩

def buildBasis (V : List α) (w : (α → Bool) → R) :=
  buildRounds V (pairList V) (scoreTable V w) (V.length - 1)

variable [Zero R] [Add R] [WeightOrder R] {w : (α → Bool) → R}

/-- Every prefix succeeds, with exact counts of row visits and inner iterations. -/
theorem buildRounds_correct (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (law : CutLaws w) (k : Nat) (lim : k ≤ V.length - 1) :
    ∃ r, buildRounds V (pairList V) (scoreTable V w) k = some r ∧
      CutRun w r.history ∧ r.history.length = k ∧ r.rows = k * 2 ^ V.length ∧
      2 * r.tests + k = k * k := by
  induction k with
  | zero => exact ⟨⟨[],0,0⟩, rfl, .nil, rfl, (Nat.zero_mul _).symm, rfl⟩
  | succ k ih =>
    obtain ⟨r, hr, run, len, rows, tests⟩ := ih (Nat.le_of_succ_le lim)
    obtain ⟨s, t, hp, ne, ht⟩ := pendingPair_correct V fin r.history
      (run.progress V nd fin (by omega))
    obtain ⟨Y, hy, opt⟩ := bestSplit_correct V fin w ne
    obtain ⟨ho, hn⟩ := run.uncross law V fin ht opt
    let d := Split.mk s t (uncrossAll V s r.history Y)
    refine ⟨⟨d :: r.history, r.rows + (scoreTable V w).length, r.tests + r.history.length⟩,
      ?_, run.step ht ho hn, ?_, ?_, ?_⟩
    · simp [buildRounds, hr, hp, hy, d]
    · simp [len]
    · simp [rows, scoreTable_length, Nat.succ_mul]
    · simp only [len, Nat.succ_mul, Nat.mul_succ]
      omega

theorem buildBasis_correct (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (law : CutLaws w) :
    ∃ r, buildBasis V w = some r ∧ CutRun w r.history ∧
      Compatible (shoresOf r.history) ∧ MinimumBasis w (shoresOf r.history) ∧
      r.history.length = V.length - 1 ∧ r.rows = (V.length - 1) * 2 ^ V.length ∧
      2 * r.tests + (V.length - 1) = (V.length - 1) * (V.length - 1) := by
  obtain ⟨r, hr, run, len, rows, tests⟩ :=
    buildRounds_correct V nd fin law (V.length - 1) (Nat.le_refl _)
  obtain ⟨hc, hm⟩ := run.correct V nd fin len
  exact ⟨r, hr, run, hc, hm, len, rows, tests⟩

theorem buildGraphBasis_correct (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    {E : List (α × α)} (conn : ConnectedEdges E) (cost : α × α → R)
    (pos : ∀ e ∈ E, 0 ≤ cost e) :
    ∃ r, buildBasis V (graphCutWeight E cost) = some r ∧
      Compatible (shoresOf r.history) ∧ MinimumEdgeBasis E cost (shoresOf r.history) := by
  obtain ⟨r, hr, _, hc, hm, _⟩ := buildBasis_correct V nd fin
    (w := graphCutWeight E cost) ⟨graphCutWeight_compl E cost, graphCutWeight_submodular E cost pos⟩
  exact ⟨r, hr, hc, (minimumEdgeBasis_iff conn cost _).mpr hm⟩

end

/-! ## From a graph to a labelled Gomory–Hu tree -/

section
variable {α R : Type}

def labelEdges (w : (α → Bool) → R) (P : List (α × α)) (L : List (α → Bool)) :=
  List.zipWith (fun e X => (e, w X)) P L

/-- Each label is the cost of the actual component after edge deletion.
    The all-pairs guarantee refers to this very same tree. -/
def TreeOutput [LE R] (w : (α → Bool) → R) (T : Tree α)
    (out : List ((α × α) × R)) : Prop :=
  GomoryHu w T ∧
  (∀ a b, T.adj a b ↔ (a,b) ∈ out.map Prod.fst ∨ (b,a) ∈ out.map Prod.fst) ∧
  ∀ e ∈ out, e.2 = w (T.side e.1.1 e.1.2) ∧ Cheapest w (T.side e.1.1 e.1.2) e.1.1 e.1.2

private theorem labelEdges_eq (w : (α → Bool) → R) (T : Tree α) (P : List (α × α)) :
    labelEdges w P (P.map fun e => T.side e.1 e.2) =
      P.map (fun e => (e, w (T.side e.1 e.2))) := by
  induction P with
  | nil => rfl
  | cons e P ih => exact congrArg (List.cons _) ih

variable [DecidableEq α] [LE R] [DecidableLE R]

def buildWith (V : List α) (w : (α → Bool) → R) : Option (List ((α × α) × R)) := do
  let r ← buildBasis V w
  let L := shoresOf r.history
  let P ← rootPairs V L
  return labelEdges w P L

/-- Public entry point with a vertex enumeration and weighted edges only. -/
def buildTree (V : List α) (E : List (WEdge α)) : Option (List ((α × α) × Nat)) :=
  buildWith V (cutWeight E)

variable [Zero R] [Add R] [WeightOrder R] {w : (α → Bool) → R}

/-- The computed basis, edge list, labels and all-pairs statement belong to
    the same tree. No cut basis, flow solver, or optimality witness is input. -/
theorem buildWith_certificate (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (law : CutLaws w) :
    ∃ r out, ∃ T : Tree α, buildBasis V w = some r ∧ buildWith V w = some out ∧
      out.length = V.length - 1 ∧ TreeOutput w T out ∧
      Realizes T (shoresOf r.history) ∧ MinimumBasis w (shoresOf r.history) ∧
      out.map (fun e => T.side e.1.1 e.1.2) = shoresOf r.history ∧
      r.history.length = V.length - 1 ∧ r.rows = (V.length - 1) * 2 ^ V.length ∧
      2 * r.tests + (V.length - 1) = (V.length - 1) * (V.length - 1) := by
  obtain ⟨r, hr, _, hc, hm, len, counts⟩ := buildBasis_correct V nd fin law
  obtain ⟨T, ht, _⟩ := hm.1.reconstruct hc
  obtain ⟨P, hp, sides, _, adj⟩ := ht.rootPairs V fin
  let tag := fun e : α × α => (e, w (T.side e.1 e.2))
  have out : buildWith V w = some (P.map tag) := by
    simp [buildWith, hr, hp]
    rw [← sides, labelEdges_eq]
  have plen := congrArg List.length sides
  simp only [List.length_map, shoresOf, len] at plen
  refine ⟨r, P.map tag, T, hr, out, by rw [List.length_map, plen],
    ⟨ht.gomory_hu hm, ?_, ?_⟩, ht, hm, ?_, len, counts⟩
  · simpa [List.map_map, Function.comp_def, tag] using adj
  · intro e he
    obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp he
    have edge := (adj a b).mpr (.inl mem)
    have ha := (T.side_cross edge).1
    have hx : T.side a b ∈ shoresOf r.history :=
      sides ▸ List.mem_map.mpr ⟨(a,b), mem, rfl⟩
    obtain ⟨X, _, _, only⟩ := ht.2.2 a b edge
    obtain ⟨Y, hy, opt⟩ := hm.all_pairs a b (fun eq => ha (congrArg _ eq))
    have eq := (only Y hy opt.1).trans (only _ hx ha).symm
    exact ⟨rfl, eq ▸ opt⟩
  · rw [List.map_map]
    exact sides

theorem buildWith_correct (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (law : CutLaws w) :
    ∃ out, buildWith V w = some out ∧ out.length = V.length - 1 ∧
      ∃ T, TreeOutput w T out := by
  obtain ⟨_, out, T, _, hr, len, spec, _⟩ := buildWith_certificate V nd fin law
  exact ⟨out, hr, len, T, spec⟩

theorem buildTree_correct (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (E : List (WEdge α)) :
    ∃ out, buildTree V E = some out ∧ out.length = V.length - 1 ∧
      ∃ T, TreeOutput (cutWeight E) T out :=
  buildWith_correct V nd fin (w := cutWeight E) ⟨cutWeight_compl E, cutWeight_submodular E⟩

theorem buildGraph_correct (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (E : List (α × α)) (cost : α × α → R) (pos : ∀ e ∈ E, 0 ≤ cost e) :
    ∃ out, buildWith V (graphCutWeight E cost) = some out ∧ out.length = V.length - 1 ∧
      ∃ T, TreeOutput (graphCutWeight E cost) T out :=
  buildWith_correct V nd fin (w := graphCutWeight E cost)
    ⟨graphCutWeight_compl E cost, graphCutWeight_submodular E cost pos⟩

end

/-- Theorem 1.1 with nonnegative weights in any ordered additive domain
    satisfying WeightOrder. Comparisons and vertex equality can be classical. -/
theorem gomory_hu_nonnegative {α R : Type} [Zero R] [Add R] [LE R] [WeightOrder R]
    (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (E : List (α × α)) (cost : α × α → R) (pos : ∀ e ∈ E, 0 ≤ cost e) :
    ∃ T, GomoryHu (graphCutWeight E cost) T := by
  classical
  obtain ⟨_, _, _, T, spec⟩ := buildGraph_correct V nd fin E cost pos
  exact ⟨T, spec.1⟩

/-! ## Worked graph. Same five edges as exEdges, now on exactly four vertices. -/

def workedEdges : List (WEdge (Fin 4)) :=
  [⟨0,1,3⟩, ⟨1,2,2⟩, ⟨2,3,3⟩, ⟨3,0,2⟩, ⟨0,2,1⟩]

theorem workedEdges_eq :
    workedEdges.map (fun e => WEdge.mk e.u.val e.v.val e.w) = exEdges := rfl

def workedTree := buildTree (List.finRange 4) workedEdges

/-- Checked by kernel reduction of the entire computation. -/
theorem workedTree_eq : workedTree = some [((3,2),5), ((2,0),5), ((1,0),5)] := by
  rfl

theorem workedTree_correct :
    ∃ T, TreeOutput (cutWeight workedEdges) T [((3,2),5), ((2,0),5), ((1,0),5)] := by
  obtain ⟨out, eq, _, spec⟩ :=
    buildTree_correct (List.finRange 4) (List.nodup_finRange 4) List.mem_finRange workedEdges
  have h : workedTree = some out := eq
  rw [workedTree_eq] at h
  exact Option.some.inj h ▸ spec

def workedTrace :=
  (buildBasis (List.finRange 4) (cutWeight workedEdges)).map fun r =>
    (r.rows, r.tests, r.history.map fun d => (d.s,d.t,(List.finRange 4).filter d.shore))

theorem workedTrace_eq : workedTrace =
    some (48, 3, [(2, 3, [3]), (0, 2, [2, 3]), (0, 1, [1])]) := by
  rfl

section
variable {α R : Type} {T : Tree α}

/-- Reversing an edge takes the other component of its deletion. -/
theorem Tree.reverse_side (T : Tree α) {a b : α} (hab : T.adj a b) :
    T.side b a = setCompl (T.side a b) := by
  obtain ⟨ne, only⟩ := T.side_cross hab
  have eq := T.side_iff_of_unique ne.symm (fun u v h hd => (only u v h hd).symm)
  have ha : T.side a b a = true := by simp [Tree.side, Reach.refl]
  have hb : T.side a b b = false := by simpa [ha] using ne
  funext v
  exact Bool.eq_iff_iff.mpr (by simp [eq, hb, setCompl])

/-- Every pair has a minimum separator among the actual returned edges,
    with its exact label. The edge can be stored in either orientation. -/
theorem TreeOutput.all_pairs [LE R] {w : (α → Bool) → R} {out : List ((α × α) × R)}
    (h : TreeOutput w T out) (sym : ∀ X, w (setCompl X) = w X)
    (s t : α) (ne : s ≠ t) :
    ∃ e ∈ out, Cheapest w (T.side e.1.1 e.1.2) s t ∧ e.2 = w (T.side e.1.1 e.1.2) := by
  obtain ⟨a,b,hab,opt⟩ := h.1 s t ne
  rcases (h.2.1 a b).mp hab with mem | mem
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
    refine ⟨e, he, ?_, (h.2.2 e he).1⟩
    rw [eq]
    exact opt
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
    refine ⟨e, he, ?_, (h.2.2 e he).1⟩
    rw [eq]
    change Cheapest w (T.side b a) s t
    rw [T.reverse_side hab]
    refine ⟨by simpa [setCompl] using opt.1, ?_⟩
    rw [sym]
    exact opt.2

/-- All six unordered pairs have minimum value five, against every Boolean shore. -/
theorem worked_all_pairs (s t : Fin 4) (ne : s ≠ t) :
    ∃ X, Optimal workedEdges X s t ∧ cutWeight workedEdges X = 5 := by
  obtain ⟨T, ht⟩ := workedTree_correct
  obtain ⟨e, he, opt, eq⟩ := ht.all_pairs (cutWeight_compl workedEdges) s t ne
  refine ⟨_, opt, eq.symm.trans ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

end

/-! ## Scope of Theorem 1.1

Taken literally with signed weights, the statement in the introduction is
false. In the all-negative complete graph below every optimal split is even.
Even splits cannot span a singleton. Theorem 1.2 needs no sign restriction. -/

/-- A finite tree admits a list with one oriented side per edge. -/
theorem Tree.has_realization {α : Type} (T : Tree α) (V : List α) (fin : ∀ v, v ∈ V) :
    ∃ L, Realizes T L := by
  classical
  let P := (pairList V).filter fun e => decide (T.adj e.1 e.2)
  let S := fun e : α × α => T.side e.1 e.2
  have sides : ∀ X ∈ P.map S, ∃ a b, T.adj a b ∧ T.side a b = X := by
    intro X hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, _, of_decide_eq_true (List.mem_filter.mp he).2, rfl⟩
  obtain ⟨M, sub, nd, keep⟩ := prune_sides _ sides
  refine ⟨M, nd, fun X hx => sides X (sub.subset hx), ?_⟩
  intro a b hab
  have mem : (a,b) ∈ pairList V :=
    List.mem_flatMap.mpr ⟨a, fin a, List.mem_map.mpr ⟨b, fin b, rfl⟩⟩
  have edge : (a,b) ∈ P := List.mem_filter.mpr ⟨mem, decide_eq_true hab⟩
  obtain ⟨X, hx, hl⟩ := keep a b hab
    ⟨_, List.mem_map.mpr ⟨(a,b), edge, rfl⟩, (T.side_cross hab).1⟩
  exact ⟨X, hx, hl.1, fun Y hy hd => Classical.byContradiction fun ne => hd (hl.2 Y hy ne)⟩

def negativeK4 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

private theorem balanced_of_cheapest {X : Fin 4 → Bool} {s t : Fin 4}
    (h : Cheapest (graphCutWeight negativeK4 (fun _ => (-1 : Int))) X s t) :
    inCut X 0 1 = inCut X 2 3 := by
  let A := fun v : Fin 4 => decide (v.val < 2)
  let B := fun v : Fin 4 => decide (v.val % 2 = 0)
  have split : ∀ u v : Fin 4, u ≠ v → A u ≠ A v ∨ B u ≠ B v := by decide
  have le : graphCutWeight negativeK4 (fun _ => (-1 : Int)) X ≤ -4 := by
    rcases split s t (fun eq => h.1 (congrArg X eq)) with ha | hb
    · exact h.2 A ha
    · exact h.2 B hb
  let f := fun a b : Bool => if xor a b then (-1 : Int) else 0
  have check (a b c d : Bool) :
      f a b + (f a c + (f a d + (f b c + (f b d + (f c d + 0))))) ≤ -4 →
        xor a b = xor c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact check (X 0) (X 1) (X 2) (X 3) le

theorem signed_counterexample :
    ¬ ∃ T, GomoryHu (graphCutWeight negativeK4 (fun _ => (-1 : Int))) T := by
  rintro ⟨T, gh⟩
  obtain ⟨L, ht⟩ := T.has_realization (List.finRange 4) List.mem_finRange
  have hm := ((gomory_hu_iff_uncrossed_minimum_basis _
    (graphCutWeight_compl negativeK4 (fun _ => (-1 : Int))) L).mp ⟨T,ht,gh⟩).2
  have even : ∀ X ∈ L, inCut X 0 1 = inCut X 2 3 := by
    intro X hx
    obtain ⟨a,b,_,link⟩ := ht.facts.2.2 X hx
    obtain ⟨Y,hy,opt⟩ := hm.all_pairs a b (fun eq => link.1 (congrArg X eq))
    have eq : Y = X := Classical.byContradiction fun ne => opt.1 (link.2 Y hy ne)
    exact eq ▸ balanced_of_cheapest opt
  obtain ⟨f, hf⟩ := hm.1.2 (fun v => decide (v = 0))
  suffices cutSum L f 0 1 = cutSum L f 2 3 by
    rw [hf, hf] at this
    contradiction
  clear ht hm hf
  induction L with
  | nil => rfl
  | cons X L ih =>
    rw [cutSum_cons, cutSum_cons, even X (.head _), ih fun Y hy => even Y (.tail X hy)]

/-! ## Size and work certificate at the public graph entry point -/

/-- n² candidate pairs, 2^n score rows, k full scans, k(k−1)/2 old-cut
    tests, k stored cuts and k labelled edges, where k = n−1 (truncated). -/
theorem buildTree_size {α : Type} [DecidableEq α] (V : List α)
    (nd : V.Nodup) (fin : ∀ v, v ∈ V) (E : List (WEdge α)) :
    let n := V.length
    let k := n - 1
    (pairList V).length = n * n ∧ (scoreTable V (cutWeight E)).length = 2 ^ n ∧
    ∃ r out, buildBasis V (cutWeight E) = some r ∧ buildTree V E = some out ∧
      r.history.length = k ∧ out.length = k ∧ r.rows = k * 2 ^ n ∧
      2 * r.tests = k * (k - 1) ∧ ∃ T, TreeOutput (cutWeight E) T out := by
  obtain ⟨r, out, T, hr, ok, len, spec, _, _, _, hist, rows, tests⟩ :=
    buildWith_certificate V nd fin (w := cutWeight E) ⟨cutWeight_compl E, cutWeight_submodular E⟩
  refine ⟨pairList_length V, scoreTable_length V _, r, out, hr, ok, hist, len, rows, ?_, T, spec⟩
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem empty_build :
    buildTree (List.finRange 0) [] = some [] ∧ buildTree (List.finRange 1) [] = some [] :=
  ⟨rfl, rfl⟩

end GomoryHuCore
