/-
  GomoryHuCore.lean
  Standalone zero-import Lean 4.37.1 formalization of weighted edge-cut
  algebra (symmetric difference, complement invariance, triangle inequality),
  unconditional submodularity and posimodularity over arbitrary nonnegative
  weighted graphs, and the Gomory-Hu minimum-cut uncrossing equality theorem
  from arXiv:2612.45294v1 (Matt DeVos, Danielle Rogers, and Alexandra Wesolek,
  "A note on Gomory-Hu trees", December 28, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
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

/-! ## Section 5: Zero-axiom witness on weighted `K_4` -/

/-- A 4-vertex weighted graph (`0-1: 3`, `1-2: 2`, `2-3: 3`, `3-0: 2`, `0-2: 1`). -/
def exEdges : List (WEdge Nat) :=
  [⟨0, 1, 3⟩, ⟨1, 2, 2⟩, ⟨2, 3, 3⟩, ⟨3, 0, 2⟩, ⟨0, 2, 1⟩]

/-- Zero-axiom check of cut weights of the 3 uncrossed cuts `{0}`, `{3}`, `{0, 1}` on `exEdges`. -/
theorem example_uncrossed_cut_weights :
    cutWeight exEdges (fun v => v == 0) = 6 ∧
    cutWeight exEdges (fun v => v == 3) = 5 ∧
    cutWeight exEdges (fun v => v == 0 || v == 1) = 5 := by
  decide

end GomoryHuCore
