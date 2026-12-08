import Mathlib

/-!
Smith, arXiv:2611.38059v1, Open Problem 7.3 (sedenion rigidity clause).
The Catalan tree construction and coordinate norm are adapted from TrureTuring
(Apache-2.0), revision bf60f05f80caedc58ddd28a2145dc228d46ae2b1.
-/

open scoped BigOperators
open BinaryTree

abbrev SmithSedenion.Octonion := Fin 8 → ℝ
abbrev SmithSedenion.Sedenion := SmithSedenion.Octonion × SmithSedenion.Octonion

/-- The seven positive oriented Fano lines in Smith's equation (4). -/
def SmithSedenion.fanoLines : List (Fin 8 × Fin 8 × Fin 8) :=
  [(1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 7), (5, 6, 1), (6, 7, 2), (7, 1, 3)]

def SmithSedenion.positiveTriples : List (Fin 8 × Fin 8 × Fin 8) :=
  SmithSedenion.fanoLines.flatMap fun (i, j, k) => [(i, j, k), (j, k, i), (k, i, j)]

/-- The bilinear extension of Smith's basis product in equations (3) and (4). -/
noncomputable def SmithSedenion.octonionMul (a b : SmithSedenion.Octonion) :
    SmithSedenion.Octonion := fun k =>
  if k = 0 then
    a 0 * b 0 - ∑ i : Fin 7, a i.succ * b i.succ
  else
    a 0 * b k + a k * b 0 +
      (SmithSedenion.positiveTriples.map fun (i, j, l) =>
        if l = k then a i * b j - a j * b i else 0).sum

def SmithSedenion.conjugate (a : SmithSedenion.Octonion) : SmithSedenion.Octonion :=
  fun i => if i = 0 then a i else -a i

/-- The fourth Cayley–Dickson doubling, in the order used in equation (6). -/
noncomputable def SmithSedenion.doubleMul
    (octMul : SmithSedenion.Octonion → SmithSedenion.Octonion → SmithSedenion.Octonion)
    (x y : SmithSedenion.Sedenion) : SmithSedenion.Sedenion :=
  (octMul x.1 y.1 - octMul (SmithSedenion.conjugate y.2) x.2,
   octMul y.2 x.1 + octMul x.2 (SmithSedenion.conjugate y.1))

def SmithSedenion.unit : SmithSedenion.Sedenion :=
  (fun i => if i = 0 then 1 else 0, 0)

def SmithSedenion.coordinates (x : SmithSedenion.Sedenion) : Bool × Fin 8 → ℝ
  | (true, i) => x.1 i
  | (false, i) => x.2 i

noncomputable def SmithSedenion.euclideanNorm (x : SmithSedenion.Sedenion) : ℝ :=
  ‖(WithLp.toLp 2 (SmithSedenion.coordinates x) : EuclideanSpace ℝ (Bool × Fin 8))‖

/-- A leaf consumes one factor. At a node the left subtree takes the initial block. -/
noncomputable def SmithSedenion.treeProduct
    (mul : SmithSedenion.Sedenion → SmithSedenion.Sedenion → SmithSedenion.Sedenion) :
    (t : BinaryTree Unit) → (Fin t.numLeaves → SmithSedenion.Sedenion) → SmithSedenion.Sedenion
  | .nil, xs => xs ⟨0, by decide⟩
  | .node _ l r, xs =>
    mul (SmithSedenion.treeProduct mul l (fun i => xs (Fin.castAdd r.numLeaves i)))
        (SmithSedenion.treeProduct mul r (fun i => xs (Fin.natAdd l.numLeaves i)))

theorem SmithSedenion.mem_trees_iff_leaves {n : ℕ} (hn : 1 ≤ n) (t : BinaryTree Unit) :
    t ∈ treesOfNumNodesEq (n - 1) ↔ t.numLeaves = n := by
  rw [mem_treesOfNumNodesEq, numLeaves_eq_numNodes_succ]
  omega

/-- Every ordered full binary tree with `n` leaves contributes weight `1 / C_(n-1)`. -/
noncomputable def SmithSedenion.average
    (mul : SmithSedenion.Sedenion → SmithSedenion.Sedenion → SmithSedenion.Sedenion)
    {n : ℕ} (hn : 1 ≤ n) (xs : Fin n → SmithSedenion.Sedenion) : SmithSedenion.Sedenion :=
  (catalan (n - 1) : ℝ)⁻¹ •
    ∑ t ∈ (treesOfNumNodesEq (n - 1)).attach,
      SmithSedenion.treeProduct mul t.val
        (fun i => xs (Fin.cast ((SmithSedenion.mem_trees_iff_leaves hn t.val).mp t.property) i))

/-- The intersection of real subspaces containing the factors and unit
and closed under the sedenion product. -/
def SmithSedenion.generated
    (mul : SmithSedenion.Sedenion → SmithSedenion.Sedenion → SmithSedenion.Sedenion)
    (s : Set SmithSedenion.Sedenion) : Submodule ℝ SmithSedenion.Sedenion :=
  ⨅ A : {A : Submodule ℝ SmithSedenion.Sedenion //
    s ⊆ (A : Set SmithSedenion.Sedenion) ∧ SmithSedenion.unit ∈ A ∧
    ∀ ⦃a b⦄, a ∈ A → b ∈ A → mul a b ∈ A}, A.val

def SmithSedenion.AssociativeOn
    (mul : SmithSedenion.Sedenion → SmithSedenion.Sedenion → SmithSedenion.Sedenion)
    (A : Submodule ℝ SmithSedenion.Sedenion) : Prop :=
  ∀ ⦃a b c⦄, a ∈ A → b ∈ A → c ∈ A → mul (mul a b) c = mul a (mul b c)

def SmithSedenion.Rigidity
    (octMul : SmithSedenion.Octonion → SmithSedenion.Octonion → SmithSedenion.Octonion) : Prop :=
  let mul := SmithSedenion.doubleMul octMul
  ∀ (n : ℕ) (hn : 1 ≤ n) (xs : Fin n → SmithSedenion.Sedenion), (∀ i, xs i ≠ 0) →
    ((SmithSedenion.euclideanNorm (SmithSedenion.average mul hn xs) =
      ∏ i, SmithSedenion.euclideanNorm (xs i)) ↔
      SmithSedenion.AssociativeOn mul (SmithSedenion.generated mul (Set.range xs)))

def wishpool_target_prop : Prop := SmithSedenion.Rigidity SmithSedenion.octonionMul
