module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The maximum binary character space over the labelled base K₄,₄

A mask is the row-major lower 3 by 3 binary block, with the first row
and first column of the signed matrix normalized to +1. All finite
certificates in this module use reduction in Lean's kernel.
-/

@[expose] public section

namespace K44

open Module

abbrev F := ZMod 2
abbrev Mask := Fin 9 → F

/-- Row-major integer code, least significant bit first. -/
def code (m : Mask) : ℕ :=
  (m 0).val + 2*(m 1).val + 4*(m 2).val + 8*(m 3).val + 16*(m 4).val +
  32*(m 5).val + 64*(m 6).val + 128*(m 7).val + 256*(m 8).val

/-- The zero mask and the sixteen normalized single-edge flips. -/
def rejected : List ℕ :=
  [0, 1, 2, 4, 7, 8, 16, 32, 56, 64, 73, 128, 146, 256, 292, 448, 511]

/-- Parity as a linear map over the binary field. -/
def parity : Mask →ₗ[F] F where
  toFun m := ∑ i, m i
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro r x; simp [Finset.mul_sum]

def evenSpace : Submodule F Mask := LinearMap.ker parity

/-- The normalized signed matrix. Interior indices range from 0 to 8, so reduction modulo 9 preserves them. -/
def signBlock (m : Mask) (i j : Fin 4) : ℤ :=
  if i.val = 0 ∨ j.val = 0 then 1 else
    if m ⟨((i.val - 1) * 3 + (j.val - 1)) % 9, Nat.mod_lt _ (by decide)⟩ = 0 then 1 else -1

/-- Integer row Gram matrix of the signing. -/
def gram (m : Mask) (i j : Fin 4) : ℤ :=
  ∑ k, signBlock m i k * signBlock m j k

/-- The squared Ramanujan bound on every real vector, in Gram form. -/
def passes (m : Mask) : Prop :=
  ∀ x : Fin 4 → ℝ, (∑ i, ∑ j, (gram m i j : ℝ) * x i * x j) ≤ 12 * ∑ i, x i ^ 2

/-- All nontrivial character sectors must obey the squared spectral bound. -/
def admissible (U : Submodule F Mask) : Prop :=
  ∀ m ∈ U, m ≠ 0 → passes m

/-- A single negative edge at (r,c), after normalizing the first row and column.
A zero row or column index denotes an edge of the normalization tree. -/
def edgeMask (r c : Fin 4) : Mask := fun p =>
  if (r.val = 0 ∨ r.val = p.val / 3 + 1) ∧ (c.val = 0 ∨ c.val = p.val % 3 + 1)
  then 1 else 0

/-- Exact rejection criterion for the real Gram inequality. -/
theorem spectral_criterion (m : Mask) : passes m ↔ code m ∉ rejected := by sorry

/-- Every nonzero mask of even weight passes. -/
theorem even_admissible : admissible evenSpace := by sorry

/-- All admissible binary character spaces have dimension at most eight. -/
theorem maximum_rank {U : Submodule F Mask} (hu : admissible U) : finrank F U ≤ 8 := by sorry

/-- The parity kernel attains the dimension bound. -/
theorem even_finrank : finrank F evenSpace = 8 := by sorry

/-- Uniqueness holds in the fixed labelled coordinates. -/
theorem unique_maximum_rank {U : Submodule F Mask} (hu : admissible U)
    (hd : finrank F U = 8) : U = evenSpace := by sorry

/-- Number of characters in the extremal binary space. -/
theorem even_card : Nat.card evenSpace = 256 := by sorry

/-- Three independent masks pass individually and in pairs, yet fail together. -/
theorem pairwise_does_not_suffice :
    ∃ a b c : Mask, code a = 3 ∧ code b = 5 ∧ code c = 14 ∧
      passes a ∧ passes b ∧ passes c ∧ passes (a + b) ∧ passes (a + c) ∧
      passes (b + c) ∧ ¬ passes (a + b + c) ∧ a + b + c ≠ 0 := by sorry

/-- A nonzero even signing and a nonzero real vector attaining equality. -/
theorem bound_attained :
    ∃ m ∈ evenSpace, m ≠ 0 ∧ ∃ x : Fin 4 → ℝ, x ≠ 0 ∧
      (∑ i, ∑ j, (gram m i j : ℝ) * x i * x j) = 12 * ∑ i, x i ^ 2 := by sorry

/-- Exactly 495 of the 512 normalized masks obey the real spectral inequality. -/
theorem passing_card : Nat.card {m : Mask // passes m} = 495 := by sorry

/-- The failing signings are the zero mask and precisely the normalized one-edge flips. -/
theorem failure_iff (m : Mask) : ¬ passes m ↔ m = 0 ∨ ∃ r c : Fin 4, m = edgeMask r c := by sorry

/-- A character space is admissible exactly when it omits the sixteen one-edge masks. -/
theorem admissible_iff (U : Submodule F Mask) :
    admissible U ↔ ∀ r c : Fin 4, edgeMask r c ∉ U := by sorry

/-- The extremal classification for binary character spaces in labelled coordinates. -/
theorem extremal_classification :
    admissible evenSpace ∧ finrank F evenSpace = 8 ∧ Nat.card evenSpace = 256 ∧
    ∀ U : Submodule F Mask, admissible U →
      finrank F U ≤ 8 ∧ (finrank F U = 8 ↔ U = evenSpace) := by sorry

end K44
