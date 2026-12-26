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

private def rowsOK (m : Mask) : Prop := ∀ i : Fin 4, (∑ j, |gram m i j|) ≤ 12
private def testVector (m : Mask) (i : Fin 4) : ℤ := if gram m i 0 < 0 then -1 else 1
private def violates (m : Mask) : Prop :=
  12 * (∑ i, testVector m i ^ 2) <
  ∑ i, ∑ j, gram m i j * testVector m i * testVector m j
private def certificate (m : Mask) : Prop :=
  if code m ∈ rejected then violates m ∧ (m = 0 ∨ parity m = 1) else rowsOK m

private instance (m : Mask) : Decidable (certificate m) := by
  unfold certificate
  split
  · unfold violates; infer_instance
  · unfold rowsOK; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem packed :
    ∀ a b c d e f g h i : F, certificate ![a,b,c,d,e,f,g,h,i] := by
  decide +kernel

private theorem checked (m : Mask) : certificate m := by
  have ht := packed (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8)
  have h : ![m 0,m 1,m 2,m 3,m 4,m 5,m 6,m 7,m 8] = m := by
    funext i
    fin_cases i <;> rfl
  rwa [h] at ht

private theorem gram_symm (m : Mask) (i j : Fin 4) : gram m i j = gram m j i := by
  unfold gram
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

private theorem pointwise (a x y : ℝ) : 2 * (a*x*y) ≤ |a| * x ^ 2 + |a| * y ^ 2 := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    nlinarith only [mul_nonneg ha (sq_nonneg (x-y))]
  · rw [abs_of_nonpos ha]
    nlinarith only [mul_nonneg (neg_nonneg.mpr ha) (sq_nonneg (x+y))]

private theorem passes_of_rowsOK {m : Mask} (h : rowsOK m) : passes m := by
  intro x
  let V (i j : Fin 4) := |(gram m i j : ℝ)| * x i ^ 2
  have he : (∑ i, ∑ j, 2 * ((gram m i j : ℝ) * x i * x j)) ≤
      ∑ i, ∑ j, (V i j + V j i) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    unfold V
    rw [gram_symm m j i]
    exact pointwise _ _ _
  have hv : (∑ i, ∑ j, V i j) ≤ 12 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold V
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (h i)
  have hv' : (∑ i, ∑ j, V j i) = ∑ i, ∑ j, V i j := Finset.sum_comm
  have hm : 2 * (∑ i, ∑ j, (gram m i j : ℝ) * x i * x j) ≤
      (∑ i, ∑ j, V i j) + (∑ i, ∑ j, V j i) := by
    simpa only [Finset.mul_sum, Finset.sum_add_distrib] using he
  linarith only [hm, hv, hv']

private theorem fails_of_violates {m : Mask} (hv : violates m) : ¬ passes m := by
  intro hs
  have h := hs (fun i => testVector m i)
  exact (not_le.mpr hv) (by exact_mod_cast h)

/-- Exact rejection criterion for the real Gram inequality. -/
theorem spectral_criterion (m : Mask) : passes m ↔ code m ∉ rejected := by
  have h := checked m
  unfold certificate at h
  split at h
  · rename_i hm
    exact iff_of_false (fails_of_violates h.1) (not_not.mpr hm)
  · rename_i hm
    exact iff_of_true (passes_of_rowsOK h) hm

/-- Every nonzero mask of even weight passes. -/
theorem even_admissible : admissible evenSpace := by
  intro m hm hne
  have hp : parity m = 0 := LinearMap.mem_ker.mp hm
  have h := checked m
  unfold certificate at h
  split at h
  · have h1 := h.2.resolve_left hne
    rw [hp] at h1
    exact (zero_ne_one h1).elim
  · exact passes_of_rowsOK h

private theorem coordinate_rejected :
    ∀ i : Fin 9, code (Pi.single i (1:F) : Mask) ∈ rejected := by
  decide +kernel

private theorem excludes_coordinates {U : Submodule F Mask} (hu : admissible U)
    (i : Fin 9) : (Pi.single i (1:F) : Mask) ∉ U := by
  intro hi
  have hn : (Pi.single i (1:F) : Mask) ≠ 0 := by
    intro he
    have h := congrFun he i
    simp at h
  exact (spectral_criterion _).mp (hu _ hi hn) (coordinate_rejected i)

private theorem proper {U : Submodule F Mask} (hu : admissible U) : U < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply excludes_coordinates hu 0
  rw [he]
  exact Submodule.mem_top

/-- All admissible binary character spaces have dimension at most eight. -/
theorem maximum_rank {U : Submodule F Mask} (hu : admissible U) : finrank F U ≤ 8 := by
  have h := Submodule.finrank_lt_finrank_of_lt (proper hu)
  rw [finrank_top, finrank_pi, Fintype.card_fin] at h
  omega

private theorem coordinate_parity (i : Fin 9) (a : F) : parity (Pi.single i a) = a := by
  simp [parity, Pi.single_apply]

/-- The parity kernel attains the dimension bound. -/
theorem even_finrank : finrank F evenSpace = 8 := by
  have he : LinearMap.range parity = ⊤ :=
    LinearMap.range_eq_top.mpr fun a => ⟨Pi.single 0 a, coordinate_parity 0 a⟩
  have ht := parity.finrank_range_add_finrank_ker
  rw [he, finrank_top, finrank_self, finrank_pi, Fintype.card_fin] at ht
  unfold evenSpace
  omega

/-- Uniqueness holds in the fixed labelled coordinates. -/
theorem unique_maximum_rank {U : Submodule F Mask} (hu : admissible U)
    (hd : finrank F U = 8) : U = evenSpace := by
  obtain ⟨φ, hφ, hsub⟩ := U.exists_le_ker_of_lt_top (proper hu)
  have hker : LinearMap.ker φ < ⊤ := lt_top_iff_ne_top.mpr (mt LinearMap.ker_eq_top.mp hφ)
  have hdim := Submodule.finrank_lt_finrank_of_lt hker
  rw [finrank_top, finrank_pi, Fintype.card_fin] at hdim
  have he := Submodule.eq_of_le_of_finrank_le hsub (by omega)
  have hp : φ = parity := by
    apply (Pi.basisFun F (Fin 9)).ext
    intro i
    rw [Pi.basisFun_apply, coordinate_parity]
    have hnot : φ (Pi.single i 1) ≠ 0 := by
      intro h0
      apply excludes_coordinates hu i
      rw [he]
      exact LinearMap.mem_ker.mpr h0
    exact ((show ∀ a : F, a = 0 ∨ a = 1 by decide) _).resolve_left hnot
  rw [he, hp]
  rfl

/-- Number of characters in the extremal binary space. -/
theorem even_card : Nat.card evenSpace = 256 := by
  classical
  let e := LinearEquiv.ofFinrankEq (R := F) (↥evenSpace) (Fin 8 → F)
    (by rw [even_finrank, finrank_pi, Fintype.card_fin])
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  rfl

/-- Three independent masks pass individually and in pairs, yet fail together. -/
theorem pairwise_does_not_suffice :
    ∃ a b c : Mask, code a = 3 ∧ code b = 5 ∧ code c = 14 ∧
      passes a ∧ passes b ∧ passes c ∧ passes (a + b) ∧ passes (a + c) ∧
      passes (b + c) ∧ ¬ passes (a + b + c) ∧ a + b + c ≠ 0 := by
  refine ⟨![1,1,0,0,0,0,0,0,0], ![1,0,1,0,0,0,0,0,0], ![0,1,1,1,0,0,0,0,0], ?_⟩
  simp only [spectral_criterion]
  decide +kernel

/-- A nonzero even signing and a nonzero real vector attaining equality. -/
theorem bound_attained :
    ∃ m ∈ evenSpace, m ≠ 0 ∧ ∃ x : Fin 4 → ℝ, x ≠ 0 ∧
      (∑ i, ∑ j, (gram m i j : ℝ) * x i * x j) = 12 * ∑ i, x i ^ 2 := by
  let m : Mask := ![1,1,0,0,0,0,0,0,0]
  let x : Fin 4 → ℤ := ![1,0,1,1]
  refine ⟨m, LinearMap.mem_ker.mpr ?_, ?_, (fun i => (x i : ℝ)), ?_, ?_⟩
  · unfold m
    decide +kernel
  · unfold m
    decide +kernel
  · intro h
    have h0 := congrFun h 0
    change ((1 : ℤ) : ℝ) = 0 at h0
    norm_num at h0
  · have h : (∑ i, ∑ j, gram m i j * x i * x j) = 12 * ∑ i, x i ^ 2 := by
      unfold m x
      decide +kernel
    simpa using congrArg (fun n : ℤ => (n : ℝ)) h

private theorem code_lt (m : Mask) : code m < 512 := by
  have h₀ := ZMod.val_lt (m 0)
  have h₁ := ZMod.val_lt (m 1)
  have h₂ := ZMod.val_lt (m 2)
  have h₃ := ZMod.val_lt (m 3)
  have h₄ := ZMod.val_lt (m 4)
  have h₅ := ZMod.val_lt (m 5)
  have h₆ := ZMod.val_lt (m 6)
  have h₇ := ZMod.val_lt (m 7)
  have h₈ := ZMod.val_lt (m 8)
  unfold code
  omega

private def encode (m : Mask) : Fin 512 := ⟨code m, code_lt m⟩

private def decode (n : Fin 512) : Mask := fun i =>
  (⟨n.val / 2 ^ i.val % 2, by omega⟩ : Fin 2)

set_option maxRecDepth 4000 in
private theorem encode_decode : ∀ n : Fin 512, encode (decode n) = n := by
  decide +kernel

private theorem encode_bijective : Function.Bijective encode := by
  apply (Fintype.bijective_iff_surjective_and_card encode).mpr
  refine ⟨fun n => ⟨decode n, encode_decode n⟩, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
  rfl

set_option maxRecDepth 4000 in
/-- Exactly 495 of the 512 normalized masks obey the real spectral inequality. -/
theorem passing_card : Nat.card {m : Mask // passes m} = 495 := by
  let e : {m : Mask // passes m} ≃ {n : Fin 512 // n.val ∉ rejected} :=
    Equiv.subtypeEquiv (Equiv.ofBijective encode encode_bijective) (fun m => spectral_criterion m)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- A single negative edge at (r,c), after normalizing the first row and column.
A zero row or column index denotes an edge of the normalization tree. -/
def edgeMask (r c : Fin 4) : Mask := fun p =>
  if (r.val = 0 ∨ r.val = p.val / 3 + 1) ∧ (c.val = 0 ∨ c.val = p.val % 3 + 1)
  then 1 else 0

private theorem edge_codes : ∀ r c : Fin 4, edgeMask r c ≠ 0 ∧ code (edgeMask r c) ∈ rejected := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem codes_exhausted : ∀ k : Fin 512, k.val ∈ rejected →
    k.val = 0 ∨ ∃ r c : Fin 4, code (edgeMask r c) = k.val := by
  decide +kernel

private theorem code_injective : Function.Injective code := by
  intro m n h
  exact encode_bijective.1 (Fin.ext h)

/-- The failing signings are the zero mask and precisely the normalized one-edge flips. -/
theorem failure_iff (m : Mask) : ¬ passes m ↔ m = 0 ∨ ∃ r c : Fin 4, m = edgeMask r c := by
  rw [spectral_criterion, not_not]
  constructor
  · intro h
    rcases codes_exhausted (encode m) h with hz | ⟨r, c, he⟩
    · exact Or.inl (code_injective (show code m = code 0 from hz))
    · exact Or.inr ⟨r, c, code_injective he.symm⟩
  · rintro (rfl | ⟨r, c, rfl⟩)
    · decide +kernel
    · exact (edge_codes r c).2

/-- A character space is admissible exactly when it omits the sixteen one-edge masks. -/
theorem admissible_iff (U : Submodule F Mask) :
    admissible U ↔ ∀ r c : Fin 4, edgeMask r c ∉ U := by
  constructor
  · intro hu r c h
    exact (spectral_criterion _).mp (hu _ h (edge_codes r c).1) (edge_codes r c).2
  · intro hu m hm hn
    by_contra h
    obtain ⟨r, c, rfl⟩ := ((failure_iff m).mp h).resolve_left hn
    exact hu r c hm

/-- The extremal classification for binary character spaces in labelled coordinates. -/
theorem extremal_classification :
    admissible evenSpace ∧ finrank F evenSpace = 8 ∧ Nat.card evenSpace = 256 ∧
    ∀ U : Submodule F Mask, admissible U →
      finrank F U ≤ 8 ∧ (finrank F U = 8 ↔ U = evenSpace) := by
  refine ⟨even_admissible, even_finrank, even_card, ?_⟩
  intro U hu
  refine ⟨maximum_rank hu, unique_maximum_rank hu, ?_⟩
  rintro rfl
  exact even_finrank

end K44
