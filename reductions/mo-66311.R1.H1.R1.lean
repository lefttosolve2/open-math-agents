import OMAReductions.R_mo_66311_R1

/-! A finite partition-matrix reduction for the homogeneous problem. -/

namespace OMA.R_mo_66311_R1_H1_R1

noncomputable section

open scoped BigOperators
open Polynomial

/-- The coefficient of degree d counts fixed multisets. A cycle of length r
contributes the geometric series truncated after its d-th power. -/
def H1 : Prop :=
  ∀ (k : ℕ) (μ : Nat.Partition k) (σ : Equiv.Perm (Fin k)),
    σ.cycleType = μ.parts.filter (2 ≤ ·) → ∀ d : ℕ,
    ((Finset.univ : Finset (Sym (Fin k) d)).filter
      (fun s => Sym.map σ s = s)).card =
    (μ.parts.map (fun r => ∑ j ∈ Finset.range (d + 1),
      (X : ℕ[X]) ^ (r * j))).prod.coeff d

/-- The explicit square matrix has evaluation classes as rows and homogeneous
monomials as columns. Its entries use only partition data. -/
def H2 : Prop :=
  ∀ k : ℕ, Matrix.det (Matrix.of fun (μ shape : Nat.Partition k) => (shape.parts.map (fun d =>
    (((μ.parts.map (fun r => ∑ j ∈ Finset.range (d + 1),
      (X : ℕ[X]) ^ (r * j))).prod.coeff d : ℕ) : ℂ))).prod :
      Matrix (Nat.Partition k) (Nat.Partition k) ℂ) ≠ 0

/-- Every partition supplies a test permutation; mathlib's cycleType omits fixed points. -/
theorem exists_test_permutation {k : ℕ} (μ : Nat.Partition k) :
    ∃ σ : Equiv.Perm (Fin k), σ.cycleType = μ.parts.filter (2 ≤ ·) := by
  apply (Equiv.Perm.exists_with_cycleType_iff (Fin k)).2
  constructor
  · rw [Fintype.card_fin]
    calc
      _ ≤ μ.parts.sum := by
        have h := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) μ.parts)
        rw [Multiset.sum_add] at h
        omega
      _ = k := μ.parts_sum
  · intro a ha
    exact (Multiset.mem_filter.mp ha).2

theorem main : H1 → H2 → OMA.R_mo_66311_R1.H1 := by
  classical
  intro heval hdet k
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcolumns := Matrix.linearIndependent_cols_of_det_ne_zero (hdet k)
  rw [Fintype.linearIndependent_iff] at hcolumns
  apply hcolumns c _ i
  ext μ
  obtain ⟨σ, hσ⟩ := exists_test_permutation μ
  have heq := congrFun hc σ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heq ⊢
  simpa only [Matrix.col, Matrix.transpose_apply, Matrix.of_apply, heval k μ σ hσ] using heq

/-- Under the cycle-index identity, nonsingularity is also necessary. -/
theorem nonsingularity_iff (heval : H1) : H2 ↔ OMA.R_mo_66311_R1.H1 := by
  refine ⟨main heval, ?_⟩
  intro hind k
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit, Fintype.linearIndependent_iff]
  intro c hc i
  have hindk := hind k
  rw [Fintype.linearIndependent_iff] at hindk
  apply hindk c _ i
  ext σ
  let μ : Nat.Partition k := ⟨σ.partition.parts, σ.partition.parts_pos,
    σ.partition.parts_sum.trans (Fintype.card_fin k)⟩
  have hσ : σ.cycleType = μ.parts.filter (2 ≤ ·) :=
    Equiv.Perm.filter_parts_partition_eq_cycleType.symm
  have heq := congrFun hc μ
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.col, Matrix.transpose_apply, Matrix.of_apply, heval k μ σ hσ] using heq

end

end OMA.R_mo_66311_R1_H1_R1
