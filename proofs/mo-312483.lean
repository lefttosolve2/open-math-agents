import OMAStatements.S_mo_312483

/-!
# Proof of MathOverflow 312483

We prove that if `A` and `B` are inverse `d × d` integer matrices (`A * B = 1` and `B * A = 1`),
then the dual lattice cone `dualLattice A` is generated over `ℕ` by the rows `a j := B j` of `B`,
and the grading vector `δ := fun i => ∑ k, A i k` satisfies `δ ⬝ᵥ a j = 1` for every `j`.
-/

namespace OMA.P_mo_312483

open Matrix
open scoped BigOperators

private lemma dot_realMatrix_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (y : Fin d → ℤ) (x : Fin d → ℝ) :
    (fun i => (y i : ℝ)) ⬝ᵥ (OMA.S_mo_312483.realMatrix A *ᵥ x) =
      ∑ j, ((∑ i, y i * A i j : ℤ) : ℝ) * x j := by
  simp only [dotProduct, mulVec, OMA.S_mo_312483.realMatrix, Matrix.map_apply,
    Int.coe_castRingHom, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma single_nonneg {d : ℕ} (j : Fin d) :
    ∀ i : Fin d, (0 : ℝ) ≤ Pi.single (M := fun _ : Fin d => ℝ) j 1 i := by
  intro i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

private lemma dot_realMatrix_single {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (y : Fin d → ℤ) (j : Fin d) :
    (fun i => (y i : ℝ)) ⬝ᵥ (OMA.S_mo_312483.realMatrix A *ᵥ Pi.single j 1) =
      ((∑ i, y i * A i j : ℤ) : ℝ) := by
  rw [dot_realMatrix_eq]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end OMA.P_mo_312483

/-- Affirmative proof of `OMA.S_mo_312483.main` using the rows of `B` and row-sums of `A`. -/
theorem OMA.solution : type_of% @OMA.S_mo_312483.main := by
  intro d A B hAB hBA
  let a : Fin d → Fin d → ℤ := fun j i => B j i
  let δ : Fin d → ℤ := fun i => ∑ k, A i k
  have h_row_mul : ∀ j k : Fin d, (∑ i, a j i * A i k) = if j = k then 1 else 0 := by
    intro j k
    change (B * A) j k = (1 : Matrix (Fin d) (Fin d) ℤ) j k
    rw [hBA]
  have ha_dual : ∀ j, OMA.S_mo_312483.dualLattice A (a j) := by
    intro j x hx
    rw [OMA.P_mo_312483.dot_realMatrix_eq]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [h_row_mul j k]
    by_cases hjk : j = k
    · subst hjk
      simp [hx j]
    · simp [hjk]
  have hδ : ∀ j, δ ⬝ᵥ a j = 1 := by
    intro j
    calc
      δ ⬝ᵥ a j = ∑ i, (∑ k, A i k) * B j i := rfl
      _ = ∑ i, ∑ k, B j i * A i k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = ∑ k, ∑ i, B j i * A i k := Finset.sum_comm
      _ = ∑ k, (B * A) j k := rfl
      _ = ∑ k, (1 : Matrix (Fin d) (Fin d) ℤ) j k := by rw [hBA]
      _ = 1 := by simp [Matrix.one_apply]
  refine ⟨a, δ, fun j => ⟨ha_dual j, hδ j⟩, fun y => ⟨?_, ?_⟩⟩
  · intro hy
    have hcoeff_nonneg : ∀ j : Fin d, 0 ≤ ∑ i, y i * A i j := by
      intro j
      have h0 := hy (Pi.single j 1) (OMA.P_mo_312483.single_nonneg j)
      rw [OMA.P_mo_312483.dot_realMatrix_single] at h0
      exact_mod_cast h0
    refine ⟨fun j => (∑ i, y i * A i j).toNat, ?_⟩
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h_toNat : ∀ j, (((∑ k, y k * A k j).toNat : ℕ) : ℤ) = ∑ k, y k * A k j :=
      fun j => Int.toNat_of_nonneg (hcoeff_nonneg j)
    calc
      y i = ∑ k, y k * (1 : Matrix (Fin d) (Fin d) ℤ) k i := by
        simp [Matrix.one_apply]
      _ = ∑ k, y k * (A * B) k i := by rw [hAB]
      _ = ∑ k, ∑ j, y k * (A k j * B j i) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ j, ∑ k, (y k * A k j) * B j i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j, (∑ k, y k * A k j) * B j i := by
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j, (((∑ k, y k * A k j).toNat : ℕ) : ℤ) * a j i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h_toNat j]
  · rintro ⟨c, rfl⟩ x hx
    rw [OMA.P_mo_312483.dot_realMatrix_eq]
    refine Finset.sum_nonneg fun k _ => ?_
    have hinner : ∑ i, (∑ j, (c j : ℤ) • a j) i * A i k =
        ∑ j, (c j : ℤ) * ∑ i, a j i * A i k := by
      calc
        ∑ i, (∑ j, (c j : ℤ) • a j) i * A i k
            = ∑ i, ∑ j, ((c j : ℤ) * a j i) * A i k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        _ = ∑ j, ∑ i, (c j : ℤ) * (a j i * A i k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
        _ = ∑ j, (c j : ℤ) * ∑ i, a j i * A i k := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hinner]
    have hsum_nonneg : 0 ≤ ∑ j, (c j : ℤ) * ∑ i, a j i * A i k := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) ?_
      rw [h_row_mul j k]
      split_ifs <;> omega
    exact mul_nonneg (Int.cast_nonneg hsum_nonneg) (hx k)
