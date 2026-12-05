import OMAStatements.S_mo_312483

open OMA.S_mo_312483

namespace OMA.P_mo_312483

open Matrix

lemma dual_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (y : Fin d → ℤ) :
    dualLattice A y ↔ ∀ j, 0 ≤ (y ᵥ* A) j := by
  have key : ∀ x : Fin d → ℝ, (fun i => (y i : ℝ)) ⬝ᵥ (realMatrix A *ᵥ x)
      = ∑ j, (((y ᵥ* A) j : ℤ) : ℝ) * x j := by
    intro x
    simp only [dotProduct, mulVec, vecMul, realMatrix, Matrix.map_apply, Int.coe_castRingHom,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  constructor
  · intro h j
    have := h (Pi.single j 1) (by
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij])
    rw [key] at this
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    exact_mod_cast this
  · intro h x hx
    rw [key]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast h j) (hx j)

theorem sol : type_of% @OMA.S_mo_312483.main := by
  intro d A B hAB hBA
  refine ⟨fun j => B j, A *ᵥ 1, ?_, ?_⟩
  · intro j
    constructor
    · rw [dual_iff]
      intro k
      have : (B j) ᵥ* A = (B * A) j := by
        ext k; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
      rw [this, hBA]
      by_cases h : j = k
      · subst h; simp
      · simp [h]
    · have : (A *ᵥ 1) ⬝ᵥ B j = ((B * A) *ᵥ 1) j := by
        rw [dotProduct_comm, ← Matrix.mulVec_mulVec]
        rfl
      rw [this, hBA]
      simp
  · intro y
    rw [dual_iff]
    have expand : ∀ c : Fin d → ℤ, (∑ j, c j • (fun i => B j i)) = c ᵥ* B := by
      intro c
      ext i
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    constructor
    · intro h
      refine ⟨fun j => ((y ᵥ* A) j).toNat, ?_⟩
      have hc : (fun j => (((y ᵥ* A) j).toNat : ℤ)) = y ᵥ* A := by
        ext j; exact Int.toNat_of_nonneg (h j)
      have := expand (fun j => (((y ᵥ* A) j).toNat : ℤ))
      rw [this, hc, Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
    · rintro ⟨c, rfl⟩ j
      have := expand (fun j => (c j : ℤ))
      rw [this, Matrix.vecMul_vecMul, hBA, Matrix.vecMul_one]
      exact Int.natCast_nonneg _

end OMA.P_mo_312483

theorem OMA.solution : type_of% @OMA.S_mo_312483.main := OMA.P_mo_312483.sol
