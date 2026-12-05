import OMAStatements.S_mo_312483
open OMA.S_mo_312483
open Matrix
open scoped BigOperators
namespace OMAAux_S_mo_312483
open Matrix
theorem main_aux : ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℤ), A * B = 1 → B * A = 1 →
    ∃ (a : Fin d → Fin d → ℤ) (δ : Fin d → ℤ),
      (∀ j, dualLattice A (a j) ∧ δ ⬝ᵥ a j = 1) ∧
      (∀ y, dualLattice A y ↔ ∃ c : Fin d → ℕ, y = ∑ j, (c j : ℤ) • a j)  := by
  intro d A B hAB hBA
  have hcast : ∀ (y : Fin d → ℤ) (x : Fin d → ℝ),
      (fun i => (y i : ℝ)) ⬝ᵥ (OMA.S_mo_312483.realMatrix A *ᵥ x)
        = ∑ j, (((y ᵥ* A) j : ℤ) : ℝ) * x j := by
    intro y x
    rw [Matrix.dotProduct_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    show ∑ i, (y i : ℝ) * ((A i j : ℤ) : ℝ) = ((∑ i, y i * A i j : ℤ) : ℝ)
    push_cast
    rfl
  have hdual : ∀ y : Fin d → ℤ, OMA.S_mo_312483.dualLattice A y ↔ ∀ j, 0 ≤ (y ᵥ* A) j := by
    intro y
    constructor
    · intro h j
      have := h (Pi.single j 1) (fun i => by
        rw [Pi.single_apply]
        split <;> norm_num)
      rw [hcast] at this
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      exact_mod_cast this
    · intro h x hx
      rw [hcast]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast h j) (hx j)
  have hcomb : ∀ c : Fin d → ℤ, (∑ j, c j • B j) = c ᵥ* B := by
    intro c
    funext i
    rw [Finset.sum_apply]
    rfl
  refine ⟨fun j => B j, A *ᵥ (fun _ => 1), fun j => ⟨?_, ?_⟩, fun y => ?_⟩
  · rw [hdual]
    intro k
    show 0 ≤ (B * A) j k
    rw [hBA, Matrix.one_apply]
    split <;> norm_num
  · rw [dotProduct_comm]
    show (B *ᵥ (A *ᵥ fun _ => (1 : ℤ))) j = 1
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  · have hy : (y ᵥ* A) ᵥ* B = y := by
      rw [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
    rw [hdual]
    constructor
    · intro h
      refine ⟨fun j => ((y ᵥ* A) j).toNat, ?_⟩
      have : (fun j => ((((y ᵥ* A) j).toNat : ℕ) : ℤ)) = y ᵥ* A :=
        funext fun j => Int.toNat_of_nonneg (h j)
      rw [hcomb, this, hy]
    · rintro ⟨c, hc⟩ j
      have : y = (fun j => (c j : ℤ)) ᵥ* B := by rw [hc, hcomb]
      rw [this, Matrix.vecMul_vecMul, hBA, Matrix.vecMul_one]
      exact Int.natCast_nonneg _
end OMAAux_S_mo_312483

theorem OMA.solution : type_of% @OMA.S_mo_312483.main := by exact @OMAAux_S_mo_312483.main_aux
