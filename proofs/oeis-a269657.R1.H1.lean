import OMAReductions.R_oeis_a269657_R1

-- Step oeis-a269657.R1.H1: hypothesis H1 of reduction oeis-a269657.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_oeis_a269657_R1_H1

open OMA.S_oeis_a269657 PowerSeries

private def badArr {n : ℕ} (x : Fin n) : Fin 4 → Fin (n + 1) :=
  fun k => if k.val % 2 = 0 then x.castSucc else x.succ

private lemma badArr_inj {n : ℕ} : Function.Injective (@badArr n) := by
  intro x y h
  have h0 := congrFun h 0
  simp only [badArr, Fin.val_zero, Nat.zero_mod, ↓reduceIte] at h0
  exact Fin.castSucc_injective n h0

private lemma a_eq_int (n : ℕ) : (a n : ℤ) = ((n : ℤ) + 1) ^ 4 - (n : ℤ) := by
  have hbad : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) =>
      repeated (fun i => (v i : ℕ))) = Finset.univ.image (@badArr n) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, j, hij, h0, h1, hstep⟩
      fin_cases i <;> fin_cases j <;> dsimp [Fin.castSucc, Fin.succ] at hij h0 h1 hstep
      · exact (lt_irrefl _ hij).elim
      · omega
      · have hv0 : (v 0).val < n := by have := (v 1).isLt; omega
        refine ⟨⟨(v 0).val, hv0⟩, ?_⟩
        funext k
        fin_cases k <;> apply Fin.ext <;> dsimp [badArr, Fin.castSucc, Fin.succ] <;> omega
      · exact ((by decide : ¬ ((1 : Fin 3) < 0)) hij).elim
      · exact (lt_irrefl _ hij).elim
      · omega
      · exact ((by decide : ¬ ((2 : Fin 3) < 0)) hij).elim
      · exact ((by decide : ¬ ((2 : Fin 3) < 1)) hij).elim
      · exact (lt_irrefl _ hij).elim
    · rintro ⟨x, rfl⟩
      refine ⟨0, 2, by decide, ?_, ?_, ?_⟩ <;>
        simp [badArr, Fin.castSucc, Fin.succ]
  have hcard_bad : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) =>
      repeated (fun i => (v i : ℕ))).card = n := by
    rw [hbad, Finset.card_image_of_injective _ badArr_inj, Finset.card_fin]
  have htotal : a n + n = (n + 1) ^ 4 := by
    unfold a
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4 → Fin (n + 1))))
      (p := fun v => repeated (fun i => (v i : ℕ)))
    have huniv : (Finset.univ : Finset (Fin 4 → Fin (n + 1))).card = (n + 1) ^ 4 := by
      simp [Fintype.card_pi]
    omega
  have htotal_z : (a n : ℤ) + (n : ℤ) = ((n : ℤ) + 1) ^ 4 := by exact_mod_cast htotal
  omega

private lemma coeff_mul_X_pow_mk (f : ℕ → ℤ) (m k : ℕ) :
    PowerSeries.coeff k (PowerSeries.mk f * (PowerSeries.X : PowerSeries ℤ) ^ m) =
      if m ≤ k then f (k - m) else 0 := by
  rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]

private lemma coeff_X_pow_int (m k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℤ) ^ m) = if k = m then 1 else 0 := by
  rw [PowerSeries.coeff_X_pow]

end OMA.Proof_oeis_a269657_R1_H1

theorem OMA.solution : OMA.R_oeis_a269657_R1.H1 := by
  unfold OMA.R_oeis_a269657_R1.H1
  open OMA.S_oeis_a269657 PowerSeries OMA.Proof_oeis_a269657_R1_H1 in
  have hlhs : mk (fun n => (a n : ℤ)) * (1 - X) ^ 5 =
      mk (fun n => (a n : ℤ)) * X ^ 0 -
      C (5 : ℤ) * (mk (fun n => (a n : ℤ)) * X ^ 1) +
      C (10 : ℤ) * (mk (fun n => (a n : ℤ)) * X ^ 2) -
      C (10 : ℤ) * (mk (fun n => (a n : ℤ)) * X ^ 3) +
      C (5 : ℤ) * (mk (fun n => (a n : ℤ)) * X ^ 4) -
      mk (fun n => (a n : ℤ)) * X ^ 5 := by
    simp only [map_ofNat, pow_zero]
    ring
  rw [hlhs]
  have hrhs : (1 + 10 * X + 14 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (14 : ℤ) * X ^ 2 -
      C (2 : ℤ) * X ^ 3 + C (1 : ℤ) * X ^ 4 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one]
    ring
  rw [hrhs]
  ext k
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, coeff_mul_X_pow_mk, PowerSeries.coeff_X_pow]
  by_cases hk : k < 5
  · interval_cases k <;> simp only [a_eq_int] <;> norm_num
  · simp only [show 0 ≤ k by omega, show 1 ≤ k by omega, show 2 ≤ k by omega,
      show 3 ≤ k by omega, show 4 ≤ k by omega, show 5 ≤ k by omega, ↓reduceIte,
      show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
      show k ≠ 3 by omega, show k ≠ 4 by omega, a_eq_int]
    have e0 : ((k - 0 : ℕ) : ℤ) = (k : ℤ) := by omega
    have e1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have e2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    have e3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
    have e4 : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
    have e5 : ((k - 5 : ℕ) : ℤ) = (k : ℤ) - 5 := by omega
    rw [e0, e1, e2, e3, e4, e5]
    ring
