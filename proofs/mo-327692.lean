import OMAStatements.S_mo_327692
import Mathlib

namespace OMA.H327692

open OMA.S_mo_327692

def cnt (N : ℕ) (g : DihedralGroup 3) : ℕ :=
  (Finset.univ.filter fun w : Fin N → Fin 2 => (List.ofFn fun i => gen (w i)).prod = g).card

theorem cnt_succ (N : ℕ) (g : DihedralGroup 3) :
    cnt (N + 1) g = cnt N ((gen 0)⁻¹ * g) + cnt N ((gen 1)⁻¹ * g) := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N + 1) => Fin 2))]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons, eq_inv_mul_iff_mul_eq]

theorem cnt_zero (g : DihedralGroup 3) : cnt 0 g = if g = 1 then 1 else 0 := by
  unfold cnt
  simp only [List.ofFn_zero, List.prod_nil]
  by_cases h : g = 1
  · subst h
    simp
  · have h' : ¬ (1 : DihedralGroup 3) = g := fun e => h e.symm
    simp [h, h']

theorem key (N : ℕ) :
    6 * (cnt N 1 : ℤ) = (2 ^ N + 2) * (1 + (-1) ^ N) ∧
    6 * (cnt N (DihedralGroup.r 1) : ℤ) = (2 ^ N - 1) * (1 + (-1) ^ N) ∧
    6 * (cnt N (DihedralGroup.r 2) : ℤ) = (2 ^ N - 1) * (1 + (-1) ^ N) ∧
    6 * (cnt N (DihedralGroup.sr 0) : ℤ) = (2 ^ N + 1) * (1 - (-1) ^ N) ∧
    6 * (cnt N (DihedralGroup.sr 1) : ℤ) = (2 ^ N + 1) * (1 - (-1) ^ N) ∧
    6 * (cnt N (DihedralGroup.sr 2) : ℤ) = (2 ^ N - 2) * (1 - (-1) ^ N) := by
  induction N with
  | zero =>
    simp only [cnt_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ N ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have e1 : (gen 0)⁻¹ * 1 = DihedralGroup.sr 0 := by decide
    have e2 : (gen 1)⁻¹ * 1 = DihedralGroup.sr 1 := by decide
    have e3 : (gen 0)⁻¹ * DihedralGroup.r 1 = DihedralGroup.sr 1 := by decide
    have e4 : (gen 1)⁻¹ * DihedralGroup.r 1 = DihedralGroup.sr 2 := by decide
    have e5 : (gen 0)⁻¹ * DihedralGroup.r 2 = DihedralGroup.sr 2 := by decide
    have e6 : (gen 1)⁻¹ * DihedralGroup.r 2 = DihedralGroup.sr 0 := by decide
    have e7 : (gen 0)⁻¹ * DihedralGroup.sr 0 = 1 := by decide
    have e8 : (gen 1)⁻¹ * DihedralGroup.sr 0 = DihedralGroup.r 2 := by decide
    have e9 : (gen 0)⁻¹ * DihedralGroup.sr 1 = DihedralGroup.r 1 := by decide
    have e10 : (gen 1)⁻¹ * DihedralGroup.sr 1 = 1 := by decide
    have e11 : (gen 0)⁻¹ * DihedralGroup.sr 2 = DihedralGroup.r 2 := by decide
    have e12 : (gen 1)⁻¹ * DihedralGroup.sr 2 = DihedralGroup.r 1 := by decide
    simp only [cnt_succ, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, Nat.cast_add, pow_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h4 + h5
    · linear_combination h5 + h6
    · linear_combination h6 + h4
    · linear_combination h1 + h3
    · linear_combination h2 + h1
    · linear_combination h3 + h2

theorem cnt_one (N : ℕ) : (cnt N 1 : ℚ) = if Even N then (2 ^ N + 2) / 3 else 0 := by
  have h := (key N).1
  have hq : 6 * (cnt N 1 : ℚ) = (2 ^ N + 2) * (1 + (-1) ^ N) := by exact_mod_cast h
  by_cases hN : Even N
  · rw [if_pos hN]
    rw [hN.neg_one_pow] at hq
    linarith
  · rw [if_neg hN]
    rw [(Nat.not_even_iff_odd.mp hN).neg_one_pow] at hq
    linarith

theorem inv1 : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ =
    PowerSeries.mk (fun n : ℕ => if Even n then (1 : ℚ) else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  rcases n with _ | _ | k
  · simp
  · simp
  · have h2 : 2 ≤ k + 1 + 1 := by omega
    have h3 : k + 1 + 1 - 2 = k := by omega
    have h4 : Even (k + 1 + 1) ↔ Even k := by
      rw [Nat.even_add_one, Nat.even_add_one, not_not]
    simp only [if_pos h2, h3, PowerSeries.coeff_mk, h4]
    simp

theorem inv2 : (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ =
    PowerSeries.mk (fun n : ℕ => if Even n then (2 : ℚ) ^ n else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  have h4 : (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) := (map_ofNat PowerSeries.C 4).symm
  ext n
  rw [mul_sub, mul_one, map_sub, h4, mul_left_comm, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases n with _ | _ | k
  · simp
  · simp
  · have h2 : 2 ≤ k + 1 + 1 := by omega
    have h3 : k + 1 + 1 - 2 = k := by omega
    have h5 : Even (k + 1 + 1) ↔ Even k := by
      rw [Nat.even_add_one, Nat.even_add_one, not_not]
    simp only [if_pos h2, h3, PowerSeries.coeff_mk, h5]
    by_cases hk : Even k
    · simp only [if_pos hk]
      simp
      ring
    · simp only [if_neg hk]
      simp

end OMA.H327692

open OMA.H327692 in
theorem OMA.solution : type_of% @OMA.S_mo_327692.main := by
  rw [inv1, inv2]
  ext N
  have hc := cnt_one N
  unfold cnt at hc
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, two_mul, map_add, map_add,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, hc]
  by_cases hN : Even N
  · simp only [if_pos hN]
    ring
  · simp only [if_neg hN]
    ring
