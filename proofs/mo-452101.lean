import OMAStatements.S_mo_452101
import Mathlib

open OMA.S_mo_452101

namespace OMA.S_mo_452101.Aux

lemma key (x y : ℂ) (h1 : 1 < ‖y‖) (h2 : ‖y‖ < ‖x‖) :
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
  have ha : 1 < ‖x‖ := lt_trans h1 h2
  have ha0 : 0 < ‖x‖ := by linarith
  set a := ‖x‖ with ha_def
  set b := ‖y‖ with hb_def
  have hr0 : 0 < b / a := div_pos (by linarith) ha0
  have hr1 : b / a < 1 := (div_lt_one ha0).2 h2
  have hgeo : Summable (fun n : ℕ => (1 / (1 - b / a)) * (1 / a) * (a⁻¹) ^ n) := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one (by positivity)
    exact inv_lt_one_of_one_lt₀ ha
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hgeo
  have hpow : b ^ (n + 1) ≤ a ^ (n + 1) * (b / a) := by
    have : (b / a) ^ (n + 1) ≤ b / a := by
      calc (b / a) ^ (n + 1) = (b / a) ^ n * (b / a) := pow_succ _ _
        _ ≤ 1 * (b / a) := by
          apply mul_le_mul_of_nonneg_right (pow_le_one₀ hr0.le hr1.le) hr0.le
        _ = b / a := one_mul _
    calc b ^ (n + 1) = a ^ (n + 1) * (b / a) ^ (n + 1) := by
          rw [div_pow]; field_simp
      _ ≤ a ^ (n + 1) * (b / a) := by gcongr
  have hlow : a ^ (n + 1) * (1 - b / a) ≤ ‖x ^ (n + 1) - y ^ (n + 1)‖ := by
    have h := norm_sub_norm_le (x ^ (n + 1)) (y ^ (n + 1))
    rw [norm_pow, norm_pow] at h
    nlinarith
  have hpos : 0 < a ^ (n + 1) * (1 - b / a) := by
    have : 0 < 1 - b / a := by linarith
    positivity
  rw [norm_div, norm_one]
  calc 1 / ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ 1 / (a ^ (n + 1) * (1 - b / a)) :=
        one_div_le_one_div_of_le hpos hlow
    _ = (1 / (1 - b / a)) * (1 / a) * (a⁻¹) ^ n := by
        rw [pow_succ]; simp only [one_div, inv_pow]; field_simp

end OMA.S_mo_452101.Aux

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hne
  have hnorm : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have := Aux.key y x hx h
      refine this.congr (fun n => ?_)
      rw [norm_div, norm_div, norm_one, ← norm_neg (y ^ (n + 1) - x ^ (n + 1))]
      simp
    · exact Aux.key x y hy h
  exact ⟨hnorm.of_norm, hnorm⟩
