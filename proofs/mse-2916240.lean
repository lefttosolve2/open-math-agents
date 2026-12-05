import OMAStatements.S_mse_2916240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2916240.main := by
  intro a b n ha hb hn hab hnot hp
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hm1 : m ≠ 1 := fun h => hnot ⟨e, by rw [h, mul_one]⟩
  have hm3 : 3 ≤ m := by
    obtain ⟨j, rfl⟩ := hm
    omega
  have he : 2 ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have hca : a ≤ a ^ 2 ^ e := le_self_pow₀ ha he
  have hdb : b ≤ b ^ 2 ^ e := le_self_pow₀ hb he
  rw [pow_mul, pow_mul] at hp
  have hdvd := hm.nat_add_dvd_pow_add_pow (a ^ 2 ^ e) (b ^ 2 ^ e)
  generalize a ^ 2 ^ e = c at hca hp hdvd
  generalize b ^ 2 ^ e = d at hdb hp hdvd
  have hc1 : c ≤ c ^ m := le_self_pow₀ (by omega) (by omega)
  have hd1 : d ≤ d ^ m := le_self_pow₀ (by omega) (by omega)
  have hlt : c + d < c ^ m + d ^ m := by
    rcases Nat.lt_or_ge 1 c with h2 | h2
    · have : c ^ 1 < c ^ m := pow_lt_pow_right₀ h2 (by omega)
      rw [pow_one] at this
      linarith
    · have h3 : 1 < d := by omega
      have : d ^ 1 < d ^ m := pow_lt_pow_right₀ h3 (by omega)
      rw [pow_one] at this
      linarith
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
  · linarith
  · linarith
