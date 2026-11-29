import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2.H2 := by
  have zmod_ne_one : ∀ {p c : ℕ}, 1 < c → c < p → ((c : ℕ) : ZMod p) ≠ 1 := by
    intro p c h1 h2 heq
    have hdvd : p ∣ c - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_one, heq, sub_self]
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hpr : Nat.Prime 354689 := by
    refine lucas_primality 354689 (3 : ZMod 354689) ?_ (fun q hq hd => ?_)
    · rw [show 354689 - 1 = 354688 from by norm_num]
      reduce_mod_char
    · have e : 354689 - 1 = [2 ^ 7, 17 ^ 1, 163 ^ 1].prod := by norm_num
      rw [e] at hd
      obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
        subst h1
        rw [show (354689 - 1) / 2 = 177344 from by norm_num]
        have h2 : (3 : ZMod 354689) ^ 177344 = ((354688 : ℕ) : ZMod 354689) := by
          push_cast; reduce_mod_char
        rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
        subst h1
        rw [show (354689 - 1) / 17 = 20864 from by norm_num]
        have h2 : (3 : ZMod 354689) ^ 20864 = ((325818 : ℕ) : ZMod 354689) := by
          push_cast; reduce_mod_char
        rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
        subst h1
        rw [show (354689 - 1) / 163 = 2176 from by norm_num]
        have h2 : (3 : ZMod 354689) ^ 2176 = ((145093 : ℕ) : ZMod 354689) := by
          push_cast; reduce_mod_char
        rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
  have hdvd : 354689 ∣ 16 ^ 17 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h1 : (16 : ZMod 354689) ^ 17 = ((354688 : ℕ) : ZMod 354689) := by
      reduce_mod_char
    rw [h1]
    have h2 : (((354688 : ℕ) : ZMod 354689) + ((1 : ℕ) : ZMod 354689)) = ((354689 : ℕ) : ZMod 354689) := by
      rw [← Nat.cast_add]
    simpa using h2.trans (ZMod.natCast_self 354689)
  exact ⟨hpr, by norm_num, hdvd⟩
