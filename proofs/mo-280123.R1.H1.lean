import OMAReductions.R_mo_280123_R1

open OMA.R_mo_280123_R1

theorem OMA.solution : OMA.R_mo_280123_R1.H1 := by
  rintro m n k hm hn ⟨a,b,ha,hb,rfl,hp,hp2⟩
  let d := (a+b).gcd (m+n)
  have hda : d ∣ a+b := Nat.gcd_dvd_left _ _
  have hdm : d ∣ m+n := Nat.gcd_dvd_right _ _
  have hab : (a : ZMod d) + b = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hda
  have hmn : (m : ZMod d) + n = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hdm
  have hd : d ∣ m*a^2+n*b^2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have e : (b : ZMod d) = -(a : ZMod d) := eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hab)
    rw [e]
    linear_combination (a : ZMod d)^2 * hmn
  have hma : a^2 ≤ m*a^2 := Nat.le_mul_of_pos_left _ hm
  have hnb : b^2 ≤ n*b^2 := Nat.le_mul_of_pos_left _ hn
  have hgt : a+b < m*a^2+n*b^2 := by
    by_cases aa : a = 1
    · by_cases bb : b = 1
      · omega
      · nlinarith [Nat.mul_le_mul_left b (show 2 ≤ b by omega)]
    · nlinarith [Nat.mul_le_mul_left a (show 2 ≤ a by omega)]
  have hle : d ≤ a+b := Nat.le_of_dvd (by omega) hda
  exact (hp.eq_one_or_self_of_dvd d hd).resolve_right (ne_of_lt (lt_of_le_of_lt hle hgt))
