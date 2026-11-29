import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H1_R1
import Mathlib
namespace Go1

theorem key (a q : ℕ) (hq : q.Prime) (ha : 0 < a) (hlt : 2 * a < q) (hdvd : q ∣ 1 + 2 ^ a) :
    ∃ d : ℕ, d ∣ a ∧ q ∣ 1 + 2 ^ d ∧ (∀ j < d, ¬ q ∣ 1 + 2 ^ j) ∧
      (1 + 2 ^ a).factorization q = (1 + 2 ^ d).factorization q ∧ Odd (a / d) := by
  classical
  have hex : ∃ j, q ∣ 1 + 2 ^ j := ⟨a, hdvd⟩
  have hdd : q ∣ 1 + 2 ^ (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ¬ q ∣ 1 + 2 ^ j := fun j hj => Nat.find_min hex hj
  have hdle : Nat.find hex ≤ a := Nat.find_min' hex hdvd
  generalize Nat.find hex = d at hdd hmin hdle
  have hq3 : 3 ≤ q := by omega
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hdd
      have := Nat.le_of_dvd (by norm_num) hdd
      norm_num at this
      omega
    · exact h0
  have : Fact q.Prime := ⟨hq⟩
  have hz : ∀ j, q ∣ 1 + 2 ^ j ↔ (2 : ZMod q) ^ j = -1 := by
    intro j
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  have hD : (2 : ZMod q) ^ d = -1 := (hz d).1 hdd
  have hA : (2 : ZMod q) ^ a = -1 := (hz a).1 hdvd
  have hsplit : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have hrlt : a % d < d := Nat.mod_lt a hdpos
  have hA' : (-1 : ZMod q) ^ (a / d) * 2 ^ (a % d) = -1 := by
    rw [← hD, ← pow_mul, ← pow_add, ← hsplit]
    rw [hD]; exact hA
  have hodd : Odd (a / d) := by
    by_contra hne
    have hev : Even (a / d) := Nat.not_odd_iff_even.mp hne
    rw [hev.neg_one_pow, one_mul] at hA'
    exact hmin _ hrlt ((hz _).2 hA')
  have hr1 : (2 : ZMod q) ^ (a % d) = 1 := by
    rw [hodd.neg_one_pow] at hA'
    linear_combination -hA'
  have hr0 : a % d = 0 := by
    by_contra hne
    have hpos : 0 < a % d := Nat.pos_of_ne_zero hne
    have h2 : (2 : ZMod q) ^ (d - a % d) = -1 := by
      have h3 : (2 : ZMod q) ^ (d - a % d) * 2 ^ (a % d) = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hrlt.le]; exact hD
      rw [hr1, mul_one] at h3
      exact h3
    exact hmin _ (by omega) ((hz _).2 h2)
  have hda : d ∣ a := Nat.dvd_of_mod_eq_zero hr0
  refine ⟨d, hda, hdd, hmin, ?_, hodd⟩
  have hak : a = d * (a / d) := (Nat.mul_div_cancel' hda).symm
  have hkpos : 0 < a / d := hodd.pos
  have hkle : a / d ≤ a := Nat.div_le_self a d
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hx : ¬ q ∣ 2 ^ d := by
    intro h
    have h2 : q ∣ 2 := hq.dvd_of_dvd_pow h
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hxy : q ∣ 2 ^ d + 1 := by rw [add_comm]; exact hdd
  have hlte := padicValNat.pow_add_pow (p := q) hqodd hxy hx hodd
  have hk0 : padicValNat q (a / d) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have := Nat.le_of_dvd hkpos h
    omega
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  have e1 : 1 + 2 ^ a = (2 ^ d) ^ (a / d) + 1 ^ (a / d) := by
    rw [← pow_mul, ← hak, one_pow, add_comm]
  rw [e1, hlte, hk0, add_zero, add_comm]

end Go1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H1_R1.H1 := by
  intro a q hq ha hlt hdvd
  exact Go1.key a q hq ha hlt hdvd
