import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1
import Mathlib

namespace Go1

lemma core (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (he : 0 < e)
    (hd : q ∣ 1 + p ^ e) :
    (1 + p ^ e).factorization q =
      (p ^ (q - 1) - 1).factorization q + e.factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hp1 : 1 < p := hp.one_lt
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hqp : ¬ q ∣ p := by
    intro h
    have h1 : q ∣ p ^ e := dvd_pow h he.ne'
    have h2 : q ∣ 1 := (Nat.dvd_add_left h1).mp hd
    have := Nat.le_of_dvd one_pos h2
    omega
  have hpe : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp1
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hnm : ¬ q ∣ p ^ e - 1 := by
    intro h
    have h2 : q ∣ (1 + p ^ e) - (p ^ e - 1) := Nat.dvd_sub hd h
    have h3 : (1 + p ^ e) - (p ^ e - 1) = 2 := by omega
    rw [h3] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hfac : p ^ (2 * e) - 1 = (1 + p ^ e) * (p ^ e - 1) := by
    have h1 : p ^ (2 * e) = p ^ e * p ^ e := by rw [two_mul, pow_add]
    rw [h1]
    obtain ⟨k, hk⟩ : ∃ k, p ^ e = k + 1 := ⟨p ^ e - 1, by omega⟩
    rw [hk]
    have : (k + 1) * (k + 1) - 1 = (1 + (k + 1)) * (k + 1 - 1) := by
      rw [Nat.add_sub_cancel]
      have : (k + 1) * (k + 1) = (1 + (k + 1)) * k + 1 := by ring
      omega
    exact this
  have h2e : q ∣ p ^ (2 * e) - 1 := by
    rw [hfac]
    exact Dvd.dvd.mul_right hd _
  have hne : ((p : ℕ) : ZMod q) ≠ 0 := by
    intro h
    exact hqp ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hF : q ∣ p ^ (q - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hne]
    simp
  set g := Nat.gcd (2 * e) (q - 1) with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgle : g ≤ q - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hG : q ∣ p ^ g - 1 := by
    rw [hgdef, ← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd h2e hF
  obtain ⟨a, ha⟩ : g ∣ 2 * e := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ q - 1 := Nat.gcd_dvd_right _ _
  have ha0 : a ≠ 0 := by
    rintro rfl
    omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    omega
  have hpg : 1 < p ^ g := Nat.one_lt_pow hg0.ne' hp1
  have hqpg : ¬ q ∣ p ^ g := fun h => hqp (hq.dvd_of_dvd_pow h)
  have hA := padicValNat.pow_sub_pow (p := q) hodd hpg (by simpa using hG) hqpg ha0
  have hB := padicValNat.pow_sub_pow (p := q) hodd hpg (by simpa using hG) hqpg hb0
  rw [one_pow, ← pow_mul, ← ha] at hA
  rw [one_pow, ← pow_mul, ← hb] at hB
  have hqb : ¬ q ∣ b := by
    intro h
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h
    have h2 : b ≤ q - 1 := by
      rw [hb]
      exact Nat.le_mul_of_pos_left b hg0
    omega
  have hqg : ¬ q ∣ g := by
    intro h
    have h1 := Nat.le_of_dvd hg0 h
    omega
  have hq2' : ¬ q ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have vb : padicValNat q b = 0 := padicValNat.eq_zero_of_not_dvd hqb
  have vg : padicValNat q g = 0 := padicValNat.eq_zero_of_not_dvd hqg
  have v2 : padicValNat q 2 = 0 := padicValNat.eq_zero_of_not_dvd hq2'
  have vm : padicValNat q (p ^ e - 1) = 0 := padicValNat.eq_zero_of_not_dvd hnm
  have va : padicValNat q a = padicValNat q e := by
    have h1 : padicValNat q (2 * e) = padicValNat q 2 + padicValNat q e :=
      padicValNat.mul (by norm_num) he.ne'
    have h2 : padicValNat q (g * a) = padicValNat q g + padicValNat q a :=
      padicValNat.mul hg0.ne' ha0
    rw [← ha] at h2
    omega
  have vf : padicValNat q (p ^ (2 * e) - 1) =
      padicValNat q (1 + p ^ e) + padicValNat q (p ^ e - 1) := by
    rw [hfac]
    exact padicValNat.mul (by omega) (by omega)
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  omega

end Go1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1.H1 := by
  intro p q e hp hq hq2 he hd
  exact Go1.core p q e hp hq hq2 he hd
