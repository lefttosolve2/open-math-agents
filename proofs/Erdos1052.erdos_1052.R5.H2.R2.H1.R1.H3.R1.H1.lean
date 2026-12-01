import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1
import Mathlib

namespace Go1

lemma not_dvd_succ (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpq : p ≤ q) : ¬ q ∣ p + 1 := by
  intro h
  have hle : q ≤ p + 1 := Nat.le_of_dvd (by omega) h
  obtain ⟨a, ha⟩ := hp.eq_two_or_odd'.resolve_left hp2
  obtain ⟨b, hb⟩ := hq.eq_two_or_odd'.resolve_left hq2
  have hqp : q = p := by omega
  subst hqp
  have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp h
  exact hq.one_lt.ne' (Nat.dvd_one.mp h1)

lemma fermat_red (p q e : ℕ) (hq : q.Prime) (he : Odd e)
    (h : q ∣ 1 + p ^ e) : q ∣ 1 + p ^ Nat.gcd e (q - 1) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h1 : ((1 + p ^ e : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h1
  have hx : (-(p : ZMod q)) ^ e = 1 := by
    rw [Odd.neg_pow he]
    linear_combination -h1
  have hne : (-(p : ZMod q)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow he.pos.ne'] at hx
    exact zero_ne_one hx
  have hf : (-(p : ZMod q)) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hg : (-(p : ZMod q)) ^ (Nat.gcd e (q - 1)) = 1 := pow_gcd_eq_one.mpr ⟨hx, hf⟩
  have hgodd : Odd (Nat.gcd e (q - 1)) := Odd.of_dvd_nat he (Nat.gcd_dvd_left _ _)
  rw [Odd.neg_pow hgodd] at hg
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -hg

lemma lte (p q g m : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hm : Odd m) (hgq : g ∣ q - 1)
    (hg0 : g ≠ 0) (h : q ∣ 1 + p ^ g) :
    padicValNat q (1 + p ^ (g * m)) = padicValNat q (1 + p ^ g) + padicValNat q (g * m) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := hq.eq_two_or_odd'.resolve_left hq2
  have hnd : ¬ q ∣ p ^ g := by
    intro hd
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_left hd).mpr h
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  have hlte := padicValNat.pow_add_pow hqodd (x := p ^ g) (y := 1)
    (by rwa [add_comm]) hnd hm
  rw [one_pow, ← pow_mul] at hlte
  have hqg : ¬ q ∣ g := by
    intro hd
    have h2 : q ∣ q - 1 := hd.trans hgq
    have h3 := Nat.le_of_dvd (by have := hq.two_le; omega) h2
    have := hq.two_le
    omega
  have hm0 : m ≠ 0 := hm.pos.ne'
  rw [padicValNat.mul hg0 hm0, padicValNat.eq_zero_of_not_dvd hqg, zero_add,
    add_comm 1 (p ^ (g * m)), add_comm 1 (p ^ g)]
  exact hlte

end Go1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1.H1 := by
  intro p q e hp hp2 hq hq2 hpq he
  haveI : Fact q.Prime := ⟨hq⟩
  have hA := Go1.not_dvd_succ p q hp hp2 hq hq2 hpq
  have hdvd : p + 1 ∣ 1 + p ^ e := by
    have h0 := he.nat_add_dvd_pow_add_pow p 1
    rwa [one_pow, add_comm (p ^ e) 1] at h0
  simp only [Nat.factorization_def _ hq]
  rw [padicValNat.div_of_dvd hdvd, padicValNat.eq_zero_of_not_dvd hA, Nat.sub_zero]
  by_cases h : q ∣ 1 + p ^ Nat.gcd e (q - 1)
  · rw [if_pos h]
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_left e (q - 1)
    have hmodd : Odd m := by
      have he' := he
      rw [hm] at he'
      exact (Nat.odd_mul.mp he').2
    have key := Go1.lte p q (Nat.gcd e (q - 1)) m hq hq2 hmodd (Nat.gcd_dvd_right _ _)
      (Nat.gcd_pos_of_pos_left _ he.pos).ne' h
    rw [← hm] at key
    exact key
  · rw [if_neg h, add_zero, padicValNat.eq_zero_of_not_dvd h,
      padicValNat.eq_zero_of_not_dvd (fun h' => h (Go1.fermat_red p q e hq he h'))]
