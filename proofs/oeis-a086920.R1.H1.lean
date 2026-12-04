import OMAReductions.R_oeis_a086920_R1
import Mathlib

namespace OeisA086920R1H1
private def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    let h := powMod a ((e + 1) / 2) m
    let h2 := (h * h) % m
    if (e + 1) % 2 = 1 then (h2 * a) % m else h2
termination_by e => e

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 => simp [powMod]
    | e + 1 =>
      unfold powMod
      rw [ih ((e + 1) / 2) (by omega)]
      have hdiv : 2 * ((e + 1) / 2) + (e + 1) % 2 = e + 1 := Nat.div_add_mod (e + 1) 2
      split_ifs with hodd
      · have hexp : e + 1 = (e + 1) / 2 + (e + 1) / 2 + 1 := by omega
        conv_rhs => rw [hexp, pow_succ, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hexp : e + 1 = (e + 1) / 2 + (e + 1) / 2 := by omega
        conv_rhs => rw [hexp, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]


private lemma prime_33333331 : Nat.Prime 33333331 := by
  by_contra hnp
  set r := (33333331 : ℕ).minFac
  have hr : r.Prime := Nat.minFac_prime (by decide)
  haveI : Fact r.Prime := ⟨hr⟩
  have hrdvd : r ∣ 33333331 := Nat.minFac_dvd 33333331
  have hrsq : r ^ 2 ≤ 33333331 := Nat.minFac_sq_le_self (by decide) hnp
  have hferm : powMod 2 33333330 33333331 = 1 := by decide +kernel
  have hgcd1 : Nat.gcd (powMod 2 (33333330 / 4649) 33333331 - 1) 33333331 = 1 := by decide +kernel
  have hgcd2 : Nat.gcd (powMod 2 (33333330 / 239) 33333331 - 1) 33333331 = 1 := by decide +kernel
  have hpos1 : 1 ≤ powMod 2 (33333330 / 4649) 33333331 := by decide +kernel
  have hpos2 : 1 ≤ powMod 2 (33333330 / 239) 33333331 := by decide +kernel
  have hf_r : 2 ^ 33333330 % r = 1 := by
    have := Nat.mod_mod_of_dvd (2 ^ 33333330) hrdvd
    rw [← powMod_eq, hferm] at this
    rw [← this, Nat.mod_eq_of_lt hr.one_lt]
  have hx : ((2 : ZMod r)) ^ 33333330 = 1 := by
    rw [show (2 : ZMod r) = ((2 : ℕ) : ZMod r) by norm_num, ← Nat.cast_pow,
        show (1 : ZMod r) = ((1 : ℕ) : ZMod r) by norm_num, ZMod.natCast_eq_natCast_iff',
        hf_r, Nat.mod_eq_of_lt hr.one_lt]
  have hord : orderOf (2 : ZMod r) ∣ 33333330 := orderOf_dvd_of_pow_eq_one hx
  have hdvd_p : ∀ p : ℕ, p.Prime → p ∣ 33333330 →
      Nat.gcd (powMod 2 (33333330 / p) 33333331 - 1) 33333331 = 1 →
      1 ≤ powMod 2 (33333330 / p) 33333331 → p ∣ orderOf (2 : ZMod r) := by
    intro p hp hpd hgc hpo
    by_contra hnd
    have hcop : Nat.Coprime p (orderOf (2 : ZMod r)) := hp.coprime_iff_not_dvd.mpr hnd
    have hdm : orderOf (2 : ZMod r) ∣ 33333330 / p := by
      have hmul : p * (33333330 / p) = 33333330 := Nat.mul_div_cancel' hpd
      rw [← hmul] at hord
      exact hcop.symm.dvd_of_dvd_mul_left hord
    have hxm : ((2 : ZMod r)) ^ (33333330 / p) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdm
    rw [show (2 : ZMod r) = ((2 : ℕ) : ZMod r) by norm_num, ← Nat.cast_pow] at hxm
    have hmr := (ZMod.natCast_eq_natCast_iff' (2 ^ (33333330 / p)) 1 r).mp (by simpa using hxm)
    rw [Nat.mod_eq_of_lt hr.one_lt] at hmr
    have hpmr : powMod 2 (33333330 / p) 33333331 % r = 1 := by
      rw [powMod_eq, Nat.mod_mod_of_dvd _ hrdvd, hmr]
    have hmeq : 1 ≡ powMod 2 (33333330 / p) 33333331 [MOD r] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr.one_lt, hpmr]
    have hrs : r ∣ powMod 2 (33333330 / p) 33333331 - 1 := (Nat.modEq_iff_dvd' hpo).mp hmeq
    exact hr.not_dvd_one (by rw [← hgc]; exact Nat.dvd_gcd hrs hrdvd)
  have h4649 : 4649 ∣ orderOf (2 : ZMod r) := hdvd_p 4649 (by norm_num) (by decide) hgcd1 hpos1
  have h239 : 239 ∣ orderOf (2 : ZMod r) := hdvd_p 239 (by norm_num) (by decide) hgcd2 hpos2
  have hprod : 4649 * 239 ∣ orderOf (2 : ZMod r) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4649 h239
  have hxne : (2 : ZMod r) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hx; exact zero_ne_one hx
  have hord_r : orderOf (2 : ZMod r) ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hxne)
  have hle : 4649 * 239 ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) (dvd_trans hprod hord_r)
  have hle2 : 4649 * 239 ≤ r := by omega
  nlinarith

private lemma pos_of_witness (n k : ℕ) (hk : 0 < k) (hp : (OMA.S_oeis_a086920.followedByOne k n).Prime) :
    0 < OMA.S_oeis_a086920.a n := by
  unfold OMA.S_oeis_a086920.a
  have hne : {m : ℕ | 0 < m ∧ (OMA.S_oeis_a086920.followedByOne m n).Prime}.Nonempty := ⟨k, hk, hp⟩
  exact (Nat.sInf_mem hne).1

end OeisA086920R1H1

theorem OMA.solution : OMA.R_oeis_a086920_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OeisA086920R1H1.pos_of_witness 1 1 (by omega) (by rw [show OMA.S_oeis_a086920.followedByOne 1 1 = 11 by decide]; norm_num)
  · exact OeisA086920R1H1.pos_of_witness 2 3 (by omega) (by rw [show OMA.S_oeis_a086920.followedByOne 3 2 = 331 by decide]; norm_num)
  · exact OeisA086920R1H1.pos_of_witness 3 2 (by omega) (by rw [show OMA.S_oeis_a086920.followedByOne 2 3 = 2221 by decide]; norm_num)
  · exact OeisA086920R1H1.pos_of_witness 4 3 (by omega) (by rw [show OMA.S_oeis_a086920.followedByOne 3 4 = 33331 by decide]; norm_num)
  · exact OeisA086920R1H1.pos_of_witness 5 3 (by omega) (by rw [show OMA.S_oeis_a086920.followedByOne 3 5 = 333331 by decide]; norm_num)
  · exact OeisA086920R1H1.pos_of_witness 6 3 (by omega) (by rw [show OMA.S_oeis_a086920.followedByOne 3 6 = 3333331 by decide]; norm_num)
  · exact OeisA086920R1H1.pos_of_witness 7 3 (by omega) (by rw [show OMA.S_oeis_a086920.followedByOne 3 7 = 33333331 by decide]; exact OeisA086920R1H1.prime_33333331)
