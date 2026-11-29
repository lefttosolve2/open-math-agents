import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W15P_R2H1R2H1R1H1R1H2R2H1

private lemma two_adic_of_dvd_two_mul (d e : ℕ) (hd0 : d ≠ 0) (hd2e : d ∣ 2 * e) (hndvd : ¬ d ∣ e) :
    2 ∣ d ∧ padicValNat 2 d = padicValNat 2 e + 1 := by
  have he0 : e ≠ 0 := by rintro rfl; exact hndvd (dvd_zero d)
  have h2e0 : 2 * e ≠ 0 := by positivity
  have hle_all : ∀ p : ℕ, d.factorization p ≤ (2 * e).factorization p :=
    (Nat.factorization_le_iff_dvd hd0 h2e0).mpr hd2e
  have h2_le : d.factorization 2 ≤ e.factorization 2 + 1 := by
    have h := hle_all 2
    rw [Nat.factorization_mul (by decide) he0, Finsupp.add_apply, Nat.prime_two.factorization_self] at h
    omega
  have hnot_le : ¬ d.factorization 2 ≤ e.factorization 2 := by
    intro hle2
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd hd0 he0]
    intro p
    by_cases hp2 : p = 2
    · subst hp2; exact hle2
    · have h := hle_all p
      have h2f : (2 : ℕ).factorization p = 0 := by
        simp [Nat.prime_two.factorization, Finsupp.single_apply, hp2]
      rw [Nat.factorization_mul (by decide) he0, Finsupp.add_apply, h2f, zero_add] at h
      exact h
  have hfact_eq : d.factorization 2 = e.factorization 2 + 1 := by omega
  have h2dvd : 2 ∣ d := (Nat.prime_two.dvd_iff_one_le_factorization hd0).mpr (by omega)
  have hvd : padicValNat 2 d = d.factorization 2 := (Nat.factorization_def d Nat.prime_two).symm
  have hve : padicValNat 2 e = e.factorization 2 := (Nat.factorization_def e Nat.prime_two).symm
  exact ⟨h2dvd, by omega⟩

private lemma coprime_totient_of_orderOf_ne_zero (p k q : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hord : orderOf (q : ZMod (p ^ k)) ≠ 0) :
    Nat.Coprime q p ∧ orderOf (q : ZMod (p ^ k)) ∣ Nat.totient (p ^ k) := by
  have hpow1 : (q : ZMod (p ^ k)) ^ orderOf (q : ZMod (p ^ k)) = 1 := pow_orderOf_eq_one _
  have hmod_pk : Nat.ModEq (p ^ k) (q ^ orderOf (q : ZMod (p ^ k))) 1 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_pow, Nat.cast_one] using hpow1
  have hndvd : ¬ p ∣ q := by
    intro hpq
    have hp_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hmod_p : Nat.ModEq p (q ^ orderOf (q : ZMod (p ^ k))) 1 := hmod_pk.of_dvd hp_pk
    have hp_qpow : p ∣ q ^ orderOf (q : ZMod (p ^ k)) := dvd_pow hpq hord
    have h0 : q ^ orderOf (q : ZMod (p ^ k)) % p = 0 := Nat.mod_eq_zero_of_dvd hp_qpow
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    change q ^ orderOf (q : ZMod (p ^ k)) % p = 1 % p at hmod_p
    omega
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hcop_pk : Nat.Coprime q (p ^ k) := hcop.pow_right k
  have heuler : Nat.ModEq (p ^ k) (q ^ Nat.totient (p ^ k)) 1 := Nat.ModEq.pow_totient hcop_pk
  have hcast : (q : ZMod (p ^ k)) ^ Nat.totient (p ^ k) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr heuler
    simpa [Nat.cast_pow, Nat.cast_one] using h
  exact ⟨hcop, orderOf_dvd_of_pow_eq_one hcast⟩

private lemma orderOf_of_dvd_one_add_pow (p k q e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ 1 + q ^ e) :
    0 < e ∧ Nat.Coprime q p ∧ orderOf (q : ZMod (p ^ k)) ≠ 0 ∧
    orderOf (q : ZMod (p ^ k)) ∣ 2 * e ∧ ¬ orderOf (q : ZMod (p ^ k)) ∣ e ∧
    orderOf (q : ZMod (p ^ k)) ∣ Nat.totient (p ^ k) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpk3 : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have he_pos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    subst he0
    have hle : p ^ k ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hneg1 : (q : ZMod (p ^ k)) ^ e = -1 := by
    have h0 : ((1 + q ^ e : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hpow2e : (q : ZMod (p ^ k)) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg1]; norm_num
  have hne1 : (q : ZMod (p ^ k)) ^ e ≠ 1 := by
    intro h1
    have h20 : ((2 : ℕ) : ZMod (p ^ k)) = 0 := by
      have hsum : (1 : ZMod (p ^ k)) + 1 = 0 := by
        have := congrArg (fun x : ZMod (p ^ k) => 1 + x) h1
        rw [hneg1, add_neg_cancel] at this
        exact this.symm
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using hsum
    have hpk2 : p ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ k)).mp h20
    have hle : p ^ k ≤ 2 := Nat.le_of_dvd (by decide) hpk2
    omega
  have hdvd2e : orderOf (q : ZMod (p ^ k)) ∣ 2 * e := orderOf_dvd_of_pow_eq_one hpow2e
  have hndvde : ¬ orderOf (q : ZMod (p ^ k)) ∣ e := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord0 : orderOf (q : ZMod (p ^ k)) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd2e
  obtain ⟨hcop, htot⟩ := coprime_totient_of_orderOf_ne_zero p k q hp hk hord0
  exact ⟨he_pos, hcop, hord0, hdvd2e, hndvde, htot⟩

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R2.H1 := by
  intro p q e hp hp2 hdvd
  obtain ⟨he_pos, hcop, _, _, _, _⟩ := orderOf_of_dvd_one_add_pow p 2 q e hp hp2 (by decide) hdvd
  refine ⟨he_pos, hcop, ?_⟩
  intro heven
  have hdvd1 : p ^ 1 ∣ 1 + q ^ e := by
    rw [pow_one]; exact dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hdvd
  obtain ⟨_, _, hord0, hdvd2e, hndvde, htot⟩ := orderOf_of_dvd_one_add_pow p 1 q e hp hp2 le_rfl hdvd1
  rw [pow_one] at hord0 hdvd2e hndvde htot
  rw [Nat.totient_prime hp] at htot
  obtain ⟨_, hveq⟩ := two_adic_of_dvd_two_mul _ e hord0 hdvd2e hndvde
  have h2e : 2 ∣ e := even_iff_two_dvd.mp heven
  have hve1 : 1 ≤ padicValNat 2 e := one_le_padicValNat_of_dvd he_pos.ne' h2e
  have h4ord : 2 ^ 2 ∣ orderOf (q : ZMod p) :=
    (padicValNat_dvd_iff_le hord0).mpr (by omega)
  have h4pred : 4 ∣ p - 1 := dvd_trans h4ord htot
  have hp2le : 2 ≤ p := hp.two_le
  omega

end W15P_R2H1R2H1R1H1R1H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R2.H1 :=
  W15P_R2H1R2H1R1H1R1H2R2H1.sol
