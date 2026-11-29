import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1
import Mathlib

private lemma zmod_pow_prime_pow {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ∀ v : ℕ, x ^ (p ^ v) = x
  | 0 => by simp
  | v + 1 => by rw [pow_succ, pow_mul, zmod_pow_prime_pow x v, ZMod.pow_card]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro p k q r hp hodd hk hr hrtot hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hv_dvd : p ^ padicValNat p r ∣ r := pow_padicValNat_dvd
  have hv_lt : padicValNat p r < k := by
    have h1 : p ^ padicValNat p r ≤ r := Nat.le_of_dvd hr hv_dvd
    have h2 : r < p ^ k := hrtot.trans_le (Nat.totient_le (p ^ k))
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (h1.trans_lt h2)
  have hnot_u : ¬ p ∣ ordCompl[p] r := Nat.not_dvd_ordCompl hp hr.ne'
  refine ⟨hv_lt, hnot_u, ?_⟩
  let u := ordCompl[p] r
  let v := padicValNat p r
  have hv_eq : r.factorization p = v := Nat.factorization_def r hp
  have hru : u * p ^ v = r := by
    rw [mul_comm, ← hv_eq]
    exact Nat.ordProj_mul_ordCompl_eq_self r p
  have hqr_eq : (q ^ u) ^ (p ^ v) + 1 = 1 + q ^ r := by
    rw [← pow_mul, hru, add_comm]
  have hp_dvd_r : p ∣ (q ^ u) ^ (p ^ v) + 1 := by
    rw [hqr_eq]
    exact (dvd_pow_self p (by omega : k ≠ 0)).trans hdvd
  have hp_dvd_qu1 : p ∣ q ^ u + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h0 : (((q ^ u) ^ (p ^ v) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_r
    push_cast at h0 ⊢
    simpa [zmod_pow_prime_pow ((q : ZMod p) ^ u) v] using h0
  have hp_not_qu : ¬ p ∣ q ^ u := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hp_dvd_qu1)
  have hp_odd : Odd p := hp.odd_of_ne_two hodd
  have hem := Nat.emultiplicity_pow_add_pow hp hp_odd hp_dvd_qu1 hp_not_qu (hp_odd.pow (n := v))
  rw [one_pow] at hem
  have cast_val {b : ℕ} (hb : 0 < b) : emultiplicity p b = (b.factorization p : ℕ) := by
    rw [(Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hb⟩).emultiplicity_eq_multiplicity,
      Nat.multiplicity_eq_factorization hp hb.ne']
  have hpv_pos : 0 < p ^ v := pow_pos hp.pos v
  rw [cast_val (by positivity), cast_val (by positivity), cast_val hpv_pos] at hem
  have hfac_eq : ((q ^ u) ^ (p ^ v) + 1).factorization p =
      (q ^ u + 1).factorization p + (p ^ v).factorization p := by exact_mod_cast hem
  rw [hqr_eq, hp.factorization_pow, Finsupp.single_eq_same, add_comm (q ^ u) 1] at hfac_eq
  have hk_le : k ≤ (1 + q ^ r).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by positivity)).mp hdvd
  change p ^ (k - v) ∣ 1 + q ^ u
  exact (hp.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
