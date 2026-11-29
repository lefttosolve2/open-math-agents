import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H1.R1.H1

Strong-recursion construction of multiplicative `F, D : ℕ →* ℕ` satisfying
`F q = F (1 + q)`, `D q = q * D (1 + q)` for odd primes `q`, and
`n * prod (1 + r) ^ v_r(D n) = 2 ^ a * D n`.
-/

namespace OMA.Proof_Erdos1052_mult_FD

private def fVal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let m := n + 2
    let p := m.minFac
    if hp2 : p = 2 then
      2 * fVal (m / 2)
    else
      if hpm : p = m then
        2 * fVal ((m + 1) / 2)
      else
        fVal p * fVal (m / p)
termination_by n => n
decreasing_by
  · exact Nat.div_lt_self (by omega) (by norm_num)
  · have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp3 : 3 ≤ m := by have := hp_prime.two_le; omega
    omega
  · exact lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)) hpm
  · have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    exact Nat.div_lt_self (by omega) hp_prime.one_lt

private def dVal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let m := n + 2
    let p := m.minFac
    if hp2 : p = 2 then
      dVal (m / 2)
    else
      if hpm : p = m then
        m * dVal ((m + 1) / 2)
      else
        dVal p * dVal (m / p)
termination_by n => n
decreasing_by
  · exact Nat.div_lt_self (by omega) (by norm_num)
  · have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp3 : 3 ≤ m := by have := hp_prime.two_le; omega
    omega
  · exact lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)) hpm
  · have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    exact Nat.div_lt_self (by omega) hp_prime.one_lt

private def fPrime (p : ℕ) : ℕ :=
  if p.Prime then fVal p else 1

private def dPrime (p : ℕ) : ℕ :=
  if p.Prime then dVal p else 1

private def FFun (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (fPrime p) ^ (n.factorization p)

private def DFun (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (dPrime p) ^ (n.factorization p)

private lemma prod_fac_mul (g : ℕ → ℕ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∏ p ∈ (a * b).primeFactors, g p ^ (a * b).factorization p) =
      (∏ p ∈ a.primeFactors, g p ^ a.factorization p) *
      (∏ p ∈ b.primeFactors, g p ^ b.factorization p) := by
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha hb
  have hfac : ∀ p, (a * b).factorization p = a.factorization p + b.factorization p := by
    intro p
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  rw [hpf]
  have h1 : ∏ p ∈ a.primeFactors ∪ b.primeFactors, g p ^ (a * b).factorization p =
      (∏ p ∈ a.primeFactors ∪ b.primeFactors, g p ^ a.factorization p) *
      (∏ p ∈ a.primeFactors ∪ b.primeFactors, g p ^ b.factorization p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [hfac p, pow_add]
  rw [h1]
  congr 1
  · symm
    refine Finset.prod_subset Finset.subset_union_left fun p _ hpnot => ?_
    have h0 : a.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hpnot
    rw [h0, pow_zero]
  · symm
    refine Finset.prod_subset Finset.subset_union_right fun p _ hpnot => ?_
    have h0 : b.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hpnot
    rw [h0, pow_zero]

private def FHom : ℕ →* ℕ where
  toFun := FFun
  map_one' := by simp [FFun]
  map_mul' a b := by
    by_cases ha : a = 0
    · subst ha; simp [FFun]
    by_cases hb : b = 0
    · subst hb; simp [FFun]
    simp only [FFun, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
    exact prod_fac_mul fPrime a b ha hb

private def DHom : ℕ →* ℕ where
  toFun := DFun
  map_one' := by simp [DFun]
  map_mul' a b := by
    by_cases ha : a = 0
    · subst ha; simp [DFun]
    by_cases hb : b = 0
    · subst hb; simp [DFun]
    simp only [DFun, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
    exact prod_fac_mul dPrime a b ha hb

private lemma FHom_prime (p : ℕ) (hp : p.Prime) : FHom p = fVal p := by
  change FFun p = fVal p
  simp [FFun, hp.ne_zero, Nat.Prime.primeFactors hp, Nat.Prime.factorization_self hp, fPrime, hp]

private lemma DHom_prime (p : ℕ) (hp : p.Prime) : DHom p = dVal p := by
  change DFun p = dVal p
  simp [DFun, hp.ne_zero, Nat.Prime.primeFactors hp, Nat.Prime.factorization_self hp, dPrime, hp]

private lemma FHom_two : FHom 2 = 2 := by
  rw [FHom_prime 2 Nat.prime_two]
  rw [fVal]
  simp [Nat.Prime.minFac_eq Nat.prime_two, fVal]

private lemma DHom_two : DHom 2 = 1 := by
  rw [DHom_prime 2 Nat.prime_two]
  rw [dVal]
  simp [Nat.Prime.minFac_eq Nat.prime_two, dVal]

private lemma fVal_dVal_eq_hom : ∀ n : ℕ, 0 < n → fVal n = FHom n ∧ dVal n = DHom n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | _ | n'
    · omega
    · simp [fVal, dVal, map_one]
    · set m := n' + 2
      have hp_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : m.minFac ∣ m := Nat.minFac_dvd m
      by_cases hp2 : m.minFac = 2
      · have h2dvd : 2 ∣ m := hp2 ▸ hp_dvd
        have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by norm_num)
        have hpos : 0 < m / 2 := Nat.div_pos (by omega) (by norm_num)
        obtain ⟨ihF, ihD⟩ := ih (m / 2) hlt hpos
        have hm_eq : m = 2 * (m / 2) := (Nat.mul_div_cancel' h2dvd).symm
        constructor
        · rw [show fVal m = 2 * fVal (m / 2) by simp [fVal, m, hp2], ihF]
          conv_rhs => rw [hm_eq, map_mul, FHom_two]
        · rw [show dVal m = dVal (m / 2) by simp [dVal, m, hp2], ihD]
          conv_rhs => rw [hm_eq, map_mul, DHom_two, one_mul]
      · by_cases hpm : m.minFac = m
        · have hm_prime : m.Prime := hpm ▸ hp_prime
          exact ⟨(FHom_prime m hm_prime).symm, (DHom_prime m hm_prime).symm⟩
        · have hplt : m.minFac < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) hpm
          have hqlt : m / m.minFac < m := Nat.div_lt_self (by omega) hp_prime.one_lt
          have hqpos : 0 < m / m.minFac := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
          obtain ⟨ihFp, ihDp⟩ := ih m.minFac hplt hp_prime.pos
          obtain ⟨ihFq, ihDq⟩ := ih (m / m.minFac) hqlt hqpos
          have hm_eq : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' hp_dvd).symm
          constructor
          · rw [show fVal m = fVal m.minFac * fVal (m / m.minFac) by simp [fVal, m, hp2, hpm], ihFp, ihFq]
            conv_rhs => rw [hm_eq, map_mul]
          · rw [show dVal m = dVal m.minFac * dVal (m / m.minFac) by simp [dVal, m, hp2, hpm], ihDp, ihDq]
            conv_rhs => rw [hm_eq, map_mul]

private lemma FD_odd_prime (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    FHom q = FHom (1 + q) ∧ DHom q = q * DHom (1 + q) := by
  have hmin : q.minFac = q := hq.minFac_eq
  have hq2 : q ≠ 2 := by omega
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hhalf_pos : 0 < (q + 1) / 2 := by omega
  have h1q : 1 + q = 2 * ((q + 1) / 2) := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨hf_eq, hd_eq⟩ := fVal_dVal_eq_hom ((q + 1) / 2) hhalf_pos
  have hf_step : fVal q = 2 * fVal ((q + 1) / 2) := by
    rcases q with _ | _ | q'
    · omega
    · omega
    · simp only [fVal, hmin, hq2, ↓reduceDIte]
  have hd_step : dVal q = q * dVal ((q + 1) / 2) := by
    rcases q with _ | _ | q'
    · omega
    · omega
    · simp only [dVal, hmin, hq2, ↓reduceDIte]
  constructor
  · rw [FHom_prime q hq, hf_step, hf_eq, h1q, map_mul, FHom_two]
  · rw [DHom_prime q hq, hd_step, hd_eq, h1q, map_mul, DHom_two, one_mul]

private def sigmaProd (m : ℕ) : ℕ :=
  if m = 0 then 0 else ∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q

private lemma sigmaProd_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sigmaProd (a * b) = sigmaProd a * sigmaProd b := by
  simp only [sigmaProd, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
  exact prod_fac_mul (fun q => 1 + q) a b ha hb

private lemma sigmaProd_prime (q : ℕ) (hq : q.Prime) : sigmaProd q = 1 + q := by
  simp [sigmaProd, hq.ne_zero, Nat.Prime.primeFactors hq, Nat.Prime.factorization_self hq]

private lemma FD_props : ∀ n : ℕ, 0 < n →
    Odd (DHom n) ∧ ∃ a : ℕ, FHom n = 2 ^ a ∧
      n * (∏ q ∈ (DHom n).primeFactors, (1 + q) ^ (DHom n).factorization q) = 2 ^ a * DHom n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hgt1
    · refine ⟨by simp [map_one], 0, by simp [map_one], by simp [map_one]⟩
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      by_cases hpn : p = n
      · have hn_prime : n.Prime := hpn ▸ hp
        by_cases hn2 : n = 2
        · subst hn2
          refine ⟨by rw [DHom_two]; exact odd_one, 1, by rw [FHom_two]; rfl, by
            rw [DHom_two]; simp⟩
        · have hn3 : 3 ≤ n := by have := hn_prime.two_le; omega
          have hodd_n : Odd n := hn_prime.odd_of_ne_two hn2
          obtain ⟨hFq, hDq⟩ := FD_odd_prime n hn_prime hn3
          set m := (n + 1) / 2
          have hm_lt : m < n := by omega
          have hm_pos : 0 < m := by omega
          have h1n : 1 + n = 2 * m := by obtain ⟨k, hk⟩ := hodd_n; omega
          obtain ⟨hDodd_m, a, hFa, hEq_m⟩ := ih m hm_lt hm_pos
          have hFm : FHom (1 + n) = 2 * FHom m := by rw [h1n, map_mul, FHom_two]
          have hDm : DHom (1 + n) = DHom m := by rw [h1n, map_mul, DHom_two, one_mul]
          have hDm_ne0 : DHom m ≠ 0 := by intro h0; rw [h0] at hDodd_m; exact Nat.not_odd_zero hDodd_m
          refine ⟨?_, a + 1, ?_, ?_⟩
          · rw [hDq, hDm]
            exact hodd_n.mul hDodd_m
          · rw [hFq, hFm, hFa, pow_succ']
          · have hDq_eq : DHom n = n * DHom m := by rw [hDq, hDm]
            have hsp : (∏ q ∈ (DHom n).primeFactors, (1 + q) ^ (DHom n).factorization q) =
                (1 + n) * (∏ q ∈ (DHom m).primeFactors, (1 + q) ^ (DHom m).factorization q) := by
              have h1 : sigmaProd (DHom n) = sigmaProd n * sigmaProd (DHom m) := by
                rw [hDq_eq]
                exact sigmaProd_mul n (DHom m) hn_prime.ne_zero hDm_ne0
              rw [sigmaProd_prime n hn_prime] at h1
              have hDq_ne0 : DHom n ≠ 0 := by rw [hDq_eq]; exact mul_ne_zero hn_prime.ne_zero hDm_ne0
              simpa [sigmaProd, hDq_ne0, hDm_ne0] using h1
            rw [hsp, hDq_eq, h1n, pow_succ']
            calc
              n * (2 * m * ∏ q ∈ (DHom m).primeFactors, (1 + q) ^ (DHom m).factorization q)
                  = 2 * n * (m * ∏ q ∈ (DHom m).primeFactors, (1 + q) ^ (DHom m).factorization q) := by ring
              _ = 2 * n * (2 ^ a * DHom m) := by rw [hEq_m]
              _ = 2 * 2 ^ a * (n * DHom m) := by ring
      · have hplt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpdvd) hpn
        set k := n / p
        have hklt : k < n := Nat.div_lt_self (by omega) hp.one_lt
        have hkpos : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
        have hn_eq : n = p * k := (Nat.mul_div_cancel' hpdvd).symm
        obtain ⟨hDp_odd, ap, hFp, hEqp⟩ := ih p hplt hp.pos
        obtain ⟨hDk_odd, ak, hFk, hEqk⟩ := ih k hklt hkpos
        have hDp_ne0 : DHom p ≠ 0 := by intro h0; rw [h0] at hDp_odd; exact Nat.not_odd_zero hDp_odd
        have hDk_ne0 : DHom k ≠ 0 := by intro h0; rw [h0] at hDk_odd; exact Nat.not_odd_zero hDk_odd
        refine ⟨?_, ap + ak, ?_, ?_⟩
        · rw [hn_eq, map_mul]
          exact hDp_odd.mul hDk_odd
        · rw [hn_eq, map_mul, hFp, hFk, pow_add]
        · have hDn : DHom n = DHom p * DHom k := by rw [hn_eq, map_mul]
          have hDn_ne0 : DHom n ≠ 0 := by rw [hDn]; exact mul_ne_zero hDp_ne0 hDk_ne0
          have hsp : (∏ q ∈ (DHom n).primeFactors, (1 + q) ^ (DHom n).factorization q) =
              (∏ q ∈ (DHom p).primeFactors, (1 + q) ^ (DHom p).factorization q) *
              (∏ q ∈ (DHom k).primeFactors, (1 + q) ^ (DHom k).factorization q) := by
            have h1 : sigmaProd (DHom n) = sigmaProd (DHom p) * sigmaProd (DHom k) := by
              rw [hDn]
              exact sigmaProd_mul (DHom p) (DHom k) hDp_ne0 hDk_ne0
            simpa [sigmaProd, hDn_ne0, hDp_ne0, hDk_ne0] using h1
          rw [hsp, hDn, pow_add]
          conv_lhs => rw [hn_eq]
          calc
            p * k * ((∏ q ∈ (DHom p).primeFactors, (1 + q) ^ (DHom p).factorization q) *
                ∏ q ∈ (DHom k).primeFactors, (1 + q) ^ (DHom k).factorization q)
                = (p * ∏ q ∈ (DHom p).primeFactors, (1 + q) ^ (DHom p).factorization q) *
                  (k * ∏ q ∈ (DHom k).primeFactors, (1 + q) ^ (DHom k).factorization q) := by ring
            _ = (2 ^ ap * DHom p) * (2 ^ ak * DHom k) := by rw [hEqp, hEqk]
            _ = 2 ^ ap * 2 ^ ak * (DHom p * DHom k) := by ring

private lemma main_proof : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1.H1 :=
  ⟨FHom, DHom, FHom_two, DHom_two, FD_odd_prime, FD_props⟩

end OMA.Proof_Erdos1052_mult_FD

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1.H1 :=
  OMA.Proof_Erdos1052_mult_FD.main_proof
