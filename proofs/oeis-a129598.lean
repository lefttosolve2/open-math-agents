import OMAStatements.S_oeis_a129598
import Mathlib

/-!
Complete proof of OEIS A129598 Conjecture 2 (Antti Karttunen, 2007):
for all n > 1, a(n) = n * A111089(n) divides A050399(n).

Proof idea:
Suppose k = A050399(n) > 0 is minimal with gcd(phi(k), k) = n, and let P = A111089(n) be the
largest prime factor of n. If n * P does not divide k, then v_P(k) = v_P(n), so P^v_P(n) | phi(k)
forces some prime q | k with P | (q - 1). Thus q > P, so q does not divide n, hence q^2 does not
divide k. Writing k = m * q with gcd(m, q) = 1 and setting g = gcd(phi(m), n), D = n / g, we get
D | m, D | (q - 1) (so D < q), phi(m * D) = D * phi(m), and gcd(phi(m * D), m * D) = D * g = n,
contradicting the minimality of k.
-/

namespace OMA.A129598Proof

open OMA.S_oeis_a129598

private lemma A111089_spec (n : ℕ) (hn : 1 < n) :
    (A111089 n).Prime ∧ A111089 n ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≤ A111089 n := by
  have hn0 : n ≠ 0 := by omega
  have h2n0 : 2 * n ≠ 0 := by omega
  have h2mem : 2 ∈ (2 * n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 n, h2n0⟩
  have hne : (2 * n).primeFactors.Nonempty := ⟨2, h2mem⟩
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image (2 * n).primeFactors id hne
  have hPe : A111089 n = P := by
    unfold A111089
    apply le_antisymm
    · exact Finset.sup_le fun x hx => hPmax x hx
    · exact Finset.le_sup (f := id) hPmem
  have hPin : A111089 n ∈ (2 * n).primeFactors := hPe ▸ hPmem
  have hPprime : (A111089 n).Prime := (Nat.mem_primeFactors.mp hPin).1
  have hPdvd2n : A111089 n ∣ 2 * n := (Nat.mem_primeFactors.mp hPin).2.1
  have hmax : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ A111089 n := by
    intro r hr hrn
    have hr2n : r ∈ (2 * n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_of_dvd_right hrn 2, h2n0⟩
    exact Finset.le_sup (f := id) hr2n
  have hPdvdn : A111089 n ∣ n := by
    rcases hPprime.dvd_mul.mp hPdvd2n with hP2 | hPn
    · have hPeq2 : A111089 n = 2 :=
        (Nat.prime_dvd_prime_iff_eq hPprime Nat.prime_two).mp hP2
      have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_le : n.minFac ≤ 2 := hPeq2 ▸ hmax n.minFac hmf_prime hmf_dvd
      have hmf_ge : 2 ≤ n.minFac := hmf_prime.two_le
      have hmf_eq : n.minFac = 2 := by omega
      rw [hPeq2, ← hmf_eq]
      exact hmf_dvd
    · exact hPn
  exact ⟨hPprime, hPdvdn, hmax⟩

private lemma totient_prime_dvd_exists {P u : ℕ}
    (hP : P.Prime) (hu : 0 < u) (hPu : ¬ P ∣ u) (hPphi : P ∣ u.totient) :
    ∃ q : ℕ, q.Prime ∧ q ∣ u ∧ P ∣ q - 1 := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu1 : u = 1
    · subst hu1
      simp at hPphi
      exact (hP.ne_one hPphi).elim
    · have hu_gt : 1 < u := by omega
      let q := u.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqu : q ∣ u := Nat.minFac_dvd u
      let a := u.factorization q
      have ha : 1 ≤ a := (hq.dvd_iff_one_le_factorization (by omega)).mp hqu
      have hqau : q ^ a ∣ u := Nat.ordProj_dvd u q
      let v := u / q ^ a
      have huv : q ^ a * v = u := Nat.mul_div_cancel' hqau
      have hcop_q : Nat.Coprime q v := Nat.coprime_ordCompl hq (by omega)
      have hcop : Nat.Coprime (q ^ a) v := hcop_q.pow_left a
      have hqa_ge : 2 ≤ q ^ a := by
        calc 2 ≤ q := hq.two_le
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ a := Nat.pow_le_pow_right hq.pos ha
      have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at huv; omega
      have hv_lt : v < u := by nlinarith
      have hv_dvd : v ∣ u := ⟨q ^ a, by linarith⟩
      have hPv : ¬ P ∣ v := fun h => hPu (dvd_trans h hv_dvd)
      have hphi_eq : u.totient = q ^ (a - 1) * (q - 1) * v.totient := by
        rw [← huv, Nat.totient_mul hcop, Nat.totient_prime_pow hq (by omega)]
      rw [hphi_eq] at hPphi
      rcases hP.dvd_mul.mp hPphi with h1 | hPphiv
      · rcases hP.dvd_mul.mp h1 with hPqpow | hPqm1
        · have hPq : P ∣ q := hP.dvd_of_dvd_pow hPqpow
          have hPeq : P = q := (Nat.prime_dvd_prime_iff_eq hP hq).mp hPq
          exact absurd (hPeq ▸ hqu) hPu
        · exact ⟨q, hq, hqu, hPqm1⟩
      · obtain ⟨q', hq', hq'v, hPq'⟩ := ih v hv_lt hv_pos hPv hPphiv
        exact ⟨q', hq', dvd_trans hq'v hv_dvd, hPq'⟩

private lemma totient_mul_prime_of_dvd {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m) :
    (m * p).totient = p * m.totient := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · let e := m.factorization p
    have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization hm0).mp hpm
    have hpem : p ^ e ∣ m := Nat.ordProj_dvd m p
    let v := m / p ^ e
    have hmv : p ^ e * v = m := Nat.mul_div_cancel' hpem
    have hcop_p : Nat.Coprime p v := Nat.coprime_ordCompl hp hm0
    have hcop1 : Nat.Coprime (p ^ e) v := hcop_p.pow_left e
    have hcop2 : Nat.Coprime (p ^ (e + 1)) v := hcop_p.pow_left (e + 1)
    have hmp : m * p = p ^ (e + 1) * v := by
      rw [← hmv, pow_succ]
      ring
    rw [hmp, Nat.totient_mul hcop2, Nat.totient_prime_pow hp (by omega)]
    rw [← hmv, Nat.totient_mul hcop1, Nat.totient_prime_pow hp (by omega)]
    have hpow : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    simp only [Nat.add_sub_cancel]
    rw [hpow]
    ring

private lemma totient_mul_of_dvd_prime {m D : ℕ} (hD : 0 < D)
    (h : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ m) :
    (m * D).totient = D * m.totient := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases hD1 : D = 1
    · subst hD1; simp
    · let p := D.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpD : p ∣ D := Nat.minFac_dvd D
      let D' := D / p
      have hD'p : D' * p = D := Nat.div_mul_cancel hpD
      have hD'_pos : 0 < D' := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hD'p; omega
      have hD'_lt : D' < D := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hD'_dvd : D' ∣ D := ⟨p, hD'p.symm⟩
      have hpm : p ∣ m := h p hp hpD
      have hp_mD' : p ∣ m * D' := dvd_mul_of_dvd_left hpm D'
      have ih_res : (m * D').totient = D' * m.totient :=
        ih D' hD'_lt hD'_pos (fun q hq hqD' => h q hq (dvd_trans hqD' hD'_dvd))
      calc (m * D).totient
          = (m * (D' * p)).totient := by rw [hD'p]
        _ = (m * D' * p).totient := by rw [mul_assoc]
        _ = p * (m * D').totient := totient_mul_prime_of_dvd hp hp_mD'
        _ = p * (D' * m.totient) := by rw [ih_res]
        _ = (D' * p) * m.totient := by ring
        _ = D * m.totient := by rw [hD'p]

end OMA.A129598Proof

open OMA.S_oeis_a129598 OMA.A129598Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a129598.main := by
  intro n hn
  let S : Set ℕ := {k : ℕ | 0 < k ∧ A009195 k = n}
  change a n ∣ sInf S
  by_cases hS : S.Nonempty
  · let k := sInf S
    have hk_mem : k ∈ S := Nat.sInf_mem hS
    have hk_pos : 0 < k := hk_mem.1
    have hk_ne : k ≠ 0 := by omega
    have hk_gcd : Nat.gcd k.totient k = n := hk_mem.2
    have hn_pos : 0 < n := by omega
    have hn_ne : n ≠ 0 := by omega
    have hn_dvd_k : n ∣ k := hk_gcd ▸ Nat.gcd_dvd_right k.totient k
    have hn_dvd_phi : n ∣ k.totient := hk_gcd ▸ Nat.gcd_dvd_left k.totient k
    obtain ⟨hP_prime, hP_dvd_n, hP_max⟩ := A111089_spec n hn
    let P := A111089 n
    change n * P ∣ k
    by_contra hndvd
    let e := k.factorization P
    let en := n.factorization P
    have hen_ge : 1 ≤ en := (hP_prime.dvd_iff_one_le_factorization hn_ne).mp hP_dvd_n
    have hen_le : en ≤ e := (Nat.factorization_le_iff_dvd hn_ne hk_ne).mpr hn_dvd_k P
    have he_eq : e = en := by
      by_contra hne_e
      have hen_lt : en + 1 ≤ e := by omega
      have hfac_le : (n * P).factorization ≤ k.factorization := by
        intro r
        rw [Nat.factorization_mul hn_ne hP_prime.ne_zero]
        simp only [Finsupp.coe_add, Pi.add_apply]
        by_cases hrP : r = P
        · subst hrP
          rw [hP_prime.factorization_self]
          exact hen_lt
        · rw [hP_prime.factorization, Finsupp.single_apply, if_neg (Ne.symm hrP)]
          simpa using (Nat.factorization_le_iff_dvd hn_ne hk_ne).mpr hn_dvd_k r
      have hnP_ne : n * P ≠ 0 := mul_ne_zero hn_ne hP_prime.ne_zero
      exact hndvd ((Nat.factorization_le_iff_dvd hnP_ne hk_ne).mp hfac_le)
    have hPe_dvd_n : P ^ e ∣ n := by
      rw [he_eq]
      exact Nat.ordProj_dvd n P
    have hPe_dvd_k : P ^ e ∣ k := Nat.ordProj_dvd k P
    let u := k / P ^ e
    have hku : P ^ e * u = k := Nat.mul_div_cancel' hPe_dvd_k
    have hcop_P : Nat.Coprime P u := Nat.coprime_ordCompl hP_prime hk_ne
    have hcop_Pe : Nat.Coprime (P ^ e) u := hcop_P.pow_left e
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hku; omega
    have hPu : ¬ P ∣ u := hP_prime.coprime_iff_not_dvd.mp hcop_P
    have hphi_k : k.totient = P ^ (e - 1) * (P - 1) * u.totient := by
      rw [← hku, Nat.totient_mul hcop_Pe, Nat.totient_prime_pow hP_prime (by omega)]
    have hPe_dvd_phi : P ^ e ∣ P ^ (e - 1) * (P - 1) * u.totient := by
      rw [← hphi_k]
      exact dvd_trans hPe_dvd_n hn_dvd_phi
    have hPe_split : P ^ e = P ^ (e - 1) * P := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    have hP_dvd_mul : P ∣ (P - 1) * u.totient := by
      have h1 : P ^ (e - 1) * P ∣ P ^ (e - 1) * ((P - 1) * u.totient) := by
        rw [← hPe_split, ← mul_assoc]
        exact hPe_dvd_phi
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hP_prime.pos (e - 1))).mp h1
    have hcop_Pm1 : Nat.Coprime P (P - 1) := by
      refine hP_prime.coprime_iff_not_dvd.mpr ?_
      intro h
      have hle : P ≤ P - 1 := Nat.le_of_dvd (by have := hP_prime.two_le; omega) h
      have := hP_prime.two_le
      omega
    have hP_dvd_phiu : P ∣ u.totient := hcop_Pm1.dvd_of_dvd_mul_left hP_dvd_mul
    obtain ⟨q, hq_prime, hq_dvd_u, hP_dvd_qm1⟩ :=
      totient_prime_dvd_exists hP_prime hu_pos hPu hP_dvd_phiu
    have hq_ge2 : 2 ≤ q := hq_prime.two_le
    have hP_le_qm1 : P ≤ q - 1 := Nat.le_of_dvd (by omega) hP_dvd_qm1
    have hP_lt_q : P < q := by omega
    have hqn : ¬ q ∣ n := by
      intro h
      have := hP_max q hq_prime h
      omega
    have hq_dvd_k : q ∣ k := dvd_trans hq_dvd_u ⟨P ^ e, by linarith⟩
    have hnq2 : ¬ q ^ 2 ∣ k := by
      intro hq2k
      let b := k.factorization q
      have hb2 : 2 ≤ b := by
        have h1 : (q ^ 2).factorization q ≤ k.factorization q :=
          (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq_prime.ne_zero) hk_ne).mpr hq2k q
        rw [Nat.Prime.factorization_pow hq_prime] at h1
        simpa using h1
      let w := k / q ^ b
      have hkw : q ^ b * w = k := Nat.mul_div_cancel' (Nat.ordProj_dvd k q)
      have hcop_qb : Nat.Coprime (q ^ b) w := (Nat.coprime_ordCompl hq_prime hk_ne).pow_left b
      have hphi_q : k.totient = q ^ (b - 1) * (q - 1) * w.totient := by
        rw [← hkw, Nat.totient_mul hcop_qb, Nat.totient_prime_pow hq_prime (by omega)]
      have hq_dvd_qpow : q ∣ q ^ (b - 1) := dvd_pow_self q (by omega)
      have hq_dvd_phik : q ∣ k.totient := by
        rw [hphi_q]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq_dvd_qpow (q - 1)) w.totient
      have hq_dvd_n : q ∣ n := hk_gcd ▸ Nat.dvd_gcd hq_dvd_phik hq_dvd_k
      exact hqn hq_dvd_n
    let m := k / q
    have hmq : m * q = k := Nat.div_mul_cancel hq_dvd_k
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hmq; omega
    have hqm : ¬ q ∣ m := by
      intro h
      rcases h with ⟨t, ht⟩
      have : q ^ 2 ∣ k := ⟨t, by rw [← hmq, ht]; ring⟩
      exact hnq2 this
    have hcop_mq : Nat.Coprime m q := (hq_prime.coprime_iff_not_dvd.mpr hqm).symm
    have hcop_nq : Nat.Coprime n q := (hq_prime.coprime_iff_not_dvd.mpr hqn).symm
    have hn_dvd_m : n ∣ m := hcop_nq.dvd_of_dvd_mul_right (hmq.symm ▸ hn_dvd_k)
    have hphik_mq : k.totient = m.totient * (q - 1) := by
      rw [← hmq, Nat.totient_mul hcop_mq, Nat.totient_prime hq_prime]
    have hgcd_m : Nat.gcd (m.totient * (q - 1)) m = n := by
      apply Nat.dvd_antisymm
      · have h1 : Nat.gcd (m.totient * (q - 1)) m ∣ Nat.gcd k.totient k := by
          rw [hphik_mq, ← hmq]
          exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) q)
        rwa [hk_gcd] at h1
      · exact Nat.dvd_gcd (hphik_mq ▸ hn_dvd_phi) hn_dvd_m
    let g := Nat.gcd m.totient n
    let D := n / g
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right m.totient n
    have hg_dvd_phim : g ∣ m.totient := Nat.gcd_dvd_left m.totient n
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_n hn_pos
    have hgD : g * D = n := Nat.mul_div_cancel' hg_dvd_n
    have hD_pos : 0 < D := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hgD; omega
    have hD_dvd_n : D ∣ n := ⟨g, by linarith⟩
    have hD_dvd_m : D ∣ m := dvd_trans hD_dvd_n hn_dvd_m
    have hD_dvd_qm1 : D ∣ q - 1 := by
      have h1 : g * D ∣ g * ((m.totient / g) * (q - 1)) := by
        rw [hgD, ← mul_assoc, Nat.mul_div_cancel' hg_dvd_phim, ← hphik_mq]
        exact hn_dvd_phi
      have h2 : D ∣ (m.totient / g) * (q - 1) := (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
      have hcop_g : Nat.Coprime (m.totient / g) D := Nat.coprime_div_gcd_div_gcd hg_pos
      exact hcop_g.symm.dvd_of_dvd_mul_left h2
    have hD_lt_q : D < q := by
      have hle : D ≤ q - 1 := Nat.le_of_dvd (by omega) hD_dvd_qm1
      omega
    let k' := m * D
    have hk'_pos : 0 < k' := Nat.mul_pos hm_pos hD_pos
    have hk'_lt : k' < k := by
      rw [← hmq]
      exact Nat.mul_lt_mul_of_pos_left hD_lt_q hm_pos
    have hphik' : k'.totient = D * m.totient :=
      totient_mul_of_dvd_prime hD_pos (fun p _ hpD => dvd_trans hpD hD_dvd_m)
    have hgcd_mm : Nat.gcd m.totient m = g := by
      apply Nat.dvd_antisymm
      · have h1 : Nat.gcd m.totient m ∣ Nat.gcd (m.totient * (q - 1)) m :=
          Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (q - 1)) (Nat.gcd_dvd_right _ _)
        rw [hgcd_m] at h1
        exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h1
      · exact Nat.dvd_gcd hg_dvd_phim (dvd_trans hg_dvd_n hn_dvd_m)
    have hk'_gcd : A009195 k' = n := by
      unfold A009195
      rw [hphik', show k' = D * m by simp only [k', mul_comm], Nat.gcd_mul_left, hgcd_mm]
      linarith
    have hk'_mem : k' ∈ S := ⟨hk'_pos, hk'_gcd⟩
    have hle : k ≤ k' := Nat.sInf_le hk'_mem
    omega
  · have hEmp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    rw [hEmp, Nat.sInf_empty]
    exact dvd_zero (a n)
