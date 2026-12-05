import OMAStatements.S_oeis_a091529
import Mathlib

open OMA.S_oeis_a091529 Filter Topology Finset

namespace OMA.P_oeis_a091529

private lemma factorization_eq_sum_dvd {p m b : ℕ} (hp : p.Prime) (hm : 0 < m) (hb : m < p ^ b) :
    m.factorization p = ∑ i ∈ Ico 1 b, if p ^ i ∣ m then 1 else 0 := by
  have hlt : m.factorization p < b := by
    by_contra hge
    push Not at hge
    have h1 : p ^ b ≤ p ^ m.factorization p := Nat.pow_le_pow_right hp.pos hge
    have h2 : p ^ m.factorization p ≤ m :=
      Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
    omega
  rw [Finset.sum_boole, Nat.cast_id]
  have hfilt : (Ico 1 b).filter (fun i => p ^ i ∣ m) = Icc 1 (m.factorization p) := by
    ext i
    simp only [mem_filter, mem_Ico, mem_Icc, hp.pow_dvd_iff_le_factorization hm.ne']
    omega
  rw [hfilt, Nat.card_Icc]
  omega

private lemma factorization_factorial_eq {p k b : ℕ} (hp : p.Prime) (hb : k < p ^ b) :
    k.factorial.factorization p = ∑ i ∈ Ico 1 b, k / p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < p ^ b := by omega
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k),
      Finsupp.coe_add, Pi.add_apply, factorization_eq_sum_dvd hp (Nat.succ_pos k) hb, ih hlt,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.succ_div, Nat.succ_eq_add_one]
    split_ifs <;> omega

private lemma div_add_compl_div {m p k : ℕ} (hp : 0 < p) (hpm : p ∣ m) (hm : 0 < m)
    (hk : k ≤ m - 1) : k / p + (m - 1 - k) / p = m / p - 1 := by
  rcases hpm with ⟨q, rfl⟩
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp at hm
    · exact h
  rw [Nat.mul_div_cancel_left q hp]
  have h1 := Nat.div_add_mod k p
  have h2 := Nat.div_add_mod (p * q - 1 - k) p
  have hr1 := Nat.mod_lt k hp
  have hr2 := Nat.mod_lt (p * q - 1 - k) hp
  set a := k / p
  set b := (p * q - 1 - k) / p
  set r1 := k % p
  set r2 := (p * q - 1 - k) % p
  have hsum : p * (a + b) + (r1 + r2) = p * q - 1 := by
    have : p * a + r1 + (p * b + r2) = p * q - 1 := by omega
    linarith
  have hrem : r1 + r2 = p - 1 := by
    have hmod : (p * (a + b) + (r1 + r2) + 1) % p = (p * q) % p := by
      congr 1; omega
    rw [Nat.mul_mod_right] at hmod
    have hmod2 : (r1 + r2 + 1) % p = 0 := by
      rwa [add_assoc, Nat.mul_add_mod] at hmod
    have hdvd : p ∣ r1 + r2 + 1 := Nat.dvd_of_mod_eq_zero hmod2
    rcases hdvd with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · simp at ht
      · exact h
    have ht2 : t ≤ 1 := by
      by_contra h; push Not at h
      have : 2 * p ≤ p * t := by nlinarith
      omega
    have : t = 1 := by omega
    subst this; omega
  have hmul_eq : p * (a + b + 1) = p * q := by
    have h1 : p * (a + b) + p = p * q := by omega
    linarith
  have := Nat.eq_of_mul_eq_mul_left hp hmul_eq
  omega

private lemma pow_two_ge_add_two : ∀ e : ℕ, 4 ≤ e → e + 2 ≤ 2 ^ (e - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | e + 5, _ => by
    have ih := pow_two_ge_add_two (e + 4) (by omega)
    have hpow : 2 ^ (e + 5 - 1) = 2 * 2 ^ (e + 4 - 1) := by
      have : e + 5 - 1 = (e + 4 - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    omega

private lemma exp_bound {m p e u : ℕ} (hm : 10 ≤ m) (hp : p.Prime)
    (hnp : ¬ m.Prime) (hn2p : ¬ (2 ∣ m ∧ (m / 2).Prime))
    (he1 : 1 ≤ e) (hu1 : 1 ≤ u) (hmu : m = p ^ e * u) :
    e + 2 ≤ p ^ (e - 1) * u := by
  by_cases he4 : 4 ≤ e
  · have h1 := pow_two_ge_add_two e he4
    have h2 : 2 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp.two_le _
    have h3 : p ^ (e - 1) ≤ p ^ (e - 1) * u := Nat.le_mul_of_pos_right _ hu1
    omega
  · interval_cases e
    · simp only [Nat.sub_self, pow_zero, one_mul]
      by_contra hlt
      push Not at hlt
      interval_cases u
      · simp at hmu; exact hnp (hmu ▸ hp)
      · simp only [pow_one] at hmu
        have h2dvd : 2 ∣ m := ⟨p, by omega⟩
        have hm2 : m / 2 = p := by omega
        exact hn2p ⟨h2dvd, hm2 ▸ hp⟩
    · simp only [Nat.reduceSub, pow_one]
      by_cases hu2 : 2 ≤ u
      · have hp2 : 2 ≤ p := hp.two_le
        have : 2 * 2 ≤ p * u := Nat.mul_le_mul hp2 hu2
        omega
      · have hu_eq : u = 1 := by omega
        subst hu_eq
        simp only [mul_one] at hmu ⊢
        by_contra hlt
        push Not at hlt
        have hp3 : p ≤ 3 := by omega
        have : p ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left hp3 2
        omega
    · simp only [Nat.reduceSub]
      by_cases hu2 : 2 ≤ u
      · have hp2 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
        have : 2 ^ 2 * 2 ≤ p ^ 2 * u := Nat.mul_le_mul hp2 hu2
        omega
      · have hu_eq : u = 1 := by omega
        subst hu_eq
        simp only [mul_one] at hmu ⊢
        have hp3 : 3 ≤ p := by
          by_contra hlt
          push Not at hlt
          have hp2 : p ≤ 2 := by omega
          have : p ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hp2 3
          omega
        have : 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
        omega

private lemma term_dvd {n k j : ℕ} (hn : 9 ≤ n)
    (hnp : ¬ (n + 1).Prime)
    (hn2p : ¬ (2 ∣ (n + 1) ∧ ((n + 1) / 2).Prime))
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (n + 1) ∣ (k.factorial / j) * (n - k).factorial := by
  set m := n + 1
  have hm : 10 ≤ m := by omega
  have hj_dvd : j ∣ k.factorial := Nat.dvd_factorial hj1 hjk
  set T := (k.factorial / j) * (n - k).factorial
  have hTmul : T * j = k.factorial * (n - k).factorial := by
    dsimp [T]
    calc (k.factorial / j) * (n - k).factorial * j
        = (k.factorial / j) * j * (n - k).factorial := by ring
      _ = k.factorial * (n - k).factorial := by rw [Nat.div_mul_cancel hj_dvd]
  have hTpos : 0 < T := by
    have h1 : 0 < k.factorial / j := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos k) hj_dvd) (by omega)
    exact Nat.mul_pos h1 (Nat.factorial_pos (n - k))
  rw [← Nat.factorization_le_iff_dvd (by omega) hTpos.ne']
  intro p
  by_cases hmp : m.factorization p = 0
  · rw [hmp]; exact Nat.zero_le _
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hmp)
  set e := m.factorization p
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero hmp
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hpm : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hpe_dvd
  have hfac_eq : T.factorization p + j.factorization p =
      k.factorial.factorization p + (n - k).factorial.factorization p := by
    have h1 := congrArg (fun x => x.factorization p) hTmul
    rw [Nat.factorization_mul hTpos.ne' (by omega),
      Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (n - k))] at h1
    simpa using h1
  set b := m + 1
  have hmb : m < p ^ b := by
    calc m < m + 1 := Nat.lt_succ_self m
      _ < 2 ^ (m + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (m + 1) := Nat.pow_le_pow_left hp.two_le _
  have hk_lt : k < p ^ b := by omega
  have hnk_lt : n - k < p ^ b := by omega
  have hj_lt : j < p ^ b := by omega
  rw [factorization_factorial_eq hp hk_lt, factorization_factorial_eq hp hnk_lt,
    factorization_eq_sum_dvd hp (by omega) hj_lt] at hfac_eq
  have h1mem : (1 : ℕ) ∈ Ico 1 b := by simp [b]; omega
  have hrest : ∑ i ∈ (Ico 1 b).erase 1, (if p ^ i ∣ j then 1 else 0) ≤
      ∑ i ∈ (Ico 1 b).erase 1, (k / p ^ i + (n - k) / p ^ i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hpi
    · have hle : p ^ i ≤ k := le_trans (Nat.le_of_dvd (by omega) hpi) hjk
      have h1 : 1 ≤ k / p ^ i := Nat.div_pos hle (pow_pos hp.pos i)
      exact Nat.le_add_right_of_le h1
    · exact Nat.zero_le _
  have hsum_j := Finset.add_sum_erase (Ico 1 b) (fun i => if p ^ i ∣ j then 1 else 0) h1mem
  have hsum_k := Finset.add_sum_erase (Ico 1 b) (fun i => k / p ^ i + (n - k) / p ^ i) h1mem
  rw [← Finset.sum_add_distrib] at hfac_eq
  have hdiv1 : k / p + (n - k) / p = m / p - 1 := by
    have hnk : n - k = m - 1 - k := by omega
    rw [hnk]
    exact div_add_compl_div hp.pos hpm (by omega) (by omega)
  have hT_ge : m / p - 2 ≤ T.factorization p := by
    have h1j : (if p ^ 1 ∣ j then 1 else 0) ≤ 1 := by split_ifs <;> omega
    simp only [pow_one] at hsum_j hsum_k h1j
    omega
  rcases hpe_dvd with ⟨u, hmu⟩
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · simp at hmu
    · exact h
  have hmp_eq : m / p = p ^ (e - 1) * u := by
    have hmul : m = p * (p ^ (e - 1) * u) := by
      rw [hmu, ← mul_assoc, ← pow_succ']
      congr 2; omega
    rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
  have he_le : e + 2 ≤ m / p := by
    rw [hmp_eq]
    exact exp_bound hm hp hnp hn2p he1 hu_pos hmu
  omega

private lemma residue_eq_zero {n : ℕ} (hn : 9 ≤ n)
    (hnp : ¬ (n + 1).Prime)
    (hn2p : ¬ (2 ∣ (n + 1) ∧ ((n + 1) / 2).Prime)) :
    residue n = 0 := by
  unfold residue
  apply Nat.mod_eq_zero_of_dvd
  refine Finset.dvd_sum fun k hk => Finset.dvd_sum fun j hj => ?_
  rw [Finset.mem_Icc] at hk hj
  exact term_dvd hn hnp hn2p hk.1 hk.2 hj.1 hj.2

private lemma harmonic_two_pow (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ k ∈ Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Icc (1 : ℕ) (2 ^ (m + 1)) =
        Icc (1 : ℕ) (2 ^ m) ∪ Ioc ((2 : ℕ) ^ m) (2 ^ (m + 1)) := by
      ext x; simp only [mem_Icc, mem_union, mem_Ioc]
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hdisj : Disjoint (Icc (1 : ℕ) (2 ^ m)) (Ioc ((2 : ℕ) ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_Icc, mem_Ioc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 2 ≤ ∑ k ∈ Ioc ((2 : ℕ) ^ m) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      have hterm : ∀ k ∈ Ioc ((2 : ℕ) ^ m) (2 ^ (m + 1)),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
        intro k hk
        rw [mem_Ioc] at hk
        apply one_div_le_one_div_of_le
        · exact_mod_cast (by have := @Nat.one_le_two_pow m; omega : 0 < k)
        · exact_mod_cast hk.2
      calc (1 : ℝ) / 2
          = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
              rw [pow_succ]; push_cast; field_simp
        _ = ∑ _k ∈ Ioc ((2 : ℕ) ^ m) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
              have : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ]; omega
              rw [this]
        _ ≤ ∑ k ∈ Ioc ((2 : ℕ) ^ m) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := Finset.sum_le_sum hterm
    push_cast
    linarith

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p).totient : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' := hs q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr fun hd => hne ((hq'.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hsub : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - (p : ℝ)⁻¹ := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]; field_simp
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hsub, ih hs]

private lemma smooth_sum_le (B : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ k ∈ (Icc (1 : ℕ) B).filter (fun k => k.factorization.support ⊆ S), (1 : ℝ) / (k : ℝ) ≤
      ∏ p ∈ S, ∑ j ∈ range (B + 1), ((p : ℝ)⁻¹) ^ j := by
  induction S using Finset.induction with
  | empty =>
    have hsub : (Icc (1 : ℕ) B).filter (fun k => k.factorization.support ⊆ ∅) ⊆ {1} := by
      intro k hk
      rw [mem_filter, mem_Icc] at hk
      rw [mem_singleton]
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)
      rw [Finsupp.prod_of_support_subset k.factorization hk.2 (fun x y => x ^ y) (fun _ _ => pow_zero _)] at hprod
      simpa using hprod.symm
    calc ∑ k ∈ (Icc (1 : ℕ) B).filter (fun k => k.factorization.support ⊆ ∅), (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), ∑ j ∈ range (B + 1), ((p : ℝ)⁻¹) ^ j := by simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    set T := (Icc (1 : ℕ) B).filter (fun k => k.factorization.support ⊆ insert p s)
    set U := (Icc (1 : ℕ) B).filter (fun k => k.factorization.support ⊆ s)
    let f : ℕ → ℕ × ℕ := fun k => (k.factorization p, k / p ^ k.factorization p)
    have hmul_back : ∀ k ∈ T, p ^ (f k).1 * (f k).2 = k := by
      intro k _
      exact Nat.mul_div_cancel' (Nat.ordProj_dvd k p)
    have hinj : Set.InjOn f (T : Set ℕ) := by
      intro a ha b hb hab
      have h1 := hmul_back a ha
      have h2 := hmul_back b hb
      rw [hab] at h1
      omega
    have hmap : T.image f ⊆ range (B + 1) ×ˢ U := by
      intro x hx
      rcases mem_image.mp hx with ⟨k, hk, rfl⟩
      have hkT := mem_filter.mp hk
      have hkI := mem_Icc.mp hkT.1
      rw [mem_product, mem_range, mem_filter, mem_Icc]
      have hfac : k.factorization p ≤ B := by
        calc k.factorization p
            ≤ 2 ^ k.factorization p := le_of_lt Nat.lt_two_pow_self
          _ ≤ p ^ k.factorization p := Nat.pow_le_pow_left hp.two_le _
          _ ≤ k := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
          _ ≤ B := hkI.2
      have hdvd : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
      have hr_pos : 0 < k / p ^ k.factorization p :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hp.pos _)
      have hr_le : k / p ^ k.factorization p ≤ B := le_trans (Nat.div_le_self _ _) hkI.2
      refine ⟨show k.factorization p < B + 1 by omega, ⟨hr_pos, hr_le⟩, ?_⟩
      intro q hq
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
      have hq_dvd_k : q ∣ k := dvd_trans hq.2.1 (Nat.div_dvd_of_dvd hdvd)
      have hq_mem : q ∈ insert p s := hkT.2 (Nat.support_factorization k ▸
        Nat.mem_primeFactors.mpr ⟨hq.1, hq_dvd_k, by omega⟩)
      rcases mem_insert.mp hq_mem with rfl | hqs
      · exfalso
        exact Nat.not_dvd_ordCompl hp (by omega : k ≠ 0) hq.2.1
      · exact hqs
    have hval : ∀ k ∈ T, (1 : ℝ) / (k : ℝ) = ((p : ℝ)⁻¹) ^ (f k).1 * ((1 : ℝ) / ((f k).2 : ℝ)) := by
      intro k hk
      have hback := hmul_back k hk
      have hcast : (k : ℝ) = (p : ℝ) ^ (f k).1 * ((f k).2 : ℝ) := by
        exact_mod_cast hback.symm
      rw [hcast, one_div, mul_inv, ← inv_pow, ← one_div ((f k).2 : ℝ)]
    calc ∑ k ∈ T, (1 : ℝ) / (k : ℝ)
        = ∑ k ∈ T, ((p : ℝ)⁻¹) ^ (f k).1 * ((1 : ℝ) / ((f k).2 : ℝ)) := Finset.sum_congr rfl hval
      _ = ∑ x ∈ T.image f, ((p : ℝ)⁻¹) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => ((p : ℝ)⁻¹) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ range (B + 1) ×ˢ U, ((p : ℝ)⁻¹) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => by positivity
      _ = (∑ j ∈ range (B + 1), ((p : ℝ)⁻¹) ^ j) * (∑ r ∈ U, (1 : ℝ) / (r : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ ≤ (∑ j ∈ range (B + 1), ((p : ℝ)⁻¹) ^ j) * (∏ q ∈ s, ∑ j ∈ range (B + 1), ((q : ℝ)⁻¹) ^ j) :=
          mul_le_mul_of_nonneg_left (ih hs) (Finset.sum_nonneg fun _ _ => by positivity)
      _ = ∏ q ∈ insert p s, ∑ j ∈ range (B + 1), ((q : ℝ)⁻¹) ^ j := by
          rw [Finset.prod_insert hps]

private lemma euler_product_bound (B : ℕ) :
    let S := (Icc (1 : ℕ) B).filter Nat.Prime
    (∑ k ∈ Icc (1 : ℕ) B, (1 : ℝ) / (k : ℝ)) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤ 1 := by
  intro S
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hS_pos : ∀ p ∈ S, 0 < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hpr : p.Prime := hS p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    linarith
  have hprod_pos : 0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := Finset.prod_pos hS_pos
  rw [← le_div_iff₀ hprod_pos, one_div, ← Finset.prod_inv_distrib]
  have hgeom : ∀ p ∈ S, ∑ j ∈ range (B + 1), ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have hpos := hS_pos p hp
    rw [← one_div (1 - (p : ℝ)⁻¹), le_div_iff₀ hpos]
    have h1 : (∑ j ∈ range (B + 1), ((p : ℝ)⁻¹) ^ j) * (1 - (p : ℝ)⁻¹) =
        1 - ((p : ℝ)⁻¹) ^ (B + 1) := by
      have := geom_sum_mul_neg ((p : ℝ)⁻¹) (B + 1)
      linarith
    have hnn : 0 ≤ ((p : ℝ)⁻¹) ^ (B + 1) := by positivity
    linarith
  have hstep1 : ∏ p ∈ S, ∑ j ∈ range (B + 1), ((p : ℝ)⁻¹) ^ j ≤
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ :=
    Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom
  have hall : (Icc (1 : ℕ) B).filter (fun k => k.factorization.support ⊆ S) = Icc (1 : ℕ) B := by
    rw [Finset.filter_eq_self]
    intro k hk q hq
    rw [mem_Icc] at hk
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    rw [mem_filter, mem_Icc]
    exact ⟨⟨hq.1.pos, le_trans (Nat.le_of_dvd (by omega) hq.2.1) hk.2⟩, hq.1⟩
  have hsmooth := smooth_sum_le B S hS
  rw [hall] at hsmooth
  exact le_trans hsmooth hstep1

private lemma card_coprime_le (N M : ℕ) (hM : 0 < M) :
    ((Icc 1 N).filter (fun x => M.Coprime x)).card ≤ (N / M + 1) * M.totient := by
  have hinj : Set.InjOn (fun x => (x / M, x % M))
      (((Icc 1 N).filter (fun x => M.Coprime x)) : Set ℕ) := by
    intro a _ b _ hab
    have h1 : a / M = b / M := congrArg Prod.fst hab
    have h2 : a % M = b % M := congrArg Prod.snd hab
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    rw [← ha, ← hb, h1, h2]
  have hsub : ((Icc 1 N).filter (fun x => M.Coprime x)).image (fun x => (x / M, x % M)) ⊆
      range (N / M + 1) ×ˢ (range M).filter M.Coprime := by
    intro p hp
    rcases mem_image.mp hp with ⟨x, hx, rfl⟩
    rw [mem_filter, mem_Icc] at hx
    rw [mem_product, mem_range, mem_filter, mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.2), Nat.mod_lt x hM, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hx.2.gcd_eq_one
  calc ((Icc 1 N).filter (fun x => M.Coprime x)).card
      = (((Icc 1 N).filter (fun x => M.Coprime x)).image (fun x => (x / M, x % M))).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (range (N / M + 1) ×ˢ (range M).filter M.Coprime).card := Finset.card_le_card hsub
    _ = (N / M + 1) * M.totient := by
          rw [Finset.card_product, Finset.card_range, Nat.totient_eq_card_coprime]

private lemma card_primes_le (N B : ℕ) :
    let S := (Icc 1 B).filter Nat.Prime
    let M := ∏ p ∈ S, p
    ((Icc 1 N).filter Nat.Prime).card ≤ S.card + (N / M + 1) * M.totient := by
  intro S M
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hM : 0 < M := Finset.prod_pos fun p hp => (hS p hp).pos
  have hsub : (Icc 1 N).filter Nat.Prime ⊆ S ∪ (Icc 1 N).filter (fun x => M.Coprime x) := by
    intro q hq
    rw [mem_filter] at hq
    by_cases hqS : q ∈ S
    · exact mem_union_left _ hqS
    · apply mem_union_right
      rw [mem_filter]
      refine ⟨hq.1, ?_⟩
      refine Nat.Coprime.prod_left fun p hp => ?_
      have hp' := hS p hp
      have hne : p ≠ q := fun h => hqS (h ▸ hp)
      exact (hp'.coprime_iff_not_dvd).mpr fun hd =>
        hne ((hq.2.eq_one_or_self_of_dvd p hd).resolve_left hp'.ne_one)
  calc ((Icc 1 N).filter Nat.Prime).card
      ≤ (S ∪ (Icc 1 N).filter (fun x => M.Coprime x)).card := Finset.card_le_card hsub
    _ ≤ S.card + ((Icc 1 N).filter (fun x => M.Coprime x)).card := Finset.card_union_le _ _
    _ ≤ S.card + (N / M + 1) * M.totient := Nat.add_le_add_left (card_coprime_le N M hM) _

private lemma card_nonzero_le (N : ℕ) :
    ((Icc 1 N).filter (fun n => residue n ≠ 0)).card ≤
      8 + 2 * ((Icc 1 (N + 1)).filter Nat.Prime).card := by
  set A := (Icc 1 N).filter (fun n => residue n ≠ 0)
  set A0 := A.filter (fun n => n ≤ 8)
  set A1 := A.filter (fun n => (n + 1).Prime)
  set A2 := A.filter (fun n => 2 ∣ (n + 1) ∧ ((n + 1) / 2).Prime)
  have hcov : A ⊆ A0 ∪ (A1 ∪ A2) := by
    intro n hn
    by_cases h8 : n ≤ 8
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, h8⟩)
    · apply mem_union_right
      by_cases hp : (n + 1).Prime
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, hp⟩)
      · apply mem_union_right
        by_cases h2p : 2 ∣ (n + 1) ∧ ((n + 1) / 2).Prime
        · exact mem_filter.mpr ⟨hn, h2p⟩
        · exfalso
          exact (mem_filter.mp hn).2 (residue_eq_zero (by omega) hp h2p)
  have hA0 : A0.card ≤ 8 := by
    have : A0 ⊆ Icc 1 8 := by
      intro n hn
      rw [mem_filter, mem_filter, mem_Icc] at hn
      rw [mem_Icc]; omega
    exact le_trans (Finset.card_le_card this) (by simp)
  have hA1 : A1.card ≤ ((Icc 1 (N + 1)).filter Nat.Prime).card := by
    have hinj : Set.InjOn (fun n => n + 1) (A1 : Set ℕ) := fun a _ b _ h => by dsimp at h; omega
    have hsub : A1.image (fun n => n + 1) ⊆ (Icc 1 (N + 1)).filter Nat.Prime := by
      intro x hx
      rcases mem_image.mp hx with ⟨n, hn, rfl⟩
      rw [mem_filter, mem_filter, mem_Icc] at hn
      rw [mem_filter, mem_Icc]; exact ⟨by omega, hn.2⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hA2 : A2.card ≤ ((Icc 1 (N + 1)).filter Nat.Prime).card := by
    have hinj : Set.InjOn (fun n => (n + 1) / 2) (A2 : Set ℕ) := by
      intro a ha b hb h
      dsimp at h
      have ha2 : 2 ∣ a + 1 := (mem_filter.mp ha).2.1
      have hb2 : 2 ∣ b + 1 := (mem_filter.mp hb).2.1
      omega
    have hsub : A2.image (fun n => (n + 1) / 2) ⊆ (Icc 1 (N + 1)).filter Nat.Prime := by
      intro x hx
      rcases mem_image.mp hx with ⟨n, hn, rfl⟩
      rw [mem_filter, mem_filter, mem_Icc] at hn
      rw [mem_filter, mem_Icc]
      exact ⟨⟨hn.2.2.pos, by omega⟩, hn.2.2⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le A0 (A1 ∪ A2)
  have h3 := Finset.card_union_le A1 A2
  omega

theorem main_proof : type_of% @OMA.S_oeis_a091529.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / ε)
  set B := 2 ^ m
  set S := (Icc 1 B).filter Nat.Prime
  set M := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hS p hp).pos
  have hM_rpos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have htot_ratio : 2 * ((M.totient : ℝ) / M) < ε / 2 := by
    have hharm := harmonic_two_pow m
    have heul := euler_product_bound B
    have htot := totient_prod_primes S hS
    have hsum_pos : (0 : ℝ) < 1 + (m : ℝ) / 2 := by positivity
    have hprod_nn : 0 ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
      rw [← htot]; positivity
    have h1 : (1 + (m : ℝ) / 2) * ((M.totient : ℝ) / M) ≤ 1 := by
      rw [htot]
      exact le_trans (mul_le_mul_of_nonneg_right hharm hprod_nn) heul
    have h2 : (M.totient : ℝ) / M ≤ 1 / (1 + (m : ℝ) / 2) := by
      rw [le_div_iff₀ hsum_pos]; linarith
    have h3 : 2 / (1 + (m : ℝ) / 2) < ε / 2 := by
      rw [div_lt_iff₀ hsum_pos]
      have hm' : 8 / ε < (m : ℝ) := hm
      have h4 : 8 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm'
      linarith
    have h2' : 2 * (1 / (1 + (m : ℝ) / 2)) = 2 / (1 + (m : ℝ) / 2) := by ring
    linarith
  set C : ℝ := 8 + 2 * (S.card : ℝ) + 4 * (M.totient : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * C / ε + 1)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_rpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge : 2 * C / ε + 1 < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hcnt1 := card_nonzero_le N
  have hcnt2 : ((Icc 1 (N + 1)).filter Nat.Prime).card ≤ S.card + ((N + 1) / M + 1) * M.totient :=
    card_primes_le (N + 1) B
  have hdiv_le : (((N + 1) / M : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / M := by
    rw [le_div_iff₀ hM_rpos]
    exact_mod_cast Nat.div_mul_le_self (N + 1) M
  have h1M : (1 : ℝ) / M ≤ 1 := by
    rw [div_le_one hM_rpos]; exact_mod_cast hM_pos
  have hnum : (((Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) ≤
      C + 2 * ((M.totient : ℝ) / M) * N := by
    have hle : (((Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) ≤
        8 + 2 * ((S.card : ℝ) + ((((N + 1) / M : ℕ) : ℝ) + 1) * (M.totient : ℝ)) := by
      have : ((Icc 1 N).filter (fun n => residue n ≠ 0)).card ≤
          8 + 2 * (S.card + ((N + 1) / M + 1) * M.totient) := by omega
      exact_mod_cast this
    have hstep : ((((N + 1) / M : ℕ) : ℝ) + 1) ≤ (N : ℝ) / M + 2 := by
      have : ((N : ℝ) + 1) / M = (N : ℝ) / M + 1 / M := add_div _ _ _
      linarith
    have htot_nn : (0 : ℝ) ≤ M.totient := by positivity
    have hmul : ((((N + 1) / M : ℕ) : ℝ) + 1) * (M.totient : ℝ) ≤
        ((N : ℝ) / M + 2) * (M.totient : ℝ) :=
      mul_le_mul_of_nonneg_right hstep htot_nn
    have heq : 2 * ((N : ℝ) / M * (M.totient : ℝ)) = 2 * ((M.totient : ℝ) / M) * N := by ring
    dsimp [C]
    linarith
  have hCdiv : C / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_rpos]
    have h1 : 2 * C / ε < (N : ℝ) := by linarith
    have h2 : 2 * C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  calc (((Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) / (N : ℝ)
      ≤ (C + 2 * ((M.totient : ℝ) / M) * N) / (N : ℝ) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hN_rpos)
    _ = C / (N : ℝ) + 2 * ((M.totient : ℝ) / M) := by
        rw [add_div, mul_div_cancel_right₀ _ hN_rpos.ne']
    _ < ε / 2 + ε / 2 := add_lt_add hCdiv htot_ratio
    _ = ε := by ring

end OMA.P_oeis_a091529

theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main :=
  OMA.P_oeis_a091529.main_proof
