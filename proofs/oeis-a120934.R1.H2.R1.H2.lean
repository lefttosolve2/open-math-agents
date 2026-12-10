import OMAReductions.R_oeis_a120934_R1_H2_R1

/-!
Arbitrarily Late Prime Gaps Exceeding `Real.log q`

Proves `OMA.R_oeis_a120934_R1_H2_R1.H2`: for every `b : ℕ`, there is a prime `q ≥ b` whose next
prime `r > q` satisfies `Real.log (q : ℝ) < ((r - q : ℕ) : ℝ)`.

Method (two-sided primorial CRT):
1. Prove the elementary Erdos primorial bound `primorial N ≤ 4 ^ N` using `(2*k+1).choose k ≤ 4 ^ k`.
2. For `N = max 50 (b + 2)`, pick primes `q1 ∈ (N, 2*N]` and `q2 ∈ (2*N, 4*N]` by Bertrand's
   postulate, and use the Chinese Remainder Theorem to build `a ∈ [M, 2*M)` (`M = P * q1 * q2`)
   with `P ∣ a`, `q1 ∣ a - 1`, `q2 ∣ a + 1`.
3. Every integer in `[a - N, a + N]` is composite (for `2 ≤ j ≤ N`, `j.minFac ≤ N` divides both
   `a` and `j`, hence both `a + j` and `a - j`). Taking `q` to be the largest prime below `a - N`
   gives `b ≤ q`, `r - q > 2 * N` for every prime `r > q`, and `q < 16 * N ^ 2 * 4 ^ N < 5 ^ N ≤ exp (2 * N)`.
-/

namespace OMA.A120934Gap

open Finset

private def primorial (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p

private lemma primorial_pos (N : ℕ) : 0 < primorial N := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private lemma dvd_primorial {N p : ℕ} (hp : p.Prime) (hpN : p ≤ N) : p ∣ primorial N := by
  unfold primorial
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpN⟩, hp⟩)

private lemma choose_two_mul_add_one_le (k : ℕ) : (2 * k + 1).choose k ≤ 4 ^ k := by
  have hsum : ∑ i ∈ Finset.range (2 * k + 2), (2 * k + 1).choose i = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hle : ∑ i ∈ ({k, k + 1} : Finset ℕ), (2 * k + 1).choose i ≤
      ∑ i ∈ Finset.range (2 * k + 2), (2 * k + 1).choose i :=
    Finset.sum_le_sum_of_subset hsub
  have hne : k ≠ k + 1 := by omega
  rw [Finset.sum_pair hne, hsum] at hle
  have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega] at h
    exact h
  rw [hsymm] at hle
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  omega

private lemma primorial_le_four_pow : ∀ N : ℕ, primorial N ≤ 4 ^ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases Nat.lt_or_ge N 3 with hlt | hge
    · interval_cases N
      · simp [primorial]
      · have h1 : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by decide
        unfold primorial
        rw [h1]
        simp
      · have h2 : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
        simp [primorial, h2]
    · by_cases heven : N % 2 = 0
      · have hnp : ¬ N.Prime := by
          intro hp
          have h2 : 2 ∣ N := Nat.dvd_of_mod_eq_zero heven
          rcases (Nat.dvd_prime hp).mp h2 with h | h <;> omega
        have heq : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 1 (N - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hgt
            have hpN : p = N := by omega
            exact hnp (hpN ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        have hprev := ih (N - 1) (by omega)
        calc primorial N = primorial (N - 1) := by unfold primorial; rw [heq]
          _ ≤ 4 ^ (N - 1) := hprev
          _ ≤ 4 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
      · let k : ℕ := N / 2
        have hN : N = 2 * k + 1 := by omega
        have hk1 : 1 ≤ k := by omega
        let S1 : Finset ℕ := (Finset.Icc 1 (k + 1)).filter Nat.Prime
        let S2 : Finset ℕ := (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
          have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
          omega
        have hunion : (Finset.Icc 1 N).filter Nat.Prime = S1 ∪ S2 := by
          ext p
          simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          by_cases hp : p.Prime
          · simp [hp]
            omega
          · simp [hp]
        have hprod_eq : primorial N = primorial (k + 1) * ∏ p ∈ S2, p := by
          unfold primorial
          rw [hunion, Finset.prod_union hdisj]
        have hdvd_each : ∀ p ∈ S2, p ∣ (2 * k + 1).choose k := by
          intro p hpS2
          obtain ⟨hpIoc, hp⟩ := Finset.mem_filter.mp hpS2
          obtain ⟨hpgt, hple⟩ := Finset.mem_Ioc.mp hpIoc
          have hfac := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
          rw [show 2 * k + 1 - k = k + 1 by omega] at hfac
          have hdiv_all : p ∣ (2 * k + 1).choose k * k.factorial * (k + 1).factorial := by
            rw [hfac]
            exact Nat.dvd_factorial hp.pos hple
          have hnd1 : ¬ p ∣ (k + 1).factorial := fun h => by
            have := hp.dvd_factorial.mp h; omega
          have hnd2 : ¬ p ∣ k.factorial := fun h => by
            have := hp.dvd_factorial.mp h; omega
          have h1 : p ∣ (2 * k + 1).choose k * k.factorial :=
            (hp.dvd_mul.mp hdiv_all).resolve_right hnd1
          exact (hp.dvd_mul.mp h1).resolve_right hnd2
        have hprod_dvd : (∏ p ∈ S2, p) ∣ (2 * k + 1).choose k := by
          have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ∣ (2 * k + 1).choose k) →
              (∏ p ∈ T, p) ∣ (2 * k + 1).choose k := by
            intro T
            induction T using Finset.induction_on with
            | empty => intros; simp
            | insert a T ha ih =>
              intro hpr hdvd
              rw [Finset.prod_insert ha]
              have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a T)
              have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
                Nat.Coprime.prod_right fun p hp =>
                  (Nat.coprime_primes ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mpr (fun h => ha (h ▸ hp))
              exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a T))
                (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
                  (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))
          exact haux S2 (fun p hp => (Finset.mem_filter.mp hp).2) hdvd_each
        have hprod_le : ∏ p ∈ S2, p ≤ 4 ^ k :=
          (Nat.le_of_dvd (Nat.choose_pos (by omega)) hprod_dvd).trans (choose_two_mul_add_one_le k)
        have hih := ih (k + 1) (by omega)
        calc primorial N = primorial (k + 1) * ∏ p ∈ S2, p := hprod_eq
          _ ≤ 4 ^ (k + 1) * 4 ^ k := Nat.mul_le_mul hih hprod_le
          _ = 4 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega
          _ = 4 ^ N := by rw [← hN]

private lemma sixteen_sq_four_pow_lt_five_pow : ∀ n : ℕ, 50 ≤ n → 16 * n ^ 2 * 4 ^ n < 5 ^ n := by
  intro n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hstep := ih (by omega)
    have hquad : 4 * (50 + (t + 1)) ^ 2 ≤ 5 * (50 + t) ^ 2 := by nlinarith
    calc 16 * (50 + (t + 1)) ^ 2 * 4 ^ (50 + (t + 1))
        = (4 * (50 + (t + 1)) ^ 2) * (16 * 4 ^ (50 + t)) := by
            rw [show 50 + (t + 1) = (50 + t) + 1 by omega, pow_succ]; ring
      _ ≤ (5 * (50 + t) ^ 2) * (16 * 4 ^ (50 + t)) := Nat.mul_le_mul_right _ hquad
      _ = 5 * (16 * (50 + t) ^ 2 * 4 ^ (50 + t)) := by ring
      _ < 5 * 5 ^ (50 + t) := Nat.mul_lt_mul_of_pos_left hstep (by decide)
      _ = 5 ^ (50 + (t + 1)) := by
            rw [show 50 + (t + 1) = (50 + t) + 1 by omega, pow_succ']

private lemma five_le_exp_two : (5 : ℝ) ≤ Real.exp 2 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h1 4
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  linarith

private lemma coprime_primorial_of_gt {N q : ℕ} (hq : q.Prime) (hgt : N < q) :
    Nat.Coprime (primorial N) q := by
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hdvd
  unfold primorial at hdvd
  obtain ⟨p, hp_mem, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
  obtain ⟨hpIcc, hp⟩ := Finset.mem_filter.mp hp_mem
  have hpeq : q = p := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
  have hpN := (Finset.mem_Icc.mp hpIcc).2
  omega

end OMA.A120934Gap

theorem OMA.solution : OMA.R_oeis_a120934_R1_H2_R1.H2 := by
  intro b
  let N : ℕ := max 50 (b + 2)
  have hN50 : 50 ≤ N := le_max_left 50 (b + 2)
  have hNb : b + 2 ≤ N := le_max_right 50 (b + 2)
  let P : ℕ := OMA.A120934Gap.primorial N
  have hP_pos : 0 < P := OMA.A120934Gap.primorial_pos N
  have hP_le : P ≤ 4 ^ N := OMA.A120934Gap.primorial_le_four_pow N
  have h2P : 2 ∣ P := OMA.A120934Gap.dvd_primorial Nat.prime_two (by omega)
  have hP2 : 2 ≤ P := Nat.le_of_dvd hP_pos h2P
  obtain ⟨q1, hq1, hq1_gt, hq1_le⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  obtain ⟨q2, hq2, hq2_gt, hq2_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hcop1 : Nat.Coprime P q1 := OMA.A120934Gap.coprime_primorial_of_gt hq1 hq1_gt
  have hcop2 : Nat.Coprime P q2 := OMA.A120934Gap.coprime_primorial_of_gt hq2 (by omega)
  have hcop12 : Nat.Coprime q1 q2 := (Nat.coprime_primes hq1 hq2).mpr (by omega)
  have hcop_all : Nat.Coprime (P * q1) q2 := hcop2.mul_left hcop12
  let x1 := Nat.chineseRemainder hcop1 0 1
  let x2 := Nat.chineseRemainder hcop_all x1.1 (q2 - 1)
  let M : ℕ := P * q1 * q2
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos hP_pos hq1.pos) hq2.pos
  have hM_big : 4 * N ^ 2 < M := by
    have h1 : 2 * N < P * q1 := by nlinarith
    have h2 : (2 * N) * (2 * N) < (P * q1) * q2 :=
      (Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < 2 * N)).trans
        (Nat.mul_lt_mul_of_pos_left hq2_gt (Nat.mul_pos hP_pos hq1.pos))
    have h3 : 4 * N ^ 2 = (2 * N) * (2 * N) := by ring
    dsimp only [M]
    omega
  let a : ℕ := x2.1 % M + M
  have ha_ge : M ≤ a := Nat.le_add_left M (x2.1 % M)
  have ha_lt : a < 2 * M := by
    have := Nat.mod_lt x2.1 hM_pos
    omega
  have ha_mod : a ≡ x2.1 [MOD M] := by
    dsimp only [a]
    rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_mod]
  have haP : P ∣ a := by
    have h1 : a ≡ x2.1 [MOD P] := ha_mod.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right P q1) q2)
    have h2 : x2.1 ≡ x1.1 [MOD P] := x2.2.1.of_dvd (dvd_mul_right P q1)
    have h3 : a ≡ 0 [MOD P] := (h1.trans h2).trans x1.2.1
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h3)
  have ha_sub1 : q1 ∣ a - 1 := by
    have h1 : a ≡ x2.1 [MOD q1] := ha_mod.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left q1 P) q2)
    have h2 : x2.1 ≡ x1.1 [MOD q1] := x2.2.1.of_dvd (dvd_mul_left q1 P)
    have h3 : a ≡ 1 [MOD q1] := (h1.trans h2).trans x1.2.2
    have h4 : (a - 1) + 1 ≡ 0 + 1 [MOD q1] := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ a), zero_add]
      exact h3
    have h5 : a - 1 ≡ 0 [MOD q1] := Nat.ModEq.add_right_cancel' 1 h4
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h5)
  have ha_add1 : q2 ∣ a + 1 := by
    have h1 : a ≡ x2.1 [MOD q2] := ha_mod.of_dvd (dvd_mul_left q2 (P * q1))
    have h2 : a ≡ q2 - 1 [MOD q2] := h1.trans x2.2.2
    have h3 : a + 1 ≡ (q2 - 1) + 1 [MOD q2] := h2.add_right 1
    rw [Nat.sub_add_cancel hq2.one_le] at h3
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h3)
  have hcomp_win : ∀ k : ℕ, a - N ≤ k → k ≤ a + N → ¬ k.Prime := by
    intro k hklo hkhi hkp
    have haN_gt : 4 * N < a - N := by
      have h5 : 5 * N < a := by nlinarith
      omega
    by_cases hka : k = a
    · subst hka
      have h2a : 2 ∣ a := dvd_trans h2P haP
      rcases (Nat.dvd_prime hkp).mp h2a with h | h <;> omega
    · by_cases hkm1 : k = a - 1
      · subst hkm1
        rcases (Nat.dvd_prime hkp).mp ha_sub1 with h | h
        · exact hq1.ne_one h
        · omega
      · by_cases hkp1 : k = a + 1
        · subst hkp1
          rcases (Nat.dvd_prime hkp).mp ha_add1 with h | h
          · exact hq2.ne_one h
          · omega
        · by_cases hlt : k < a
          · let j : ℕ := a - k
            have hj2 : 2 ≤ j := by omega
            have hjN : j ≤ N := by omega
            let p : ℕ := j.minFac
            have hp : p.Prime := Nat.minFac_prime (by omega)
            have hpj : p ∣ j := Nat.minFac_dvd j
            have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hpj).trans hjN
            have hpa : p ∣ a := dvd_trans (OMA.A120934Gap.dvd_primorial hp hpN) haP
            have hpk : p ∣ k := (Nat.dvd_add_left hpj).mp (by rwa [show k + j = a by omega])
            rcases (Nat.dvd_prime hkp).mp hpk with h | h
            · exact hp.ne_one h
            · omega
          · let j : ℕ := k - a
            have hj2 : 2 ≤ j := by omega
            have hjN : j ≤ N := by omega
            let p : ℕ := j.minFac
            have hp : p.Prime := Nat.minFac_prime (by omega)
            have hpj : p ∣ j := Nat.minFac_dvd j
            have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hpj).trans hjN
            have hpa : p ∣ a := dvd_trans (OMA.A120934Gap.dvd_primorial hp hpN) haP
            have hpk : p ∣ k := by
              have hadd : p ∣ a + j := Nat.dvd_add hpa hpj
              rwa [show a + j = k by omega] at hadd
            rcases (Nat.dvd_prime hkp).mp hpk with h | h
            · exact hp.ne_one h
            · omega
  obtain ⟨p0, hp0, hp0_gt, hp0_le⟩ := Nat.exists_prime_lt_and_le_two_mul (max 1 b) (by omega)
  have hp0_lt : p0 < a - N := by
    have h5 : 5 * N < a := by nlinarith
    have hmb : max 1 b ≤ N := by omega
    omega
  let primesBelow : Finset ℕ := (Finset.range (a - N)).filter Nat.Prime
  have hpb_ne : primesBelow.Nonempty :=
    ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp0_lt, hp0⟩⟩
  let q : ℕ := primesBelow.max' hpb_ne
  have hq_mem : q ∈ primesBelow := Finset.max'_mem primesBelow hpb_ne
  have hq_lt : q < a - N := Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1
  have hq_prime : q.Prime := (Finset.mem_filter.mp hq_mem).2
  have hbq : b ≤ q := by
    have hp0_mem : p0 ∈ primesBelow :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp0_lt, hp0⟩
    have hle : p0 ≤ q := Finset.le_max' primesBelow p0 hp0_mem
    have : b ≤ max 1 b := le_max_right 1 b
    omega
  refine ⟨q, hbq, hq_prime, fun r hqr hr => ?_⟩
  have hr_ge : a - N ≤ r := by
    by_contra hlt
    have hr_mem : r ∈ primesBelow :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr⟩
    have := Finset.le_max' primesBelow r hr_mem
    omega
  have hr_gt : a + N < r := by
    by_contra hle
    exact hcomp_win r hr_ge (by omega) hr
  have hgap : 2 * N < r - q := by omega
  have hq_bound : q < 5 ^ N := by
    have hM_le : M ≤ 4 ^ N * (2 * N) * (4 * N) := by
      calc M = P * q1 * q2 := rfl
        _ ≤ 4 ^ N * (2 * N) * (4 * N) :=
            Nat.mul_le_mul (Nat.mul_le_mul hP_le hq1_le) (by omega : q2 ≤ 4 * N)
    have h2M : 2 * M ≤ 16 * N ^ 2 * 4 ^ N := by
      have : 2 * (4 ^ N * (2 * N) * (4 * N)) = 16 * N ^ 2 * 4 ^ N := by ring
      omega
    have hlt5 := OMA.A120934Gap.sixteen_sq_four_pow_lt_five_pow N hN50
    omega
  have hq_exp : (q : ℝ) < Real.exp (2 * (N : ℝ)) := by
    have h1 : (q : ℝ) < (5 : ℝ) ^ N := by exact_mod_cast hq_bound
    have h2 : (5 : ℝ) ^ N ≤ (Real.exp 2) ^ N :=
      pow_le_pow_left₀ (by norm_num) OMA.A120934Gap.five_le_exp_two N
    rw [← Real.exp_nat_mul] at h2
    have h3 : (N : ℝ) * 2 = 2 * (N : ℝ) := by ring
    rw [h3] at h2
    exact lt_of_lt_of_le h1 h2
  have hlog : Real.log (q : ℝ) < 2 * (N : ℝ) :=
    (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hq_prime.pos)).mpr hq_exp
  have hgapR : 2 * (N : ℝ) < ((r - q : ℕ) : ℝ) := by exact_mod_cast hgap
  exact hlog.trans hgapR
