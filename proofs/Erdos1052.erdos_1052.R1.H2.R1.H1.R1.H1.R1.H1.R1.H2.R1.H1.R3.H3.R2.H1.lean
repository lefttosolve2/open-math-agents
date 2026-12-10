import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2
/- References:
S. W. Graham, Unitary perfect numbers with squarefree odd part, Fibonacci Quarterly 27 (1989), 317–322. https://www.fq.math.ca/27-4.html
adammcarter, Lean path and Mersenne tail bounds (2026), proofs/Erdos1052.erdos_1052.R1.H1.lean.
Repository mod-nine and valuation argument (2026), reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R1.lean.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti B_step mersenne_small one_add_le_B path_bound tail_bound two_mul_le)

open Finset
namespace Prefix1052
theorem exists_child : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧ (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 := fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

private lemma mod_nine {a : ℕ} (hmod : a % 6 = 1) : (2 ^ a + 1) % 9 = 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 6 * k + 1 := ⟨a / 6, by omega⟩
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma fac_three_of_mod_nine {N : ℕ} (h : N % 9 = 3) : N.factorization 3 = 1 := by
  have hne : N ≠ 0 := by omega
  have h1 : 3 ^ 1 ∣ N := by norm_num; omega
  have h2 : ¬ 3 ^ 2 ∣ N := by norm_num; omega
  rw [Nat.prime_three.pow_dvd_iff_le_factorization hne] at h1 h2
  omega

private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def T : ℚ := 26 / 25
private def cost (p : ℕ) : ℕ := if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

private structure Context (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)
  closed : ∀ c, c.Prime → 3 < c → ∀ p ∈ P, c ∣ p+1 → c ∈ P
  uniqueParent : ∀ c ∈ P, ∀ p ∈ P, ∀ r ∈ P, c ∣ p+1 → c ∣ r+1 → p = r
  budget : ∑ p ∈ P, cost p ≤ 4
  lower : 189 / 100 < ∏ p ∈ P, A p

private lemma contextOf {a : ℕ} {P : Finset ℕ} (hbig : 2^80 < a)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p)) (hmod : a % 6 = 1) : Context P := by
  have hPne : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1ne : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hA : 2 ^ a + 1 ≠ 0 := by positivity
  have hB : 2 ^ (a + 1) ≠ 0 := by positivity
  have hprod1 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1ne
  have hprod : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hPne
  have hfacL : ∀ r, ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization r =
      (2 ^ a + 1).factorization r + (256 : ℕ).factorization r +
        ∑ p ∈ P, (p + 1).factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod1, Nat.factorization_mul hA (by norm_num),
      Nat.factorization_prod hP1ne]
    simp [Finsupp.coe_finset_sum, Finset.sum_apply]
  have hfacR : ∀ r, (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization r =
      (2 ^ (a + 1)).factorization r + (243 : ℕ).factorization r +
        ∑ p ∈ P, p.factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod, Nat.factorization_mul hB (by norm_num),
      Nat.factorization_prod hPne]
    simp [Finsupp.coe_finset_sum, Finset.sum_apply]
  -- valuations at 3
  have E3 : ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization 3 =
      (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization 3 := by rw [E]
  have v3A : (2 ^ a + 1).factorization 3 = 1 := fac_three_of_mod_nine (mod_nine hmod)
  have v3C : (256 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have v3B : (2 ^ (a + 1)).factorization 3 = 0 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization]
  have v3D : (243 : ℕ).factorization 3 = 5 := by
    rw [show (243 : ℕ) = 3 ^ 5 by norm_num, Nat.factorization_pow, Nat.prime_three.factorization]
    simp
  have v3p : ∑ p ∈ P, p.factorization 3 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3
    have := (hP p hp).2.1
    omega
  rw [hfacL, hfacR, v3A, v3B, v3C, v3D, v3p] at E3
  have S3 : ∑ p ∈ P, (p + 1).factorization 3 = 4 := by omega

  have other : ∀ c, c.Prime → 3 < c → (∑ p ∈ P, (p+1).factorization c) ≤
      ∑ p ∈ P, p.factorization c := by
    intro c hc hc3
    have hc2 : c ≠ 2 := by omega
    have hc3' : c ≠ 3 := by omega
    have H := (hfacL c).symm.trans ((congrArg (fun n : ℕ => n.factorization c) E).trans (hfacR c))
    have hzero : (2^(a+1)).factorization c = 0 := by
      simp [Nat.factorization_pow, Nat.prime_two.factorization, Finsupp.single_apply, hc2, Ne.symm hc2]
    have hzero' : (243:ℕ).factorization c = 0 := by
      rw [show (243:ℕ) = 3^5 by decide, Nat.factorization_pow, Nat.prime_three.factorization]
      simp [Finsupp.single_apply, hc3', Ne.symm hc3']
    omega
  have sumP : ∀ c, c.Prime → (∑ p ∈ P, p.factorization c) = if c ∈ P then 1 else 0 := by
    intro c hc
    simp only [Finset.sum_congr rfl (fun p hp => congrArg (fun f : ℕ →₀ ℕ => f c) (hP p hp).1.factorization), Finsupp.single_apply]
    simp
  have vone : ∀ c, c.Prime → ∀ p, c ∣ p+1 → 1 ≤ (p+1).factorization c := by
    intro c hc p hd
    exact hc.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p) |>.mp (by simpa using hd)
  constructor
  · exact hP
  · intro c hc hc3 p hp hd
    have h := other c hc hc3
    rw [sumP c hc] at h
    have := Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization c) (fun _ _ => Nat.zero_le _) hp
    have := vone c hc p hd
    split at h <;> omega
  · intro c hc p hp r hr hdp hdr
    by_contra hne
    have h := other c (hP c hc).1 (hP c hc).2.1
    rw [sumP c (hP c hc).1, if_pos hc] at h
    have hs : ({p,r}:Finset ℕ) ⊆ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hl := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (x+1).factorization c) hs (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at hl
    have := vone c (hP c hc).1 p hdp
    have := vone c (hP c hc).1 r hdr
    omega
  · rw [← S3]
    apply Finset.sum_le_sum
    intro p hp
    unfold cost
    split
    · apply (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp
      assumption
    · split
      · exact vone 3 Nat.prime_three p (by assumption)
      · omega
  · have hpos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
    have eq : (((2:ℚ)^a + 1) * 256) * (∏ p ∈ P, ((p:ℚ)+1)) =
        (2:ℚ)^(a+1) * 243 * (∏ p ∈ P, (p:ℚ)) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℚ)) E
    have he : (∏ p ∈ P, A p) * (∏ p ∈ P, (p:ℚ)) = ∏ p ∈ P, ((p:ℚ)+1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have h : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      unfold A
      field_simp
      <;> ring
    rw [← he, ← mul_assoc, pow_succ] at eq
    have ee := mul_right_cancel₀ hpos.ne' eq
    have h256 : (256:ℚ) ≤ 2^a := by
      calc (256:ℚ) = 2^8 := by norm_num
           _ ≤ 2^a := pow_le_pow_right₀ (by norm_num) (by omega)
    by_contra! h
    have hu := mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ (2^a+1)*256)
    linarith

-- Each path contributes at most its starting weight. The adjustment factors
-- account for the finitely many starts exceeding the uniform charge per factor of three.
private structure Certificate (ban : Finset ℕ) where
  w : ℕ → ℚ
  d : ℕ → ℚ
  S : Finset ℕ
  bounds : ∀ p, 3 < p → A p ≤ w p ∧ w p ≤ B p
  step : ∀ c p, c ∉ ban → p ∉ ban → p ∉ ({23,137,547}:Finset ℕ) → 3 < c → 3 < p →
    p.Prime → c ∣ p+1 → 2*c ≤ p+1 → ¬ 3 ∣ p+1 → A c * w p ≤ w c
  unit : ∀ p, 1 ≤ d p
  support : ∀ p, p ∉ S → d p = 1
  charged : ∀ p, p ∉ ban → p ∉ ({23,137,547}:Finset ℕ) → p.Prime → 3 < p → 3 ∣ p+1 →
    w p ≤ d p * T ^ cost p
  mers : ∀ p, p ∉ ban → p = 7 ∨ p = 31 ∨ p = 127 → w p ≤ d p
  cap : (∏ p ∈ S, d p) * T^4 * (2048/2047) ≤ 189/100

private theorem exclude {ban P : Finset ℕ} (K : Certificate ban) (C : Context P)
    (avoid : ∀ p ∈ P, p ∉ ban) : False := by
  classical
  obtain ⟨g,hg⟩ := exists_child
  have gp : ∀ q ∈ P, g q ∈ P → (g q).Prime ∧ g q ≠ 2 := by
    intro q hq h
    exact (hg q).2.2.1 (by have := (C.prime _ h).2.1; omega)
  have double : ∀ q ∈ P, g q ∈ P → 2*g q ≤ q+1 := by
    intro q hq h
    exact two_mul_le (gp q hq h).1 (gp q hq h).2 (C.prime q hq).1
      (by have := (C.prime q hq).2.1; omega) (hg q).1
  have path := path_bound g K.w P.card P rfl (fun q hq => (C.prime q hq).1.pos)
    (fun q hq h => by have := double q hq h; have := (C.prime _ h).2.1; omega)
    (fun q hq r hr h he => C.uniqueParent _ h q hq r hr (hg q).1 (he ▸ (hg r).1))
    (fun q hq => (K.bounds q (C.prime q hq).2.1).1)
    (fun q hq h => K.step _ _ (avoid _ h) (avoid q hq) (C.prime q hq).2.2
      (C.prime _ h).2.1 (C.prime q hq).2.1 (C.prime q hq).1 (hg q).1 (double q hq h)
      (fun hd => by have := (hg q).2.2.2 3 Nat.prime_three (by decide) hd
                    have := (C.prime _ h).2.1
                    omega))
  let L := P.filter (fun q => g q ∉ P)
  let R := L.filter (fun q => g q = 1 ∧ 8191 ≤ q)
  let U := L.filter (fun q => ¬ (g q = 1 ∧ 8191 ≤ q))
  have lmem {q} (h : q ∈ L) : q ∈ P := (mem_filter.mp h).1
  have rmem {q} (h : q ∈ R) : q ∈ L ∧ g q = 1 ∧ 8191 ≤ q := mem_filter.mp h
  have umem {q} (h : q ∈ U) : q ∈ P := lmem (mem_filter.mp h).1
  have wpos {q} (h : q ∈ P) : 0 ≤ K.w q := by
    apply le_trans _ (K.bounds q (C.prime q h).2.1).1
    unfold A
    positivity
  have tail : (∏ q ∈ R, K.w q) ≤ 2048/2047 := by
    calc
      _ ≤ ∏ q ∈ R, B q := prod_le_prod (fun q h => wpos (lmem (rmem h).1))
        (fun q h => (K.bounds q (C.prime q (lmem (rmem h).1)).2.1).2)
      _ ≤ ((8191 : ℚ)+1)/(8191-3) := by
        apply tail_bound R.card R 8191 rfl (by decide) (fun q h => (rmem h).2.2)
        intro q h q' h' hlt
        obtain ⟨k,hk⟩ := (hg q).2.1 (rmem h).2.1
        obtain ⟨k',hk'⟩ := (hg q').2.1 (rmem h').2.1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega
      _ = _ := by norm_num
  have chargeBound (q) (hq : q ∈ U) : K.w q ≤ K.d q * T ^ cost q := by
    have hp := C.prime q (umem hq)
    by_cases hg1 : g q = 1
    · obtain ⟨k,hk⟩ := (hg q).2.1 hg1
      have hsm : q < 8191 := by
        have := (mem_filter.mp hq).2
        change ¬ (g q = 1 ∧ 8191 ≤ q) at this
        omega
      have hcase := mersenne_small hp.1 hk hsm
      have := K.mers q (avoid q (umem hq)) (by have := hp.2.1; omega)
      exact this.trans (le_mul_of_one_le_right (by linarith [K.unit q]) (one_le_pow₀ (by norm_num [T])))
    · have hh := (hg q).2.2.1 hg1
      have ng := (mem_filter.mp (show q ∈ L from (mem_filter.mp hq).1)).2
      have small : g q ≤ 3 := by
        by_contra! h
        exact ng (C.closed _ hh.1 h q (umem hq) (hg q).1)
      have eq3 : g q = 3 := by have := hh.1.two_le; omega
      exact K.charged q (avoid q (umem hq)) hp.2.2 hp.1 hp.2.1 (eq3 ▸ (hg q).1)
  have hcost : ∑ q ∈ U, cost q ≤ 4 := le_trans
    (sum_le_sum_of_subset_of_nonneg (show U ⊆ P from fun _ h => umem h) (fun _ _ _ => Nat.zero_le _)) C.budget
  have hd : (∏ q ∈ U, K.d q) ≤ ∏ q ∈ K.S, K.d q := by
    calc
      _ = ∏ q ∈ U.filter (fun q => q ∈ K.S), K.d q := by
        symm
        apply prod_subset (filter_subset _ _)
        intro i hi hn
        apply K.support
        simpa [hi] using hn
      _ ≤ _ := prod_le_prod_of_subset_of_one_le (fun i hi => (mem_filter.mp hi).2)
        (fun i _ => by linarith [K.unit i]) (fun i _ _ => K.unit i)
  have head : (∏ q ∈ U, K.w q) ≤ (∏ q ∈ K.S, K.d q) * T^4 := by
    calc
      _ ≤ ∏ q ∈ U, (K.d q * T ^ cost q) := prod_le_prod (fun q h => wpos (umem h)) chargeBound
      _ = (∏ q ∈ U, K.d q) * T^(∑ q ∈ U, cost q) := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul hd (pow_le_pow_right₀ (by norm_num [T]) hcost)
        (pow_nonneg (by norm_num [T]) _) (prod_nonneg fun q _ => by linarith [K.unit q])
  have splitProd : (∏ q ∈ U, K.w q) * (∏ q ∈ R, K.w q) = ∏ q ∈ L, K.w q := by
    rw [mul_comm]
    exact prod_filter_mul_prod_filter_not L _ _
  have cap := (mul_le_mul head tail (prod_nonneg fun q h => wpos (lmem (rmem h).1))
    (mul_nonneg (prod_nonneg fun q _ => by linarith [K.unit q]) (by norm_num [T]))).trans K.cap
  rw [splitProd] at cap
  exact (not_lt_of_ge (path.trans cap)) C.lower

-- For a fixed child c, test the parents c*k-1 below the cutoff.
-- Above the cutoff monotonicity of B gives the same edge inequality.
private lemma checkStep {w : ℕ → ℚ} {ban : Finset ℕ} {c p cutoff : ℕ}
    (hc : 3 < c) (hp : 3 < p) (hban : p ∉ ban) (hallowed : p ∉ ({23,137,547}:Finset ℕ))
    (hprime : p.Prime) (hd : c ∣ p+1) (h3 : ¬3 ∣ p+1) (hw : w p ≤ B p)
    (hcut : 2 ≤ cutoff) (hlarge : A c * B cutoff ≤ w c)
    (small : ∀ k : Fin (cutoff/c+2), let q := c*k.val-1
      3 < q → q.Prime → q ∉ ban → q ∉ ({23,137,547}:Finset ℕ) → ¬3 ∣ q+1 →
      A c * w q ≤ w c) : A c * w p ≤ w c := by
  by_cases h : cutoff ≤ p
  · have ha : 0 ≤ A c := by unfold A; positivity
    exact (mul_le_mul_of_nonneg_left (hw.trans (B_anti hcut h)) ha).trans hlarge
  · obtain ⟨k,hk⟩ := hd
    have he : p = c*k-1 := by omega
    have hdiv : k ≤ cutoff/c := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    simpa only [← he] using small ⟨k,by omega⟩ (by simpa only [← he] using hp)
      (by simpa only [← he] using hprime) (by simpa only [← he] using hban)
      (by simpa only [← he] using hallowed) (by simpa only [← he] using h3)

private lemma largeCharge {p : ℕ} {w d : ℚ} (hp : 51 ≤ p) (h3 : 3 ∣ p+1)
    (hw : w ≤ B p) (hd : 1 ≤ d) : w ≤ d*T^cost p := by
  have hc : 1 ≤ cost p := by simp [cost,h3]; split <;> decide
  have ht : T ≤ T^cost p := by simpa using pow_le_pow_right₀ (a := T) (by norm_num [T]) hc
  calc
    _ ≤ B 51 := hw.trans (B_anti (by decide) hp)
    _ = T := by norm_num [B,T]
    _ ≤ T^cost p := ht
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by norm_num [T]) _) hd

namespace Omit5
private def weight (p : ℕ) : ℚ :=
  if p = 7 then (125491/100000 : ℚ) else
  if p = 11 then (57143/50000 : ℚ) else
  if p = 13 then (27451/25000 : ℚ) else
  if p = 17 then (109091/100000 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 7 then (125491/100000 : ℚ) else
  if p = 11 then (57143/52000 : ℚ) else
  if p = 17 then (109091/108160 : ℚ) else
  if p = 29 then (375/364 : ℚ) else
  if p = 31 then (16/15 : ℚ) else
  if p = 41 then (105/104 : ℚ) else
  if p = 47 then (300/299 : ℚ) else
  if p = 127 then (64/63 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h17 : p = 17
  · subst p
    norm_num [A, B, weight]
  by_cases h13 : p = 13
  · subst p
    norm_num [A, B, weight]
  by_cases h11 : p = 11
  · subst p
    norm_num [A, B, weight]
  by_cases h7 : p = 7
  · subst p
    norm_num [A, B, weight]
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [adjust]
  by_cases h31 : p = 31
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h11 : p = 11
  · subst p
    norm_num [adjust]
  by_cases h17 : p = 17
  · subst p
    norm_num [adjust]
  by_cases h29 : p = 29
  · subst p
    norm_num [adjust]
  by_cases h41 : p = 41
  · subst p
    norm_num [adjust]
  by_cases h47 : p = 47
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate {5} where
  w := weight
  d := adjust
  S := {7,31,127,11,17,29,41,47}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h17 : c = 17
    · subst c
      exact checkStep (cutoff := 67) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h13 : c = 13
    · subst c
      exact checkStep (cutoff := 103) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h11 : c = 11
    · subst c
      exact checkStep (cutoff := 43) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h7 : c = 7
    · subst c
      exact checkStep (cutoff := 22) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 51 ≤ p
    · exact largeCharge h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 51, q.val ∉ ({5}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit5

namespace Omit7
private def weight (p : ℕ) : ℚ :=
  if p = 5 then (66667/50000 : ℚ) else
  if p = 11 then (57143/50000 : ℚ) else
  if p = 17 then (109091/100000 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 5 then (66667/52000 : ℚ) else
  if p = 11 then (57143/52000 : ℚ) else
  if p = 17 then (109091/108160 : ℚ) else
  if p = 29 then (375/364 : ℚ) else
  if p = 31 then (16/15 : ℚ) else
  if p = 41 then (105/104 : ℚ) else
  if p = 47 then (300/299 : ℚ) else
  if p = 127 then (64/63 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h17 : p = 17
  · subst p
    norm_num [A, B, weight]
  by_cases h11 : p = 11
  · subst p
    norm_num [A, B, weight]
  by_cases h5 : p = 5
  · subst p
    norm_num [A, B, weight]
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h31 : p = 31
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h5 : p = 5
  · subst p
    norm_num [adjust]
  by_cases h11 : p = 11
  · subst p
    norm_num [adjust]
  by_cases h17 : p = 17
  · subst p
    norm_num [adjust]
  by_cases h29 : p = 29
  · subst p
    norm_num [adjust]
  by_cases h41 : p = 41
  · subst p
    norm_num [adjust]
  by_cases h47 : p = 47
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate {7} where
  w := weight
  d := adjust
  S := {31,127,5,11,17,29,41,47}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h17 : c = 17
    · subst c
      exact checkStep (cutoff := 67) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h11 : c = 11
    · subst c
      exact checkStep (cutoff := 43) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h5 : c = 5
    · subst c
      exact checkStep (cutoff := 19) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 51 ≤ p
    · exact largeCharge h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 51, q.val ∉ ({7}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit7

namespace Omit11
private def weight (p : ℕ) : ℚ :=
  if p = 5 then (66667/50000 : ℚ) else
  if p = 7 then (116667/100000 : ℚ) else
  if p = 17 then (54153/50000 : ℚ) else
  if p = 29 then (5213/5000 : ℚ) else
  if p = 31 then (52871/50000 : ℚ) else
  if p = 41 then (12963/12500 : ℚ) else
  if p = 47 then (102929/100000 : ℚ) else
  if p = 61 then (102437/100000 : ℚ) else
  if p = 67 then (102289/100000 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 5 then (66667/52000 : ℚ) else
  if p = 7 then (116667/100000 : ℚ) else
  if p = 17 then (54153/54080 : ℚ) else
  if p = 29 then (401/400 : ℚ) else
  if p = 31 then (52871/50000 : ℚ) else
  if p = 127 then (64/63 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h67 : p = 67
  · subst p
    norm_num [A, B, weight]
  by_cases h61 : p = 61
  · subst p
    norm_num [A, B, weight]
  by_cases h47 : p = 47
  · subst p
    norm_num [A, B, weight]
  by_cases h41 : p = 41
  · subst p
    norm_num [A, B, weight]
  by_cases h31 : p = 31
  · subst p
    norm_num [A, B, weight]
  by_cases h29 : p = 29
  · subst p
    norm_num [A, B, weight]
  by_cases h17 : p = 17
  · subst p
    norm_num [A, B, weight]
  by_cases h7 : p = 7
  · subst p
    norm_num [A, B, weight]
  by_cases h5 : p = 5
  · subst p
    norm_num [A, B, weight]
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [adjust]
  by_cases h31 : p = 31
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h5 : p = 5
  · subst p
    norm_num [adjust]
  by_cases h17 : p = 17
  · subst p
    norm_num [adjust]
  by_cases h29 : p = 29
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate {11,13} where
  w := weight
  d := adjust
  S := {7,31,127,5,17,29}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h67 : c = 67
    · subst c
      exact checkStep (cutoff := 256) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h61 : c = 61
    · subst c
      exact checkStep (cutoff := 256) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h47 : c = 47
    · subst c
      exact checkStep (cutoff := 256) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h41 : c = 41
    · subst c
      exact checkStep (cutoff := 163) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h31 : c = 31
    · subst c
      exact checkStep (cutoff := 84) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h29 : c = 29
    · subst c
      exact checkStep (cutoff := 256) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h17 : c = 17
    · subst c
      exact checkStep (cutoff := 89) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h7 : c = 7
    · subst c
      exact checkStep (cutoff := 97) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    by_cases h5 : c = 5
    · subst c
      exact checkStep (cutoff := 19) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by norm_num [A, B, weight]) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 51 ≤ p
    · exact largeCharge h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 51, q.val ∉ ({11,13}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit11

end Prefix1052
open Prefix1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2.H1 := by
  intro a P _ hbig hP E _ hmod
  have C := contextOf hbig hP E hmod
  have h5 : 5 ∈ P := by
    by_contra h
    apply exclude Omit5.cert C
    simpa using h
  have h7 : 7 ∈ P := by
    by_contra h
    apply exclude Omit7.cert C
    simpa using h
  have fin : ∀ p : Fin 14, p.val.Prime → 3 < p.val →
      p.val = 5 ∨ p.val = 7 ∨ p.val = 11 ∨ p.val = 13 := by decide
  by_cases h11 : 11 ∈ P
  · refine ⟨11, by decide, ?_, ?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · intro p hp hlt
      have hcases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := fin ⟨p,by omega⟩ (hP p hp).1 (hP p hp).2.1
      simp only [mem_insert, mem_singleton]
      omega
  · have h13 : 13 ∈ P := by
      by_contra h
      apply exclude Omit11.cert C
      intro p hp
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl) <;> contradiction
    refine ⟨13, by decide, ?_, ?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · intro p hp hlt
      have hcases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := fin ⟨p,by omega⟩ (hP p hp).1 (hP p hp).2.1
      have hn : p ≠ 11 := fun he => h11 (he ▸ hp)
      simp only [mem_insert, mem_singleton]
      omega
