import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1

/-!
# Proof of `OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1.H1`

Proves Steinerberger's base-`p` leading-digit criterion for harmonic denominators:
for every `n ≥ 1` and prime `p ≤ n`, letting `e = Nat.log p n` and `d = n / p ^ e`,
`p ∣ Erdos291.a n ↔ p ∣ ∑ i ∈ Finset.Icc 1 d, d.factorial / i`, and deduces
`Tendsto _ atTop (𝓝 0)` from the pure-`ℕ` density-zero sieve bound.
-/

private lemma prime_pow_dvd_lcm_iff {p k : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ^ k ∣ s.lcm id ↔ k = 0 ∨ ∃ x ∈ s, p ^ k ∣ x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.dvd_one, Finset.notMem_empty, false_and, exists_false, or_false]
    constructor
    · intro h
      by_contra hk
      have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
      omega
    · rintro rfl
      simp
  | insert a s has ih =>
    rw [Finset.lcm_insert, id_eq]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, false_or]
      constructor
      · intro hdvd
        by_cases ha0 : a = 0
        · exact ⟨a, Finset.mem_insert_self _ _, ha0 ▸ dvd_zero _⟩
        · by_cases hs0 : s.lcm id = 0
          · have h0 : p ^ k ∣ s.lcm id := hs0 ▸ dvd_zero _
            rcases (ih.mp h0) with h | ⟨x, hx, hpx⟩
            · exact absurd h hk
            · exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
          · have hlcm_ne : Nat.lcm a (s.lcm id) ≠ 0 := Nat.lcm_ne_zero ha0 hs0
            have hle := (hp.pow_dvd_iff_le_factorization hlcm_ne).mp hdvd
            rw [Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply] at hle
            rcases le_max_iff.mp hle with h1 | h2
            · exact ⟨a, Finset.mem_insert_self _ _,
                (hp.pow_dvd_iff_le_factorization ha0).mpr h1⟩
            · have hs_dvd : p ^ k ∣ s.lcm id := (hp.pow_dvd_iff_le_factorization hs0).mpr h2
              rcases ih.mp hs_dvd with h | ⟨x, hx, hpx⟩
              · exact absurd h hk
              · exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
      · rintro ⟨x, hx, hpx⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact dvd_trans hpx (Nat.dvd_lcm_left _ _)
        · exact dvd_trans (ih.mpr (Or.inr ⟨x, hxs, hpx⟩)) (Nat.dvd_lcm_right _ _)

private lemma steinerberger_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ Erdos291.a n ↔
      p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
        (n / p ^ Nat.log p n).factorial / i := by
  have hp2 : 2 ≤ p := hp.two_le
  set e : ℕ := Nat.log p n
  set d : ℕ := n / p ^ e
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_le : p ^ e ≤ n := Nat.pow_log_le_self p (by omega)
  have hpe_lt : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  have hd_pos : 1 ≤ d := (Nat.le_div_iff_mul_le hpe_pos).mpr (by omega)
  have hd_lt_p : d < p := by
    rw [Nat.div_lt_iff_lt_mul hpe_pos]
    simpa [pow_succ'] using hpe_lt
  have hpe_dvd_L : p ^ e ∣ Erdos291.L n := by
    unfold Erdos291.L
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpe_pos, hpe_le⟩)
  set q : ℕ := Erdos291.L n / p ^ e
  have hLq : p ^ e * q = Erdos291.L n := Nat.mul_div_cancel' hpe_dvd_L
  have hp_ndvd_q : ¬ p ∣ q := by
    intro hpq
    have hpe1_dvd : p ^ (e + 1) ∣ Erdos291.L n := by
      rw [← hLq, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ e) hpq
    have hmem := (prime_pow_dvd_lcm_iff hp (Finset.Icc 1 n)).mp hpe1_dvd
    rcases hmem with h0 | ⟨x, hx, hpx⟩
    · omega
    · rw [Finset.mem_Icc] at hx
      have hle := Nat.le_of_dvd (by omega) hpx
      omega
  have hsplit : Erdos291.a n =
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ^ e ∣ k), Erdos291.L n / k) +
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ^ e ∣ k), Erdos291.L n / k) := by
    unfold Erdos291.a
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hnonmult : p ∣ ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ^ e ∣ k), Erdos291.L n / k := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hk_dvd_L : k ∣ Erdos291.L n := by
      unfold Erdos291.L
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr hk.1)
    have hmul : k * (Erdos291.L n / k) = p ^ e * q := by
      rw [Nat.mul_div_cancel' hk_dvd_L, hLq]
    by_contra hndvd
    have hcop : Nat.Coprime (p ^ e) (Erdos291.L n / k) :=
      Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hndvd)
    have hpe_dvd_k : p ^ e ∣ k := hcop.dvd_of_dvd_mul_right ⟨q, hmul⟩
    exact hk.2 hpe_dvd_k
  have hmult_eq : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ^ e ∣ k), Erdos291.L n / k =
      ∑ i ∈ Finset.Icc 1 d, q / i := by
    refine Finset.sum_bij (fun k _ => k / p ^ e) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hk.1.2⟩
      have hpos : 0 < k / p ^ e := by
        obtain ⟨t, rfl⟩ := hk.2
        rw [Nat.mul_div_cancel_left t hpe_pos]
        by_contra ht0
        have : t = 0 := by omega
        subst this
        omega
      exact hpos
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_filter] at hk₁ hk₂
      rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, heq]
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨p ^ e * i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩,
        Nat.mul_div_cancel_left i hpe_pos⟩
      · nlinarith
      · have := Nat.mul_le_mul_left (p ^ e) hi.2
        exact this.trans (Nat.mul_div_le n (p ^ e))
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨i, rfl⟩ := hk.2
      rw [← hLq, Nat.mul_div_mul_left _ _ hpe_pos, Nat.mul_div_cancel_left i hpe_pos]
  have hdiv_iff : p ∣ Erdos291.a n ↔ p ∣ ∑ i ∈ Finset.Icc 1 d, q / i := by
    rw [hsplit, hmult_eq]
    exact Nat.dvd_add_left hnonmult
  have hfact_mul : d.factorial * (∑ i ∈ Finset.Icc 1 d, q / i) =
      q * (∑ i ∈ Finset.Icc 1 d, d.factorial / i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hi_pos : 0 < i := by omega
    have hi_dvd_fact : i ∣ d.factorial := Nat.dvd_factorial hi.1 hi.2
    have hipe_le : p ^ e * i ≤ n :=
      (Nat.mul_le_mul_left (p ^ e) hi.2).trans (Nat.mul_div_le n (p ^ e))
    have hipe_dvd : p ^ e * i ∣ p ^ e * q := by
      rw [hLq]
      unfold Erdos291.L
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by nlinarith, hipe_le⟩)
    have hi_dvd_q : i ∣ q := (Nat.mul_dvd_mul_iff_left hpe_pos).mp hipe_dvd
    apply Nat.eq_of_mul_eq_mul_left hi_pos
    calc
      i * (d.factorial * (q / i)) = d.factorial * (i * (q / i)) := by ring
      _ = d.factorial * q := by rw [Nat.mul_div_cancel' hi_dvd_q]
      _ = q * (i * (d.factorial / i)) := by rw [Nat.mul_div_cancel' hi_dvd_fact, mul_comm]
      _ = i * (q * (d.factorial / i)) := by ring
  have hp_ndvd_fact : ¬ p ∣ d.factorial := by
    intro hdvd
    have hle := hp.dvd_factorial.mp hdvd
    omega
  rw [hdiv_iff]
  constructor
  · intro h
    have h1 : p ∣ q * (∑ i ∈ Finset.Icc 1 d, d.factorial / i) :=
      hfact_mul ▸ dvd_mul_of_dvd_right h d.factorial
    exact (hp.dvd_mul.mp h1).resolve_left hp_ndvd_q
  · intro h
    have h1 : p ∣ d.factorial * (∑ i ∈ Finset.Icc 1 d, q / i) :=
      hfact_mul.symm ▸ dvd_mul_of_dvd_right h q
    exact (hp.dvd_mul.mp h1).resolve_left hp_ndvd_fact

private lemma gcd_eq_one_iff_steinerberger {n : ℕ} (hn : 1 ≤ n) :
    Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1 ↔
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i := by
  constructor
  · intro hgcd p hp_mem hp hdvd
    rw [Finset.mem_Icc] at hp_mem
    have hpa : p ∣ Erdos291.a n := (steinerberger_dvd hp hp_mem.2).mpr hdvd
    have hpL : p ∣ Erdos291.L n := by
      unfold Erdos291.L
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr hp_mem)
    have hp1 : p ∣ 1 := hgcd ▸ Nat.dvd_gcd hpa hpL
    exact hp.not_dvd_one hp1
  · intro hall
    by_contra hne
    set g := Nat.gcd (Erdos291.a n) (Erdos291.L n)
    have hL_pos : 0 < Erdos291.L n := by
      by_contra h0
      have hL0 : Erdos291.L n = 0 := by omega
      have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      have hpos : ∀ x ∈ Finset.Icc 1 n, x ≠ 0 := fun x hx => by
        rw [Finset.mem_Icc] at hx; omega
      have hne0 : (Finset.Icc 1 n).lcm (fun x => x) ≠ 0 := by
        rw [Finset.lcm_ne_zero_iff]
        exact hpos
      exact hne0 hL0
    have hg_ne0 : g ≠ 0 := (Nat.gcd_pos_of_pos_right _ hL_pos).ne'
    have hg_gt1 : 1 < g := by omega
    let p := g.minFac
    have hp : p.Prime := Nat.minFac_prime hg_gt1.ne'
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hpa : p ∣ Erdos291.a n := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpL : p ∣ Erdos291.L n := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpn : p ≤ n := by
      have hp1 : p ^ 1 ∣ (Finset.Icc 1 n).lcm id := by rw [pow_one]; exact hpL
      rcases (prime_pow_dvd_lcm_iff hp (Finset.Icc 1 n)).mp hp1 with h0 | ⟨x, hx, hpx⟩
      · omega
      · rw [Finset.mem_Icc] at hx
        exact le_trans (Nat.le_of_dvd (by omega) (by simpa using hpx)) hx.2
    exact hall p (Finset.mem_Icc.mpr ⟨hp.pos, hpn⟩) hp ((steinerberger_dvd hp hpn).mp hpa)

theorem OMA.solution : OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1.H1 := by
  intro hH2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos one_pos hε) hM
    have : 0 < M := by exact_mod_cast this
    omega
  obtain ⟨N₀, hN₀⟩ := hH2 M hM1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hfilt : (Finset.Icc 1 N).filter (fun n => Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1) =
      (Finset.Icc 1 N).filter (fun n =>
        ∀ p ∈ Finset.Icc 1 n, p.Prime →
          ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
            (n / p ^ Nat.log p n).factorial / i) := by
    refine Finset.filter_congr fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    exact gcd_eq_one_iff_steinerberger hn.1
  rw [hfilt, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hbound : (M : ℝ) * (((Finset.Icc 1 N).filter (fun n =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i)).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hN₀ N hNN₀
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hle : (((Finset.Icc 1 N).filter (fun n =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i)).card : ℝ) / (N : ℝ) ≤ 1 / (M : ℝ) := by
    rw [div_le_div_iff₀ hNpos hMpos]
    linarith
  have hlt : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMpos]
    have := (div_lt_iff₀ hε).mp hM
    linarith
  linarith
