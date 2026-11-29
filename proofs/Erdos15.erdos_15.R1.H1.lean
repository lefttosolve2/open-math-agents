import OMAReductions.R_Erdos15_erdos_15_R1

-- Step Erdos15.erdos_15.R1.H1
-- Credit: @xor2k

open Filter Topology Real
open scoped Classical

private lemma sum_one_div_nth_prime_unbounded (B : ℝ) :
    ∃ r : ℕ, B < ∑ i ∈ Finset.range r, (1 : ℝ) / (i.nth Nat.Prime : ℝ) := by
  by_contra h
  push Not at h
  have hsum : Summable (fun i : ℕ => (1 : ℝ) / (i.nth Nat.Prime : ℝ)) :=
    summable_of_sum_range_le (fun i => by positivity) h
  have hnot : ¬ Summable (fun p : Nat.Primes => (1 / (p : ℝ))) := Nat.Primes.not_summable_one_div
  apply hnot
  let e : Nat.Primes ≃ ℕ := {
    toFun := fun p => Nat.count Nat.Prime p.1
    invFun := fun i => ⟨i.nth Nat.Prime, Nat.prime_nth_prime i⟩
    left_inv := fun p => Subtype.ext (Nat.nth_count p.2)
    right_inv := fun i => Nat.count_nth_of_infinite Nat.infinite_setOf_prime i
  }
  have heq : (fun p : Nat.Primes => (1 / (p : ℝ))) =
      (fun i : ℕ => (1 : ℝ) / (i.nth Nat.Prime : ℝ)) ∘ e := by
    ext p
    change (1 : ℝ) / (p.1 : ℝ) = (1 : ℝ) / ((Nat.count Nat.Prime p.1).nth Nat.Prime : ℝ)
    rw [Nat.nth_count p.2]
  rw [heq]
  exact hsum.comp_injective e.injective

private lemma coprime_count_Icc_le (N P : ℕ) (hP : 0 < P) :
    ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m P)).card ≤ (N / P + 1) * P.totient := by
  have hsub : (Finset.Icc 1 N).filter (fun m => Nat.Coprime m P) ⊆
      (Finset.range (N / P + 1)).biUnion
        (fun q => ((Finset.range P).filter (fun r => Nat.Coprime r P)).image (fun r => q * P + r)) := by
    intro m hm
    obtain ⟨hmIcc, hcop⟩ := Finset.mem_filter.mp hm
    have hmle : m ≤ N := (Finset.mem_Icc.mp hmIcc).2
    refine Finset.mem_biUnion.mpr ⟨m / P, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmle)), ?_⟩
    refine Finset.mem_image.mpr ⟨m % P, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hP), ?_⟩, ?_⟩
    · rw [Nat.Coprime, ← Nat.gcd_rec]
      exact hcop.symm
    · rw [mul_comm, Nat.div_add_mod m P]
  calc ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m P)).card
      ≤ ((Finset.range (N / P + 1)).biUnion
          (fun q => ((Finset.range P).filter (fun r => Nat.Coprime r P)).image (fun r => q * P + r))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ _q ∈ Finset.range (N / P + 1),
          (((Finset.range P).filter (fun r => Nat.Coprime r P)).image (fun r => _q * P + r)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.range (N / P + 1), ((Finset.range P).filter (fun r => Nat.Coprime r P)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = (N / P + 1) * ((Finset.range P).filter (fun r => Nat.Coprime r P)).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (N / P + 1) * P.totient := by
        congr 1
        rw [Nat.totient_eq_card_coprime]
        congr 1
        ext r
        simp [Nat.coprime_comm]

private lemma totient_primorial_ratio (r : ℕ) :
    ((∏ i ∈ Finset.range r, i.nth Nat.Prime).totient : ℝ) /
      ((∏ i ∈ Finset.range r, i.nth Nat.Prime : ℕ) : ℝ) =
      ∏ i ∈ Finset.range r, (1 - (1 : ℝ) / (i.nth Nat.Prime : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    set P : ℕ := ∏ i ∈ Finset.range r, i.nth Nat.Prime
    set p : ℕ := r.nth Nat.Prime
    have hp_prime : p.Prime := Nat.prime_nth_prime r
    have hP_pos : 0 < P := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
    have hcop : Nat.Coprime P p := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      have hilt : i < r := Finset.mem_range.mp hi
      have hne : i.nth Nat.Prime ≠ p := ne_of_lt (Nat.nth_strictMono Nat.infinite_setOf_prime hilt)
      exact (Nat.coprime_primes (Nat.prime_nth_prime i) hp_prime).mpr hne
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      Nat.totient_mul hcop, Nat.totient_prime hp_prime,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih]
    congr 1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp_ge1 : 1 ≤ p := hp_prime.one_le
    rw [Nat.cast_sub hp_ge1, Nat.cast_one]
    change ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ)
    field_simp

private lemma tendsto_succ_div_nth_prime :
    Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (k.nth Nat.Prime : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr⟩ := sum_one_div_nth_prime_unbounded (-Real.log (ε / 2))
  set P : ℕ := ∏ i ∈ Finset.range r, i.nth Nat.Prime
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  have hratio_le : (P.totient : ℝ) / (P : ℝ) < ε / 2 := by
    rw [totient_primorial_ratio r]
    have hprod_le : (∏ i ∈ Finset.range r, (1 - (1 : ℝ) / (i.nth Nat.Prime : ℝ))) ≤
        ∏ i ∈ Finset.range r, Real.exp (-((1 : ℝ) / (i.nth Nat.Prime : ℝ))) := by
      refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
      · have hp2 : (2 : ℝ) ≤ (i.nth Nat.Prime : ℝ) := by exact_mod_cast (Nat.prime_nth_prime i).two_le
        have h1 : (1 : ℝ) / (i.nth Nat.Prime : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith
      · have := Real.add_one_le_exp (-((1 : ℝ) / (i.nth Nat.Prime : ℝ)))
        linarith
    have hexp_prod : (∏ i ∈ Finset.range r, Real.exp (-((1 : ℝ) / (i.nth Nat.Prime : ℝ)))) =
        Real.exp (-∑ i ∈ Finset.range r, (1 : ℝ) / (i.nth Nat.Prime : ℝ)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hexp_lt : Real.exp (-∑ i ∈ Finset.range r, (1 : ℝ) / (i.nth Nat.Prime : ℝ)) < ε / 2 := by
      rw [← Real.exp_log (by linarith : 0 < ε / 2)]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact lt_of_le_of_lt (hprod_le.trans_eq hexp_prod) hexp_lt
  obtain ⟨K, hK⟩ := exists_nat_gt (((r + P.totient : ℕ) : ℝ) / (ε / 2))
  refine ⟨max r K, fun k hk => ?_⟩
  have hkr : r ≤ k := le_trans (le_max_left _ _) hk
  have hkK : K ≤ k := le_trans (le_max_right _ _) hk
  have hpk_ge_k : k ≤ k.nth Nat.Prime := (Nat.nth_strictMono Nat.infinite_setOf_prime).id_le k
  have hpk_pos : (0 : ℝ) < (k.nth Nat.Prime : ℝ) := by exact_mod_cast (Nat.prime_nth_prime k).pos
  have hcount_le : k + 1 ≤ r + ((Finset.Icc 1 (k.nth Nat.Prime)).filter (fun m => Nat.Coprime m P)).card := by
    have hinj : ∀ i ∈ Finset.Ico r (k + 1),
        i.nth Nat.Prime ∈ (Finset.Icc 1 (k.nth Nat.Prime)).filter (fun m => Nat.Coprime m P) := by
      intro i hi
      obtain ⟨hri, hik⟩ := Finset.mem_Ico.mp hi
      have hip_prime : (i.nth Nat.Prime).Prime := Nat.prime_nth_prime i
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hip_prime.one_le,
        (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)⟩, ?_⟩
      refine Nat.Coprime.prod_right fun j hj => ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have hne : i.nth Nat.Prime ≠ j.nth Nat.Prime :=
        ne_of_gt (Nat.nth_strictMono Nat.infinite_setOf_prime (by omega))
      exact (Nat.coprime_primes hip_prime (Nat.prime_nth_prime j)).mpr hne
    have hcard_ico : (Finset.Ico r (k + 1)).card ≤
        ((Finset.Icc 1 (k.nth Nat.Prime)).filter (fun m => Nat.Coprime m P)).card := by
      have himg : (Finset.Ico r (k + 1)).image (fun i => i.nth Nat.Prime) ⊆
          (Finset.Icc 1 (k.nth Nat.Prime)).filter (fun m => Nat.Coprime m P) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hinj i hi
      rw [← Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOf_prime).injective]
      exact Finset.card_le_card himg
    rw [Nat.card_Ico] at hcard_ico
    omega
  have hnat_bound : k + 1 ≤ r + (k.nth Nat.Prime / P + 1) * P.totient :=
    hcount_le.trans (Nat.add_le_add_left (coprime_count_Icc_le (k.nth Nat.Prime) P hP_pos) r)
  have hreal_bound : ((k + 1 : ℕ) : ℝ) ≤
      (k.nth Nat.Prime : ℝ) * ((P.totient : ℝ) / (P : ℝ)) + ((r + P.totient : ℕ) : ℝ) := by
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) + (((k.nth Nat.Prime / P : ℕ) : ℝ) + 1) * (P.totient : ℝ) := by
      exact_mod_cast hnat_bound
    have hdiv_le : ((k.nth Nat.Prime / P : ℕ) : ℝ) ≤ (k.nth Nat.Prime : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hP_pos)]
      exact_mod_cast Nat.div_mul_le_self (k.nth Nat.Prime) P
    have htot_nn : (0 : ℝ) ≤ (P.totient : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hdiv_le htot_nn
    push_cast at h1 ⊢
    linarith [show (k.nth Nat.Prime : ℝ) / (P : ℝ) * (P.totient : ℝ) =
      (k.nth Nat.Prime : ℝ) * ((P.totient : ℝ) / (P : ℝ)) by ring]
  have hdiv_bound : ((k + 1 : ℕ) : ℝ) / (k.nth Nat.Prime : ℝ) ≤
      (P.totient : ℝ) / (P : ℝ) + ((r + P.totient : ℕ) : ℝ) / (k.nth Nat.Prime : ℝ) := by
    rw [div_le_iff₀ hpk_pos, add_mul, div_mul_cancel₀ _ hpk_pos.ne']
    linarith
  have htail_lt : ((r + P.totient : ℕ) : ℝ) / (k.nth Nat.Prime : ℝ) < ε / 2 := by
    have hKlt : ((r + P.totient : ℕ) : ℝ) / (ε / 2) < (k.nth Nat.Prime : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast (le_trans hkK hpk_ge_k))
    have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hKlt
    rw [div_lt_iff₀ hpk_pos]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

theorem OMA.solution : OMA.R_Erdos15_erdos_15_R1.H1 := by
  intro h
  let a : ℕ → ℝ := fun k => (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) / (k.nth Nat.Prime : ℝ)
  let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, a k
  let b : ℕ → ℝ := fun i =>
    ((2 * i + 2 : ℝ) / ((2 * i + 1).nth Nat.Prime : ℝ)) -
    ((2 * i + 1 : ℝ) / ((2 * i).nth Nat.Prime : ℝ))
  have hpair : ∀ M : ℕ, S (2 * M) = ∑ i ∈ Finset.range M, b i := by
    intro M
    induction M with
    | zero => simp [S]
    | succ M ih =>
      have h2 : 2 * (M + 1) = 2 * M + 2 := by ring
      dsimp only [S] at ih ⊢
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      dsimp only [a, b]
      have hpow1 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have hpow2 : (-1 : ℝ) ^ (2 * M + 1 + 1) = 1 := by
        rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring, pow_mul]; norm_num
      rw [hpow1, hpow2]
      push_cast
      ring
  have hb_cast : ∀ i : ℕ, ((((2 * i + 2 : ℚ) / ((2 * i + 1).nth Nat.Prime : ℚ)) -
      ((2 * i + 1 : ℚ) / ((2 * i).nth Nat.Prime : ℚ)) : ℚ) : ℝ) = b i := by
    intro i; dsimp only [b]; push_cast; rfl
  have hcauchy_even : CauchySeq (fun M : ℕ => S (2 * M)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm_lt⟩ := exists_nat_gt (2 / ε)
    have hm_pos : 1 ≤ m := by
      have hpos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm_lt
      exact Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < m)
    obtain ⟨N, hN⟩ := h m hm_pos
    refine ⟨N, fun M₁ hM₁ M₂ hM₂ => ?_⟩
    have hdiff : ∀ M : ℕ, N ≤ M → |S (2 * M) - S (2 * N)| ≤ 1 / (m : ℝ) := by
      intro M hM
      rw [hpair M, hpair N, ← Finset.sum_Ico_eq_sub _ hM]
      have hq := hN M hM
      have hR : |(∑ i ∈ Finset.Ico N M, (((2 * i + 2 : ℚ) / ((2 * i + 1).nth Nat.Prime : ℚ)) -
          ((2 * i + 1 : ℚ) / ((2 * i).nth Nat.Prime : ℚ)) : ℚ) : ℝ)| ≤ 1 / (m : ℝ) := by
        have hqR : ((|∑ i ∈ Finset.Ico N M,
            (((2 * i + 2 : ℚ) / ((2 * i + 1).nth Nat.Prime : ℚ)) -
             ((2 * i + 1 : ℚ) / ((2 * i).nth Nat.Prime : ℚ)))| : ℚ) : ℝ) ≤ ((1 / (m : ℚ) : ℚ) : ℝ) := by
          exact_mod_cast hq
        simpa [Rat.cast_abs, Rat.cast_sum] using hqR
      simpa only [Rat.cast_sum, hb_cast] using hR
    have h1 := hdiff M₁ hM₁
    have h2 := hdiff M₂ hM₂
    have hminv : 1 / (m : ℝ) < ε / 2 := by
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have := (div_lt_iff₀ hε).mp hm_lt
      rw [div_lt_div_iff₀ hmR (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [Real.dist_eq]
    calc |S (2 * M₁) - S (2 * M₂)|
        = |(S (2 * M₁) - S (2 * N)) - (S (2 * M₂) - S (2 * N))| := by ring_nf
      _ ≤ |S (2 * M₁) - S (2 * N)| + |S (2 * M₂) - S (2 * N)| := abs_sub _ _
      _ < ε := by linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy_even
  refine ⟨l, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hl (ε / 2) (by linarith)
  have ha0 : Tendsto (fun k : ℕ => |a k|) atTop (𝓝 0) := by
    have heq : (fun k : ℕ => |a k|) = fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (k.nth Nat.Prime : ℝ) := by
      ext k
      dsimp only [a]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        abs_of_pos (by exact_mod_cast (Nat.prime_nth_prime k).pos : (0 : ℝ) < (k.nth Nat.Prime : ℝ))]
      push_cast; rfl
    rw [heq]
    exact tendsto_succ_div_nth_prime
  rw [Metric.tendsto_atTop] at ha0
  obtain ⟨K₀, hK₀⟩ := ha0 (ε / 2) (by linarith)
  refine ⟨max (2 * M₀) (K₀ + 1), fun N hN => ?_⟩
  have hNM : M₀ ≤ N / 2 := by
    have : 2 * M₀ ≤ N := le_trans (le_max_left _ _) hN
    omega
  have hNK : K₀ ≤ 2 * (N / 2) := by
    have : K₀ + 1 ≤ N := le_trans (le_max_right _ _) hN
    omega
  have h_even := hM₀ (N / 2) hNM
  rw [Real.dist_eq] at h_even ⊢
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hdiv : 2 * (N / 2) = N := by omega
    rw [hdiv] at h_even
    change |S N - l| < ε
    linarith
  · have hdiv : N = 2 * (N / 2) + 1 := by omega
    have hSN : S N = S (2 * (N / 2)) + a (2 * (N / 2)) := by
      conv_lhs => rw [hdiv]
      exact Finset.sum_range_succ a (2 * (N / 2))
    have ha_lt : |a (2 * (N / 2))| < ε / 2 := by
      have := hK₀ (2 * (N / 2)) hNK
      rwa [Real.dist_eq, sub_zero, abs_abs] at this
    change |S N - l| < ε
    rw [hSN]
    calc |S (2 * (N / 2)) + a (2 * (N / 2)) - l|
        = |(S (2 * (N / 2)) - l) + a (2 * (N / 2))| := by ring_nf
      _ ≤ |S (2 * (N / 2)) - l| + |a (2 * (N / 2))| := abs_add_le _ _
      _ < ε := by linarith
