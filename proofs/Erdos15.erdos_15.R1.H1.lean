import OMAReductions.R_Erdos15_erdos_15_R1
import Mathlib.NumberTheory.SumPrimeReciprocals

-- Credit: @Oceanswave
/-! Euler-totient sieve (`(k + 1) / p_k → 0`), even/odd term pairing, and completeness bridge
(`Erdos15.erdos_15.R1.H1`). -/

open Filter Topology
open scoped Classical

private lemma totient_div_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((Nat.totient (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) =
      ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hS' q hq)).mpr hne
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hp_prime,
      Finset.prod_insert hp]
    have hprod_ne : ((∏ q ∈ S, q : ℕ) : ℝ) ≠ 0 := by
      have hpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS' q hq).pos
      exact_mod_cast hpos.ne'
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp_prime.one_lt.le]
      simp
    rw [← ih hS']
    push_cast
    rw [hp_sub]
    field_simp

private lemma card_coprime_range_le {X M : ℕ} (hM : 1 ≤ M) :
    ((Finset.range X).filter (fun n => n.Coprime M)).card ≤ (X / M + 1) * Nat.totient M := by
  let f : ℕ → ℕ × ℕ := fun n => (n / M, n % M)
  let T : Finset (ℕ × ℕ) :=
    (Finset.range (X / M + 1)) ×ˢ ((Finset.range M).filter (fun r => M.Coprime r))
  have hinj : Set.InjOn f ((Finset.range X).filter (fun n => n.Coprime M) : Set ℕ) := by
    intro a _ b _ hab
    have h1 : a / M = b / M := congrArg Prod.fst hab
    have h2 : a % M = b % M := congrArg Prod.snd hab
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    rw [← ha, ← hb, h1, h2]
  have hmaps : Set.MapsTo f ((Finset.range X).filter (fun n => n.Coprime M) : Set ℕ) (T : Set (ℕ × ℕ)) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.le), Nat.mod_lt n (by omega), ?_⟩
    dsimp only [f]
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
    have hcop := hn.2
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] at hcop
    exact hcop
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  have hTcard : T.card = (X / M + 1) * Nat.totient M := by
    rw [Finset.card_product, Finset.card_range, Nat.totient_eq_card_coprime]
  exact hle.trans_eq hTcard

private lemma exists_primesBelow_recip_sum_ge (C : ℝ) :
    ∃ B : ℕ, C ≤ ∑ p ∈ B.primesBelow, (1 : ℝ) / (p : ℝ) := by
  let f : ℕ → ℝ := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / (n : ℝ))
  have hnn : ∀ n : ℕ, 0 ≤ f n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  have hns : ¬ Summable f := not_summable_one_div_on_primes
  have htend : Tendsto (fun B : ℕ => ∑ n ∈ Finset.range B, f n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hns
  obtain ⟨B, hB⟩ := (tendsto_atTop.mp htend C).exists
  refine ⟨B, ?_⟩
  have hsum_eq : ∑ n ∈ Finset.range B, f n = ∑ p ∈ B.primesBelow, (1 : ℝ) / (p : ℝ) := by
    have hpb : B.primesBelow = (Finset.range B).filter Nat.Prime := by
      ext p
      simp [Nat.mem_primesBelow]
    rw [hpb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f]
    by_cases hp : n.Prime
    · simp [hp]
    · simp [hp]
  rwa [← hsum_eq]

private lemma tendsto_succ_div_nth_prime_zero :
    Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((k.nth Nat.Prime : ℕ) : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hBsum⟩ := exists_primesBelow_recip_sum_ge (Real.log (2 / ε) + 1)
  set P : Finset ℕ := B.primesBelow
  set M : ℕ := ∏ p ∈ P, p
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have hMpos : 1 ≤ M := Finset.prod_pos fun p hp => (hPprime p hp).pos
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hphi_ratio : (Nat.totient M : ℝ) / (M : ℝ) < ε / 2 := by
    rw [totient_div_prod_primes P hPprime]
    have hprod_le : ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) ≤ ∏ p ∈ P, Real.exp (-(1 : ℝ) / (p : ℝ)) := by
      refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
      · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPprime p hp).one_lt.le
        have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
        linarith
      · have h := Real.add_one_le_exp (-(1 : ℝ) / (p : ℝ))
        have heq : -(1 : ℝ) / (p : ℝ) + 1 = 1 - (1 : ℝ) / (p : ℝ) := by ring
        linarith
    rw [← Real.exp_sum] at hprod_le
    have hsum_neg : ∑ p ∈ P, -(1 : ℝ) / (p : ℝ) = -(∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum_neg] at hprod_le
    have hexp_lt : Real.exp (-(∑ p ∈ P, (1 : ℝ) / (p : ℝ))) < ε / 2 := by
      have h1 : -(∑ p ∈ P, (1 : ℝ) / (p : ℝ)) < Real.log (ε / 2) := by
        have hlog : Real.log (ε / 2) = -Real.log (2 / ε) := by
          rw [← Real.log_inv]
          congr 1
          field_simp
        linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log (by positivity : (0 : ℝ) < ε / 2)] at h2
    exact hprod_le.trans_lt hexp_lt
  set K : ℕ := max 1 (⌈(2 * ((B + 1 + Nat.totient M : ℕ) : ℝ)) / ε⌉₊ + 1)
  refine ⟨K, fun k hk => ?_⟩
  have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  set X : ℕ := k.nth Nat.Prime
  have hX_prime : X.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_prime.pos
  have hk_le_X : k ≤ X := hsm.id_le k
  -- Bound k by splitting j < k according to whether p_j < B or B ≤ p_j
  have hk_bound : k ≤ B + (X / M + 1) * Nat.totient M := by
    let S_all : Finset ℕ := (Finset.range k).image (Nat.nth Nat.Prime)
    have hScard : S_all.card = k := by
      rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_range]
    have hsub : S_all ⊆ Finset.range B ∪ (Finset.range X).filter (fun n => n.Coprime M) := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      rw [Finset.mem_range] at hj
      have hq_lt_X : j.nth Nat.Prime < X := hsm hj
      have hq_prime : (j.nth Nat.Prime).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
      by_cases hlt : j.nth Nat.Prime < B
      · exact Or.inl hlt
      · refine Or.inr ⟨hq_lt_X, ?_⟩
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_lt_B : p < B := Nat.lt_of_mem_primesBelow hp
        have hne : j.nth Nat.Prime ≠ p := by omega
        exact (Nat.coprime_primes hq_prime (hPprime p hp)).mpr hne
    calc k = S_all.card := hScard.symm
      _ ≤ (Finset.range B ∪ (Finset.range X).filter (fun n => n.Coprime M)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.range B).card + ((Finset.range X).filter (fun n => n.Coprime M)).card :=
            Finset.card_union_le _ _
      _ ≤ B + (X / M + 1) * Nat.totient M := by
            rw [Finset.card_range]
            exact Nat.add_le_add_left (card_coprime_range_le hMpos) B
  have hdiv_le : ((k + 1 : ℕ) : ℝ) / (X : ℝ) ≤
      ((B + 1 + Nat.totient M : ℕ) : ℝ) / (X : ℝ) + (Nat.totient M : ℝ) / (M : ℝ) := by
    have hk1_r : ((k + 1 : ℕ) : ℝ) ≤ ((B + 1 + Nat.totient M : ℕ) : ℝ) +
        ((X / M : ℕ) : ℝ) * (Nat.totient M : ℝ) := by
      have : k + 1 ≤ (B + 1 + Nat.totient M) + (X / M) * Nat.totient M := by
        nlinarith [hk_bound]
      exact_mod_cast this
    have hXM : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_rpos]
      exact_mod_cast Nat.div_mul_le_self X M
    have hnum : ((k + 1 : ℕ) : ℝ) ≤ ((B + 1 + Nat.totient M : ℕ) : ℝ) +
        ((X : ℝ) / (M : ℝ)) * (Nat.totient M : ℝ) := by
      have := mul_le_mul_of_nonneg_right hXM (Nat.cast_nonneg (Nat.totient M))
      linarith
    calc ((k + 1 : ℕ) : ℝ) / (X : ℝ)
        ≤ (((B + 1 + Nat.totient M : ℕ) : ℝ) + ((X : ℝ) / (M : ℝ)) * (Nat.totient M : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right hnum hX_pos.le
      _ = ((B + 1 + Nat.totient M : ℕ) : ℝ) / (X : ℝ) + (Nat.totient M : ℝ) / (M : ℝ) := by
            field_simp
  have hfirst_lt : ((B + 1 + Nat.totient M : ℕ) : ℝ) / (X : ℝ) < ε / 2 := by
    have hK_gt : (2 * ((B + 1 + Nat.totient M : ℕ) : ℝ)) / ε < (K : ℝ) := by
      have h1 : (2 * ((B + 1 + Nat.totient M : ℕ) : ℝ)) / ε ≤
          (⌈(2 * ((B + 1 + Nat.totient M : ℕ) : ℝ)) / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2_nat : ⌈(2 * ((B + 1 + Nat.totient M : ℕ) : ℝ)) / ε⌉₊ + 1 ≤ K := le_max_right 1 _
      have h2 : (⌈(2 * ((B + 1 + Nat.totient M : ℕ) : ℝ)) / ε⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast h2_nat
      linarith
    have hKX : (K : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hk.trans hk_le_X)
    have hgt : (2 * ((B + 1 + Nat.totient M : ℕ) : ℝ)) / ε < (X : ℝ) := hK_gt.trans_le hKX
    rw [div_lt_iff₀ hε] at hgt
    rw [div_lt_iff₀ hX_pos]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

private noncomputable def altSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((k.nth Nat.Prime : ℕ) : ℝ)

private noncomputable def pairTermQ (i : ℕ) : ℚ :=
  ((2 * i + 2 : ℚ) / ((2 * i + 1).nth Nat.Prime : ℚ)) -
  ((2 * i + 1 : ℚ) / ((2 * i).nth Nat.Prime : ℚ))

private lemma altSum_two_mul (j : ℕ) :
    altSum (2 * j) = ((∑ i ∈ Finset.range j, pairTermQ i : ℚ) : ℝ) := by
  induction j with
  | zero => simp [altSum]
  | succ j ih =>
    have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [altSum, h1, Finset.sum_range_succ, Finset.sum_range_succ, ← altSum, ih,
      Finset.sum_range_succ, Rat.cast_add]
    have hpow_even : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hpow_odd : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]
      norm_num
    have hterm : ((pairTermQ j : ℚ) : ℝ) =
        ((2 * j + 1 + 1 : ℕ) : ℝ) / (((2 * j + 1).nth Nat.Prime : ℕ) : ℝ) -
        ((2 * j + 1 : ℕ) : ℝ) / (((2 * j).nth Nat.Prime : ℕ) : ℝ) := by
      unfold pairTermQ
      push_cast
      ring
    rw [hpow_even, hpow_odd, hterm]
    ring

private lemma altSum_two_mul_add_one (j : ℕ) :
    altSum (2 * j + 1) = altSum (2 * j) -
      ((2 * j + 1 : ℕ) : ℝ) / (((2 * j).nth Nat.Prime : ℕ) : ℝ) := by
  rw [altSum, Finset.sum_range_succ, ← altSum]
  have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hpow]
  ring

theorem OMA.solution : OMA.R_Erdos15_erdos_15_R1.H1 := by
  intro h2
  have hcast_eq : (fun N : ℕ => ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) = altSum := by
    ext N
    unfold altSum
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rfl
  rw [hcast_eq]
  have heven_cauchy : CauchySeq (fun j : ℕ => altSum (2 * j)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set m : ℕ := max 1 (⌈4 / ε⌉₊ + 1)
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_lt : 2 / (m : ℝ) < ε := by
      have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈4 / ε⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
      have h24 : 2 / ε ≤ 4 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      have h3 : 2 / ε < (m : ℝ) := by linarith
      rw [div_lt_iff₀ hε] at h3
      rw [div_lt_iff₀ hm_pos]
      linarith
    obtain ⟨N, hN⟩ := h2 m hm1
    refine ⟨N, fun a ha b hb => ?_⟩
    have hdist_from_N : ∀ M : ℕ, N ≤ M → |altSum (2 * M) - altSum (2 * N)| ≤ 1 / (m : ℝ) := by
      intro M hNM
      rw [altSum_two_mul M, altSum_two_mul N, ← Rat.cast_sub, ← Rat.cast_abs]
      have hdiff : (∑ i ∈ Finset.range M, pairTermQ i) - (∑ i ∈ Finset.range N, pairTermQ i) =
          ∑ i ∈ Finset.Ico N M, pairTermQ i := by
        have hsum := Finset.sum_range_add_sum_Ico pairTermQ hNM
        linarith
      rw [hdiff]
      have hq : |∑ i ∈ Finset.Ico N M, pairTermQ i| ≤ 1 / (m : ℚ) := hN M hNM
      have hr : ((|∑ i ∈ Finset.Ico N M, pairTermQ i| : ℚ) : ℝ) ≤ ((1 / (m : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hq
      simpa using hr
    rw [Real.dist_eq]
    have htri : |altSum (2 * a) - altSum (2 * b)| ≤
        |altSum (2 * a) - altSum (2 * N)| + |altSum (2 * b) - altSum (2 * N)| := by
      have := abs_sub_le (altSum (2 * a)) (altSum (2 * N)) (altSum (2 * b))
      rwa [abs_sub_comm (altSum (2 * N)) (altSum (2 * b))] at this
    have ha' := hdist_from_N a ha
    have hb' := hdist_from_N b hb
    have h2m : 1 / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) := by ring
    linarith
  obtain ⟨l, hl_even⟩ := cauchySeq_tendsto_of_complete heven_cauchy
  have hl_odd : Tendsto (fun j : ℕ => altSum (2 * j + 1)) atTop (𝓝 l) := by
    have hterm_zero : Tendsto (fun j : ℕ =>
        ((2 * j + 1 : ℕ) : ℝ) / (((2 * j).nth Nat.Prime : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_succ_div_nth_prime_zero.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have hsub : Tendsto (fun j : ℕ => altSum (2 * j) -
        ((2 * j + 1 : ℕ) : ℝ) / (((2 * j).nth Nat.Prime : ℕ) : ℝ)) atTop (𝓝 (l - 0)) :=
      hl_even.sub hterm_zero
    simp only [sub_zero] at hsub
    simpa only [← altSum_two_mul_add_one] using hsub
  refine ⟨l, ?_⟩
  rw [Metric.tendsto_atTop] at hl_even hl_odd ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hl_even ε hε
  obtain ⟨N2, hN2⟩ := hl_odd ε hε
  refine ⟨2 * max N1 N2, fun n hn => ?_⟩
  have hdiv1 : N1 ≤ n / 2 := by omega
  have hdiv2 : N2 ≤ n / 2 := by omega
  rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hj_eq : j = n / 2 := by omega
    have h2j : n = 2 * j := by omega
    rw [h2j]
    exact hN1 j (hj_eq ▸ hdiv1)
  · have hj_eq : j = n / 2 := by omega
    rw [hj]
    exact hN2 j (hj_eq ▸ hdiv2)
