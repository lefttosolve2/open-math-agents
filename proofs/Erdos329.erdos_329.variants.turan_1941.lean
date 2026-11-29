import FormalConjectures.ErdosProblems.«329»

-- Shorter proof of Erdős Problem 329 — turan 1941

open Finset Filter

theorem OMA.solution : type_of% @Erdos329.erdos_329.variants.turan_1941 := by
  classical
  intro A hA
  unfold Erdos329.sidonUpperDensity
  refine le_of_forall_pos_le_add fun ε hε => limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by unfold Erdos329.sqrtPartialDensity; positivity) ?_
  let K : ℝ := 2 * (1 + ε) ^ 2 / ε ^ 2
  obtain ⟨N0, hN0⟩ := exists_nat_ge (K ^ 2 + 1)
  filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
  have hN' : (N0 : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith [sq_nonneg K]
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  unfold Erdos329.sqrtPartialDensity
  let F := (Icc 1 N).filter (· ∈ A)
  have hcoe : A ∩ Set.Icc 1 N = F := by
    ext x; simp only [F, Set.mem_inter_iff, Set.mem_Icc, coe_filter, mem_Icc, Set.mem_ofPred_eq]; tauto
  rw [hcoe, Set.ncard_coe_finset, div_le_iff₀ hsq]
  by_contra! hcon
  set k : ℝ := F.card with hk
  have hk0 : 0 < k := lt_of_le_of_lt (by positivity) hcon
  have hk1 : 1 ≤ k := by rw [hk] at hk0 ⊢; exact_mod_cast Nat.cast_pos.1 hk0
  let u := ⌈ε * N⌉₊
  have hu1 : ε * N ≤ (u : ℝ) := Nat.le_ceil _
  have hu2 : (u : ℝ) ≤ ε * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hupos : (0 : ℝ) < u := lt_of_lt_of_le (mul_pos hε hNpos) hu1
  let R := range (N + u)
  let W (t : ℕ) := F.filter fun a => a ≤ t ∧ t < a + u
  have h1 : ∑ t ∈ R, (W t).card = F.card * u := by
    simp only [W, card_filter]; rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    rw [← card_filter, show R.filter (fun t => a ≤ t ∧ t < a + u) = Ico a (a + u) by
      ext t; have := (mem_Icc.1 (mem_filter.1 ha).1).2; simp only [R, mem_filter, mem_range, mem_Ico]; omega]
    simp
  have h2 : ∑ t ∈ R, (W t).offDiag.card ≤ u * u := by
    rw [← card_sigma]
    refine (card_le_card_of_injOn (fun p => (p.1 - p.2.1, p.1 - p.2.2)) ?_ ?_ :
      (R.sigma fun t => (W t).offDiag).card ≤ (range u).offDiag.card).trans (by rw [offDiag_card]; simp)
    · rintro ⟨t, a, b⟩ hp
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag, W, R, mem_filter, mem_range] at hp ⊢; omega
    · rintro ⟨t, a, b⟩ hp ⟨t', a', b'⟩ hp' heq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag, W, R, mem_filter, mem_range, Prod.mk.injEq] at hp hp' heq
      obtain ⟨-, ⟨aF, a1, a2⟩, ⟨bF, b1, b2⟩, ab⟩ := hp
      obtain ⟨-, ⟨aF', a1', a2'⟩, ⟨bF', b1', b2'⟩, _⟩ := hp'
      rcases hA a (mem_filter.1 aF).2 a' (mem_filter.1 aF').2 b' (mem_filter.1 bF').2 b (mem_filter.1 bF).2 (by omega) with ⟨rfl, rfl⟩ | ⟨h1, _⟩
      · obtain rfl : t = t' := by omega
        rfl
      · exact absurd h1 ab
  have hwin : (F.card * u) ^ 2 ≤ (N + u) * (F.card * u + u * u) := by
    have h3 : (∑ t ∈ R, (W t).card) ^ 2 ≤ R.card * ∑ t ∈ R, (W t).card ^ 2 := sq_sum_le_card_mul_sum_sq
    have h4 (t : ℕ) : (W t).card ^ 2 = (W t).card + (W t).offDiag.card := by rw [offDiag_card, sq]; have := Nat.le_mul_self (W t).card; omega
    simp_rw [h4] at h3; rw [sum_add_distrib, h1, show R.card = N + u from card_range _] at h3
    exact h3.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h2 _))
  have hkk : (1 + ε) ^ 2 * N < k ^ 2 := by
    have := mul_self_lt_mul_self (by positivity : 0 ≤ (1 + ε) * Real.sqrt N) hcon
    nlinarith [Real.mul_self_sqrt hNpos.le]
  have hru : k ^ 2 * u ≤ ((N : ℝ) + u) * (k + u) := le_of_mul_le_mul_right (by
    have : (k * u) ^ 2 ≤ ((N : ℝ) + u) * (k * u + u * u) := by rw [hk]; exact_mod_cast hwin
    nlinarith) hupos
  have s1 : ε * k ^ 2 ≤ (1 + ε) * (k + u) := le_of_mul_le_mul_right (by
    have := mul_le_mul_of_nonneg_left hru hε.le
    have := mul_le_mul_of_nonneg_right (by nlinarith : ε * ((N : ℝ) + u) ≤ (1 + ε) * u) (by positivity : 0 ≤ k + u)
    nlinarith) hupos
  have s2 : ε * k ^ 2 ≤ (1 + ε) * (k + 1) + ε * ((1 + ε) * N) := by nlinarith
  have s3 : (1 + ε) * (ε * ((1 + ε) * N)) < ε * k ^ 2 := by nlinarith
  have s4 : ε ^ 2 * k ^ 2 < (1 + ε) ^ 2 * (k + 1) := by nlinarith
  have s5 : ε ^ 2 * k ^ 2 < 2 * (1 + ε) ^ 2 * k := by nlinarith [sq_nonneg (1 + ε)]
  have hb : ε ^ 2 * k < 2 * (1 + ε) ^ 2 := lt_of_mul_lt_mul_right (by nlinarith) hk0.le
  have hkK : k < K := (lt_div_iff₀ (by positivity)).2 (by linarith)
  have hsqk : Real.sqrt N < k := by nlinarith
  have hK0 : 0 ≤ K := by positivity
  nlinarith [Real.mul_self_sqrt hNpos.le]
