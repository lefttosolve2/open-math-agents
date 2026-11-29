import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R3_H1_R1_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H1.R3.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H1.R3.H1.R1.H1.R1.H1.R1
-- Credit: @C3lly91

open Real
open scoped BigOperators NNReal

namespace OMA.GrokTrapezoid

/-- Trapezoid bump: rises on `[a, a+δ]`, equals `1`, falls on `[b-δ, b]`. -/
noncomputable def tr (a b δ t : ℝ) : ℝ := max 0 (min 1 (min ((t - a) / δ) ((b - t) / δ)))

lemma tr_nonneg (a b δ t : ℝ) : 0 ≤ tr a b δ t := le_max_left _ _

lemma tr_le_one (a b δ t : ℝ) : tr a b δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma tr_support {a b δ t : ℝ} (hδ : 0 < δ) (h : tr a b δ t ≠ 0) : a < t ∧ t < b := by
  by_contra hc
  apply h
  unfold tr
  apply max_eq_left
  rw [not_and_or] at hc
  rcases hc with hc | hc
  · have : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    exact (min_le_right _ _).trans ((min_le_left _ _).trans this)
  · have : (b - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    exact (min_le_right _ _).trans ((min_le_right _ _).trans this)

lemma tr_lipschitz (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (1 / δ)) (tr a b δ) := by
  have hK : ((Real.toNNReal (1 / δ) : NNReal) : ℝ) = 1 / δ := Real.coe_toNNReal _ (by positivity)
  have h1 : LipschitzWith (Real.toNNReal (1 / δ)) (fun t : ℝ => (t - a) / δ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, hK, show (x - a) / δ - (y - a) / δ = (x - y) / δ by ring,
      abs_div, abs_of_pos hδ]
    exact le_of_eq (by ring)
  have h2 : LipschitzWith (Real.toNNReal (1 / δ)) (fun t : ℝ => (b - t) / δ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, hK, show (b - x) / δ - (b - y) / δ = -((x - y) / δ) by ring,
      abs_neg, abs_div, abs_of_pos hδ]
    exact le_of_eq (by ring)
  have h3 := ((h1.min h2).const_min 1).const_max 0
  rw [max_self] at h3
  exact h3

lemma F0 {A B : ℝ} (h : A ≤ 0 ∨ B ≤ 0) : max 0 (min 1 (min A B)) = 0 := by
  apply max_eq_left
  rcases h with h | h
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans h)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans h)

lemma F1 {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) : max 0 (min 1 (min A B)) = 1 := by
  rw [min_eq_left (le_min hA hB), max_eq_right zero_le_one]

lemma FA {A B : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1) (hB : A ≤ B) : max 0 (min 1 (min A B)) = A := by
  rw [min_eq_left hB, min_eq_right h1, max_eq_right h0]

lemma FB {A B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 1) (hA : B ≤ A) : max 0 (min 1 (min A B)) = B := by
  rw [min_eq_right hA, min_eq_right h1, max_eq_right h0]

/-- The three bumps form a partition of unity on `[δ, 1-δ]`. -/
lemma partition {δ t : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1/8) :
    tr 0 (1/3 + δ) δ t + tr (1/3) (2/3 + δ) δ t + tr (2/3) 1 δ t ≤ 1 ∧
    (δ ≤ t → t ≤ 1 - δ → tr 0 (1/3 + δ) δ t + tr (1/3) (2/3 + δ) δ t + tr (2/3) 1 δ t = 1) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t / δ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 / (3 * δ) := ⟨_, rfl⟩
  have hR8 : 8/3 ≤ R := by
    rw [hR, le_div_iff₀ (by positivity)]; nlinarith
  have ht : t = s * δ := by rw [hs]; field_simp
  have hRd : R * δ = 1/3 := by rw [hR]; field_simp
  have e1 : (t - 0) / δ = s := by rw [ht, sub_zero]; field_simp
  have e2 : (1/3 + δ - t) / δ = R + 1 - s := by
    rw [div_eq_iff hδ.ne', ht]; linear_combination -hRd
  have e3 : (t - 1/3) / δ = s - R := by
    rw [div_eq_iff hδ.ne', ht]; linear_combination hRd
  have e4 : (2/3 + δ - t) / δ = 2 * R + 1 - s := by
    rw [div_eq_iff hδ.ne', ht]; linear_combination -2 * hRd
  have e5 : (t - 2/3) / δ = s - 2 * R := by
    rw [div_eq_iff hδ.ne', ht]; linear_combination 2 * hRd
  have e6 : (1 - t) / δ = 3 * R - s := by
    rw [div_eq_iff hδ.ne', ht]; linear_combination -3 * hRd
  have hlo : δ ≤ t → 1 ≤ s := fun h => by rw [ht] at h; nlinarith
  have hhi : t ≤ 1 - δ → s ≤ 3 * R - 1 := fun h => by
    rw [ht] at h; nlinarith
  simp only [tr, e1, e2, e3, e4, e5, e6]
  have key : ∀ v1 v2 v3 : ℝ, v1 = max 0 (min 1 (min s (R + 1 - s))) →
      v2 = max 0 (min 1 (min (s - R) (2 * R + 1 - s))) →
      v3 = max 0 (min 1 (min (s - 2 * R) (3 * R - s))) →
      v1 + v2 + v3 ≤ 1 ∧ (1 ≤ s → s ≤ 3 * R - 1 → v1 + v2 + v3 = 1) := by
    intro v1 v2 v3 h1 h2 h3
    rcases le_or_gt s 0 with r | r0
    · rw [F0 (Or.inl r)] at h1; rw [F0 (Or.inl (by linarith))] at h2
      rw [F0 (Or.inl (by linarith))] at h3
      exact ⟨by linarith, fun h _ => by linarith⟩
    rcases le_or_gt s 1 with r | r1
    · rw [FA r0.le r (by linarith)] at h1; rw [F0 (Or.inl (by linarith))] at h2
      rw [F0 (Or.inl (by linarith))] at h3
      exact ⟨by linarith, fun h _ => by linarith⟩
    rcases le_or_gt s R with r | r2
    · rw [F1 r1.le (by linarith)] at h1; rw [F0 (Or.inl (by linarith))] at h2
      rw [F0 (Or.inl (by linarith))] at h3
      exact ⟨by linarith, fun _ _ => by linarith⟩
    rcases le_or_gt s (R + 1) with r | r3
    · rw [FB (by linarith) (by linarith) (by linarith)] at h1
      rw [FA (by linarith) (by linarith) (by linarith)] at h2
      rw [F0 (Or.inl (by linarith))] at h3
      exact ⟨by linarith, fun _ _ => by linarith⟩
    rcases le_or_gt s (2 * R) with r | r4
    · rw [F0 (Or.inr (by linarith))] at h1
      rw [F1 (by linarith) (by linarith)] at h2
      rw [F0 (Or.inl (by linarith))] at h3
      exact ⟨by linarith, fun _ _ => by linarith⟩
    rcases le_or_gt s (2 * R + 1) with r | r5
    · rw [F0 (Or.inr (by linarith))] at h1
      rw [FB (by linarith) (by linarith) (by linarith)] at h2
      rw [FA (by linarith) (by linarith) (by linarith)] at h3
      exact ⟨by linarith, fun _ _ => by linarith⟩
    rcases le_or_gt s (3 * R - 1) with r | r6
    · rw [F0 (Or.inr (by linarith))] at h1
      rw [F0 (Or.inr (by linarith))] at h2
      rw [F1 (by linarith) (by linarith)] at h3
      exact ⟨by linarith, fun _ _ => by linarith⟩
    rcases le_or_gt s (3 * R) with r | r7
    · rw [F0 (Or.inr (by linarith))] at h1
      rw [F0 (Or.inr (by linarith))] at h2
      rw [FB (by linarith) (by linarith) (by linarith)] at h3
      exact ⟨by linarith, fun _ h => by linarith⟩
    · rw [F0 (Or.inr (by linarith))] at h1
      rw [F0 (Or.inr (by linarith))] at h2
      rw [F0 (Or.inr (by linarith))] at h3
      exact ⟨by linarith, fun _ h => by linarith⟩
  obtain ⟨k1, k2⟩ := key _ _ _ rfl rfl rfl
  exact ⟨k1, fun a b => k2 (hlo a) (hhi b)⟩

lemma exp_four_ge : (16 : ℝ) ≤ Real.exp 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have : Real.exp 4 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  rw [this]
  have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  nlinarith

lemma bad_card (N : ℕ) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    ((Finset.univ.filter (fun i : Fin N =>
      ¬ (δ ≤ (i.val : ℝ) / N ∧ (i.val : ℝ) / N ≤ 1 - δ))).card : ℝ) ≤ 2 * δ * N + 2 := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set m := ⌈δ * N⌉₊ with hm
  have hm' : (m : ℝ) < δ * N + 1 := Nat.ceil_lt_add_one (by positivity)
  set lo := Finset.univ.filter (fun i : Fin N => (i.val : ℝ) / N < δ) with hlo
  set hi := Finset.univ.filter (fun i : Fin N => 1 - δ < (i.val : ℝ) / N) with hhi
  have hsub : Finset.univ.filter (fun i : Fin N =>
      ¬ (δ ≤ (i.val : ℝ) / N ∧ (i.val : ℝ) / N ≤ 1 - δ)) ⊆ lo ∪ hi := by
    intro i hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hi'
    rcases hi' with h | h
    · exact Finset.mem_union_left _ (by simp [hlo, h])
    · exact Finset.mem_union_right _ (by simp [hhi, h])
  have hlo_card : lo.card ≤ m := by
    have : lo.card ≤ (Finset.range m).card := by
      refine Finset.card_le_card_of_injOn (fun i => i.val) ?_ ?_
      · intro i hi'
        simp only [Finset.mem_coe, hlo, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        simp only [Finset.mem_coe, Finset.mem_range]
        rw [hm, Nat.lt_ceil]
        rwa [div_lt_iff₀ hN'] at hi'
      · intro i _ j _ h
        exact Fin.ext h
    simpa using this
  have hhi_card : hi.card ≤ m := by
    have : hi.card ≤ (Finset.range m).card := by
      refine Finset.card_le_card_of_injOn (fun i => N - 1 - i.val) ?_ ?_
      · intro i hi'
        simp only [Finset.mem_coe, hhi, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        simp only [Finset.mem_coe, Finset.mem_range]
        rw [hm, Nat.lt_ceil]
        rw [lt_div_iff₀ hN'] at hi'
        have hi1 : i.val ≤ N - 1 := by omega
        have : ((N - 1 - i.val : ℕ) : ℝ) = (N : ℝ) - 1 - i.val := by
          rw [Nat.cast_sub hi1, Nat.cast_sub (by omega : 1 ≤ N)]; simp
        rw [this]
        nlinarith
      · intro i _ j _ h
        simp only at h
        have := i.isLt; have := j.isLt
        exact Fin.ext (by omega)
    simpa using this
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le lo hi
  have h3 : ((Finset.univ.filter (fun i : Fin N =>
      ¬ (δ ≤ (i.val : ℝ) / N ∧ (i.val : ℝ) / N ≤ 1 - δ))).card : ℝ) ≤ (m : ℝ) + m := by
    exact_mod_cast (h1.trans (h2.trans (Nat.add_le_add hlo_card hhi_card)))
  linarith

theorem core :
  let window := fun (x : ℝ) (v : ℝ → ℝ) =>
    ∃ (c : ℝ) (L : NNReal), (∀ t, 0 ≤ v t ∧ v t ≤ 1) ∧
      (∀ t, v t ≠ 0 → 0 < t ∧ t < 1 ∧ |t-c| < 1/4) ∧
      LipschitzWith L v ∧ (L:ℝ)+2 ≤ exp x
  ∃ D : ℕ, 2 ≤ D ∧ ∀ (N : ℕ) (z : Fin N → ℝ) (q M σ : ℝ),
    0 < N → 0 ≤ q → 0 < M → M ≤ exp q → exp (-q) ≤ σ →
    (∀ i, |z i| ≤ M) → σ ≤ 𝔼 i, z i → 1/(N:ℝ) ≤ σ/(100*M) →
    ∃ v : ℝ → ℝ, window ((q+2)^D) v ∧
      exp (-((q+2)^D)) ≤ 𝔼 i : Fin N, z i*v ((i.val:ℝ)/N) := by
  intro window
  refine ⟨2, le_rfl, ?_⟩
  intro N z q M σ hN hq hM hMq hσ hz hmean hNσ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hσpos : 0 < σ := lt_of_lt_of_le (Real.exp_pos _) hσ
  have hzM : ∀ i, z i ≤ M := fun i => (abs_le.1 (hz i)).2
  have hzM' : ∀ i, -M ≤ z i := fun i => (abs_le.1 (hz i)).1
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, le_div_iff₀ hN'] at hmean
  have hsumM : ∑ i, z i ≤ N * M := by
    calc ∑ i, z i ≤ ∑ _i : Fin N, M := Finset.sum_le_sum fun i _ => hzM i
      _ = N * M := by simp
  have hσM : σ ≤ M := by nlinarith
  have h100 : 100 * M ≤ σ * N := by
    rw [div_le_div_iff₀ hN' (by positivity)] at hNσ; linarith
  set δ := σ / (8 * M) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ8 : δ ≤ 1 / 8 := by
    rw [hδdef, div_le_iff₀ (by positivity)]; linarith
  have hMδ : 8 * M * δ = σ := by rw [hδdef]; field_simp
  -- Lipschitz budget
  have hinvσ : 1 / σ ≤ Real.exp q := by
    rw [div_le_iff₀ hσpos]
    have := mul_le_mul_of_nonneg_left hσ (Real.exp_pos q).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have hbudget : 1 / δ + 2 ≤ Real.exp ((q + 2) ^ 2) := by
    have e1 : 1 / δ = 8 * M * (1 / σ) := by rw [hδdef]; field_simp
    have hq1 : 1 ≤ Real.exp q := Real.one_le_exp hq
    have hE : Real.exp ((q + 2) ^ 2) ≥ Real.exp q * Real.exp q * Real.exp 4 := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h16 := exp_four_ge
    have hMσ : M * (1 / σ) ≤ Real.exp q * Real.exp q :=
      mul_le_mul hMq hinvσ (by positivity) (Real.exp_pos q).le
    have : 1 ≤ Real.exp q * Real.exp q := by nlinarith
    nlinarith
  have hwin : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → b - a ≤ 1 / 2 → window ((q + 2) ^ 2) (tr a b δ) := by
    intro a b ha hb hab
    refine ⟨(a + b) / 2, Real.toNNReal (1 / δ), fun t => ⟨tr_nonneg _ _ _ _, tr_le_one _ _ _ _⟩,
      ?_, tr_lipschitz a b hδ, ?_⟩
    · intro t ht
      obtain ⟨h1, h2⟩ := tr_support hδ ht
      refine ⟨by linarith, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · rw [Real.coe_toNNReal _ (by positivity)]; exact hbudget
  -- partition of unity and the averaging step
  set t : Fin N → ℝ := fun i => (i.val : ℝ) / N with htdef
  set v1 := tr 0 (1/3 + δ) δ with hv1
  set v2 := tr (1/3) (2/3 + δ) δ with hv2
  set v3 := tr (2/3) 1 δ with hv3
  set bad := Finset.univ.filter (fun i : Fin N => ¬ (δ ≤ t i ∧ t i ≤ 1 - δ)) with hbad
  have hpt : ∀ i, z i - M * (if i ∈ bad then 1 else 0) ≤
      z i * (v1 (t i) + v2 (t i) + v3 (t i)) := by
    intro i
    obtain ⟨hle, heq⟩ := partition (t := t i) hδ hδ8
    by_cases hb : i ∈ bad
    · rw [if_pos hb]
      have h0 : 0 ≤ v1 (t i) + v2 (t i) + v3 (t i) := by
        have := tr_nonneg 0 (1/3 + δ) δ (t i)
        have := tr_nonneg (1/3) (2/3 + δ) δ (t i)
        have := tr_nonneg (2/3) 1 δ (t i)
        simp only [hv1, hv2, hv3]; linarith
      nlinarith [mul_nonneg (sub_nonneg.2 (hzM i)) (sub_nonneg.2 hle), mul_nonneg hM.le h0]
    · rw [if_neg hb]
      simp only [hbad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
      rw [heq hb.1 hb.2, mul_one]; linarith
  have hcard := bad_card N hN hδ
  have hsum : ∑ i, z i - M * bad.card ≤
      ∑ i, z i * (v1 (t i) + v2 (t i) + v3 (t i)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at this
    simpa using this
  have hsplit : ∑ i, z i * (v1 (t i) + v2 (t i) + v3 (t i)) =
      ∑ i, z i * v1 (t i) + ∑ i, z i * v2 (t i) + ∑ i, z i * v3 (t i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hbadR : (bad.card : ℝ) ≤ 2 * δ * N + 2 := hcard
  have hbig : N * σ / 2 ≤ ∑ i, z i * v1 (t i) + ∑ i, z i * v2 (t i) + ∑ i, z i * v3 (t i) := by
    rw [← hsplit]
    have : M * bad.card ≤ M * (2 * δ * N + 2) := mul_le_mul_of_nonneg_left hbadR hM.le
    nlinarith
  -- final exponent bound
  have hfin : Real.exp (-((q + 2) ^ 2)) ≤ σ / 6 := by
    have h16 := exp_four_ge
    have : Real.exp (-q) ≥ Real.exp 4 * Real.exp (-((q + 2) ^ 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have := Real.exp_pos (-((q + 2) ^ 2))
    nlinarith
  have hpick : ∀ v : ℝ → ℝ, N * σ / 6 ≤ ∑ i, z i * v (t i) →
      Real.exp (-((q + 2) ^ 2)) ≤ 𝔼 i : Fin N, z i * v ((i.val : ℝ) / N) := by
    intro v hv
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, le_div_iff₀ hN']
    have : σ / 6 * N ≤ ∑ i, z i * v (t i) := by linarith
    have h2 := mul_le_mul_of_nonneg_right hfin hN'.le
    exact h2.trans this
  by_cases c1 : N * σ / 6 ≤ ∑ i, z i * v1 (t i)
  · exact ⟨v1, hwin _ _ le_rfl (by linarith) (by linarith), hpick v1 c1⟩
  by_cases c2 : N * σ / 6 ≤ ∑ i, z i * v2 (t i)
  · exact ⟨v2, hwin _ _ (by norm_num) (by linarith) (by linarith), hpick v2 c2⟩
  have c3 : N * σ / 6 ≤ ∑ i, z i * v3 (t i) := by linarith
  exact ⟨v3, hwin _ _ (by norm_num) le_rfl (by norm_num), hpick v3 c3⟩

end OMA.GrokTrapezoid

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R3_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.GrokTrapezoid.core
