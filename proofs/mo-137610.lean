import OMAStatements.S_mo_137610

-- Problem: Lyapunov function of exponential growth for existence of a solution of an SDE
-- Upstream: formal-conjectures statements/mo-137610.lean:0 (declaration OMA.S_mo_137610.main)
-- Credit: @thijsmissiaen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA

open Set Filter Topology

section ConcaveSeries

private noncomputable def gTerm (seq : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ := t / (seq k + t)
private noncomputable def gTerm1 (seq : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ := seq k / (seq k + t) ^ 2
private noncomputable def gTerm2 (seq : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ := -2 * seq k / (seq k + t) ^ 3

private noncomputable def phi (seq : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k : ℕ, gTerm seq k t
private noncomputable def phi1 (seq : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k : ℕ, gTerm1 seq k t
private noncomputable def phi2 (seq : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k : ℕ, gTerm2 seq k t

private lemma seq_pos {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k) (k : ℕ) :
    0 < seq k :=
  lt_of_lt_of_le (by positivity) (hseq k)

private lemma seq_ge_one {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k) (k : ℕ) :
    1 ≤ seq k := by
  calc (1 : ℝ) = (1 : ℝ) ^ k := by simp
    _ ≤ (2 : ℝ) ^ k := by gcongr; norm_num
    _ ≤ seq k := hseq k

private lemma hasDerivAt_gTerm {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gTerm seq k) (gTerm1 seq k t) t := by
  have hpos : 0 < seq k + t := add_pos (seq_pos hseq k) ht
  have hne : seq k + t ≠ 0 := ne_of_gt hpos
  unfold gTerm gTerm1
  have h1 : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun y : ℝ => seq k + y) 1 t := (hasDerivAt_id t).const_add (seq k)
  have hdiv : HasDerivAt (fun y : ℝ => y / (seq k + y))
      ((1 * (seq k + t) - t * 1) / (seq k + t) ^ 2) t := h1.fun_div h2 hne
  have heq : (1 * (seq k + t) - t * 1) / (seq k + t) ^ 2 = seq k / (seq k + t) ^ 2 := by ring
  exact heq ▸ hdiv

private lemma hasDerivAt_gTerm1 {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gTerm1 seq k) (gTerm2 seq k t) t := by
  have hpos : 0 < seq k + t := add_pos (seq_pos hseq k) ht
  have hne : seq k + t ≠ 0 := ne_of_gt hpos
  have hne2 : (seq k + t) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  unfold gTerm1 gTerm2
  have h1 : HasDerivAt (fun _ : ℝ => seq k) 0 t := hasDerivAt_const t (seq k)
  have hbase : HasDerivAt (fun y : ℝ => seq k + y) 1 t := (hasDerivAt_id t).const_add (seq k)
  have hpow : HasDerivAt (fun y : ℝ => (seq k + y) ^ 2)
      (((2 : ℕ) : ℝ) * (seq k + t) ^ (2 - 1) * 1) t := hbase.fun_pow 2
  have h2eq : ((2 : ℕ) : ℝ) * (seq k + t) ^ (2 - 1) * 1 = 2 * (seq k + t) := by
    simp
  have h2 : HasDerivAt (fun y : ℝ => (seq k + y) ^ 2) (2 * (seq k + t)) t := h2eq ▸ hpow
  have hdiv : HasDerivAt (fun y : ℝ => seq k / (seq k + y) ^ 2)
      ((0 * (seq k + t) ^ 2 - seq k * (2 * (seq k + t))) / ((seq k + t) ^ 2) ^ 2) t :=
    h1.fun_div h2 hne2
  have heq :
      (0 * (seq k + t) ^ 2 - seq k * (2 * (seq k + t))) / ((seq k + t) ^ 2) ^ 2 =
        -2 * seq k / (seq k + t) ^ 3 := by
    field_simp [hne]
    ring
  exact heq ▸ hdiv

private lemma gTerm_nonneg {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ gTerm seq k t := by
  unfold gTerm
  exact div_nonneg (le_of_lt ht) (le_of_lt (add_pos (seq_pos hseq k) ht))

private lemma gTerm_le_mul_geom {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    gTerm seq k t ≤ t * ((1 : ℝ) / 2) ^ k := by
  unfold gTerm
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsk : (2 : ℝ) ^ k ≤ seq k := hseq k
  have hden : (2 : ℝ) ^ k ≤ seq k + t := by linarith
  calc t / (seq k + t)
      ≤ t / (2 : ℝ) ^ k := div_le_div_of_nonneg_left (le_of_lt ht) h2k hden
    _ = t * ((1 : ℝ) / 2) ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]

private lemma summable_gTerm {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun k => gTerm seq k t) :=
  Summable.of_nonneg_of_le (fun k => gTerm_nonneg hseq k ht)
    (fun k => gTerm_le_mul_geom hseq k ht) (summable_geometric_two.mul_left t)

private lemma norm_gTerm1_le {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖gTerm1 seq k t‖ ≤ ((1 : ℝ) / 2) ^ k := by
  unfold gTerm1
  have hsk : 0 < seq k := seq_pos hseq k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hden : 0 < (seq k + t) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (le_of_lt hsk) (le_of_lt hden))]
  have hsq : seq k ^ 2 ≤ (seq k + t) ^ 2 := by nlinarith
  calc seq k / (seq k + t) ^ 2
      ≤ seq k / seq k ^ 2 := div_le_div_of_nonneg_left (le_of_lt hsk) (by positivity) hsq
    _ = 1 / seq k := by field_simp [ne_of_gt hsk]
    _ ≤ 1 / (2 : ℝ) ^ k := div_le_div_of_nonneg_left zero_le_one h2k (hseq k)
    _ = ((1 : ℝ) / 2) ^ k := by simp [one_div, inv_pow]

private lemma summable_gTerm1 {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun k => gTerm1 seq k t) :=
  Summable.of_norm_bounded summable_geometric_two (fun k => norm_gTerm1_le hseq k ht)

private lemma norm_gTerm2_le {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖gTerm2 seq k t‖ ≤ 2 * ((1 : ℝ) / 2) ^ k := by
  unfold gTerm2
  have hsk : 0 < seq k := seq_pos hseq k
  have hsk1 : 1 ≤ seq k := seq_ge_one hseq k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpos : 0 < seq k + t := add_pos hsk ht
  have hden : 0 < (seq k + t) ^ 3 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden,
      show |-2 * seq k| = 2 * seq k by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsk]]
  have hcube : seq k ^ 2 ≤ (seq k + t) ^ 3 := by
    calc seq k ^ 2 = seq k ^ 2 * 1 := by ring
      _ ≤ seq k ^ 2 * seq k := by nlinarith
      _ = seq k ^ 3 := by ring
      _ ≤ (seq k + t) ^ 3 := by gcongr; linarith
  calc 2 * seq k / (seq k + t) ^ 3
      ≤ 2 * seq k / seq k ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
    _ = 2 / seq k := by field_simp [ne_of_gt hsk]
    _ ≤ 2 / (2 : ℝ) ^ k := div_le_div_of_nonneg_left (by norm_num) h2k (hseq k)
    _ = 2 * ((1 : ℝ) / 2) ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]

private lemma hasDerivAt_phi {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phi seq) (phi1 seq t) t := by
  unfold phi phi1
  exact hasDerivAt_tsum_of_isPreconnected
    summable_geometric_two isOpen_Ioi isPreconnected_Ioi
    (fun k y hy => hasDerivAt_gTerm hseq k hy)
    (fun k y hy => norm_gTerm1_le hseq k hy)
    (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
    (summable_gTerm hseq (by norm_num : (0 : ℝ) < 1))
    ht

private lemma hasDerivAt_phi1 {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phi1 seq) (phi2 seq t) t := by
  unfold phi1 phi2
  exact hasDerivAt_tsum_of_isPreconnected
    (summable_geometric_two.mul_left 2) isOpen_Ioi isPreconnected_Ioi
    (fun k y hy => hasDerivAt_gTerm1 hseq k hy)
    (fun k y hy => norm_gTerm2_le hseq k hy)
    (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
    (summable_gTerm1 hseq (by norm_num : (0 : ℝ) < 1))
    ht

private lemma continuousOn_phi2 {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k) :
    ContinuousOn (phi2 seq) (Ioi 0) := by
  unfold phi2
  refine continuousOn_tsum (fun k => ?_) (summable_geometric_two.mul_left 2)
    (fun k y hy => norm_gTerm2_le hseq k hy)
  unfold gTerm2
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact (continuousOn_const.add continuousOn_id).pow 3
  · intro y hy
    exact pow_ne_zero 3 (ne_of_gt (add_pos (seq_pos hseq k) hy))

private lemma contDiffOn_two_phi {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k) :
    ContDiffOn ℝ 2 (phi seq) (Ioi 0) := by
  have h1eq : EqOn (deriv (phi seq)) (phi1 seq) (Ioi 0) := fun y hy =>
    (hasDerivAt_phi hseq hy).deriv
  have h2eq : EqOn (deriv (deriv (phi seq))) (phi2 seq) (Ioi 0) := by
    intro y hy
    have hev : deriv (phi seq) =ᶠ[𝓝 y] phi1 seq :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) h1eq
    rw [Filter.EventuallyEq.deriv_eq hev]
    exact (hasDerivAt_phi1 hseq hy).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun y hy => (hasDerivAt_phi hseq hy).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨?_, by simp, ?_⟩
  · intro y hy
    have hev : deriv (phi seq) =ᶠ[𝓝 y] phi1 seq :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) h1eq
    exact ((hasDerivAt_phi1 hseq hy).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  · rw [contDiffOn_zero]
    exact (continuousOn_phi2 hseq).congr h2eq

private lemma phi_nonneg {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ phi seq t :=
  tsum_nonneg fun k => gTerm_nonneg hseq k ht

private lemma phi1_nonneg {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    {t : ℝ} (_ht : 0 < t) :
    0 ≤ phi1 seq t :=
  tsum_nonneg fun k => by
    unfold gTerm1
    exact div_nonneg (le_of_lt (seq_pos hseq k)) (sq_nonneg _)

private lemma phi2_nonpos {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    {t : ℝ} (ht : 0 < t) :
    phi2 seq t ≤ 0 :=
  tsum_nonpos fun k => by
    unfold gTerm2
    have hsk : 0 < seq k := seq_pos hseq k
    have hden : 0 < (seq k + t) ^ 3 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)

private lemma mul_phi1_le_phi {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k)
    {t : ℝ} (ht : 0 < t) :
    t * phi1 seq t ≤ phi seq t := by
  unfold phi phi1
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((summable_gTerm1 hseq ht).mul_left t)
    (summable_gTerm hseq ht)
  unfold gTerm gTerm1
  have hsk : 0 < seq k := seq_pos hseq k
  have hpos : 0 < seq k + t := add_pos hsk ht
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hpos]
  calc t * seq k * (seq k + t)
      ≤ t * (seq k + t) * (seq k + t) := by gcongr; linarith
    _ = t * (seq k + t) ^ 2 := by ring

private lemma phi_tendsto_top {seq : ℕ → ℝ} (hseq : ∀ k, (2 : ℝ) ^ k ≤ seq k) :
    ∀ M : ℝ, ∃ T : ℝ, ∀ t : ℝ, T ≤ t → M ≤ phi seq t := by
  intro M
  set N : ℕ := Nat.ceil (max 0 (2 * M))
  set S : ℝ := ∑ k ∈ Finset.range N, seq k
  refine ⟨max 1 S, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htS : S ≤ t := le_trans (le_max_right _ _) ht
  have hsum_le : ∑ k ∈ Finset.range N, gTerm seq k t ≤ phi seq t :=
    (summable_gTerm hseq ht0).sum_le_tsum (Finset.range N) (fun k _ => gTerm_nonneg hseq k ht0)
  have hhalf : ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ≤ ∑ k ∈ Finset.range N, gTerm seq k t := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hsk_le : seq k ≤ t := le_trans
      (Finset.single_le_sum (fun j _ => le_of_lt (seq_pos hseq j)) hk) htS
    unfold gTerm
    have hpos : 0 < seq k + t := add_pos (seq_pos hseq k) ht0
    rw [div_le_div_iff₀ (by norm_num) hpos]
    linarith
  have hN : M ≤ (N : ℝ) * ((1 : ℝ) / 2) := by
    have hceil : max 0 (2 * M) ≤ (N : ℝ) := Nat.le_ceil _
    have h2M : 2 * M ≤ (N : ℝ) := le_trans (le_max_right _ _) hceil
    linarith
  calc M ≤ (N : ℝ) * ((1 : ℝ) / 2) := hN
    _ = ∑ _k ∈ Finset.range N, ((1 : ℝ) / 2) := by simp
    _ ≤ ∑ k ∈ Finset.range N, gTerm seq k t := hhalf
    _ ≤ phi seq t := hsum_le

end ConcaveSeries

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_137610.main := by
  intro a b _hab ⟨V, hV_diff, ⟨c, hc, hLV⟩, hV_inf⟩
  -- Step 1: Shift V upward by K ≥ 1 so that U(x) = V(x) + K ≥ 1 for all x.
  obtain ⟨R₀, hR₀⟩ := hV_inf 0
  set R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hIcc_ne : (Set.Icc (-R) R).Nonempty := ⟨0, by simp [hR_nonneg]⟩
  obtain ⟨x_min, _, hx_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hV_diff.continuous.continuousOn
  set K : ℝ := max 1 (1 - V x_min)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_nonneg : 0 ≤ K := le_trans zero_le_one hK_ge1
  let U : ℝ → ℝ := fun x => V x + K
  have hU_diff : ContDiff ℝ 2 U := hV_diff.add contDiff_const
  have hU_ge1 : ∀ x : ℝ, 1 ≤ U x := by
    intro x
    show 1 ≤ V x + K
    by_cases hx : |x| ≤ R
    · have hmem : x ∈ Set.Icc (-R) R := abs_le.mp hx
      have hle : V x_min ≤ V x := hx_min hmem
      have hK2 : 1 - V x_min ≤ K := le_max_right _ _
      linarith
    · push Not at hx
      have hR0x : R₀ < |x| := lt_of_le_of_lt (le_max_left _ _) hx
      have hV0 : 0 ≤ V x := hR₀ x hR0x
      linarith
  have hU_pos : ∀ x : ℝ, 0 < U x := fun x => lt_of_lt_of_le zero_lt_one (hU_ge1 x)
  have hU_deriv : deriv U = deriv V := by
    ext x
    exact deriv_add_const K
  have hLU : ∀ x : ℝ, a x * deriv U x + b x ^ 2 / 2 * deriv (deriv U) x ≤ c * U x := by
    intro x
    rw [hU_deriv]
    have h1 := hLV x
    change a x * deriv V x + b x ^ 2 / 2 * deriv (deriv V) x ≤ c * (V x + K)
    nlinarith
  have hU_inf : ∀ M : ℝ, ∃ R : ℝ, ∀ x : ℝ, R < |x| → M ≤ U x := by
    intro M
    obtain ⟨RM, hRM⟩ := hV_inf M
    exact ⟨RM, fun x hx => le_trans (hRM x hx) (by show V x ≤ V x + K; linarith)⟩
  -- Step 2: Choose an upper bound Mseq k for U on [-k, k], and set seq k = 2^k * Mseq k.
  have hM_exists : ∀ k : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, |x| ≤ (k : ℝ) → U x ≤ M := by
    intro k
    have hk_ne : (Set.Icc (-(k : ℝ)) (k : ℝ)).Nonempty := ⟨0, by simp⟩
    obtain ⟨x_max, _, hx_max⟩ :=
      isCompact_Icc.exists_isMaxOn hk_ne hU_diff.continuous.continuousOn
    refine ⟨U x_max, hU_ge1 x_max, fun x hx => hx_max (abs_le.mp hx)⟩
  choose Mseq hMseq_ge1 hMseq_bound using hM_exists
  let seq : ℕ → ℝ := fun k => (2 : ℝ) ^ k * Mseq k
  have hseq : ∀ k : ℕ, (2 : ℝ) ^ k ≤ seq k := by
    intro k
    show (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * Mseq k
    have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith [hMseq_ge1 k]
  -- Step 3: Define W = phi seq ∘ U and verify IsLyapunov + linear/polynomial growth.
  let W : ℝ → ℝ := fun x => OMA.phi seq (U x)
  refine ⟨W, ⟨?_, ?_, ?_⟩, 1, 3, ?_⟩
  · -- ContDiff ℝ 2 W
    have hcomp : ContDiffOn ℝ 2 (OMA.phi seq ∘ U) Set.univ :=
      (OMA.contDiffOn_two_phi hseq).comp hU_diff.contDiffOn (fun x _ => hU_pos x)
    exact contDiffOn_univ.mp hcomp
  · -- ∃ c > 0, L W ≤ c W
    refine ⟨c, hc, fun x => ?_⟩
    have hU_d1 : Differentiable ℝ U := hU_diff.differentiable (by norm_num)
    have hU_d2 : Differentiable ℝ (deriv U) := hU_diff.differentiable_deriv_two
    have hW_hasDeriv : ∀ y : ℝ, HasDerivAt W (OMA.phi1 seq (U y) * deriv U y) y := fun y =>
      (OMA.hasDerivAt_phi hseq (hU_pos y)).comp y (hU_d1 y).hasDerivAt
    have hW_deriv_fn : deriv W = fun y => OMA.phi1 seq (U y) * deriv U y := by
      ext y
      exact (hW_hasDeriv y).deriv
    have hW_deriv_x : deriv W x = OMA.phi1 seq (U x) * deriv U x := by
      rw [hW_deriv_fn]
    have hW_deriv2_x :
        deriv (deriv W) x =
          OMA.phi2 seq (U x) * (deriv U x) ^ 2 + OMA.phi1 seq (U x) * deriv (deriv U) x := by
      rw [hW_deriv_fn]
      have h1 : HasDerivAt (fun y => OMA.phi1 seq (U y)) (OMA.phi2 seq (U x) * deriv U x) x :=
        (OMA.hasDerivAt_phi1 hseq (hU_pos x)).comp x (hU_d1 x).hasDerivAt
      have h2 : HasDerivAt (deriv U) (deriv (deriv U) x) x := (hU_d2 x).hasDerivAt
      have hmul :
          deriv (fun y => OMA.phi1 seq (U y) * deriv U y) x =
            OMA.phi2 seq (U x) * deriv U x * deriv U x +
              OMA.phi1 seq (U x) * deriv (deriv U) x :=
        (h1.mul h2).deriv
      rw [hmul]
      ring
    rw [hW_deriv_x, hW_deriv2_x]
    have hphi1_nn : 0 ≤ OMA.phi1 seq (U x) := OMA.phi1_nonneg hseq (hU_pos x)
    have hphi2_np : OMA.phi2 seq (U x) ≤ 0 := OMA.phi2_nonpos hseq (hU_pos x)
    have hmul_le : U x * OMA.phi1 seq (U x) ≤ OMA.phi seq (U x) :=
      OMA.mul_phi1_le_phi hseq (hU_pos x)
    have hb2_nn : 0 ≤ b x ^ 2 / 2 := by positivity
    have hdu2_nn : 0 ≤ (deriv U x) ^ 2 := sq_nonneg _
    have hterm2 : b x ^ 2 / 2 * (OMA.phi2 seq (U x) * (deriv U x) ^ 2) ≤ 0 := by
      have h0 : OMA.phi2 seq (U x) * (deriv U x) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hphi2_np hdu2_nn
      exact mul_nonpos_of_nonneg_of_nonpos hb2_nn h0
    have hterm1 :
        OMA.phi1 seq (U x) * (a x * deriv U x + b x ^ 2 / 2 * deriv (deriv U) x) ≤
          OMA.phi1 seq (U x) * (c * U x) :=
      mul_le_mul_of_nonneg_left (hLU x) hphi1_nn
    have hfinal : OMA.phi1 seq (U x) * (c * U x) ≤ c * OMA.phi seq (U x) := by
      nlinarith
    have hsplit :
        a x * (OMA.phi1 seq (U x) * deriv U x) +
            b x ^ 2 / 2 *
              (OMA.phi2 seq (U x) * (deriv U x) ^ 2 + OMA.phi1 seq (U x) * deriv (deriv U) x) =
          OMA.phi1 seq (U x) * (a x * deriv U x + b x ^ 2 / 2 * deriv (deriv U) x) +
            b x ^ 2 / 2 * (OMA.phi2 seq (U x) * (deriv U x) ^ 2) := by ring
    rw [hsplit]
    show OMA.phi1 seq (U x) * (a x * deriv U x + b x ^ 2 / 2 * deriv (deriv U) x) +
        b x ^ 2 / 2 * (OMA.phi2 seq (U x) * (deriv U x) ^ 2) ≤ c * OMA.phi seq (U x)
    linarith
  · -- ∀ M, ∃ R, ∀ x, R < |x| → M ≤ W x
    intro M
    obtain ⟨T, hT⟩ := OMA.phi_tendsto_top hseq M
    obtain ⟨RT, hRT⟩ := hU_inf T
    exact ⟨RT, fun x hx => hT (U x) (hRT x hx)⟩
  · -- ∀ x, |W x| ≤ 3 * (1 + |x|) ^ 1
    intro x
    have hW_nn : 0 ≤ W x := OMA.phi_nonneg hseq (hU_pos x)
    rw [abs_of_nonneg hW_nn, pow_one]
    set m : ℕ := Nat.ceil |x|
    have hm_ge : |x| ≤ (m : ℝ) := Nat.le_ceil |x|
    have hm_lt : (m : ℝ) < |x| + 1 := Nat.ceil_lt_add_one (abs_nonneg x)
    have hsum : Summable (fun k => OMA.gTerm seq k (U x)) :=
      OMA.summable_gTerm hseq (hU_pos x)
    have hsplit :
        OMA.phi seq (U x) =
          (∑ k ∈ Finset.range m, OMA.gTerm seq k (U x)) +
            ∑' k : ℕ, OMA.gTerm seq (k + m) (U x) :=
      (hsum.sum_add_tsum_nat_add m).symm
    have hhead : ∑ k ∈ Finset.range m, OMA.gTerm seq k (U x) ≤ (m : ℝ) := by
      calc ∑ k ∈ Finset.range m, OMA.gTerm seq k (U x)
          ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            unfold OMA.gTerm
            have hsk : 0 < seq k := OMA.seq_pos hseq k
            have hpos : 0 < seq k + U x := add_pos hsk (hU_pos x)
            rw [div_le_one hpos]
            linarith
        _ = (m : ℝ) := by simp
    have htail_le : ∀ k : ℕ, OMA.gTerm seq (k + m) (U x) ≤ ((1 : ℝ) / 2) ^ k := by
      intro k
      unfold OMA.gTerm
      have hx_le : |x| ≤ ((k + m : ℕ) : ℝ) := by
        push_cast
        linarith
      have hU_le : U x ≤ Mseq (k + m) := hMseq_bound (k + m) x hx_le
      have hM_pos : 0 < Mseq (k + m) := lt_of_lt_of_le zero_lt_one (hMseq_ge1 (k + m))
      have hseq_pos : 0 < seq (k + m) := OMA.seq_pos hseq (k + m)
      have hpos : 0 < seq (k + m) + U x := add_pos hseq_pos (hU_pos x)
      have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + m) := by
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k m)
      calc U x / (seq (k + m) + U x)
          ≤ U x / seq (k + m) :=
            div_le_div_of_nonneg_left (le_of_lt (hU_pos x)) hseq_pos (by linarith [hU_pos x])
        _ ≤ Mseq (k + m) / ((2 : ℝ) ^ (k + m) * Mseq (k + m)) :=
            div_le_div_of_nonneg_right hU_le (le_of_lt hseq_pos)
        _ = 1 / (2 : ℝ) ^ (k + m) := by field_simp [ne_of_gt hM_pos]
        _ ≤ 1 / (2 : ℝ) ^ k := div_le_div_of_nonneg_left zero_le_one (by positivity) h2k_le
        _ = ((1 : ℝ) / 2) ^ k := by simp [one_div, inv_pow]
    have htail_sum : Summable (fun k => OMA.gTerm seq (k + m) (U x)) :=
      (summable_nat_add_iff m).mpr hsum
    have htail : (∑' k : ℕ, OMA.gTerm seq (k + m) (U x)) ≤ 2 := by
      calc (∑' k : ℕ, OMA.gTerm seq (k + m) (U x))
          ≤ ∑' k : ℕ, ((1 : ℝ) / 2) ^ k :=
            htail_sum.tsum_le_tsum htail_le summable_geometric_two
        _ = 2 := tsum_geometric_two
    show OMA.phi seq (U x) ≤ 3 * (1 + |x|)
    linarith [abs_nonneg x]
