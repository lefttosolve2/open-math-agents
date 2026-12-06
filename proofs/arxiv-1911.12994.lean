import OMAStatements.S_arxiv_1911_12994

/-!
# Proof of arxiv-1911.12994

Proves Corollary 3.2 in Section 3.2 of Beschastnyi, Boscain, and Sigalotti:
given continuous `J : M × ℝ≥0 → ℝ` with `J (x, 0) = 1`, the first zero time
`firstZero J x` is strictly positive everywhere, lower semicontinuous on `M`, and
uniformly bounded below by a positive `ε : ℝ≥0` on every compact subset `K ⊆ M`.
-/

namespace OMA.P_arxiv_1911_12994

open Filter Topology
open scoped NNReal ENNReal

private lemma firstZero_pos {M : Type*} [TopologicalSpace M] (J : M × ℝ≥0 → ℝ)
    (hcont : Continuous J) (h0 : ∀ x, J (x, 0) = 1) (x : M) :
    0 < OMA.S_arxiv_1911_12994.firstZero J x := by
  have hcont_t : Continuous fun t : ℝ≥0 => J (x, t) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  have hopen_t : IsOpen {t : ℝ≥0 | J (x, t) ≠ 0} :=
    isOpen_ne_fun hcont_t continuous_const
  have hmem : {t : ℝ≥0 | J (x, t) ≠ 0} ∈ 𝓝 (0 : ℝ≥0) :=
    hopen_t.mem_nhds (by simp [h0 x])
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem
  let δ : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hδ_pos : 0 < δ := hr_pos
  have hle : (δ : ℝ≥0∞) ≤ OMA.S_arxiv_1911_12994.firstZero J x := by
    refine le_sInf ?_
    rintro s ⟨t, ht0, rfl⟩
    rw [ENNReal.coe_le_coe]
    by_contra hlt
    push Not at hlt
    have hdist : dist t 0 < r := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
      exact hlt
    exact hr_sub hdist ht0
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hδ_pos) hle

private lemma firstZero_lowerSemicontinuous {M : Type*} [TopologicalSpace M]
    (J : M × ℝ≥0 → ℝ) (hcont : Continuous J) (_h0 : ∀ x, J (x, 0) = 1) :
    LowerSemicontinuous (OMA.S_arxiv_1911_12994.firstZero J) := by
  intro x a ha
  lift a to ℝ≥0 using ha.ne_top
  have hx_le : ∀ t : ℝ≥0, t ≤ a → J (x, t) ≠ 0 := by
    intro t hta ht0
    have hmem : (t : ℝ≥0∞) ∈ (fun s : ℝ≥0 => (s : ℝ≥0∞)) '' {s | J (x, s) = 0} :=
      ⟨t, ht0, rfl⟩
    have hle := sInf_le hmem
    have hlt : (t : ℝ≥0∞) < (t : ℝ≥0∞) :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hta) (ha.trans_le hle)
    exact lt_irrefl _ hlt
  have hcont_t : Continuous fun t : ℝ≥0 => J (x, t) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  have hmem_a : {t : ℝ≥0 | J (x, t) ≠ 0} ∈ 𝓝 a :=
    (isOpen_ne_fun hcont_t continuous_const).mem_nhds (hx_le a le_rfl)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem_a
  let b : ℝ≥0 := a + ⟨r / 2, by positivity⟩
  have hab : a < b := by
    change (a : ℝ) < (a : ℝ) + r / 2
    linarith
  have hx_leb : ∀ t : ℝ≥0, t ≤ b → J (x, t) ≠ 0 := by
    intro t htb
    rcases le_or_gt t a with hta | hat
    · exact hx_le t hta
    · refine hr_sub ?_
      rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
      have h1 : (a : ℝ) < (t : ℝ) := hat
      have h2 : (t : ℝ) ≤ (a : ℝ) + r / 2 := htb
      constructor <;> linarith
  have hopen : IsOpen {p : M × ℝ≥0 | J p ≠ 0} :=
    isOpen_ne_fun hcont continuous_const
  have hchoice : ∀ t : Set.Icc (0 : ℝ≥0) b,
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Set ℝ≥0, IsOpen V ∧ t.1 ∈ V ∧
        U ×ˢ V ⊆ {p : M × ℝ≥0 | J p ≠ 0} := by
    intro t
    have hpt : (x, t.1) ∈ {p : M × ℝ≥0 | J p ≠ 0} := hx_leb t.1 t.2.2
    obtain ⟨U, V, hU, hV, hxU, htV, hUV⟩ := isOpen_prod_iff.mp hopen x t.1 hpt
    exact ⟨U, hU, hxU, V, hV, htV, hUV⟩
  choose U hU_open hxU V hV_open htV hUV using hchoice
  have hcov : Set.Icc (0 : ℝ≥0) b ⊆ ⋃ t : Set.Icc (0 : ℝ≥0) b, V t := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htV ⟨t, ht⟩⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover V hV_open hcov
  let W : Set M := ⋂ t ∈ s, U t
  have hW_open : IsOpen W := isOpen_biInter_finset fun t _ => hU_open t
  have hxW : x ∈ W := Set.mem_iInter₂.mpr fun t _ => hxU t
  refine Filter.eventually_of_mem (hW_open.mem_nhds hxW) fun y hy => ?_
  have hy_leb : ∀ t : ℝ≥0, t ≤ b → J (y, t) ≠ 0 := by
    intro t htb
    have ht_cov : t ∈ ⋃ u ∈ s, V u := hs ⟨zero_le, htb⟩
    obtain ⟨u, hu, htV_u⟩ := Set.mem_iUnion₂.mp ht_cov
    have hyU_u : y ∈ U u := Set.mem_iInter₂.mp hy u hu
    exact hUV u ⟨hyU_u, htV_u⟩
  have hle_y : (b : ℝ≥0∞) ≤ OMA.S_arxiv_1911_12994.firstZero J y := by
    refine le_sInf ?_
    rintro z ⟨t, ht0, rfl⟩
    rw [ENNReal.coe_le_coe]
    by_contra hlt
    push Not at hlt
    exact hy_leb t hlt.le ht0
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hab) hle_y

end OMA.P_arxiv_1911_12994

open OMA.S_arxiv_1911_12994 OMA.P_arxiv_1911_12994
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hcont h0
  have hpos : ∀ x, 0 < firstZero J x := firstZero_pos J hcont h0
  have hlsc : LowerSemicontinuous (firstZero J) := firstZero_lowerSemicontinuous J hcont h0
  refine ⟨hpos, hlsc, ?_⟩
  intro K hK
  let f : ℕ → ℝ≥0 := fun n => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)
  let U : ℕ → Set M := fun n => {x : M | (f n : ℝ≥0∞) < firstZero J x}
  have hU_open : ∀ n, IsOpen (U n) := fun n =>
    isOpen_iff_mem_nhds.mpr fun x hx => hlsc x _ hx
  have hcov : K ⊆ ⋃ n : ℕ, U n := by
    intro x _
    have hx := hpos x
    rcases eq_or_lt_of_le (le_top : firstZero J x ≤ ⊤) with htop | hfin
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change (f 0 : ℝ≥0∞) < firstZero J x
      rw [htop]
      exact ENNReal.coe_lt_top
    · lift firstZero J x to ℝ≥0 using hfin.ne_top with r hr
      have hr_pos : (0 : ℝ) < r := ENNReal.coe_pos.mp hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change (f n : ℝ≥0∞) < firstZero J x
      rw [← hr, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      push_cast [f]
      exact hn
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hcov
  let N : ℕ := s.sup id
  let ε : ℝ≥0 := f N
  have hε_pos : 0 < ε := by dsimp only [ε, f]; positivity
  refine ⟨ε, hε_pos, fun x hxK => ?_⟩
  obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (hs hxK)
  have hxn' : (f n : ℝ≥0∞) < firstZero J x := hxn
  have hn_le : n ≤ N := Finset.le_sup (f := id) hn
  have hε_le : ε ≤ f n := by
    change (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1)
    have hn_le_r : (n : ℝ) ≤ N := Nat.cast_le.mpr hn_le
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact le_trans (ENNReal.coe_le_coe.mpr hε_le) hxn'.le
