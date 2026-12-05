import OMAStatements.S_arxiv_2506_20239
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem OMA.aux_sup {A B : Set ℝ} {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hA : A.Nonempty)
    (hAB : ∀ x ∈ A, ∃ y ∈ B, x ≤ c * y) (hBA : ∀ y ∈ B, ∃ x ∈ A, y ≤ c' * x) :
    sSup A ≤ c * sSup B := by
  by_cases hb : BddAbove B
  · refine csSup_le hA (fun x hx => ?_)
    obtain ⟨y, hy, hxy⟩ := hAB x hx
    exact hxy.trans (mul_le_mul_of_nonneg_left (le_csSup hb hy) hc)
  · have ha : ¬ BddAbove A := by
      rintro ⟨M, hM⟩
      refine hb ⟨c' * M, fun y hy => ?_⟩
      obtain ⟨x, hx, hyx⟩ := hBA y hy
      exact hyx.trans (mul_le_mul_of_nonneg_left (hM hx) hc')
    rw [Real.sSup_of_not_bddAbove ha, Real.sSup_of_not_bddAbove hb, mul_zero]

theorem OMA.aux_inf {A B : Set ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : A.Nonempty)
    (hB : ∀ y ∈ B, 0 ≤ y) (h : ∀ x ∈ A, ∃ y ∈ B, c * y ≤ x) :
    c * sInf B ≤ sInf A := by
  refine le_csInf hA (fun x hx => ?_)
  obtain ⟨y, hy, hyx⟩ := h x hx
  exact (mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun z hz => hB z hz⟩ hy) hc).trans hyx

theorem OMA.aux_arith {h1 h2 a b : ℝ} (hp : 0 < h1) (hp2 : 0 < h2) (k : a ≤ h2 / h1 * b) :
    h1 / h2 * a ≤ b := by
  have k2 := mul_le_mul_of_nonneg_left k (div_nonneg hp.le hp2.le)
  calc h1 / h2 * a ≤ h1 / h2 * (h2 / h1 * b) := k2
    _ = b := by field_simp

theorem OMA.aux_scores {α : Type*} [MeasurableSpace α] (μ : Measure α) (tests : Set (Set α))
    (f : α → ℝ) {h1 h2 : ℝ} (hp : 0 < h1) (h12 : h1 ≤ h2) :
    (∀ x ∈ OMA.S_arxiv_2506_20239.scores μ tests f h2,
      ∃ y ∈ OMA.S_arxiv_2506_20239.scores μ tests f h1, x ≤ 1 * y) ∧
    (∀ y ∈ OMA.S_arxiv_2506_20239.scores μ tests f h1,
      ∃ x ∈ OMA.S_arxiv_2506_20239.scores μ tests f h2, y ≤ (h2 / h1) * x) := by
  have hp2 : 0 < h2 := hp.trans_le h12
  constructor
  · intro x hx
    simp only [OMA.S_arxiv_2506_20239.scores, Set.mem_insert_iff, Set.mem_setOf_eq] at hx ⊢
    rcases hx with rfl | ⟨C, hC, hfin, rfl⟩
    · exact ⟨0, Or.inl rfl, by simp⟩
    · refine ⟨_, Or.inr ⟨C, hC, hfin, rfl⟩, ?_⟩
      rw [one_mul]
      have hw : 0 ≤ μ.real C := measureReal_nonneg
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith)
  · intro y hy
    simp only [OMA.S_arxiv_2506_20239.scores, Set.mem_insert_iff, Set.mem_setOf_eq] at hy ⊢
    rcases hy with rfl | ⟨C, hC, hfin, rfl⟩
    · exact ⟨0, Or.inl rfl, by simp⟩
    · refine ⟨_, Or.inr ⟨C, hC, hfin, rfl⟩, ?_⟩
      have hw : 0 ≤ μ.real C := measureReal_nonneg
      have hn : 0 ≤ ‖∫ x in C, f x ∂μ‖ := norm_nonneg _
      rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos hp (by linarith))]
      nlinarith [mul_nonneg hn (mul_nonneg (sub_nonneg.2 h12) hw)]

theorem OMA.aux_S_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (tests : Set (Set α))
    (f : α → ℝ) {h : ℝ} (hp : 0 < h) :
    0 ≤ sSup (OMA.S_arxiv_2506_20239.scores μ tests f h) := by
  apply Real.sSup_nonneg
  intro x hx
  simp only [OMA.S_arxiv_2506_20239.scores, Set.mem_insert_iff, Set.mem_setOf_eq] at hx
  rcases hx with rfl | ⟨C, hC, hfin, rfl⟩
  · exact le_rfl
  · have hw : 0 ≤ μ.real C := measureReal_nonneg
    exact div_nonneg (norm_nonneg _) (by linarith)

theorem OMA.aux_S {α : Type*} [MeasurableSpace α] (μ : Measure α) (tests : Set (Set α))
    (f : α → ℝ) {h1 h2 : ℝ} (hp : 0 < h1) (h12 : h1 ≤ h2) :
    sSup (OMA.S_arxiv_2506_20239.scores μ tests f h2) ≤
      sSup (OMA.S_arxiv_2506_20239.scores μ tests f h1) ∧
    sSup (OMA.S_arxiv_2506_20239.scores μ tests f h1) ≤
      (h2 / h1) * sSup (OMA.S_arxiv_2506_20239.scores μ tests f h2) := by
  obtain ⟨k1, k2⟩ := OMA.aux_scores μ tests f hp h12
  have hpos : 0 ≤ h2 / h1 := div_nonneg (hp.trans_le h12).le hp.le
  constructor
  · have k3 := OMA.aux_sup (A := OMA.S_arxiv_2506_20239.scores μ tests f h2)
      (B := OMA.S_arxiv_2506_20239.scores μ tests f h1) (c := 1) (c' := h2 / h1)
      zero_le_one hpos ⟨0, Set.mem_insert _ _⟩ k1 k2
    rw [one_mul] at k3
    exact k3
  · exact OMA.aux_sup (c := h2 / h1) (c' := 1) hpos zero_le_one ⟨0, Set.mem_insert _ _⟩ k2 k1

theorem OMA.aux_ratio_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (OMA.S_arxiv_2506_20239.ModelFunction μ)) {h : ℝ}
    (hp : 0 < h) : ∀ x ∈ OMA.S_arxiv_2506_20239.ratios μ tests m h, 0 ≤ x := by
  intro x hx
  simp only [OMA.S_arxiv_2506_20239.ratios, Set.mem_insert_iff, Set.mem_setOf_eq] at hx
  rcases hx with rfl | ⟨p, hpm, q, hqm, hL, rfl⟩
  · exact zero_le_one
  · exact div_nonneg (OMA.aux_S_nonneg μ tests _ hp) hL.le

theorem OMA.aux_kappa {α : Type*} [MeasurableSpace α] (μ : Measure α) (tests : Set (Set α))
    (m : Set (OMA.S_arxiv_2506_20239.ModelFunction μ)) {h1 h2 : ℝ} (hp : 0 < h1)
    (h12 : h1 ≤ h2) :
    OMA.S_arxiv_2506_20239.kappa μ tests m h2 ≤ OMA.S_arxiv_2506_20239.kappa μ tests m h1 ∧
    (h1 / h2) * OMA.S_arxiv_2506_20239.kappa μ tests m h1 ≤
      OMA.S_arxiv_2506_20239.kappa μ tests m h2 := by
  have hp2 : 0 < h2 := hp.trans_le h12
  have c1 : ∀ x ∈ OMA.S_arxiv_2506_20239.ratios μ tests m h1,
      ∃ y ∈ OMA.S_arxiv_2506_20239.ratios μ tests m h2, 1 * y ≤ x := by
    intro x hx
    simp only [OMA.S_arxiv_2506_20239.ratios, Set.mem_insert_iff, Set.mem_setOf_eq] at hx ⊢
    rcases hx with rfl | ⟨p, hpm, q, hqm, hL, rfl⟩
    · exact ⟨1, Or.inl rfl, by simp⟩
    · refine ⟨_, Or.inr ⟨p, hpm, q, hqm, hL, rfl⟩, ?_⟩
      rw [one_mul]
      exact div_le_div_of_nonneg_right (OMA.aux_S μ tests _ hp h12).1 hL.le
  have c2 : ∀ x ∈ OMA.S_arxiv_2506_20239.ratios μ tests m h2,
      ∃ y ∈ OMA.S_arxiv_2506_20239.ratios μ tests m h1, (h1 / h2) * y ≤ x := by
    intro x hx
    simp only [OMA.S_arxiv_2506_20239.ratios, Set.mem_insert_iff, Set.mem_setOf_eq] at hx ⊢
    rcases hx with rfl | ⟨p, hpm, q, hqm, hL, rfl⟩
    · exact ⟨1, Or.inl rfl, by rw [mul_one]; exact (div_le_one hp2).2 h12⟩
    · refine ⟨_, Or.inr ⟨p, hpm, q, hqm, hL, rfl⟩, ?_⟩
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (OMA.aux_arith hp hp2 (OMA.aux_S μ tests _ hp h12).2) hL.le
  constructor
  · have k := OMA.aux_inf (A := OMA.S_arxiv_2506_20239.ratios μ tests m h1)
      (B := OMA.S_arxiv_2506_20239.ratios μ tests m h2) (c := 1) zero_le_one
      ⟨1, Set.mem_insert _ _⟩ (OMA.aux_ratio_nonneg μ tests m hp2) c1
    rw [one_mul] at k
    exact k
  · exact OMA.aux_inf (div_nonneg hp.le hp2.le) ⟨1, Set.mem_insert _ _⟩
      (OMA.aux_ratio_nonneg μ tests m hp) c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m hmeas κ
  have hanti : ∀ h1 h2 : ℝ, 0 < h1 → h1 ≤ h2 → κ h2 ≤ κ h1 :=
    fun h1 h2 hp h12 => (OMA.aux_kappa μ tests m hp h12).1
  have hlow : ∀ h1 h2 : ℝ, 0 < h1 → h1 ≤ h2 → h1 / h2 * κ h1 ≤ κ h2 :=
    fun h1 h2 hp h12 => (OMA.aux_kappa μ tests m hp h12).2
  have hle1 : ∀ h : ℝ, 0 < h → κ h ≤ 1 := fun h hp =>
    csInf_le ⟨0, fun y hy => OMA.aux_ratio_nonneg μ tests m hp y hy⟩ (Set.mem_insert _ _)
  have base : ∀ h1 h2 : ℝ, 0 < h1 → h1 ≤ h2 → |κ h1 - κ h2| ≤ |1 - h1 / h2| * κ h1 := by
    intro h1 h2 hp h12
    have a1 := hanti h1 h2 hp h12
    have a2 := hlow h1 h2 hp h12
    have a3 : h1 / h2 ≤ 1 := (div_le_one (hp.trans_le h12)).2 h12
    rw [abs_of_nonneg (sub_nonneg.2 a1), abs_of_nonneg (sub_nonneg.2 a3)]
    have e : (1 - h1 / h2) * κ h1 = κ h1 - h1 / h2 * κ h1 := by ring
    rw [e]
    linarith
  have hLip : ∀ h₁ > 0, ∀ h₂ > 0,
      |κ h₁ - κ h₂| ≤ |1 - min h₁ h₂ / max h₁ h₂| * κ (min h₁ h₂) := by
    intro h1 hp1 h2 hp2
    rcases le_total h1 h2 with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12]
      exact base h1 h2 hp1 h12
    · rw [min_eq_right h21, max_eq_left h21, abs_sub_comm]
      exact base h2 h1 hp2 h21
  refine ⟨fun a ha b hb hab => hanti a b ha hab, ?_, ?_, hLip⟩
  · intro h0 hp0 hk h hp
    rcases le_total h h0 with hle | hle
    · exact hk.trans_le (hanti h h0 hp hle)
    · exact (mul_pos (div_pos hp0 hp) hk).trans_le (hlow h0 h hp0 hle)
  · intro h0 hp0
    have hp0' : (0 : ℝ) < h0 := hp0
    have bound : ∀ h : ℝ, 0 < h → |κ h - κ h0| ≤ |1 - min h h0 / max h h0| := by
      intro h hp
      have k1 := hLip h hp h0 hp0'
      have k2 := hle1 (min h h0) (lt_min hp hp0')
      calc |κ h - κ h0| ≤ |1 - min h h0 / max h h0| * κ (min h h0) := k1
        _ ≤ |1 - min h h0 / max h h0| * 1 := mul_le_mul_of_nonneg_left k2 (abs_nonneg _)
        _ = |1 - min h h0 / max h h0| := mul_one _
    have hg : ContinuousAt (fun h : ℝ => |1 - min h h0 / max h h0|) h0 := by
      have c1 : ContinuousAt (fun h : ℝ => min h h0 / max h h0) h0 :=
        ContinuousAt.div (continuous_id.min continuous_const).continuousAt
          (continuous_id.max continuous_const).continuousAt (by simp [hp0'.ne'])
      exact (continuousAt_const.sub c1).abs
    have hg0 : Tendsto (fun h : ℝ => |1 - min h h0 / max h h0|) (𝓝[Ioi 0] h0) (𝓝 0) := by
      have t := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [hp0'.ne'] using t
    show Tendsto κ (𝓝[Ioi 0] h0) (𝓝 (κ h0))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg0
    filter_upwards [self_mem_nhdsWithin] with h hp
    rw [Real.norm_eq_abs]
    exact bound h hp
