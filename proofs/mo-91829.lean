import OMAStatements.S_mo_91829
import Mathlib

open MeasureTheory Set Filter Topology

namespace MO91829

noncomputable def F (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (volume (Icc a b ∩ f ⁻¹' Iic y)).toReal

def S (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {y | sInf (f '' Icc a b) ≤ y ∧ x - a ≤ F a b f y}

noncomputable def g (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := sInf (S a b f x)

variable {a b : ℝ} {f : ℝ → ℝ}

lemma meas_A (hf : ContinuousOn f (Icc a b)) (y : ℝ) :
    MeasurableSet (Icc a b ∩ f ⁻¹' Iic y) :=
  (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet

lemma A_ne_top (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : volume (Icc a b ∩ f ⁻¹' Iic y) ≠ ⊤ :=
  ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne

lemma F_mono : Monotone (F a b f) := by
  intro y1 y2 h
  exact ENNReal.toReal_mono (A_ne_top a b f y2)
    (measure_mono (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.2 h))))

lemma F_nonneg (y : ℝ) : 0 ≤ F a b f y := ENNReal.toReal_nonneg

lemma F_le (hab : a ≤ b) (y : ℝ) : F a b f y ≤ b - a := by
  have h : volume (Icc a b ∩ f ⁻¹' Iic y) ≤ ENNReal.ofReal (b - a) := by
    rw [← Real.volume_Icc]; exact measure_mono inter_subset_left
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h

lemma F_top (hab : a ≤ b) {y : ℝ} (hy : ∀ x ∈ Icc a b, f x ≤ y) : F a b f y = b - a := by
  have h : Icc a b ∩ f ⁻¹' Iic y = Icc a b := inter_eq_left.2 (fun x hx => hy x hx)
  rw [F, h, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

lemma F_rightCont (hf : ContinuousOn f (Icc a b)) (y c : ℝ)
    (h : ∀ n : ℕ, c ≤ F a b f (y + 1 / ((n : ℝ) + 1))) : c ≤ F a b f y := by
  have hanti : Antitone (fun n : ℕ => Icc a b ∩ f ⁻¹' Iic (y + 1 / ((n : ℝ) + 1))) := by
    intro n k hnk
    refine inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.2 ?_))
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
      linarith
    linarith
  have hInter : (⋂ n : ℕ, Icc a b ∩ f ⁻¹' Iic (y + 1 / ((n : ℝ) + 1)))
      = Icc a b ∩ f ⁻¹' Iic y := by
    ext x
    simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · intro hx
      refine ⟨(hx 0).1, ?_⟩
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (hx n).2.trans (by linarith)
    · intro hx n
      have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨hx.1, hx.2.trans (by linarith)⟩
  have ht := tendsto_measure_iInter_atTop (μ := volume)
    (fun n : ℕ => (meas_A hf (y + 1 / ((n : ℝ) + 1))).nullMeasurableSet) hanti
    ⟨0, A_ne_top a b f _⟩
  rw [hInter] at ht
  have ht' : Tendsto (fun n : ℕ => F a b f (y + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (F a b f y)) :=
    (ENNReal.tendsto_toReal (A_ne_top a b f y)).comp ht
  exact ge_of_tendsto' ht' h

lemma F_lt (hab : a < b) (hf : ContinuousOn f (Icc a b)) {x0 y : ℝ} (hx0 : x0 ∈ Icc a b)
    (hy : y < f x0) : F a b f y < b - a := by
  by_contra hcon
  replace hcon : b - a ≤ F a b f y := not_lt.1 hcon
  have hA : volume (Icc a b \ (Icc a b ∩ f ⁻¹' Iic y)) = 0 := by
    rw [measure_sdiff inter_subset_left (meas_A hf y).nullMeasurableSet (A_ne_top a b f y)]
    apply tsub_eq_zero_of_le
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_le_iff_le_toReal (A_ne_top a b f y)).2 hcon
  have hae : (fun x => min (f x) y) =ᵐ[volume.restrict (Icc a b)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null ?_ hA
    intro x hx
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    exact ⟨hx.1, fun hxA => hx.2 (min_eq_left hxA.2)⟩
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae (ContinuousOn.inf hf continuousOn_const) hf
  have h1 : min (f x0) y = f x0 := heq hx0
  have h2 : f x0 ≤ y := by rw [← h1]; exact min_le_right _ _
  linarith

lemma img_facts (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    (∀ x ∈ Icc a b, sInf (f '' Icc a b) ≤ f x) ∧ (∀ x ∈ Icc a b, f x ≤ sSup (f '' Icc a b)) ∧
      ∃ x0 ∈ Icc a b, f x0 = sSup (f '' Icc a b) := by
  have hcomp : IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn hf
  have hne : (f '' Icc a b).Nonempty := (nonempty_Icc.2 hab).image f
  exact ⟨fun x hx => csInf_le hcomp.bddBelow (mem_image_of_mem f hx),
    fun x hx => le_csSup hcomp.bddAbove (mem_image_of_mem f hx), hcomp.sSup_mem hne⟩

lemma S_bdd (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : BddBelow (S a b f x) :=
  ⟨sInf (f '' Icc a b), fun _ hy => hy.1⟩

end MO91829

open MO91829

theorem OMA.solution : type_of% @OMA.S_mo_91829.main := by
  intro a b hab f hf _
  obtain ⟨hmle, hleM, x0, hx0, hfx0⟩ := img_facts hab.le hf
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hmM : sInf (f '' Icc a b) ≤ sSup (f '' Icc a b) := (hmle a haI).trans (hleM a haI)
  have hFM : F a b f (sSup (f '' Icc a b)) = b - a := F_top hab.le hleM
  have hMmem : ∀ x ∈ Icc a b, sSup (f '' Icc a b) ∈ S a b f x :=
    fun x hx => ⟨hmM, by rw [hFM]; linarith [hx.2]⟩
  have hgle : ∀ x y, sInf (f '' Icc a b) ≤ y → x - a ≤ F a b f y → g a b f x ≤ y :=
    fun x y h1 h2 => csInf_le (S_bdd a b f x) ⟨h1, h2⟩
  have hmleg : ∀ x ∈ Icc a b, sInf (f '' Icc a b) ≤ g a b f x :=
    fun x hx => le_csInf ⟨_, hMmem x hx⟩ (fun y hy => hy.1)
  have hgmem : ∀ x ∈ Icc a b, x - a ≤ F a b f (g a b f x) := by
    intro x hx
    apply F_rightCont hf
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt ⟨_, hMmem x hx⟩
      (show sInf (S a b f x) < g a b f x + 1 / ((n : ℝ) + 1) by
        change sInf (S a b f x) < sInf (S a b f x) + 1 / ((n : ℝ) + 1)
        linarith)
    exact hy.2.trans (F_mono hylt.le)
  have hmono : MonotoneOn (g a b f) (Icc a b) := by
    intro x1 _ x2 hx2 h12
    exact csInf_le_csInf (S_bdd a b f x1) ⟨_, hMmem x2 hx2⟩
      (fun y hy => ⟨hy.1, by linarith [hy.2]⟩)
  have hga : g a b f a = sInf (f '' Icc a b) :=
    le_antisymm (hgle a _ le_rfl (by simpa using F_nonneg _)) (hmleg a haI)
  have hgb : g a b f b = sSup (f '' Icc a b) := by
    apply le_antisymm (csInf_le (S_bdd a b f b) (hMmem b hbI))
    apply le_csInf ⟨_, hMmem b hbI⟩
    intro y hy
    by_contra hlt
    replace hlt : y < sSup (f '' Icc a b) := not_le.1 hlt
    have := F_lt hab hf hx0 (hfx0 ▸ hlt)
    linarith [hy.2]
  have hpre : ∀ y, volume (g a b f ⁻¹' Iic y ∩ Icc a b) = volume (f ⁻¹' Iic y ∩ Icc a b) := by
    intro y
    rcases lt_or_ge y (sInf (f '' Icc a b)) with hy | hy
    · have h1 : g a b f ⁻¹' Iic y ∩ Icc a b = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
        intro hx hxI
        linarith [hmleg x hxI]
      have h2 : f ⁻¹' Iic y ∩ Icc a b = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
        intro hx hxI
        linarith [hmle x hxI]
      rw [h1, h2]
    · have h1 : g a b f ⁻¹' Iic y ∩ Icc a b = Icc a (a + F a b f y) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨hgx, hxI⟩
          have h3 := hgmem x hxI
          have h4 := F_mono (a := a) (b := b) (f := f) hgx
          exact ⟨hxI.1, by linarith⟩
        · rintro ⟨hax, hxF⟩
          have hxI : x ∈ Icc a b := ⟨hax, by linarith [F_le hab.le (f := f) y]⟩
          exact ⟨hgle x y hy (by linarith), hxI⟩
      rw [h1, Real.volume_Icc, inter_comm, add_sub_cancel_left, F,
        ENNReal.ofReal_toReal (A_ne_top a b f y)]
  have hgm : AEMeasurable (g a b f) (volume.restrict (Icc a b)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmono
  have hfm : AEMeasurable f (volume.restrict (Icc a b)) := hf.aemeasurable measurableSet_Icc
  have hmap : (volume.restrict (Icc a b)).map (g a b f) = (volume.restrict (Icc a b)).map f := by
    apply Measure.ext_of_Iic
    intro y
    rw [Measure.map_apply_of_aemeasurable hgm measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hfm measurableSet_Iic,
      Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc]
    exact hpre y
  refine ⟨g a b f, hmono, hga, hgb, fun s t => ?_⟩
  have key : ∀ φ : ℝ → ℝ, AEMeasurable φ (volume.restrict (Icc a b)) →
      ∫ x in Icc a b, {x | s ≤ φ x ∧ φ x ≤ t}.indicator φ x =
        ∫ y, (Icc s t).indicator id y ∂((volume.restrict (Icc a b)).map φ) := by
    intro φ hφ
    rw [integral_map hφ (measurable_id.indicator measurableSet_Icc).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [indicator_apply]
  rw [key _ hgm, key _ hfm, hmap]
