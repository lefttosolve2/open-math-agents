import OMAStatements.S_arxiv_2103_15003
import Mathlib

open OMA.S_arxiv_2103_15003
open MeasureTheory

namespace OMA.P_arxiv_2103_15003

open Classical in
lemma partI (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (C₀ : ENNReal)
    (hI : ∀ j, MeasurableSet (I j))
    (hC : ∀ x ∈ ⋃ j, I j, ((Finset.univ.filter (fun j => x ∈ I j)).card : ENNReal) ≤ C₀) :
    C₀⁻¹ * ∑ j, volume (I j) ≤ volume (⋃ j, I j) := by
  classical
  set U := ⋃ j, I j with hU
  have hUm : MeasurableSet U := MeasurableSet.iUnion hI
  have hpt : ∀ x, ∑ j, (I j).indicator (1 : (Fin m → ℝ) → ENNReal) x ≤
      C₀ * U.indicator (1 : (Fin m → ℝ) → ENNReal) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have : ∑ j, (I j).indicator (1 : (Fin m → ℝ) → ENNReal) x =
          ((Finset.univ.filter (fun j => x ∈ I j)).card : ENNReal) := by
        simp only [Set.indicator_apply, Pi.one_apply]
        rw [Finset.sum_boole]
      rw [this]; exact hC x hx
    · have h0 : ∀ j, x ∉ I j := fun j hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
      simp [Set.indicator_of_notMem (h0 _)]
  have hsum : ∑ j, volume (I j) ≤ C₀ * volume U := by
    calc ∑ j, volume (I j)
        = ∑ j, ∫⁻ x, (I j).indicator 1 x := by
          congr 1; ext j; rw [lintegral_indicator_one (hI j)]
      _ = ∫⁻ x, ∑ j, (I j).indicator (1 : (Fin m → ℝ) → ENNReal) x := by
          rw [lintegral_finsetSum]
          intro j _
          exact (measurable_one.indicator (hI j))
      _ ≤ ∫⁻ x, C₀ * U.indicator (1 : (Fin m → ℝ) → ENNReal) x := lintegral_mono hpt
      _ = C₀ * volume U := by
          rw [lintegral_const_mul _ (measurable_one.indicator hUm), lintegral_indicator_one hUm]
  by_cases h0 : C₀ = 0
  · -- the union is empty
    have hUe : U = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have := hC x hx
      rw [h0, nonpos_iff_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at this
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact this (Finset.mem_univ j) hj
    have : ∀ j, I j = ∅ := fun j => Set.subset_empty_iff.mp (hUe ▸ Set.subset_iUnion I j)
    simp [this]
  · by_cases htop : C₀ = ⊤
    · simp [htop]
    · calc C₀⁻¹ * ∑ j, volume (I j) ≤ C₀⁻¹ * (C₀ * volume U) := by gcongr
        _ = volume U := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]

open Classical in
lemma partII (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (B₀ B₁ C₁ : ℝ)
    (hI : ∀ j, MeasurableSet (I j))
    (hB : ∀ j, B₀ ≤ volume.real (I j) ∧ volume.real (I j) ≤ B₁)
    (hP : ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) ≤
        C₁ * Fintype.card ι) :
    B₀ / (B₁ * C₁) * ∑ j, volume.real (I j) ≤ volume.real (⋃ j, I j) := by
  set U := ⋃ j, I j with hU
  set S := ∑ j, volume.real (I j) with hS
  set P := Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty) with hPdef
  have hUnn : 0 ≤ volume.real U := measureReal_nonneg
  have hSnn : 0 ≤ S := Finset.sum_nonneg (fun j _ => measureReal_nonneg)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : S = 0 := by rw [hS]; simp
    rw [this, mul_zero]; exact hUnn
  obtain ⟨j₀⟩ := hι
  have hcard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨j₀⟩
  by_cases hB0 : B₀ ≤ 0
  · have hB1 : 0 ≤ B₁ := le_trans measureReal_nonneg (hB j₀).2
    have hC1 : 0 ≤ C₁ := by
      have h1 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
      by_contra hneg
      rw [not_le] at hneg
      have : C₁ * (Fintype.card ι : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hcard
      linarith
    have : B₀ / (B₁ * C₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 (mul_nonneg hB1 hC1)
    have : B₀ / (B₁ * C₁) * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hSnn
    linarith
  rw [not_le] at hB0
  -- all sets have positive, finite measure
  have hpos : ∀ j, 0 < volume.real (I j) := fun j => lt_of_lt_of_le hB0 (hB j).1
  have hfin : ∀ j, volume (I j) ≠ ⊤ := by
    intro j h
    have := hpos j
    rw [measureReal_def, h, ENNReal.toReal_top] at this
    exact lt_irrefl _ this
  have hne : ∀ j, (I j).Nonempty := by
    intro j
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hpos j
    rw [h, measureReal_empty] at this
    exact lt_irrefl _ this
  have hB1 : 0 < B₁ := lt_of_lt_of_le (hpos j₀) (hB j₀).2
  have hPpos : (1 : ℝ) ≤ P.card := by
    have : (j₀, j₀) ∈ P := by
      rw [hPdef, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa using hne j₀
    exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩
  have hC1 : 0 < C₁ := by
    by_contra hneg
    rw [not_lt] at hneg
    have : C₁ * (Fintype.card ι : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hcard.le
    linarith
  -- integrability
  have hint : ∀ s : Set (Fin m → ℝ), MeasurableSet s → volume s ≠ ⊤ →
      Integrable (s.indicator (1 : (Fin m → ℝ) → ℝ)) := by
    intro s hs hst
    exact (integrable_indicator_iff hs).mpr (integrableOn_const hst)
  have hUm : MeasurableSet U := MeasurableSet.iUnion hI
  have hUfin : volume U ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_iUnion_fintype_le volume I)
    exact ENNReal.sum_ne_top.mpr (fun j _ => hfin j)
  have hIint : ∀ j k, Integrable ((I j ∩ I k).indicator (1 : (Fin m → ℝ) → ℝ)) := by
    intro j k
    refine hint _ ((hI j).inter (hI k)) ?_
    exact ne_top_of_le_ne_top (hfin j) (measure_mono Set.inter_subset_left)
  set f : (Fin m → ℝ) → ℝ := fun x => ∑ j, (I j).indicator 1 x with hf
  set g : (Fin m → ℝ) → ℝ := fun x => ∑ j, ∑ k, (I j ∩ I k).indicator 1 x with hg
  have hfg : ∀ x, f x ^ 2 = g x := by
    intro x
    simp only [hf, hg, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    simp only [Set.indicator_apply, Set.mem_inter_iff, Pi.one_apply]
    split_ifs <;> simp_all
  have hfint : Integrable f := integrable_finsetSum _ (fun j _ => hint _ (hI j) (hfin j))
  have hgint : Integrable g :=
    integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hIint j k))
  have hfS : ∫ x, f x = S := by
    rw [hf, integral_finsetSum _ (fun j _ => hint _ (hI j) (hfin j))]
    apply Finset.sum_congr rfl; intro j _
    exact integral_indicator_one (hI j)
  set Q := ∑ j, ∑ k, volume.real (I j ∩ I k) with hQ
  have hgQ : ∫ x, g x = Q := by
    rw [hg, integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hIint j k))]
    apply Finset.sum_congr rfl; intro j _
    rw [integral_finsetSum _ (fun k _ => hIint j k)]
    apply Finset.sum_congr rfl; intro k _
    exact integral_indicator_one ((hI j).inter (hI k))
  have hkey : ∀ t : ℝ, 2 * t * S - t ^ 2 * Q ≤ volume.real U := by
    intro t
    have hpt : ∀ x, 2 * t * f x - t ^ 2 * g x ≤ U.indicator (1 : (Fin m → ℝ) → ℝ) x := by
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, Pi.one_apply, ← hfg x]
        nlinarith [sq_nonneg (1 - t * f x)]
      · have h0 : ∀ j, x ∉ I j := fun j hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
        have hf0 : f x = 0 := by simp [hf, Set.indicator_of_notMem (h0 _)]
        rw [Set.indicator_of_notMem hx, ← hfg x, hf0]; ring_nf; rfl
    have hm : ∫ x, (2 * t * f x - t ^ 2 * g x) ≤ ∫ x, U.indicator (1 : (Fin m → ℝ) → ℝ) x :=
      integral_mono ((hfint.const_mul (2 * t)).sub (hgint.const_mul (t ^ 2)))
        (hint U hUm hUfin) hpt
    rw [integral_sub (hfint.const_mul (2 * t)) (hgint.const_mul (t ^ 2)), integral_const_mul,
      integral_const_mul, hfS, hgQ, integral_indicator_one hUm] at hm
    exact hm
  have hQP : Q ≤ (P.card : ℝ) * B₁ := by
    rw [hQ, ← Fintype.sum_prod_type' (fun a b => volume.real (I a ∩ I b))]
    rw [← Finset.sum_filter_of_ne (p := fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)]
    · rw [← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro p _
      exact (measureReal_mono Set.inter_subset_left (hfin p.1)).trans (hB p.1).2
    · intro p _ hp0
      by_contra hne'
      rw [Set.not_nonempty_iff_eq_empty] at hne'
      exact hp0 (by rw [hne', measureReal_empty])
  have hcS : (Fintype.card ι : ℝ) * B₀ ≤ S := by
    rw [hS, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun j _ => (hB j).1)
  set t := B₀ / (B₁ * C₁) with ht
  have htnn : 0 ≤ t := div_nonneg hB0.le (mul_pos hB1 hC1).le
  have htB : t * (B₁ * C₁) = B₀ := by rw [ht]; field_simp
  have h1 := hkey t
  have h2 : t ^ 2 * Q ≤ t * S := by
    calc t ^ 2 * Q ≤ t ^ 2 * ((P.card : ℝ) * B₁) := by gcongr
      _ ≤ t ^ 2 * (C₁ * Fintype.card ι * B₁) := by gcongr
      _ = t * (Fintype.card ι * (t * (B₁ * C₁))) := by ring
      _ = t * (Fintype.card ι * B₀) := by rw [htB]
      _ ≤ t * S := by gcongr
  linarith

end OMA.P_arxiv_2103_15003

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15003.main :=
  ⟨fun m ι _ I C₀ hI hC => OMA.P_arxiv_2103_15003.partI m ι I C₀ hI hC,
   fun m ι _ I B₀ B₁ C₁ hI hB hP => OMA.P_arxiv_2103_15003.partII m ι I B₀ B₁ C₁ hI hB hP⟩
