import OMAStatements.S_arxiv_2103_15003

-- Problem: measure of a union of well-distributed sets (arXiv 2103.15003, Lemma 4.1)
-- Upstream: formal-conjectures statements/arxiv-2103.15003.lean (declaration OMA.S_arxiv_2103_15003.main)
-- (i) Sum of measures = lintegral of the overlap count N ≤ C₀ on the union.
-- (ii) With A = Σ|I_j|, Q = Σ_{j,j'} |I_j ∩ I_j'| ≤ B₁ C₁ |J|: pointwise N ≤ N²/(4s) + s 1_U,
-- integrated with s = Q/(2A), gives A² ≤ Q |U|; then A ≥ B₀ |J| finishes.

namespace OMA.P2103_15003

open MeasureTheory

open Classical in
theorem part1 : ∀ (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (C₀ : ENNReal),
      (∀ j, MeasurableSet (I j)) →
      (∀ x ∈ ⋃ j, I j, ((Finset.univ.filter (fun j => x ∈ I j)).card : ENNReal) ≤ C₀) →
      C₀⁻¹ * ∑ j, volume (I j) ≤ volume (⋃ j, I j) := by
  classical
  intro m ι _ I C₀ hI hC
  have hU : MeasurableSet (⋃ j, I j) := MeasurableSet.iUnion hI
  have hsum : ∑ j, volume (I j) ≤ C₀ * volume (⋃ j, I j) := by
    calc ∑ j, volume (I j) = ∑ j, ∫⁻ x, (I j).indicator 1 x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_indicator_one (hI j)]
      _ = ∫⁻ x, ∑ j, (I j).indicator 1 x := by
          rw [lintegral_finset_sum]
          intro j _
          exact (measurable_const.indicator (hI j))
      _ ≤ ∫⁻ x, C₀ * (⋃ j, I j).indicator 1 x := by
          apply lintegral_mono
          intro x
          show ∑ j, (I j).indicator (1 : (Fin m → ℝ) → ENNReal) x ≤ C₀ * (⋃ j, I j).indicator 1 x
          by_cases hx : x ∈ ⋃ j, I j
          · have h1 : ∑ j, (I j).indicator (1 : (Fin m → ℝ) → ENNReal) x
                = ((Finset.univ.filter (fun j => x ∈ I j)).card : ENNReal) := by
              simp only [Set.indicator_apply, Pi.one_apply]
              rw [Finset.sum_boole]
            rw [h1, Set.indicator_of_mem hx]
            simpa using hC x hx
          · have : ∀ j, x ∉ I j := fun j hj => hx (Set.mem_iUnion.2 ⟨j, hj⟩)
            simp [Set.indicator_of_notMem (this _)]
      _ = C₀ * volume (⋃ j, I j) := by
          rw [lintegral_const_mul C₀ (Measurable.indicator (f := (1 : (Fin m → ℝ) → ENNReal)) measurable_one hU),
            lintegral_indicator_one hU]
  calc C₀⁻¹ * ∑ j, volume (I j) ≤ C₀⁻¹ * (C₀ * volume (⋃ j, I j)) := by gcongr
    _ = (C₀⁻¹ * C₀) * volume (⋃ j, I j) := by rw [mul_assoc]
    _ ≤ 1 * volume (⋃ j, I j) := by
        gcongr
        rcases eq_or_ne C₀ 0 with h0 | h0
        · simp [h0]
        rcases eq_or_ne C₀ ⊤ with ht | ht
        · simp [ht]
        rw [ENNReal.inv_mul_cancel h0 ht]
    _ = volume (⋃ j, I j) := one_mul _

theorem indInt {m : ℕ} (S : Set (Fin m → ℝ)) (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (S.indicator (1 : (Fin m → ℝ) → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) hf).integrable_indicator hS

open Classical in
theorem part2 : ∀ (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (B₀ B₁ C₁ : ℝ),
      (∀ j, MeasurableSet (I j)) →
      (∀ j, B₀ ≤ volume.real (I j) ∧ volume.real (I j) ≤ B₁) →
      ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) ≤
        C₁ * Fintype.card ι →
      B₀ / (B₁ * C₁) * ∑ j, volume.real (I j) ≤ volume.real (⋃ j, I j) := by
  intro m ι _ I B₀ B₁ C₁ hI hB hC
  have hUnn : 0 ≤ volume.real (⋃ j, I j) := measureReal_nonneg
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.univ_eq_empty]
  have hcardpos : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcnt0 : (0:ℝ) ≤ ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) :=
    Nat.cast_nonneg _
  have hC1 : 0 ≤ C₁ := by nlinarith
  have hB1 : 0 ≤ B₁ := le_trans measureReal_nonneg (hB (Classical.arbitrary ι)).2
  have hAnn : 0 ≤ ∑ j, volume.real (I j) := Finset.sum_nonneg fun j _ => measureReal_nonneg
  rcases le_or_gt B₀ 0 with hB0 | hB0
  · have : B₀ / (B₁ * C₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 (mul_nonneg hB1 hC1)
    nlinarith
  have hfin : ∀ j, volume (I j) ≠ ⊤ := by
    intro j h
    have := (hB j).1
    rw [measureReal_def, h, ENNReal.toReal_top] at this
    linarith
  have hU : MeasurableSet (⋃ j, I j) := MeasurableSet.iUnion hI
  have hUfin : volume (⋃ j, I j) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun j _ => hfin j) (measure_iUnion_fintype_le volume I)
  have hIIfin : ∀ j j', volume (I j ∩ I j') ≠ ⊤ := fun j j' =>
    ne_top_of_le_ne_top (hfin j) (measure_mono Set.inter_subset_left)
  set A := ∑ j, volume.real (I j) with hAdef
  set Q := ∑ j, ∑ j', volume.real (I j ∩ I j') with hQdef
  set N : (Fin m → ℝ) → ℝ := fun x => ∑ j, (I j).indicator 1 x with hNdef
  have hN2 : ∀ x, N x ^ 2 = ∑ j, ∑ j', (I j ∩ I j').indicator (1 : (Fin m → ℝ) → ℝ) x := by
    intro x
    rw [sq, hNdef, Finset.sum_mul_sum]
    simp only [Set.inter_indicator_one, Pi.mul_apply]
  have hNint : Integrable N := integrable_finset_sum _ fun j _ => indInt _ (hI j) (hfin j)
  have hN2int : Integrable (fun x => ∑ j, ∑ j', (I j ∩ I j').indicator (1 : (Fin m → ℝ) → ℝ) x) :=
    integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun j' _ =>
      indInt _ ((hI j).inter (hI j')) (hIIfin j j')
  have hAeq : ∫ x, N x = A := by
    rw [hNdef, integral_finset_sum _ fun j _ => indInt _ (hI j) (hfin j)]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hI j)
  have hQeq : ∫ x, (∑ j, ∑ j', (I j ∩ I j').indicator (1 : (Fin m → ℝ) → ℝ) x) = Q := by
    rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun j' _ =>
      indInt _ ((hI j).inter (hI j')) (hIIfin j j')]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun j' _ => indInt _ ((hI j).inter (hI j')) (hIIfin j j')]
    exact Finset.sum_congr rfl fun j' _ => integral_indicator_one ((hI j).inter (hI j'))
  have hmain : ∀ s : ℝ, 0 < s → A ≤ (1 / (4 * s)) * Q + s * volume.real (⋃ j, I j) := by
    intro s hs
    have hpt : ∀ x, N x ≤ (1 / (4 * s)) * (∑ j, ∑ j', (I j ∩ I j').indicator (1 : (Fin m → ℝ) → ℝ) x)
        + s * (⋃ j, I j).indicator 1 x := by
      intro x
      rw [← hN2]
      by_cases hx : x ∈ ⋃ j, I j
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        have h4 : 0 < 4 * s := by positivity
        rw [div_mul_eq_mul_div, one_mul]
        have : N x ≤ N x ^ 2 / (4 * s) + s := by
          rw [← sub_nonneg]
          have : N x ^ 2 / (4 * s) + s - N x = (N x - 2 * s) ^ 2 / (4 * s) := by
            field_simp
            ring
          rw [this]
          positivity
        linarith
      · have h0 : N x = 0 := by
          rw [hNdef]
          refine Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem ?_ _
          exact fun hj => hx (Set.mem_iUnion.2 ⟨j, hj⟩)
        rw [h0, Set.indicator_of_notMem hx]
        simp
    have := integral_mono hNint
      ((hN2int.const_mul (1 / (4 * s))).add ((indInt _ hU hUfin).const_mul s)) hpt
    simp only [Pi.add_apply] at this
    rw [hAeq, integral_add (hN2int.const_mul _) ((indInt _ hU hUfin).const_mul s),
      integral_const_mul, integral_const_mul, hQeq, integral_indicator_one hU] at this
    exact this
  have hApos : B₀ * Fintype.card ι ≤ A := by
    have : ∑ _j : ι, B₀ ≤ A := Finset.sum_le_sum fun j _ => (hB j).1
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using this
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hApos
  have hQA : A ≤ Q := by
    refine Finset.sum_le_sum fun j _ => ?_
    have := Finset.single_le_sum (f := fun j' => volume.real (I j ∩ I j'))
      (fun j' _ => measureReal_nonneg) (Finset.mem_univ j)
    simpa using this
  have hQB : Q ≤ B₁ * ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) := by
    rw [hQdef, ← Finset.sum_product' (f := fun j j' => volume.real (I j ∩ I j'))]
    calc ∑ p ∈ Finset.univ ×ˢ Finset.univ, volume.real (I p.1 ∩ I p.2)
        ≤ ∑ p ∈ (Finset.univ : Finset (ι × ι)),
            (if (I p.1 ∩ I p.2).Nonempty then B₁ else 0) := by
          rw [Finset.univ_product_univ]
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with hne
          · exact (measureReal_mono Set.inter_subset_left (hfin p.1)).trans (hB p.1).2
          · rw [Set.not_nonempty_iff_eq_empty.1 hne]
            simp
      _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsq : A ^ 2 ≤ Q * volume.real (⋃ j, I j) := by
    have hQ0 : 0 < Q := lt_of_lt_of_le hA0 hQA
    have h := hmain (Q / (2 * A)) (by positivity)
    have e : 1 / (4 * (Q / (2 * A))) * Q = A / 2 := by
      field_simp
      ring
    rw [e] at h
    have h2 : A * A ≤ A * (Q / (2 * A) * volume.real (⋃ j, I j)) * 2 := by nlinarith
    have e2 : A * (Q / (2 * A) * volume.real (⋃ j, I j)) * 2 = Q * volume.real (⋃ j, I j) := by
      field_simp
    nlinarith
  have hcnt : 0 < ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) := by
    by_contra hc
    have : ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) = 0 := by
      linarith
    rw [this] at hQB
    linarith
  have hC1p : 0 < C₁ := by nlinarith
  have hB1p : 0 < B₁ := lt_of_lt_of_le hB0 ((hB (Classical.arbitrary ι)).1.trans (hB _).2)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have key : (Fintype.card ι : ℝ) * (B₀ * A) ≤
      (Fintype.card ι : ℝ) * (volume.real (⋃ j, I j) * (B₁ * C₁)) := by
    have h1 : (Fintype.card ι : ℝ) * (B₀ * A) ≤ A * A := by nlinarith
    have h2 : Q * volume.real (⋃ j, I j) ≤
        B₁ * (C₁ * Fintype.card ι) * volume.real (⋃ j, I j) := by
      apply mul_le_mul_of_nonneg_right _ hUnn
      exact hQB.trans (mul_le_mul_of_nonneg_left hC hB1)
    nlinarith
  exact le_of_mul_le_mul_left key hcardpos

end OMA.P2103_15003

open OMA.P2103_15003 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15003.main := by
  exact ⟨part1, part2⟩
