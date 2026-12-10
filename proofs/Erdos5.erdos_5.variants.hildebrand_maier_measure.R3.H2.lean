import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

-- Step Erdos5.erdos_5.variants.hildebrand_maier_measure.R3.H2: hypothesis H2 of reduction Erdos5.erdos_5.variants.hildebrand_maier_measure.R3
-- Credit: @raineyjanella22-jpg
-- H2 := ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → volume.real (limitPointSet ∩ Icc 0 T) < T/8 - ε →
--   ∃ β : Fin 9 → ℝ, (∀ i, β i ∈ Icc (0 : ℝ) T) ∧ StrictMono β ∧ ∀ i j, i < j → β j - β i ∉ limitPointSet

namespace Erdos5R3H2Proof

private lemma greedy_pack (S : Set ℝ) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)
    (hvol : MeasureTheory.volume.real (S ∩ Set.Icc 0 T) < T / 8 - ε) :
    ∀ m : ℕ, m ≤ 8 →
      ∃ f : ℕ → ℝ,
        (∀ i ≤ m, f i ∈ Set.Icc (0 : ℝ) T) ∧
        (∀ i j, i < j → j ≤ m → f i < f j) ∧
        (∀ i j, i < j → j ≤ m → f j - f i ∉ S) ∧
        Set.Icc (0 : ℝ) (f m) ⊆
          ({(0 : ℝ)} ∪ ⋃ i ∈ Finset.range m, (fun x : ℝ => x - f i) ⁻¹' (S ∩ Set.Icc 0 T)) ∪
            ⋃ j ∈ Finset.range m, Set.Icc (f (j + 1) - ε) (f (j + 1)) := by
  set E : Set ℝ := S ∩ Set.Icc 0 T
  have hE_ne_top : MeasureTheory.volume E ≠ ⊤ :=
    MeasureTheory.measure_ne_top_of_subset Set.inter_subset_right
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro i _
      exact ⟨le_rfl, le_of_lt hT⟩
    · intro i j hij hj
      omega
    · intro i j hij hj
      omega
    · intro z hz
      have hz0 : z = 0 := le_antisymm hz.2 hz.1
      exact Or.inl (Or.inl hz0)
  | succ m ih =>
    intro hm
    obtain ⟨f, hf_mem, hf_mono, hf_avoid, hf_cov⟩ := ih (Nat.le_of_succ_le hm)
    have hfm_le : ∀ i ≤ m, f i ≤ f m := by
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact le_of_lt (hf_mono i m hlt le_rfl)
      · exact le_rfl
    let Bad : Set ℝ := ⋃ i ∈ Finset.range (m + 1), (fun x : ℝ => x - f i) ⁻¹' E
    let Pads : Set ℝ := ⋃ j ∈ Finset.range m, Set.Icc (f (j + 1) - ε) (f (j + 1))
    let Good : Set ℝ := Set.Ioc (f m) T \ Bad
    have hGood_ne : Good.Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      have hIoc_sub : Set.Ioc (f m) T ⊆ Bad := by
        intro z hz
        by_contra hzBad
        have : z ∈ Good := ⟨hz, hzBad⟩
        rw [hEmpty] at this
        exact this
      have hIcc_sub : Set.Icc (0 : ℝ) T ⊆ ({(0 : ℝ)} ∪ Bad) ∪ Pads := by
        intro z hz
        by_cases hzm : z ≤ f m
        · rcases hf_cov ⟨hz.1, hzm⟩ with (hz0 | hzU) | hzP
          · exact Or.inl (Or.inl hz0)
          · refine Or.inl (Or.inr ?_)
            rcases Set.mem_iUnion₂.mp hzU with ⟨i, hi, hzi⟩
            have hi' : i ∈ Finset.range (m + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
            exact Set.mem_iUnion₂.mpr ⟨i, hi', hzi⟩
          · exact Or.inr hzP
        · exact Or.inl (Or.inr (hIoc_sub ⟨lt_of_not_ge hzm, hz.2⟩))
      have hmeas_le : MeasureTheory.volume (Set.Icc (0 : ℝ) T) ≤
          MeasureTheory.volume (({(0 : ℝ)} ∪ Bad) ∪ Pads) :=
        MeasureTheory.measure_mono hIcc_sub
      have hBad_le : MeasureTheory.volume Bad ≤ ((m + 1 : ℕ) : ENNReal) * MeasureTheory.volume E := by
        calc MeasureTheory.volume Bad
            ≤ ∑ i ∈ Finset.range (m + 1), MeasureTheory.volume ((fun x : ℝ => x - f i) ⁻¹' E) :=
              MeasureTheory.measure_biUnion_finset_le _ _
          _ = ∑ _i ∈ Finset.range (m + 1), MeasureTheory.volume E := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hEq : (fun x : ℝ => x - f i) = (fun x : ℝ => x + (-f i)) := by
                funext x
                exact sub_eq_add_neg x (f i)
              rw [hEq]
              exact MeasureTheory.measure_preimage_add_right MeasureTheory.volume (-f i) E
          _ = ((m + 1 : ℕ) : ENNReal) * MeasureTheory.volume E := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hPads_le : MeasureTheory.volume Pads ≤ (m : ENNReal) * ENNReal.ofReal ε := by
        calc MeasureTheory.volume Pads
            ≤ ∑ j ∈ Finset.range m, MeasureTheory.volume (Set.Icc (f (j + 1) - ε) (f (j + 1))) :=
              MeasureTheory.measure_biUnion_finset_le _ _
          _ = ∑ _j ∈ Finset.range m, ENNReal.ofReal ε := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Real.volume_Icc, sub_sub_cancel]
          _ = (m : ENNReal) * ENNReal.ofReal ε := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hCover_le : MeasureTheory.volume (({(0 : ℝ)} ∪ Bad) ∪ Pads) ≤
          ((m + 1 : ℕ) : ENNReal) * MeasureTheory.volume E + (m : ENNReal) * ENNReal.ofReal ε := by
        calc MeasureTheory.volume (({(0 : ℝ)} ∪ Bad) ∪ Pads)
            ≤ MeasureTheory.volume ({(0 : ℝ)} ∪ Bad) + MeasureTheory.volume Pads :=
              MeasureTheory.measure_union_le _ _
          _ ≤ (MeasureTheory.volume ({(0 : ℝ)} : Set ℝ) + MeasureTheory.volume Bad) +
                MeasureTheory.volume Pads :=
              add_le_add_left (MeasureTheory.measure_union_le _ _) _
          _ = MeasureTheory.volume Bad + MeasureTheory.volume Pads := by
              rw [Real.volume_singleton, zero_add]
          _ ≤ ((m + 1 : ℕ) : ENNReal) * MeasureTheory.volume E + (m : ENNReal) * ENNReal.ofReal ε :=
              add_le_add hBad_le hPads_le
      have hE_nonneg : 0 ≤ MeasureTheory.volume.real E := ENNReal.toReal_nonneg
      have hT_le_enn : ENNReal.ofReal T ≤
          ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * MeasureTheory.volume.real E + (m : ℝ) * ε) := by
        have hvol_eq : MeasureTheory.volume E = ENNReal.ofReal (MeasureTheory.volume.real E) :=
          (ENNReal.ofReal_toReal hE_ne_top).symm
        have hLHS : MeasureTheory.volume (Set.Icc (0 : ℝ) T) = ENNReal.ofReal T := by
          rw [Real.volume_Icc, sub_zero]
        have hRHS_eq : ((m + 1 : ℕ) : ENNReal) * MeasureTheory.volume E + (m : ENNReal) * ENNReal.ofReal ε =
            ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * MeasureTheory.volume.real E + (m : ℝ) * ε) := by
          rw [hvol_eq, ← ENNReal.ofReal_natCast (m + 1), ← ENNReal.ofReal_natCast m,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg (m + 1)),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
            ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg (m + 1)) hE_nonneg)
              (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hε))]
        rw [← hLHS, ← hRHS_eq]
        exact hmeas_le.trans hCover_le
      have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * MeasureTheory.volume.real E + (m : ℝ) * ε :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg (m + 1)) hE_nonneg)
          (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hε))
      have hT_le : T ≤ ((m + 1 : ℕ) : ℝ) * MeasureTheory.volume.real E + (m : ℝ) * ε :=
        (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hT_le_enn
      have hm_le7 : (m : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_succ_le_succ hm
      have hmp1_le8 : ((m + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hm
      have h1 : ((m + 1 : ℕ) : ℝ) * MeasureTheory.volume.real E ≤ 8 * MeasureTheory.volume.real E :=
        mul_le_mul_of_nonneg_right hmp1_le8 hE_nonneg
      have h2 : (m : ℝ) * ε ≤ 7 * ε :=
        mul_le_mul_of_nonneg_right hm_le7 (le_of_lt hε)
      linarith
    have hGood_bdd : BddBelow Good := ⟨f m, fun x hx => le_of_lt hx.1.1⟩
    set s : ℝ := sInf Good
    obtain ⟨y, hyGood, hyLt⟩ := exists_lt_of_csInf_lt hGood_ne (show s < s + ε by linarith)
    let f' : ℕ → ℝ := fun i => if i = m + 1 then y else f i
    refine ⟨f', ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases him : i = m + 1
      · change (if i = m + 1 then y else f i) ∈ Set.Icc (0 : ℝ) T
        rw [if_pos him]
        exact ⟨le_trans (hf_mem m le_rfl).1 (le_of_lt hyGood.1.1), hyGood.1.2⟩
      · have hi' : i ≤ m := by omega
        change (if i = m + 1 then y else f i) ∈ Set.Icc (0 : ℝ) T
        rw [if_neg him]
        exact hf_mem i hi'
    · intro i j hij hj
      by_cases hjm : j = m + 1
      · have hi' : i ≤ m := by omega
        have him : i ≠ m + 1 := by omega
        change (if i = m + 1 then y else f i) < (if j = m + 1 then y else f j)
        rw [if_neg him, if_pos hjm]
        exact lt_of_le_of_lt (hfm_le i hi') hyGood.1.1
      · have hj' : j ≤ m := by omega
        have him : i ≠ m + 1 := by omega
        change (if i = m + 1 then y else f i) < (if j = m + 1 then y else f j)
        rw [if_neg him, if_neg hjm]
        exact hf_mono i j hij hj'
    · intro i j hij hj
      by_cases hjm : j = m + 1
      · have hi' : i ≤ m := by omega
        have him : i ≠ m + 1 := by omega
        change (if j = m + 1 then y else f j) - (if i = m + 1 then y else f i) ∉ S
        rw [if_pos hjm, if_neg him]
        intro hmemS
        have hdiff_mem : y - f i ∈ Set.Icc (0 : ℝ) T := by
          have hfi_mem := hf_mem i hi'
          have hfi_le : f i ≤ f m := hfm_le i hi'
          constructor
          · linarith [hyGood.1.1]
          · linarith [hyGood.1.2, hfi_mem.1]
        have hyBad : y ∈ Bad :=
          Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi'), ⟨hmemS, hdiff_mem⟩⟩
        exact hyGood.2 hyBad
      · have hj' : j ≤ m := by omega
        have him : i ≠ m + 1 := by omega
        change (if j = m + 1 then y else f j) - (if i = m + 1 then y else f i) ∉ S
        rw [if_neg hjm, if_neg him]
        exact hf_avoid i j hij hj'
    · intro z hz
      have hfm'_eq : f' (m + 1) = y := if_pos rfl
      rw [hfm'_eq] at hz
      by_cases hzm : z ≤ f m
      · rcases hf_cov ⟨hz.1, hzm⟩ with (hz0 | hzU) | hzP
        · exact Or.inl (Or.inl hz0)
        · refine Or.inl (Or.inr ?_)
          rcases Set.mem_iUnion₂.mp hzU with ⟨i, hi, hzi⟩
          have hilt : i < m := Finset.mem_range.mp hi
          have him : i ≠ m + 1 := by omega
          refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt hilt), ?_⟩
          show z - (if i = m + 1 then y else f i) ∈ E
          rw [if_neg him]
          exact hzi
        · refine Or.inr ?_
          rcases Set.mem_iUnion₂.mp hzP with ⟨j, hj, hzj⟩
          have hjlt : j < m := Finset.mem_range.mp hj
          have hjm : j + 1 ≠ m + 1 := by omega
          refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt hjlt), ?_⟩
          change z ∈ Set.Icc ((if j + 1 = m + 1 then y else f (j + 1)) - ε)
            (if j + 1 = m + 1 then y else f (j + 1))
          rw [if_neg hjm]
          exact hzj
      · have hzm_lt : f m < z := lt_of_not_ge hzm
        by_cases hzs : z < s
        · refine Or.inl (Or.inr ?_)
          have hz_not_good : z ∉ Good := fun hzg => not_lt_of_ge (csInf_le hGood_bdd hzg) hzs
          have hz_Ioc : z ∈ Set.Ioc (f m) T := ⟨hzm_lt, le_trans hz.2 hyGood.1.2⟩
          have hzBad : z ∈ Bad := by
            by_contra hnb
            exact hz_not_good ⟨hz_Ioc, hnb⟩
          rcases Set.mem_iUnion₂.mp hzBad with ⟨i, hi, hzi⟩
          have hilt : i < m + 1 := Finset.mem_range.mp hi
          have him : i ≠ m + 1 := by omega
          refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
          show z - (if i = m + 1 then y else f i) ∈ E
          rw [if_neg him]
          exact hzi
        · refine Or.inr ?_
          have hsz : s ≤ z := le_of_not_gt hzs
          refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩
          change z ∈ Set.Icc ((if m + 1 = m + 1 then y else f (m + 1)) - ε)
            (if m + 1 = m + 1 then y else f (m + 1))
          rw [if_pos rfl]
          exact ⟨by linarith, hz.2⟩

end Erdos5R3H2Proof

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3.H2 := by
  intro T hT ε hε hvol
  obtain ⟨f, hf_mem, hf_mono, hf_avoid, _⟩ :=
    Erdos5R3H2Proof.greedy_pack Erdos5.limitPointSet T ε hT hε hvol 8 le_rfl
  refine ⟨fun i => f i.val, ?_, ?_, ?_⟩
  · intro i
    exact hf_mem i.val (Nat.le_of_lt_succ i.isLt)
  · intro i j hij
    exact hf_mono i.val j.val hij (Nat.le_of_lt_succ j.isLt)
  · intro i j hij
    exact hf_avoid i.val j.val hij (Nat.le_of_lt_succ j.isLt)
