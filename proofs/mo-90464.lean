import OMAStatements.S_mo_90464

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_90464

private noncomputable def altThreshold (x : ℝ) : Bool :=
  if 1 / 2 ≤ x then true else false

private lemma measurable_closer : Measurable closer := by
  unfold closer
  exact Measurable.ite
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
    (measurable_fst.max measurable_snd)
    (measurable_fst.min measurable_snd)

private lemma valid_closer : ValidSelector closer := by
  refine ⟨measurable_closer, ?_, ?_⟩
  · intro p
    unfold closer
    split_ifs
    · rcases le_total p.1 p.2 with h | h
      · right; exact max_eq_right h
      · left; exact max_eq_left h
    · rcases le_total p.1 p.2 with h | h
      · left; exact min_eq_left h
      · right; exact min_eq_right h
  · intro p
    unfold closer
    simp [Prod.swap, add_comm, max_comm, min_comm]

private lemma measurable_altThreshold : Measurable altThreshold := by
  unfold altThreshold
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

private lemma isFiniteMeasure_draw : IsFiniteMeasure draw := by
  unfold draw
  have hlt : volume (Icc (0 : ℝ) 1) < ⊤ := by simp
  exact ⟨by simpa using hlt⟩

private lemma measurableSet_W1 (b : ℝ → Bool) (hb : Measurable b) :
    MeasurableSet {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b p.1 p.2} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | closer p = p.1} :=
    measurableSet_eq_fun measurable_closer measurable_fst
  have hbt : MeasurableSet {p : ℝ × ℝ | b p.1 = true} :=
    (hb.comp measurable_fst) (measurableSet_singleton true)
  have hbf : MeasurableSet {p : ℝ × ℝ | b p.1 = false} :=
    (hb.comp measurable_fst) (measurableSet_singleton false)
  have hlt1 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hlt2 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have h2 : MeasurableSet {p : ℝ × ℝ | CorrectGuess b p.1 p.2} :=
    (hbt.inter hlt1).union (hbf.inter hlt2)
  exact h1.inter h2

private lemma fiber_measure_eq (b : ℝ → Bool) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hx2 : x ≠ 1 / 2) :
    draw (Prod.mk x ⁻¹' {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b p.1 p.2}) =
      ENNReal.ofReal (min x (1 - x)) := by
  unfold draw
  rw [Measure.restrict_apply']
  swap
  · -- Measurability of fiber not needed if we use restrict_apply₀ or direct Set equality!
    exact measurableSet_Icc
  -- Actually restrict_apply' uses MeasurableSet (Icc 0 1)!
  cases hbx : b x
  · -- b x = false: CorrectGuess b x y ↔ x < y
    by_cases hxh : x < 1 / 2
    · have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b p.1 p.2} ∩ Icc 0 1 =
          Ioc (1 - x) 1 := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, CorrectGuess, hbx, Bool.false_eq_true,
          false_and, true_and, false_or, mem_Icc, mem_Ioc, closer]
        constructor
        · rintro ⟨⟨hcl, hxy⟩, hy0, hy1⟩
          refine ⟨?_, hy1⟩
          by_contra hle
          push_neg at hle
          have hsum : x + y ≤ 1 := by linarith
          rw [if_pos hsum, max_eq_right hxy.le] at hcl
          linarith
        · rintro ⟨hy1, hy2⟩
          have hxy : x < y := by linarith
          have hsum : ¬ (x + y ≤ 1) := by linarith
          refine ⟨⟨?_, hxy⟩, by linarith, hy2⟩
          rw [if_neg hsum, min_eq_left hxy.le]
      rw [hset, Real.volume_Ioc]
      congr 1
      rw [min_eq_left (by linarith)]
      ring
    · have hxh' : 1 / 2 < x := lt_of_le_of_ne (not_lt.mp hxh) hx2.symm
      have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b p.1 p.2} ∩ Icc 0 1 =
          Ioc x 1 := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, CorrectGuess, hbx, Bool.false_eq_true,
          false_and, true_and, false_or, mem_Icc, mem_Ioc, closer]
        constructor
        · rintro ⟨⟨_, hxy⟩, _, hy1⟩
          exact ⟨hxy, hy1⟩
        · rintro ⟨hxy, hy1⟩
          have hsum : ¬ (x + y ≤ 1) := by linarith
          refine ⟨⟨?_, hxy⟩, by linarith, hy1⟩
          rw [if_neg hsum, min_eq_left hxy.le]
      rw [hset, Real.volume_Ioc]
      congr 1
      rw [min_eq_right (by linarith)]
  · -- b x = true: CorrectGuess b x y ↔ y < x
    by_cases hxh : x < 1 / 2
    · have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b p.1 p.2} ∩ Icc 0 1 =
          Ico 0 x := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, CorrectGuess, hbx, Bool.true_eq_false,
          false_and, true_and, or_false, mem_Icc, mem_Ico, closer]
        constructor
        · rintro ⟨⟨_, hyx⟩, hy0, _⟩
          exact ⟨hy0, hyx⟩
        · rintro ⟨hy0, hyx⟩
          have hsum : x + y ≤ 1 := by linarith
          refine ⟨⟨?_, hyx⟩, hy0, by linarith⟩
          rw [if_pos hsum, max_eq_left hyx.le]
      rw [hset, Real.volume_Ico]
      congr 1
      rw [min_eq_left (by linarith)]
      ring
    · have hxh' : 1 / 2 < x := lt_of_le_of_ne (not_lt.mp hxh) hx2.symm
      have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b p.1 p.2} ∩ Icc 0 1 =
          Icc 0 (1 - x) := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, CorrectGuess, hbx, Bool.true_eq_false,
          false_and, true_and, or_false, mem_Icc, closer]
        constructor
        · rintro ⟨⟨hcl, hyx⟩, hy0, _⟩
          refine ⟨hy0, ?_⟩
          by_contra hgt
          push_neg at hgt
          have hsum : ¬ (x + y ≤ 1) := by linarith
          rw [if_neg hsum, min_eq_right hyx.le] at hcl
          linarith
        · rintro ⟨hy0, hy1⟩
          have hyx : y < x := by linarith
          have hsum : x + y ≤ 1 := by linarith
          refine ⟨⟨?_, hyx⟩, hy0, by linarith⟩
          rw [if_pos hsum, max_eq_left hyx.le]
      rw [hset, Real.volume_Icc]
      congr 1
      rw [min_eq_right (by linarith)]
      ring

private lemma winningProbability_closer_const (b : ℝ → Bool) (hb : Measurable b) :
    winningProbability closer b = 2 * ∫⁻ x, ENNReal.ofReal (min x (1 - x)) ∂draw := by
  haveI : IsFiniteMeasure draw := isFiniteMeasure_draw
  let W₁ : Set (ℝ × ℝ) := {p | closer p = p.1 ∧ CorrectGuess b p.1 p.2}
  let W₂ : Set (ℝ × ℝ) := {p | closer p = p.2 ∧ CorrectGuess b p.2 p.1}
  have hW₁ : MeasurableSet W₁ := measurableSet_W1 b hb
  have hW₂_eq : W₂ = Prod.swap ⁻¹' W₁ := by
    ext p
    simp only [W₁, W₂, mem_preimage, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap,
      valid_closer.2.2 p]
  have hW₂ : MeasurableSet W₂ := by
    rw [hW₂_eq]
    exact measurable_swap hW₁
  have hdisj : Disjoint W₁ W₂ := by
    rw [Set.disjoint_left]
    rintro p ⟨h1, hg1⟩ ⟨h2, _⟩
    have heq : p.1 = p.2 := h1.symm.trans h2
    rcases hg1 with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> linarith
  have hunion : {p | (closer p = p.1 ∧ CorrectGuess b p.1 p.2) ∨
      (closer p = p.2 ∧ CorrectGuess b p.2 p.1)} = W₁ ∪ W₂ := rfl
  unfold winningProbability
  rw [hunion, measure_union hdisj hW₂]
  have hswap : (draw.prod draw) W₂ = (draw.prod draw) W₁ := by
    rw [hW₂_eq, ← Measure.map_apply measurable_swap hW₁, Measure.prod_swap]
  rw [hswap, ← two_mul, Measure.prod_apply hW₁]
  congr 1
  refine lintegral_congr_ae ?_
  have hnull : draw ({0, 1, 1 / 2} : Set ℝ) = 0 := by
    unfold draw
    refine le_antisymm ?_ zero_le
    calc volume.restrict (Icc 0 1) ({0, 1, 1 / 2} : Set ℝ)
        ≤ volume ({0, 1, 1 / 2} : Set ℝ) := Measure.restrict_le_self _
      _ = 0 := Set.Finite.measure_zero (by simp) volume
  have hae : ∀ᵐ x ∂draw, x ∈ Icc (0 : ℝ) 1 ∧ x ∉ ({0, 1, 1 / 2} : Set ℝ) := by
    have h1 : ∀ᵐ x ∂draw, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have h2 : ∀ᵐ x ∂draw, x ∉ ({0, 1, 1 / 2} : Set ℝ) := by
      rw [ae_iff]
      convert hnull using 2
      ext x
      simp
      tauto
    exact h1.and h2
  filter_upwards [hae] with x hx
  have hx0 : 0 < x := lt_of_le_of_ne hx.1.1 (fun h => hx.2 (by simp [h]))
  have hx1 : x < 1 := lt_of_le_of_ne hx.1.2 (fun h => hx.2 (by simp [h]))
  have hx2 : x ≠ 1 / 2 := fun h => hx.2 (by simp [h])
  exact fiber_measure_eq b hx0 hx1 hx2

end OMA.S_mo_90464

theorem OMA.solution : type_of% @OMA.S_mo_90464.main := by
  haveI : IsFiniteMeasure OMA.S_mo_90464.draw := OMA.S_mo_90464.isFiniteMeasure_draw
  refine ⟨OMA.S_mo_90464.closer, OMA.S_mo_90464.altThreshold, ?_, ?_⟩
  · refine ⟨OMA.S_mo_90464.valid_closer, OMA.S_mo_90464.measurable_altThreshold, ?_, ?_⟩
    · -- Alice's optimality: closer minimizes winningProbability against altThreshold
      intro a' ha'
      let N : Set (ℝ × ℝ) := ({1 / 2} ×ˢ univ) ∪ (univ ×ˢ {1 / 2})
      have hdraw_half : OMA.S_mo_90464.draw ({1 / 2} : Set ℝ) = 0 := by
        unfold OMA.S_mo_90464.draw
        exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) zero_le
      have hN : (OMA.S_mo_90464.draw.prod OMA.S_mo_90464.draw) N = 0 := by
        refine measure_union_null ?_ ?_
        · rw [Measure.prod_prod, hdraw_half, zero_mul]
        · rw [Measure.prod_prod, hdraw_half, mul_zero]
      have hsub :
          {p | (OMA.S_mo_90464.closer p = p.1 ∧ OMA.S_mo_90464.CorrectGuess OMA.S_mo_90464.altThreshold p.1 p.2) ∨
               (OMA.S_mo_90464.closer p = p.2 ∧ OMA.S_mo_90464.CorrectGuess OMA.S_mo_90464.altThreshold p.2 p.1)} \ N ⊆
          {p | (a' p = p.1 ∧ OMA.S_mo_90464.CorrectGuess OMA.S_mo_90464.altThreshold p.1 p.2) ∨
               (a' p = p.2 ∧ OMA.S_mo_90464.CorrectGuess OMA.S_mo_90464.altThreshold p.2 p.1)} := by
        rintro p ⟨hp, hpN⟩
        have hp1 : p.1 ≠ 1 / 2 := fun h => hpN (Or.inl ⟨h, trivial⟩)
        have hp2 : p.2 ≠ 1 / 2 := fun h => hpN (Or.inr ⟨trivial, h⟩)
        rcases lt_or_gt_of_ne hp1 with h1lt | h1gt <;>
        rcases lt_or_gt_of_ne hp2 with h2lt | h2gt
        · -- Both < 1/2: impossible for p ∈ winSet closer altThreshold
          exfalso
          have hsum : p.1 + p.2 ≤ 1 := by linarith
          rcases hp with ⟨hcl, hg⟩ | ⟨hcl, hg⟩
          · unfold OMA.S_mo_90464.closer at hcl
            rw [if_pos hsum] at hcl
            have hle : p.2 ≤ p.1 := hcl ▸ le_max_right p.1 p.2
            have hb : OMA.S_mo_90464.altThreshold p.1 = false := by
              unfold OMA.S_mo_90464.altThreshold; rw [if_neg (not_le.mpr h1lt)]
            rcases hg with ⟨ht, _⟩ | ⟨_, hlt⟩
            · simp [hb] at ht
            · linarith
          · unfold OMA.S_mo_90464.closer at hcl
            rw [if_pos hsum] at hcl
            have hle : p.1 ≤ p.2 := hcl ▸ le_max_left p.1 p.2
            have hb : OMA.S_mo_90464.altThreshold p.2 = false := by
              unfold OMA.S_mo_90464.altThreshold; rw [if_neg (not_le.mpr h2lt)]
            rcases hg with ⟨ht, _⟩ | ⟨_, hlt⟩
            · simp [hb] at ht
            · linarith
        · -- p.1 < 1/2 < p.2: Bob always wins regardless of a'
          rcases ha'.2.1 p with h | h
          · left
            refine ⟨h, Or.inr ⟨?_, by linarith⟩⟩
            unfold OMA.S_mo_90464.altThreshold; rw [if_neg (not_le.mpr h1lt)]
          · right
            refine ⟨h, Or.inl ⟨?_, by linarith⟩⟩
            unfold OMA.S_mo_90464.altThreshold; rw [if_pos h2gt.le]
        · -- p.2 < 1/2 < p.1: Bob always wins regardless of a'
          rcases ha'.2.1 p with h | h
          · left
            refine ⟨h, Or.inl ⟨?_, by linarith⟩⟩
            unfold OMA.S_mo_90464.altThreshold; rw [if_pos h1gt.le]
          · right
            refine ⟨h, Or.inr ⟨?_, by linarith⟩⟩
            unfold OMA.S_mo_90464.altThreshold; rw [if_neg (not_le.mpr h2lt)]
        · -- Both > 1/2: impossible for p ∈ winSet closer altThreshold
          exfalso
          have hsum : ¬ (p.1 + p.2 ≤ 1) := by linarith
          rcases hp with ⟨hcl, hg⟩ | ⟨hcl, hg⟩
          · unfold OMA.S_mo_90464.closer at hcl
            rw [if_neg hsum] at hcl
            have hle : p.1 ≤ p.2 := hcl ▸ min_le_right p.1 p.2
            have hb : OMA.S_mo_90464.altThreshold p.1 = true := by
              unfold OMA.S_mo_90464.altThreshold; rw [if_pos h1gt.le]
            rcases hg with ⟨_, hlt⟩ | ⟨hf, _⟩
            · linarith
            · simp [hb] at hf
          · unfold OMA.S_mo_90464.closer at hcl
            rw [if_neg hsum] at hcl
            have hle : p.2 ≤ p.1 := hcl ▸ min_le_left p.1 p.2
            have hb : OMA.S_mo_90464.altThreshold p.2 = true := by
              unfold OMA.S_mo_90464.altThreshold; rw [if_pos h2gt.le]
            rcases hg with ⟨_, hlt⟩ | ⟨hf, _⟩
            · linarith
            · simp [hb] at hf
      unfold OMA.S_mo_90464.winningProbability
      rw [← measure_diff_null hN]
      exact measure_mono hsub
    · -- Bob's optimality: winningProbability closer b' is constant over all measurable b'
      intro b' hb'
      rw [OMA.S_mo_90464.winningProbability_closer_const b' hb',
        OMA.S_mo_90464.winningProbability_closer_const OMA.S_mo_90464.altThreshold
          OMA.S_mo_90464.measurable_altThreshold]
  · right
    refine ⟨1 / 2, by norm_num, ?_⟩
    unfold OMA.S_mo_90464.altThreshold OMA.S_mo_90464.threshold
    norm_num
