import OMAStatements.S_mo_408526

namespace OMA.X_mo_408526

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_408526

abbrev State := ℝ × Bool × Bool

noncomputable def quantile (b x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then -b else if x ≤ 3 / 4 then 0 else b

lemma quantile_mono {b : ℝ} (hb : 0 ≤ b) : Monotone (quantile b) := by
  intro x y hxy
  simp only [quantile]
  split_ifs <;> linarith

noncomputable def atomicLaw (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (-b) +
    ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 4) • Measure.dirac b

lemma map_constant_on (b c : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (hc : ∀ x ∈ s, quantile b x = c) :
    (volume.restrict s).map (quantile b) = volume s • Measure.dirac c := by
  have he : quantile b =ᵐ[volume.restrict s] fun _ => c := (ae_restrict_mem hs).mono hc
  rw [Measure.map_congr he, Measure.map_const, Measure.restrict_apply_univ]

lemma law (b : ℝ) (hb : 0 ≤ b) : qlaw (quantile b) = atomicLaw b := by
  let A := Icc (0 : ℝ) (1 / 4)
  let B := Ioc (1 / 4 : ℝ) (3 / 4)
  let C := Ioc (3 / 4 : ℝ) 1
  have hA : MeasurableSet A := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Ioc
  have hC : MeasurableSet C := measurableSet_Ioc
  have h₁ : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    have hx' : x ≤ 1 / 4 := hx.2
    have hy' : 1 / 4 < x := hy.1
    linarith
  have h₂ : Disjoint (A ∪ B) C := by
    rw [disjoint_left]
    intro x hx hy
    have hy' : 3 / 4 < x := hy.1
    rcases hx with hx | hx
    · have hx' : x ≤ 1 / 4 := hx.2
      linarith
    · exact (not_lt_of_ge hx.2) hy'
  have hu : Icc (0 : ℝ) 1 = (A ∪ B) ∪ C := by
    ext x
    simp only [A, B, C, mem_Icc, mem_Ioc, mem_union]
    constructor
    · intro hx
      rcases le_or_gt x (1 / 4) with h | h
      · exact Or.inl (Or.inl ⟨hx.1, h⟩)
      rcases le_or_gt x (3 / 4) with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr ⟨h', hx.2⟩
    · rintro ((h | h) | h) <;> constructor <;> linarith [h.1, h.2]
  have ha : ∀ x ∈ A, quantile b x = -b := by
    intro x hx
    exact if_pos hx.2
  have hbb : ∀ x ∈ B, quantile b x = 0 := by
    intro x hx
    exact (if_neg (not_le_of_gt hx.1)).trans (if_pos hx.2)
  have hc : ∀ x ∈ C, quantile b x = b := by
    intro x hx
    have hx' : 3 / 4 < x := hx.1
    exact (if_neg (by linarith)).trans (if_neg (not_le_of_gt hx'))
  have hmeas := (quantile_mono hb).measurable
  rw [qlaw, hu, Measure.restrict_union h₂ hC, Measure.restrict_union h₁ hB,
    Measure.map_add _ _ hmeas, Measure.map_add _ _ hmeas,
    map_constant_on b (-b) hA ha, map_constant_on b 0 hB hbb, map_constant_on b b hC hc]
  norm_num [A, B, C, atomicLaw, Real.volume_Icc, Real.volume_Ioc]

noncomputable def zeroCell (y z : Bool) : Measure State :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (0, y, z)

noncomputable def pairCell (b : ℝ) (y z : Bool) : Measure State :=
  ENNReal.ofReal (1 / 8) • Measure.dirac (-b, y, z) +
    ENNReal.ofReal (1 / 8) • Measure.dirac (b, y, z)

noncomputable def joint : Measure State :=
  zeroCell true true + pairCell 1 true false + pairCell 2 false true + zeroCell false false

lemma eighths : ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) = ENNReal.ofReal (1 / 4) := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma quarters : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma halves : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma scaledLaw (b : ℝ) :
    ENNReal.ofReal (1 / 4 + 1 / 4) • atomicLaw b =
      ENNReal.ofReal (1 / 8) • Measure.dirac (-b) +
        ENNReal.ofReal (1 / 4) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 8) • Measure.dirac b := by
  simp only [atomicLaw, smul_add, smul_smul,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1 / 4)]
  norm_num

lemma restrict_atom (ω : State) (test : State → Bool) (t : Bool) :
    (Measure.dirac ω).restrict {u | test u = t} =
      if test ω = t then Measure.dirac ω else 0 := by
  by_cases h : test ω = t
  · rw [if_pos h]
    exact Measure.restrict_eq_self_of_ae_mem (by simpa [ae_dirac_eq] using h)
  · rw [if_neg h, Measure.restrict_eq_zero]
    simp [Measure.dirac_apply, h]

lemma isJoint : IsJoint (1 / 4) (1 / 4) (1 / 4) (1 / 4)
    (quantile 1) (quantile 2) (quantile 2) (quantile 1) joint := by
  classical
  refine ⟨⟨?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [joint, zeroCell, pairCell, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, eighths]
    calc
      _ = (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4)) +
          (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4)) := by ac_rfl
      _ = 1 := by rw [quarters, halves]
  · simp [joint, zeroCell, pairCell, Measure.add_apply, Measure.smul_apply]
  · simpa [joint, zeroCell, pairCell, Measure.add_apply, Measure.smul_apply] using eighths
  · simpa [joint, zeroCell, pairCell, Measure.add_apply, Measure.smul_apply] using eighths
  · simp [joint, zeroCell, pairCell, Measure.add_apply, Measure.smul_apply]
  all_goals
    rw [law _ (by norm_num), scaledLaw]
    simp [joint, zeroCell, pairCell, Measure.restrict_add, Measure.restrict_smul, restrict_atom,
      Measure.map_add _ _ measurable_fst] <;> ac_rfl

lemma qint_neg (b a c : ℝ) (hac : a ≤ c) (hc : c ≤ 1 / 4) :
    (∫ x in a..c, quantile b x) = (c - a) * (-b) := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hac (g := fun _ => -b),
    intervalIntegral.integral_const, smul_eq_mul]
  intro x hx
  exact if_pos (hx.2.le.trans hc)

lemma qint_mid (b a c : ℝ) (hac : a ≤ c) (ha : 1 / 4 ≤ a) (hc : c ≤ 3 / 4) :
    (∫ x in a..c, quantile b x) = 0 := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hac (g := fun _ => 0), intervalIntegral.integral_zero]
  intro x hx
  exact (if_neg (not_le_of_gt (ha.trans_lt hx.1))).trans (if_pos (hx.2.le.trans hc))

lemma qint_pos (b a c : ℝ) (hac : a ≤ c) (ha : 3 / 4 ≤ a) :
    (∫ x in a..c, quantile b x) = (c - a) * b := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hac (g := fun _ => b),
    intervalIntegral.integral_const, smul_eq_mul]
  intro x hx
  have h : 3 / 4 < x := ha.trans_lt hx.1
  exact (if_neg (by linarith)).trans (if_neg (not_le_of_gt h))

lemma qint_mean (b : ℝ) (hb : 0 ≤ b) : (∫ x in (0 : ℝ)..1, quantile b x) = 0 := by
  have hi (a c : ℝ) : IntervalIntegrable (quantile b) volume a c :=
    (quantile_mono hb).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 / 4)) (hi (3 / 4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) (3 / 4)),
    qint_neg b 0 (1 / 4) (by norm_num) le_rfl,
    qint_mid b (1 / 4) (3 / 4) (by norm_num) le_rfl le_rfl,
    qint_pos b (3 / 4) 1 (by norm_num) le_rfl]
  ring

lemma qint_bottom (b : ℝ) (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..(1 / 2), quantile b x) = -b / 4 := by
  have hi (a c : ℝ) : IntervalIntegrable (quantile b) volume a c :=
    (quantile_mono hb).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) (1 / 2)),
    qint_neg b 0 (1 / 4) (by norm_num) le_rfl,
    qint_mid b (1 / 4) (1 / 2) (by norm_num) le_rfl (by norm_num)]
  ring

lemma qint_top (b : ℝ) (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..(1 / 2), quantile b (1 - x)) = b / 4 := by
  have hi (a c : ℝ) : IntervalIntegrable (quantile b) volume a c :=
    (quantile_mono hb).intervalIntegrable
  rw [intervalIntegral.integral_comp_sub_left]
  norm_num only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (1 / 2) (3 / 4)) (hi (3 / 4) 1),
    qint_mid b (1 / 2) (3 / 4) (by norm_num) (by norm_num) le_rfl,
    qint_pos b (3 / 4) 1 (by norm_num) le_rfl]
  ring

def atoms (b : ℝ) : Set ℝ := {-b, 0, b}

lemma law_support (b : ℝ) (hb : 0 ≤ b) (μ : Measure State) (test : State → Bool)
    (h : (μ.restrict {ω | test ω = true}).map Prod.fst =
      ENNReal.ofReal (1 / 4 + 1 / 4) • qlaw (quantile b)) :
    ∀ᵐ ω ∂μ, test ω = true → ω.1 ∈ atoms b := by
  classical
  have ha : MeasurableSet (atoms b) := by
    exact ((Set.finite_singleton b).insert (0 : ℝ) |>.insert (-b)).measurableSet
  have hz := congrArg (fun m : Measure ℝ => m (atoms b)ᶜ) h
  change ((μ.restrict {ω | test ω = true}).map Prod.fst) (atoms b)ᶜ =
    (ENNReal.ofReal (1 / 4 + 1 / 4) • qlaw (quantile b)) (atoms b)ᶜ at hz
  rw [Measure.map_apply measurable_fst ha.compl,
    Measure.restrict_apply (measurable_fst ha.compl), law b hb, scaledLaw] at hz
  have hbad : μ (Prod.fst ⁻¹' (atoms b)ᶜ ∩ {ω | test ω = true}) = 0 := by
    simpa [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, indicator_apply, atoms] using hz
  have hset : {ω : State | ¬ (test ω = true → ω.1 ∈ atoms b)} =
      Prod.fst ⁻¹' (atoms b)ᶜ ∩ {ω | test ω = true} := by
    ext ω
    simp [Classical.not_imp, and_comm]
  rw [ae_iff, hset]
  exact hbad

lemma expectation_zero (μ : Measure State)
    (h : IsJoint (1 / 4) (1 / 4) (1 / 4) (1 / 4)
      (quantile 1) (quantile 2) (quantile 2) (quantile 1) μ) :
    expXYZ 1 0 1 0 μ = 0 := by
  have hy := law_support 1 (by norm_num) μ (fun ω => ω.2.1) h.2.2.2.2.2.1
  have hz := law_support 2 (by norm_num) μ (fun ω => ω.2.2) h.2.2.2.2.2.2.2.1
  have he : (fun ω : State => ω.1 * (if ω.2.1 then (1 : ℝ) else 0) *
      (if ω.2.2 then (1 : ℝ) else 0)) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hy, hz] with ω hωy hωz
    by_cases y : ω.2.1 = true <;> by_cases z : ω.2.2 = true
    · have h₁ := hωy y
      have h₂ := hωz z
      norm_num [atoms] at h₁ h₂
      have hx : ω.1 = 0 := by
        rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;> linarith
      simp [y, z, hx]
    all_goals simp [y, z]
  unfold expXYZ
  rw [integral_congr_ae he, integral_zero]

lemma positive_bound :
    0 < bound 1 0 1 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4)
      (quantile 1) (quantile 2) (quantile 2) (quantile 1) := by
  have hm₁ := qint_mean 1 (by norm_num)
  have hm₂ := qint_mean 2 (by norm_num)
  have hb₁ := qint_bottom 1 (by norm_num)
  have hb₂ := qint_bottom 2 (by norm_num)
  have ht₁ := qint_top 1 (by norm_num)
  have ht₂ := qint_top 2 (by norm_num)
  norm_num [bound, hm₁, hm₂, hb₁, hb₂, ht₁, ht₂, lt_min_iff]

end OMA.X_mo_408526

open OMA.X_mo_408526
open OMA.S_mo_408526

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408526.main) := by
  intro claim
  have hm₁ := quantile_mono (by norm_num : (0 : ℝ) ≤ 1)
  have hm₂ := quantile_mono (by norm_num : (0 : ℝ) ≤ 2)
  have h := claim 1 0 1 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4)
    (quantile 1) (quantile 2) (quantile 2) (quantile 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hm₁ hm₂ hm₂ hm₁ hm₁.intervalIntegrable hm₂.intervalIntegrable hm₂.intervalIntegrable
    hm₁.intervalIntegrable ⟨joint, isJoint⟩
  obtain ⟨μ, hμ, he⟩ := h.1
  rw [expectation_zero μ hμ] at he
  exact (ne_of_gt positive_bound) he
