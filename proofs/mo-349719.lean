import OMAStatements.S_mo_349719

-- Problem: mo-349719 (statement written in this run, statements/mo-349719.lean)
-- Credit: @julianibarz

namespace OMA.Mo349719
open Matrix MeasureTheory OMA.S_mo_349719
open scoped Matrix.Norms.Elementwise ENNReal

abbrev I := Fin 5
abbrev M := Matrix I I ℝ
abbrev G := Matrix.orthogonalGroup I ℝ

lemma orthRows (U : G) : (U : M) * (U : M)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff I ℝ).mp U.property

lemma orthCols (U : G) : (U : M)ᵀ * (U : M) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' I ℝ).mp U.property

lemma rowSquares (U : G) (i : I) : ∑ j, (U.val i j)^2 = 1 := by
  have h := congrFun (congrFun (orthRows U) i) i
  simpa [Matrix.mul_apply, pow_two] using h

lemma absEntry (U : G) (i j : I) : |U.val i j| ≤ 1 := by
  have h : (U.val i j)^2 ≤ ∑ k, (U.val i k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (U.val i k)) (Finset.mem_univ j)
  rw [rowSquares] at h
  have hp := abs_nonneg (U.val i j)
  have he := sq_abs (U.val i j)
  nlinarith

lemma offEntry {σ : I → ℝ} {U V : G} {r : ℝ} (hr : 0 ≤ r)
    (h : f σ U V ≤ r^2) {i j : I} (hij : i ≠ j) : |A σ U V i j| ≤ r := by
  have hi : (∑ k : I, if i ≠ k then (A σ U V i k)^2 else 0) ≤ f σ U V := by
    unfold f
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro k _
    apply Finset.sum_nonneg
    intro l _
    split <;> positivity
  have hj : (if i ≠ j then (A σ U V i j)^2 else 0) ≤
      ∑ k : I, if i ≠ k then (A σ U V i k)^2 else 0 :=
    by
      apply Finset.single_le_sum _ (Finset.mem_univ j)
      intro k _
      split <;> positivity
  rw [if_pos hij] at hj
  have hs := (hj.trans hi).trans h
  nlinarith [sq_abs (A σ U V i j), abs_nonneg (A σ U V i j)]

lemma absSum {q : I → ℝ} {c : ℝ} (h : ∀ i, |q i| ≤ c) :
    |∑ i, q i| ≤ 5 * c := by
  calc
    |∑ i, q i| ≤ ∑ i, |q i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, c := Finset.sum_le_sum (fun i _ => h i)
    _ = 5 * c := by simp

lemma absA {σ : I → ℝ} (hσ : ∀ j, |σ j| ≤ 1) (U V : G) (i j : I) :
    |A σ U V i j| ≤ 5 := by
  unfold A
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal]
  apply (absSum (c := 1) ?_).trans_eq (mul_one _)
  intro k
  simp only [abs_mul]
  have h₁ : |U.val i k| * |σ k| ≤ 1 :=
    (mul_le_mul (absEntry U i k) (hσ k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa using mul_le_mul h₁ (absEntry V j k) (abs_nonneg _) zero_le_one

lemma offGram {B : M} {r : ℝ} (hr : 0 ≤ r) (hB : ∀ i j, |B i j| ≤ 5)
    (hoff : ∀ i j, i ≠ j → |B i j| ≤ r) {i j : I} (hij : i ≠ j) :
    |(B * Bᵀ) i j| ≤ 25*r := by
  rw [Matrix.mul_apply]
  calc
    |∑ k, B i k * Bᵀ k j| ≤ 5 * (5*r) := absSum fun k => by
      rw [Matrix.transpose_apply, abs_mul]
      by_cases hik : i = k
      · have hjk : j ≠ k := fun e => hij (hik.trans e.symm)
        exact mul_le_mul (hB i k) (hoff j k hjk) (abs_nonneg _) (by norm_num)
      · rw [mul_comm (5 : ℝ) r]
        exact mul_le_mul (hoff i k hik) (hB j k) (abs_nonneg _) hr
    _ = 25*r := by ring

lemma gramA (σ : I → ℝ) (U V : G) :
    A σ U V * (A σ U V)ᵀ = U.val * diagonal (fun i => (σ i)^2) * U.valᵀ := by
  have hdiag : diagonal σ * diagonal σ = diagonal (fun i => (σ i)^2) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_apply, pow_two]
    split <;> simp_all
  have ht : (diagonal σ)ᵀ = diagonal σ := by simp
  simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, ht]
  calc
    _ = U.val * diagonal σ * (V.valᵀ * V.val) * diagonal σ * U.valᵀ := by simp [mul_assoc]
    _ = _ := by rw [orthCols, mul_one, mul_assoc U.val, hdiag]

lemma transposeA (σ : I → ℝ) (U V : G) : (A σ U V)ᵀ = A σ V U := by
  simp [A, Matrix.transpose_mul, mul_assoc]

-- The rows of U are approximate eigenvectors of the diagonal matrix of squared singular values.
lemma eigenError (U : G) (d : I → ℝ) (B : M) (hB : B = U.val * diagonal d * U.valᵀ)
    {r : ℝ} (hr : 0 ≤ r) (hoff : ∀ i j, i ≠ j → |B i j| ≤ 25*r) (i j : I) :
    |(d j - B i i) * U.val i j| ≤ 125 * r := by
  have heq : B * U.val = U.val * diagonal d := by
    rw [hB, mul_assoc (U.val * diagonal d), orthCols, mul_one]
  have he := congrFun (congrFun heq i) j
  rw [Matrix.mul_apply, Matrix.mul_diagonal, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at he
  have hs : (d j - B i i) * U.val i j = ∑ k ∈ (Finset.univ.erase i), B i k * U.val k j := by
    linarith
  rw [hs]
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase i, |B i k * U.val k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.univ.erase i, (25*r) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      simpa using mul_le_mul (hoff i k (Finset.ne_of_mem_erase hk).symm)
        (absEntry U k j) (abs_nonneg _) (by positivity : 0 ≤ 25*r)
    _ ≤ ∑ _k : I, (25*r) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simp; ring

lemma largeRowEntry (U : G) (i : I) : ∃ j, (1:ℝ)/3 ≤ |U.val i j| := by
  by_contra! h
  have hs : ∑ j, (U.val i j)^2 ≤ ∑ _j : I, (1/9:ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    nlinarith [sq_abs (U.val i j), abs_nonneg (U.val i j), h j,
      mul_nonneg (show 0 ≤ 1/3 - |U.val i j| by linarith [h j])
        (show 0 ≤ 1/3 + |U.val i j| by positivity)]
  rw [rowSquares] at hs
  norm_num at hs
-- A pattern records the dominant column and its sign in each row.
abbrev Pattern := I → I × Bool

def patternMatrix (p : Pattern) : M := of fun i j =>
  if j = (p i).1 then (if (p i).2 then 1 else -1) else 0

-- A spectral gap makes every other entry in a row small.
lemma nearPattern (U : G) (d : I → ℝ) (B : M) (hB : B = U.val * diagonal d * U.valᵀ)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hrδ : 750*r ≤ δ)
    (hgap : ∀ j k, j ≠ k → δ ≤ |d j - d k|)
    (hoff : ∀ i j, i ≠ j → |B i j| ≤ 25*r) :
    ∃ p : Pattern, ‖U.val - patternMatrix p‖ ≤ (1250/δ)*r := by
  classical
  choose j hj using largeRowEntry U
  let p : Pattern := fun i => (j i, decide (0 ≤ U.val i (j i)))
  refine ⟨p, (Matrix.norm_le_iff (by positivity)).mpr ?_⟩
  have hjB (i : I) : |d (j i) - B i i| ≤ 375*r := by
    have h := eigenError U d B hB hr hoff i (j i)
    rw [abs_mul] at h
    have hm := mul_le_mul_of_nonneg_left (hj i) (abs_nonneg (d (j i) - B i i))
    linarith
  have hother (i k : I) (hk : k ≠ j i) : |U.val i k| ≤ (250/δ)*r := by
    have hs := hgap k (j i) hk
    have ht := abs_sub_le (d k) (B i i) (d (j i))
    rw [abs_sub_comm (B i i) (d (j i))] at ht
    have hlow : δ/2 ≤ |d k - B i i| := by linarith [hjB i]
    have he := eigenError U d B hB hr hoff i k
    rw [abs_mul] at he
    have hm := mul_le_mul_of_nonneg_right hlow (abs_nonneg (U.val i k))
    have hb : |U.val i k| * δ ≤ 250*r := by linarith
    calc
      |U.val i k| ≤ (250*r)/δ := (le_div_iff₀ hδ).mpr hb
      _ = (250/δ)*r := by ring
  intro i k
  change |U.val i k - patternMatrix p i k| ≤ _
  by_cases hk : k = j i
  · subst k
    have hsum : 1 - (U.val i (j i))^2 =
        ∑ k ∈ Finset.univ.erase (j i), (U.val i k)^2 := by
      have he := rowSquares U i
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (j i))] at he
      linarith
    have habs : 1 - |U.val i (j i)| ≤ 1 - (U.val i (j i))^2 := by
      nlinarith [sq_abs (U.val i (j i)), absEntry U i (j i),
        abs_nonneg (U.val i (j i)),
        mul_nonneg (sub_nonneg.mpr (absEntry U i (j i))) (abs_nonneg (U.val i (j i)))]
    have hsq : ∀ k : I, k ≠ j i → (U.val i k)^2 ≤ (250/δ)*r := by
      intro k hne
      nlinarith [hother i k hne, sq_abs (U.val i k),
        mul_nonneg (sub_nonneg.mpr (absEntry U i k)) (abs_nonneg (U.val i k))]
    have hsum' : (∑ k ∈ Finset.univ.erase (j i), (U.val i k)^2) ≤ (1250/δ)*r := by
      calc
        _ ≤ ∑ _k ∈ Finset.univ.erase (j i), (250/δ)*r :=
          Finset.sum_le_sum fun k hk => hsq k (Finset.ne_of_mem_erase hk)
        _ ≤ ∑ _k : I, (250/δ)*r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
        _ = _ := by simp; ring
    have signEq : |U.val i (j i) - patternMatrix p i (j i)| = 1 - |U.val i (j i)| := by
      by_cases hsign : 0 ≤ U.val i (j i)
      · have hu : U.val i (j i) ≤ 1 := (le_abs_self _).trans (absEntry U i (j i))
        simp [patternMatrix, p, hsign, abs_of_nonneg hsign, abs_of_nonpos (sub_nonpos.mpr hu)]
      · have hu : -1 ≤ U.val i (j i) := by
          linarith [neg_le_abs (U.val i (j i)), absEntry U i (j i)]
        simp [patternMatrix, p, hsign, abs_of_neg (lt_of_not_ge hsign), add_comm]
        linarith
    rw [signEq]
    exact habs.trans (hsum ▸ hsum')
  · simp only [patternMatrix, Matrix.of_apply, p, if_neg hk, sub_zero]
    calc
      _ ≤ (250/δ)*r := hother i k hk
      _ ≤ _ := by gcongr; norm_num

lemma distinctControl {σ : I → ℝ} (hσ : ∀ j, |σ j| ≤ 1) (U V : G)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hrδ : 750*r ≤ δ)
    (hgap : ∀ j k, j ≠ k → δ ≤ |(σ j)^2 - (σ k)^2|)
    (hf : f σ U V ≤ r^2) :
    (∃ p : Pattern, ‖U.val - patternMatrix p‖ ≤ (1250/δ)*r) ∧
    (∃ p : Pattern, ‖V.val - patternMatrix p‖ ≤ (1250/δ)*r) := by
  constructor
  · exact nearPattern U _ _ (gramA σ U V) hr hδ hrδ hgap
      (fun i j hij => offGram hr (absA hσ U V) (fun _ _ h => offEntry hr hf h) hij)
  · apply nearPattern V _ _ (gramA σ V U) hr hδ hrδ hgap
    intro i j hij
    apply offGram hr (absA hσ V U) _ hij
    intro k l hkl
    rw [← transposeA]
    exact offEntry hr hf hkl.symm

open Set Filter

instance : CompactSpace G := isCompact_iff_compactSpace.mp (by
  have hc : IsClosed (↑(Matrix.orthogonalGroup I ℝ) : Set M) := by
    convert isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
      (continuous_const (y := (1 : M))) using 1
    ext X
    exact Matrix.mem_orthogonalGroup_iff I ℝ
  apply (isCompact_closedBall (0 : M) 1).of_isClosed_subset hc
  intro X hX
  let U : G := ⟨X, hX⟩
  exact Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    exact absEntry U i j))

instance : SecondCountableTopology M := by
  change SecondCountableTopology (I → I → ℝ)
  infer_instance

instance : SecondCountableTopology G :=
  TopologicalSpace.Subtype.secondCountableTopology (↑(Matrix.orthogonalGroup I ℝ) : Set M)

noncomputable def fullCompact : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

noncomputable def haar : Measure G := Measure.haarMeasure fullCompact

instance : IsProbabilityMeasure haar :=
  ⟨Measure.haarMeasure_self (K₀ := fullCompact)⟩

instance : haar.IsHaarMeasure :=
  inferInstanceAs ((Measure.haarMeasure fullCompact).IsHaarMeasure)

noncomputable def bal : I → ℝ := fun _ => 1 / Real.sqrt 5

lemma balNonneg (i : I) : 0 ≤ bal i := by
  unfold bal
  positivity

lemma balLe (i : I) : bal i ≤ 1 := by
  have h : 1 ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  exact (div_le_iff₀ (by positivity : 0 < Real.sqrt 5)).2 (by simp)

lemma balA (U V : G) : A bal U V = bal 0 • (U.val * V.valᵀ) := by
  have h : diagonal bal = bal 0 • (1 : M) := by
    ext i j
    by_cases h : i = j <;> simp [bal, h]
  simp [A, h]

lemma normMulLeft (V : G) (B : M) : ‖V.val * B‖ ≤ 5 * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Real.norm_eq_abs, Matrix.mul_apply]
  apply absSum
  intro k
  rw [abs_mul]
  have hb : |B k j| ≤ ‖B‖ := (Matrix.norm_le_iff (norm_nonneg B)).mp le_rfl k j
  simpa using mul_le_mul (absEntry V i k) hb (abs_nonneg _) zero_le_one

lemma balSmall {U V : G} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖U.val - V.val‖ ≤ r / 25) :
    f bal U V ≤ r^2 := by
  have heq : A bal U V - bal 0 • (1 : M) =
      bal 0 • ((U.val - V.val) * V.valᵀ) := by
    rw [balA, ← smul_sub, sub_mul, orthRows]
  have hentry : ∀ i j, i ≠ j → |A bal U V i j| ≤ r/5 := by
    intro i j hij
    have he := congrFun (congrFun heq i) j
    change A bal U V i j - bal 0 * (1 : M) i j =
      bal 0 * ((U.val - V.val) * V.valᵀ) i j at he
    rw [Matrix.one_apply_ne hij, mul_zero, sub_zero, Matrix.mul_apply] at he
    have hb : ∀ k, |(U.val - V.val) i k * V.valᵀ k j| ≤ r/25 := by
      intro k
      have hn : |(U.val - V.val) i k| ≤ r/25 :=
        (Matrix.norm_le_iff (by positivity)).mp h i k
      rw [abs_mul, Matrix.transpose_apply]
      simpa using mul_le_mul hn (absEntry V j k) (abs_nonneg _) (by positivity : 0 ≤ r/25)
    rw [he, abs_mul, abs_of_nonneg (balNonneg _)]
    calc
      _ ≤ 1 * (5 * (r/25)) :=
        mul_le_mul (balLe _) (absSum hb) (abs_nonneg _) zero_le_one
      _ = r/5 := by ring
  unfold f
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, (r/5)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split
      · rename_i hij
        have h := hentry i j hij
        nlinarith [sq_abs (A bal U V i j),
          mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r/5 + |A bal U V i j| by positivity)]
      · positivity
    _ = _ := by simp; ring

lemma contF (σ : I → ℝ) : Continuous (fun p : G × G => f σ p.1 p.2) := by
  have hc₁ : Continuous (fun p : G × G => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hc₂ : Continuous (fun p : G × G => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hA : Continuous (fun p : G × G => A σ p.1 p.2) :=
    (hc₁.matrix_mul continuous_const).matrix_mul hc₂.matrix_transpose
  unfold f
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  by_cases h : i ≠ j
  · simp only [if_pos h]
    exact (hA.matrix_elem i j).pow 2
  · simp only [if_neg h]
    exact continuous_const

def event (σ : I → ℝ) (t : ℝ) : Set (G × G) := {p | f σ p.1 p.2 ≤ t}

noncomputable def cdf (μ : Measure G) (σ : I → ℝ) (t : ℝ) : ℝ :=
  (μ.prod μ).real (event σ t)

lemma measurableEvent (σ : I → ℝ) (t : ℝ) : MeasurableSet (event σ t) :=
  (contF σ).measurable measurableSet_Iic

lemma cdfPos (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (σ : I → ℝ) {t : ℝ} (ht : 0 < t) : 0 < cdf μ σ t := by
  have hz : f σ (1 : G) 1 = 0 := by
    simp only [f, A]
    have h : ((1 : G) : M) = 1 := rfl
    simp only [h, Matrix.transpose_one, one_mul, mul_one]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i hij
      simp [Matrix.diagonal_apply_ne _ hij]
    · rfl
  have hopen : IsOpen {p : G × G | f σ p.1 p.2 < t} :=
    isOpen_Iio.preimage (contF σ)
  have hne : ({p : G × G | f σ p.1 p.2 < t} : Set (G × G)).Nonempty :=
    ⟨(1,1), by simpa only [mem_ofPred_eq, hz]⟩
  have hpos : 0 < (μ.prod μ) (event σ t) :=
    (hopen.measure_pos (μ.prod μ) hne).trans_le (measure_mono fun p hp => (show f σ p.1 p.2 < t from hp).le)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

-- Translate the cell to a neighborhood of each fixed V and apply left invariance.
lemma smallDiameterMass (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r : ℝ} (hr : 0 ≤ r) (C : Set G)
    (hC : ∀ U ∈ C, ∀ V ∈ C, ‖U.val - V.val‖ ≤ r/125) :
    μ C ≤ (μ.prod μ) (event bal (r^2)) := by
  rcases C.eq_empty_or_nonempty with h | ⟨center, hcenter⟩
  · simp [h]
  have hfiber (V : G) : μ C ≤ μ ((fun U => (U,V)) ⁻¹' event bal (r^2)) := by
    have hm : μ ((fun U => (V * center⁻¹) * U) ⁻¹'
          ((fun U => (U,V)) ⁻¹' event bal (r^2))) =
          μ ((fun U => (U,V)) ⁻¹' event bal (r^2)) :=
      (measurePreserving_mul_left μ _).measure_preimage
        ((measurableEvent _ _).preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
    rw [← hm]
    apply measure_mono
    intro U hU
    have hU' : U ∈ C := by simpa only using hU
    have hsub : (((V * center⁻¹) * U : G) : M) - V.val =
        (V * center⁻¹ : G).val * (U.val - center.val) := by
      rw [mul_sub]
      have h : ((V * center⁻¹ : G).val : M) * center.val = V.val :=
        congrArg Subtype.val (by simp [mul_assoc] : V * center⁻¹ * center = V)
      rw [h]
      rfl
    apply balSmall hr
    rw [hsub]
    calc
      _ ≤ 5 * ‖U.val - center.val‖ := normMulLeft _ _
      _ ≤ 5 * (r/125) := by gcongr; exact hC U hU' center hcenter
      _ = r/25 := by ring
  rw [Measure.prod_apply_symm (measurableEvent _ _)]
  calc
    μ C = ∫⁻ _ : G, μ C ∂μ := by simp
    _ ≤ _ := lintegral_mono hfiber


-- Rescaling the neighborhoods gives a common finite cover for every positive radius.
lemma productBound (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (σ : I → ℝ) (hσ : ∀ i, |σ i| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j k, j ≠ k → δ ≤ |(σ j)^2 - (σ k)^2|) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → 750*r ≤ δ →
      cdf μ σ (r^2) ≤ C * (cdf μ bal (r^2))^2 := by
  classical
  let K : ℝ := 1250 / δ
  obtain ⟨S, hS, cover⟩ := (Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : M) K).totallyBounded) (1/250) (by norm_num)
  let : Fintype S := hS.fintype
  let P := Pattern × S
  refine ⟨(Fintype.card P : ℝ)^2, ?_⟩
  intro r hr hrδ
  let cell (p : P) : Set G := {U | r⁻¹ • (U.val - patternMatrix p.1) ∈
    Metric.ball (p.2 : M) (1/250)}
  let basin : Set G := ⋃ p : P, cell p
  have cellBound (p : P) : μ (cell p) ≤ (μ.prod μ) (event bal (r^2)) := by
    apply smallDiameterMass μ hr.le
    intro U hU V hV
    change dist (r⁻¹ • (U.val - patternMatrix p.1)) (p.2 : M) < 1/250 at hU
    change dist (r⁻¹ • (V.val - patternMatrix p.1)) (p.2 : M) < 1/250 at hV
    have htri := dist_triangle (r⁻¹ • (U.val - patternMatrix p.1)) (p.2 : M)
      (r⁻¹ • (V.val - patternMatrix p.1))
    rw [dist_comm (p.2 : M), dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr] at htri
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 125)).2
    have hu : ‖U.val - V.val‖ / r ≤ 1/125 := by
      rw [div_eq_inv_mul]
      linarith
    have hv := (div_le_iff₀ hr).1 hu
    linarith
  have massBound : μ basin ≤ (Fintype.card P : ℝ≥0∞) * (μ.prod μ) (event bal (r^2)) := by
    calc
      _ ≤ ∑' p : P, μ (cell p) := measure_iUnion_le cell
      _ ≤ ∑ p : P, (μ.prod μ) (event bal (r^2)) := by
        rw [tsum_fintype]
        exact Finset.sum_le_sum (fun p _ => cellBound p)
      _ = _ := by simp [nsmul_eq_mul]
  have hbasin (U : G) (p : Pattern)
      (hU : ‖U.val - patternMatrix p‖ ≤ K*r) : U ∈ basin := by
    have hmem : r⁻¹ • (U.val - patternMatrix p) ∈ Metric.closedBall (0 : M) K := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hr, ← div_eq_inv_mul]
      exact (div_le_iff₀ hr).2 hU
    obtain ⟨a, ha⟩ := mem_iUnion.mp (cover hmem)
    obtain ⟨haS, ha⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨(p, ⟨a, haS⟩), ha⟩
  have hsub : event σ (r^2) ⊆ basin ×ˢ basin := by
    intro p hp
    rcases distinctControl hσ p.1 p.2 hr.le hδ hrδ hgap hp with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨hbasin _ u hu, hbasin _ v hv⟩
  have he : (μ.prod μ) (event σ (r^2)) ≤
      ((Fintype.card P : ℝ≥0∞) * (μ.prod μ) (event bal (r^2)))^2 := by
    refine (measure_mono hsub).trans ?_
    rw [Measure.prod_prod, pow_two]
    exact mul_le_mul' massBound massBound
  have heReal := ENNReal.toReal_mono (by finiteness) he
  simpa only [cdf, measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, mul_pow] using heReal

-- The conjectured doubling-ratio inequality bounds the CDF ratio along a decreasing dyadic sequence.
lemma comparison (a b : ℝ → ℝ) (ha : ∀ t > 0, 0 < a t)
    (hb : ∀ t > 0, 0 < b t) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ < 1/2)
    (h : ∀ t, 0 < t → t < 1/2 → a (2*t)/a t ≤ b (2*t)/b t) :
    ∀ n : ℕ, a t₀ / b t₀ ≤ a (t₀*(1/2)^n) / b (t₀*(1/2)^n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let t := t₀ * (1/2)^n
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' : t ≤ t₀ := by
      dsimp [t]
      exact mul_le_of_le_one_right ht₀.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hh := h (t/2) (by positivity) (by linarith)
    rw [show 2*(t/2) = t by ring] at hh
    apply ih.trans
    rw [pow_succ]
    have he : t₀ * ((1/2)^n * (1/2)) = t/2 := by dsimp [t]; ring
    rw [he]
    change a t / b t ≤ a (t/2) / b (t/2)
    apply (div_le_div_iff₀ (hb _ ht) (hb _ (by positivity))).2
    have hcross := (div_le_div_iff₀ (ha _ (by positivity)) (hb _ (by positivity))).1 hh
    linarith only [hcross]

noncomputable def planarRotation (x : Ioo (-1 : ℝ) 1) : G := by
  let a : ℝ := x
  let b : ℝ := Real.sqrt (1-a^2)
  have hab : a^2 + b^2 = 1 := by
    have ha : |a| ≤ 1 := abs_le.mpr ⟨x.property.1.le, x.property.2.le⟩
    have h : 0 ≤ 1-a^2 := by
      nlinarith [sq_abs a, mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1+|a| by positivity)]
    dsimp [b]
    rw [Real.sq_sqrt h]
    ring
  refine ⟨!![a,-b,0,0,0; b,a,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1], ?_⟩
  apply (Matrix.mem_orthogonalGroup_iff I ℝ).mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> nlinarith only [hab]

instance : Infinite G := by
  let : Infinite (Ioo (-1 : ℝ) 1) := (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).to_subtype
  apply Infinite.of_injective planarRotation
  intro x y h
  exact Subtype.ext (congrArg (fun U : G => U.val 0 0) h)

lemma singletonMass (μ : Measure G) [μ.IsHaarMeasure] (x : G) :
    μ {x} = μ {(1 : G)} := by
  have he : (fun y : G => x * y) ⁻¹' {x} = {(1 : G)} := by
    ext y
    change x * y = x ↔ y = 1
    simp
  simpa only [he] using
    ((measurePreserving_mul_left μ x).measure_preimage (measurableSet_singleton x).nullMeasurableSet).symm

instance (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] : NullSingletonClass μ := by
  constructor
  intro x
  rw [singletonMass μ]
  by_contra hn
  let z := Infinite.natEmbedding G
  have hd : Pairwise (Function.onFun Disjoint (fun k : ℕ => ({z k} : Set G))) := by
    intro i j hij
    simpa using (fun h : z i = z j => hij (z.injective h))
  have he : μ (⋃ k : ℕ, ({z k} : Set G)) = ⊤ := by
    rw [measure_iUnion hd (fun _ => measurableSet_singleton _)]
    simp_rw [singletonMass μ]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hn
  exact measure_ne_top μ _ he

lemma finiteDiagonal : ({W : G | ∀ i j, i ≠ j → W.val i j = 0} : Set G).Finite := by
  classical
  apply Set.Finite.of_injOn (f := fun W : G => W.val) (t := range patternMatrix)
    _ (fun _ _ _ _ h => Subtype.ext h) (Set.finite_range _)
  intro W hW
  refine ⟨fun i => (i, decide (0 ≤ W.val i i)), ?_⟩
  ext i j
  by_cases hij : j = i
  · subst j
    have hs := rowSquares W i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hW i j hj.symm]; ring) (by simp)] at hs
    have hv : W.val i i = 1 ∨ W.val i i = -1 := by
      apply mul_eq_zero.mp (show (W.val i i - 1) * (W.val i i + 1) = 0 by nlinarith) |>.imp
      · intro h
        linarith
      · intro h
        linarith
    rcases hv with hv | hv <;> simp [patternMatrix, hv]
  · simp [patternMatrix, hij, hW i j (Ne.symm hij)]

-- For fixed V, only finitely many U make the balanced product diagonal.
lemma zeroBalanced (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    (μ.prod μ) (event bal 0) = 0 := by
  rw [Measure.prod_apply_symm (measurableEvent _ _)]
  trans ∫⁻ _ : G, (0 : ℝ≥0∞) ∂μ
  · apply lintegral_congr
    intro V
    apply Set.Finite.measure_zero
    apply finiteDiagonal.of_injOn (f := fun U : G => U * V⁻¹) _
      (fun _ _ _ _ h => mul_right_cancel h)
    intro U hU i j hij
    have hf : f bal U V ≤ (0 : ℝ)^2 := by simpa [event] using hU
    have h := offEntry (by norm_num) hf hij
    have hzero : A bal U V i j = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [balA] at hzero
    change bal 0 * (U * V⁻¹ : G).val i j = 0 at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by unfold bal; positivity)
  · simp

lemma balancedTendsToZero (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => cdf μ bal (t*(1/2)^n)) atTop (nhds 0) := by
  let s (n : ℕ) := event bal (t*(1/2)^n)
  have htend : Tendsto (fun n : ℕ => t*(1/2)^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).const_mul t
  have hs : Antitone s := by
    intro i j hij p hp
    exact (show f bal p.1 p.2 ≤ t*(1/2)^j from hp).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) ht.le)
  have he : (⋂ n, s n) = event bal 0 := by
    ext p
    constructor
    · intro hp
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n => mem_iInter.mp hp n
    · intro hp
      exact mem_iInter.mpr fun n =>
        (show f bal p.1 p.2 ≤ 0 from hp).trans (by positivity)
  have h := tendsto_measure_iInter_atTop (μ := μ.prod μ)
    (s := s) (fun _ => (measurableEvent _ _).nullMeasurableSet) hs ⟨0, measure_ne_top _ _⟩
  rw [he, zeroBalanced μ] at h
  simpa only [Function.comp_def, cdf, s, measureReal_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

noncomputable def unequal (i : I) : ℝ := (5 - (i.val : ℝ)) / Real.sqrt 55

lemma unequalPos (i : I) : 0 ≤ unequal i := by
  have h : (i.val : ℝ) < 5 := by exact_mod_cast i.isLt
  exact div_nonneg (by linarith) (Real.sqrt_nonneg _)

lemma unequalAnti : Antitone unequal := by
  intro i j hij
  unfold unequal
  exact div_le_div_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hij) _) (Real.sqrt_nonneg _)

lemma unequalSquares : ∑ i, (unequal i)^2 = 1 := by
  simp only [unequal, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 55)]
  norm_num [Fin.sum_univ_succ]

lemma unequalEntry (i : I) : |unequal i| ≤ 1 := by
  rw [abs_of_nonneg (unequalPos i)]
  have h : unequal i ^ 2 ≤ ∑ j, unequal j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (unequal j)) (Finset.mem_univ i)
  rw [unequalSquares] at h
  nlinarith [unequalPos i]

lemma unequalGap (i j : I) (h : i ≠ j) : (1:ℝ)/55 ≤ |unequal i^2 - unequal j^2| := by
  simp only [unequal, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 55)]
  fin_cases i <;> fin_cases j <;> (first | exact (h rfl).elim | norm_num)
end OMA.Mo349719

open OMA.S_mo_349719 OMA.Mo349719 MeasureTheory Filter

-- Use a strictly decreasing normalized spectrum in dimension five.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349719.main) := by
  intro h
  have hr : ∀ t : ℝ, 0 < t → t < 1/2 →
      cdf haar unequal (2*t) / cdf haar unequal t ≤ cdf haar bal (2*t) / cdf haar bal t := by
    intro t ht ht'
    have hh := h 5 (by norm_num) haar t ht ht' unequal unequalAnti unequalPos unequalSquares
    have hb : (fun _ : I => 1 / Real.sqrt ((5 : ℕ) : ℝ)) = bal := by ext i; norm_num [bal]
    simpa only [hb, g, cdf, measureReal_def, event] using hh
  let t₀ : ℝ := (1 / 50000)^2
  have ht₀ : 0 < t₀ := by norm_num [t₀]
  have ht₁ : t₀ < 1/2 := by norm_num [t₀]
  obtain ⟨C, hC⟩ := productBound haar unequal unequalEntry (by norm_num) unequalGap
  have hc := comparison (cdf haar unequal) (cdf haar bal)
    (fun _ ht => cdfPos haar unequal ht) (fun _ ht => cdfPos haar bal ht) ht₀ ht₁ hr
  have hle (n : ℕ) : cdf haar unequal t₀ / cdf haar bal t₀ ≤ C * cdf haar bal (t₀*(1/2)^n) := by
    let t := t₀*(1/2)^n
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' : t ≤ t₀ := by
      dsimp [t]
      exact mul_le_of_le_one_right ht₀.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hs : Real.sqrt t ≤ 1/50000 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, ht'⟩
    have hs' : 750 * Real.sqrt t ≤ 1/55 := by linarith
    have hh := hC (Real.sqrt t) (Real.sqrt_pos.2 ht) hs'
    rw [hsq] at hh
    change _ ≤ C * cdf haar bal t
    exact (hc n).trans ((div_le_iff₀ (cdfPos haar bal ht)).2 (by
      simpa only [pow_two, mul_assoc] using hh))
  have htend := (balancedTendsToZero haar ht₀).const_mul C
  have hzero : cdf haar unequal t₀ / cdf haar bal t₀ ≤ 0 := by
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using htend) hle
  exact (not_le_of_gt (div_pos (cdfPos haar unequal ht₀) (cdfPos haar bal ht₀))) hzero
