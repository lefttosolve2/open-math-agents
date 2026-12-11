import OMAStatements.S_mo_161475
import Mathlib

open MeasureTheory Filter Topology Set

namespace OMA.P_mo_161475

open OMA.S_mo_161475

section LinftyTools

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private abbrev X (μ : Measure Ω) := Lp ℝ ⊤ μ

private lemma norm_eq_eLpNormEssSup (x : X μ) :
    ‖x‖ = (eLpNormEssSup (x : Ω → ℝ) μ).toReal := by
  rw [Lp.norm_def, eLpNorm_exponent_top]

private lemma ae_abs_le_norm (x : X μ) : ∀ᵐ ω ∂μ, |x ω| ≤ ‖x‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (x : Ω → ℝ)) (μ := μ)] with ω hω
  have htop : eLpNormEssSup (x : Ω → ℝ) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]
    exact Lp.eLpNorm_ne_top x
  rw [norm_eq_eLpNormEssSup]
  have h1 := ENNReal.toReal_mono htop hω
  simpa [Real.norm_eq_abs] using h1

private lemma norm_le_of_ae_abs_le {x : X μ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ ω ∂μ, |x ω| ≤ C) : ‖x‖ ≤ C := by
  rw [norm_eq_eLpNormEssSup]
  have h1 : eLpNormEssSup (x : Ω → ℝ) μ ≤ ENNReal.ofReal C :=
    eLpNormEssSup_le_of_ae_bound (by simpa [Real.norm_eq_abs] using h)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal hC] at h2

private lemma ae_le_iff {x y : X μ} : x ≤ y ↔ ∀ᵐ ω ∂μ, x ω ≤ y ω :=
  AEEqFun.coeFn_le.symm

private lemma smul_le_smul_of_nonneg' {r : ℝ} (hr : 0 ≤ r) {x y : X μ} (hxy : x ≤ y) :
    r • x ≤ r • y := by
  rw [ae_le_iff] at hxy ⊢
  filter_upwards [Lp.coeFn_smul r x, Lp.coeFn_smul r y, hxy] with ω h1 h2 hle
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hle hr

private lemma smul_nonneg' {r : ℝ} (hr : 0 ≤ r) {x : X μ} (hx : 0 ≤ x) :
    (0 : X μ) ≤ r • x := by
  simpa using smul_le_smul_of_nonneg' hr hx

private lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → X μ) :
    ((∑ i ∈ s, f i : X μ) : Ω → ℝ) =ᵐ[μ] fun ω => ∑ i ∈ s, (f i : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ ⊤ μ] with ω h0
    rw [h0, Pi.zero_apply]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω ha hih
    rw [ha, Pi.add_apply, hih]

private lemma memLp_of_bound' {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) : MemLp f ⊤ μ :=
  memLp_top_of_bound hf C (by simpa [Real.norm_eq_abs] using hC)

private lemma toLp_norm_le {f : Ω → ℝ} (hf : MemLp f ⊤ μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ ω ∂μ, |f ω| ≤ C) : ‖hf.toLp f‖ ≤ C := by
  refine norm_le_of_ae_abs_le hC ?_
  filter_upwards [hf.coeFn_toLp, h] with ω hω hle
  rwa [hω]

private noncomputable def ind {A : Set Ω} (hA : MeasurableSet A) : X μ :=
  (memLp_of_bound' ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator hA) 1
    (Eventually.of_forall fun ω => by by_cases h : ω ∈ A <;> simp [h])).toLp
    (A.indicator fun _ => (1 : ℝ))

private lemma ind_coeFn {A : Set Ω} (hA : MeasurableSet A) :
    (ind (μ := μ) hA : Ω → ℝ) =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) :=
  MemLp.coeFn_toLp _

private lemma ind_norm_le {A : Set Ω} (hA : MeasurableSet A) : ‖ind (μ := μ) hA‖ ≤ 1 :=
  toLp_norm_le _ zero_le_one (Eventually.of_forall fun ω => by by_cases h : ω ∈ A <;> simp [h])

private lemma ind_nonneg {A : Set Ω} (hA : MeasurableSet A) : (0 : X μ) ≤ ind hA := by
  rw [ae_le_iff]
  filter_upwards [Lp.coeFn_zero ℝ ⊤ μ, ind_coeFn hA] with ω h0 h1
  rw [h0, Pi.zero_apply, h1]
  by_cases h : ω ∈ A <;> simp [h]

private lemma ind_mono {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : ind (μ := μ) hA ≤ ind hB := by
  rw [ae_le_iff]
  filter_upwards [ind_coeFn hA, ind_coeFn hB] with ω h1 h2
  rw [h1, h2]
  by_cases h : ω ∈ A
  · simp [h, hAB h]
  · by_cases h' : ω ∈ B <;> simp [h, h']

private lemma ind_empty : ind (μ := μ) MeasurableSet.empty = 0 := by
  apply Lp.ext
  filter_upwards [ind_coeFn MeasurableSet.empty, Lp.coeFn_zero ℝ ⊤ μ] with ω h1 h0
  rw [h1, h0, Pi.zero_apply]; simp

private lemma ind_union_disjoint {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) : ind (μ := μ) (hA.union hB) = ind hA + ind hB := by
  apply Lp.ext
  filter_upwards [ind_coeFn (hA.union hB), Lp.coeFn_add (ind hA) (ind hB),
    ind_coeFn hA, ind_coeFn hB] with ω hu hadd ha hb
  rw [hu, hadd, Pi.add_apply, ha, hb]
  exact congrFun (Set.indicator_union_of_disjoint hdisj (fun _ => (1 : ℝ))) ω

private lemma ind_union_le {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ind (μ := μ) (hA.union hB) ≤ ind hA + ind hB := by
  rw [ae_le_iff]
  filter_upwards [ind_coeFn (hA.union hB), Lp.coeFn_add (ind hA) (ind hB),
    ind_coeFn hA, ind_coeFn hB] with ω hu ha h1 h2
  rw [hu, ha, Pi.add_apply, h1, h2]
  by_cases hω1 : ω ∈ A <;> by_cases hω2 : ω ∈ B <;> simp [hω1, hω2]

private lemma ind_sdiff {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hBA : B ⊆ A) : ind (μ := μ) (hA.diff hB) = ind hA - ind hB := by
  have hunion : (A \ B) ∪ B = A := Set.sdiff_union_of_subset hBA
  have h1 : ind (μ := μ) ((hA.diff hB).union hB) = ind (hA.diff hB) + ind hB :=
    ind_union_disjoint (hA.diff hB) hB Set.disjoint_sdiff_left
  have h2 : ind (μ := μ) ((hA.diff hB).union hB) = ind hA := by
    apply Lp.ext
    filter_upwards [ind_coeFn ((hA.diff hB).union hB), ind_coeFn hA] with ω ha hb
    rw [ha, hb, hunion]
  rw [h2] at h1
  exact eq_sub_of_add_eq h1.symm

private lemma ind_biUnion_finset {ι : Type*} (s : Finset ι) {A : ι → Set Ω}
    (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hdisj : (s : Set ι).PairwiseDisjoint A) :
    ind (μ := μ) (Finset.measurableSet_biUnion s hA) =
      ∑ i ∈ s.attach, ind (hA i.1 i.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.attach_empty, Finset.sum_empty]
    apply Lp.ext
    filter_upwards [ind_coeFn (Finset.measurableSet_biUnion ∅ hA),
      Lp.coeFn_zero ℝ ⊤ μ] with ω h1 h0
    rw [h1, h0, Pi.zero_apply]; simp
  | @insert a s has ih =>
    have hAs : ∀ i ∈ s, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hdisj_s : (s : Set ι).PairwiseDisjoint A :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hdisj_a : Disjoint (A a) (⋃ i ∈ s, A i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => has (h ▸ hi))
    have h1 := ind_union_disjoint (μ := μ) (hA a (Finset.mem_insert_self a s))
      (Finset.measurableSet_biUnion s hAs) hdisj_a
    have h2 : ind (μ := μ) (Finset.measurableSet_biUnion (insert a s) hA) =
        ind (hA a (Finset.mem_insert_self a s)) + ind (Finset.measurableSet_biUnion s hAs) := by
      rw [← h1]
      apply Lp.ext
      filter_upwards [ind_coeFn (Finset.measurableSet_biUnion (insert a s) hA),
        ind_coeFn ((hA a (Finset.mem_insert_self a s)).union
          (Finset.measurableSet_biUnion s hAs))] with ω hx hy
      rw [hx, hy]
      congr 1
      ext ω'
      simp
    rw [h2, ih hAs hdisj_s]
    have hsum : ∑ i ∈ (insert a s).attach, ind (μ := μ) (hA i.1 i.2) =
        ind (hA a (Finset.mem_insert_self a s)) + ∑ i ∈ s.attach, ind (hAs i.1 i.2) := by
      let emb : {x // x ∈ s} ↪ {x // x ∈ insert a s} :=
        ⟨fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
          fun ⟨x, _⟩ ⟨y, _⟩ h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h⟩
      have heq : (insert a s).attach = insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map emb) := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, Subtype.mk.injEq,
          true_iff]
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨x, hxs⟩, trivial, rfl⟩
      rw [heq, Finset.sum_insert]
      · simp [emb]
      · intro hmem
        rcases Finset.mem_map.mp hmem with ⟨⟨x, hxs⟩, _, hx⟩
        have : x = a := congrArg Subtype.val hx
        exact has (this ▸ hxs)
    exact hsum.symm

private noncomputable def oneLp : X μ := ind MeasurableSet.univ

private lemma oneLp_coeFn : (oneLp (μ := μ) : Ω → ℝ) =ᵐ[μ] fun _ => 1 := by
  dsimp only [oneLp]
  filter_upwards [ind_coeFn MeasurableSet.univ] with ω hω
  simpa using hω

private lemma abs_le_norm_smul_one (x : X μ) :
    -(‖x‖ • oneLp) ≤ x ∧ x ≤ ‖x‖ • oneLp := by
  constructor
  · rw [ae_le_iff]
    filter_upwards [Lp.coeFn_neg (‖x‖ • oneLp), Lp.coeFn_smul ‖x‖ oneLp, oneLp_coeFn,
      ae_abs_le_norm x] with ω hneg hsmul hone hle
    rw [hneg, Pi.neg_apply, hsmul, Pi.smul_apply, smul_eq_mul, hone, mul_one]
    exact (abs_le.mp hle).1
  · rw [ae_le_iff]
    filter_upwards [Lp.coeFn_smul ‖x‖ oneLp, oneLp_coeFn, ae_abs_le_norm x] with ω hsmul hone hle
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hone, mul_one]
    exact (abs_le.mp hle).2

private noncomputable def absLp (x : X μ) : X μ :=
  (memLp_of_bound' (Lp.aestronglyMeasurable x).norm ‖x‖
    (by filter_upwards [ae_abs_le_norm x] with ω hω; simpa using hω)).toLp _

private noncomputable def posPart (x : X μ) : X μ :=
  (memLp_of_bound' ((Lp.aestronglyMeasurable x).sup (aestronglyMeasurable_const (b := (0 : ℝ)))) ‖x‖
    (by
      filter_upwards [ae_abs_le_norm x] with ω hω
      change |max (x ω) 0| ≤ ‖x‖
      have h0 : 0 ≤ max (x ω) 0 := le_max_right _ _
      rw [abs_of_nonneg h0]
      exact max_le (le_trans (le_abs_self _) hω) (norm_nonneg x))).toLp (fun ω => max (x ω) 0)

private noncomputable def negPart (x : X μ) : X μ := posPart (-x)

private lemma absLp_coeFn (x : X μ) : (absLp x : Ω → ℝ) =ᵐ[μ] fun ω => |x ω| :=
  MemLp.coeFn_toLp _

private lemma posPart_coeFn (x : X μ) : (posPart x : Ω → ℝ) =ᵐ[μ] fun ω => max (x ω) 0 :=
  MemLp.coeFn_toLp _

private lemma negPart_coeFn (x : X μ) : (negPart x : Ω → ℝ) =ᵐ[μ] fun ω => max (-x ω) 0 := by
  dsimp only [negPart]
  filter_upwards [posPart_coeFn (-x), Lp.coeFn_neg x] with ω h1 h2
  rw [h1, h2, Pi.neg_apply]

private lemma posPart_nonneg (x : X μ) : 0 ≤ posPart x := by
  rw [ae_le_iff]
  filter_upwards [Lp.coeFn_zero ℝ ⊤ μ, posPart_coeFn x] with ω h0 h1
  rw [h0, Pi.zero_apply, h1]; exact le_max_right _ _

private lemma negPart_nonneg (x : X μ) : 0 ≤ negPart x := posPart_nonneg (-x)

private lemma posPart_sub_negPart (x : X μ) : posPart x - negPart x = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (posPart x) (negPart x), posPart_coeFn x,
    negPart_coeFn x] with ω hs hp hn
  rw [hs, Pi.sub_apply, hp, hn]
  rcases le_total (x ω) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

private lemma posPart_add_negPart (x : X μ) : posPart x + negPart x = absLp x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (posPart x) (negPart x), posPart_coeFn x,
    negPart_coeFn x, absLp_coeFn x] with ω ha hp hn habs
  rw [ha, Pi.add_apply, hp, hn, habs]
  rcases le_total (x ω) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring

private lemma absLp_norm (x : X μ) : ‖absLp x‖ = ‖x‖ := by
  apply le_antisymm
  · refine norm_le_of_ae_abs_le (norm_nonneg x) ?_
    filter_upwards [absLp_coeFn x, ae_abs_le_norm x] with ω ha hle
    rw [ha, abs_abs]; exact hle
  · refine norm_le_of_ae_abs_le (norm_nonneg (absLp x)) ?_
    filter_upwards [absLp_coeFn x, ae_abs_le_norm (absLp x)] with ω ha hle
    rw [ha, abs_abs] at hle; exact hle

private lemma absLp_of_nonneg {x : X μ} (hx : 0 ≤ x) : absLp x = x := by
  apply Lp.ext
  filter_upwards [absLp_coeFn x, Lp.coeFn_zero ℝ ⊤ μ, ae_le_iff.mp hx] with ω ha h0 hle
  rw [h0, Pi.zero_apply] at hle
  rw [ha, abs_of_nonneg hle]

private lemma posPart_of_nonneg {x : X μ} (hx : 0 ≤ x) : posPart x = x := by
  apply Lp.ext
  filter_upwards [posPart_coeFn x, Lp.coeFn_zero ℝ ⊤ μ, ae_le_iff.mp hx] with ω hp h0 hle
  rw [h0, Pi.zero_apply] at hle
  rw [hp, max_eq_left hle]

private lemma negPart_of_nonneg {x : X μ} (hx : 0 ≤ x) : negPart x = 0 := by
  apply Lp.ext
  filter_upwards [negPart_coeFn x, Lp.coeFn_zero ℝ ⊤ μ, ae_le_iff.mp hx] with ω hn h0 hle
  rw [h0, Pi.zero_apply] at hle
  rw [hn, h0, Pi.zero_apply, max_eq_right (by linarith)]

private lemma norm_le_of_le_abs {x y : X μ} (h1 : -y ≤ x) (h2 : x ≤ y) : ‖x‖ ≤ ‖y‖ := by
  refine norm_le_of_ae_abs_le (norm_nonneg y) ?_
  filter_upwards [ae_le_iff.mp h1, ae_le_iff.mp h2, Lp.coeFn_neg y, ae_abs_le_norm y] with
    ω hle1 hle2 hneg hyn
  rw [hneg, Pi.neg_apply] at hle1
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp hyn).1, (abs_le.mp hyn).2],
    by linarith [(abs_le.mp hyn).1, (abs_le.mp hyn).2]⟩

private lemma riesz_decomp {x₁ x₂ y : X μ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hlo : -(x₁ + x₂) ≤ y) (hhi : y ≤ x₁ + x₂) :
    ∃ y₁ y₂ : X μ, y = y₁ + y₂ ∧ -x₁ ≤ y₁ ∧ y₁ ≤ x₁ ∧ -x₂ ≤ y₂ ∧ y₂ ≤ x₂ := by
  have hm : AEStronglyMeasurable (fun ω => max (-x₁ ω) (min (x₁ ω) (y ω))) μ :=
    (Lp.aestronglyMeasurable x₁).neg.sup ((Lp.aestronglyMeasurable x₁).inf (Lp.aestronglyMeasurable y))
  have hmem : MemLp (fun ω => max (-x₁ ω) (min (x₁ ω) (y ω))) ⊤ μ := by
    refine memLp_of_bound' hm ‖x₁‖ ?_
    filter_upwards [ae_le_iff.mp hx₁, Lp.coeFn_zero ℝ ⊤ μ, ae_abs_le_norm x₁] with ω hx1 h0 hbn
    rw [h0, Pi.zero_apply] at hx1
    rw [abs_le]
    have h1 : -x₁ ω ≤ max (-x₁ ω) (min (x₁ ω) (y ω)) := le_max_left _ _
    have h2 : max (-x₁ ω) (min (x₁ ω) (y ω)) ≤ x₁ ω :=
      max_le (by linarith) (min_le_left _ _)
    exact ⟨by linarith [(abs_le.mp hbn).1, (abs_le.mp hbn).2],
      by linarith [(abs_le.mp hbn).1, (abs_le.mp hbn).2]⟩
  let y₁ : X μ := hmem.toLp _
  let y₂ : X μ := y - y₁
  refine ⟨y₁, y₂, by simp [y₂], ?_, ?_, ?_, ?_⟩
  · rw [ae_le_iff]
    filter_upwards [Lp.coeFn_neg x₁, hmem.coeFn_toLp] with ω hneg hy1
    rw [hneg, Pi.neg_apply, hy1]; exact le_max_left _ _
  · rw [ae_le_iff]
    filter_upwards [ae_le_iff.mp hx₁, Lp.coeFn_zero ℝ ⊤ μ, hmem.coeFn_toLp] with ω hx1 h0 hy1
    rw [h0, Pi.zero_apply] at hx1; rw [hy1]
    exact max_le (by linarith) (min_le_left _ _)
  · rw [ae_le_iff]
    filter_upwards [Lp.coeFn_neg x₂, Lp.coeFn_sub y y₁, hmem.coeFn_toLp,
      ae_le_iff.mp hlo, Lp.coeFn_neg (x₁ + x₂), Lp.coeFn_add x₁ x₂,
      ae_le_iff.mp hx₁, ae_le_iff.mp hx₂, Lp.coeFn_zero ℝ ⊤ μ] with
      ω hneg2 hsub hy1 hloω hneg12 hadd12 hx1ω hx2ω h0
    rw [h0, Pi.zero_apply] at hx1ω hx2ω
    rw [hneg12, Pi.neg_apply, hadd12, Pi.add_apply] at hloω
    rw [hneg2, Pi.neg_apply, hsub, Pi.sub_apply, hy1]
    rcases le_total (y ω) (-x₁ ω) with h | h
    · have : max (-x₁ ω) (min (x₁ ω) (y ω)) = -x₁ ω :=
        max_eq_left (min_le_right _ _ |>.trans h)
      linarith
    · rcases le_total (y ω) (x₁ ω) with h' | h'
      · have : max (-x₁ ω) (min (x₁ ω) (y ω)) = y ω := by
          rw [min_eq_right h', max_eq_right h]
        linarith
      · have : max (-x₁ ω) (min (x₁ ω) (y ω)) = x₁ ω := by
          rw [min_eq_left h', max_eq_right (by linarith)]
        linarith
  · rw [ae_le_iff]
    filter_upwards [Lp.coeFn_sub y y₁, hmem.coeFn_toLp,
      ae_le_iff.mp hhi, Lp.coeFn_add x₁ x₂,
      ae_le_iff.mp hx₁, ae_le_iff.mp hx₂, Lp.coeFn_zero ℝ ⊤ μ] with
      ω hsub hy1 hhiω hadd12 hx1ω hx2ω h0
    rw [h0, Pi.zero_apply] at hx1ω hx2ω
    rw [hadd12, Pi.add_apply] at hhiω
    rw [hsub, Pi.sub_apply, hy1]
    rcases le_total (y ω) (-x₁ ω) with h | h
    · have : max (-x₁ ω) (min (x₁ ω) (y ω)) = -x₁ ω :=
        max_eq_left (min_le_right _ _ |>.trans h)
      linarith
    · rcases le_total (y ω) (x₁ ω) with h' | h'
      · have : max (-x₁ ω) (min (x₁ ω) (y ω)) = y ω := by
          rw [min_eq_right h', max_eq_right h]
        linarith
      · have : max (-x₁ ω) (min (x₁ ω) (y ω)) = x₁ ω := by
          rw [min_eq_left h', max_eq_right (by linarith)]
        linarith

/-- Pointwise multiplication operator `mulLp y : X μ →L[ℝ] X μ`. -/
private noncomputable def mulLpFun (y x : X μ) : X μ :=
  (memLp_of_bound' ((Lp.aestronglyMeasurable y).mul (Lp.aestronglyMeasurable x)) (‖y‖ * ‖x‖)
    (by
      filter_upwards [ae_abs_le_norm y, ae_abs_le_norm x] with ω hy hx
      change |y ω * x ω| ≤ ‖y‖ * ‖x‖
      rw [abs_mul]
      exact mul_le_mul hy hx (abs_nonneg _) (norm_nonneg y))).toLp (fun ω => y ω * x ω)

private lemma mulLpFun_coeFn (y x : X μ) :
    (mulLpFun y x : Ω → ℝ) =ᵐ[μ] fun ω => y ω * x ω :=
  MemLp.coeFn_toLp _

private lemma mulLpFun_norm_le (y x : X μ) : ‖mulLpFun y x‖ ≤ ‖y‖ * ‖x‖ := by
  refine norm_le_of_ae_abs_le (mul_nonneg (norm_nonneg y) (norm_nonneg x)) ?_
  filter_upwards [mulLpFun_coeFn y x, ae_abs_le_norm y, ae_abs_le_norm x] with ω hm hy hx
  rw [hm, abs_mul]
  exact mul_le_mul hy hx (abs_nonneg _) (norm_nonneg y)

private noncomputable def mulLp (y : X μ) : X μ →L[ℝ] X μ :=
  LinearMap.mkContinuous
    { toFun := mulLpFun y
      map_add' := fun x₁ x₂ => by
        apply Lp.ext
        filter_upwards [mulLpFun_coeFn y (x₁ + x₂), Lp.coeFn_add x₁ x₂,
          Lp.coeFn_add (mulLpFun y x₁) (mulLpFun y x₂),
          mulLpFun_coeFn y x₁, mulLpFun_coeFn y x₂] with ω h12 ha hadd h1 h2
        rw [h12, ha, Pi.add_apply, hadd, Pi.add_apply, h1, h2]; ring
      map_smul' := fun r x => by
        apply Lp.ext
        filter_upwards [mulLpFun_coeFn y (r • x), Lp.coeFn_smul r x,
          Lp.coeFn_smul r (mulLpFun y x), mulLpFun_coeFn y x] with ω hr hs1 hs2 h1
        simp only [RingHom.id_apply]
        rw [hr, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul, h1]; ring }
    ‖y‖
    (mulLpFun_norm_le y)

private lemma mulLp_coeFn (y x : X μ) : (mulLp y x : Ω → ℝ) =ᵐ[μ] fun ω => y ω * x ω :=
  mulLpFun_coeFn y x

private lemma mulLp_norm_le (y x : X μ) : ‖mulLp y x‖ ≤ ‖y‖ * ‖x‖ :=
  mulLpFun_norm_le y x

private lemma mulLp_comm (y x : X μ) : mulLp y x = mulLp x y := by
  apply Lp.ext
  filter_upwards [mulLp_coeFn y x, mulLp_coeFn x y] with ω h1 h2
  rw [h1, h2, mul_comm]

private lemma mulLp_oneLp (x : X μ) : mulLp oneLp x = x := by
  apply Lp.ext
  filter_upwards [mulLp_coeFn oneLp x, oneLp_coeFn] with ω h1 h2
  rw [h1, h2, one_mul]

private lemma mulLp_add_left (y₁ y₂ x : X μ) :
    mulLp (y₁ + y₂) x = mulLp y₁ x + mulLp y₂ x := by
  rw [mulLp_comm, map_add, mulLp_comm x y₁, mulLp_comm x y₂]

private lemma mulLp_smul_left (r : ℝ) (y x : X μ) :
    mulLp (r • y) x = r • mulLp y x := by
  rw [mulLp_comm, map_smul, mulLp_comm x y]

private lemma mulLp_comp {y z : X μ} : (mulLp y).comp (mulLp z) = mulLp (mulLp y z) := by
  apply ContinuousLinearMap.ext
  intro x
  change mulLp y (mulLp z x) = mulLp (mulLp y z) x
  apply Lp.ext
  filter_upwards [mulLp_coeFn y (mulLp z x), mulLp_coeFn z x,
    mulLp_coeFn (mulLp y z) x, mulLp_coeFn y z] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_assoc]

private lemma mulLp_ind_inter {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    mulLp (ind (μ := μ) hA) (ind hB) = ind (hA.inter hB) := by
  apply Lp.ext
  filter_upwards [mulLp_coeFn (ind hA) (ind hB), ind_coeFn hA, ind_coeFn hB,
    ind_coeFn (hA.inter hB)] with ω hm ha hb hab
  rw [hm, ha, hb, hab]
  by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]

private lemma absLp_mulLp_le {y x : X μ} : absLp (mulLp y x) ≤ ‖x‖ • absLp y := by
  rw [ae_le_iff]
  filter_upwards [absLp_coeFn (mulLp y x), mulLp_coeFn y x,
    Lp.coeFn_smul ‖x‖ (absLp y), absLp_coeFn y, ae_abs_le_norm x] with ω ha hm hs hay hx
  rw [ha, hm, abs_mul, hs, Pi.smul_apply, smul_eq_mul, hay, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Simple-function approximation of `0 ≤ x ≤ ind hR` in `L^∞(μ)`. -/
private lemma simple_approx_nonneg {R : Set Ω} (hR : MeasurableSet R) {x : X μ}
    (hx0 : 0 ≤ x) (hxR : x ≤ ind hR) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (E : Fin m → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (c : Fin m → ℝ),
      (∀ i, E i ⊆ R) ∧ Pairwise (fun i j => Disjoint (E i) (E j)) ∧
      (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
      ‖x - ∑ i : Fin m, c i • ind (hE i)‖ ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : (0 : ℝ) < 1 / ε := by positivity
    linarith
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hinv_le : 1 / (N : ℝ) ≤ ε := by
    have := (div_lt_iff₀ hε).mp hN
    exact (div_le_iff₀ hN').mpr (by linarith)
  let f : Ω → ℝ := (Lp.aestronglyMeasurable x).mk x
  have hf_meas : Measurable f := (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable
  have hf_ae : (x : Ω → ℝ) =ᵐ[μ] f := (Lp.aestronglyMeasurable x).ae_eq_mk
  -- Partition R into N measurable level sets E i for i : Fin N
  let E : Fin N → Set Ω := fun i =>
    R ∩ ({ω | (i.1 : ℝ) / (N : ℝ) ≤ f ω} ∩
      if i.1 + 1 < N then {ω | f ω < ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)} else Set.univ)
  have hE_meas : ∀ i : Fin N, MeasurableSet (E i) := by
    intro i
    refine hR.inter ((measurableSet_le measurable_const hf_meas).inter ?_)
    split_ifs
    · exact measurableSet_lt hf_meas measurable_const
    · exact MeasurableSet.univ
  have hE_sub : ∀ i : Fin N, E i ⊆ R := fun _ => inter_subset_left
  have hE_disj : Pairwise (fun i j : Fin N => Disjoint (E i) (E j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hi_lt : i.1 + 1 < N := lt_of_le_of_lt hlt j.2
      have h1 : f ω < ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by simpa [E, hi_lt] using hωi.2.2
      have h2 : (j.1 : ℝ) / (N : ℝ) ≤ f ω := hωj.2.1
      have h3 : ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (j.1 : ℝ) / (N : ℝ) := by
        gcongr; exact_mod_cast hlt
      linarith
    · have hj_lt : j.1 + 1 < N := lt_of_le_of_lt hgt i.2
      have h1 : f ω < ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by simpa [E, hj_lt] using hωj.2.2
      have h2 : (i.1 : ℝ) / (N : ℝ) ≤ f ω := hωi.2.1
      have h3 : ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (i.1 : ℝ) / (N : ℝ) := by
        gcongr; exact_mod_cast hgt
      linarith
  let c : Fin N → ℝ := fun i => (i.1 : ℝ) / (N : ℝ)
  have hc_bnd : ∀ i : Fin N, 0 ≤ c i ∧ c i ≤ 1 := by
    intro i
    refine ⟨by positivity, (div_le_one hN').mpr (by exact_mod_cast le_of_lt i.2)⟩
  refine ⟨N, E, hE_meas, c, hE_sub, hE_disj, hc_bnd, ?_⟩
  -- Compare x and ∑ c i • ind (hE i) a.e.
  have hsum_ae : (((∑ i : Fin N, c i • ind (μ := μ) (hE_meas i)) : X μ) : Ω → ℝ) =ᵐ[μ]
      fun ω => ∑ i : Fin N, c i * (E i).indicator (fun _ => (1 : ℝ)) ω := by
    have h1 : ∀ i : Fin N, ((c i • ind (μ := μ) (hE_meas i) : X μ) : Ω → ℝ) =ᵐ[μ]
        fun ω => c i * (E i).indicator (fun _ => (1 : ℝ)) ω := fun i => by
      filter_upwards [Lp.coeFn_smul (c i) (ind (hE_meas i)), ind_coeFn (hE_meas i)] with ω hs hi
      rw [hs, Pi.smul_apply, smul_eq_mul, hi]
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin N, ((c i • ind (μ := μ) (hE_meas i) : X μ) : Ω → ℝ) ω =
        c i * (E i).indicator (fun _ => (1 : ℝ)) ω := ae_all_iff.mpr h1
    filter_upwards [coeFn_finset_sum Finset.univ (fun i : Fin N => c i • ind (μ := μ) (hE_meas i)),
      hall] with ω hs ha
    rw [hs]
    exact Finset.sum_congr rfl fun i _ => ha i
  refine norm_le_of_ae_abs_le hε.le ?_
  filter_upwards [Lp.coeFn_sub x (∑ i : Fin N, c i • ind (hE_meas i)), hsum_ae,
    hf_ae, ae_le_iff.mp hx0, Lp.coeFn_zero ℝ ⊤ μ, ae_le_iff.mp hxR, ind_coeFn hR] with
    ω hsub hs hfx hx0ω h0 hxRω hRω
  rw [hsub, Pi.sub_apply, hs, hfx]
  rw [h0, Pi.zero_apply] at hx0ω
  rw [hRω] at hxRω
  rw [hfx] at hx0ω hxRω
  by_cases hωR : ω ∈ R
  · simp only [Set.indicator_of_mem hωR] at hxRω
    let k0 : ℕ := min (N - 1) ⌊f ω * (N : ℝ)⌋₊
    have hk0_lt : k0 < N := by omega
    let i0 : Fin N := ⟨k0, hk0_lt⟩
    have hmem_i0 : ω ∈ E i0 := by
      refine ⟨hωR, ?_, ?_⟩
      · have h1 : (k0 : ℝ) ≤ ⌊f ω * (N : ℝ)⌋₊ := by exact_mod_cast Nat.min_le_right _ _
        have h2 : (⌊f ω * (N : ℝ)⌋₊ : ℝ) ≤ f ω * (N : ℝ) :=
          Nat.floor_le (mul_nonneg hx0ω hN'.le)
        exact (div_le_iff₀ hN').mpr (h1.trans h2)
      · split_ifs with hlt
        · have hfl : ⌊f ω * (N : ℝ)⌋₊ < N - 1 := by dsimp only [i0, k0] at hlt; omega
          have hk0_eq : k0 = ⌊f ω * (N : ℝ)⌋₊ := min_eq_right (le_of_lt hfl)
          show f ω < ((i0.1 + 1 : ℕ) : ℝ) / (N : ℝ)
          rw [lt_div_iff₀ hN']
          have hlt' := Nat.lt_floor_add_one (f ω * (N : ℝ))
          dsimp only [i0]
          rw [← hk0_eq] at hlt'
          push_cast; linarith
        · exact Set.mem_univ ω
    have hsum_val : ∑ i : Fin N, c i * (E i).indicator (fun _ => (1 : ℝ)) ω = c i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [hmem_i0]
      · intro j _ hji
        have hnot : ω ∉ E j := fun hmem => Set.disjoint_left.mp (hE_disj hji) hmem hmem_i0
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum_val]
    have hlo : c i0 ≤ f ω := hmem_i0.2.1
    have hhi : f ω ≤ c i0 + 1 / (N : ℝ) := by
      by_cases hlt : k0 + 1 < N
      · have h1 : f ω < ((k0 + 1 : ℕ) : ℝ) / (N : ℝ) := by
          simpa [E, i0, hlt] using hmem_i0.2.2
        have h2 : ((k0 + 1 : ℕ) : ℝ) / (N : ℝ) = c i0 + 1 / (N : ℝ) := by
          dsimp only [c, i0]; push_cast; ring
        linarith
      · have hk0_eq : k0 = N - 1 := by omega
        have h2 : c i0 + 1 / (N : ℝ) = 1 := by
          dsimp only [c, i0]; rw [hk0_eq, Nat.cast_sub hN_pos]; field_simp [ne_of_gt hN']; ring
        linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  · simp only [Set.indicator_of_notMem hωR] at hxRω
    have hfz : f ω = 0 := le_antisymm hxRω hx0ω
    have hsum0 : ∑ i : Fin N, c i * (E i).indicator (fun _ => (1 : ℝ)) ω = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ω ∉ E i := fun hmem => hωR hmem.1
      simp [hnot]
    rw [hfz, hsum0, sub_zero, abs_zero]
    exact hε.le

end LinftyTools

/-! ### Riesz–Kantorovich total variation `absDual`, `posDual`, `negDual` on `(L^∞(μ))^*` -/

section DualLattice

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private noncomputable def absVal (φ : X μ →L[ℝ] ℝ) (x : X μ) : ℝ :=
  sSup { r : ℝ | ∃ y : X μ, -x ≤ y ∧ y ≤ x ∧ φ y = r }

private lemma absVal_bddAbove (φ : X μ →L[ℝ] ℝ) (x : X μ) :
    BddAbove { r : ℝ | ∃ y : X μ, -x ≤ y ∧ y ≤ x ∧ φ y = r } := by
  refine ⟨‖φ‖ * ‖x‖, ?_⟩
  rintro r ⟨y, hlo, hhi, rfl⟩
  calc φ y ≤ |φ y| := le_abs_self _
    _ ≤ ‖φ‖ * ‖y‖ := φ.le_opNorm y
    _ ≤ ‖φ‖ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_le_of_le_abs hlo hhi) (norm_nonneg φ)

private lemma absVal_nonempty (φ : X μ →L[ℝ] ℝ) {x : X μ} (hx : 0 ≤ x) :
    { r : ℝ | ∃ y : X μ, -x ≤ y ∧ y ≤ x ∧ φ y = r }.Nonempty :=
  ⟨0, 0, neg_nonpos.mpr hx, hx, map_zero φ⟩

private lemma absVal_nonneg (φ : X μ →L[ℝ] ℝ) {x : X μ} (hx : 0 ≤ x) :
    0 ≤ absVal φ x :=
  le_csSup (absVal_bddAbove φ x) ⟨0, neg_nonpos.mpr hx, hx, map_zero φ⟩

private lemma absVal_le_norm (φ : X μ →L[ℝ] ℝ) {x : X μ} (hx : 0 ≤ x) :
    absVal φ x ≤ ‖φ‖ * ‖x‖ := by
  refine csSup_le (absVal_nonempty φ hx) ?_
  rintro r ⟨y, hlo, hhi, rfl⟩
  calc φ y ≤ |φ y| := le_abs_self _
    _ ≤ ‖φ‖ * ‖y‖ := φ.le_opNorm y
    _ ≤ ‖φ‖ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_le_of_le_abs hlo hhi) (norm_nonneg φ)

private lemma absVal_add (φ : X μ →L[ℝ] ℝ) {x₁ x₂ : X μ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    absVal φ (x₁ + x₂) = absVal φ x₁ + absVal φ x₂ := by
  apply le_antisymm
  · refine csSup_le (absVal_nonempty φ (add_nonneg hx₁ hx₂)) ?_
    rintro r ⟨y, hlo, hhi, rfl⟩
    rcases riesz_decomp hx₁ hx₂ hlo hhi with ⟨y₁, y₂, rfl, h1l, h1h, h2l, h2h⟩
    rw [map_add]
    exact add_le_add
      (le_csSup (absVal_bddAbove φ x₁) ⟨y₁, h1l, h1h, rfl⟩)
      (le_csSup (absVal_bddAbove φ x₂) ⟨y₂, h2l, h2h, rfl⟩)
  · -- Show a + b ≤ absVal φ (x₁ + x₂) for every a ∈ S₁, b ∈ S₂
    have h1 : ∀ r₁ ∈ { r : ℝ | ∃ y : X μ, -x₁ ≤ y ∧ y ≤ x₁ ∧ φ y = r },
        r₁ + absVal φ x₂ ≤ absVal φ (x₁ + x₂) := by
      rintro r₁ ⟨y₁, h1l, h1h, rfl⟩
      rw [← le_sub_iff_add_le']
      refine csSup_le (absVal_nonempty φ hx₂) ?_
      rintro r₂ ⟨y₂, h2l, h2h, rfl⟩
      rw [le_sub_iff_add_le', ← map_add]
      refine le_csSup (absVal_bddAbove φ (x₁ + x₂)) ⟨y₁ + y₂, ?_, add_le_add h1h h2h, rfl⟩
      rw [neg_add]; exact add_le_add h1l h2l
    rw [← le_sub_iff_add_le]
    refine csSup_le (absVal_nonempty φ hx₁) ?_
    intro r₁ hr₁
    rw [le_sub_iff_add_le]
    exact h1 r₁ hr₁

private lemma absVal_smul (φ : X μ →L[ℝ] ℝ) {r : ℝ} (hr : 0 ≤ r) {x : X μ} (hx : 0 ≤ x) :
    absVal φ (r • x) = r * absVal φ x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · have := absVal_le_norm φ (le_refl (0 : X μ)); simpa using this
    · exact absVal_nonneg φ le_rfl
  · apply le_antisymm
    · refine csSup_le (absVal_nonempty φ (smul_nonneg' hr hx)) ?_
      rintro s ⟨y, hlo, hhi, rfl⟩
      have h1 : -x ≤ r⁻¹ • y := by
        rw [ae_le_iff] at hlo ⊢
        filter_upwards [hlo, Lp.coeFn_neg (r • x), Lp.coeFn_smul r x, Lp.coeFn_neg x,
          Lp.coeFn_smul r⁻¹ y] with ω hω h1 h2 h3 h4
        rw [h1, Pi.neg_apply, h2, Pi.smul_apply, smul_eq_mul] at hω
        rw [h3, Pi.neg_apply, h4, Pi.smul_apply, smul_eq_mul]
        have := mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hr)
        rwa [← mul_neg, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr_pos), one_mul] at this
      have h2 : r⁻¹ • y ≤ x := by
        rw [ae_le_iff] at hhi ⊢
        filter_upwards [hhi, Lp.coeFn_smul r x, Lp.coeFn_smul r⁻¹ y] with ω hω h2 h4
        rw [h2, Pi.smul_apply, smul_eq_mul] at hω
        rw [h4, Pi.smul_apply, smul_eq_mul]
        have := mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hr)
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr_pos), one_mul] at this
      have hmem : φ (r⁻¹ • y) ≤ absVal φ x :=
        le_csSup (absVal_bddAbove φ x) ⟨r⁻¹ • y, h1, h2, rfl⟩
      rw [map_smul, smul_eq_mul] at hmem
      have := mul_le_mul_of_nonneg_left hmem hr
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_pos), one_mul] at this
    · rw [← le_div_iff₀' hr_pos]
      refine csSup_le (absVal_nonempty φ hx) ?_
      rintro s ⟨y, hlo, hhi, rfl⟩
      rw [le_div_iff₀' hr_pos]
      have h1 : -(r • x) ≤ r • y := by
        rw [← smul_neg]; exact smul_le_smul_of_nonneg' hr hlo
      have h2 : r • y ≤ r • x := smul_le_smul_of_nonneg' hr hhi
      have hmem : φ (r • y) ≤ absVal φ (r • x) :=
        le_csSup (absVal_bddAbove φ (r • x)) ⟨r • y, h1, h2, rfl⟩
      rwa [map_smul, smul_eq_mul] at hmem

private lemma absVal_sub_eq (φ : X μ →L[ℝ] ℝ) {a b c d : X μ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (heq : a - b = c - d) :
    absVal φ a - absVal φ b = absVal φ c - absVal φ d := by
  have h1 : a + d = c + b := by
    have := congrArg (· + (b + d)) heq
    abel_nf at this ⊢
    exact this
  have h2 := congrArg (absVal φ) h1
  rw [absVal_add φ ha hd, absVal_add φ hc hb] at h2
  linarith

private noncomputable def absDual (φ : X μ →L[ℝ] ℝ) : X μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => absVal φ (posPart x) - absVal φ (negPart x)
      map_add' := fun x y => by
        have h1 : posPart (x + y) - negPart (x + y) =
            (posPart x + posPart y) - (negPart x + negPart y) := by
          rw [posPart_sub_negPart]
          calc x + y = (posPart x - negPart x) + (posPart y - negPart y) := by
                rw [posPart_sub_negPart, posPart_sub_negPart]
            _ = (posPart x + posPart y) - (negPart x + negPart y) := by abel
        have h2 := absVal_sub_eq φ (posPart_nonneg (x + y)) (negPart_nonneg (x + y))
          (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
          (add_nonneg (negPart_nonneg x) (negPart_nonneg y)) h1
        rw [absVal_add φ (posPart_nonneg x) (posPart_nonneg y),
          absVal_add φ (negPart_nonneg x) (negPart_nonneg y)] at h2
        linarith
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 r with hr | hr
        · have h1 : posPart (r • x) - negPart (r • x) = r • posPart x - r • negPart x := by
            rw [posPart_sub_negPart, ← smul_sub, posPart_sub_negPart]
          have h2 := absVal_sub_eq φ (posPart_nonneg (r • x)) (negPart_nonneg (r • x))
            (smul_nonneg' hr (posPart_nonneg x)) (smul_nonneg' hr (negPart_nonneg x)) h1
          rw [absVal_smul φ hr (posPart_nonneg x), absVal_smul φ hr (negPart_nonneg x)] at h2
          linarith
        · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
          have h1 : posPart (r • x) - negPart (r • x) =
              (-r) • negPart x - (-r) • posPart x := by
            rw [posPart_sub_negPart, ← smul_sub, neg_smul, ← smul_neg, neg_sub, posPart_sub_negPart]
          have h2 := absVal_sub_eq φ (posPart_nonneg (r • x)) (negPart_nonneg (r • x))
            (smul_nonneg' hnr (negPart_nonneg x)) (smul_nonneg' hnr (posPart_nonneg x)) h1
          rw [absVal_smul φ hnr (negPart_nonneg x), absVal_smul φ hnr (posPart_nonneg x)] at h2
          linarith }
    ‖φ‖
    (fun x => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hp := absVal_nonneg φ (posPart_nonneg x)
      have hn := absVal_nonneg φ (negPart_nonneg x)
      have hsum : absVal φ (posPart x) + absVal φ (negPart x) = absVal φ (absLp x) := by
        rw [← absVal_add φ (posPart_nonneg x) (negPart_nonneg x), posPart_add_negPart]
      have hle : absVal φ (absLp x) ≤ ‖φ‖ * ‖x‖ := by
        have habs_nn : 0 ≤ absLp x := by
          rw [← posPart_add_negPart]; exact add_nonneg (posPart_nonneg x) (negPart_nonneg x)
        simpa [absLp_norm] using absVal_le_norm φ habs_nn
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩)

private lemma absDual_of_nonneg (φ : X μ →L[ℝ] ℝ) {x : X μ} (hx : 0 ≤ x) :
    absDual φ x = absVal φ x := by
  change absVal φ (posPart x) - absVal φ (negPart x) = absVal φ x
  rw [posPart_of_nonneg hx, negPart_of_nonneg hx]
  have h0 : absVal φ 0 = 0 := by
    apply le_antisymm
    · simpa using absVal_le_norm φ (le_refl (0 : X μ))
    · exact absVal_nonneg φ le_rfl
  rw [h0, sub_zero]

private lemma absDual_nonneg (φ : X μ →L[ℝ] ℝ) {x : X μ} (hx : 0 ≤ x) :
    0 ≤ absDual φ x := by
  rw [absDual_of_nonneg φ hx]; exact absVal_nonneg φ hx

private lemma absDual_mono (φ : X μ →L[ℝ] ℝ) {x y : X μ} (hxy : x ≤ y) :
    absDual φ x ≤ absDual φ y := by
  have h : 0 ≤ absDual φ (y - x) := absDual_nonneg φ (sub_nonneg.mpr hxy)
  rw [map_sub] at h; linarith

private lemma abs_apply_le_absDual (φ : X μ →L[ℝ] ℝ) (x : X μ) :
    |φ x| ≤ absDual φ (absLp x) := by
  have habs_nn : 0 ≤ absLp x := by
    rw [← posPart_add_negPart]; exact add_nonneg (posPart_nonneg x) (negPart_nonneg x)
  rw [absDual_of_nonneg φ habs_nn]
  have hx_lo : -absLp x ≤ x := by
    rw [ae_le_iff]
    filter_upwards [Lp.coeFn_neg (absLp x), absLp_coeFn x] with ω hn ha
    rw [hn, Pi.neg_apply, ha]; exact neg_abs_le (x ω)
  have hx_hi : x ≤ absLp x := by
    rw [ae_le_iff]
    filter_upwards [absLp_coeFn x] with ω ha
    rw [ha]; exact le_abs_self (x ω)
  rw [abs_le]
  refine ⟨?_, le_csSup (absVal_bddAbove φ (absLp x)) ⟨x, hx_lo, hx_hi, rfl⟩⟩
  have hneg : φ (-x) ≤ absVal φ (absLp x) :=
    le_csSup (absVal_bddAbove φ (absLp x)) ⟨-x, neg_le_neg hx_hi, neg_le.mp hx_lo, rfl⟩
  rw [map_neg] at hneg; linarith

private lemma absDual_norm_le (φ : X μ →L[ℝ] ℝ) : ‖absDual φ‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _

private lemma norm_le_absDual_one (φ : X μ →L[ℝ] ℝ) : ‖φ‖ ≤ absDual φ oneLp := by
  refine ContinuousLinearMap.opNorm_le_bound φ (absDual_nonneg φ (ind_nonneg _)) fun x => ?_
  calc ‖φ x‖ = |φ x| := Real.norm_eq_abs _
    _ ≤ absDual φ (absLp x) := abs_apply_le_absDual φ x
    _ ≤ absDual φ (‖x‖ • oneLp) := by
        refine absDual_mono φ ?_
        rw [ae_le_iff]
        filter_upwards [absLp_coeFn x, Lp.coeFn_smul ‖x‖ oneLp, oneLp_coeFn,
          ae_abs_le_norm x] with ω ha hs ho hle
        rw [ha, hs, Pi.smul_apply, smul_eq_mul, ho, mul_one]; exact hle
    _ = absDual φ oneLp * ‖x‖ := by rw [map_smul, smul_eq_mul, mul_comm]

private lemma norm_eq_of_nonneg {φ : X μ →L[ℝ] ℝ} (hφ : ∀ x : X μ, 0 ≤ x → 0 ≤ φ x) :
    ‖φ‖ = φ oneLp := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound φ (hφ oneLp (ind_nonneg _)) fun x => ?_
    have h1 : 0 ≤ φ (‖x‖ • oneLp - x) := hφ _ (sub_nonneg.mpr (abs_le_norm_smul_one x).2)
    have h2 : 0 ≤ φ (x + ‖x‖ • oneLp) := by
      have h := add_le_add_right (abs_le_norm_smul_one x).1 (‖x‖ • oneLp)
      rw [add_neg_cancel, add_comm] at h
      exact hφ _ h
    rw [map_sub, map_smul, smul_eq_mul] at h1
    rw [map_add, map_smul, smul_eq_mul] at h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  · calc φ oneLp ≤ |φ oneLp| := le_abs_self _
      _ ≤ ‖φ‖ * ‖oneLp (μ := μ)‖ := φ.le_opNorm oneLp
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (ind_norm_le _) (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _

private noncomputable def posDual (φ : X μ →L[ℝ] ℝ) : X μ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (absDual φ + φ)

private noncomputable def negDual (φ : X μ →L[ℝ] ℝ) : X μ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (absDual φ - φ)

private lemma posDual_nonneg (φ : X μ →L[ℝ] ℝ) {x : X μ} (hx : 0 ≤ x) :
    0 ≤ posDual φ x := by
  simp only [posDual, FunLike.coe_smul, FunLike.coe_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h := abs_apply_le_absDual φ x
  rw [absLp_of_nonneg hx] at h
  linarith [(abs_le.mp h).1]

private lemma negDual_nonneg (φ : X μ →L[ℝ] ℝ) {x : X μ} (hx : 0 ≤ x) :
    0 ≤ negDual φ x := by
  simp only [negDual, FunLike.coe_smul, FunLike.coe_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have h := abs_apply_le_absDual φ x
  rw [absLp_of_nonneg hx] at h
  linarith [(abs_le.mp h).2]

private lemma posDual_sub_negDual (φ : X μ →L[ℝ] ℝ) : posDual φ - negDual φ = φ := by
  ext x
  simp only [posDual, negDual, FunLike.coe_sub, FunLike.coe_smul,
    FunLike.coe_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private lemma posDual_add_negDual (φ : X μ →L[ℝ] ℝ) : posDual φ + negDual φ = absDual φ := by
  ext x
  simp only [posDual, negDual, FunLike.coe_add, FunLike.coe_smul,
    FunLike.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private lemma posDual_eq_sSup_nonneg (φ : X μ →L[ℝ] ℝ) {x : X μ} (hx : 0 ≤ x) :
    posDual φ x = sSup { r : ℝ | ∃ y : X μ, 0 ≤ y ∧ y ≤ x ∧ φ y = r } := by
  have hne : { r : ℝ | ∃ y : X μ, 0 ≤ y ∧ y ≤ x ∧ φ y = r }.Nonempty :=
    ⟨0, 0, le_rfl, hx, map_zero φ⟩
  have hbdd : BddAbove { r : ℝ | ∃ y : X μ, 0 ≤ y ∧ y ≤ x ∧ φ y = r } := by
    refine ⟨‖φ‖ * ‖x‖, ?_⟩
    rintro r ⟨y, hy0, hyx, rfl⟩
    calc φ y ≤ |φ y| := le_abs_self _
      _ ≤ ‖φ‖ * ‖y‖ := φ.le_opNorm y
      _ ≤ ‖φ‖ * ‖x‖ := mul_le_mul_of_nonneg_left
          (norm_le_of_le_abs (le_trans (neg_nonpos.mpr hx) hy0) hyx) (norm_nonneg φ)
  apply le_antisymm
  · -- posDual φ x = (absVal φ x + φ x) / 2 ≤ sSup
    have hkey : absVal φ x + φ x ≤ 2 * sSup { r : ℝ | ∃ y : X μ, 0 ≤ y ∧ y ≤ x ∧ φ y = r } := by
      rw [← le_sub_iff_add_le]
      refine csSup_le (absVal_nonempty φ hx) ?_
      rintro r ⟨z, hlo, hhi, rfl⟩
      rw [le_sub_iff_add_le]
      let y : X μ := (1 / 2 : ℝ) • (z + x)
      have hy0 : 0 ≤ y := by
        refine smul_nonneg' (by norm_num) ?_
        have h := add_le_add_right hlo x
        rw [add_neg_cancel, add_comm] at h
        exact h
      have hyx : y ≤ x := by
        rw [ae_le_iff]
        filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (z + x), Lp.coeFn_add z x,
          ae_le_iff.mp hhi] with ω hs ha hle
        rw [hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply]; linarith
      have hmem : φ y ≤ sSup { r : ℝ | ∃ y : X μ, 0 ≤ y ∧ y ≤ x ∧ φ y = r } :=
        le_csSup hbdd ⟨y, hy0, hyx, rfl⟩
      have hφy : φ y = (1 / 2 : ℝ) * (φ z + φ x) := by
        simp only [y, map_smul, map_add, smul_eq_mul]
      linarith
    simp only [posDual, FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, absDual_of_nonneg φ hx]
    linarith
  · refine csSup_le hne ?_
    rintro r ⟨y, hy0, hyx, rfl⟩
    let z : X μ := (2 : ℝ) • y - x
    have hlo : -x ≤ z := by
      rw [ae_le_iff]
      filter_upwards [Lp.coeFn_neg x, Lp.coeFn_sub ((2 : ℝ) • y) x, Lp.coeFn_smul (2 : ℝ) y,
        ae_le_iff.mp hy0, Lp.coeFn_zero ℝ ⊤ μ] with ω hnx hs hsm hy0ω h0
      rw [h0, Pi.zero_apply] at hy0ω
      rw [hnx, Pi.neg_apply, hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]; linarith
    have hhi : z ≤ x := by
      rw [ae_le_iff]
      filter_upwards [Lp.coeFn_sub ((2 : ℝ) • y) x, Lp.coeFn_smul (2 : ℝ) y,
        ae_le_iff.mp hyx] with ω hs hsm hyxω
      rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]; linarith
    have hz : φ z ≤ absVal φ x := le_csSup (absVal_bddAbove φ x) ⟨z, hlo, hhi, rfl⟩
    have hφz : φ z = 2 * φ y - φ x := by simp only [z, map_sub, map_smul, smul_eq_mul]
    simp only [posDual, FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, absDual_of_nonneg φ hx]
    linarith

private lemma posDual_add_le (φ₁ φ₂ : X μ →L[ℝ] ℝ) {x : X μ} (hx : 0 ≤ x) :
    posDual (φ₁ + φ₂) x ≤ posDual φ₁ x + posDual φ₂ x := by
  rw [posDual_eq_sSup_nonneg (φ₁ + φ₂) hx]
  refine csSup_le ⟨0, 0, le_rfl, hx, map_zero _⟩ ?_
  rintro r ⟨y, hy0, hyx, rfl⟩
  rw [add_apply]
  have h1 : φ₁ y ≤ posDual φ₁ x := by
    rw [posDual_eq_sSup_nonneg φ₁ hx]
    refine le_csSup ⟨‖φ₁‖ * ‖x‖, ?_⟩ ⟨y, hy0, hyx, rfl⟩
    rintro s ⟨z, hz0, hzx, rfl⟩
    exact (le_abs_self _).trans ((φ₁.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (norm_le_of_le_abs (le_trans (neg_nonpos.mpr hx) hz0) hzx)
        (norm_nonneg φ₁)))
  have h2 : φ₂ y ≤ posDual φ₂ x := by
    rw [posDual_eq_sSup_nonneg φ₂ hx]
    refine le_csSup ⟨‖φ₂‖ * ‖x‖, ?_⟩ ⟨y, hy0, hyx, rfl⟩
    rintro s ⟨z, hz0, hzx, rfl⟩
    exact (le_abs_self _).trans ((φ₂.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (norm_le_of_le_abs (le_trans (neg_nonpos.mpr hx) hz0) hzx)
        (norm_nonneg φ₂)))
  linarith

private lemma posDual_of_nonneg {φ : X μ →L[ℝ] ℝ} (hφ : ∀ x : X μ, 0 ≤ x → 0 ≤ φ x)
    {x : X μ} (hx : 0 ≤ x) : posDual φ x = φ x := by
  rw [posDual_eq_sSup_nonneg φ hx]
  apply le_antisymm
  · refine csSup_le ⟨0, 0, le_rfl, hx, map_zero φ⟩ ?_
    rintro r ⟨y, _, hyx, rfl⟩
    have h := hφ (x - y) (sub_nonneg.mpr hyx)
    rw [map_sub] at h; linarith
  · refine le_csSup ⟨φ x, ?_⟩ ⟨x, hx, le_rfl, rfl⟩
    rintro r ⟨y, _, hyx, rfl⟩
    have h := hφ (x - y) (sub_nonneg.mpr hyx)
    rw [map_sub] at h; linarith

private lemma posDual_ind_eq_sSup (φ : X μ →L[ℝ] ℝ) {R : Set Ω} (hR : MeasurableSet R) :
    posDual φ (ind hR) =
      sSup { r : ℝ | ∃ (A : Set Ω) (hA : MeasurableSet A), A ⊆ R ∧ φ (ind hA) = r } := by
  let S := { r : ℝ | ∃ (A : Set Ω) (hA : MeasurableSet A), A ⊆ R ∧ φ (ind hA) = r }
  have hSne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, empty_subset R, by rw [ind_empty, map_zero]⟩
  have hSbdd : BddAbove S := by
    refine ⟨‖φ‖, ?_⟩
    rintro r ⟨A, hA, _, rfl⟩
    calc φ (ind hA) ≤ |φ (ind hA)| := le_abs_self _
      _ ≤ ‖φ‖ * ‖ind (μ := μ) hA‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (ind_norm_le hA) (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  apply le_antisymm
  · rw [posDual_eq_sSup_nonneg φ (ind_nonneg hR)]
    refine csSup_le ⟨0, 0, le_rfl, ind_nonneg hR, map_zero φ⟩ ?_
    rintro r ⟨y, hy0, hyR, rfl⟩
    -- For every ε > 0, approximate y by a simple function, then snap coefficients to {0, 1}
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (‖φ‖ + 1)
    have hδ : 0 < δ := by positivity
    rcases simple_approx_nonneg hR hy0 hyR hδ with ⟨m, E, hE, c, hEsub, hEdisj, hc, happrox⟩
    let s : X μ := ∑ i : Fin m, c i • ind (hE i)
    have hdiff : φ y - φ s ≤ ε := by
      calc φ y - φ s = φ (y - s) := (map_sub φ y s).symm
        _ ≤ |φ (y - s)| := le_abs_self _
        _ ≤ ‖φ‖ * ‖y - s‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * δ := mul_le_mul_of_nonneg_left happrox (norm_nonneg φ)
        _ ≤ (‖φ‖ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε := by dsimp only [δ]; field_simp [show ‖φ‖ + 1 ≠ 0 by positivity]
    classical
    let posIdx : Finset (Fin m) := Finset.univ.filter fun i => 0 < φ (ind (hE i))
    let A : Set Ω := ⋃ i ∈ posIdx, E i
    have hA_meas : MeasurableSet A :=
      Finset.measurableSet_biUnion posIdx fun i _ => hE i
    have hA_sub : A ⊆ R := iUnion₂_subset fun i _ => hEsub i
    have hA_ind : ind (μ := μ) hA_meas = ∑ i ∈ posIdx.attach, ind (hE i.1) :=
      ind_biUnion_finset posIdx (fun i _ => hE i) (fun i _ j _ hij => hEdisj hij)
    have hs_le : φ s ≤ φ (ind hA_meas) := by
      have hφs : φ s = ∑ i : Fin m, c i * φ (ind (hE i)) := by
        simp [s, map_sum, map_smul]
      have hφA : φ (ind hA_meas) = ∑ i ∈ posIdx, φ (ind (hE i)) := by
        rw [hA_ind, map_sum, Finset.sum_attach (s := posIdx) (f := fun i => φ (ind (hE i)))]
      rw [hφs, hφA]
      calc ∑ i : Fin m, c i * φ (ind (hE i))
          ≤ ∑ i : Fin m, if 0 < φ (ind (hE i)) then φ (ind (hE i)) else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs with hpos
              · nlinarith [(hc i).1, (hc i).2]
              · have hle : φ (ind (hE i)) ≤ 0 := le_of_not_gt hpos
                nlinarith [(hc i).1]
        _ = ∑ i ∈ posIdx, φ (ind (hE i)) := by
              rw [Finset.sum_filter]
    have hmem : φ (ind hA_meas) ≤ sSup S := le_csSup hSbdd ⟨A, hA_meas, hA_sub, rfl⟩
    linarith
  · refine csSup_le hSne ?_
    rintro r ⟨A, hA, hAR, rfl⟩
    rw [posDual_eq_sSup_nonneg φ (ind_nonneg hR)]
    refine le_csSup ⟨‖φ‖ * ‖ind (μ := μ) hR‖, ?_⟩
      ⟨ind hA, ind_nonneg hA, ind_mono hA hR hAR, rfl⟩
    rintro s ⟨z, hz0, hzR, rfl⟩
    exact (le_abs_self _).trans ((φ.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left
        (norm_le_of_le_abs (le_trans (neg_nonpos.mpr (ind_nonneg hR)) hz0) hzR) (norm_nonneg φ)))

private lemma negDual_eq_posDual_neg (φ : X μ →L[ℝ] ℝ) : negDual φ = posDual (-φ) := by
  have habs_neg : absDual (-φ) = absDual φ := by
    have hval : ∀ y : X μ, 0 ≤ y → absVal (-φ) y = absVal φ y := fun y _ => by
      dsimp only [absVal]; congr 1; ext r; constructor
      · rintro ⟨z, h1, h2, hr⟩; exact ⟨-z, neg_le_neg h2, neg_le.mp h1, by simpa using hr⟩
      · rintro ⟨z, h1, h2, hr⟩; exact ⟨-z, neg_le_neg h2, neg_le.mp h1, by simpa using hr⟩
    ext z
    change absVal (-φ) (posPart z) - absVal (-φ) (negPart z) =
      absVal φ (posPart z) - absVal φ (negPart z)
    rw [hval _ (posPart_nonneg z), hval _ (negPart_nonneg z)]
  ext x
  simp only [negDual, posDual, habs_neg, FunLike.coe_smul, FunLike.coe_sub,
    FunLike.coe_add, FunLike.coe_neg, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

private lemma exists_subset_abs_gt {φ : X μ →L[ℝ] ℝ} {E : Set Ω} (hE : MeasurableSet E)
    {ε : ℝ} (hgt : ε < absDual φ (ind hE)) :
    ∃ (B : Set Ω) (hB : MeasurableSet B), B ⊆ E ∧ ε / 2 < |φ (ind hB)| := by
  have hsum : absDual φ (ind hE) = posDual φ (ind hE) + negDual φ (ind hE) := by
    rw [← posDual_add_negDual φ]; rfl
  by_cases hp : ε / 2 < posDual φ (ind hE)
  · rw [posDual_ind_eq_sSup φ hE] at hp
    have hne : { r : ℝ | ∃ (A : Set Ω) (hA : MeasurableSet A), A ⊆ E ∧ φ (ind hA) = r }.Nonempty :=
      ⟨0, ∅, MeasurableSet.empty, empty_subset E, by rw [ind_empty, map_zero]⟩
    rcases exists_lt_of_lt_csSup hne hp with ⟨r, ⟨B, hB, hBE, rfl⟩, hr⟩
    exact ⟨B, hB, hBE, lt_of_lt_of_le hr (le_abs_self _)⟩
  · have hn : ε / 2 < negDual φ (ind hE) := by linarith
    rw [negDual_eq_posDual_neg φ, posDual_ind_eq_sSup (-φ) hE] at hn
    have hne : { r : ℝ | ∃ (A : Set Ω) (hA : MeasurableSet A), A ⊆ E ∧ (-φ) (ind hA) = r }.Nonempty :=
      ⟨0, ∅, MeasurableSet.empty, empty_subset E, by rw [ind_empty, map_zero]⟩
    rcases exists_lt_of_lt_csSup hne hn with ⟨r, ⟨B, hB, hBE, rfl⟩, hr⟩
    have hr' : ε / 2 < -φ (ind hB) := hr
    exact ⟨B, hB, hBE, lt_of_lt_of_le hr' (neg_le_abs _)⟩

private lemma posDual_comp_mulInd_ind (φ : X μ →L[ℝ] ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    posDual (φ.comp (mulLp (ind hA))) oneLp = posDual φ (ind hA) := by
  rw [oneLp, posDual_ind_eq_sSup (φ.comp (mulLp (ind hA))) MeasurableSet.univ,
    posDual_ind_eq_sSup φ hA]
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨B, hB, _, rfl⟩
    refine ⟨A ∩ B, hA.inter hB, inter_subset_left, ?_⟩
    simp only [ContinuousLinearMap.comp_apply, mulLp_ind_inter]
  · rintro ⟨B, hB, hBA, rfl⟩
    refine ⟨B, hB, subset_univ B, ?_⟩
    simp only [ContinuousLinearMap.comp_apply, mulLp_ind_inter]
    congr 1
    apply Lp.ext
    filter_upwards [ind_coeFn (hA.inter hB), ind_coeFn hB] with ω h1 h2
    rw [h1, h2, inter_eq_right.mpr hBA]

private lemma negDual_comp_mulInd_ind (φ : X μ →L[ℝ] ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    negDual (φ.comp (mulLp (ind hA))) oneLp = negDual φ (ind hA) := by
  have h1 := posDual_comp_mulInd_ind (-φ) hA
  rw [negDual_eq_posDual_neg, negDual_eq_posDual_neg]
  simpa [ContinuousLinearMap.neg_comp] using h1

private lemma norm_comp_mulInd_le (φ : X μ →L[ℝ] ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    ‖φ.comp (mulLp (ind hA))‖ ≤ posDual φ (ind hA) + negDual φ (ind hA) := by
  calc ‖φ.comp (mulLp (ind hA))‖
      ≤ absDual (φ.comp (mulLp (ind hA))) oneLp := norm_le_absDual_one _
    _ = posDual (φ.comp (mulLp (ind hA))) oneLp + negDual (φ.comp (mulLp (ind hA))) oneLp := by
        rw [← posDual_add_negDual]; rfl
    _ = posDual φ (ind hA) + negDual φ (ind hA) := by
        rw [posDual_comp_mulInd_ind, negDual_comp_mulInd_ind]

end DualLattice

/-! ### Bochner–Phillips peeling approximation for `0 ≤ φ ≤ C • lam` -/

section BochnerPhillips

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Single peeling step: split `R` into `A ⊔ (R \ A)` so `ψ` is `≥ -η` on `A` and `≤ η` on `R \ A`. -/
private lemma peel_step (ψ : X μ →L[ℝ] ℝ) {R : Set Ω} (hR : MeasurableSet R)
    {η : ℝ} (hη : 0 < η) :
    ∃ (A : Set Ω) (hA : MeasurableSet A), A ⊆ R ∧
      negDual ψ (ind hA) ≤ η ∧ posDual ψ (ind (hR.diff hA)) ≤ η := by
  let S := { r : ℝ | ∃ (B : Set Ω) (hB : MeasurableSet B), B ⊆ R ∧ ψ (ind hB) = r }
  have hSne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, empty_subset R, by rw [ind_empty, map_zero]⟩
  have hSbdd : BddAbove S := by
    refine ⟨‖ψ‖, ?_⟩
    rintro r ⟨B, hB, _, rfl⟩
    exact (le_abs_self _).trans ((ψ.le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_left (ind_norm_le hB) (norm_nonneg ψ)))
  have hlt : sSup S - η < sSup S := by linarith
  rcases exists_lt_of_lt_csSup hSne hlt with ⟨r, ⟨A, hA, hAR, rfl⟩, hr⟩
  refine ⟨A, hA, hAR, ?_, ?_⟩
  · rw [negDual_eq_posDual_neg ψ, posDual_ind_eq_sSup (-ψ) hA]
    refine csSup_le ⟨0, ∅, MeasurableSet.empty, empty_subset A, by rw [ind_empty, map_zero]⟩ ?_
    rintro s ⟨B, hB, hBA, rfl⟩
    change -ψ (ind hB) ≤ η
    have hdiff_sub : A \ B ⊆ R := sdiff_subset.trans hAR
    have hmem : ψ (ind (hA.diff hB)) ≤ sSup S :=
      le_csSup hSbdd ⟨A \ B, hA.diff hB, hdiff_sub, rfl⟩
    rw [ind_sdiff hA hB hBA, map_sub] at hmem
    linarith
  · rw [posDual_ind_eq_sSup ψ (hR.diff hA)]
    refine csSup_le ⟨0, ∅, MeasurableSet.empty, empty_subset _, by rw [ind_empty, map_zero]⟩ ?_
    rintro s ⟨B, hB, hBsub, rfl⟩
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω hωA hωB => (hBsub hωB).2 hωA
    have hunion_sub : A ∪ B ⊆ R := union_subset hAR (hBsub.trans sdiff_subset)
    have hmem : ψ (ind (hA.union hB)) ≤ sSup S :=
      le_csSup hSbdd ⟨A ∪ B, hA.union hB, hunion_sub, rfl⟩
    rw [ind_union_disjoint hA hB hdisj, map_add] at hmem
    linarith

/-- Recursive peeling decomposition for `k` steps: partitions `R` into `k + 1` disjoint sets. -/
private lemma peel_chain (φ lam : X μ →L[ℝ] ℝ)
    (hlam : ∀ x : X μ, 0 ≤ x → 0 ≤ lam x)
    (hφ0 : ∀ x : X μ, 0 ≤ x → 0 ≤ φ x)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ (k : ℕ) (R : Set Ω) (hR : MeasurableSet R),
      posDual (φ - ((k + 1 : ℕ) : ℝ) • (δ • lam)) (ind hR) ≤ η →
      ∃ (A : Fin (k + 1) → Set Ω) (hA : ∀ i, MeasurableSet (A i)),
        Pairwise (fun i j => Disjoint (A i) (A j)) ∧
        (⋃ i, A i) = R ∧
        ∀ i : Fin (k + 1),
          ‖(φ - ((i.1 : ℝ) * δ) • lam).comp (mulLp (ind (hA i)))‖ ≤
            δ * lam (ind (hA i)) + 2 * η
  | 0, R, hR, htop => by
    refine ⟨fun _ => R, fun _ => hR, fun i j hij => absurd (Fin.ext (by omega)) hij,
      by ext ω; simp, fun i => ?_⟩
    have hi0 : i.1 = 0 := by omega
    simp only [hi0, Nat.cast_zero, zero_mul, zero_smul, sub_zero]
    have h1 := norm_comp_mulInd_le φ hR
    have hneg0 : negDual φ (ind hR) = 0 := by
      have hpos := posDual_of_nonneg hφ0 (ind_nonneg hR)
      have hsub : posDual φ (ind hR) - negDual φ (ind hR) = φ (ind hR) :=
        congrArg (fun f : X μ →L[ℝ] ℝ => f (ind hR)) (posDual_sub_negDual φ)
      linarith
    have hpos_le : posDual φ (ind hR) ≤ η + δ * lam (ind hR) := by
      have hsplit : φ = (φ - ((0 + 1 : ℕ) : ℝ) • (δ • lam)) + δ • lam := by
        ext x; simp
      have hle := posDual_add_le (φ - ((0 + 1 : ℕ) : ℝ) • (δ • lam)) (δ • lam) (ind_nonneg hR)
      rw [← hsplit] at hle
      have hlam_pos : posDual (δ • lam) (ind hR) = δ * lam (ind hR) := by
        rw [posDual_of_nonneg (fun x hx => mul_nonneg hδ.le (hlam x hx)) (ind_nonneg hR)]
        rfl
      rw [hlam_pos] at hle
      linarith
    linarith
  | k + 1, R, hR, htop => by
    let cTop : ℝ := ((k + 1 : ℕ) : ℝ) * δ
    rcases peel_step (φ - cTop • lam) hR hη with ⟨Atop, hAtop, hAtop_sub, hneg_top, hpos_rem⟩
    have hrem_bound : posDual (φ - ((k + 1 : ℕ) : ℝ) • (δ • lam)) (ind (hR.diff hAtop)) ≤ η := by
      have heq : ((k + 1 : ℕ) : ℝ) • (δ • lam) = cTop • lam := by
        ext x; simp [cTop, mul_assoc]
      rwa [heq]
    rcases peel_chain φ lam hlam hφ0 hδ hη k (R \ Atop) (hR.diff hAtop) hrem_bound with
      ⟨Arec, hArec, hdisj_rec, hunion_rec, hnorm_rec⟩
    let A : Fin (k + 2) → Set Ω := Fin.snoc Arec Atop
    have hA : ∀ i : Fin (k + 2), MeasurableSet (A i) :=
      Fin.lastCases (by simpa [A] using hAtop) (fun i' => by simpa [A] using hArec i')
    have hA_sub_rec : ∀ i : Fin (k + 1), Arec i ⊆ R \ Atop := fun i => by
      rw [← hunion_rec]; exact subset_iUnion Arec i
    refine ⟨A, hA, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
        simp only [A, Fin.snoc_last, Fin.snoc_castSucc]
        exact Set.disjoint_left.mpr fun ω hωA hωj => (hA_sub_rec j' hωj).2 hωA
      · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
        · simp only [A, Fin.snoc_last, Fin.snoc_castSucc]
          exact Set.disjoint_left.mpr fun ω hωi hωA => (hA_sub_rec i' hωi).2 hωA
        · simp only [A, Fin.snoc_castSucc]
          exact hdisj_rec (fun heq => h (congrArg Fin.castSucc heq))
    · ext ω
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.lastCases (fun h => hAtop_sub (by simpa [A] using h)) (fun i' h => ?_) i
        exact (hA_sub_rec i' (by simpa [A] using h)).1
      · intro hωR
        by_cases hωA : ω ∈ Atop
        · exact ⟨Fin.last (k + 1), by simpa [A] using hωA⟩
        · have hmem : ω ∈ ⋃ i, Arec i := by rw [hunion_rec]; exact ⟨hωR, hωA⟩
          rcases mem_iUnion.mp hmem with ⟨i', hi'⟩
          exact ⟨i'.castSucc, by simpa [A] using hi'⟩
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · have h1 := norm_comp_mulInd_le (φ - cTop • lam) hAtop
        have hpos_top : posDual (φ - cTop • lam) (ind hAtop) ≤ δ * lam (ind hAtop) + η := by
          have hsplit : φ - cTop • lam =
              (φ - ((k + 2 : ℕ) : ℝ) • (δ • lam)) + δ • lam := by
            ext x
            change φ x - cTop * lam x = (φ x - ((k + 2 : ℕ) : ℝ) * (δ * lam x)) + δ * lam x
            dsimp only [cTop]; push_cast; ring
          have hle := posDual_add_le (φ - ((k + 2 : ℕ) : ℝ) • (δ • lam)) (δ • lam) (ind_nonneg hAtop)
          rw [← hsplit] at hle
          have hmono : posDual (φ - ((k + 2 : ℕ) : ℝ) • (δ • lam)) (ind hAtop) ≤
              posDual (φ - ((k + 2 : ℕ) : ℝ) • (δ • lam)) (ind hR) := by
            have hsub := posDual_nonneg (φ - ((k + 2 : ℕ) : ℝ) • (δ • lam))
              (sub_nonneg.mpr (ind_mono hAtop hR hAtop_sub))
            rw [map_sub] at hsub; linarith
          have hlam_pos : posDual (δ • lam) (ind hAtop) = δ * lam (ind hAtop) := by
            rw [posDual_of_nonneg (fun x hx => mul_nonneg hδ.le (hlam x hx)) (ind_nonneg hAtop)]
            rfl
          rw [hlam_pos] at hle
          linarith
        have hbound : ‖(φ - cTop • lam).comp (mulLp (ind hAtop))‖ ≤ δ * lam (ind hAtop) + 2 * η :=
          le_trans h1 (by linarith)
        have hind_eq : ind (μ := μ) (hA (Fin.last (k + 1))) = ind hAtop := by
          apply Lp.ext
          filter_upwards [ind_coeFn (hA (Fin.last (k + 1))), ind_coeFn hAtop] with ω ha hb
          rw [ha, hb]; simp [A]
        rw [hind_eq]
        simpa [cTop] using hbound
      · have hind_eq : ind (μ := μ) (hA i'.castSucc) = ind (hArec i') := by
          apply Lp.ext
          filter_upwards [ind_coeFn (hA i'.castSucc), ind_coeFn (hArec i')] with ω ha hb
          rw [ha, hb]; simp [A]
        rw [hind_eq]
        simpa using hnorm_rec i'

/-- Bochner–Phillips norm approximation: every `0 ≤ φ ≤ C • lam` is within `ε` in operator norm
of `∑ k, c_k • (lam ∘ mulInd A_k)` for pairwise disjoint `A_k` and `0 ≤ c_k ≤ C`. -/
private lemma bochner_phillips (φ lam : X μ →L[ℝ] ℝ)
    (hlam : ∀ x : X μ, 0 ≤ x → 0 ≤ lam x)
    (hφ0 : ∀ x : X μ, 0 ≤ x → 0 ≤ φ x)
    {C : ℝ} (hC : 0 < C) (hφC : ∀ x : X μ, 0 ≤ x → φ x ≤ C * lam x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (A : Fin N → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (c : Fin N → ℝ),
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ i, 0 ≤ c i ∧ c i ≤ C) ∧
      ‖φ - ∑ i : Fin N, c i • (lam.comp (mulLp (ind (hA i))))‖ ≤ ε := by
  let L : ℝ := lam oneLp + 1
  have hL : 0 < L := by have := hlam oneLp (ind_nonneg _); linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C * L / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : 0 < 2 * C * L / ε := by positivity
    linarith
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let δ : ℝ := C / (N : ℝ)
  have hδ : 0 < δ := by positivity
  let η : ℝ := ε / (4 * (N : ℝ))
  have hη : 0 < η := by positivity
  have htop : posDual (φ - ((N - 1 + 1 : ℕ) : ℝ) • (δ • lam)) (ind MeasurableSet.univ) ≤ η := by
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
    rw [hN1, posDual_ind_eq_sSup _ MeasurableSet.univ]
    refine csSup_le ⟨0, ∅, MeasurableSet.empty, empty_subset _, by rw [ind_empty, map_zero]⟩ ?_
    rintro r ⟨B, hB, _, rfl⟩
    change φ (ind hB) - (N : ℝ) * (δ * lam (ind hB)) ≤ η
    have hmul : (N : ℝ) * (δ * lam (ind hB)) = C * lam (ind hB) := by
      dsimp only [δ]; field_simp [ne_of_gt hN']
    rw [hmul]
    linarith [hφC (ind hB) (ind_nonneg hB)]
  rcases peel_chain φ lam hlam hφ0 hδ hη (N - 1) univ MeasurableSet.univ htop with
    ⟨A, hA, hdisj, hunion, hnorm⟩
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
  refine ⟨N - 1 + 1, A, hA, fun i => (i.1 : ℝ) * δ, hdisj, ?_, ?_⟩
  · intro i
    refine ⟨by positivity, ?_⟩
    have hi_lt : i.1 < N := by omega
    have hi : (i.1 : ℝ) ≤ N := by exact_mod_cast le_of_lt hi_lt
    calc (i.1 : ℝ) * δ ≤ (N : ℝ) * (C / (N : ℝ)) := by gcongr
      _ = C := mul_div_cancel₀ C (ne_of_gt hN')
  · have h1_sum : ∑ i : Fin (N - 1 + 1), ind (μ := μ) (hA i) = oneLp := by
      have hbi := ind_biUnion_finset (μ := μ) (Finset.univ : Finset (Fin (N - 1 + 1)))
        (fun i _ => hA i) (fun i _ j _ hij => hdisj hij)
      rw [Finset.sum_attach (s := Finset.univ) (f := fun i => ind (μ := μ) (hA i))] at hbi
      rw [← hbi]
      apply Lp.ext
      filter_upwards [ind_coeFn (Finset.measurableSet_biUnion Finset.univ fun i _ => hA i),
        oneLp_coeFn] with ω h1 h2
      rw [h1, h2]
      have hmem : ω ∈ ⋃ i ∈ (Finset.univ : Finset (Fin (N - 1 + 1))), A i := by
        have : ω ∈ ⋃ i, A i := by rw [hunion]; trivial
        simpa using this
      rw [Set.indicator_of_mem hmem]
    have hdecomp : φ - ∑ i : Fin (N - 1 + 1), ((i.1 : ℝ) * δ) • (lam.comp (mulLp (ind (hA i)))) =
        ∑ i : Fin (N - 1 + 1), (φ - ((i.1 : ℝ) * δ) • lam).comp (mulLp (ind (hA i))) := by
      ext x
      have hL : (φ - ∑ i : Fin (N - 1 + 1), ((i.1 : ℝ) * δ) • (lam.comp (mulLp (ind (hA i))))) x =
          φ x - ∑ i : Fin (N - 1 + 1), ((i.1 : ℝ) * δ) * lam (mulLp (ind (hA i)) x) := by
        simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul]
      have hR : (∑ i : Fin (N - 1 + 1), (φ - ((i.1 : ℝ) * δ) • lam).comp (mulLp (ind (hA i)))) x =
          (∑ i : Fin (N - 1 + 1), φ (mulLp (ind (hA i)) x)) -
          ∑ i : Fin (N - 1 + 1), ((i.1 : ℝ) * δ) * lam (mulLp (ind (hA i)) x) := by
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
          FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, Finset.sum_sub_distrib]
      have hφx : φ x = ∑ i : Fin (N - 1 + 1), φ (mulLp (ind (hA i)) x) := by
        rw [← map_sum]
        congr 1
        calc x = mulLp oneLp x := (mulLp_oneLp x).symm
          _ = mulLp (∑ i : Fin (N - 1 + 1), ind (hA i)) x := by rw [h1_sum]
          _ = ∑ i : Fin (N - 1 + 1), mulLp (ind (hA i)) x := by
              rw [mulLp_comm, map_sum]
              exact Finset.sum_congr rfl fun i _ => mulLp_comm _ _
      rw [hL, hR, hφx]
    rw [hdecomp]
    calc ‖∑ i : Fin (N - 1 + 1), (φ - ((i.1 : ℝ) * δ) • lam).comp (mulLp (ind (hA i)))‖
        ≤ ∑ i : Fin (N - 1 + 1), ‖(φ - ((i.1 : ℝ) * δ) • lam).comp (mulLp (ind (hA i)))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ i : Fin (N - 1 + 1), (δ * lam (ind (hA i)) + 2 * η) :=
            Finset.sum_le_sum fun i _ => hnorm i
      _ = δ * (∑ i : Fin (N - 1 + 1), lam (ind (hA i))) + ((N - 1 + 1 : ℕ) : ℝ) * (2 * η) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      _ = δ * lam oneLp + (N : ℝ) * (2 * η) := by
            rw [← map_sum, h1_sum, hN1]
      _ ≤ δ * L + (N : ℝ) * (2 * η) := by
            have : lam oneLp ≤ L := by dsimp only [L]; linarith
            gcongr
      _ ≤ ε / 2 + ε / 2 := by
            have h1 : δ * L ≤ ε / 2 := by
              have hlt' := (div_lt_iff₀ hε).mp hN
              dsimp only [δ]
              rw [div_mul_eq_mul_div, div_le_iff₀ hN']
              linarith
            have h2 : (N : ℝ) * (2 * η) = ε / 2 := by
              dsimp only [η]; field_simp [ne_of_gt hN']; ring
            linarith
      _ = ε := by ring

end BochnerPhillips

/-! ### Phillips diagonal lemma, uniform exhaustiveness, and uniform absolute continuity -/

section ExhaustiveControl

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Countable disjoint union indicator helper. -/
private noncomputable def indSet {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k)) (S : Set ℕ) :
    X μ :=
  ind (MeasurableSet.biUnion (Set.to_countable S) fun k _ => hA k)

private lemma indSet_mono {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k)) {S T : Set ℕ}
    (hST : S ⊆ T) : indSet (μ := μ) hA S ≤ indSet hA T :=
  ind_mono _ _ (biUnion_subset_biUnion_left hST)

private lemma indSet_union_disjoint {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) {S T : Set ℕ} (hST : Disjoint S T) :
    indSet (μ := μ) hA (S ∪ T) = indSet hA S + indSet hA T := by
  have hd : Disjoint (⋃ k ∈ S, A k) (⋃ k ∈ T, A k) := by
    rw [Set.disjoint_iUnion₂_left]
    intro i hi
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    exact hdisj (fun heq => Set.disjoint_left.mp hST hi (heq ▸ hj))
  have h1 := ind_union_disjoint (μ := μ)
    (MeasurableSet.biUnion (Set.to_countable S) fun k _ => hA k)
    (MeasurableSet.biUnion (Set.to_countable T) fun k _ => hA k) hd
  dsimp only [indSet]
  rw [← h1]
  apply Lp.ext
  filter_upwards [ind_coeFn _, ind_coeFn _] with ω hx hy
  rw [hx, hy]
  congr 1; ext ω'; simp [or_and_right, exists_or]

private lemma indSet_singleton {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k)) (k : ℕ) :
    indSet (μ := μ) hA {k} = ind (hA k) := by
  dsimp only [indSet]
  apply Lp.ext
  filter_upwards [ind_coeFn _, ind_coeFn (hA k)] with ω hx hy
  rw [hx, hy]; simp

private lemma indSet_finset {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) (s : Finset ℕ) :
    indSet (μ := μ) hA (s : Set ℕ) = ∑ k ∈ s, ind (hA k) := by
  have hbi := ind_biUnion_finset (μ := μ) s (fun k _ => hA k) (fun i _ j _ hij => hdisj hij)
  rw [Finset.sum_attach (s := s) (f := fun k => ind (μ := μ) (hA k))] at hbi
  dsimp only [indSet]
  rw [← hbi]

/-- Partition an infinite set `I ⊆ ℕ` into `K` pairwise disjoint infinite subsets. -/
private lemma infinite_partition_mod {I : Set ℕ} (hI : I.Infinite) {K : ℕ} (hK : 0 < K) :
    ∃ B : Fin K → Set ℕ,
      (∀ t, B t ⊆ I) ∧ (∀ t, (B t).Infinite) ∧
      Pairwise (fun t₁ t₂ => Disjoint (B t₁) (B t₂)) := by
  let e : ℕ → ℕ := Nat.nth (· ∈ I)
  have he_inj : Function.Injective e := Nat.nth_injective hI
  have he_mem : ∀ n, e n ∈ I := fun n => Nat.nth_mem_of_infinite hI n
  let B : Fin K → Set ℕ := fun t => { m | ∃ q : ℕ, m = e (q * K + t.1) }
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro t _ ⟨q, rfl⟩; exact he_mem _
  · intro t
    refine Set.infinite_of_injective_forall_mem
      (f := fun q : ℕ => e (q * K + t.1)) ?_ (fun q => ⟨q, rfl⟩)
    intro q₁ q₂ h
    have h1 := he_inj h
    have : q₁ * K = q₂ * K := by omega
    exact Nat.eq_of_mul_eq_mul_right hK this
  · intro t₁ t₂ hne
    rw [Set.disjoint_left]
    rintro m ⟨q₁, rfl⟩ ⟨q₂, hm⟩
    have h1 := he_inj hm
    have hmod1 : (q₁ * K + t₁.1) % K = t₁.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt t₁.2]
    have hmod2 : (q₂ * K + t₂.1) % K = t₂.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt t₂.2]
    have hmod_eq : (q₁ * K + t₁.1) % K = (q₂ * K + t₂.1) % K := congrArg (· % K) h1
    exact hne (Fin.ext (by omega))

private lemma mul_div_succ_lt (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ) * (δ / (4 * ((n + 1 : ℕ) : ℝ))) < δ / 4 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcpos : 0 < δ / (4 * ((n : ℝ) + 1)) := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  calc (n : ℝ) * (δ / (4 * ((n : ℝ) + 1)))
      < ((n : ℝ) + 1) * (δ / (4 * ((n : ℝ) + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) hcpos
    _ = δ / 4 := by
          rw [mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring

private lemma phillips_step {f : ℕ → (X μ →L[ℝ] ℝ)}
    (hf0 : ∀ x : X μ, Tendsto (fun n => f n x) atTop (nhds 0))
    {M δ : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) (hδ : 0 < δ)
    {K : ℕ} (hK_pos : 0 < K) (hMK : M / (K : ℝ) < δ / 4)
    {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (prev : List ℕ) (I : Set ℕ) (hIinf : I.Infinite) :
    ∃ (m : ℕ) (I' : Set ℕ), m ∈ I ∧ I' ⊆ I ∧ m ∉ I' ∧ I'.Infinite ∧
      (∀ r ∈ prev, r < m) ∧
      (∑ r ∈ prev.toFinset, |f m (ind (hA r))|) < δ / 4 ∧
      absDual (f m) (indSet hA I') < δ / 4 := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let P : Finset ℕ := prev.toFinset
  let c : ℝ := δ / (4 * ((P.card + 1 : ℕ) : ℝ))
  have hc : 0 < c := by positivity
  have hev : ∀ r ∈ P, ∃ N_r : ℕ, ∀ m ≥ N_r, |f m (ind (hA r))| < c := fun r _ => by
    have ht := Metric.tendsto_atTop.mp (hf0 (ind (hA r))) c hc
    rcases ht with ⟨N_r, hN_r⟩
    exact ⟨N_r, fun m hm => by simpa [Real.dist_eq] using hN_r m hm⟩
  choose N_r hN_r using hev
  let N_max : ℕ := P.sup (fun r => r + 1) +
    P.attach.sup (fun r => N_r r.1 r.2)
  rcases Set.infinite_iff_exists_gt.mp hIinf N_max with ⟨m, hmI, hm_gt⟩
  have hm_prev : ∀ r ∈ prev, r < m := fun r hr => by
    have h1 : r + 1 ≤ P.sup (fun r => r + 1) :=
      Finset.le_sup (f := fun r => r + 1) (List.mem_toFinset.mpr hr)
    omega
  have hsum_small : ∑ r ∈ P, |f m (ind (hA r))| < δ / 4 := by
    have hle : ∑ r ∈ P, |f m (ind (hA r))| ≤ (P.card : ℝ) * c := by
      calc ∑ r ∈ P, |f m (ind (hA r))|
          ≤ ∑ _r ∈ P, c := by
              refine Finset.sum_le_sum fun r hr => le_of_lt (hN_r r hr m ?_)
              have h1 : N_r r hr ≤ P.attach.sup (fun x => N_r x.1 x.2) :=
                Finset.le_sup (f := fun x : {x // x ∈ P} => N_r x.1 x.2)
                  (Finset.mem_attach _ ⟨r, hr⟩)
              omega
        _ = (P.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
    exact lt_of_le_of_lt hle (mul_div_succ_lt P.card hδ)
  have hIm_inf : (I \ {m}).Infinite := hIinf.sdiff (Set.finite_singleton m)
  rcases infinite_partition_mod hIm_inf hK_pos with ⟨B, hBsub, hBinf, hBdisj⟩
  have hsum_B : ∑ t : Fin K, absDual (f m) (indSet hA (B t)) ≤ M := by
    have hdisj_U : Pairwise (fun t₁ t₂ : Fin K =>
        Disjoint (⋃ k ∈ B t₁, A k) (⋃ k ∈ B t₂, A k)) := by
      intro t₁ t₂ hne
      rw [Set.disjoint_iUnion₂_left]
      intro i hi
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (fun heq => Set.disjoint_left.mp (hBdisj hne) hi (heq ▸ hj))
    have hU_meas : ∀ t : Fin K, MeasurableSet (⋃ k ∈ B t, A k) :=
      fun t => MeasurableSet.biUnion (Set.to_countable (B t)) fun k _ => hA k
    have hbi := ind_biUnion_finset (μ := μ) (Finset.univ : Finset (Fin K))
      (fun t _ => hU_meas t) (fun t₁ _ t₂ _ hne => hdisj_U hne)
    rw [Finset.sum_attach (s := Finset.univ) (f := fun t => ind (μ := μ) (hU_meas t))] at hbi
    calc ∑ t : Fin K, absDual (f m) (indSet hA (B t))
        = absDual (f m) (∑ t : Fin K, ind (hU_meas t)) := (map_sum _ _ _).symm
      _ = absDual (f m) (ind (Finset.measurableSet_biUnion Finset.univ fun t _ => hU_meas t)) := by
          rw [← hbi]
      _ ≤ absDual (f m) oneLp := absDual_mono (f m) (ind_mono _ _ (subset_univ _))
      _ ≤ ‖absDual (f m)‖ * ‖oneLp (μ := μ)‖ :=
          (le_abs_self _).trans ((absDual (f m)).le_opNorm oneLp)
      _ ≤ ‖f m‖ * 1 := mul_le_mul (absDual_norm_le _) (ind_norm_le _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ M := by rw [mul_one]; exact hM m
  have hex_t : ∃ t : Fin K, absDual (f m) (indSet hA (B t)) < δ / 4 := by
    by_contra hall
    push Not at hall
    have h1 : (K : ℝ) * (δ / 4) ≤ ∑ t : Fin K, absDual (f m) (indSet hA (B t)) := by
      calc (K : ℝ) * (δ / 4) = ∑ _t : Fin K, (δ / 4) := by simp
        _ ≤ ∑ t : Fin K, absDual (f m) (indSet hA (B t)) := Finset.sum_le_sum fun t _ => hall t
    have h2 : M < (K : ℝ) * (δ / 4) := by
      have := (div_lt_iff₀ hK').mp hMK; linarith
    linarith
  rcases hex_t with ⟨t, ht⟩
  exact ⟨m, B t, hmI, (hBsub t).trans sdiff_subset,
    fun hmB => (hBsub t hmB).2 (mem_singleton m), hBinf t, hm_prev, hsum_small, ht⟩

/-- 30-line Phillips diagonal lemma: if `f n → 0` weak* on `L^∞(μ)` with `‖f n‖ ≤ M`,
then for any pairwise disjoint measurable `A : ℕ → Set Ω`, `f n (ind (hA n)) → 0`. -/
private lemma phillips_disjoint {f : ℕ → (X μ →L[ℝ] ℝ)}
    (hf0 : ∀ x : X μ, Tendsto (fun n => f n x) atTop (nhds 0))
    {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    Tendsto (fun n => f n (ind (hA n))) atTop (nhds 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨δ, hδ, hfreq⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * (M + 1) / δ)
  have hK_pos : 0 < K := by
    by_contra h0
    have : K = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : 0 < 4 * (M + 1) / δ := by positivity
    linarith
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hMK : M / (K : ℝ) < δ / 4 := by
    have hlt := (div_lt_iff₀ hδ).mp hK
    rw [div_lt_iff₀ hK']
    linarith
  -- Step 1: Extract infinite index set I₀ where |f n (ind (hA n))| ≥ δ
  let I₀ : Set ℕ := { n | δ ≤ |f n (ind (hA n))| }
  have hI₀_inf : I₀.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    rcases hfreq (N + 1) with ⟨n, hn, hdist⟩
    refine ⟨n, ?_, by omega⟩
    simpa [I₀, Real.dist_eq] using hdist
  have hstep := fun prev I (_ : I ⊆ I₀) hIinf =>
    phillips_step hf0 hM hδ hK_pos hMK hA hdisj prev I hIinf
  -- Build the sequence (m_j, I_j) recursively using a state subtype
  let State := { p : List ℕ × Set ℕ // p.2 ⊆ I₀ ∧ p.2.Infinite }
  let stepFn : State → State := fun s =>
    let h := hstep s.1.1 s.1.2 s.2.1 s.2.2
    ⟨(s.1.1 ++ [h.choose], h.choose_spec.choose),
      h.choose_spec.choose_spec.2.1.trans s.2.1,
      h.choose_spec.choose_spec.2.2.2.1⟩
  let seq : ℕ → State := fun j => Nat.iterate stepFn j ⟨([], I₀), subset_refl _, hI₀_inf⟩
  let m : ℕ → ℕ := fun j => (hstep (seq j).1.1 (seq j).1.2 (seq j).2.1 (seq j).2.2).choose
  let I : ℕ → Set ℕ := fun j => (seq j).1.2
  have hI_succ : ∀ j, I (j + 1) =
      (hstep (seq j).1.1 (seq j).1.2 (seq j).2.1 (seq j).2.2).choose_spec.choose := fun j => by
    simp [I, seq, Function.iterate_succ_apply', stepFn]
  have hm_mem_I : ∀ j, m j ∈ I j := fun j =>
    (hstep (seq j).1.1 (seq j).1.2 (seq j).2.1 (seq j).2.2).choose_spec.choose_spec.1
  have hI_anti : ∀ j, I (j + 1) ⊆ I j := fun j => by
    rw [hI_succ j]
    exact (hstep (seq j).1.1 (seq j).1.2 (seq j).2.1 (seq j).2.2).choose_spec.choose_spec.2.1
  have hI_antitone : Antitone I := antitone_nat_of_succ_le hI_anti
  have hlist_eq : ∀ j, (seq j).1.1 = (List.range j).map m := by
    intro j
    induction j with
    | zero => simp [seq]
    | succ j ih =>
      simp only [seq, Function.iterate_succ_apply', stepFn, List.range_succ, List.map_append,
        List.map_singleton]
      rw [← ih]
  have hm_lt : ∀ {r j : ℕ}, r < j → m r < m j := by
    intro r j hrj
    have hprev := (hstep (seq j).1.1 (seq j).1.2 (seq j).2.1 (seq j).2.2).choose_spec.choose_spec.2.2.2.2.1
    refine hprev (m r) ?_
    rw [hlist_eq j]
    exact List.mem_map.mpr ⟨r, List.mem_range.mpr hrj, rfl⟩
  have hm_strictMono : StrictMono m := fun _ _ h => hm_lt h
  have hm_mem_I0 : ∀ j, m j ∈ I₀ := fun j => (seq j).2.1 (hm_mem_I j)
  have hm_sum_small : ∀ j, ∑ r ∈ Finset.range j, |f (m j) (ind (hA (m r)))| < δ / 4 := by
    intro j
    have hs : ∑ r ∈ (seq j).1.1.toFinset, |f (m j) (ind (hA r))| < δ / 4 :=
      (hstep (seq j).1.1 (seq j).1.2 (seq j).2.1 (seq j).2.2).choose_spec.choose_spec.2.2.2.2.2.1
    rw [hlist_eq j] at hs
    have heq : ((List.range j).map m).toFinset = (Finset.range j).image m := by
      ext x; simp
    rw [heq, Finset.sum_image (fun a _ b _ h => hm_strictMono.injective h)] at hs
    exact hs
  have hm_tail_small : ∀ j, absDual (f (m j)) (indSet hA (I (j + 1))) < δ / 4 := fun j => by
    rw [hI_succ j]
    exact (hstep (seq j).1.1 (seq j).1.2 (seq j).2.1 (seq j).2.2).choose_spec.choose_spec.2.2.2.2.2.2
  -- Define S := range m and contradict f (m j) (indSet hA S) → 0
  let S : Set ℕ := Set.range m
  have hS_lb : ∀ j : ℕ, δ / 2 < |f (m j) (indSet hA S)| := by
    intro j
    let head : Set ℕ := ((Finset.range j).image m : Set ℕ)
    let tail : Set ℕ := { k | ∃ r : ℕ, j < r ∧ m r = k }
    have hS_split : S = head ∪ ({m j} ∪ tail) := by
      ext k
      simp only [S, head, tail, mem_range, mem_union, Finset.mem_coe, Finset.mem_image,
        Finset.mem_range, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨r, rfl⟩
        rcases lt_trichotomy r j with h | rfl | h
        · exact Or.inl ⟨r, h, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨r, h, rfl⟩)
      · rintro (⟨r, _, rfl⟩ | rfl | ⟨r, _, rfl⟩)
        · exact ⟨r, rfl⟩
        · exact ⟨j, rfl⟩
        · exact ⟨r, rfl⟩
    have hd1 : Disjoint {m j} tail := by
      rw [Set.disjoint_left]
      rintro k hk ⟨r, hr, rfl⟩
      rw [mem_singleton_iff] at hk
      exact absurd (hm_strictMono.injective hk) (ne_of_gt hr)
    have hd2 : Disjoint head ({m j} ∪ tail) := by
      rw [Set.disjoint_left]
      rintro k hk (h1 | ⟨r, hr, rfl⟩)
      · simp only [head, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hk
        rcases hk with ⟨r, hr, rfl⟩
        rw [mem_singleton_iff] at h1
        exact absurd (hm_strictMono.injective h1) (ne_of_lt hr)
      · simp only [head, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hk
        rcases hk with ⟨r', hr', hrr⟩
        have := hm_strictMono.injective hrr
        omega
    have hind_S : indSet (μ := μ) hA S =
        (∑ r ∈ Finset.range j, ind (hA (m r))) + ind (hA (m j)) + indSet hA tail := by
      rw [hS_split, indSet_union_disjoint hA hdisj hd2, indSet_union_disjoint hA hdisj hd1,
        indSet_singleton, ← add_assoc]
      congr 2
      rw [indSet_finset hA hdisj ((Finset.range j).image m),
        Finset.sum_image (fun a _ b _ h => hm_strictMono.injective h)]
    have htail_sub : tail ⊆ I (j + 1) := by
      rintro _ ⟨r, hr, rfl⟩
      exact hI_antitone hr (hm_mem_I r)
    have h1 : δ ≤ |f (m j) (ind (hA (m j)))| := hm_mem_I0 j
    have h2 : |f (m j) (∑ r ∈ Finset.range j, ind (hA (m r)))| < δ / 4 := by
      rw [map_sum]
      calc |∑ r ∈ Finset.range j, f (m j) (ind (hA (m r)))|
          ≤ ∑ r ∈ Finset.range j, |f (m j) (ind (hA (m r)))| := Finset.abs_sum_le_sum_abs _ _
        _ < δ / 4 := hm_sum_small j
    have h3 : |f (m j) (indSet hA tail)| < δ / 4 := by
      calc |f (m j) (indSet hA tail)|
          ≤ absDual (f (m j)) (absLp (indSet hA tail)) := abs_apply_le_absDual _ _
        _ = absDual (f (m j)) (indSet hA tail) := by
            have h0 : (0 : X μ) ≤ indSet hA tail := ind_nonneg _
            rw [absLp_of_nonneg h0]
        _ ≤ absDual (f (m j)) (indSet hA (I (j + 1))) :=
            absDual_mono (f (m j)) (indSet_mono hA htail_sub)
        _ < δ / 4 := hm_tail_small j
    rw [hind_S, map_add, map_add]
    have htri : |f (m j) (ind (hA (m j)))| ≤
        |f (m j) (∑ r ∈ Finset.range j, ind (hA (m r))) + f (m j) (ind (hA (m j))) +
          f (m j) (indSet hA tail)| +
        |f (m j) (∑ r ∈ Finset.range j, ind (hA (m r)))| +
        |f (m j) (indSet hA tail)| := by
      have htri1 := abs_add_le (f (m j) (∑ r ∈ Finset.range j, ind (hA (m r))) +
        f (m j) (ind (hA (m j))) + f (m j) (indSet hA tail))
        (-f (m j) (∑ r ∈ Finset.range j, ind (hA (m r))) + (-f (m j) (indSet hA tail)))
      have htri2 := abs_add_le (-f (m j) (∑ r ∈ Finset.range j, ind (hA (m r))))
        (-f (m j) (indSet hA tail))
      simp only [abs_neg] at htri2
      have heq : f (m j) (∑ r ∈ Finset.range j, ind (hA (m r))) + f (m j) (ind (hA (m j))) +
          f (m j) (indSet hA tail) +
          (-f (m j) (∑ r ∈ Finset.range j, ind (hA (m r))) + (-f (m j) (indSet hA tail))) =
          f (m j) (ind (hA (m j))) := by ring
      rw [heq] at htri1
      linarith
    linarith
  have htend : Tendsto (fun j => f (m j) (indSet hA S)) atTop (nhds 0) :=
    (hf0 (indSet hA S)).comp hm_strictMono.tendsto_atTop
  rcases Metric.tendsto_atTop.mp htend (δ / 2) (by positivity) with ⟨J, hJ⟩
  have hlt := hJ J le_rfl
  simp only [Real.dist_eq, sub_zero] at hlt
  linarith [hS_lb J]

/-- Uniform exhaustiveness: for any pairwise disjoint measurable `(E k)`,
`sup_n |f n|(ind (E k)) → 0` as `k → ∞`. -/
private lemma uniform_exhaustive {f : ℕ → (X μ →L[ℝ] ℝ)}
    (hf0 : ∀ x : X μ, Tendsto (fun n => f n x) atTop (nhds 0))
    {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, absDual (f n) (ind (hE k)) ≤ ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- First, for any fixed n, absDual (f n) (ind (hE k)) → 0 as k → ∞
  have hfixed : ∀ n : ℕ, ∃ K_n : ℕ, ∀ k ≥ K_n, absDual (f n) (ind (hE k)) ≤ ε := by
    intro n
    by_contra hnf
    push Not at hnf
    -- Extract m > M / ε + 1 indices where absDual (f n) (ind (hE k)) > ε
    obtain ⟨m, hm⟩ := exists_nat_gt (M / ε)
    have hstep : ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ ε < absDual (f n) (ind (hE k)) := hnf
    let idx : ℕ → ℕ := fun j => Nat.rec (hstep 0).choose (fun _ prev => (hstep (prev + 1)).choose) j
    have hidx_gt : ∀ j, ε < absDual (f n) (ind (hE (idx j))) := by
      intro j; cases j with
      | zero => exact (hstep 0).choose_spec.2
      | succ j => exact (hstep (idx j + 1)).choose_spec.2
    have hidx_sm : StrictMono idx := strictMono_nat_of_lt_succ fun j =>
      lt_of_lt_of_le (Nat.lt_succ_self _) (hstep (idx j + 1)).choose_spec.1
    have hsum_le : ∑ j ∈ Finset.range (m + 1), absDual (f n) (ind (hE (idx j))) ≤ M := by
      have hbi := ind_biUnion_finset (μ := μ) (Finset.range (m + 1))
        (fun j _ => hE (idx j)) (fun i _ j _ hij => hdisj (fun h => hij (hidx_sm.injective h)))
      rw [Finset.sum_attach (s := Finset.range (m + 1)) (f := fun j => ind (μ := μ) (hE (idx j)))] at hbi
      calc ∑ j ∈ Finset.range (m + 1), absDual (f n) (ind (hE (idx j)))
          = absDual (f n) (∑ j ∈ Finset.range (m + 1), ind (hE (idx j))) := (map_sum _ _ _).symm
        _ = absDual (f n) (ind (Finset.measurableSet_biUnion (Finset.range (m + 1))
              fun j _ => hE (idx j))) := by rw [← hbi]
        _ ≤ absDual (f n) oneLp := absDual_mono _ (ind_mono _ _ (subset_univ _))
        _ ≤ ‖absDual (f n)‖ * ‖oneLp (μ := μ)‖ :=
            (le_abs_self _).trans ((absDual (f n)).le_opNorm oneLp)
        _ ≤ ‖f n‖ * 1 := mul_le_mul (absDual_norm_le _) (ind_norm_le _) (norm_nonneg _) (norm_nonneg _)
        _ ≤ M := by rw [mul_one]; exact hM n
    have hsum_gt : ((m + 1 : ℕ) : ℝ) * ε < ∑ j ∈ Finset.range (m + 1),
        absDual (f n) (ind (hE (idx j))) := by
      calc ((m + 1 : ℕ) : ℝ) * ε = ∑ _j ∈ Finset.range (m + 1), ε := by simp
        _ < ∑ j ∈ Finset.range (m + 1), absDual (f n) (ind (hE (idx j))) :=
            Finset.sum_lt_sum_of_nonempty (by simp) fun j _ => hidx_gt j
    have hMlt : M < ((m + 1 : ℕ) : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hm
      push_cast; linarith
    linarith
  -- Construct strictly increasing sequences k_j and n_j with absDual (f (n j)) (ind (hE (k j))) > ε
  have hnext : ∀ (k₀ n₀ : ℕ), ∃ k n : ℕ, k₀ < k ∧ n₀ < n ∧ ε < absDual (f n) (ind (hE k)) := by
    intro k₀ n₀
    choose K_n hK_n using hfixed
    let K_max : ℕ := k₀ + 1 + (Finset.range (n₀ + 1)).sup K_n
    rcases hnot K_max with ⟨k, hk, n, hgt⟩
    refine ⟨k, n, by omega, ?_, hgt⟩
    by_contra hle
    have hn_lt : n < n₀ + 1 := by omega
    have hKn_le : K_n n ≤ (Finset.range (n₀ + 1)).sup K_n :=
      Finset.le_sup (Finset.mem_range.mpr hn_lt)
    have hbound := hK_n n k (by omega)
    linarith
  let pair : ℕ → ℕ × ℕ := fun j =>
    Nat.rec ((hnext 0 0).choose, (hnext 0 0).choose_spec.choose)
      (fun _ p => ((hnext p.1 p.2).choose, (hnext p.1 p.2).choose_spec.choose)) j
  have hpair_gt : ∀ j, ε < absDual (f (pair j).2) (ind (hE (pair j).1)) := by
    intro j; cases j with
    | zero => exact (hnext 0 0).choose_spec.choose_spec.2.2
    | succ j => exact (hnext (pair j).1 (pair j).2).choose_spec.choose_spec.2.2
  have hk_sm : StrictMono (fun j => (pair j).1) := strictMono_nat_of_lt_succ fun j =>
    (hnext (pair j).1 (pair j).2).choose_spec.choose_spec.1
  have hn_sm : StrictMono (fun j => (pair j).2) := strictMono_nat_of_lt_succ fun j =>
    (hnext (pair j).1 (pair j).2).choose_spec.choose_spec.2.1
  -- For each j, extract measurable D j ⊆ E (pair j).1 with |f (pair j).2 (ind (D j))| > ε / 2
  have hD_ex : ∀ j, ∃ (D : Set Ω) (hD : MeasurableSet D),
      D ⊆ E (pair j).1 ∧ ε / 2 < |f (pair j).2 (ind hD)| :=
    fun j => exists_subset_abs_gt (hE (pair j).1) (hpair_gt j)
  choose D hD hDsub hDgt using hD_ex
  have hDdisj : Pairwise (fun i j => Disjoint (D i) (D j)) := fun i j hij =>
    (hdisj (fun h => hij (hk_sm.injective h))).mono (hDsub i) (hDsub j)
  have htend := phillips_disjoint (f := fun j => f (pair j).2)
    (fun x => (hf0 x).comp hn_sm.tendsto_atTop) (fun j => hM (pair j).2) hD hDdisj
  rcases Metric.tendsto_atTop.mp htend (ε / 2) (by positivity) with ⟨J, hJ⟩
  have hlt := hJ J le_rfl
  simp only [Real.dist_eq, sub_zero] at hlt
  linarith [hDgt J]

/-- Construct the control functional `lam := ∑' n, (1/2)^(n+1) • absDual (f n)`. -/
private noncomputable def controlFunc (f : ℕ → (X μ →L[ℝ] ℝ)) : X μ →L[ℝ] ℝ :=
  ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) • absDual (f n)

private lemma controlFunc_summable {f : ℕ → (X μ →L[ℝ] ℝ)} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) :
    Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) • absDual (f n)) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0)
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) * M) ?_ ?_
  · have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ, mul_assoc] using (hgeo.mul_right (1 / 2 : ℝ)).mul_right M
  · intro n
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((absDual_norm_le (f n)).trans (hM n)) (by positivity)

private lemma controlFunc_apply {f : ℕ → (X μ →L[ℝ] ℝ)} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    (x : X μ) :
    controlFunc f x = ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) * absDual (f n) x := by
  have hs := controlFunc_summable hM
  let hev : (X μ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ x
  have h1 := hev.map_tsum hs
  simpa [controlFunc, hev] using h1

private lemma controlFunc_nonneg {f : ℕ → (X μ →L[ℝ] ℝ)} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    {x : X μ} (hx : 0 ≤ x) : 0 ≤ controlFunc f x := by
  rw [controlFunc_apply hM x]
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (absDual_nonneg (f n) hx)

private lemma absDual_le_pow_mul_controlFunc {f : ℕ → (X μ →L[ℝ] ℝ)} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    (n : ℕ) {x : X μ} (hx : 0 ≤ x) :
    absDual (f n) x ≤ (2 : ℝ) ^ (n + 1) * controlFunc f x := by
  have hs_eval : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ (k + 1)) * absDual (f k) x) := by
    let hev : (X μ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ x
    have hhas := (controlFunc_summable hM).hasSum.map hev hev.continuous
    have hfun : (⇑hev ∘ fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) • absDual (f n)) =
        fun k : ℕ => ((1 / 2 : ℝ) ^ (k + 1)) * absDual (f k) x := by
      ext k
      change (((1 / 2 : ℝ) ^ (k + 1)) • absDual (f k)) x = _
      simp [smul_eq_mul]
    exact hfun ▸ hhas.summable
  have hle : ((1 / 2 : ℝ) ^ (n + 1)) * absDual (f n) x ≤
      ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) * absDual (f k) x :=
    Summable.le_tsum hs_eval n (fun k _ => mul_nonneg (by positivity) (absDual_nonneg (f k) hx))
  rw [← controlFunc_apply hM x] at hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have := mul_le_mul_of_nonneg_left hle hpos.le
  have hcancel : (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (n + 1) * absDual (f n) x) = absDual (f n) x := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  linarith

/-- Greedy trap lemma: from uniform exhaustiveness, for every `η > 0` and `δ₀ > 0`,
there exist a measurable set `U` with `lam (ind U) < δ₀` and `δ' > 0` such that
`lam (ind B) < δ' → ∀ n, |f n|(ind (B \ U)) ≤ η`. -/
private lemma greedy_trap {f : ℕ → (X μ →L[ℝ] ℝ)}
    (hf0 : ∀ x : X μ, Tendsto (fun n => f n x) atTop (nhds 0))
    {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    {η δ₀ : ℝ} (hη : 0 < η) (hδ₀ : 0 < δ₀) :
    ∃ (U : Set Ω) (hU : MeasurableSet U) (δ' : ℝ),
      0 < δ' ∧ controlFunc f (ind hU) < δ₀ ∧
      ∀ (B : Set Ω) (hB : MeasurableSet B),
        controlFunc f (ind hB) < δ' → ∀ n : ℕ, absDual (f n) (ind (hB.diff hU)) ≤ η := by
  by_contra hnot
  push Not at hnot
  -- Recursively choose B_k with lam(B_k) < δ₀ / 2^(k+1) and ∃ n_k, |f_{n_k}|(B_k \ ⋃_{j<k} B_j) > η
  have hlam_nn : ∀ x : X μ, 0 ≤ x → 0 ≤ controlFunc f x := fun _ hx => controlFunc_nonneg hM hx
  have hlam_mono : ∀ {x y : X μ}, x ≤ y → controlFunc f x ≤ controlFunc f y := fun h => by
    have := hlam_nn _ (sub_nonneg.mpr h); rw [map_sub] at this; linarith
  have hstep : ∀ (k : ℕ) (U : Set Ω) (hU : MeasurableSet U),
      controlFunc f (ind hU) < δ₀ →
      ∃ (B : Set Ω) (hB : MeasurableSet B) (n : ℕ),
        controlFunc f (ind hB) < δ₀ / (2 : ℝ) ^ (k + 1) ∧
        η < absDual (f n) (ind (hB.diff hU)) := by
    intro k U hU hU_lt
    have hpos : 0 < δ₀ / (2 : ℝ) ^ (k + 1) := by positivity
    rcases hnot U hU (δ₀ / (2 : ℝ) ^ (k + 1)) hpos hU_lt with ⟨B, hB, hBlt, n, hgt⟩
    exact ⟨B, hB, n, hBlt, hgt⟩
  -- Build state (k, U_k, C_k) where U_k = ⋃_{j < k} B_j has lam(U_k) < δ₀ * (1 - 1 / 2^k)
  let State := { p : ℕ × Set Ω // ∃ hU : MeasurableSet p.2,
    controlFunc f (ind hU) ≤ δ₀ * (1 - 1 / (2 : ℝ) ^ p.1) }
  have hinit : ∃ hU : MeasurableSet (∅ : Set Ω),
      controlFunc f (ind hU) ≤ δ₀ * (1 - 1 / (2 : ℝ) ^ 0) :=
    ⟨MeasurableSet.empty, by rw [ind_empty, map_zero]; norm_num⟩
  have hlt_δ₀ : ∀ (k : ℕ), δ₀ * (1 - 1 / (2 : ℝ) ^ k) < δ₀ := fun k => by
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
    nlinarith
  let stepFn : State → State := fun s =>
    let k := s.1.1
    let U := s.1.2
    let hU := s.2.choose
    let hU_le := s.2.choose_spec
    let h := hstep k U hU (lt_of_le_of_lt hU_le (hlt_δ₀ k))
    let B := h.choose
    let hB := h.choose_spec.choose
    ⟨(k + 1, U ∪ B), ⟨hU.union hB, by
      have hB_lt : controlFunc f (ind hB) < δ₀ / (2 : ℝ) ^ (k + 1) :=
        h.choose_spec.choose_spec.choose_spec.1
      have hsub : ind (μ := μ) (hU.union hB) ≤ ind hU + ind hB := ind_union_le hU hB
      calc controlFunc f (ind (hU.union hB))
          ≤ controlFunc f (ind hU + ind hB) := hlam_mono hsub
        _ = controlFunc f (ind hU) + controlFunc f (ind hB) := map_add _ _ _
        _ ≤ δ₀ * (1 - 1 / (2 : ℝ) ^ k) + δ₀ / (2 : ℝ) ^ (k + 1) := by linarith
        _ = δ₀ * (1 - 1 / (2 : ℝ) ^ (k + 1)) := by
            rw [pow_succ]; field_simp; ring⟩⟩
  let seq : ℕ → State := fun k => Nat.iterate stepFn k ⟨(0, ∅), hinit⟩
  have hfst : ∀ k, (seq k).1.1 = k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [seq, Function.iterate_succ_apply']
      exact congrArg (· + 1) ih
  let U : ℕ → Set Ω := fun k => (seq k).1.2
  have hU_meas : ∀ k, MeasurableSet (U k) := fun k => (seq k).2.choose
  let B : ℕ → Set Ω := fun k =>
    (hstep (seq k).1.1 (seq k).1.2 (seq k).2.choose
      (lt_of_le_of_lt (seq k).2.choose_spec (hlt_δ₀ _))).choose
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k =>
    (hstep (seq k).1.1 (seq k).1.2 (seq k).2.choose
      (lt_of_le_of_lt (seq k).2.choose_spec (hlt_δ₀ _))).choose_spec.choose
  have hU_succ : ∀ k, U (k + 1) = U k ∪ B k := fun k => by
    simp [U, B, seq, Function.iterate_succ_apply', stepFn]
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun k => by
    rw [hU_succ k]; exact subset_union_left
  let C : ℕ → Set Ω := fun k => B k \ U k
  have hC_meas : ∀ k, MeasurableSet (C k) := fun k => (hB_meas k).diff (hU_meas k)
  have hC_disj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmem : ω ∈ U j := hU_mono hlt (by rw [hU_succ i]; exact Or.inr hωi.1)
      exact hωj.2 hmem
    · have hmem : ω ∈ U i := hU_mono hgt (by rw [hU_succ j]; exact Or.inr hωj.1)
      exact hωi.2 hmem
  have hC_gt : ∀ k, ∃ n : ℕ, η < absDual (f n) (ind (hC_meas k)) := fun k => by
    let h := hstep (seq k).1.1 (seq k).1.2 (seq k).2.choose
      (lt_of_le_of_lt (seq k).2.choose_spec (hlt_δ₀ _))
    exact ⟨h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.2⟩
  rcases uniform_exhaustive hf0 hM hC_meas hC_disj η hη with ⟨K, hK⟩
  rcases hC_gt K with ⟨n, hgt⟩
  linarith [hK K le_rfl n]

/-- Uniform absolute continuity of `(f n)` with respect to `controlFunc f`, proved with ZERO
countable additivity via iterated `greedy_trap`. -/
private lemma uniform_abs_cont {f : ℕ → (X μ →L[ℝ] ℝ)}
    (hf0 : ∀ x : X μ, Tendsto (fun n => f n x) atTop (nhds 0))
    {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) :
    ∀ ε > 0, ∃ δ > 0, ∀ (E : Set Ω) (hE : MeasurableSet E),
      controlFunc f (ind hE) < δ → ∀ n : ℕ, absDual (f n) (ind hE) ≤ ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Inductive state: (k, U_k, δ_k') with U_k measurable, δ_k' > 0, and
  -- ∀ B, lam(B) < δ_k' → ∀ n, |f n|(B \ U_k) ≤ ε / 2 * (1 - 1 / 2^k)
  let Inv (k : ℕ) (U : Set Ω) (hU : MeasurableSet U) (δ' : ℝ) : Prop :=
    0 < δ' ∧ ∀ (B : Set Ω) (hB : MeasurableSet B),
      controlFunc f (ind hB) < δ' → ∀ n : ℕ,
        absDual (f n) (ind (hB.diff hU)) ≤ (ε / 2) * (1 - 1 / (2 : ℝ) ^ k)
  let State := { p : (ℕ × Set Ω) × ℝ // ∃ hU : MeasurableSet p.1.2, Inv p.1.1 p.1.2 hU p.2 }
  have hinit : ∃ hU : MeasurableSet (univ : Set Ω), Inv 0 univ hU 1 := by
    refine ⟨MeasurableSet.univ, zero_lt_one, fun B hB _ n => ?_⟩
    have : ind (μ := μ) (hB.diff MeasurableSet.univ) = 0 := by
      rw [← ind_empty (μ := μ)]
      apply Lp.ext
      filter_upwards [ind_coeFn _, ind_coeFn _] with ω h1 h2
      rw [h1, h2]; simp
    rw [this, map_zero]; norm_num
  have hstep_ex : ∀ s : State,
      ∃ (W : Set Ω) (hW : MeasurableSet W) (δ'' : ℝ) (n : ℕ),
        Inv (s.1.1.1 + 1) (s.1.1.2 ∩ W) (s.2.choose.inter hW) (min s.1.2 δ'') ∧
        ε / 4 < absDual (f n) (ind (s.2.choose.diff (s.2.choose.inter hW))) := by
    intro s
    let k := s.1.1.1
    let U := s.1.1.2
    let δ' := s.1.2
    let hU := s.2.choose
    have hInv := s.2.choose_spec
    rcases hnot δ' hInv.1 with ⟨B, hB, hBlt, n, hBgt⟩
    -- |f n|(U) ≥ |f n|(B ∩ U) = |f n|(B) - |f n|(B \ U) > ε - ε / 2 = ε / 2
    have hUn : ε / 2 < absDual (f n) (ind hU) := by
      have hBU_sub : B ∩ U ⊆ U := inter_subset_right
      have hdiff_le := hInv.2 B hB hBlt n
      have hbound : (ε / 2) * (1 - 1 / (2 : ℝ) ^ k) < ε / 2 := by
        have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
        nlinarith
      have hsplit : ind (μ := μ) hB = ind (hB.inter hU) + ind (hB.diff hU) := by
        have hd : Disjoint (B ∩ U) (B \ U) :=
          Set.disjoint_left.mpr fun ω h1 h2 => h2.2 h1.2
        have h1 := ind_union_disjoint (μ := μ) (hB.inter hU) (hB.diff hU) hd
        rw [← h1]
        apply Lp.ext
        filter_upwards [ind_coeFn hB, ind_coeFn ((hB.inter hU).union (hB.diff hU))] with ω hx hy
        rw [hx, hy, Set.inter_union_sdiff]
      have h1 : absDual (f n) (ind hB) = absDual (f n) (ind (hB.inter hU)) +
          absDual (f n) (ind (hB.diff hU)) := by
        rw [hsplit, map_add]
      have h2 : absDual (f n) (ind (hB.inter hU)) ≤ absDual (f n) (ind hU) :=
        absDual_mono (f n) (ind_mono _ _ hBU_sub)
      linarith
    -- Call greedy_trap with η_k = ε / 2^(k+2) and δ₀ = (ε / 4) / 2^(n + 1)
    let η_k : ℝ := ε / (2 : ℝ) ^ (k + 2)
    let δ₀ : ℝ := (ε / 4) / (2 : ℝ) ^ (n + 1)
    rcases greedy_trap hf0 hM (η := η_k) (δ₀ := δ₀) (by positivity) (by positivity) with
      ⟨W, hW, δ'', hδ'', hWlt, hWtrap⟩
    refine ⟨W, hW, δ'', n, ?_, ?_⟩
    · refine ⟨lt_min hInv.1 hδ'', fun C hC hClt m => ?_⟩
      have hC_sub : ind (μ := μ) (hC.diff (hU.inter hW)) ≤
          ind (hC.diff hU) + ind (hC.diff hW) := by
        rw [ae_le_iff]
        filter_upwards [ind_coeFn (hC.diff (hU.inter hW)),
          Lp.coeFn_add (ind (hC.diff hU)) (ind (hC.diff hW)),
          ind_coeFn (hC.diff hU), ind_coeFn (hC.diff hW)] with ω h1 ha h2 h3
        rw [h1, ha, Pi.add_apply, h2, h3]
        by_cases hc : ω ∈ C <;> by_cases hu : ω ∈ s.1.1.2 <;> by_cases hw : ω ∈ W <;>
          simp [hc, hu, hw]
      have h1 := hInv.2 C hC (lt_of_lt_of_le hClt (min_le_left _ _)) m
      have h2 := hWtrap C hC (lt_of_lt_of_le hClt (min_le_right _ _)) m
      calc absDual (f m) (ind (hC.diff (hU.inter hW)))
          ≤ absDual (f m) (ind (hC.diff hU) + ind (hC.diff hW)) := absDual_mono _ hC_sub
        _ = absDual (f m) (ind (hC.diff hU)) + absDual (f m) (ind (hC.diff hW)) := map_add _ _ _
        _ ≤ (ε / 2) * (1 - 1 / (2 : ℝ) ^ k) + η_k := by linarith
        _ = (ε / 2) * (1 - 1 / (2 : ℝ) ^ (k + 1)) := by
            dsimp only [η_k]; rw [pow_succ, pow_succ]; field_simp; ring
    · -- |f n|(U \ (U ∩ W)) = |f n|(U) - |f n|(U ∩ W) > ε / 2 - ε / 4 = ε / 4
      have hUW_lt : absDual (f n) (ind (hU.inter hW)) < ε / 4 := by
        calc absDual (f n) (ind (hU.inter hW))
            ≤ absDual (f n) (ind hW) := absDual_mono _ (ind_mono _ _ inter_subset_right)
          _ ≤ (2 : ℝ) ^ (n + 1) * controlFunc f (ind hW) :=
              absDual_le_pow_mul_controlFunc hM n (ind_nonneg hW)
          _ < (2 : ℝ) ^ (n + 1) * δ₀ := by gcongr
          _ = ε / 4 := by dsimp only [δ₀]; field_simp
      rw [ind_sdiff hU (hU.inter hW) inter_subset_left, map_sub]
      linarith
  let stepFn : State → State := fun s =>
    let h := hstep_ex s
    let W := h.choose
    let hW := h.choose_spec.choose
    let δ'' := h.choose_spec.choose_spec.choose
    ⟨((s.1.1.1 + 1, s.1.1.2 ∩ W), min s.1.2 δ''),
      ⟨s.2.choose.inter hW, h.choose_spec.choose_spec.choose_spec.choose_spec.1⟩⟩
  let seq : ℕ → State := fun k => Nat.iterate stepFn k ⟨((0, univ), 1), hinit⟩
  let U : ℕ → Set Ω := fun k => (seq k).1.1.2
  have hU_meas : ∀ k, MeasurableSet (U k) := fun k => (seq k).2.choose
  have hU_succ : ∀ k, U (k + 1) = U k ∩ (hstep_ex (seq k)).choose := fun k => by
    simp only [U, seq, Function.iterate_succ_apply', stepFn]
  have hU_anti : ∀ k, U (k + 1) ⊆ U k := fun k => by
    rw [hU_succ k]; exact inter_subset_left
  have hU_antitone : Antitone U := antitone_nat_of_succ_le hU_anti
  let E : ℕ → Set Ω := fun k => U k \ U (k + 1)
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k => (hU_meas k).diff (hU_meas (k + 1))
  have hE_disj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hωi.2 (hU_antitone hlt hωj.1)
    · exact hωj.2 (hU_antitone hgt hωi.1)
  have hE_gt : ∀ k, ∃ n : ℕ, ε / 4 < absDual (f n) (ind (hE_meas k)) := fun k => by
    let h := hstep_ex (seq k)
    refine ⟨h.choose_spec.choose_spec.choose_spec.choose, ?_⟩
    have hEq : ind (μ := μ) (hE_meas k) =
        ind ((seq k).2.choose.diff ((seq k).2.choose.inter h.choose_spec.choose)) := by
      apply Lp.ext
      filter_upwards [ind_coeFn (hE_meas k), ind_coeFn _] with ω h1 h2
      rw [h1, h2]
      change (U k \ U (k + 1)).indicator _ ω = _
      rw [hU_succ k]
    rw [hEq]
    exact h.choose_spec.choose_spec.choose_spec.choose_spec.2
  rcases uniform_exhaustive hf0 hM hE_meas hE_disj (ε / 4) (by positivity) with ⟨K, hK⟩
  rcases hE_gt K with ⟨n, hgt⟩
  linarith [hK K le_rfl n]

/-- Uniform truncation bound: for every `ε > 0`, there exists `C > 0` such that
`∀ n, posDual (absDual (f n) - C • controlFunc f) oneLp ≤ ε`. -/
private lemma uniform_truncation {f : ℕ → (X μ →L[ℝ] ℝ)}
    (hf0 : ∀ x : X μ, Tendsto (fun n => f n x) atTop (nhds 0))
    {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) :
    ∀ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      posDual (absDual (f n) - C • controlFunc f) oneLp ≤ ε := by
  intro ε hε
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0)
  rcases uniform_abs_cont hf0 hM ε hε with ⟨δ, hδ, hvac⟩
  let C : ℝ := (M + 1) / δ
  refine ⟨C, by positivity, fun n => ?_⟩
  rw [oneLp, posDual_ind_eq_sSup _ MeasurableSet.univ]
  refine csSup_le ⟨0, ∅, MeasurableSet.empty, empty_subset _, by rw [ind_empty, map_zero]⟩ ?_
  rintro r ⟨A, hA, _, rfl⟩
  change absDual (f n) (ind hA) - C * controlFunc f (ind hA) ≤ ε
  by_cases hlt : controlFunc f (ind hA) < δ
  · have h1 := hvac A hA hlt n
    have h2 : 0 ≤ C * controlFunc f (ind hA) :=
      mul_nonneg (by positivity) (controlFunc_nonneg hM (ind_nonneg hA))
    linarith
  · have hge : δ ≤ controlFunc f (ind hA) := le_of_not_gt hlt
    have h1 : absDual (f n) (ind hA) ≤ M := by
      calc absDual (f n) (ind hA)
          ≤ ‖absDual (f n)‖ * ‖ind (μ := μ) hA‖ :=
              (le_abs_self _).trans ((absDual (f n)).le_opNorm _)
        _ ≤ ‖f n‖ * 1 := mul_le_mul (absDual_norm_le _) (ind_norm_le _) (norm_nonneg _) (norm_nonneg _)
        _ ≤ M := by rw [mul_one]; exact hM n
    have h2 : M + 1 ≤ C * controlFunc f (ind hA) := by
      calc M + 1 = C * δ := by dsimp only [C]; field_simp [ne_of_gt hδ]
        _ ≤ C * controlFunc f (ind hA) := mul_le_mul_of_nonneg_left hge (by positivity)
    linarith

end ExhaustiveControl

/-! ### Main Theorem: Grothendieck property of `L^∞(μ)` -/

theorem solution :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
      HasGrothendieckProperty (MeasureTheory.Lp ℝ ⊤ μ) := by
  intro Ω _ μ f g hfg Φ
  -- Reduce to g = 0 by setting f' n := f n - g
  let f' : ℕ → (X μ →L[ℝ] ℝ) := fun n => f n - g
  have hf'0 : ∀ x : X μ, Tendsto (fun n => f' n x) atTop (nhds 0) := fun x => by
    simpa [f', sub_self] using (hfg x).sub_const (g x)
  suffices hmain : Tendsto (fun n => Φ (f' n)) atTop (nhds 0) by
    have h1 := hmain.add_const (Φ g)
    simpa [f', map_sub] using h1
  -- Uniform boundedness by Banach-Steinhaus
  have hpt_bdd : ∀ x : X μ, ∃ C : ℝ, ∀ n : ℕ, ‖f' n x‖ ≤ C := fun x => by
    rcases (Metric.tendsto_atTop.mp (hf'0 x) 1 zero_lt_one) with ⟨N, hN⟩
    by_cases hN0 : N = 0
    · refine ⟨1, fun n => ?_⟩
      have := hN n (by omega)
      simpa [Real.dist_eq] using le_of_lt this
    · refine ⟨1 + (Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN0)
        (fun n => ‖f' n x‖), fun n => ?_⟩
      by_cases hn : n < N
      · have hle := Finset.le_sup' (f := fun n => ‖f' n x‖) (Finset.mem_range.mpr hn)
        linarith
      · have hlt := hN n (by omega)
        simp only [Real.dist_eq, sub_zero] at hlt
        have hnn : 0 ≤ (Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN0)
            (fun n => ‖f' n x‖) :=
          le_trans (norm_nonneg _) (Finset.le_sup' (f := fun n => ‖f' n x‖)
            (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)))
        rw [Real.norm_eq_abs]; linarith
  obtain ⟨M, hM⟩ := banach_steinhaus hpt_bdd
  -- Control functional lam := ∑' n, (1/2)^(n+1) • absDual (f' n)
  let lam : X μ →L[ℝ] ℝ := controlFunc f'
  have hlam_nn : ∀ x : X μ, 0 ≤ x → 0 ≤ lam x := fun _ hx => controlFunc_nonneg hM hx
  -- Define α : X μ →L[ℝ] ℝ by α x := Φ (lam.comp (mulLp x))
  let mulAction : X μ →L[ℝ] (X μ →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun x => lam.comp (mulLp x)
        map_add' := fun x₁ x₂ => by ext y; simp [mulLp_add_left]
        map_smul' := fun r x => by ext y; simp [mulLp_smul_left] }
      ‖lam‖
      (fun x => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg lam) (norm_nonneg x))
        fun y => by
          calc ‖lam (mulLp x y)‖
              ≤ ‖lam‖ * ‖mulLp x y‖ := lam.le_opNorm _
            _ ≤ ‖lam‖ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (mulLp_norm_le x y) (norm_nonneg lam)
            _ = ‖lam‖ * ‖x‖ * ‖y‖ := by ring)
  let α : X μ →L[ℝ] ℝ := Φ.comp mulAction
  have hα_bound : ∀ x : X μ, 0 ≤ x → |α x| ≤ ‖Φ‖ * lam x := by
    intro x hx
    have hnorm_mx : ‖mulAction x‖ ≤ lam x := by
      refine ContinuousLinearMap.opNorm_le_bound _ (hlam_nn x hx) fun y => ?_
      change |lam (mulLp x y)| ≤ lam x * ‖y‖
      have h1 : lam (mulLp x y) ≤ lam (‖y‖ • x) := by
        have hle : mulLp x y ≤ ‖y‖ • x := by
          rw [ae_le_iff]
          filter_upwards [mulLp_coeFn x y, Lp.coeFn_smul ‖y‖ x,
            ae_le_iff.mp hx, Lp.coeFn_zero ℝ ⊤ μ, ae_abs_le_norm y] with ω hm hs hx0 h0 hy
          rw [h0, Pi.zero_apply] at hx0
          rw [hm, hs, Pi.smul_apply, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) hy) hx0
        have := hlam_nn _ (sub_nonneg.mpr hle); rw [map_sub] at this; linarith
      have h2 : -(lam (‖y‖ • x)) ≤ lam (mulLp x y) := by
        have hle : -(‖y‖ • x) ≤ mulLp x y := by
          rw [ae_le_iff]
          filter_upwards [Lp.coeFn_neg (‖y‖ • x), Lp.coeFn_smul ‖y‖ x, mulLp_coeFn x y,
            ae_le_iff.mp hx, Lp.coeFn_zero ℝ ⊤ μ, ae_abs_le_norm y] with ω hn hs hm hx0 h0 hy
          rw [h0, Pi.zero_apply] at hx0
          rw [hn, Pi.neg_apply, hs, Pi.smul_apply, smul_eq_mul, hm]
          have := (abs_le.mp hy).1
          nlinarith
        have := hlam_nn _ (sub_nonneg.mpr hle); rw [map_sub, map_neg] at this; linarith
      rw [map_smul, smul_eq_mul] at h1 h2
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    calc |α x| = ‖Φ (mulAction x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Φ‖ * ‖mulAction x‖ := Φ.le_opNorm _
      _ ≤ ‖Φ‖ * lam x := mul_le_mul_of_nonneg_left hnorm_mx (norm_nonneg Φ)
  -- Show Tendsto (fun n => Φ (f' n)) atTop (nhds 0) via Metric.tendsto_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (6 * (2 * ‖Φ‖ + 2))
  have hη : 0 < η := by positivity
  rcases uniform_truncation hf'0 hM η hη with ⟨C, hC, htrunc⟩
  let ε' : ℝ := ε / (12 * (C + 1))
  have hε' : 0 < ε' := by positivity
  -- Approximate α + ‖Φ‖ • lam by a simple function s via bochner_phillips
  let ψα : X μ →L[ℝ] ℝ := α + ‖Φ‖ • lam
  have hψα0 : ∀ x : X μ, 0 ≤ x → 0 ≤ ψα x := fun x hx => by
    change 0 ≤ α x + ‖Φ‖ * lam x
    linarith [(abs_le.mp (hα_bound x hx)).1]
  have hψαC : ∀ x : X μ, 0 ≤ x → ψα x ≤ (2 * ‖Φ‖ + 1) * lam x := fun x hx => by
    change α x + ‖Φ‖ * lam x ≤ (2 * ‖Φ‖ + 1) * lam x
    have := (abs_le.mp (hα_bound x hx)).2
    have := hlam_nn x hx
    linarith
  rcases bochner_phillips ψα lam hlam_nn hψα0 (C := 2 * ‖Φ‖ + 1) (by positivity) hψαC hε' with
    ⟨N, B, hB, c, hBdisj, hc, hα_approx⟩
  let s : X μ := (∑ i : Fin N, c i • ind (hB i)) - ‖Φ‖ • oneLp
  have hs_norm : ‖s‖ ≤ ‖Φ‖ + 1 := by
    have hsum_ae : (((∑ i : Fin N, c i • ind (μ := μ) (hB i)) : X μ) : Ω → ℝ) =ᵐ[μ]
        fun ω => ∑ i : Fin N, c i * (B i).indicator (fun _ => (1 : ℝ)) ω := by
      have hall : ∀ᵐ ω ∂μ, ∀ i : Fin N, ((c i • ind (μ := μ) (hB i) : X μ) : Ω → ℝ) ω =
          c i * (B i).indicator (fun _ => (1 : ℝ)) ω := ae_all_iff.mpr fun i => by
        filter_upwards [Lp.coeFn_smul (c i) (ind (hB i)), ind_coeFn (hB i)] with ω h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      filter_upwards [coeFn_finset_sum Finset.univ (fun i : Fin N => c i • ind (μ := μ) (hB i)),
        hall] with ω hs ha
      rw [hs]; exact Finset.sum_congr rfl fun i _ => ha i
    refine norm_le_of_ae_abs_le (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (∑ i : Fin N, c i • ind (hB i)) (‖Φ‖ • oneLp),
      hsum_ae, Lp.coeFn_smul ‖Φ‖ oneLp, oneLp_coeFn] with ω hsub hs hsm ho
    rw [hsub, Pi.sub_apply, hs, hsm, Pi.smul_apply, smul_eq_mul, ho, mul_one]
    by_cases hex : ∃ i : Fin N, ω ∈ B i
    · rcases hex with ⟨i0, hi0⟩
      have hval : ∑ i : Fin N, c i * (B i).indicator (fun _ => (1 : ℝ)) ω = c i0 := by
        rw [Finset.sum_eq_single i0]
        · simp [hi0]
        · intro j _ hji
          have hnot : ω ∉ B j := fun hj => Set.disjoint_left.mp (hBdisj hji) hj hi0
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hval, abs_le]
      exact ⟨by linarith [(hc i0).1], by linarith [(hc i0).2]⟩
    · push Not at hex
      have hval : ∑ i : Fin N, c i * (B i).indicator (fun _ => (1 : ℝ)) ω = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hex i]
      rw [hval, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg Φ)]
      linarith
  have hα_s_approx : ‖α - mulAction s‖ ≤ ε' := by
    have heq : α - mulAction s =
        ψα - ∑ i : Fin N, c i • (lam.comp (mulLp (ind (hB i)))) := by
      ext y
      have hL : (α - mulAction s) y = α y - lam (mulLp s y) := rfl
      have hR : (ψα - ∑ i : Fin N, c i • (lam.comp (mulLp (ind (hB i))))) y =
          (α y + ‖Φ‖ * lam y) - ∑ i : Fin N, c i * lam (mulLp (ind (hB i)) y) := by
        simp only [ψα, FunLike.coe_sub, FunLike.coe_add,
          FunLike.coe_sum, FunLike.coe_smul,
          ContinuousLinearMap.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul]
      have hms : mulLp s y = (∑ i : Fin N, c i • mulLp (ind (hB i)) y) - ‖Φ‖ • y := by
        dsimp only [s]
        rw [mulLp_comm, map_sub, map_sum, map_smul, mulLp_comm y oneLp, mulLp_oneLp]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, mulLp_comm]
      rw [hL, hR, hms, map_sub, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul]
      ring
    rw [heq]; exact hα_approx
  -- Key lemma: for ANY 0 ≤ φ ≤ C • lam, |Φ φ - φ s| ≤ C * ε'
  have hΦ_bdd_approx : ∀ φ : X μ →L[ℝ] ℝ,
      (∀ x : X μ, 0 ≤ x → 0 ≤ φ x) → (∀ x : X μ, 0 ≤ x → φ x ≤ C * lam x) →
      |Φ φ - φ s| ≤ C * ε' := by
    intro φ hφ0 hφC
    refine le_of_forall_pos_le_add fun γ hγ => ?_
    let δ : ℝ := γ / (‖Φ‖ + ‖s‖ + 1)
    have hδ : 0 < δ := by positivity
    rcases bochner_phillips φ lam hlam_nn hφ0 hC hφC hδ with
      ⟨m, A, hA, d, hAdisj, hd, hφ_approx⟩
    let ψ : X μ →L[ℝ] ℝ := ∑ i : Fin m, d i • (lam.comp (mulLp (ind (hA i))))
    let u : X μ := ∑ i : Fin m, d i • ind (hA i)
    have hu_norm : ‖u‖ ≤ C := by
      have hsum_ae : (u : Ω → ℝ) =ᵐ[μ]
          fun ω => ∑ i : Fin m, d i * (A i).indicator (fun _ => (1 : ℝ)) ω := by
        have hall : ∀ᵐ ω ∂μ, ∀ i : Fin m, ((d i • ind (μ := μ) (hA i) : X μ) : Ω → ℝ) ω =
            d i * (A i).indicator (fun _ => (1 : ℝ)) ω := ae_all_iff.mpr fun i => by
          filter_upwards [Lp.coeFn_smul (d i) (ind (hA i)), ind_coeFn (hA i)] with ω h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        filter_upwards [coeFn_finset_sum Finset.univ (fun i : Fin m => d i • ind (μ := μ) (hA i)),
          hall] with ω hs ha
        rw [hs]; exact Finset.sum_congr rfl fun i _ => ha i
      refine norm_le_of_ae_abs_le hC.le ?_
      filter_upwards [hsum_ae] with ω hs
      rw [hs]
      by_cases hex : ∃ i : Fin m, ω ∈ A i
      · rcases hex with ⟨i0, hi0⟩
        have hval : ∑ i : Fin m, d i * (A i).indicator (fun _ => (1 : ℝ)) ω = d i0 := by
          rw [Finset.sum_eq_single i0]
          · simp [hi0]
          · intro j _ hji
            have hnot : ω ∉ A j := fun hj => Set.disjoint_left.mp (hAdisj hji) hj hi0
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [hval, abs_of_nonneg (hd i0).1]; exact (hd i0).2
      · push Not at hex
        have hval : ∑ i : Fin m, d i * (A i).indicator (fun _ => (1 : ℝ)) ω = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hex i]
        rw [hval, abs_zero]; exact hC.le
    have hψ_id : Φ ψ - ψ s = (α - mulAction s) u := by
      have h1 : Φ ψ = α u := by
        simp only [ψ, u, α, ContinuousLinearMap.comp_apply, map_sum, map_smul]
        rfl
      have h2 : ψ s = mulAction s u := by
        have hL : ψ s = ∑ i : Fin m, d i * lam (mulLp (ind (hA i)) s) := by
          simp only [ψ, FunLike.coe_sum, Finset.sum_apply,
            FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
            smul_eq_mul]
        have hR : mulAction s u = lam (mulLp s u) := rfl
        rw [hL, hR]
        dsimp only [u]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, mulLp_comm, map_smul, smul_eq_mul]
      rw [h1, h2]; rfl
    have h1 : |Φ ψ - ψ s| ≤ C * ε' := by
      rw [hψ_id]
      calc |(α - mulAction s) u| = ‖(α - mulAction s) u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖α - mulAction s‖ * ‖u‖ := (α - mulAction s).le_opNorm u
        _ ≤ ε' * C := mul_le_mul hα_s_approx hu_norm (norm_nonneg u) hε'.le
        _ = C * ε' := mul_comm _ _
    have h2 : |Φ (φ - ψ)| ≤ ‖Φ‖ * δ := by
      calc |Φ (φ - ψ)| = ‖Φ (φ - ψ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Φ‖ * ‖φ - ψ‖ := Φ.le_opNorm _
        _ ≤ ‖Φ‖ * δ := mul_le_mul_of_nonneg_left hφ_approx (norm_nonneg Φ)
    have h3 : |(φ - ψ) s| ≤ ‖s‖ * δ := by
      calc |(φ - ψ) s| = ‖(φ - ψ) s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ - ψ‖ * ‖s‖ := (φ - ψ).le_opNorm s
        _ ≤ δ * ‖s‖ := mul_le_mul_of_nonneg_right hφ_approx (norm_nonneg s)
        _ = ‖s‖ * δ := mul_comm _ _
    have h4 : (‖Φ‖ + ‖s‖) * δ ≤ γ := by
      dsimp only [δ]
      have hpos : 0 < ‖Φ‖ + ‖s‖ + 1 := by positivity
      calc (‖Φ‖ + ‖s‖) * (γ / (‖Φ‖ + ‖s‖ + 1))
          ≤ (‖Φ‖ + ‖s‖ + 1) * (γ / (‖Φ‖ + ‖s‖ + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = γ := mul_div_cancel₀ γ (ne_of_gt hpos)
    have hsplit : Φ φ - φ s = (Φ ψ - ψ s) + Φ (φ - ψ) + (-(φ - ψ) s) := by
      have hΦsub : Φ (φ - ψ) = Φ φ - Φ ψ := map_sub Φ φ ψ
      have hsub : (φ - ψ) s = φ s - ψ s := rfl
      linarith
    rw [hsplit]
    have htri := abs_add_le ((Φ ψ - ψ s) + Φ (φ - ψ)) (-(φ - ψ) s)
    have htri2 := abs_add_le (Φ ψ - ψ s) (Φ (φ - ψ))
    simp only [abs_neg] at htri
    linarith
  -- Now compare Φ (f' n) with f' n s for every n using truncation
  have hdiff_all : ∀ n : ℕ, |Φ (f' n) - f' n s| ≤ 5 * ε / 6 := by
    intro n
    let p := posDual (f' n)
    let q := negDual (f' n)
    let p_hi := posDual (p - C • lam)
    let p_lo := p - p_hi
    let q_hi := posDual (q - C • lam)
    let q_lo := q - q_hi
    have hp_hi_norm : ‖p_hi‖ ≤ η := by
      rw [norm_eq_of_nonneg (fun _ hx => posDual_nonneg _ hx)]
      calc p_hi oneLp
          ≤ posDual (absDual (f' n) - C • lam) oneLp := by
              dsimp only [p_hi]
              have hone0 : (0 : X μ) ≤ oneLp := ind_nonneg MeasurableSet.univ
              rw [posDual_eq_sSup_nonneg _ hone0, posDual_eq_sSup_nonneg _ hone0]
              refine csSup_le ⟨0, 0, le_rfl, ind_nonneg _, map_zero _⟩ ?_
              rintro r ⟨y, hy0, hy1, rfl⟩
              have hle : (p - C • lam) y ≤ (absDual (f' n) - C • lam) y := by
                change p y - C * lam y ≤ absDual (f' n) y - C * lam y
                have hadd : absDual (f' n) y = posDual (f' n) y + negDual (f' n) y := by
                  rw [← posDual_add_negDual]; rfl
                linarith [negDual_nonneg (f' n) hy0]
              refine hle.trans (le_csSup ⟨‖absDual (f' n) - C • lam‖ * ‖oneLp (μ := μ)‖, ?_⟩
                ⟨y, hy0, hy1, rfl⟩)
              rintro s ⟨z, hz0, hz1, rfl⟩
              exact (le_abs_self _).trans (((absDual (f' n) - C • lam).le_opNorm z).trans
                (mul_le_mul_of_nonneg_left
                  (norm_le_of_le_abs (le_trans (neg_nonpos.mpr (ind_nonneg _)) hz0) hz1)
                  (norm_nonneg _)))
        _ ≤ η := htrunc n
    have hq_hi_norm : ‖q_hi‖ ≤ η := by
      rw [norm_eq_of_nonneg (fun _ hx => posDual_nonneg _ hx)]
      calc q_hi oneLp
          ≤ posDual (absDual (f' n) - C • lam) oneLp := by
              dsimp only [q_hi]
              have hone0 : (0 : X μ) ≤ oneLp := ind_nonneg MeasurableSet.univ
              rw [posDual_eq_sSup_nonneg _ hone0, posDual_eq_sSup_nonneg _ hone0]
              refine csSup_le ⟨0, 0, le_rfl, ind_nonneg _, map_zero _⟩ ?_
              rintro r ⟨y, hy0, hy1, rfl⟩
              have hle : (q - C • lam) y ≤ (absDual (f' n) - C • lam) y := by
                change q y - C * lam y ≤ absDual (f' n) y - C * lam y
                have hadd : absDual (f' n) y = posDual (f' n) y + negDual (f' n) y := by
                  rw [← posDual_add_negDual]; rfl
                linarith [posDual_nonneg (f' n) hy0]
              refine hle.trans (le_csSup ⟨‖absDual (f' n) - C • lam‖ * ‖oneLp (μ := μ)‖, ?_⟩
                ⟨y, hy0, hy1, rfl⟩)
              rintro s ⟨z, hz0, hz1, rfl⟩
              exact (le_abs_self _).trans (((absDual (f' n) - C • lam).le_opNorm z).trans
                (mul_le_mul_of_nonneg_left
                  (norm_le_of_le_abs (le_trans (neg_nonpos.mpr (ind_nonneg _)) hz0) hz1)
                  (norm_nonneg _)))
        _ ≤ η := htrunc n
    have hp_lo_0 : ∀ x : X μ, 0 ≤ x → 0 ≤ p_lo x := fun x hx => by
      change 0 ≤ p x - p_hi x
      have : p_hi x ≤ p x := by
        rw [posDual_eq_sSup_nonneg _ hx]
        refine csSup_le ⟨0, 0, le_rfl, hx, map_zero _⟩ ?_
        rintro r ⟨y, hy0, hyx, rfl⟩
        change p y - C * lam y ≤ p x
        have h1 : p y ≤ p x := by
          have := posDual_nonneg (f' n) (sub_nonneg.mpr hyx); rw [map_sub] at this; linarith
        have h2 : 0 ≤ C * lam y := mul_nonneg hC.le (hlam_nn y hy0)
        linarith
      linarith
    have hp_lo_C : ∀ x : X μ, 0 ≤ x → p_lo x ≤ C * lam x := fun x hx => by
      change p x - p_hi x ≤ C * lam x
      have hneg := negDual_nonneg (p - C • lam) hx
      have hsub : p_hi x - negDual (p - C • lam) x = p x - C * lam x :=
        congrArg (fun φ : X μ →L[ℝ] ℝ => φ x) (posDual_sub_negDual (p - C • lam))
      linarith
    have hq_lo_0 : ∀ x : X μ, 0 ≤ x → 0 ≤ q_lo x := fun x hx => by
      change 0 ≤ q x - q_hi x
      have : q_hi x ≤ q x := by
        rw [posDual_eq_sSup_nonneg _ hx]
        refine csSup_le ⟨0, 0, le_rfl, hx, map_zero _⟩ ?_
        rintro r ⟨y, hy0, hyx, rfl⟩
        change q y - C * lam y ≤ q x
        have h1 : q y ≤ q x := by
          have := negDual_nonneg (f' n) (sub_nonneg.mpr hyx); rw [map_sub] at this; linarith
        have h2 : 0 ≤ C * lam y := mul_nonneg hC.le (hlam_nn y hy0)
        linarith
      linarith
    have hq_lo_C : ∀ x : X μ, 0 ≤ x → q_lo x ≤ C * lam x := fun x hx => by
      change q x - q_hi x ≤ C * lam x
      have hneg := negDual_nonneg (q - C • lam) hx
      have hsub : q_hi x - negDual (q - C • lam) x = q x - C * lam x :=
        congrArg (fun φ : X μ →L[ℝ] ℝ => φ x) (posDual_sub_negDual (q - C • lam))
      linarith
    have hf'_eq : f' n = p_lo - q_lo + (p_hi - q_hi) := by
      have h1 : p - q = f' n := posDual_sub_negDual (f' n)
      have h2 : p_lo - q_lo + (p_hi - q_hi) = p - q := by dsimp only [p_lo, q_lo]; abel
      exact h1.symm.trans h2.symm
    have h1 := hΦ_bdd_approx p_lo hp_lo_0 hp_lo_C
    have h2 := hΦ_bdd_approx q_lo hq_lo_0 hq_lo_C
    have hhi_norm : ‖p_hi - q_hi‖ ≤ 2 * η := by
      calc ‖p_hi - q_hi‖ ≤ ‖p_hi‖ + ‖q_hi‖ := norm_sub_le _ _
        _ ≤ 2 * η := by linarith
    have h3 : |Φ (p_hi - q_hi)| ≤ ‖Φ‖ * (2 * η) := by
      calc |Φ (p_hi - q_hi)| = ‖Φ (p_hi - q_hi)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Φ‖ * ‖p_hi - q_hi‖ := Φ.le_opNorm _
        _ ≤ ‖Φ‖ * (2 * η) := mul_le_mul_of_nonneg_left hhi_norm (norm_nonneg Φ)
    have h4 : |(p_hi - q_hi) s| ≤ (‖Φ‖ + 1) * (2 * η) := by
      calc |(p_hi - q_hi) s| = ‖(p_hi - q_hi) s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖p_hi - q_hi‖ * ‖s‖ := (p_hi - q_hi).le_opNorm s
        _ ≤ (2 * η) * (‖Φ‖ + 1) := mul_le_mul hhi_norm hs_norm (norm_nonneg s) (by positivity)
        _ = (‖Φ‖ + 1) * (2 * η) := mul_comm _ _
    have hCe : 2 * (C * ε') ≤ ε / 6 := by
      dsimp only [ε']
      have hpos : 0 < C + 1 := by positivity
      calc 2 * (C * (ε / (12 * (C + 1))))
          ≤ 2 * ((C + 1) * (ε / (12 * (C + 1)))) := by gcongr; linarith
        _ = ε / 6 := by field_simp [ne_of_gt hpos]; ring
    have hηb : (2 * ‖Φ‖ + 1) * (2 * η) ≤ ε / 3 := by
      dsimp only [η]
      have hpos : 0 < 2 * ‖Φ‖ + 2 := by positivity
      calc (2 * ‖Φ‖ + 1) * (2 * (ε / (6 * (2 * ‖Φ‖ + 2))))
          ≤ (2 * ‖Φ‖ + 2) * (2 * (ε / (6 * (2 * ‖Φ‖ + 2)))) := by gcongr; linarith
        _ = ε / 3 := by field_simp [ne_of_gt hpos]; ring
    have hsplit : Φ (f' n) - f' n s =
        ((Φ p_lo - p_lo s) + -(Φ q_lo - q_lo s)) + Φ (p_hi - q_hi) + -(p_hi - q_hi) s := by
      have hfs : f' n s = p_lo s - q_lo s + (p_hi - q_hi) s := by rw [hf'_eq]; rfl
      have hΦf : Φ (f' n) = Φ p_lo - Φ q_lo + Φ (p_hi - q_hi) := by
        rw [hf'_eq, map_add, map_sub]
      linarith
    rw [hsplit]
    have ht1 := abs_add_le (((Φ p_lo - p_lo s) + -(Φ q_lo - q_lo s)) + Φ (p_hi - q_hi))
      (-(p_hi - q_hi) s)
    have ht2 := abs_add_le ((Φ p_lo - p_lo s) + -(Φ q_lo - q_lo s)) (Φ (p_hi - q_hi))
    have ht3 := abs_add_le (Φ p_lo - p_lo s) (-(Φ q_lo - q_lo s))
    simp only [abs_neg] at ht1 ht3
    linarith
  -- Finally, f' n s → 0, so eventually |f' n s| < ε / 6
  rcases Metric.tendsto_atTop.mp (hf'0 s) (ε / 6) (by positivity) with ⟨N0, hN0⟩
  refine ⟨N0, fun n hn => ?_⟩
  have hfs := hN0 n hn
  simp only [Real.dist_eq, sub_zero] at hfs ⊢
  have hd := hdiff_all n
  have htri := abs_add_le (Φ (f' n) - f' n s) (f' n s)
  have heq : Φ (f' n) - f' n s + f' n s = Φ (f' n) := by ring
  rw [heq] at htri
  linarith

end OMA.P_mo_161475

theorem OMA.solution : type_of% @OMA.S_mo_161475.main := OMA.P_mo_161475.solution
