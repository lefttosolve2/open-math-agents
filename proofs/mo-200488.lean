import OMAStatements.S_mo_200488
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Convergence
import Mathlib.NumberTheory.Harmonic.Bounds

open MeasureTheory ProbabilityTheory Filter
open OMA.S_mo_200488

namespace OMA.Disp

noncomputable def jd (m : Measure X) [IsFiniteMeasure m] : JordanDecomposition X where
  posPart := m
  negPart := 0
  mutuallySingular := Measure.MutuallySingular.zero_right

noncomputable def sm (m : Measure X) [IsFiniteMeasure m] : SignedMeasure X := (jd m).toSignedMeasure

lemma sm_jd (m : Measure X) [IsFiniteMeasure m] : (sm m).toJordanDecomposition = jd m :=
  JordanDecomposition.toJordanDecomposition_toSignedMeasure _

lemma sm_apply (m : Measure X) [IsFiniteMeasure m] {s : Set X} (hs : MeasurableSet s) :
    sm m s = m.real s := by
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ hs, sm_jd]
  simp [jd]

lemma tv_bound (s : SignedMeasure X) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) : |s A - s B| ≤ tv s := by
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ hA,
    SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ hB]
  set p := s.toJordanDecomposition.posPart
  set q := s.toJordanDecomposition.negPart
  have htv : tv s = p.real Set.univ + q.real Set.univ := by
    simp [tv, SignedMeasure.totalVariation, p, q, measureReal_def,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have h1 : p.real A + p.real B ≤ p.real Set.univ := by
    rw [← measureReal_union hAB hB]; exact measureReal_mono (Set.subset_univ _)
  have h2 : q.real A + q.real B ≤ q.real Set.univ := by
    rw [← measureReal_union hAB hB]; exact measureReal_mono (Set.subset_univ _)
  have := measureReal_nonneg (μ := p) (s := A)
  have := measureReal_nonneg (μ := p) (s := B)
  have := measureReal_nonneg (μ := q) (s := A)
  have := measureReal_nonneg (μ := q) (s := B)
  rw [htv, abs_le]; constructor <;> linarith

instance inst_gamma : IsProbabilityMeasure gamma := by unfold gamma; infer_instance

lemma not_dense (m : Measure X) [IsFiniteMeasure m] {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B)
    (hinv : ∀ h : H, m ((· + h.val) ⁻¹' A) = m ((· + h.val) ⁻¹' B))
    (hpos : 0 < gamma.real A) : ¬ DenseShifts (sm m) := by
  intro hD
  have hac : (sm (gamma.restrict A)).totalVariation ≪ gamma := by
    rw [SignedMeasure.totalVariation_absolutelyContinuous_iff, sm_jd]
    exact ⟨Measure.absolutelyContinuous_of_le Measure.restrict_le_self,
      Measure.AbsolutelyContinuous.zero _⟩
  obtain ⟨ρ, hρ, hlt⟩ := hD _ hac _ hpos
  have hL' : ∀ σ ∈ shiftedSpan (sm m), σ A - σ B = 0 := by
    intro σ hσ
    induction hσ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      have hmeas : Measurable (fun x : X ↦ x + h.val) := measurable_id.add_const _
      simp only [translate]
      rw [VectorMeasure.map_apply _ hmeas hA, VectorMeasure.map_apply _ hmeas hB,
        sm_apply _ (hmeas hA), sm_apply _ (hmeas hB), measureReal_def, measureReal_def, hinv h]
      ring
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [FunLike.coe_add, Pi.add_apply]; linarith
    | smul r x _ hx =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, hx, mul_zero]
  have hL := hL' ρ hρ
  have hb := tv_bound (sm (gamma.restrict A) - ρ) hA hB hAB
  simp only [FunLike.coe_sub, Pi.sub_apply] at hb
  rw [sm_apply _ hA, sm_apply _ hB, measureReal_restrict_apply hA, measureReal_restrict_apply hB,
    Set.inter_self, Set.disjoint_iff_inter_eq_empty.mp hAB.symm] at hb
  simp at hb
  have : |gamma.real A - ρ A + ρ B| = gamma.real A := by
    rw [abs_eq_self.mpr] <;> linarith
  linarith
noncomputable def a (n : ℕ) : ℝ := 8 * Real.sqrt (n + 1)

lemma a_pos (n : ℕ) : 0 < a n := by unfold a; positivity

noncomputable def e (n : ℕ) : X := fun i ↦ if i = n then a n else 0

noncomputable def r (k : ℕ) (t : ℝ) : ℤ := round (t / a k)

lemma measurable_r (k : ℕ) : Measurable (r k) := by
  have hround : Measurable (round : ℝ → ℤ) := by
    refine measurable_to_countable' fun n ↦ ?_
    have : (round : ℝ → ℤ) ⁻¹' {n} = Set.Ico ((n : ℝ) - 1 / 2) (n + 1 / 2) := by
      ext t; simp [round_eq_iff]
    rw [this]; exact measurableSet_Ico
  exact hround.comp (measurable_id.div_const _)

def P (x : X) (N : ℕ) : Prop := ∀ k ≥ N, r k (x k) = 0

noncomputable def S (x : X) (N : ℕ) : ℤ := ∑ k ∈ Finset.range N, r k (x k)

def Aset (p : ℤ → Prop) : Set X := {x | ∃ N, P x N ∧ p (S x N)}

lemma S_ext {x : X} {N N' : ℕ} (hP : P x N) (h : N ≤ N') : S x N' = S x N := by
  induction N', h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [S, Finset.sum_range_succ, ← S, ih, hP n hn, add_zero]

lemma P_mono {x : X} {N N' : ℕ} (hP : P x N) (h : N ≤ N') : P x N' :=
  fun k hk ↦ hP k (le_trans h hk)

lemma r_shift (m : ℕ) (t : ℝ) : r m (t + a m) = r m t + 1 := by
  unfold r
  rw [add_div, div_self (a_pos m).ne', round_add_one]

lemma e_ne {m k : ℕ} (h : k ≠ m) : e m k = 0 := by simp [e, h]

lemma P_shift {x : X} {m N : ℕ} (hN : m < N) : P (x + e m) N ↔ P x N := by
  unfold P
  refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
  rw [Pi.add_apply, e_ne (by omega), add_zero]

lemma S_shift {x : X} {m N : ℕ} (hN : m < N) : S (x + e m) N = S x N + 1 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hm : (x + e m) m = x m + a m := by simp [e]
    simp only [S, Finset.sum_range_succ]
    rw [hm, r_shift]
    have : ∑ k ∈ Finset.range m, r k ((x + e m) k) = ∑ k ∈ Finset.range m, r k (x k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Pi.add_apply, e_ne (by simp at hk; omega), add_zero]
    rw [this]; ring
  | succ n hn ih =>
    simp only [S, Finset.sum_range_succ] at ih ⊢
    rw [ih, Pi.add_apply, e_ne (by omega), add_zero]; ring

lemma mem_Aset_shift (p : ℤ → Prop) (m : ℕ) (x : X) :
    x + e m ∈ Aset p ↔ x ∈ Aset (fun z ↦ p (z + 1)) := by
  constructor
  · rintro ⟨N, hP, hp⟩
    refine ⟨max N (m+1), ?_, ?_⟩
    · exact (P_shift (m := m) (by omega)).mp (P_mono hP (le_max_left _ _))
    · have := S_ext hP (le_max_left N (m+1))
      rw [S_shift (by omega)] at this
      simp only; rw [this]; exact hp
  · rintro ⟨N, hP, hp⟩
    refine ⟨max N (m+1), ?_, ?_⟩
    · exact (P_shift (m := m) (by omega)).mpr (P_mono hP (le_max_left _ _))
    · have := S_ext hP (le_max_left N (m+1))
      rw [S_shift (by omega), this]; exact hp

noncomputable def AA : Set X := Aset Even
noncomputable def BB : Set X := Aset (fun z ↦ ¬ Even z)

lemma AA_shift (m : ℕ) (x : X) : x + e m ∈ AA ↔ x ∈ BB := by
  rw [AA, mem_Aset_shift]; simp [BB]

lemma BB_shift (m : ℕ) (x : X) : x + e m ∈ BB ↔ x ∈ AA := by
  rw [BB, mem_Aset_shift]; simp [AA]

lemma disj_AB : Disjoint AA BB := by
  rw [Set.disjoint_left]
  rintro x ⟨N1, h1, p1⟩ ⟨N2, h2, p2⟩
  have e1 := S_ext h1 (le_max_left N1 N2)
  have e2 := S_ext h2 (le_max_right N1 N2)
  rw [e1] at e2
  exact p2 (e2 ▸ p1)

lemma measurableSet_Aset (p : ℤ → Prop) : MeasurableSet (Aset p) := by
  have : Aset p = ⋃ N, ({x | P x N} ∩ {x | p (S x N)}) := by
    ext x; simp [Aset]
  rw [this]
  refine MeasurableSet.iUnion fun N ↦ MeasurableSet.inter ?_ ?_
  · have : {x | P x N} = ⋂ k, ⋂ (_ : k ≥ N), {x : X | r k (x k) = 0} := by
      ext x; simp [P]
    rw [this]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (measurable_r k).comp (measurable_pi_apply k) (measurableSet_singleton 0)
  · have hm : Measurable (fun x : X ↦ S x N) := by
      unfold S
      exact Finset.measurable_sum _ fun k _ ↦ (measurable_r k).comp (measurable_pi_apply k)
    exact hm (MeasurableSet.of_discrete)
lemma gauss_upper (ε : ℝ) (hε : 0 ≤ ε) :
    (gaussianReal 0 1).real {t | ε ≤ t} ≤ Real.exp (-(ε ^ 2) / 2) := by
  have := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) ε hε
    (integrable_exp_mul_gaussianReal ε)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at this
  calc _ = (gaussianReal 0 1).real {ω | ε ≤ id ω} := rfl
    _ ≤ _ := this
    _ = _ := by congr 1; push_cast; ring

lemma gauss_lower (ε : ℝ) (hε : 0 ≤ ε) :
    (gaussianReal 0 1).real {t | t ≤ -ε} ≤ Real.exp (-(ε ^ 2) / 2) := by
  have := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (-ε) (t := -ε)
    (by linarith) (integrable_exp_mul_gaussianReal (-ε))
  rw [mgf_id_gaussianReal, ← Real.exp_add] at this
  calc _ = (gaussianReal 0 1).real {ω | id ω ≤ -ε} := rfl
    _ ≤ _ := this
    _ = _ := by congr 1; push_cast; ring

lemma exp_bound (k : ℕ) : Real.exp (-((a k / 2) ^ 2) / 2) ≤ (1 / 2) ^ (k + 1) := by
  have h1 : (a k / 2) ^ 2 = 16 * ((k : ℝ) + 1) := by
    unfold a
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [h1]
  have h2 : -(16 * ((k : ℝ) + 1)) / 2 = ((k + 1 : ℕ) : ℝ) * (-8) := by push_cast; ring
  rw [h2, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have h8 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma coord_tail (k : ℕ) :
    gamma {x | r k (x k) ≠ 0} ≤ ENNReal.ofReal (2 * (1 / 2) ^ (k + 1)) := by
  have hs : MeasurableSet {t : ℝ | r k t ≠ 0} :=
    (measurable_r k) (measurableSet_singleton 0).compl
  have heq : gamma {x | r k (x k) ≠ 0} = gaussianReal 0 1 {t : ℝ | r k t ≠ 0} := by
    have := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal 0 1) k
    show (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) _ = _
    conv_rhs => rw [← this]
    rw [Measure.map_apply (measurable_pi_apply k) hs]
    rfl
  rw [heq]
  have hsub : {t : ℝ | r k t ≠ 0} ⊆ {t | a k / 2 ≤ t} ∪ {t | t ≤ -(a k / 2)} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, r, ne_eq, round_eq_zero_iff, Set.mem_Ico, not_and_or,
      not_le, not_lt] at ht
    have hap := a_pos k
    rcases ht with h | h
    · right
      rw [div_lt_iff₀ hap] at h
      simp only [Set.mem_ofPred_eq]; nlinarith
    · left
      rw [le_div_iff₀ hap] at h
      simp only [Set.mem_ofPred_eq]; linarith
  have hε : 0 ≤ a k / 2 := by have := a_pos k; positivity
  calc gaussianReal 0 1 {t : ℝ | r k t ≠ 0}
      ≤ gaussianReal 0 1 {t | a k / 2 ≤ t} + gaussianReal 0 1 {t | t ≤ -(a k / 2)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal ((gaussianReal 0 1).real {t | a k / 2 ≤ t}) +
        ENNReal.ofReal ((gaussianReal 0 1).real {t | t ≤ -(a k / 2)}) := by
        rw [ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ((1 / 2) ^ (k + 1)) + ENNReal.ofReal ((1 / 2) ^ (k + 1)) := by
        gcongr
        · exact (gauss_upper _ hε).trans (exp_bound k)
        · exact (gauss_lower _ hε).trans (exp_bound k)
    _ = ENNReal.ofReal (2 * (1 / 2) ^ (k + 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

lemma gamma_AB_pos : 0 < gamma (AA ∪ BB) := by
  set s : ℕ → Set X := fun k ↦ {x | r k (x k) ≠ 0}
  have hsum : ∑' k, gamma (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum coord_tail)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)]
    · exact ENNReal.ofReal_ne_top
    · exact (summable_geometric_two.mul_left (1/2)).mul_left 2 |>.congr fun k ↦ by ring
  have h0 := measure_limsup_atTop_eq_zero hsum
  have hsub : (limsup s atTop)ᶜ ⊆ AA ∪ BB := by
    intro x hx
    rw [Set.mem_compl_iff, mem_limsup_iff_frequently_mem, not_frequently] at hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx
    have hP : P x N := fun k hk ↦ by simpa [s] using hN k hk
    by_cases he : Even (S x N)
    · left; exact ⟨N, hP, he⟩
    · right; exact ⟨N, hP, he⟩
  have h1 : (1 : ENNReal) ≤ gamma (AA ∪ BB) := by
    calc (1 : ENNReal) = gamma Set.univ := measure_univ.symm
      _ ≤ gamma (limsup s atTop) + gamma (limsup s atTop)ᶜ := by
        rw [← Set.union_compl_self (limsup s atTop)]; exact measure_union_le _ _
      _ ≤ gamma (AA ∪ BB) := by rw [h0, zero_add]; exact measure_mono hsub
  exact lt_of_lt_of_le one_pos h1
noncomputable def w (n : ℕ) : ENNReal := 2⁻¹ ^ (n + 1)

lemma tsum_w : ∑' n, w n = 1 := by
  simp only [w]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

lemma measurable_shift (v : X) : Measurable (fun x : X ↦ x + v) := measurable_id.add_const _

noncomputable def gn (n : ℕ) : Measure X := gamma.map (· + e n)

instance inst_gn (n : ℕ) : IsProbabilityMeasure (gn n) :=
  Measure.isProbabilityMeasure_map (measurable_shift _).aemeasurable

noncomputable def muM : Measure X :=
  (2⁻¹ : ENNReal) • gamma + (2⁻¹ : ENNReal) • Measure.sum (fun n ↦ w n • gn n)

lemma muM_apply {s : Set X} (hs : MeasurableSet s) :
    muM s = 2⁻¹ * gamma s + 2⁻¹ * ∑' n, w n * gn n s := by
  simp [muM, Measure.sum_apply _ hs]

instance inst_muM : IsProbabilityMeasure muM := by
  constructor
  rw [muM_apply MeasurableSet.univ]
  simp only [measure_univ, mul_one, tsum_w]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

lemma muM_pre {U V : Set X} (hU : MeasurableSet U)
    (hUV : ∀ n x, x + e n ∈ U ↔ x ∈ V) (h : X) :
    muM ((· + h) ⁻¹' U) = 2⁻¹ * gamma ((· + h) ⁻¹' U) + 2⁻¹ * gamma ((· + h) ⁻¹' V) := by
  rw [muM_apply (measurable_shift h hU)]
  congr 2
  have : ∀ n, gn n ((· + h) ⁻¹' U) = gamma ((· + h) ⁻¹' V) := by
    intro n
    rw [gn, Measure.map_apply (measurable_shift _) (measurable_shift h hU)]
    congr 1
    ext x
    simp only [Set.mem_preimage]
    rw [add_right_comm, hUV]
  simp_rw [this]
  rw [ENNReal.tsum_mul_right, tsum_w, one_mul]

lemma not_dense_muM : ¬ DenseShifts (sm muM) := by
  have hA : MeasurableSet AA := measurableSet_Aset _
  have hB : MeasurableSet BB := measurableSet_Aset _
  have hpos := gamma_AB_pos
  have hor : 0 < gamma AA ∨ 0 < gamma BB := by
    by_contra hc
    push Not at hc
    have := measure_union_le (μ := gamma) AA BB
    simp only [nonpos_iff_eq_zero] at hc
    rw [hc.1, hc.2, add_zero] at this
    exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)
  rcases hor with h | h
  · refine not_dense muM hA hB disj_AB (fun hv ↦ ?_) ?_
    · rw [muM_pre hA AA_shift, muM_pre hB BB_shift, add_comm]
    · exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  · refine not_dense muM hB hA disj_AB.symm (fun hv ↦ ?_) ?_
    · rw [muM_pre hA AA_shift, muM_pre hB BB_shift, add_comm]
    · exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
lemma cm_general (N : Measure ℝ) [IsProbabilityMeasure N] (Qf : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (Qf i)] (n : ℕ) (hQ : ∀ i, i ≠ n → Qf i = N) (hac : Qf n ≪ N) :
    (Measure.infinitePi fun _ : ℕ ↦ N).withDensity (fun x ↦ (Qf n).rnDeriv N (x n)) =
      Measure.infinitePi Qf := by
  set D := (Qf n).rnDeriv N
  have hD : Measurable D := Measure.measurable_rnDeriv _ _
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  set s' := insert n s
  set T : ℕ → Set ℝ := fun i ↦ if i ∈ s then t i else Set.univ
  have hT : ∀ i, MeasurableSet (T i) := fun i ↦ by
    simp only [T]; split_ifs
    · exact ht i
    · exact MeasurableSet.univ
  set g : ℕ → ℝ → ENNReal := fun i ↦ (T i).indicator (if i = n then D else 1)
  have hg : ∀ i, Measurable (g i) := fun i ↦ by
    simp only [g]; split_ifs
    · exact hD.indicator (hT i)
    · exact measurable_const.indicator (hT i)
  have hpi : Set.pi (s : Set ℕ) t = Set.pi (s' : Set ℕ) T := by
    ext x; simp only [Set.mem_pi, Finset.mem_coe, s', Finset.mem_insert, T]
    constructor
    · intro h i hi
      split_ifs with his
      · exact h i his
      · exact Set.mem_univ _
    · intro h i hi
      have := h i (Or.inr hi); rwa [if_pos hi] at this
  have hmeas : MeasurableSet (Set.pi (s' : Set ℕ) T) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ hT i
  have hprod : ∀ x : X, ∏ i ∈ s', g i (x i) =
      (Set.pi (s' : Set ℕ) T).indicator (fun x ↦ D (x n)) x := by
    intro x
    by_cases hx : x ∈ Set.pi (s' : Set ℕ) T
    · rw [Set.indicator_of_mem hx]
      rw [Finset.prod_eq_single n]
      · simp only [g, if_true]
        rw [Set.indicator_of_mem (hx n (by simp [s']))]
      · intro i hi hin
        simp only [g, if_neg hin]
        rw [Set.indicator_of_mem (hx i hi)]; rfl
      · intro h; exact absurd (Finset.mem_insert_self n s) h
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      apply Finset.prod_eq_zero hi
      simp only [g]; rw [Set.indicator_of_notMem hxi]
  have hind : iIndepFun (fun i (x : X) ↦ g i (x i)) (Measure.infinitePi fun _ : ℕ ↦ N) :=
    iIndepFun_infinitePi hg
  have hcoord : ∀ i, ∫⁻ x : X, g i (x i) ∂(Measure.infinitePi fun _ : ℕ ↦ N) = ∫⁻ y, g i y ∂N := by
    intro i
    conv_rhs => rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ N) i]
    rw [lintegral_map (hg i) (measurable_pi_apply i)]
  rw [withDensity_apply _ (hpi ▸ hmeas), hpi, ← lintegral_indicator hmeas]
  simp_rw [← hprod]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s' _ hind
    (fun i ↦ (hg i).comp (measurable_pi_apply i))]
  simp_rw [hcoord]
  have hval : ∀ i, ∫⁻ y, g i y ∂N = Qf i (T i) := by
    intro i
    simp only [g]
    rw [lintegral_indicator (hT i)]
    split_ifs with hin
    · subst hin
      rw [← withDensity_apply _ (hT _), Measure.withDensity_rnDeriv_eq _ _ hac]
    · simp [hQ i hin]
  simp_rw [hval]
  by_cases hns : n ∈ s
  · have : s' = s := Finset.insert_eq_of_mem hns
    rw [this]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [T, hi]
  · rw [Finset.prod_insert hns]
    simp only [T, if_neg hns, measure_univ, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [hi]
lemma gn_eq (n : ℕ) : gn n = Measure.infinitePi (fun i ↦ (gaussianReal 0 1).map (· + e n i)) := by
  rw [gn, gamma, ← Measure.infinitePi_map_pi _
    (f := fun i (t : ℝ) ↦ t + e n i) (fun i ↦ measurable_add_const (e n i))]
  rfl

lemma gn_ac (n : ℕ) : gn n ≪ gamma := by
  rw [gn_eq]
  have : ∀ i, IsProbabilityMeasure ((gaussianReal 0 1).map (· + e n i)) := fun i ↦
    Measure.isProbabilityMeasure_map (measurable_id.add_const _).aemeasurable
  rw [← cm_general (gaussianReal 0 1) _ n]
  · exact withDensity_absolutelyContinuous _ _
  · intro i hi
    simp only [e_ne hi, add_zero]
    exact Measure.map_id
  · rw [gaussianReal_map_add_const]
    exact (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero)

lemma muM_ac : muM ≪ gamma := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [muM_apply hs, h0]
  simp [gn_ac _ h0]

lemma sm_ac : (sm muM).totalVariation ≪ gamma := by
  rw [SignedMeasure.totalVariation_absolutelyContinuous_iff, sm_jd]
  exact ⟨muM_ac, Measure.AbsolutelyContinuous.zero _⟩
def mc (j : ℕ) : MeasurableSpace X := MeasurableSpace.comap (fun x : X ↦ x j) inferInstance

lemma mc_le (j : ℕ) : mc j ≤ (inferInstance : MeasurableSpace X) :=
  (measurable_pi_apply j).comap_le

lemma iIndep_mc : iIndep mc gamma := by
  have h : iIndepFun (fun i (x : X) ↦ id (x i)) gamma :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (fun _ ↦ measurable_id)
  exact (iIndepFun_iff_iIndep _ _ _).mp h

def TT (N : ℕ) : MeasurableSpace X := ⨆ j ∈ Set.Iio N, mc j

lemma TT_le (N : ℕ) : TT N ≤ (inferInstance : MeasurableSpace X) :=
  iSup₂_le fun j _ ↦ mc_le j

lemma indep_TT (N : ℕ) : Indep (mc N) (TT N) gamma := by
  have := indep_iSup_of_disjoint mc_le iIndep_mc (S := {N}) (T := Set.Iio N)
    (by simp)
  simpa [TT] using this

noncomputable def SS (ξ : ℕ → ℝ) (N : ℕ) (x : X) : ℝ := ∑ k ∈ Finset.range N, x k * ξ k

lemma meas_SS_TT (ξ : ℕ → ℝ) (N : ℕ) : Measurable[TT N] (SS ξ N) := by
  have h : ∀ k ∈ Finset.range N, Measurable[TT N] (fun x : X ↦ x k * ξ k) := by
    intro k hk
    have hk' : k ∈ Set.Iio N := by simpa using hk
    have h1 : Measurable[mc k] (fun x : X ↦ x k) := comap_measurable _
    exact (h1.mono (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio N) ↦ mc j) k hk') le_rfl).mul_const _
  unfold SS
  exact Finset.measurable_fun_sum _ h

lemma measurable_SS (ξ : ℕ → ℝ) (N : ℕ) : Measurable (SS ξ N) :=
  (meas_SS_TT ξ N).mono (TT_le N) le_rfl

lemma indepFun_SS (ξ : ℕ → ℝ) (N : ℕ) : IndepFun (SS ξ N) (fun x : X ↦ x N) gamma := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_TT N).symm (meas_SS_TT ξ N).comap_le
lemma mp_eval (k : ℕ) : MeasurePreserving (fun x : X ↦ x k) gamma (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ gaussianReal 0 1) k

lemma memLp_coord (k : ℕ) : MemLp (fun x : X ↦ x k) 2 gamma :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (mp_eval k)

lemma int_coord (k : ℕ) : ∫ x, x k ∂gamma = 0 := by
  have h := integral_map (μ := gamma) (φ := fun x : X ↦ x k) (f := id)
    (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id
  rw [(mp_eval k).map_eq] at h
  simp only [id] at h
  rw [integral_id_gaussianReal] at h
  exact h.symm

lemma var_coord (k : ℕ) : Var[fun x : X ↦ x k; gamma] = 1 := by
  have h := variance_map (μ := gamma) (Y := fun x : X ↦ x k) (X := id)
    aemeasurable_id (measurable_pi_apply k).aemeasurable
  rw [(mp_eval k).map_eq, variance_id_gaussianReal] at h
  have h' : Var[fun x : X ↦ x k; gamma] = ((1 : NNReal) : ℝ) := h.symm
  rw [h']; simp

lemma SS_succ (ξ : ℕ → ℝ) (N : ℕ) : SS ξ (N + 1) = fun x ↦ SS ξ N x + x N * ξ N := by
  funext x; simp [SS, Finset.sum_range_succ]

lemma SS_zero (ξ : ℕ → ℝ) : SS ξ 0 = fun _ ↦ 0 := by funext x; simp [SS]

lemma memLp_SS (ξ : ℕ → ℝ) (N : ℕ) : MemLp (SS ξ N) 2 gamma := by
  induction N with
  | zero => rw [SS_zero]; exact memLp_const 0
  | succ n ih => rw [SS_succ]; exact ih.add ((memLp_coord n).mul_const _)

lemma int_SS (ξ : ℕ → ℝ) (N : ℕ) : ∫ x, SS ξ N x ∂gamma = 0 := by
  induction N with
  | zero => simp [SS]
  | succ n ih =>
    rw [SS_succ, integral_add ((memLp_SS ξ n).integrable one_le_two)
      (((memLp_coord n).mul_const _).integrable one_le_two), ih, integral_mul_const, int_coord]
    ring

lemma var_SS (ξ : ℕ → ℝ) (N : ℕ) : Var[SS ξ N; gamma] = ∑ k ∈ Finset.range N, ξ k ^ 2 := by
  induction N with
  | zero => rw [SS_zero]; exact variance_zero gamma
  | succ n ih =>
    rw [SS_succ, IndepFun.variance_fun_add (memLp_SS ξ n) ((memLp_coord n).mul_const _)
      ((indepFun_SS ξ n).comp measurable_id (measurable_mul_const (ξ n))),
      variance_mul_const, var_coord, ih, Finset.sum_range_succ]
    ring

lemma int_sq_SS (ξ : ℕ → ℝ) (N : ℕ) : ∫ x, (SS ξ N x) ^ 2 ∂gamma = ∑ k ∈ Finset.range N, ξ k ^ 2 := by
  have h := variance_eq_sub (memLp_SS ξ N)
  rw [var_SS] at h
  have h2 : ∫ x, SS ξ N x ∂gamma = 0 := int_SS ξ N
  simp only [Pi.pow_apply] at h
  rw [h2] at h
  linarith
def FF : Filtration ℕ (inferInstance : MeasurableSpace X) where
  seq := TT
  mono' := fun _ _ h ↦ biSup_mono fun _ hj ↦ lt_of_lt_of_le hj h
  le' := TT_le

lemma mart (ξ : ℕ → ℝ) : Martingale (SS ξ) FF gamma := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun N ↦ (meas_SS_TT ξ N).stronglyMeasurable)
    (fun N ↦ (memLp_SS ξ N).integrable one_le_two) fun N ↦ ?_
  have h : SS ξ (N + 1) - SS ξ N = fun x ↦ x N * ξ N := by
    rw [SS_succ]; funext x; simp
  rw [h]
  have hs : StronglyMeasurable[mc N] (fun x : X ↦ x N * ξ N) :=
    ((comap_measurable _).mul_const _).stronglyMeasurable
  refine (condExp_indep_eq (mc_le N) (TT_le N) hs (indep_TT N)).trans ?_
  simp [integral_mul_const, int_coord]
  rfl

lemma eLpNorm_SS_le (ξ : H) (N : ℕ) :
    eLpNorm (SS ξ.val N) 1 gamma ≤ ((1 + ∑' n, ξ.val n ^ 2) / 2).toNNReal := by
  set f := SS ξ.val N
  have hint : Integrable (fun x ↦ (1 + f x ^ 2) / 2) gamma :=
    ((integrable_const 1).add (memLp_SS ξ.val N).integrable_sq).div_const 2
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc ∫⁻ x, ‖f x‖ₑ ∂gamma ≤ ∫⁻ x, ENNReal.ofReal ((1 + f x ^ 2) / 2) ∂gamma := by
        refine lintegral_mono fun x ↦ ?_
        rw [Real.enorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
    _ = ENNReal.ofReal (∫ x, (1 + f x ^ 2) / 2 ∂gamma) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ by
          positivity)).symm
    _ = ENNReal.ofReal ((1 + ∑ k ∈ Finset.range N, ξ.val k ^ 2) / 2) := by
        rw [integral_div, integral_add (integrable_const 1) (memLp_SS ξ.val N).integrable_sq,
          int_sq_SS]
        simp
    _ ≤ ENNReal.ofReal ((1 + ∑' n, ξ.val n ^ 2) / 2) := by
        apply ENNReal.ofReal_le_ofReal
        have := Summable.sum_le_tsum (Finset.range N) (fun n _ ↦ sq_nonneg (ξ.val n)) ξ.property
        linarith
    _ = _ := rfl

lemma ae_conv (ξ : H) : ∀ᵐ x ∂gamma, ∃ L, Tendsto (fun N ↦ SS ξ.val N x) atTop (nhds L) := by
  have := (mart ξ.val).submartingale.ae_tendsto_limitProcess (eLpNorm_SS_le ξ)
  filter_upwards [this] with x hx
  exact ⟨_, hx⟩
lemma norm_exp_I_mul (r : ℝ) : ‖Complex.exp (Complex.I * r)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

lemma measurable_cexpI : Measurable (fun s : ℝ ↦ Complex.exp (Complex.I * s)) := by
  fun_prop

lemma int_exp_coord (k : ℕ) (c : ℝ) :
    ∫ x, Complex.exp (Complex.I * ((x k * c : ℝ) : ℂ)) ∂gamma =
      Complex.exp (-(c ^ 2 : ℝ) / 2) := by
  have h := integral_map (μ := gamma) (φ := fun x : X ↦ x k)
    (f := fun t : ℝ ↦ Complex.exp (Complex.I * ((t * c : ℝ) : ℂ)))
    (measurable_pi_apply k).aemeasurable (by fun_prop)
  rw [(mp_eval k).map_eq] at h
  rw [← h]
  have h2 := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real] at h2
  convert h2 using 1
  · congr 1; funext t; congr 1; push_cast; ring
  · congr 1; push_cast; ring

lemma int_chiN (ξ : ℕ → ℝ) (N : ℕ) :
    ∫ x, Complex.exp (Complex.I * (SS ξ N x : ℂ)) ∂gamma =
      Complex.exp (-((∑ k ∈ Finset.range N, ξ k ^ 2 : ℝ) : ℂ) / 2) := by
  induction N with
  | zero => simp [SS]
  | succ n ih =>
    have hsplit : ∀ x : X, Complex.exp (Complex.I * (SS ξ (n + 1) x : ℂ)) =
        Complex.exp (Complex.I * (SS ξ n x : ℂ)) *
          Complex.exp (Complex.I * ((x n * ξ n : ℝ) : ℂ)) := by
      intro x
      rw [SS_succ, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hsplit]
    have hind : IndepFun (fun x ↦ Complex.exp (Complex.I * (SS ξ n x : ℂ)))
        (fun x : X ↦ Complex.exp (Complex.I * ((x n * ξ n : ℝ) : ℂ))) gamma :=
      (indepFun_SS ξ n).comp measurable_cexpI
        (measurable_cexpI.comp (measurable_mul_const (ξ n)))
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_cexpI.comp (measurable_SS ξ n)).aestronglyMeasurable
      (measurable_cexpI.comp ((measurable_pi_apply n).mul_const _)).aestronglyMeasurable,
      ih, int_exp_coord, ← Complex.exp_add, Finset.sum_range_succ]
    congr 1; push_cast; ring

lemma ae_pairing (ξ : H) :
    ∀ᵐ x ∂gamma, Tendsto (fun N ↦ SS ξ.val N x) atTop (nhds (pairing x ξ)) := by
  filter_upwards [ae_conv ξ] with x ⟨L, hL⟩
  have : pairing x ξ = L := hL.limUnder_eq
  rw [this]; exact hL

lemma measurable_pairing (ξ : H) : Measurable (fun x ↦ pairing x ξ) := by
  have := StronglyMeasurable.limUnder (l := atTop)
    (f := fun N (x : X) ↦ ∑ n ∈ Finset.range N, x n * ξ.val n)
    (fun N ↦ (measurable_SS ξ.val N).stronglyMeasurable)
  exact this.measurable

lemma measurable_character (ξ : H) : Measurable (character ξ) :=
  measurable_cexpI.comp (measurable_pairing ξ)

lemma norm_character (ξ : H) (x : X) : ‖character ξ x‖ = 1 := norm_exp_I_mul _

lemma int_character_gamma (ξ : H) :
    ∫ x, character ξ x ∂gamma = Complex.exp (-((∑' n, ξ.val n ^ 2 : ℝ) : ℂ) / 2) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := gamma)
    (F := fun N x ↦ Complex.exp (Complex.I * (SS ξ.val N x : ℂ))) (f := character ξ)
    (fun _ ↦ 1) (fun N ↦ (measurable_cexpI.comp (measurable_SS ξ.val N)).aestronglyMeasurable)
    (integrable_const 1) (fun N ↦ Eventually.of_forall fun x ↦ (norm_exp_I_mul _).le)
    (by
      filter_upwards [ae_pairing ξ] with x hx
      have hc : Continuous fun s : ℝ ↦ Complex.exp (Complex.I * s) := by fun_prop
      exact (hc.tendsto _).comp hx)
  simp_rw [int_chiN] at hlim
  have hc : Continuous fun s : ℝ ↦ Complex.exp (-(s : ℂ) / 2) := by fun_prop
  have h2 := (hc.tendsto _).comp ξ.property.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim h2


lemma SS_shift (ξ : ℕ → ℝ) (n N : ℕ) (hN : n < N) (x : X) :
    SS ξ N (x + e n) = SS ξ N x + a n * ξ n := by
  simp only [SS, Pi.add_apply, add_mul, Finset.sum_add_distrib, e, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range N) n, if_pos (Finset.mem_range.mpr hN)]

lemma pairing_shift (ξ : H) (n : ℕ) :
    ∀ᵐ x ∂gamma, pairing (x + e n) ξ = pairing x ξ + a n * ξ.val n := by
  filter_upwards [ae_pairing ξ] with x hx
  have h : Tendsto (fun N ↦ SS ξ.val N (x + e n)) atTop (nhds (pairing x ξ + a n * ξ.val n)) := by
    refine (hx.add_const (a n * ξ.val n)).congr' ?_
    filter_upwards [eventually_gt_atTop n] with N hN
    rw [SS_shift _ _ _ hN]
  exact h.limUnder_eq

lemma int_char_gn (ξ : H) (n : ℕ) :
    ∫ x, character ξ x ∂gn n =
      Complex.exp (Complex.I * ((a n * ξ.val n : ℝ) : ℂ)) * ∫ x, character ξ x ∂gamma := by
  rw [gn, integral_map (measurable_shift _).aemeasurable
    (measurable_character ξ).aestronglyMeasurable, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [pairing_shift ξ n] with x hx
  simp only [character, hx, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma fourier_eq (ξ : H) : fourier (sm muM) ξ = ∫ x, character ξ x ∂muM := by
  simp [fourier, sm_jd, jd]

noncomputable def msum : Measure X := Measure.sum (fun n ↦ w n • gn n)

instance inst_msum : IsFiniteMeasure msum := by
  constructor
  rw [msum, Measure.sum_apply _ MeasurableSet.univ]
  simp [tsum_w]

lemma integrable_char (ξ : H) (m : Measure X) [IsFiniteMeasure m] :
    Integrable (character ξ) m :=
  Integrable.of_bound (measurable_character ξ).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (norm_character ξ x).le)

lemma w_toReal (n : ℕ) : (w n).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
  simp [w]

lemma int_muM (ξ : H) :
    ∫ x, character ξ x ∂muM = (∫ x, character ξ x ∂gamma) *
      ((1 / 2 : ℂ) + (1 / 2 : ℂ) * ∑' n, (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a n * ξ.val n : ℝ) : ℂ))) := by
  have hm : muM = (2⁻¹ : ENNReal) • gamma + (2⁻¹ : ENNReal) • msum := rfl
  rw [hm, integral_add_measure ((integrable_char ξ gamma).smul_measure (by simp))
    ((integrable_char ξ msum).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, msum,
    integral_sum_measure (integrable_char ξ msum)]
  simp_rw [integral_smul_measure, int_char_gn, w_toReal, Complex.real_smul, ← mul_assoc]
  rw [tsum_mul_right]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  push_cast
  ring


lemma pigeon (ξ : H) (c : ℝ) (hc : ∑' n, ξ.val n ^ 2 ≤ c ^ 2) (K : ℕ)
    (hK : 32 * c ^ 2 < Real.log ((K : ℝ) + 1)) :
    ∃ m < K, 32 * ((m : ℝ) + 1) * ξ.val m ^ 2 ≤ 1 := by
  by_contra h
  push Not at h
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; simp at hK; nlinarith [sq_nonneg c]
    · exact h0
  have h1 : ∑ m ∈ Finset.range K, (1 / ((m : ℝ) + 1)) <
      ∑ m ∈ Finset.range K, 32 * ξ.val m ^ 2 := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK0.ne')
    intro m hm
    have := h m (Finset.mem_range.mp hm)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h2 : ∑ m ∈ Finset.range K, ξ.val m ^ 2 ≤ c ^ 2 :=
    le_trans (Summable.sum_le_tsum (Finset.range K) (fun n _ ↦ sq_nonneg (ξ.val n)) ξ.property) hc
  have h3 := log_add_one_le_harmonic K
  have h4 : ((harmonic K : ℚ) : ℝ) = ∑ m ∈ Finset.range K, (1 / ((m : ℝ) + 1)) := by
    simp [harmonic]
  rw [← Finset.mul_sum] at h1
  push_cast at h3
  linarith

lemma cos_nonneg_of (ξ : H) (m : ℕ) (hm : 32 * ((m : ℝ) + 1) * ξ.val m ^ 2 ≤ 1) :
    0 ≤ Real.cos (a m * ξ.val m) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := a m * ξ.val m)
  have ha : a m ^ 2 = 64 * ((m : ℝ) + 1) := by
    simp only [a, mul_pow]
    rw [Real.sq_sqrt (by positivity)]; norm_num
  rw [mul_pow, ha] at h
  linarith

lemma summable_w : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  simp_rw [pow_succ]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

lemma tsum_wr : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma re_bound (ξ : H) (m : ℕ) (hm : 32 * ((m : ℝ) + 1) * ξ.val m ^ 2 ≤ 1) :
    (1 / 2 : ℝ) ^ (m + 2) ≤ ((1 / 2 : ℂ) + (1 / 2 : ℂ) * ∑' n, (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a n * ξ.val n : ℝ) : ℂ))).re := by
  have hs : Summable (fun n : ℕ ↦ (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((a n * ξ.val n : ℝ) : ℂ))) := by
    refine Summable.of_norm_bounded summable_w (fun n ↦ ?_)
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hre : ∀ n : ℕ, ((((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((a n * ξ.val n : ℝ) : ℂ))).re =
      (1 / 2 : ℝ) ^ (n + 1) * Real.cos (a n * ξ.val n) := by
    intro n
    rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hre2 : ((1 / 2 : ℂ) + (1 / 2 : ℂ) * ∑' n, (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a n * ξ.val n : ℝ) : ℂ))).re =
      1 / 2 + 1 / 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * Real.cos (a n * ξ.val n) := by
    rw [Complex.add_re, Complex.mul_re, Complex.re_tsum hs]
    simp_rw [hre]
    norm_num
  rw [hre2]
  have hsc : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * Real.cos (a n * ξ.val n)) := by
    refine Summable.of_norm_bounded summable_w (fun n ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hf : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * Real.cos (a n * ξ.val n) +
      (1 / 2 : ℝ) ^ (n + 1)) := hsc.add summable_w
  have hle := hf.le_tsum m (fun j _ ↦ by
    have := Real.neg_one_le_cos (a j * ξ.val j)
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
    nlinarith)
  rw [hsc.tsum_add summable_w, tsum_wr] at hle
  have hc := cos_nonneg_of ξ m hm
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
  have e2 : (1 / 2 : ℝ) ^ (m + 2) = 1 / 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
  nlinarith


lemma unif_muM : UniformNonvanishing (sm muM) := by
  intro c hc
  set K : ℕ := ⌈Real.exp (32 * c ^ 2)⌉₊
  refine ⟨Real.exp (-(c ^ 2) / 2) * (1 / 2 : ℝ) ^ (K + 2), by positivity, fun ξ hξ ↦ ?_⟩
  have hs : ∑' n, ξ.val n ^ 2 ≤ c ^ 2 := (Real.sqrt_le_left hc.le).mp hξ
  have hK : 32 * c ^ 2 < Real.log ((K : ℝ) + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have := Nat.le_ceil (Real.exp (32 * c ^ 2))
    linarith
  obtain ⟨m, hmK, hm⟩ := pigeon ξ c hs K hK
  have hre := re_bound ξ m hm
  rw [fourier_eq, int_muM, int_character_gamma, norm_mul, Complex.norm_exp]
  have h1 : (-((∑' n, ξ.val n ^ 2 : ℝ) : ℂ) / 2).re = -(∑' n, ξ.val n ^ 2) / 2 := by
    simp
  rw [h1]
  have h2 : Real.exp (-(c ^ 2) / 2) ≤ Real.exp (-(∑' n, ξ.val n ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (1 / 2 : ℝ) ^ (K + 2) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h4 := Complex.re_le_norm ((1 / 2 : ℂ) + (1 / 2 : ℂ) * ∑' n,
    (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) * Complex.exp (Complex.I * ((a n * ξ.val n : ℝ) : ℂ)))
  exact mul_le_mul h2 (by linarith) (by positivity) (by positivity)

end OMA.Disp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200488.main) := by
  intro h
  exact OMA.Disp.not_dense_muM ((h _ OMA.Disp.sm_ac).mpr OMA.Disp.unif_muM)
