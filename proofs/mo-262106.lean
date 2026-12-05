import OMAStatements.S_mo_262106

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder NNReal ENNReal
namespace OMA.S_mo_262106

theorem proj_integrable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {v : ℂ → H} (hv : Continuous v) (hu : ∀ z, ‖v z‖=1) :
    Integrable (fun z => rankOne ℂ (v z) (v z)) μ := by
  have h : Continuous (fun z => rankOne ℂ (v z) (v z)) := by
    simp_rw [rankOne_def']
    exact ((ContinuousLinearMap.toSpanSingletonLIE ℂ H).continuous.comp hv).clm_comp ((innerSL ℂ (E:=H)).continuous.comp hv)
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by simp [hu]

theorem average_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {v : ℂ → H} (hv : Continuous v) (hu : ∀ z, ‖v z‖=1)
    (x : H) : average μ v x = ∫ z, inner ℂ (v z) x • v z ∂μ := by
  rw [average,ContinuousLinearMap.integral_apply (proj_integrable μ hv hu)]
  rfl

theorem avg_matrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {v : ℂ → H} (hv : Continuous v) (hu : ∀ z, ‖v z‖=1)
    (x y : H) : inner ℂ x (average μ v y) = ∫ z, inner ℂ (v z) y * inner ℂ x (v z) ∂μ := by
  let f := fun z => rankOne ℂ (v z) (v z)
  have hf : Integrable f μ := proj_integrable μ hv hu
  have hEval := (ContinuousLinearMap.apply ℂ H y).integrable_comp hf
  rw [average,ContinuousLinearMap.integral_apply hf]
  change (innerSL ℂ x) (∫ z, f z y ∂μ) = _
  change Integrable (fun z => f z y) μ at hEval
  rw [←ContinuousLinearMap.integral_comp_comm (innerSL ℂ x) hEval]
  simp [f,rankOne_apply,inner_smul_right]

def energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure ℂ) (v : ℂ → H) (x : H) := ∫ z, ‖inner ℂ (v z) x‖^2 ∂μ

theorem diag_avg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {v : ℂ → H} (hv : Continuous v) (hu : ∀ z, ‖v z‖=1)
    (x : H) : inner ℂ x (average μ v x) = (energy μ v x : ℂ) := by
  rw [avg_matrix μ hv hu,energy,←integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change inner ℂ (v z) x * inner ℂ x (v z) = _
    rw [←inner_conj_symm (𝕜:=ℂ) x (v z),Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem diag_avg_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {v : ℂ → H} (hv : Continuous v) (hu : ∀ z, ‖v z‖=1)
    (x : H) : inner ℂ (average μ v x) x = (energy μ v x : ℂ) := by
  rw [←inner_conj_symm (average μ v x) x,diag_avg μ hv hu]; simp

theorem avg_positive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {v : ℂ → H} (hv : Continuous v) (hu : ∀ z, ‖v z‖=1) :
    (average μ v).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).2
  intro x; rw [diag_avg_left μ hv hu]; exact ⟨rfl,integral_nonneg fun _ => sq_nonneg _⟩

theorem basis_squares {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) (x : H) : HasSum (fun i => ‖inner ℂ x (b i)‖^2) (‖x‖^2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  have he (i : ℕ) : (inner ℂ x (b i) * inner ℂ (b i) x).re = ‖inner ℂ x (b i)‖^2 := by
    rw [←inner_conj_symm (b i) x,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  change HasSum (fun i => (inner ℂ x (b i) * inner ℂ (b i) x).re) (inner ℂ x x).re at h
  rw [show (inner ℂ x x).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) x] at h
  simpa only [he] using h

theorem energy_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {v : ℂ → H} (hv : Continuous v) (hu : ∀ z, ‖v z‖=1)
    (b : HilbertBasis ℕ ℂ H) : HasSum (fun i => energy μ v (b i)) (μ.real univ) := by
  let F := fun (i : ℕ) (z : ℂ) => ‖inner ℂ (v z) (b i)‖^2
  have hs (z : ℂ) : HasSum (fun i => F i z) 1 := by simpa [F,hu z] using basis_squares b (v z)
  have h := hasSum_integral_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _ => (1:ℝ)) F
    (fun i => (show Continuous (F i) by dsimp [F]; fun_prop).aestronglyMeasurable)
    (fun i => ae_of_all _ fun z => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (ae_of_all _ fun z => (hs z).summable)
    (by simp_rw [(hs _).tsum_eq]; exact integrable_const 1) (ae_of_all _ hs)
  simpa [energy,F] using h

def major (r : ℝ) (n : ℕ) := r^n / Real.sqrt n.factorial

theorem norm_coeff (z : ℂ) (n : ℕ) : ‖coeff z n‖ = major ‖z‖ n := by
  simp [coeff,major,norm_div,norm_pow,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem major_succ (r : ℝ) (n : ℕ) :
    major r (n+1) = major r n * (r / Real.sqrt ((n:ℝ)+1)) := by
  unfold major; rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.sqrt_mul (by positivity),pow_succ]; ring

theorem sum_major {r : ℝ} (hr : 0≤r) : Summable (major r) := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((2*r)^2)
  apply summable_of_ratio_norm_eventually_le (r:=(1:ℝ)/2) (by norm_num)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hN : (2*r)^2 ≤ (n:ℝ)+1 := by
    have H : (k:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsq : 2*r ≤ Real.sqrt ((n:ℝ)+1) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤(n:ℝ)+1 by positivity),Real.sqrt_nonneg ((n:ℝ)+1)]
  have hd : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
  have hfrac : r / Real.sqrt ((n:ℝ)+1) ≤ 1/2 := (div_le_iff₀ hd).2 (by linarith)
  have hnon (j : ℕ) : 0 ≤ major r j := by unfold major; positivity
  rw [Real.norm_of_nonneg (hnon _),Real.norm_of_nonneg (hnon _),major_succ,mul_comm (1/2:ℝ)]
  exact mul_le_mul_of_nonneg_left hfrac (hnon _)

theorem term_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (z : ℂ) (j : ℕ) : ‖coeff z j • b j‖ = major ‖z‖ j := by
  rw [norm_smul,norm_coeff,b.orthonormal.norm_eq_one,mul_one]

theorem raw_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) (z : ℂ) : HasSum (fun n => coeff z n • b n) (rawVector b z) := by
  exact (Summable.of_norm_bounded (sum_major (norm_nonneg z)) (fun n => (term_norm b z n).le)).hasSum

theorem state_cont {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) : Continuous (state b) := by
  have raw : Continuous (rawVector b) := by
    apply continuous_iff_continuousAt.2
    intro z
    let r := ‖z‖+1
    have h : ContinuousOn (rawVector b) (Metric.ball 0 r) :=
      continuousOn_tsum (fun i => by unfold coeff; fun_prop) (sum_major (r:=r) (by dsimp [r]; positivity)) (by
        intro n w hw
        have hw' : ‖w‖ < r := by simpa using hw
        rw [term_norm]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw'.le _) (Real.sqrt_nonneg _))
    exact h.continuousAt (Metric.isOpen_ball.mem_nhds (by simp [r]))
  unfold state; fun_prop

theorem raw_coord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) (z : ℂ) (i : ℕ) : inner ℂ (b i) (rawVector b z) = coeff z i := by
  have h := ((raw_sum b z).mapL (innerSL ℂ (b i))).tsum_eq.symm
  change inner ℂ (b i) (rawVector b z) = ∑' n, inner ℂ (b i) (coeff z n • b n) at h
  rw [h,tsum_eq_single i]
  · simp [inner_smul_right,b.orthonormal.norm_eq_one]
  · intro j hj; simp [inner_smul_right,b.orthonormal.inner_eq_zero hj.symm]

theorem state_coord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) (z : ℂ) (n : ℕ) :
    inner ℂ (b n) (state b z) = Real.exp (-‖z‖^2/2) * coeff z n := by
  rw [state,inner_smul_right,raw_coord]

theorem major_sq {r : ℝ} (n : ℕ) : major r n ^ 2 = (r^2)^n / (n.factorial:ℝ) := by
  rw [major,div_pow,Real.sq_sqrt (by positivity),←pow_mul,←pow_mul,mul_comm n 2]

theorem state_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) (z : ℂ) : ‖state b z‖=1 := by
  have h := basis_squares b (rawVector b z)
  have he (n : ℕ) : ‖inner ℂ (rawVector b z) (b n)‖^2 = (‖z‖^2)^n / n.factorial := by
    rw [norm_inner_symm,raw_coord,norm_coeff,major_sq]
  simp_rw [he] at h
  have hval : ‖rawVector b z‖^2 = Real.exp (‖z‖^2) := by
    simpa only [Real.exp_eq_exp_ℝ] using h.unique (NormedSpace.expSeries_div_hasSum_exp (‖z‖^2))
  have sq : ‖state b z‖^2 = 1 := by
    rw [state,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,hval,
      ←Real.exp_nat_mul,←Real.exp_add]
    convert Real.exp_zero using 2 <;> push_cast <;> ring
  nlinarith [norm_nonneg (state b z)]

theorem positive_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {v : ℂ → H} (hv : Continuous v) (hu : ∀ z, ‖v z‖=1)
    (b : HilbertBasis ℕ ℂ H) :
    ∃ u : ℕ → H, HasSum (fun i => ‖u i‖^2) (μ.real univ) ∧
      HasSum (fun i => rankOne ℂ (u i) (u i)) (average μ v) := by
  let A := average μ v
  have hn : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).2 (avg_positive μ hv hu)
  obtain ⟨B,hB,hBB⟩ := CStarAlgebra.nonneg_iff_exists_isSelfAdjoint_and_eq_mul_self.mp hn
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  have hBB' (x : H) : B (B x) = A x := congrArg (fun T : H →L[ℂ] H => T x) hBB.symm
  have he (i : ℕ) : ‖B (b i)‖^2=energy μ v (b i) := by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ)]
    change (inner ℂ (B (b i)) (B (b i))).re = _
    rw [show inner ℂ (B (b i)) (B (b i))=inner ℂ (b i) (B (B (b i))) from sym _ _,hBB']
    exact congrArg Complex.re (diag_avg μ hv hu (b i))
  have hs : HasSum (fun i => ‖B (b i)‖^2) (μ.real univ) := by
    simpa only [he] using energy_sum μ hv hu b
  let T := fun i => rankOne ℂ (B (b i)) (B (b i))
  have hT : Summable T := Summable.of_norm_bounded hs.summable (fun i => by simp [T,pow_two])
  refine ⟨fun i => B (b i),hs,?_⟩
  have eq : ∑' i, T i = A := by
    ext x
    have h1 := hT.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)
    have h2 := (b.hasSum_repr (B x)).mapL B
    have e (i : ℕ) : T i x = B (b.repr (B x) i • b i) := by
      rw [map_smul,b.repr_apply_apply]
      change inner ℂ (B (b i)) x • B (b i) = _
      rw [show inner ℂ (B (b i)) x = inner ℂ (b i) (B x) from sym _ _]
    change HasSum (fun i => T i x) ((∑' i, T i) x) at h1
    change HasSum (fun i => B (b.repr (B x) i • b i)) (B (B x)) at h2
    simp_rw [e] at h1
    exact h1.unique h2 |>.trans (hBB' x)
  change HasSum T A
  rw [←eq]; exact hT.hasSum

theorem signed_nuclear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {v : ℂ → H}
    (hv : Continuous v) (hu : ∀ z, ‖v z‖=1) (b : HilbertBasis ℕ ℂ H) :
    traceClass (average μ v - average ν v) := by
  obtain ⟨a,ha,sa⟩ := positive_decomp μ hv hu b
  obtain ⟨b',hb,sb⟩ := positive_decomp ν hv hu b
  let u := Sum.elim a (fun i => -b' i)
  let w := Sum.elim a b'
  refine ⟨u,w,Summable.sum _ ?_ ?_,?_⟩
  · simpa [u,w,Function.comp_def,←sq] using ha.summable
  · simpa [u,w,Function.comp_def,←sq] using hb.summable
  · rw [sub_eq_add_neg]
    apply HasSum.sum
    · exact sa
    · simpa [u,w,Function.comp_def] using sb.neg

def polyVector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (s : Finset ℕ) (a : ℕ → ℂ) :=
  ∑ i ∈ s, (conj (a i) * (Real.sqrt i.factorial : ℂ)) • b i

theorem poly_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure ℂ) (b : HilbertBasis ℕ ℂ H) (s : Finset ℕ) (a : ℕ → ℂ) :
    energy μ (state b) (polyVector b s a) = polyMass μ s a := by
  unfold energy polyMass; apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have he : inner ℂ (polyVector b s a) (state b z) =
      (Real.exp (-‖z‖^2/2):ℂ) * ∑ i ∈ s, a i*z^i := by
    rw [polyVector,sum_inner,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_smul_left,state_coord,coeff,map_mul,Complex.conj_ofReal,Complex.conj_conj]
    have hi : (Real.sqrt i.factorial : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt (i.factorial:ℝ) ≠ 0 by positivity)
    field_simp <;> ring
  change ‖inner ℂ (state b z) (polyVector b s a)‖^2 = _
  rw [norm_inner_symm,he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),←Real.exp_nat_mul]
  congr 2; push_cast; ring

theorem signed_diag {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {v : ℂ → H}
    (hv : Continuous v) (hu : ∀ z, ‖v z‖=1) (x : H) :
    inner ℂ ((average μ v-average ν v) x) x = ((energy μ v x-energy ν v x:ℝ):ℂ) := by
  rw [ContinuousLinearMap.sub_apply,inner_sub_left,diag_avg_left μ hv hu,diag_avg_left ν hv hu,Complex.ofReal_sub]

theorem polynomial_criterion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (b : HilbertBasis ℕ ℂ H) :
    (average μ (state b)-average ν (state b)).IsPositive ↔ ∀ s a, polyMass ν s a ≤ polyMass μ s a := by
  let A := average μ (state b)-average ν (state b)
  have hd := signed_diag μ ν (state_cont b) (state_unit b)
  constructor
  · intro hp s a
    have h := hp.re_inner_nonneg_left (polyVector b s a)
    rw [hd] at h
    change 0 ≤ energy μ _ (polyVector b s a) - energy ν _ (polyVector b s a) at h
    rw [poly_energy,poly_energy] at h
    linarith
  · intro hp
    apply (ContinuousLinearMap.isPositive_iff_complex _).2
    intro x
    have lim := (b.hasSum_repr x)
    let S := fun s : Finset ℕ => ∑ i ∈ s, b.repr x i • b i
    have continuousQ : Continuous (fun u : H => (inner ℂ (A u) u).re) :=
      Complex.continuous_re.comp (A.continuous.inner continuous_id)
    have hN (s : Finset ℕ) : 0 ≤ (inner ℂ (A (S s)) (S s)).re := by
      let a := fun i => conj (b.repr x i / (Real.sqrt i.factorial:ℂ))
      have he : S s=polyVector b s a := by
        apply Finset.sum_congr rfl; intro i _
        have hi : (Real.sqrt i.factorial : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt (i.factorial:ℝ) ≠ 0 by positivity)
        simp [a,hi]
      rw [he]; change 0 ≤ (inner ℂ ((average μ (state b)-average ν (state b)) _) _).re
      rw [hd,Complex.ofReal_re,poly_energy,poly_energy]
      exact sub_nonneg.mpr (hp s a)
    have tend : Tendsto (fun s => (inner ℂ (A (S s)) (S s)).re) atTop (𝓝 (inner ℂ (A x) x).re) :=
      (continuousQ.tendsto x).comp (show Tendsto S atTop (𝓝 x) from lim)
    refine ⟨?_,ge_of_tendsto tend (Eventually.of_forall hN)⟩
    rw [hd]; rfl

theorem avg_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure ℂ) {v : ℂ → H} (hu : ∀ z, ‖v z‖=1) : ‖average μ v‖ ≤ μ.real univ := by
  unfold average
  calc
    _ ≤ ∫ z, ‖rankOne ℂ (v z) (v z)‖ ∂μ := norm_integral_le_integral_norm _
    _ = μ.real univ := by simp [hu]

theorem diag_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure ℂ) [IsFiniteMeasure μ] {v : ℂ → H} (hv : Continuous v) (hu : ∀ z, ‖v z‖=1)
    (b : HilbertBasis ℕ ℂ H) :
    HasSum (fun i => inner ℂ (b i) (average μ v (b i))) (μ.real univ : ℂ) := by
  simp_rw [diag_avg μ hv hu]
  exact (energy_sum μ hv hu b).mapL Complex.ofRealCLM

theorem negative_atom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) :
    let μ := (2:ℝ≥0) • Measure.dirac (0:ℂ)
    let ν := Measure.dirac (1:ℂ)
    μ.real univ-ν.real univ=1 ∧ ¬(average μ (state b)-average ν (state b)).IsPositive := by
  dsimp only
  constructor
  · norm_num [measureReal_def]
  · intro hp
    have h := (polynomial_criterion _ _ b).1 hp {1} (fun _ => 1)
    simp [polyMass] at h
    exact (Real.exp_pos (-1)).not_ge h

theorem full : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H),
    (Continuous (state b) ∧ ∀ z, ‖state b z‖=1) ∧
    (∀ (P : SignedMeasure ℂ), let v := state b
      let A := signedAverage P v
      (∀ x, A x = (∫ z, inner ℂ (v z) x • v z ∂P.toJordanDecomposition.posPart)
                   - ∫ z, inner ℂ (v z) x • v z ∂P.toJordanDecomposition.negPart) ∧
      ‖A‖ ≤ P.totalVariation.real univ ∧ IsSelfAdjoint A ∧ traceClass A ∧
      (∀ e : HilbertBasis ℕ ℂ H, HasSum (fun i => inner ℂ (e i) (A (e i))) (P univ : ℂ)) ∧
      (A.IsPositive ↔ ∀ s a, polyMass P.toJordanDecomposition.negPart s a ≤
                              polyMass P.toJordanDecomposition.posPart s a)) ∧
    (∀ (μ : Measure ℂ) [IsProbabilityMeasure μ], let A := average μ (state b)
      A.IsPositive ∧ IsSelfAdjoint A ∧ traceClass A ∧
      ∀ e : HilbertBasis ℕ ℂ H, HasSum (fun i => inner ℂ (e i) (A (e i))) 1) ∧
    (let μ := (2:ℝ≥0) • Measure.dirac (0:ℂ)
     let ν := Measure.dirac (1:ℂ)
     μ.real univ-ν.real univ=1 ∧ ¬(average μ (state b)-average ν (state b)).IsPositive) := by
  intro H _ _ _ b
  have hv := state_cont b
  have hu := state_unit b
  refine ⟨⟨hv,hu⟩,?_,?_,negative_atom b⟩
  · intro P
    let μ := P.toJordanDecomposition.posPart
    let ν := P.toJordanDecomposition.negPart
    dsimp only
    refine ⟨?_,?_,?_,signed_nuclear μ ν hv hu b,?_,polynomial_criterion μ ν b⟩
    · intro x
      rw [signedAverage,ContinuousLinearMap.sub_apply,average_apply _ hv hu,average_apply _ hv hu]
    · calc
        ‖signedAverage P (state b)‖ ≤ ‖average μ (state b)‖+‖average ν (state b)‖ := norm_sub_le _ _
        _ ≤ μ.real univ+ν.real univ := add_le_add (avg_bound μ hu) (avg_bound ν hu)
        _ = P.totalVariation.real univ := by simp [μ,ν,SignedMeasure.totalVariation,measureReal_add_apply]
    · exact ((ContinuousLinearMap.isPositive_iff' _).1 (avg_positive μ hv hu)).1.sub
        ((ContinuousLinearMap.isPositive_iff' _).1 (avg_positive ν hv hu)).1
    · intro e
      have hs := (diag_sum μ hv hu e).sub (diag_sum ν hv hu e)
      rw [P.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ,Complex.ofReal_sub]
      simp only [signedAverage,ContinuousLinearMap.sub_apply,inner_sub_right]
      exact hs
  · intro μ _
    dsimp only
    have hp := avg_positive μ hv hu
    refine ⟨hp,((ContinuousLinearMap.isPositive_iff' _).1 hp).1,?_,?_⟩
    · have hz : average (0:Measure ℂ) (state b)=0 := by simp [average]
      simpa only [hz,sub_zero] using signed_nuclear μ 0 hv hu b
    · intro e; simpa using diag_sum μ hv hu e

end OMA.S_mo_262106

theorem OMA.solution : type_of% @OMA.S_mo_262106.main := by
  exact OMA.S_mo_262106.full
