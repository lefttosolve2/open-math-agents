import OMAStatements.S_mo_390335
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped ENNReal NNReal ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Set

namespace OMA.S_mo_390335

noncomputable section

/- Trigonometric polynomials are represented by their finitely supported Fourier coefficients. -/
abbrev TG := AddMonoidAlgebra ℂ ℤ

def char : Multiplicative ℤ →* ContinuousMap Torus ℂ where
  toFun n := fourier n.toAdd
  map_one' := by ext x; exact fourier_zero
  map_mul' m n := by ext x; exact fourier_add

def rD : TG →ₐ[ℂ] ContinuousMap Torus ℂ :=
  AddMonoidAlgebra.lift ℂ _ ℤ char

def sc (m : ℤ → ℂ) : TG →ₗ[ℂ] TG where
  toFun a := AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset a.coeff.support (fun n => m n * a.coeff n) (by
      intro n h
      exact Finsupp.mem_support_iff.mpr fun hz => h (by simp [hz]))
  map_add' a b := by ext n; simp [mul_add]
  map_smul' c a := by ext n; simp [mul_left_comm]

@[simp] lemma scale_coeff (m : ℤ → ℂ) (a : TG) (n : ℤ) :
    (sc m a).coeff n = m n * a.coeff n := rfl

lemma render_single (n : ℤ) (c : ℂ) :
    rD (AddMonoidAlgebra.single n c) = c • fourier n :=
  AddMonoidAlgebra.lift_single char n c

lemma render_scale (m : ℤ → ℂ) (a : TG) :
    rD (sc m a) = polynomial m a.coeff := by
  rw [polynomial, rD, AddMonoidAlgebra.lift_apply]
  change (∑ n ∈ (sc m a).coeff.support, (m n * a.coeff n) • fourier n) =
    ∑ n ∈ a.coeff.support, (m n * a.coeff n) • fourier n
  apply Finset.sum_subset
  · intro n hn
    contrapose hn
    simp only [Finsupp.mem_support_iff, not_not] at hn ⊢
    simp [hn]
  · intro n _ hn
    simp only [Finsupp.mem_support_iff, not_not, scale_coeff] at hn
    simp [hn]

lemma render_coeff (a : TG) (n : ℤ) :
    fourierCoeff (rD a) n = a.coeff n := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [fourierCoeff]
  | add a b ha hb =>
    rw [map_add]
    change fourierCoeff ((rD a : Torus → ℂ) + (rD b : Torus → ℂ)) n = _
    rw [fourierCoeff.add ((rD a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((rD b).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change fourierCoeff (rD a) n + fourierCoeff (rD b) n = _
    rw [ha, hb]
    rfl
  | single k c =>
    rw [render_single]
    change fourierCoeff (c • (fourier k : Torus → ℂ)) n = _
    rw [fourierCoeff.const_smul, fourierCoeff_fourier]
    rw [Pi.single_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : k = n
    · subst k; simp
    · simp [h, Ne.symm h]

def eL (p : ℝ≥0∞) [Fact (1 ≤ p)] : TG →ₗ[ℂ] Lp ℂ p haar :=
  (ContinuousMap.toLp p haar ℂ).toLinearMap.comp rD.toLinearMap

lemma evalLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : TG) :
    eL p a = ContinuousMap.toLp p haar ℂ (rD a) := rfl

lemma evalLp_coeff (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : TG) (n : ℤ) :
    fourierCoeff (eL p a) n = a.coeff n :=
  (congrFun (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp haar (rD a))) n).trans
    (render_coeff a n)

lemma dense_evalLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (eL p) := by
  have hspan : Submodule.span ℂ (Set.range (fourierLp (T := 1) p)) ≤ (eL p).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    refine ⟨AddMonoidAlgebra.single n 1, ?_⟩
    rw [evalLp_apply, render_single, one_smul]
  change Dense ((eL p).range : Set (Lp ℂ p haar))
  have h := Submodule.topologicalClosure_mono hspan
  rw [span_fourierLp_closure_eq_top hp, top_le_iff] at h
  rw [dense_iff_closure_eq]
  exact congrArg (fun s : Submodule ℂ (Lp ℂ p haar) => (s : Set (Lp ℂ p haar))) h

def uP (k : ℤ) : TG →ₗ[ℂ] TG :=
  sc fun n => if k ≤ n then 1 else 0

@[simp] lemma upper_coeff (k : ℤ) (a : TG) (n : ℤ) :
    (uP k a).coeff n = if k ≤ n then a.coeff n else 0 := by
  simp [uP, apply_ite₂]

lemma cZ {a b : TG} {n : ℤ}
    (h : ∀ i ∈ a.coeff.support, ∀ j ∈ b.coeff.support, i + j ≠ n) :
    (a * b).coeff n = 0 := by
  rw [AddMonoidAlgebra.coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  simp [h i hi j hj]

/- The strictly negative frequencies and the nonnegative frequencies each form a multiplicative
   sector. The resulting square identity gives the bound at twice the exponent. -/
lemma upper_square (a : TG) :
    uP 0 (2 * (a * uP 0 a) - a * a) = uP 0 a * uP 0 a := by
  let b := uP 0 a
  let c := a - b
  have hb : uP 0 (b * b) = b * b := by
    ext n
    rw [upper_coeff]
    by_cases hn : 0 ≤ n
    · simp [hn]
    · rw [if_neg hn]
      symm
      apply cZ
      intro i hi j hj
      have hi' : 0 ≤ i := by
        by_contra h
        exact (Finsupp.mem_support_iff.mp hi) (by simp [b, h])
      have hj' : 0 ≤ j := by
        by_contra h
        exact (Finsupp.mem_support_iff.mp hj) (by simp [b, h])
      omega
  have hc : uP 0 (c * c) = 0 := by
    ext n
    rw [upper_coeff]
    by_cases hn : 0 ≤ n
    · rw [if_pos hn]
      apply cZ
      intro i hi j hj
      have hi' : ¬ 0 ≤ i := by
        intro h
        exact (Finsupp.mem_support_iff.mp hi) (by simp [c, b, h])
      have hj' : ¬ 0 ≤ j := by
        intro h
        exact (Finsupp.mem_support_iff.mp hj) (by simp [c, b, h])
      omega
    · simp [hn]
  have he : 2 * (a * b) - a * a = b * b - c * c := by dsimp [c]; ring
  change uP 0 (2 * (a * b) - a * a) = _
  rw [he, map_sub, hb, hc, sub_zero]


abbrev L2 := Lp ℂ 2 haar
abbrev LS := lp (fun _ : ℤ => ℂ) 2

def mS : LS →L[ℂ] LS :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun n => if 0 ≤ n then f n else 0, (lp.memℓp f).mono' (fun n => by split <;> simp)⟩
      map_add' := fun a b => by ext n; simp only [lp.coeFn_add, Pi.add_apply]; split <;> simp_all
      map_smul' := fun c a => by ext n; simp only [lp.coeFn_smul, Pi.smul_apply]; split <;> simp_all }
    1 (fun f => by
      rw [one_mul]
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖(if 0 ≤ n then f n else (0 : ℂ))‖ ≤ ‖f n‖
      split <;> simp)

def pJ : L2 →L[ℂ] L2 :=
  fourierBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (mS.comp fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

lemma repr_proj2 (f : L2) (n : ℤ) :
    fourierBasis.repr (pJ f) n = if 0 ≤ n then fourierBasis.repr f n else 0 := by
  change fourierBasis.repr (fourierBasis.repr.symm (mS (fourierBasis.repr f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma proj2_eval (a : TG) : pJ (eL 2 a) = eL 2 (uP 0 a) := by
  apply fourierBasis.repr.injective
  ext n
  rw [repr_proj2, fourierBasis_repr, fourierBasis_repr, evalLp_coeff, evalLp_coeff, upper_coeff]

lemma proj2_bound (f : L2) : ‖pJ f‖ ≤ ‖f‖ := by
  rw [← fourierBasis.repr.norm_map (pJ f), ← fourierBasis.repr.norm_map f]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  rw [repr_proj2]
  split <;> simp

lemma proj2_selfAdjoint (f g : L2) :
    inner ℂ (pJ f) g = inner ℂ f (pJ g) := by
  simp_rw [← fourierBasis.repr.inner_map_map, lp.inner_eq_tsum, repr_proj2]
  congr with n
  split <;> simp_all

lemma continuous_memLp (f : ContinuousMap Torus ℂ) (p : ℝ≥0∞) :
    MemLp f p haar :=
  f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma norm_cont_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ContinuousMap Torus ℂ) :
    ‖ContinuousMap.toLp p haar ℂ f‖ = lpNorm f p haar := by
  rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp haar f),
    toReal_eLpNorm (continuous_memLp f p).1]

lemma coe_ofReal_double (r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (2*r) = ENNReal.ofReal r * 2 := by
  rw [mul_comm, ENNReal.ofReal_mul hr]
  norm_num

lemma lpNorm_mul_double (r : ℝ) (hr : 0 < r) (f g : ContinuousMap Torus ℂ) :
    lpNorm (fun x => f x * g x) (ENNReal.ofReal r) haar ≤
      lpNorm f (ENNReal.ofReal (2*r)) haar * lpNorm g (ENNReal.ofReal (2*r)) haar := by
  have hh : (2*r).HolderTriple (2*r) r := by
    refine ⟨?_, by positivity, by positivity⟩
    field_simp; ring
  have := hh.ennrealOfReal
  have hf := continuous_memLp f (ENNReal.ofReal (2*r))
  have hg := continuous_memLp g (ENNReal.ofReal (2*r))
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := ENNReal.ofReal (2*r))
    (q := ENNReal.ofReal (2*r)) (r := ENNReal.ofReal r)
    hf.1 hg.1 (· * ·) 1 (.of_forall fun _ => by simp)
  simp only [ENNReal.coe_one, one_mul] at h
  have hfg : AEStronglyMeasurable (fun x => f x * g x) haar :=
    (f.continuous.mul g.continuous).aestronglyMeasurable
  rw [← toReal_eLpNorm hf.1, ← toReal_eLpNorm hg.1, ← toReal_eLpNorm hfg,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h

lemma lQ (r : ℝ) (hr : 0 < r) (f : ContinuousMap Torus ℂ) :
    lpNorm (fun x => f x * f x) (ENNReal.ofReal r) haar =
      lpNorm f (ENNReal.ofReal (2*r)) haar ^ 2 := by
  have hf : AEStronglyMeasurable (fun x => f x * f x) haar :=
    (f.continuous.mul f.continuous).aestronglyMeasurable
  rw [← toReal_eLpNorm hf,
    ← toReal_eLpNorm (continuous_memLp f (ENNReal.ofReal (2*r))).1, ← ENNReal.toReal_pow, coe_ofReal_double _ hr.le]
  have hh := eLpNorm_norm_rpow (μ := haar) (p := ENNReal.ofReal r)
    (f : Torus → ℂ) (q := 2) (by norm_num)
  rw [ENNReal.rpow_two] at hh
  norm_num at hh
  rw [← hh]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact .of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, pow_two]

lemma uD (r : ℝ) (hr : 1 ≤ r) (C : ℝ) (hC : 1 ≤ C)
    (h : ∀ a : TG, lpNorm (rD (uP 0 a)) (ENNReal.ofReal r) haar ≤
      C * lpNorm (rD a) (ENNReal.ofReal r) haar) (a : TG) :
    lpNorm (rD (uP 0 a)) (ENNReal.ofReal (2*r)) haar ≤
      (3*C) * lpNorm (rD a) (ENNReal.ofReal (2*r)) haar := by
  let b := uP 0 a
  let X := lpNorm (rD b) (ENNReal.ofReal (2*r)) haar
  let Y := lpNorm (rD a) (ENNReal.ofReal (2*r)) haar
  have hp : 1 ≤ ENNReal.ofReal r := by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hr' : 0 < r := by positivity
  have h1 := lpNorm_mul_double r hr' (rD a) (rD b)
  have h2 := lQ r hr' (rD a)
  have h3 := lQ r hr' (rD b)
  have hineq : X^2 ≤ C * (2*(Y*X) + Y^2) := by
    rw [← h3]
    change lpNorm (⇑(rD b * rD b)) (ENNReal.ofReal r) haar ≤ _
    rw [← map_mul]
    change lpNorm (rD (uP 0 a * uP 0 a)) (ENNReal.ofReal r) haar ≤ _
    rw [← upper_square]
    apply (h _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [two_mul, map_sub, map_add]
    change lpNorm ((⇑(rD (a*b)) + ⇑(rD (a*b))) - ⇑(rD (a*a)))
      (ENNReal.ofReal r) haar ≤ _
    have hab := continuous_memLp (rD (a*b)) (ENNReal.ofReal r)
    calc
      _ ≤ lpNorm (⇑(rD (a*b)) + ⇑(rD (a*b))) (ENNReal.ofReal r) haar +
          lpNorm (rD (a*a)) (ENNReal.ofReal r) haar :=
        lpNorm_sub_le (hab.add hab) hp
      _ ≤ (lpNorm (rD (a*b)) (ENNReal.ofReal r) haar +
          lpNorm (rD (a*b)) (ENNReal.ofReal r) haar) + Y^2 := by
        apply add_le_add (lpNorm_add_le hab hp)
        rw [← h2, map_mul]
        rfl
      _ ≤ _ := by
        rw [map_mul]
        change lpNorm (fun x => rD a x * rD b x) (ENNReal.ofReal r) haar ≤ Y*X at h1
        change lpNorm (fun x => rD a x * rD b x) (ENNReal.ofReal r) haar +
          lpNorm (fun x => rD a x * rD b x) (ENNReal.ofReal r) haar + Y^2 ≤ _
        linarith
  change X ≤ 3*C*Y
  have hX : 0 ≤ X := lpNorm_nonneg
  have hY : 0 ≤ Y := lpNorm_nonneg
  by_contra! hbad
  have h₁ : 0 ≤ C * Y := by positivity
  have hXY : 0 ≤ X - Y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) hY]
  have h₅ : 0 < X * (X - 3*C*Y) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg h₁ hXY]

lemma uY (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : TG,
      lpNorm (rD (uP 0 a)) (ENNReal.ofReal (2^(k+1) : ℝ)) haar ≤
        C * lpNorm (rD a) (ENNReal.ofReal (2^(k+1) : ℝ)) haar := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun a => ?_⟩
    have h := proj2_bound (eL 2 a)
    rw [proj2_eval, evalLp_apply, evalLp_apply, norm_cont_toLp, norm_cont_toLp] at h
    simpa using h
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨3*C, by linarith, fun a => ?_⟩
    have hd := uD ((2 : ℝ)^(k+1)) (one_le_pow₀ (by norm_num)) C hC h a
    simpa [pow_succ' (2 : ℝ) (k+1)] using hd


def iL {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Lp ℂ q haar →L[ℂ] Lp ℂ p haar :=
  LinearMap.mkContinuous
    { toFun := fun (f : Lp ℂ q haar) =>
        ⟨f.val, Lp.antitone hpq f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun (f : Lp ℂ q haar) => by
      change (eLpNorm f p haar).toReal ≤ 1 * (eLpNorm f q haar).toReal
      rw [one_mul]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le hpq (Lp.aestronglyMeasurable f)))

lemma inclLp_coe {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f : Lp ℂ q haar) : (iL hpq f : Torus → ℂ) = f := rfl

lemma inclLp_eval {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (a : TG) : iL hpq (eL q a) = eL p a := by
  apply Lp.ext
  rw [inclLp_coe]
  exact (ContinuousMap.coeFn_toLp haar (rD a) (p := q) (𝕜 := ℂ)).trans
    (ContinuousMap.coeFn_toLp haar (rD a) (p := p) (𝕜 := ℂ)).symm

def eS (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℤ → ℂ) :
    Lp ℂ p haar →L[ℂ] Lp ℂ p haar :=
  ((eL p).comp (sc m)).extendOfNorm (eL p)

lemma extendScale_eval (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (m : ℤ → ℂ) (h : ∃ C : ℝ, ∀ a, ‖eL p (sc m a)‖ ≤ C * ‖eL p a‖) (a : TG) :
    eS p m (eL p a) = eL p (sc m a) :=
  LinearMap.extendOfNorm_eq (dense_evalLp p hp) h a

def pS (n : ℤ) : ℂ := if 0 ≤ n then 1 else 0

lemma proj2_incl {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (h2p : 2 ≤ p)
    (h : ∃ C : ℝ, ∀ a, ‖eL p (uP 0 a)‖ ≤ C * ‖eL p a‖) (f : Lp ℂ p haar) :
    pJ (iL h2p f) = iL h2p (eS p pS f) := by
  refine (dense_evalLp p hp).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  rw [extendScale_eval p hp pS h, inclLp_eval, inclLp_eval, proj2_eval]
  rfl

lemma Fourier_coeff_bound (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p haar) (n : ℤ) : ‖fourierCoeff f n‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ x : Torus, ‖fourier (-n) x • f x‖ ∂haar :=
      norm_integral_le_integral_norm _
    _ = ∫ x : Torus, ‖f x‖ ∂haar := by
      simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    _ = lpNorm f 1 haar := (lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f)).symm
    _ ≤ ‖f‖ := by
      rw [← toReal_eLpNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p) (Lp.aestronglyMeasurable f))

def co (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) : Lp ℂ p haar →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => fourierCoeff f n
      map_add' := fun f g => by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_add f g)) n,
          fourierCoeff.add ((Lp.memLp f).integrable Fact.out) ((Lp.memLp g).integrable Fact.out)]
        rfl
      map_smul' := fun c f => by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c f)) n, fourierCoeff.const_smul]
        rfl }
    1 (fun f => by rw [one_mul]; exact Fourier_coeff_bound p f n)

lemma coefficient_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) (f : Lp ℂ p haar) :
    co p n f = fourierCoeff f n := rfl

def sh (k : ℤ) (a : TG) : TG := AddMonoidAlgebra.single k 1 * a

@[simp] lemma shift_coeff (k : ℤ) (a : TG) (n : ℤ) :
    (sh k a).coeff n = a.coeff (n-k) := by
  rw [sh, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, sub_eq_neg_add]

lemma shift_norm (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) (a : TG) :
    ‖eL p (sh k a)‖ = ‖eL p a‖ := by
  rw [evalLp_apply, evalLp_apply, norm_cont_toLp, norm_cont_toLp]
  rw [← toReal_eLpNorm (continuous_memLp _ p).1, ← toReal_eLpNorm (continuous_memLp _ p).1]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact .of_forall fun x => by
    rw [sh, map_mul, render_single, one_smul]
    change ‖fourier k x * rD a x‖ = ‖rD a x‖
    simp only [norm_mul, fourier_apply, Circle.norm_coe, one_mul]

lemma upper_shift (k : ℤ) (a : TG) :
    uP k a = sh k (uP 0 (sh (-k) a)) := by
  ext n
  simp only [upper_coeff, shift_coeff]
  by_cases h : k ≤ n
  · rw [if_pos h, if_pos (by omega), show n-k-(-k) = n by omega]
  · rw [if_neg h, if_neg (by omega)]

lemma telescope (m : ℤ → ℂ) {l n : ℤ} (h : l ≤ n) :
    (∑ j ∈ Finset.Ioc l n, (m j - m (j-1))) = m n - m l := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = l + i :=
    ⟨(n-l).toNat, by omega⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have his : l + ((i+1 : ℕ) : ℤ) = Order.succ (l + (i : ℤ)) := by
      rw [Order.succ_eq_add_one]
      omega
    rw [his, ← Finset.insert_Ioc_right_eq_Ioc_succ (by omega), Finset.sum_insert, ih (by omega)]
    · rw [Order.succ_eq_add_one]
      simp
    · simp [Order.succ_eq_add_one]

/- Summation by parts over a finite interval containing the support of the polynomial. -/
lemma multiplier_decomp (m : ℤ → ℂ) (a : TG) {l u : ℤ}
    (h : ∀ n ∈ a.coeff.support, l ≤ n ∧ n ≤ u) :
    sc m a = m l • a + ∑ j ∈ Finset.Ioc l u, (m j - m (j-1)) • uP j a := by
  ext n
  simp only [scale_coeff, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    upper_coeff]
  by_cases hn : n ∈ a.coeff.support
  · obtain ⟨hln, hnu⟩ := h n hn
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have hfilter : (Finset.Ioc l u).filter (fun j => j ≤ n) = Finset.Ioc l n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [hfilter, ← Finset.sum_mul, telescope m hln]
    ring
  · have hz : a.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
    simp [hz]

lemma variation_bound (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) (hC : 0 ≤ C)
    (hKernel : ∀ a, ‖eL p (uP 0 a)‖ ≤ C * ‖eL p a‖)
    (m : ℤ → ℂ) (B : ℝ) (hm : Summable (fun n : ℤ => ‖m n - m (n - 1)‖))
    (hB : (∑' n : ℤ, ‖m n - m (n - 1)‖) ≤ B) (hm0 : Tendsto m atBot (𝓝 0)) (a : TG) :
    ‖eL p (sc m a)‖ ≤ (C*B) * ‖eL p a‖ := by
  have hup (j : ℤ) : ‖eL p (uP j a)‖ ≤ C * ‖eL p a‖ := by
    rw [upper_shift, shift_norm]
    simpa only [shift_norm] using hKernel (sh (-j) a)
  have hlim : Tendsto (fun l => ‖m l‖ * ‖eL p a‖ + (C*B) * ‖eL p a‖)
      atBot (𝓝 ((C*B) * ‖eL p a‖)) := by
    simpa using (hm0.norm.mul_const ‖eL p a‖).add_const ((C*B) * ‖eL p a‖)
  apply ge_of_tendsto hlim
  obtain ⟨L, hL⟩ := a.coeff.support.bddBelow
  obtain ⟨U, hU⟩ := a.coeff.support.bddAbove
  filter_upwards [eventually_le_atBot L] with l hl
  have hd : ∀ n ∈ a.coeff.support, l ≤ n ∧ n ≤ U :=
    fun n hn => ⟨hl.trans (hL hn), hU hn⟩
  rw [multiplier_decomp m a hd, map_add, map_smul, map_sum]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  apply add_le_add_right
  calc
    _ ≤ ∑ j ∈ Finset.Ioc l U, ‖(m j - m (j-1)) • eL p (uP j a)‖ := by
      simpa only [map_smul] using norm_sum_le
        (Finset.Ioc l U) (fun j => (m j - m (j-1)) • eL p (uP j a))
    _ ≤ ∑ j ∈ Finset.Ioc l U, ‖m j - m (j-1)‖ * (C * ‖eL p a‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hup j) (norm_nonneg _)
    _ ≤ B * (C * ‖eL p a‖) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((hm.sum_le_tsum _ (fun j _ => norm_nonneg _)).trans hB)
        (by positivity)
    _ = _ := by ring


abbrev SF := SimpleFunc Torus ℂ

def sL (p : ℝ≥0∞) [Fact (1 ≤ p)] : SF →ₗ[ℂ] Lp ℂ p haar where
  toFun f := (f.memLp_of_isFiniteMeasure p haar).toLp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma simpleLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : SF) :
    (sL p f : Torus → ℂ) =ᵐ[haar] f :=
  (f.memLp_of_isFiniteMeasure p haar).coeFn_toLp

lemma dense_simpleLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (sL p) := by
  apply (Lp.simpleFunc.isDenseEmbedding (E := ℂ) (μ := haar) hp).dense.mono
  rintro _ ⟨f, rfl⟩
  exact ⟨Lp.simpleFunc.toSimpleFunc f, by
    apply Lp.ext
    exact (simpleLp_ae p _).trans (Lp.simpleFunc.toSimpleFunc_eq_toFun f)⟩

lemma inclLp_simple {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : p ≤ q)
    (f : SF) : iL h (sL q f) = sL p f :=
  Lp.ext (by rw [inclLp_coe]; exact (simpleLp_ae q f).trans (simpleLp_ae p f).symm)

abbrev nA (r : ℝ) (f : Torus → ℂ) : ℝ := lpNorm f (ENNReal.ofReal r) haar

lemma normAt_congr {r : ℝ} {f g : Torus → ℂ} (h : f =ᵐ[haar] g)
    (hm : AEStronglyMeasurable g haar) : nA r f = nA r g := by
  unfold nA
  rw [← toReal_eLpNorm (hm.congr h.symm), ← toReal_eLpNorm hm, eLpNorm_congr_ae h]

lemma normAt_lp (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)]
    (f : Lp ℂ (ENNReal.ofReal r) haar) : nA r f = ‖f‖ :=
  (toReal_eLpNorm (Lp.aestronglyMeasurable f)).symm

lemma normAt_moment {r : ℝ} (hr : 0 < r) {f : Torus → ℂ}
    (hf : AEStronglyMeasurable f haar) :
    nA r f = (∫ x, ‖f x‖ ^ r ∂haar) ^ r⁻¹ := by
  simpa [ENNReal.toReal_ofReal hr.le] using lpNorm_eq_integral_norm_rpow_toReal
    (p := ENNReal.ofReal r) (by positivity) (by simp) hf

lemma moment_normAt {r : ℝ} (hr : 0 < r) {f : Torus → ℂ}
    (hf : AEStronglyMeasurable f haar) :
    (nA r f) ^ r = ∫ x, ‖f x‖ ^ r ∂haar := by
  rw [normAt_moment hr hf, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
    inv_mul_cancel₀ hr.ne', Real.rpow_one]

lemma holder_pair (f g : L2) {r s : ℝ} (hrs : r.HolderConjugate s)
    (hf : MemLp f (ENNReal.ofReal r) haar) (hg : MemLp g (ENNReal.ofReal s) haar) :
    ‖inner ℂ g f‖ ≤ nA r f * nA s g := by
  rw [L2.inner_def, normAt_moment hrs.pos hf.1, normAt_moment hrs.symm.pos hg.1]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj]
  simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq hrs hf hg

lemma star_lp_add (f g : L2) : star (f + g) = star f + star g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_star f, Lp.coeFn_star g,
    Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g)] with x h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.star_apply, Pi.add_apply, star_add]

lemma star_lp_smul (c : ℂ) (f : L2) : star (c • f) = conj c • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_star f, Lp.coeFn_smul c f,
    Lp.coeFn_smul (conj c) (star f)] with x h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
  exact mul_comm _ _

lemma continuous_star_lp : Continuous (star : L2 → L2) := by
  let J := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 haar
  have hJ : (star : L2 → L2) = J := by
    funext f
    apply Lp.ext
    filter_upwards [Lp.coeFn_star f, ContinuousLinearMap.coeFn_compLpL
      Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap f (p := 2) (μ := haar)]
      with x h₁ h₂
    rw [h₁, h₂]
    rfl
  rw [hJ]
  exact J.continuous

lemma norm_star_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p haar) :
    ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star]

def p2 : L2 →ₗ[ℂ] L2 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f g => inner ℂ (star g) (pJ f))
    (fun f₁ f₂ g => by simp [inner_add_right])
    (fun c f g => by simp [inner_smul_right])
    (fun f g₁ g₂ => by rw [star_lp_add, inner_add_left])
    (fun c f g => by rw [star_lp_smul, inner_smul_left]; simp)

lemma pair2_apply (f g : L2) : p2 f g = inner ℂ (star g) (pJ f) := rfl

lemma pair2_continuous {X : Type*} [TopologicalSpace X] (f g : X → L2)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => p2 (f x) (g x)) := by
  simp only [pair2_apply]
  exact (continuous_star_lp.comp hg).inner (pJ.continuous.comp hf)

def sP : SF →ₗ[ℂ] SF →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f g => p2 (sL 2 f) (sL 2 g))
    (fun f₁ f₂ g => by simp) (fun c f g => by simp)
    (fun f g₁ g₂ => by simp) (fun c f g => by simp)

lemma simplePair_apply (f g : SF) :
    sP f g = p2 (sL 2 f) (sL 2 g) := rfl

lemma normAt_star_lp (r : ℝ) (f : L2) : nA r (star f : L2) = nA r f := by
  rw [normAt_congr (Lp.coeFn_star f) (Lp.aestronglyMeasurable f).star]
  simp only [← toReal_eLpNorm (Lp.aestronglyMeasurable f),
    ← toReal_eLpNorm (Lp.aestronglyMeasurable f).star, eLpNorm_star]

lemma simplePair_endpoints {r s : ℝ} (hrs : r.HolderConjugate s) (h : 2 ≤ r)
    (C : ℝ)
    (hBound : ∀ a, lpNorm (rD (uP 0 a)) (ENNReal.ofReal r) haar ≤
      C * lpNorm (rD a) (ENNReal.ofReal r) haar) (f g : SF) :
    ‖sP f g‖ ≤ C * nA r f * nA s g ∧
    ‖sP f g‖ ≤ C * nA s f * nA r g := by
  let r' := ENNReal.ofReal r
  let : Fact (1 ≤ r') := ⟨by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have h2 : (2 : ℝ≥0∞) ≤ r' := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (p := 2) h
  have hBound' : ∀ a, ‖eL r' (uP 0 a)‖ ≤ C * ‖eL r' a‖ := by
    intro a
    simp only [evalLp_apply, norm_cont_toLp]
    exact hBound a
  have hProjection (u : L2) (v : Lp ℂ r' haar) (hv : iL h2 v = u) :
      MemLp (pJ u) r' haar ∧ nA r (pJ u) ≤ C * ‖v‖ := by
    rw [← hv, proj2_incl (by simp [r']) h2 ⟨C, hBound'⟩]
    rw [inclLp_coe]
    let w := eS r' pS v
    change MemLp (⇑w) r' haar ∧ nA r (⇑w) ≤ C * ‖v‖
    refine ⟨Lp.memLp w, ?_⟩
    rw [normAt_lp]
    exact LinearMap.norm_extendOfNorm_apply_le (dense_evalLp r' (by simp [r'])) C hBound' v
  have hF := hProjection (sL 2 f) (sL r' f) (inclLp_simple h2 f)
  have hG := hProjection (star (sL 2 g)) (star (sL r' g)) (by
    apply Lp.ext
    rw [inclLp_coe]
    exact (Lp.coeFn_star (sL r' g)).trans <|
      ((simpleLp_ae r' g).fun_comp star).trans <|
        ((Lp.coeFn_star (sL 2 g)).trans ((simpleLp_ae 2 g).fun_comp star)).symm)
  have hnorm (f : SF) : ‖sL r' f‖ = nA r f := by
    rw [← normAt_lp r]
    exact normAt_congr (simpleLp_ae r' f) f.aestronglyMeasurable
  have hSF {u : ℝ} (f : SF) : MemLp (sL 2 f) (ENNReal.ofReal u) haar :=
    (f.memLp_of_isFiniteMeasure _ haar).ae_eq (simpleLp_ae 2 f).symm
  simp only [simplePair_apply, pair2_apply]
  constructor
  · have hstar : MemLp (star (sL 2 g) : L2) (ENNReal.ofReal s) haar :=
      (hSF g).star.ae_eq (Lp.coeFn_star _).symm
    refine (holder_pair (pJ (sL 2 f)) (star (sL 2 g)) hrs hF.1 hstar).trans ?_
    rw [normAt_star_lp, normAt_congr (simpleLp_ae 2 g) g.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_right (hnorm f ▸ hF.2) lpNorm_nonneg
  · rw [← proj2_selfAdjoint]
    refine (holder_pair (sL 2 f) (pJ (star (sL 2 g))) hrs.symm (hSF f) hG.1).trans ?_
    rw [normAt_congr (simpleLp_ae 2 f) f.aestronglyMeasurable]
    have hG' : nA r (pJ (star (sL 2 g))) ≤ C * nA r g := by
      simpa only [norm_star_lp, hnorm] using hG.2
    calc
      _ ≤ nA s f * (C * nA r g) := mul_le_mul_of_nonneg_left hG' lpNorm_nonneg
      _ = _ := by ring

/- For interpolation, keep the phase of each simple-function value fixed and deform its modulus
   by a complex power. The two boundary exponents give unit norms after normalization. -/
def dF (c z : ℂ) : ℂ := by
  classical
  exact if c = 0 then 0 else c / (‖c‖ : ℂ) * (‖c‖ : ℂ) ^ z

lemma deform_one (c : ℂ) : dF c 1 = c := by
  by_cases hc : c = 0 <;> simp [dF, hc]

lemma nD (c z : ℂ) (hz : 0 < z.re) :
    ‖dF c z‖ = ‖c‖ ^ z.re := by
  by_cases hc : c = 0
  · simp [dF, hc, Real.zero_rpow hz.ne']
  · rw [dF, if_neg hc, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr hc).ne', one_mul]
    exact Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hc) z

lemma deform_diff (c : ℂ) : Differentiable ℂ (dF c) := by
  by_cases hc : c = 0
  · have he : dF c = fun _ : ℂ => (0 : ℂ) := by
      funext z
      simp [dF, hc]
    rw [he]
    exact differentiable_const _
  · have hc' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hc).ne'
    have he : dF c = fun z => c / (‖c‖ : ℂ) * Complex.exp (Complex.log (‖c‖ : ℂ) * z) := by
      funext z
      rw [dF, if_neg hc, Complex.cpow_def_of_ne_zero hc']
    rw [he]
    fun_prop

def aF (u v : ℝ) (z : ℂ) : ℂ := (u : ℂ) + z * ((v-u : ℝ) : ℂ)

lemma affine_re (u v : ℝ) (z : ℂ) : (aF u v z).re = u + z.re * (v-u) := by
  simp [aF, Complex.mul_re]

lemma affine_real (u v t : ℝ) : aF u v (t : ℂ) = ((u + t*(v-u) : ℝ) : ℂ) := by
  simp only [aF, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]

def fY (f : SF) (u v : ℝ) (z : ℂ) : SF :=
  f.map fun c => dF c (aF u v z)

def fibre (f : SF) (c : ℂ) : SF :=
  (SimpleFunc.const Torus 1).restrict (f ⁻¹' {c})

lemma family_sum (f : SF) (u v : ℝ) (z : ℂ) :
    fY f u v z = ∑ c ∈ f.range, dF c (aF u v z) • fibre f c := by
  classical
  ext x
  change dF (f x) (aF u v z) = _
  rw [show (∑ c ∈ f.range, dF c (aF u v z) • fibre f c) x =
      ∑ c ∈ f.range, (dF c (aF u v z) • fibre f c) x by
    let ev : SF →+ ℂ :=
      { toFun := fun g => g x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_sum ev _ _]
  simp only [SimpleFunc.smul_apply, fibre, SimpleFunc.restrict_apply _ (f.measurableSet_preimage _),
    SimpleFunc.const_apply, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, smul_eq_mul]
  symm
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

lemma family_norm (f : SF) {P R u v : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hf : nA P f = 1) (z : ℂ) (hz : (aF u v z).re * R = P) :
    nA R (fY f u v z) = 1 := by
  have hpos : 0 < (aF u v z).re := by
    by_contra! h
    nlinarith
  have hmoment := moment_normAt hP f.aestronglyMeasurable
  rw [hf, Real.one_rpow] at hmoment
  rw [normAt_moment hR (fY f u v z).aestronglyMeasurable]
  simp only [fY, SimpleFunc.map_apply, nD _ _ hpos, ← Real.rpow_mul (norm_nonneg _),
    hz, ← hmoment, Real.one_rpow]

lemma family_at (f : SF) {u v t : ℝ} (h : u+t*(v-u) = 1) :
    fY f u v (t : ℂ) = f := by
  ext x
  simp [fY, affine_real, h, deform_one]

lemma affine_bounds {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (z : ℂ)
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    0 < (aF u v z).re ∧ (aF u v z).re ≤ max u v := by
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  rw [affine_re]
  have lo := le_min hu.le hv.le
  have hmin : 0 < min u v := lt_min hu hv
  have h1 := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr (min_le_left u v))
  have h2 := mul_nonneg hz.1 (sub_nonneg.mpr (min_le_right u v))
  have h3 := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr (le_max_left u v))
  have h4 := mul_nonneg hz.1 (sub_nonneg.mpr (le_max_right u v))
  constructor <;> linarith

lemma deform_bound (c : ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (z : ℂ)
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖dF c (aF u v z)‖ ≤ max 1 (‖c‖ ^ max u v) := by
  obtain ⟨hpos, hle⟩ := affine_bounds hu hv z hz
  rw [nD _ _ hpos]
  by_cases hc : ‖c‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg _) hc hpos.le).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hc) hle).trans (le_max_right _ _)

lemma iN
    (B : SF →ₗ[ℂ] SF →ₗ[ℂ] ℂ) {r s p q t C : ℝ}
    (hrs : r.HolderConjugate s) (hpq : p.HolderConjugate q)
    (ht : t ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hp : p/s + t*(p/r - p/s) = 1) (hq : q/r + t*(q/s - q/r) = 1)
    (h0 : ∀ f g : SF, ‖B f g‖ ≤ C * nA s f * nA r g)
    (h1 : ∀ f g : SF, ‖B f g‖ ≤ C * nA r f * nA s g)
    (f g : SF) (hf : nA p f = 1) (hg : nA q g = 1) : ‖B f g‖ ≤ C := by
  classical
  let F : ℂ → ℂ := fun z => B (fY f (p/s) (p/r) z) (fY g (q/r) (q/s) z)
  have hsum (z : ℂ) :
      F z = ∑ c ∈ f.range, ∑ d ∈ g.range,
        dF c (aF (p/s) (p/r) z) * dF d (aF (q/r) (q/s) z) *
          B (fibre f c) (fibre g d) := by
    simp only [F, family_sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hdiff : Differentiable ℂ F := by
    rw [funext hsum]
    apply Differentiable.fun_sum
    intro c _
    apply Differentiable.fun_sum
    intro d _
    have hc : Differentiable ℂ (fun z => dF c (aF (p/s) (p/r) z)) :=
      (deform_diff c).comp (by unfold aF; fun_prop)
    have hd : Differentiable ℂ (fun z => dF d (aF (q/r) (q/s) z)) :=
      (deform_diff d).comp (by unfold aF; fun_prop)
    fun_prop
  have hstrip : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ c ∈ f.range, ∑ d ∈ g.range,
      max 1 (‖c‖ ^ max (p/s) (p/r)) * max 1 (‖d‖ ^ max (q/r) (q/s)) *
        ‖B (fibre f c) (fibre g d)‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖F z‖ ≤ _
    rw [hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    simp only [norm_mul]
    gcongr
    · exact deform_bound c (div_pos hpq.pos hrs.symm.pos) (div_pos hpq.pos hrs.pos) z hz
    · exact deform_bound d (div_pos hpq.symm.pos hrs.pos) (div_pos hpq.symm.pos hrs.symm.pos) z hz
  have hzero (z : ℂ) (hz : z.re = 0) : ‖F z‖ ≤ C := by
    refine (h0 _ _).trans ?_
    change C * nA s (fY f (p/s) (p/r) z) * nA r (fY g (q/r) (q/s) z) ≤ C
    rw [family_norm f hpq.pos hrs.symm.pos hf _ (by rw [affine_re, hz, zero_mul, add_zero]; exact div_mul_cancel₀ _ hrs.symm.ne_zero),
      family_norm g hpq.symm.pos hrs.pos hg _ (by rw [affine_re, hz, zero_mul, add_zero]; exact div_mul_cancel₀ _ hrs.ne_zero), mul_one, mul_one]
  have hone (z : ℂ) (hz : z.re = 1) : ‖F z‖ ≤ C := by
    refine (h1 _ _).trans ?_
    change C * nA r (fY f (p/s) (p/r) z) * nA s (fY g (q/r) (q/s) z) ≤ C
    rw [family_norm f hpq.pos hrs.pos hf _ (by rw [affine_re, hz, one_mul, add_sub_cancel]; exact div_mul_cancel₀ _ hrs.ne_zero),
      family_norm g hpq.symm.pos hrs.symm.pos hg _ (by rw [affine_re, hz, one_mul, add_sub_cancel]; exact div_mul_cancel₀ _ hrs.symm.ne_zero),
      mul_one, mul_one]
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F
    (z := (t : ℂ)) (by exact ht) hdiff.diffContOnCl hstrip hzero hone
  simp only [Complex.ofReal_re] at h
  rw [← Real.rpow_add_of_nonneg hC (sub_nonneg.mpr ht.2) ht.1,
    sub_add_cancel, Real.rpow_one] at h
  simpa only [F, family_at f hp, family_at g hq] using h


lemma normAt_smul (r : ℝ) (c : ℂ) (f : SF) :
    nA r (c • f : SF) = ‖c‖ * nA r f := by
  simp only [nA, SimpleFunc.coe_smul, lpNorm_const_smul, coe_nnnorm]

lemma simpleLp_zero_of_normAt {r : ℝ} (hr : 0 < r) (f : SF)
    (hf : nA r f = 0) : sL 2 f = 0 := by
  apply Lp.ext
  have h := (lpNorm_eq_zero (f.memLp_of_isFiniteMeasure (ENNReal.ofReal r) haar)
    (by positivity)).mp hf
  exact (simpleLp_ae 2 f).trans (h.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := haar)).symm)

lemma iP {r s p q : ℝ}
    (hrs : r.HolderConjugate s) (hpq : p.HolderConjugate q) (hpr : p < r) (hqr : q < r) :
    ∃ t ∈ Icc (0 : ℝ) 1, p/s + t*(p/r-p/s) = 1 ∧ q/r + t*(q/s-q/r) = 1 := by
  have hrp : r⁻¹ < p⁻¹ := inv_lt_inv₀ hrs.pos hpq.pos |>.2 hpr
  have hrq : r⁻¹ < q⁻¹ := inv_lt_inv₀ hrs.pos hpq.symm.pos |>.2 hqr
  have hps : p⁻¹ < s⁻¹ := by linarith [hrs.inv_add_inv_eq_one, hpq.inv_add_inv_eq_one]
  let t := (s⁻¹ - p⁻¹) / (s⁻¹ - r⁻¹)
  have hden : 0 < s⁻¹ - r⁻¹ := by linarith
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
  refine ⟨t, ht, ?_⟩
  have he : t * (s⁻¹ - r⁻¹) = s⁻¹ - p⁻¹ := div_mul_cancel₀ _ hden.ne'
  have heP : (s⁻¹ + t * (r⁻¹ - s⁻¹)) = p⁻¹ := by linarith
  have heQ : (r⁻¹ + t * (s⁻¹ - r⁻¹)) = q⁻¹ := by
    linarith [hrs.inv_add_inv_eq_one, hpq.inv_add_inv_eq_one]
  constructor
  · calc
      p/s + t*(p/r-p/s) = p * (s⁻¹ + t*(r⁻¹-s⁻¹)) := by simp only [div_eq_mul_inv]; ring
      _ = 1 := by rw [heP, mul_inv_cancel₀ hpq.ne_zero]
  · calc
      q/r + t*(q/s-q/r) = q * (r⁻¹ + t*(s⁻¹-r⁻¹)) := by simp only [div_eq_mul_inv]; ring
      _ = 1 := by rw [heQ, mul_inv_cancel₀ hpq.symm.ne_zero]

lemma sI {r s p q : ℝ}
    (hrs : r.HolderConjugate s) (hpq : p.HolderConjugate q) (hr : 2 ≤ r) (hpr : p < r) (hqr : q < r)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ a, nA r (rD (uP 0 a)) ≤ C * nA r (rD a))
    (f g : SF) : ‖sP f g‖ ≤ C * nA p f * nA q g := by
  obtain ⟨t, ht, hP, hQ⟩ := iP hrs hpq hpr hqr
  have hf : 0 ≤ nA p f := lpNorm_nonneg
  have hg : 0 ≤ nA q g := lpNorm_nonneg
  obtain hf | hf := hf.eq_or_lt
  · simp [simplePair_apply, simpleLp_zero_of_normAt hpq.pos f hf.symm, hf.symm]
  obtain hg | hg := hg.eq_or_lt
  · simp [simplePair_apply, simpleLp_zero_of_normAt hpq.symm.pos g hg.symm, hg.symm]
  let a := nA p f
  let b := nA q g
  have hf' : nA p ((((a⁻¹ : ℝ) : ℂ)) • f : SF) = 1 := by
    rw [normAt_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hf.ne'
  have hg' : nA q ((((b⁻¹ : ℝ) : ℂ)) • g : SF) = 1 := by
    rw [normAt_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hg.ne'
  have h := iN sP hrs hpq ht hC hP hQ
    (fun f g => (simplePair_endpoints hrs hr C hBound f g).2)
    (fun f g => (simplePair_endpoints hrs hr C hBound f g).1) _ _ hf' hg'
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real] at h
  have ha : ‖a⁻¹‖ = a⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hf.le)
  have hb : ‖b⁻¹‖ = b⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hg.le)
  rw [ha, hb] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ a*b by dsimp [a, b]; positivity)
  calc
    ‖sP f g‖ = (a*b) * (b⁻¹ * (a⁻¹ * ‖sP f g‖)) := by
      field_simp [show a ≠ 0 from hf.ne', show b ≠ 0 from hg.ne']
    _ ≤ a*b*C := h'
    _ = C * nA p f * nA q g := by dsimp [a, b]; ring

lemma ofReal_one_le {r : ℝ} (hr : 1 ≤ r) : 1 ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hr

lemma pI {r s p q : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hrs : r.HolderConjugate s) (hpq : p.HolderConjugate q) (hr : 2 ≤ r)
    (hpr : p < r) (hqr : q < r) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ a, nA r (rD (uP 0 a)) ≤ C * nA r (rD a))
    (f g : Lp ℂ (ENNReal.ofReal r) haar) :
    ‖p2 (iL (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal r by exact_mod_cast ENNReal.ofReal_le_ofReal hr) f)
        (iL (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal r by exact_mod_cast ENNReal.ofReal_le_ofReal hr) g)‖
      ≤ C * nA p f * nA q g := by
  have hp : Fact (1 ≤ ENNReal.ofReal p) := ⟨ofReal_one_le hpq.lt.le⟩
  have hq : Fact (1 ≤ ENNReal.ofReal q) := ⟨ofReal_one_le hpq.symm.lt.le⟩
  have hpe := ENNReal.ofReal_le_ofReal hpr.le
  have hqe := ENNReal.ofReal_le_ofReal hqr.le
  have h2e : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  change ‖p2 (iL h2e f) (iL h2e g)‖ ≤ C * nA p f * nA q g
  rw [← inclLp_coe hpe f, ← inclLp_coe hqe g, normAt_lp, normAt_lp]
  refine (dense_simpleLp (ENNReal.ofReal r) (by simp)).induction_on₂ ?_ ?_ f g
  · apply isClosed_le
    · apply Continuous.norm
      exact pair2_continuous _ _ ((iL h2e).continuous.comp continuous_fst)
        ((iL h2e).continuous.comp continuous_snd)
    · fun_prop
  · intro F G
    rw [inclLp_simple, inclLp_simple, inclLp_simple, inclLp_simple, ← simplePair_apply,
      ← normAt_lp p, ← normAt_lp q,
      normAt_congr (simpleLp_ae _ F) F.aestronglyMeasurable,
      normAt_congr (simpleLp_ae _ G) G.aestronglyMeasurable]
    exact sI hrs hpq hr hpr hqr C hC hBound F G

/- This weight realizes equality in the dual norm test for a continuous polynomial. -/
def nW (p : ℝ) (c : ℂ) : ℂ :=
  conj c * (‖c‖ ^ (p-2) : ℝ)

lemma wN {p : ℝ} (hp : 1 < p) (c : ℂ) :
    ‖nW p c‖ = ‖c‖ ^ (p-1) := by
  by_cases hc : c = 0
  · simp [hc, nW, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [nW, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg c) _)]
    calc
      _ = ‖c‖ ^ (1:ℝ) * ‖c‖ ^ (p-2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (norm_pos_iff.mpr hc)]; congr 1; ring

lemma wP (p : ℝ) (hp : 0 < p) (c : ℂ) :
    c * nW p c = ((‖c‖ ^ p : ℝ) : ℂ) := by
  by_cases hc : c = 0
  · simp [hc, Real.zero_rpow hp.ne']
  · rw [nW, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, ← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hc)]
    ring_nf

lemma weight_mem (p : ℝ) (hp : 1 < p) (f : ContinuousMap Torus ℂ) (r : ℝ≥0∞) :
    MemLp (fun x => nW p (f x)) r haar := by
  apply MemLp.mono_exponent (q := ⊤) _ le_top
  have hm : Measurable (fun x => nW p (f x)) := by
    unfold nW
    fun_prop
  apply memLp_top_of_bound hm.aestronglyMeasurable (‖f‖ ^ (p-1))
  exact .of_forall fun x => by
    rw [wN hp]
    exact Real.rpow_le_rpow (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f x) (by linarith)

lemma pair2_integral (f g : L2) :
    p2 f g = ∫ x : Torus, (pJ f) x * g x ∂haar := by
  rw [pair2_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star g] with x hx
  rw [RCLike.inner_apply, hx]
  change _ * star (star (g x)) = _
  rw [star_star]

lemma upper_at_real (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : TG, nA p (rD (uP 0 a)) ≤ C * nA p (rD a) := by
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max 2 (max p q)) (by norm_num : 1 < (2 : ℝ))
  let r : ℝ := 2^(k+1)
  have hr0 : max 2 (max p q) < r := hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hr : 2 ≤ r := (le_max_left _ _).trans hr0.le
  have hpr : p < r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr0
  have hqr : q < r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr0
  let s := r.conjExponent
  have hrs : r.HolderConjugate s := Real.HolderConjugate.conjExponent (by linarith)
  obtain ⟨C, hC, hb⟩ := uY k
  refine ⟨C, hC, ?_⟩
  intro a
  let f := rD a
  let u := rD (uP 0 a)
  let w : Torus → ℂ := fun x => nW p (u x)
  let r' := ENNReal.ofReal r
  let : Fact (1 ≤ r') := ⟨ofReal_one_le (by linarith only [hr])⟩
  let fw : Lp ℂ r' haar := eL r' a
  let gw : Lp ℂ r' haar := (weight_mem p hp u r').toLp w
  have fa : (fw : Torus → ℂ) =ᵐ[haar] f := ContinuousMap.coeFn_toLp haar f
  have ga : (gw : Torus → ℂ) =ᵐ[haar] w := (weight_mem p hp u r').coeFn_toLp
  have h2e : (2 : ℝ≥0∞) ≤ r' := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  have hi := pI hrs hpq hr hpr hqr C (by linarith) hb fw gw
  change ‖p2 (iL h2e fw) (iL h2e gw)‖ ≤ C * nA p fw * nA q gw at hi
  rw [normAt_congr fa f.continuous.aestronglyMeasurable,
    normAt_congr ga (weight_mem p hp u r').1, pair2_integral, inclLp_eval, proj2_eval] at hi
  have hI : (∫ x : Torus, eL 2 (uP 0 a) x * iL h2e gw x ∂haar) =
      ((∫ x : Torus, ‖u x‖ ^ p ∂haar : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp haar u (p := 2) (𝕜 := ℂ), ga] with x hx hx'
    change ContinuousMap.toLp 2 haar ℂ u x = u x at hx
    rw [inclLp_coe]
    change ContinuousMap.toLp 2 haar ℂ u x * gw x = _
    rw [hx, hx']
    exact wP p hpq.pos (u x)
  rw [hI, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => by positivity),
    ← moment_normAt hpq.pos u.continuous.aestronglyMeasurable] at hi
  have hw : nA q w = nA p u ^ (p-1) := by
    rw [normAt_moment hpq.symm.pos (weight_mem p hp u r').1]
    have hh (x : Torus) : ‖w x‖ ^ q = ‖u x‖ ^ p := by
      change ‖nW p (u x)‖ ^ q = _
      rw [wN hp, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
    rw [show (∫ x : Torus, ‖w x‖ ^ q ∂haar) = ∫ x : Torus, ‖u x‖ ^ p ∂haar from
      integral_congr_ae (.of_forall hh)]
    rw [← moment_normAt hpq.pos u.continuous.aestronglyMeasurable,
      ← Real.rpow_mul lpNorm_nonneg, ← div_eq_mul_inv, hpq.div_conj_eq_sub_one]
  rw [hw] at hi
  change nA p u ≤ C * nA p f
  by_cases hu : nA p u = 0
  · rw [hu]
    exact mul_nonneg (by linarith) lpNorm_nonneg
  · have hpos : 0 < nA p u := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hu)
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos (p-1))
    calc
      nA p u * nA p u ^ (p-1) = nA p u ^ p := by
        calc
          _ = nA p u ^ (1:ℝ) * nA p u ^ (p-1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hpos, show (1:ℝ) + (p-1) = p by ring]
      _ ≤ _ := hi

end
end OMA.S_mo_390335

open OMA.S_mo_390335 in
theorem OMA.solution : type_of% @OMA.S_mo_390335.main := by
  intro p hp hpt
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp' : 1 < p.toReal := by
    exact ENNReal.toReal_lt_toReal (by simp) hpt.ne |>.2 hp
  obtain ⟨C, hC, h⟩ := upper_at_real p.toReal hp'
  have hKernel (a : TG) : ‖eL p (uP 0 a)‖ ≤ C * ‖eL p a‖ := by
    simp only [evalLp_apply, norm_cont_toLp]
    simpa only [nA, ENNReal.ofReal_toReal hpt.ne] using h a
  refine ⟨C, by linarith, ?_⟩
  intro m B hBpos hm hB h0
  have hbound := variation_bound p C (by linarith) hKernel m B hm hB h0
  have hi (a : TG) : sc (fun _ => 1) a = a := by ext; simp
  have horig (a : ℤ →₀ ℂ) : eL p (AddMonoidAlgebra.ofCoeff a) =
      ContinuousMap.toLp p haar ℂ (polynomial (fun _ => 1) a) := by
    rw [evalLp_apply, ← render_scale (fun _ => 1) (AddMonoidAlgebra.ofCoeff a), hi]
  have hmod (a : ℤ →₀ ℂ) : eL p (sc m (AddMonoidAlgebra.ofCoeff a)) =
      ContinuousMap.toLp p haar ℂ (polynomial m a) := by rw [evalLp_apply, render_scale]
  refine ⟨fun a => ?_, eS p m, ?_, fun a => ?_, ?_⟩
  · rw [← horig, ← hmod]
    exact hbound _
  · exact LinearMap.opNorm_extendOfNorm_le (dense_evalLp p hpt.ne)
      (mul_nonneg (by linarith) hBpos.le) hbound
  · rw [← horig, ← hmod]
    exact extendScale_eval p hpt.ne m ⟨_, hbound⟩ _
  · intro f n
    change co p n (eS p m f) = m n * co p n f
    refine (dense_evalLp p hpt.ne).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    rw [extendScale_eval p hpt.ne m ⟨_, hbound⟩, coefficient_apply, coefficient_apply,
      evalLp_coeff, evalLp_coeff, scale_coeff]

