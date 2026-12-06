import OMAStatements.S_mo_385777
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

open OMA.S_mo_385777

open scoped InnerProductSpace

namespace Ridge

/-- A lower bound from the first two moments of the data Gram form. -/
theorem deterministic {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (X : E →L[ℝ] F) (v beta : E) (lam : ℝ) (hlam : 0 ≤ lam)
    (hbeta : X.adjoint (X beta) + lam • beta = v) :
    (‖v‖ ^ 2) ^ 3 ≤ ‖beta‖ ^ 2 * (‖X v‖ ^ 2 + lam * ‖v‖ ^ 2) ^ 2 := by
  let A (x : E) : WithLp 2 (F × E) :=
    WithLp.toLp 2 (X x, Real.sqrt lam • x)
  have hA (x y : E) : ⟪A x, A y⟫_ℝ = ⟪X x, X y⟫_ℝ + lam * ⟪x, y⟫_ℝ := by
    have hsqrt : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
    simp [A, inner_smul_left, inner_smul_right, ← mul_assoc, hsqrt]
  have hAx (y : E) : ⟪A beta, A y⟫_ℝ = ⟪v, y⟫_ℝ := by
    rw [hA, ← hbeta, inner_add_left, X.adjoint_inner_left, inner_smul_left]
    simp
  have huv : ⟪v, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq _
  have huv' : ⟪beta, beta⟫_ℝ = ‖beta‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hXv : ⟪X v, X v⟫_ℝ = ‖X v‖ ^ 2 := real_inner_self_eq_norm_sq _
  let u : ℝ := ‖v‖ ^ 2
  let b : ℝ := ‖beta‖ ^ 2
  let q : ℝ := ‖X v‖ ^ 2 + lam * u
  let e : ℝ := ⟪v, beta⟫_ℝ
  have hu : 0 ≤ u := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hq : 0 ≤ q := add_nonneg (sq_nonneg _) (mul_nonneg hlam hu)
  have husq : u ^ 2 ≤ e * q := by
    have hc := real_inner_mul_inner_self_le (A beta) (A v)
    rw [hAx v, hAx beta, hA v v, huv, hXv] at hc
    exact (pow_two u).trans_le hc
  have hesq : e ^ 2 ≤ u * b := by
    simpa only [pow_two, e, u, b, huv, huv'] using real_inner_mul_inner_self_le v beta
  change u ^ 3 ≤ b * q ^ 2
  rcases hu.eq_or_lt with hzero | hpos
  · rw [← hzero]
    simpa using mul_nonneg hb (sq_nonneg q)
  · have hsq := pow_le_pow_left₀ (sq_nonneg u) husq 2
    have hprod := mul_le_mul_of_nonneg_right hesq (sq_nonneg q)
    apply le_of_mul_le_mul_of_pos_left _ hpos
    calc
      u * u ^ 3 = (u ^ 2) ^ 2 := by ring
      _ ≤ (e * q) ^ 2 := hsq
      _ = e ^ 2 * q ^ 2 := by ring
      _ ≤ (u * b) * q ^ 2 := hprod
      _ = u * (b * q ^ 2) := by ring

end Ridge

open MeasureTheory ProbabilityTheory

namespace Ridge

theorem ridgeTail {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → E →L[ℝ] F) (L a bound : ℝ) (hL : 0 < L) (ha : 0 < a)
    (hbound : 0 ≤ bound) (v : Ω → E)
    (hLv : MemLp (fun ω => ‖v ω‖ ^ 2) 2 μ)
    (hav : (∫ ω, ‖v ω‖ ^ 2 ∂μ) = a)
    (hLq : Integrable (fun ω => ‖X ω (v ω)‖ ^ 2 + bound * ‖v ω‖ ^ 2) μ) :
    μ {ω | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ bound ∧ ∃ beta : E,
      (X ω).adjoint (X ω beta) + lam • beta = v ω ∧ ‖beta‖ ^ 2 < a / (8 * L ^ 2)} ≤
      ENNReal.ofReal (variance (fun ω => ‖v ω‖ ^ 2) μ / (a / 2) ^ 2) +
      ENNReal.ofReal ((∫ ω, (‖X ω (v ω)‖ ^ 2 + bound * ‖v ω‖ ^ 2) ∂μ) / (L * a)) := by
  let s (ω : Ω) := ‖v ω‖ ^ 2
  let q (ω : Ω) := ‖X ω (v ω)‖ ^ 2 + bound * s ω
  let badS := {ω : Ω | a / 2 ≤ |s ω - a|}
  let badQ := {ω : Ω | L * a ≤ q ω}
  have hLa : 0 < L * a := mul_pos hL ha
  have hs : μ badS ≤ ENNReal.ofReal (variance s μ / (a / 2) ^ 2) := by
    have hc := meas_ge_le_variance_div_sq hLv (show 0 < a / 2 by positivity)
    rwa [hav] at hc
  have hq : μ badQ ≤ ENNReal.ofReal ((∫ ω, q ω ∂μ) / (L * a)) := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (μ := μ) (f := q) (ae_of_all _ fun _ => by dsimp [q, s]; positivity) hLq (L * a)
    have hd : μ.real badQ ≤ (∫ ω, q ω ∂μ) / (L * a) :=
      (le_div_iff₀ hLa).2 (by simpa only [mul_comm, badQ] using hm)
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ badQ)] using
      (ENNReal.ofReal_le_ofReal hd)
  refine le_trans (measure_mono ?_) ((measure_union_le badS badQ).trans (add_le_add hs hq))
  rintro ω ⟨lam, hlam, hl, beta, hbeta, hsmall⟩
  by_contra hbad
  have hnS : ω ∉ badS := fun h => hbad (Or.inl h)
  have hnQ : ω ∉ badQ := fun h => hbad (Or.inr h)
  have hS : a / 2 ≤ s ω := by
    have hd : |s ω - a| < a / 2 := lt_of_not_ge hnS
    linarith only [(abs_lt.mp hd).1]
  have hQ : q ω ≤ L * a := (lt_of_not_ge hnQ).le
  have hqs : ‖X ω (v ω)‖ ^ 2 + lam * s ω ≤ L * a := by
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) _) hQ
  have hq0 : 0 ≤ ‖X ω (v ω)‖ ^ 2 + lam * s ω :=
    add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))
  have hA : (a / 2) ^ 3 ≤ ‖beta‖ ^ 2 * (L * a) ^ 2 :=
    calc
      (a / 2) ^ 3 ≤ (s ω) ^ 3 := pow_le_pow_left₀ (by positivity) hS _
      _ ≤ ‖beta‖ ^ 2 * (‖X ω (v ω)‖ ^ 2 + lam * s ω) ^ 2 :=
        deterministic (X ω) (v ω) beta lam hlam hbeta
      _ ≤ ‖beta‖ ^ 2 * (L * a) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqs _) (sq_nonneg _)
  have heq : (a / 2) ^ 3 = (a / (8 * L ^ 2)) * (L * a) ^ 2 := by
    field_simp [hL.ne']
    <;> ring
  rw [heq] at hA
  exact (not_lt_of_ge (le_of_mul_le_mul_of_pos_right hA (sq_pos_of_pos hLa))) hsmall

end Ridge

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Ridge

theorem integral_finsetSum_mul_finsetSum {Ω ι κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (t : Finset κ) (f : ι → Ω → ℝ) (g : κ → Ω → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) (hg : ∀ j ∈ t, MemLp (g j) 2 μ) :
    (∫ ω, (∑ i ∈ s, f i ω) * (∑ j ∈ t, g j ω) ∂μ) =
      ∑ i ∈ s, ∑ j ∈ t, ∫ ω, f i ω * g j ω ∂μ := by
  have hmul (i : ι) (hi : i ∈ s) (j : κ) (hj : j ∈ t) :
      Integrable (fun ω => f i ω * g j ω) μ :=
    (hf i hi).integrable_mul (hg j hj)
  simp_rw [sum_mul, mul_sum]
  rw [integral_finsetSum s (fun i hi => integrable_finsetSum t (fun j hj => hmul i hi j hj))]
  apply sum_congr rfl
  intro i hi
  exact integral_finsetSum t (fun j hj => hmul i hi j hj)

theorem integral_finsetSum_sq {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ s, MemLp (g i) 2 μ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ ω, g i ω * g j ω ∂μ) = 0) :
    (∫ ω, (∑ i ∈ s, g i ω) ^ 2 ∂μ) = ∑ i ∈ s, ∫ ω, (g i ω) ^ 2 ∂μ := by
  simp_rw [pow_two]
  rw [integral_finsetSum_mul_finsetSum μ s s g g hg hg]
  apply sum_congr rfl
  intro i hi
  exact sum_eq_single_of_mem i hi (fun j hj hji => horth i hi j hj hji.symm)

theorem integral_eq_zero_of_odd_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
    (hodd : ∀ ω, f (e ω) = -f ω) :
    (∫ ω, f ω ∂μ) = 0 := by
  have h := he.integral_comp' (f := e) f
  simp_rw [hodd, integral_neg] at h
  linarith

end Ridge

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Ridge


theorem measurable_coord {d : ℕ} (i : Fin d) : Measurable (coord i) :=
  (measurable_pi_apply i).comp measurable_subtype_coe

private theorem sq_coord_le {d : ℕ} (x : UnitRow d) (i : Fin d) : coord i x ^ 2 ≤ 1 := by
  calc
    _ ≤ ∑ k : Fin d, x.val k ^ 2 :=
      single_le_sum (fun k _ => sq_nonneg (x.val k)) (mem_univ i)
    _ = 1 := x.property

theorem abs_coord_le {d : ℕ} (x : UnitRow d) (i : Fin d) : |coord i x| ≤ 1 := by
  have hh := sq_coord_le x i
  rw [abs_le]
  constructor <;> nlinarith


@[simp]
theorem coord_rowSigns {d : ℕ} (s : Fin d → Bool) (x : UnitRow d) (i : Fin d) :
    coord i (rowSigns s x) = if s i then -coord i x else coord i x := rfl


@[simp]
theorem coord_rowPerm {d : ℕ} (e : Equiv.Perm (Fin d)) (x : UnitRow d) (i : Fin d) :
    coord i (rowPerm e x) = coord (e i) x := rfl


theorem coord_product_memLp {d : ℕ} (ν : Measure (UnitRow d)) [IsFiniteMeasure ν]
    (a b : Fin d) (p : ENNReal) : MemLp (fun x => coord a x * coord b x) p ν :=
  MemLp.of_bound ((measurable_coord a).mul (measurable_coord b)).aestronglyMeasurable 1 <|
    ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (abs_coord_le x a) (abs_nonneg _) (abs_coord_le x b)

theorem sphericalSecondMoment {d : ℕ} (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν]
    (hν : SphericalSymmetry ν) (a b : Fin d) :
    (∫ x, coord a x * coord b x ∂ν) = if a = b then 1 / (d : ℝ) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    have hsame (j : Fin d) :
        (∫ x, coord j x ^ 2 ∂ν) = ∫ x, coord a x ^ 2 ∂ν := by
      simpa [Equiv.swap_apply_left] using
        (hν.2 (Equiv.swap a j)).integral_comp' (fun x => coord a x ^ 2)
    have hLp (j : Fin d) : Integrable (fun x => coord j x ^ 2) ν := by
      simpa only [pow_two] using (coord_product_memLp ν j j 2).integrable (by norm_num)
    have htotal : (∑ j : Fin d, ∫ x, coord j x ^ 2 ∂ν) = 1 := by
      rw [← integral_finsetSum _ (fun j _ => hLp j)]
      have h : (fun x : UnitRow d => ∑ j, coord j x ^ 2) = fun _ => (1 : ℝ) :=
        funext fun x => x.property
      rw [h]
      simp
    simp_rw [hsame] at htotal
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)
    simp only [if_true, ← pow_two]
    apply (eq_div_iff hd).2
    simpa [mul_comm] using htotal
  · rw [if_neg hab]
    let s (i : Fin d) : Bool := decide (i = a)
    apply integral_eq_zero_of_odd_measurePreserving ν _ (rowSigns s) (hν.1 s)
    intro x
    simp [s, Ne.symm hab]

end Ridge

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Ridge


def designSigns {n d : ℕ} (s : Fin n → Bool) : Design n d ≃ᵐ Design n d :=
  MeasurableEquiv.piCongrRight fun i =>
    if s i then rowSigns (fun _ : Fin d => true) else MeasurableEquiv.refl _

theorem designSigns_preserving {n d : ℕ} (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν]
    (hν : SphericalSymmetry ν) (s : Fin n → Bool) :
    MeasurePreserving (@designSigns n d s) (designLaw n ν) (designLaw n ν) := by
  apply measurePreserving_pi
  intro i
  cases h : s i
  · simpa [h] using MeasurePreserving.id ν
  · simpa [h] using hν.1 (fun _ => true)

noncomputable def gram {n d : ℕ} (i j : Fin n) (x : Design n d) : ℝ :=
  ∑ a : Fin d, coord a (x i) * coord a (x j)

@[simp] theorem gram_diag {n d : ℕ} (i : Fin n) (x : Design n d) : gram i i x = 1 := by
  simpa only [gram, coord, pow_two] using (x i).property

theorem gram_comm {n d : ℕ} (i j : Fin n) (x : Design n d) : gram i j x = gram j i x := by
  simp only [gram]
  apply sum_congr rfl
  intro a _
  ring

theorem gram_designSigns {n d : ℕ} (s : Fin n → Bool) (i j : Fin n) (x : Design n d) :
    gram i j (designSigns s x) =
      (if s i then (-1 : ℝ) else 1) * (if s j then (-1 : ℝ) else 1) * gram i j x := by
  unfold gram
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  have happ (r : Fin n) :
      designSigns s x r = (if s r then rowSigns (fun _ : Fin d => true) (x r) else x r) := by
    change ((if s r then rowSigns (fun _ : Fin d => true) else MeasurableEquiv.refl _) (x r)) = _
    cases h : s r <;> simp [h]
  rw [happ i, happ j]
  cases hi : s i <;> cases hj : s j <;> simp [hi, hj]

private theorem gram_memLp {n d : ℕ} (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν]
    (i j : Fin n) : MemLp (gram (d := d) i j) 2 (designLaw n ν) := by
  unfold gram
  apply memLp_finsetSum
  intro a _
  have hi : Measurable (fun x : Design n d => coord a (x i)) :=
    (measurable_coord a).comp (measurable_pi_apply i)
  have hj : Measurable (fun x : Design n d => coord a (x j)) :=
    (measurable_coord a).comp (measurable_pi_apply j)
  apply MemLp.of_bound (hi.mul hj).aestronglyMeasurable 1
  filter_upwards [] with x
  change ‖coord a (x i) * coord a (x j)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (abs_coord_le (x i) a) (abs_nonneg _) (abs_coord_le (x j) a)

theorem gramMean {n d : ℕ} (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν]
    (hν : SphericalSymmetry ν) (i j : Fin n) :
    (∫ x, gram i j x ∂designLaw n ν) = if i = j then 1 else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp
  · rw [if_neg hij]
    let s (r : Fin n) : Bool := decide (r = i)
    apply integral_eq_zero_of_odd_measurePreserving _ _ (designSigns s)
      (designSigns_preserving ν hν s)
    intro x
    rw [gram_designSigns]
    simp [s, Ne.symm hij]

private theorem gramSqMean {n d : ℕ} (hd : 0 < d)
    (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν]
    (hν : SphericalSymmetry ν) (i j : Fin n) (hij : i ≠ j) :
    (∫ x, gram i j x ^ 2 ∂designLaw n ν) = 1 / (d : ℝ) := by
  classical
  let μ := designLaw n ν
  let f (a : Fin d) (x : Design n d) := coord a (x i) * coord a (x j)
  have hf (a : Fin d) : MemLp (f a) 2 μ := by
    have hi : Measurable (fun x : Design n d => coord a (x i)) :=
      (measurable_coord a).comp (measurable_pi_apply i)
    have hj : Measurable (fun x : Design n d => coord a (x j)) :=
      (measurable_coord a).comp (measurable_pi_apply j)
    apply MemLp.of_bound (hi.mul hj).aestronglyMeasurable 1
    filter_upwards [] with x
    change ‖coord a (x i) * coord a (x j)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (abs_coord_le (x i) a) (abs_nonneg _) (abs_coord_le (x j) a)
  have hterm (a b : Fin d) :
      (∫ x, f a x * f b x ∂μ) = (if a = b then 1 / (d : ℝ) else 0) ^ 2 := by
    let h (z : UnitRow d) := coord a z * coord b z
    have hh : Measurable h := (measurable_coord a).mul (measurable_coord b)
    have hsame (r : Fin n) :
        (∫ x : Design n d, h (x r) ∂μ) = ∫ z, h z ∂ν := by
      have hm : MeasurePreserving (Function.eval r) μ ν :=
        measurePreserving_eval (fun _ : Fin n => ν) r
      rw [← hm.map_eq, integral_map (measurable_pi_apply r).aemeasurable hh.aestronglyMeasurable]
    have hind : iIndepFun (fun (r : Fin n) (x : Design n d) => h (x r)) μ :=
      iIndepFun_pi (fun _ => hh.aemeasurable)
    have heq : (fun x => f a x * f b x) = (fun x => h (x i) * h (x j)) := by
      funext x
      dsimp [f, h]
      ring
    rw [heq, (hind.indepFun hij).integral_fun_mul_eq_mul_integral
      (hh.comp (measurable_pi_apply i)).aestronglyMeasurable
      (hh.comp (measurable_pi_apply j)).aestronglyMeasurable,
      hsame i, hsame j]
    simp only [h, sphericalSecondMoment ν hν, pow_two]
  have hde : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  change (∫ x, (∑ a : Fin d, f a x) ^ 2 ∂μ) = _
  simp_rw [pow_two]
  rw [integral_finsetSum_mul_finsetSum μ univ univ f f (fun a _ => hf a) (fun a _ => hf a)]
  simp_rw [hterm]
  simp [ite_pow]
  field_simp [hde]

theorem gramSecond {n d : ℕ} (hd : 0 < d)
    (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν] (hν : SphericalSymmetry ν)
    (i j k l : Fin n) :
    (∫ x, gram i j x * gram k l x ∂designLaw n ν) =
      (if i = j ∧ k = l then 1 else 0) +
      (if i ≠ j ∧ i = k ∧ j = l then 1 / (d : ℝ) else 0) +
      (if i ≠ j ∧ i = l ∧ j = k then 1 / (d : ℝ) else 0) := by
  classical
  by_cases hij : i = j
  · subst j
    simpa using gramMean ν hν k l
  by_cases hkl : k = l
  · subst l
    simp [hij, gramMean ν hν, show ¬(i = k ∧ j = k) from fun h => hij (h.1.trans h.2.symm)]
  simp only [hij, hkl, and_self, if_false, zero_add]
  by_cases hdirect : i = k ∧ j = l
  · rcases hdirect with ⟨rfl, rfl⟩
    simpa [hij, ← pow_two] using gramSqMean hd ν hν i j hij
  by_cases hreverse : i = l ∧ j = k
  · rcases hreverse with ⟨hi, hj⟩
    subst l
    subst k
    have hflip (x : Design n d) : gram j i x = gram i j x := gram_comm j i x
    simpa [hij, Ne.symm hij, hflip, pow_two] using gramSqMean hd ν hν i j hij
  simp only [hdirect, hreverse, and_false, if_false, add_zero]
  have hchoose : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l) := by
    by_cases hik : i = k <;> by_cases hil : i = l <;> by_cases hjk : j = k <;>
      by_cases hjl : j = l <;> simp_all
  rcases hchoose with hi | hj
  · let s (r : Fin n) : Bool := decide (r = i)
    apply integral_eq_zero_of_odd_measurePreserving _ _ (designSigns s)
      (designSigns_preserving ν hν s)
    intro x
    simp [gram_designSigns, s, Ne.symm hij, Ne.symm hi.1, Ne.symm hi.2]
  · let s (r : Fin n) : Bool := decide (r = j)
    apply integral_eq_zero_of_odd_measurePreserving _ _ (designSigns s)
      (designSigns_preserving ν hν s)
    intro x
    simp [gram_designSigns, s, hij, Ne.symm hj.1, Ne.symm hj.2]

end Ridge

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Ridge

noncomputable def gramTotal {Ω : Type*} {n : ℕ} (g : Fin n → Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, g i j ω

noncomputable def gramRowSquares {Ω : Type*} {n : ℕ}
    (g : Fin n → Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, (∑ j, g i j ω) ^ 2

private theorem memLp_gramTotal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {g : Fin n → Fin n → Ω → ℝ}
    (hLp : ∀ i j, MemLp (g i j) 2 μ) : MemLp (gramTotal g) 2 μ :=
  memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ => hLp i j))

theorem gramMoments {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Fin n → Fin n → Ω → ℝ) (c : ℝ)
    (hLp : ∀ i j, MemLp (g i j) 2 μ)
    (hmean : ∀ i j, (∫ ω, g i j ω ∂μ) = if i = j then 1 else 0)
    (hsecond : ∀ i j k l, (∫ ω, g i j ω * g k l ω ∂μ) =
      (if i = j ∧ k = l then 1 else 0) +
      (if i ≠ j ∧ i = k ∧ j = l then c else 0) +
      (if i ≠ j ∧ i = l ∧ j = k then c else 0)) :
    MemLp (gramTotal g) 2 μ ∧ Integrable (gramRowSquares g) μ ∧
      (∫ ω, gramTotal g ω ∂μ) = n ∧
      variance (gramTotal g) μ = 2 * n * ((n : ℝ) - 1) * c ∧
      (∫ ω, gramRowSquares g ω ∂μ) = n + n * ((n : ℝ) - 1) * c := by
  classical
  have hrows (i : Fin n) : MemLp (fun ω => ∑ j, g i j ω) 2 μ :=
    memLp_finsetSum _ (fun j _ => hLp i j)
  have hsq (i : Fin n) : Integrable (fun ω => (∑ j, g i j ω) ^ 2) μ :=
    (hrows i).integrable_sq
  have htotal := memLp_gramTotal hLp
  have htotalMean : (∫ ω, gramTotal g ω ∂μ) = n := by
    unfold gramTotal
    rw [integral_finsetSum _ (fun i _ => (hrows i).integrable (by norm_num))]
    simp_rw [integral_finsetSum _ (fun j _ => (hLp _ j).integrable (by norm_num)), hmean]
    simp
  have hrowPair (i j k : Fin n) (hjk : j ≠ k) :
      (∫ ω, g i j ω * g i k ω ∂μ) = 0 := by
    rw [hsecond]
    by_cases hij : i = j
    · subst j
      simp [hjk]
    · simp [hij, Ne.symm hij, hjk]
  have hdiag (i j : Fin n) :
      (∫ ω, g i j ω ^ 2 ∂μ) = if i = j then 1 else c := by
    simp_rw [pow_two, hsecond]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  have hsumOff (i : Fin n) (x y : ℝ) :
      (∑ j : Fin n, if i = j then x else y) = x + ((n : ℝ) - 1) * y := by
    have hpoint (j : Fin n) : (if i = j then x else y) =
        y + if i = j then x - y else 0 := by split <;> ring
    simp_rw [hpoint, sum_add_distrib]
    simp
    ring
  have hrowMean : (∫ ω, gramRowSquares g ω ∂μ) = n + n * ((n : ℝ) - 1) * c := by
    unfold gramRowSquares
    rw [integral_finsetSum _ (fun i _ => hsq i)]
    calc
      _ = ∑ _i : Fin n, (1 + ((n : ℝ) - 1) * c) := by
        apply sum_congr rfl
        intro i _
        rw [integral_finsetSum_sq μ _ (g i) (fun j _ => hLp i j)
          (fun j _ k _ hjk => hrowPair i j k hjk)]
        simp_rw [hdiag]
        exact hsumOff i 1 c
      _ = _ := by simp; ring
  have hpairTotal (i j : Fin n) :
      (∑ k : Fin n, ∑ l : Fin n, ∫ ω, g i j ω * g k l ω ∂μ) =
        if i = j then (n : ℝ) else 2 * c := by
    simp_rw [hsecond, sum_add_distrib]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, ite_and]
      ring
  have htotalSq : (∫ ω, (gramTotal g ω) ^ 2 ∂μ) = (n : ℝ) ^ 2 + 2 * n * ((n : ℝ) - 1) * c := by
    calc
      _ = ∑ i : Fin n, ∑ k : Fin n, ∫ ω, (∑ j, g i j ω) * (∑ l, g k l ω) ∂μ := by
        simp only [gramTotal, pow_two]
        exact integral_finsetSum_mul_finsetSum μ univ univ
          (fun i ω => ∑ j, g i j ω) (fun i ω => ∑ j, g i j ω)
          (fun i _ => hrows i) (fun i _ => hrows i)
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          ∫ ω, g i j ω * g k l ω ∂μ := by
        apply sum_congr rfl
        intro i _
        calc
          _ = ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∫ ω, g i j ω * g k l ω ∂μ := by
            apply sum_congr rfl
            intro k _
            exact integral_finsetSum_mul_finsetSum μ univ univ (g i) (g k)
              (fun j _ => hLp i j) (fun l _ => hLp k l)
          _ = _ := sum_comm
      _ = _ := by
        simp_rw [hpairTotal, hsumOff]
        simp
        ring
  refine ⟨htotal, integrable_finsetSum _ (fun i _ => hsq i), htotalMean, ?_, hrowMean⟩
  rw [variance_eq_sub htotal, htotalMean]
  change (∫ ω, (gramTotal g ω) ^ 2 ∂μ) - (n : ℝ) ^ 2 = _
  rw [htotalSq]
  ring

end Ridge

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace Ridge


noncomputable def designMap {n d : ℕ} (x : Design n d) : Vec d →L[ℝ] Vec n :=
  (designMatrix x).toEuclideanLin.toContinuousLinearMap


private theorem matrix_ridge_normal {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    (Xᵀ * X + lam • 1) *ᵥ (Xᵀ *ᵥ ((X * Xᵀ + lam • 1)⁻¹ *ᵥ y)) = Xᵀ *ᵥ y := by
  let B := X * Xᵀ + lam • 1
  have hp : (X * Xᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose X
  have hu : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).1
      (Matrix.PosDef.posSemidef_add hp (Matrix.PosDef.one.smul hlam)).isUnit
  have hcomm : (Xᵀ * X + lam • 1) * Xᵀ = Xᵀ * B := by
    dsimp [B]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  change (Xᵀ * X + lam • 1) *ᵥ (Xᵀ *ᵥ (B⁻¹ *ᵥ y)) = Xᵀ *ᵥ y
  rw [Matrix.mulVec_mulVec, hcomm, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    B.mul_nonsing_inv hu, Matrix.mul_one]

private theorem designMap_mat {n d : ℕ} (x : Design n d) (z : Vec d) :
    designMap x z = WithLp.toLp 2 (designMatrix x *ᵥ WithLp.ofLp z) := by
  exact Matrix.toLpLin_apply 2 2 _ _

private theorem designMap_adjoint_mat {n d : ℕ} (x : Design n d) (z : Vec n) :
    (designMap x).adjoint z = WithLp.toLp 2 ((designMatrix x)ᵀ *ᵥ WithLp.ofLp z) := by
  unfold designMap
  rw [← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  exact Matrix.toLpLin_apply 2 2 _ _

private theorem designMatrix_signs {n d : ℕ} (s : Signs n) (x : Design n d)
    (i : Fin n) (a : Fin d) :
    designMatrix (designSigns s x) i a = signValue s i * designMatrix x i a := by
  have h :
      designSigns s x i = (if s i then rowSigns (fun _ : Fin d => true) (x i) else x i) := by
    change ((if s i then rowSigns (fun _ : Fin d => true) else MeasurableEquiv.refl _) (x i)) = _
    cases hs : s i <;> simp [hs]
  simp only [designMatrix, Matrix.of_apply, h, signValue]
  cases hs : s i <;> simp [hs]

private theorem signValue_sq {n : ℕ} (s : Signs n) (i : Fin n) :
    signValue s i * signValue s i = 1 := by
  unfold signValue
  split <;> norm_num

noncomputable def rhsOnes {n d : ℕ} (x : Design n d) : Vec d :=
  (designMap x).adjoint (WithLp.toLp 2 (fun _ => 1))

theorem ridge_normal_signed {n d : ℕ} (x : Design n d) (s : Signs n) (lam : ℝ)
    (hlam : 0 < lam) :
    let X := designMap (designSigns s x)
    let b := ridgeCoefficient x s lam
    X.adjoint (X b) + lam • b = rhsOnes (designSigns s x) := by
  let Y := designMatrix (designSigns s x)
  let X := designMatrix x
  have hgram : Yᵀ * Y = Xᵀ * X := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply sum_congr rfl
    intro i _
    simp only [Y, designMatrix_signs]
    calc
      _ = (signValue s i * signValue s i) * (X i a * X i b) := by dsimp [X]; ring
      _ = _ := by simp [signValue_sq]
  have hright : Yᵀ *ᵥ (fun _ => 1) = Xᵀ *ᵥ signValue s := by
    funext a
    unfold Matrix.mulVec dotProduct
    simp only [Matrix.transpose_apply, mul_one]
    apply sum_congr rfl
    intro i _
    simp [Y, X, designMatrix_signs, mul_comm]
  have hnormal := matrix_ridge_normal X (signValue s) lam hlam
  dsimp only
  simp only [rhsOnes, designMap_mat, designMap_adjoint_mat, WithLp.ofLp_toLp]
  change _ = WithLp.toLp 2 (Yᵀ *ᵥ (fun _ => 1))
  rw [hright]
  apply WithLp.ofLp_injective 2
  let b := Xᵀ *ᵥ ((X * Xᵀ + lam • 1)⁻¹ *ᵥ signValue s)
  change Yᵀ *ᵥ (Y *ᵥ b) + lam • b = Xᵀ *ᵥ signValue s
  rw [Matrix.mulVec_mulVec, hgram]
  simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hnormal

private theorem gram_matrix {n d : ℕ} (x : Design n d) (i j : Fin n) :
    (designMatrix x * (designMatrix x)ᵀ) i j = gram i j x := by
  simp [Matrix.mul_apply, designMatrix, gram]

private theorem design_rhs_apply {n d : ℕ} (x : Design n d) (i : Fin n) :
    designMap x (rhsOnes x) i = ∑ j, gram i j x := by
  simp only [rhsOnes, designMap_mat, designMap_adjoint_mat, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, PiLp.toLp_apply]
  simp [Matrix.mulVec, dotProduct, gram_matrix]

theorem norm_design_rhs {n d : ℕ} (x : Design n d) :
    ‖designMap x (rhsOnes x)‖ ^ 2 = gramRowSquares gram x := by
  simp [EuclideanSpace.real_norm_sq_eq, gramRowSquares, design_rhs_apply]

theorem norm_rhs {n d : ℕ} (x : Design n d) :
    ‖rhsOnes x‖ ^ 2 = gramTotal gram x := by
  let one : Vec n := WithLp.toLp 2 (fun _ => 1)
  calc
    _ = ⟪rhsOnes x, rhsOnes x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪designMap x (rhsOnes x), one⟫_ℝ := (designMap x).adjoint_inner_right _ _
    _ = _ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, one, gramTotal, design_rhs_apply]

end Ridge

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Ridge

def signedDesign {n d : ℕ} (p : Design n d × Signs n) : Design n d :=
  designSigns p.2 p.1

theorem signedDesign_preserving {n d : ℕ}
    (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν] (hν : SphericalSymmetry ν)
    (ρ : Measure (Signs n)) [IsProbabilityMeasure ρ] :
    MeasurePreserving (@signedDesign n d) ((designLaw n ν).prod ρ) (designLaw n ν) := by
  have hm : Measurable (@signedDesign n d) := by
    apply measurable_pi_lambda
    intro i
    have hrow : Measurable (fun p : Design n d × Signs n => p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hsign : Measurable (fun p : Design n d × Signs n => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have heq (p : Design n d × Signs n) :
        signedDesign p i =
          if p.2 i then rowSigns (fun _ : Fin d => true) (p.1 i) else p.1 i := by
      change ((if p.2 i then rowSigns (fun _ : Fin d => true) else MeasurableEquiv.refl _) (p.1 i)) = _
      cases p.2 i <;> simp
    simp_rw [heq]
    exact Measurable.ite (measurableSet_eq_fun hsign measurable_const)
      ((rowSigns (fun _ : Fin d => true)).measurable.comp hrow) hrow
  refine ⟨hm, ?_⟩
  ext t ht
  rw [Measure.map_apply hm ht, Measure.prod_apply_symm (hm ht)]
  change (∫⁻ s, designLaw n ν (designSigns s ⁻¹' t) ∂ρ) = _
  simp_rw [(designSigns_preserving ν hν _).measure_preimage_equiv]
  simp

theorem jointRidgeBound (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν] (hν : SphericalSymmetry ν)
    (ρ : Measure (Signs n)) [IsProbabilityMeasure ρ]
    (bound L : ℝ) (hbound : 0 ≤ bound) (hL : 0 < L) :
    ((designLaw n ν).prod ρ) {p : Design n d × Signs n |
      ∃ lam : ℝ, 0 < lam ∧ lam ≤ bound ∧ ‖ridgeCoefficient p.1 p.2 lam‖ ^ 2 < n / (8 * L ^ 2)} ≤
      ENNReal.ofReal (8 * ((n : ℝ) - 1) / ((d : ℝ) * n)) +
      ENNReal.ofReal ((1 + bound + ((n : ℝ) - 1) / d) / L) := by
  let μ := designLaw n ν
  obtain ⟨hLp, hInt, hMean, hVar, hRow⟩ :=
    gramMoments μ gram (1 / (d : ℝ)) (gram_memLp ν)
      (gramMean ν hν) (gramSecond hd ν hν)
  have hLp' : MemLp (fun x : Design n d => ‖rhsOnes x‖ ^ 2) 2 μ := by
    simpa only [norm_rhs] using hLp
  have hMean' : (∫ x : Design n d, ‖rhsOnes x‖ ^ 2 ∂μ) = (n : ℝ) := by
    simpa only [norm_rhs] using hMean
  have hscale : Integrable (fun x => bound * gramTotal gram x) μ :=
    (hLp.integrable (by norm_num)).const_mul bound
  have hInt' : Integrable (fun x : Design n d =>
      ‖designMap x (rhsOnes x)‖ ^ 2 + bound * ‖rhsOnes x‖ ^ 2) μ := by
    simp_rw [norm_design_rhs, norm_rhs]
    change Integrable (gramRowSquares gram + (fun x => bound * gramTotal gram x)) μ
    exact hInt.add hscale
  have hh := ridgeTail μ designMap L (n : ℝ) bound hL (by exact_mod_cast hn) hbound
    rhsOnes hLp' hMean' hInt'
  simp_rw [norm_design_rhs, norm_rhs] at hh
  rw [hVar, integral_add hInt hscale, integral_const_mul, hMean, hRow] at hh
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have he₁ :
      2 * (n : ℝ) * ((n : ℝ) - 1) * (1 / (d : ℝ)) / ((n : ℝ) / 2) ^ 2 =
        8 * ((n : ℝ) - 1) / ((d : ℝ) * n) := by
    field_simp [hn', hd']
    <;> ring
  have he₂ :
      ((n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * (1 / (d : ℝ)) + bound * n) / (L * n) =
        (1 + bound + ((n : ℝ) - 1) / d) / L := by
    field_simp [hn', hd', hL.ne']
    <;> ring
  rw [he₁, he₂] at hh
  let bad := {x : Design n d | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ bound ∧ ∃ beta : Vec d,
    (designMap x).adjoint (designMap x beta) + lam • beta = rhsOnes x ∧
      ‖beta‖ ^ 2 < n / (8 * L ^ 2)}
  refine le_trans (measure_mono (t := signedDesign ⁻¹' bad) ?_)
    (((signedDesign_preserving ν hν ρ).measure_preimage_le bad).trans hh)
  rintro p ⟨lam, hpos, hle, hsmall⟩
  exact ⟨lam, hpos.le, hle, ridgeCoefficient p.1 p.2 lam,
    ridge_normal_signed p.1 p.2 lam hpos, hsmall⟩

end Ridge

theorem OMA.solution : type_of% @OMA.S_mo_385777.main := by
  exact Ridge.jointRidgeBound
