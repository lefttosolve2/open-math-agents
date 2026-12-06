import OMAStatements.S_mo_143567

/-!
For each positive vector x we equalize dᵢ (Ax)ᵢ / xᵢ. This gives a positive
eigenvector for D A and an exact expression for its spectral radius. Conversely
Gelfand's formula gives a finite geometric sum providing a positive test vector
for every strict upper bound on the radius, including for reducible matrices.
Writing Ax = exp(v) turns the reciprocal ratios into concave exponential sums.
Lower semicontinuity on the compact simplex yields an actual minimizing D.
-/
noncomputable section

section
open Finset Matrix
open scoped BigOperators
namespace OMA.S_mo_143567
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

def mass (r:ι→ℝ) : ℝ := ∑ i,(r i)⁻¹
def allocation (b:ℝ) (r:ι→ℝ) (i:ι) : ℝ := (b/mass r)*(r i)⁻¹

lemma mass_pos {r:ι→ℝ} (hr:∀ i,0<r i) : 0 < mass r := by
  classical
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (hr i)) univ_nonempty

lemma allocation_simplex {r:ι→ℝ} (hr:∀ i,0<r i) {b:ℝ} (hb:0≤b) : simplex b (allocation b r) := by
  refine ⟨fun i => mul_nonneg (div_nonneg hb (mass_pos hr).le) (inv_pos.mpr (hr i)).le,?_⟩
  simp only [allocation,← Finset.mul_sum]
  change b/mass r*mass r=b
  exact div_mul_cancel₀ _ (mass_pos hr).ne'

lemma equalized {r:ι→ℝ} (hr:∀ i,0<r i) (b:ℝ) (i:ι) :
    allocation b r i*r i = b/mass r := by
  rw [allocation,mul_assoc,inv_mul_cancel₀ (hr i).ne',mul_one]

lemma best_bound {r d:ι→ℝ} {b t:ℝ} (hr:∀ i,0<r i) (hd:simplex b d)
    (hi:∀ i,d i*r i≤t) : b/mass r ≤ t := by
  apply (div_le_iff₀ (mass_pos hr)).mpr
  rw [←hd.2,mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←div_eq_mul_inv]
  exact (le_div_iff₀ (hr i)).mpr (hi i)

def ratios (A:Matrix ι ι ℝ) (x:ι→ℝ) (i:ι) : ℝ := (A *ᵥ x) i / x i
lemma ratios_pos {A:Matrix ι ι ℝ} (hn:∀ i j,0≤A i j) (hp:∀ i,0<A i i) {x:ι→ℝ}
    (hx:∀ i,0<x i) (i:ι) : 0<ratios A x i := by
  apply div_pos _ (hx i)
  exact (mul_pos (hp i) (hx i)).trans_le (Finset.single_le_sum
    (fun j _ => mul_nonneg (hn i j) (hx j).le) (mem_univ i))

lemma scaled_eigenvector {A:Matrix ι ι ℝ} {x:ι→ℝ} (hx:∀ i,0<x i)
    (hr:∀ i,0<ratios A x i) (b:ℝ) :
    (diagonal (allocation b (ratios A x)) * A) *ᵥ x = (b / mass (ratios A x)) • x := by
  ext i
  rw [←mulVec_mulVec, mulVec_diagonal]
  change allocation b (ratios A x) i * (A *ᵥ x) i = (b/mass (ratios A x))*x i
  rw [← equalized hr b i,mul_assoc,ratios,div_mul_cancel₀ _ (hx i).ne']

end OMA.S_mo_143567
end

section
open Finset Matrix
open scoped BigOperators
namespace OMA.S_mo_143567
variable {ι:Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

lemma eigen_bound {A:Matrix ι ι ℝ} (hn:∀ i j,0≤A i j) {x:ι→ℝ} (hx:∀ i,0<x i)
    {t:ℝ} (ht:∀ i,(A *ᵥ x) i ≤ t*x i) {z:ℂ} {v:ι→ℂ}
    (hv:v≠0) (he:(complexify A)*ᵥ v=z • v) : ‖z‖≤t := by
  classical
  let ratio := fun j => ‖v j‖/x j
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty ratio
  have hj (j:ι) : ratio j ≤ ratio i := hi ▸ Finset.le_sup' ratio (mem_univ j)
  have Mpos : 0 < ratio i := by
    by_contra! hm
    apply hv
    funext j; change v j=0
    have hz := (hj j).trans hm
    exact norm_le_zero_iff.mp (by simpa [ratio,div_le_iff₀ (hx j)] using hz)
  have vi : 0<‖v i‖ := (div_pos_iff_of_pos_right (hx i)).mp Mpos
  have hi' : ratio i*x i=‖v i‖ := div_mul_cancel₀ _ (hx i).ne'
  have bound (j:ι) : ‖v j‖ ≤ ratio i*x j := (div_le_iff₀ (hx j)).mp (hj j)
  have eq : z*v i = ∑ j, (A i j:ℂ)*v j := (congrFun he i).symm
  have H : ‖z‖*‖v i‖ ≤ t*‖v i‖ := calc
    _ = ‖∑ j, (A i j:ℂ)*v j‖ := by rw [←norm_mul,eq]
    _ ≤ ∑ j, ‖(A i j:ℂ)*v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, A i j*(ratio i*x j) := by
      apply Finset.sum_le_sum;intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn i j)]
      exact mul_le_mul_of_nonneg_left (bound j) (hn i j)
    _ = ratio i * (A *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl;intro j _;ring
    _ ≤ ratio i*(t*x i) := mul_le_mul_of_nonneg_left (ht i) Mpos.le
    _ = t*‖v i‖ := by rw [← hi'];ring
  exact (mul_le_mul_iff_of_pos_right vi).mp H

end OMA.S_mo_143567
end

section
open Finset Matrix Filter
open scoped BigOperators Matrix.Norms.Operator Topology
namespace OMA.S_mo_143567
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]


lemma radius_attained (A : Matrix ι ι ℝ) :
    ∃ (z : ℂ) (v : ι → ℂ), v ≠ 0 ∧ complexify A *ᵥ v = z • v ∧ ‖z‖ = rho A := by
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnnorm_eq_spectralRadius (complexify A)
  rw [← Matrix.spectrum_toLin'] at hz
  obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  refine ⟨z, v, hv.2, hv.apply_eq_smul, ?_⟩
  simpa [rho] using congrArg ENNReal.toReal he

lemma radius_le (A : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ A i j) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {t : ℝ} (ht : ∀ i, (A *ᵥ x) i ≤ t*x i) : rho A ≤ t := by
  obtain ⟨_, _, hv, he, hz⟩ := radius_attained A
  rw [← hz]
  exact eigen_bound hn hx ht hv he

lemma small_power (A : Matrix ι ι ℝ) {t : ℝ} (ht : rho A < t) :
    ∃ n : ℕ, 0 < n ∧ ‖(complexify A)^n‖ < t^n := by
  obtain ⟨z, _, hz⟩ := spectrum.exists_nnnorm_eq_spectralRadius (complexify A)
  have ht' : spectralRadius ℂ (complexify A) < ENNReal.ofReal t := by
    rw [← hz]
    apply (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).2
    simpa [rho, ← hz] using ht
  have lim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (complexify A)
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop (0:ℕ)).and (lim.eventually_lt_const ht')).exists
  have hroot : ‖(complexify A)^n‖ ^ (1 / (n:ℝ)) < t :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).1 h
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hroot hn'
  rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn'.ne', Real.rpow_one,
    Real.rpow_natCast] at hh
  exact ⟨n, hn, hh⟩

end OMA.S_mo_143567
end

section
open Finset Matrix
open scoped BigOperators Matrix.Norms.Operator
namespace OMA.S_mo_143567
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

lemma row_power_bound (A : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ A i j) (k : ℕ) (i : ι) :
    ((A^k) *ᵥ (1 : ι → ℝ)) i ≤ ‖(complexify A)^k‖ := by
  have cmap : complexify (A^k) = (complexify A)^k :=
    map_pow (Complex.ofRealHom.mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ) A k
  rw [← cmap, Matrix.linfty_opNorm_def]
  have rowle := Finset.le_sup (f := fun l : ι => ∑ j, ‖(complexify (A^k)) l j‖₊)
    (Finset.mem_univ i)
  have realle := (NNReal.coe_le_coe).mpr rowle
  simpa [complexify, Matrix.mulVec, dotProduct, Real.norm_of_nonneg (Matrix.pow_apply_nonneg hn k _ _)] using realle

lemma supervector (A : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ A i j) {t : ℝ} (ht : rho A < t) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (A *ᵥ x) i ≤ t * x i := by
  obtain ⟨n, hpos, hsmall⟩ := small_power A ht
  have tpos : 0 < t := ENNReal.toReal_nonneg.trans_lt ht
  let P : Matrix ι ι ℝ := t⁻¹ • A
  have Pn (i j) : 0 ≤ P i j := mul_nonneg (inv_nonneg.mpr tpos.le) (hn i j)
  let u : ℕ → ι → ℝ := fun k => P^k *ᵥ 1
  have uz : u 0 = 1 := by simp [u]
  have us (k) : P *ᵥ u k = u (k+1) := by simp [u, Matrix.mulVec_mulVec, pow_succ']
  have un (k) (i : ι) : 0 ≤ u k i := by
    change 0 ≤ ∑ j, (P^k) i j * 1
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Matrix.pow_apply_nonneg Pn k i j) zero_le_one
  have uend (i) : u n i ≤ 1 := by
    have bound := (row_power_bound A hn n i).trans_lt hsmall
    change ((t⁻¹ • A)^n *ᵥ (1 : ι → ℝ)) i ≤ 1
    rw [smul_pow, Matrix.smul_mulVec]
    change (t⁻¹)^n * _ ≤ 1
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos tpos n), mul_one]
    exact bound.le
  let x := ∑ k ∈ Finset.range n, u k
  have xi (i) : x i = ∑ k ∈ Finset.range n, u k i := by simp [x,Finset.sum_apply]
  refine ⟨x, fun i => ?_, fun i => ?_⟩
  · rw [xi]
    have h := Finset.single_le_sum (f := fun k => u k i) (fun k _ => un k i)
      (Finset.mem_range.mpr hpos)
    rw [uz] at h
    exact zero_lt_one.trans_le h
  · have shift := Finset.sum_range_succ' (fun k => u k i) n
    have last := Finset.sum_range_succ (fun k => u k i) n
    have hPx : (P *ᵥ x) i ≤ x i := by
      rw [xi]
      change (P *ᵥ ∑ k ∈ Finset.range n, u k) i ≤ _
      simp only [Matrix.mulVec_sum, Finset.sum_apply, us]
      rw [uz] at shift
      have := uend i
      change _ = _ + 1 at shift
      linarith
    change ((t⁻¹ • A) *ᵥ x) i ≤ _ at hPx
    rw [Matrix.smul_mulVec] at hPx
    exact (inv_mul_le_iff₀ tpos).mp hPx

end OMA.S_mo_143567
end

section
open Finset Matrix Filter
open scoped BigOperators Matrix.Norms.Operator Topology ENNReal
namespace OMA.S_mo_143567
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

lemma scaled_nonneg {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 ≤ d i) (i j : ι) :
    0 ≤ (diagonal d * A) i j := by
  simpa only [diagonal_mul] using mul_nonneg (hd i) (hA i j)

lemma real_eigen_le {A : Matrix ι ι ℝ} {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {s : ℝ} (hs : 0 ≤ s) (he : A *ᵥ x = s • x) : s ≤ rho A := by
  let v : ι → ℂ := fun i => (x i : ℂ)
  have hv : v ≠ 0 := by
    intro hv
    let i : ι := Classical.arbitrary ι
    have hi := congrFun hv i
    have : x i = 0 := by simpa [v] using hi
    exact (hx i).ne' this
  have eq : (complexify A) *ᵥ v = (s : ℂ) • v := by
    ext1 i
    have hi := congrArg Complex.ofReal (congrFun he i)
    simpa [complexify, v, Matrix.mulVec, dotProduct] using hi
  have eig : Module.End.HasEigenvector (complexify A).toLin' (s : ℂ) v :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr eq, hv⟩
  have mem := Module.End.hasEigenvalue_iff_mem_spectrum.mp (Module.End.hasEigenvalue_of_hasEigenvector eig)
  rw [Matrix.spectrum_toLin'] at mem
  have bound : (‖(s:ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (complexify A) :=
    le_iSup₂_of_le (s : ℂ) mem le_rfl
  obtain ⟨z, _, hz⟩ := spectrum.exists_nnnorm_eq_spectralRadius (complexify A)
  have h := ENNReal.toReal_mono (hz ▸ ENNReal.coe_ne_top) bound
  simpa [rho, Real.norm_of_nonneg hs] using h

lemma cost_of_allocation {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) {x : ι → ℝ} (hx : ∀ i, 0 < x i) {b : ℝ} (hb : 0 ≤ b) :
    rho (diagonal (allocation b (ratios A x)) * A) = b / mass (ratios A x) := by
  have hr := ratios_pos hA hdiag hx
  have he := scaled_eigenvector hx hr b
  have hd := allocation_simplex hr hb
  exact le_antisymm (radius_le _ (scaled_nonneg hA hd.1) hx (fun i => (congrFun he i).le))
    (real_eigen_le hx (div_nonneg hb (mass_pos hr).le) he)

lemma improve {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i)
    {d : ι → ℝ} {b t : ℝ} (hd : simplex b d) (ht : rho (diagonal d * A) < t) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ b / mass (ratios A x) ≤ t := by
  obtain ⟨x, hx, hu⟩ := supervector _ (scaled_nonneg hA hd.1) ht
  refine ⟨x, hx, best_bound (ratios_pos hA hdiag hx) hd (fun i => ?_)⟩
  rw [ratios, ← mul_div_assoc]
  apply (div_le_iff₀ (hx i)).mpr
  simpa [← mulVec_mulVec, mulVec_diagonal] using hu i

lemma cost_comparison {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {d e : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    {c : ℝ} (hc : 0 < c) (hle : ∀ i, c * d i ≤ e i) :
    c * rho (diagonal d * A) ≤ rho (diagonal e * A) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  obtain ⟨x, hx, hu⟩ := supervector _ (scaled_nonneg hA he) ht
  rw [mul_comm, ← le_div_iff₀ hc]
  apply radius_le _ (scaled_nonneg hA hd) hx
  intro i
  have hy : 0 ≤ (A *ᵥ x) i := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hx j).le
  have h := (mul_le_mul_of_nonneg_right (hle i) hy).trans (by simpa [← mulVec_mulVec, mulVec_diagonal] using hu i : e i * (A *ᵥ x) i ≤ t * x i)
  rw [← mulVec_mulVec, mulVec_diagonal]
  change d i * (A *ᵥ x) i ≤ t/c * x i
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linear_combination h

end OMA.S_mo_143567
end

section
open Finset Matrix Filter Set
open scoped BigOperators Topology
namespace OMA.S_mo_143567
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

lemma simplex_compact (b : ℝ) : IsCompact {d : ι → ℝ | simplex b d} := by
  have hclosed : IsClosed {d : ι → ℝ | simplex b d} := by
    change IsClosed ({d : ι → ℝ | ∀ i, 0 ≤ d i} ∩ {d : ι → ℝ | ∑ i, d i = b})
    apply IsClosed.inter
    · simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => b)).of_isClosed_subset hclosed
  intro d hd
  refine ⟨hd.1, fun i => ?_⟩
  exact hd.2 ▸ Finset.single_le_sum (fun j _ => hd.1 j) (mem_univ i)

lemma simplex_minimum {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {b : ℝ} (hb : 0 ≤ b) :
    ∃ d : ι → ℝ, simplex b d ∧ ∀ e, simplex b e → rho (Matrix.diagonal d * A) ≤ rho (Matrix.diagonal e * A) := by
  let S := {d : ι → ℝ | simplex b d}
  let f := fun d : ι → ℝ => rho (Matrix.diagonal d * A)
  have hs : S.Nonempty := ⟨_, allocation_simplex (r := fun _ => (1:ℝ)) (fun _ => zero_lt_one) hb⟩
  have hlsc : LowerSemicontinuousOn f S := by
    intro d hd t ht
    have hnon : ∀ e, 0 ≤ f e := fun _ => ENNReal.toReal_nonneg
    by_cases ht0 : t < 0
    · exact Filter.Eventually.of_forall fun e => ht0.trans_le (hnon e)
    have hf : 0 < f d := (le_of_not_gt ht0).trans_lt ht
    obtain ⟨c, hc1, hc2⟩ := exists_between ((div_lt_one hf).mpr ht)
    have hc : 0 < c := (div_nonneg (le_of_not_gt ht0) hf.le).trans_lt hc1
    have near (i : ι) : ∀ᶠ e in 𝓝[S] d, c*d i ≤ e i := by
      rcases (hd.1 i).eq_or_lt with hi | hi
      · filter_upwards [self_mem_nhdsWithin] with e he
        simpa [← hi] using he.1 i
      · have gap : c*d i < d i := by nlinarith
        have near_i : Tendsto (fun e : ι → ℝ => e i) (𝓝[S] d) (𝓝 (d i)) :=
          (continuous_apply i).continuousWithinAt
        exact (near_i.eventually_const_lt gap).mono fun _ h => h.le
    filter_upwards [self_mem_nhdsWithin, eventually_all.mpr near] with e he hle
    exact ((div_lt_iff₀ hf).mp hc1).trans_le (cost_comparison hA hd.1 he.1 hc hle)
  obtain ⟨d, hd, hmin⟩ := hlsc.exists_isMinOn hs (simplex_compact b)
  exact ⟨d, hd, fun e he => hmin he⟩

end OMA.S_mo_143567
end

section
open Finset Matrix Set
open scoped BigOperators
namespace OMA.S_mo_143567
variable {ι : Type*} [Fintype ι] [DecidableEq ι]


lemma weight_quotient (B : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    weight B v i = (B *ᵥ (fun j => Real.exp (v j))) i / Real.exp (v i) := by
  simp [weight, Matrix.mulVec, dotProduct, Finset.sum_div, Real.exp_sub, mul_div_assoc]

lemma weight_mix {B : Matrix ι ι ℝ} (hB : ∀ i j, i ≠ j → B i j ≤ 0)
    (v w : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (i : ι) :
    a * weight B v i + b * weight B w i ≤ weight B (a • v + b • w) i := by
  simp only [weight, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    simpa [← add_mul, hab]
  · have hj := convexOn_exp.2 (Set.mem_univ (v j - v i)) (Set.mem_univ (w j - w i)) ha hb hab
    simp only [smul_eq_mul] at hj
    have h := mul_le_mul_of_nonpos_left hj (hB i j hij)
    convert h using 1 <;> ring_nf

lemma convex_domain {B : Matrix ι ι ℝ} (hB : ∀ i j, i ≠ j → B i j ≤ 0) : Convex ℝ (domain B) := by
  intro v hv w hw a b ha hb hab i
  have hv' := hv i
  have hw' := hw i
  have hpos : 0 < a * weight B v i + b * weight B w i := by
    rcases ha.eq_or_lt with hz | hp
    · have hb1 : b = 1 := by linarith
      simpa [← hz, hb1] using hw'
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hv') (mul_nonneg hb hw'.le)
  exact hpos.trans_le (weight_mix hB v w ha hb hab i)

lemma concave_total {B : Matrix ι ι ℝ} (hB : ∀ i j, i ≠ j → B i j ≤ 0) :
    ConcaveOn ℝ (domain B) (total B) := by
  refine ⟨convex_domain hB, fun v _ w _ a b ha hb hab => ?_⟩
  simp only [total, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => weight_mix hB v w ha hb hab i

lemma total_le_trace {B : Matrix ι ι ℝ} (hB : ∀ i j, i ≠ j → B i j ≤ 0) (v : ι → ℝ) :
    total B v ≤ ∑ i, B i i := by
  apply Finset.sum_le_sum
  intro i _
  calc weight B v i ≤ ∑ j, if j = i then B i i else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : j = i
        · simp [h]
        · simpa [h] using mul_nonpos_of_nonpos_of_nonneg (hB i j (Ne.symm h)) (Real.exp_pos _).le
    _ = B i i := by simp

lemma diag_pos_of_inverse {A B : Matrix ι ι ℝ} (hAB : A*B=1) (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, i ≠ j → B i j ≤ 0) (i : ι) : 0 < A i i := by
  by_contra! h
  have hi : A i i = 0 := le_antisymm h (hA i i)
  have hp : (A*B) i i ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    by_cases e : j = i
    · simp [e, hi]
    · exact mul_nonpos_of_nonneg_of_nonpos (hA i j) (hB j i e)
  have : (1 : ℝ) ≤ 0 := by simpa [hAB] using hp
  linarith

end OMA.S_mo_143567
end

section
open Finset Matrix
open scoped BigOperators
namespace OMA.S_mo_143567
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

lemma param_of_positive {A B : Matrix ι ι ℝ} (hBA : B*A=1)
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ∃ v ∈ domain B, ∀ i, weight B v i = (ratios A x i)⁻¹ := by
  let y := A *ᵥ x
  have hy (i : ι) : 0 < y i :=
    (div_pos_iff_of_pos_right (hx i)).mp (ratios_pos hA hdiag hx i)
  let v := fun i => Real.log (y i)
  have hev : (fun i => Real.exp (v i)) = y := funext fun i => Real.exp_log (hy i)
  have back : B *ᵥ y = x := by simp [y, mulVec_mulVec, hBA]
  have eq (i) : weight B v i = (ratios A x i)⁻¹ := by
    rw [weight_quotient, hev, back, ratios, inv_div, Real.exp_log (hy i)]
  exact ⟨v, fun i => (eq i).symm ▸ inv_pos.mpr (ratios_pos hA hdiag hx i), eq⟩

lemma positive_of_param {A B : Matrix ι ι ℝ} (hAB : A*B=1)
    {v : ι → ℝ} (hv : v ∈ domain B) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, weight B v i = (ratios A x i)⁻¹ := by
  let y := fun i => Real.exp (v i)
  let x := B *ᵥ y
  have hx (i) : 0 < x i := (div_pos_iff_of_pos_right (Real.exp_pos _)).mp
    ((weight_quotient B v i) ▸ hv i)
  have back : A *ᵥ x = y := by simp [x, mulVec_mulVec, hAB]
  exact ⟨x, hx, fun i => by rw [weight_quotient, ratios, back, inv_div]⟩

lemma total_eq_mass {A B : Matrix ι ι ℝ} {v x : ι → ℝ}
    (h : ∀ i, weight B v i = (ratios A x i)⁻¹) : total B v = mass (ratios A x) :=
  Finset.sum_congr rfl fun i _ => h i

lemma recover {A B : Matrix ι ι ℝ} (hAB : A*B=1) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) {v : ι → ℝ} (hv : v ∈ domain B) {b : ℝ} (hb : 0 ≤ b) :
    simplex b (scale B b v) ∧ rho (diagonal (scale B b v) * A) = b / total B v := by
  obtain ⟨x, hx, h⟩ := positive_of_param hAB hv
  have he : scale B b v = allocation b (ratios A x) := by
    funext i; simp [scale, allocation, h i, total_eq_mass h]
  rw [he, total_eq_mass h]
  exact ⟨allocation_simplex (ratios_pos hA hdiag hx) hb, cost_of_allocation hA hdiag hx hb⟩

lemma approximate {A B : Matrix ι ι ℝ} (hBA : B*A=1) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) {d : ι → ℝ} {b t : ℝ} (hd : simplex b d)
    (ht : rho (diagonal d * A) < t) : ∃ v ∈ domain B, b / total B v ≤ t := by
  obtain ⟨x, hx, h⟩ := improve hA hdiag hd ht
  obtain ⟨v, hv, eq⟩ := param_of_positive hBA hA hdiag hx
  exact ⟨v, hv, (total_eq_mass eq).symm ▸ h⟩

end OMA.S_mo_143567
end

section
open Finset Matrix
open scoped BigOperators
namespace OMA.S_mo_143567
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

theorem complete (A B : Matrix ι ι ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hA : ∀ i j, 0 ≤ A i j) (hAB : A * B = 1) (hBA : B * A = 1)
    (hB : ∀ i j, i ≠ j → B i j ≤ 0) :
    Convex ℝ (domain B) ∧ ConcaveOn ℝ (domain B) (total B) ∧
    (domain B).Nonempty ∧ BddAbove (total B '' domain B) ∧
    (∀ v ∈ domain B, simplex b (scale B b v) ∧
      rho (diagonal (scale B b v) * A) = b / total B v) ∧
    ∃ d : ι → ℝ, simplex b d ∧
      (∀ e, simplex b e → rho (diagonal d * A) ≤ rho (diagonal e * A)) ∧
      rho (diagonal d * A) = b / sSup (total B '' domain B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ v ∈ domain B,
        rho (diagonal (scale B b v) * A) < rho (diagonal d * A) + ε := by
  have hdg := diag_pos_of_inverse hAB hA hB
  obtain ⟨v₀, hv₀, _⟩ := param_of_positive hBA hA hdg (x := fun _ => 1) (fun _ => zero_lt_one)
  let S := total B '' domain B
  have bounded : BddAbove S := ⟨∑ i, B i i, fun _ ⟨v, _, eq⟩ => eq ▸ total_le_trace hB v⟩
  have pos {v} (hv : v ∈ domain B) : 0 < total B v :=
    Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have below {v} (hv : v ∈ domain B) : total B v ≤ sSup S :=
    le_csSup bounded ⟨v, hv, rfl⟩
  have hL := (pos hv₀).trans_le (below hv₀)
  have recov := fun v (hv : v ∈ domain B) => recover hAB hA hdg hv hb
  refine ⟨convex_domain hB, concave_total hB, ⟨v₀, hv₀⟩, bounded, recov, ?_⟩
  obtain ⟨d, hd, hm⟩ := simplex_minimum hA hb
  let m := rho (diagonal d * A)
  have upper : m ≤ b / sSup S := by
    by_cases hm0 : 0 < m
    · have hsup : sSup S ≤ b/m := by
        apply csSup_le (s := S) (show S.Nonempty from ⟨total B v₀, v₀, hv₀, rfl⟩)
        intro y hy
        obtain ⟨v, hv, rfl⟩ := hy
        have h := hm _ (recov v hv).1
        rw [(recov v hv).2] at h
        exact (le_div_iff₀ hm0).mpr (by simpa [mul_comm] using (le_div_iff₀ (pos hv)).mp h)
      exact (le_div_iff₀ hL).mpr (by simpa [mul_comm] using (le_div_iff₀ hm0).mp hsup)
    · exact (le_of_not_gt hm0).trans (div_nonneg hb hL.le)
  have lower : b/sSup S ≤ m := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    obtain ⟨v, hv, h⟩ := approximate hBA hA hdg hd ht
    exact (div_le_div_of_nonneg_left hb (pos hv) (below hv)).trans h
  refine ⟨d, hd, hm, le_antisymm upper lower, fun ε hε => ?_⟩
  obtain ⟨v, hv, h⟩ := approximate hBA hA hdg hd (show m < m+ε/2 by linarith)
  exact ⟨v, hv, (recov v hv).2 ▸ h.trans_lt (by change m + ε/2 < m + ε; linarith)⟩

end OMA.S_mo_143567
end

theorem OMA.solution : type_of% @OMA.S_mo_143567.main :=
  fun n => @OMA.S_mo_143567.complete (Fin (n+1)) _ _ _
