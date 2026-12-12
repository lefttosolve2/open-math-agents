import OMAReductions.R_arxiv_2304_04329_R1_H2_R1

/-
Localized oscillatory potentials for the sum and difference equations.
The regular state and the desired error determine the compact set and bounds.
The final smallness parameter is chosen afterwards. This order keeps the
construction compatible with a separate scalar correction argument.
-/

section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped NNReal ENNReal RealInnerProductSpace
section
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
abbrev cylinder (Ω : Set (E (N+1))) (T : ℝ) : Measure (E (N+1) × ℝ) :=
  volume.restrict (spaceTime Ω T)
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def grad (f : E (N+1) → ℝ) (x : E (N+1)) (i : Fin (N+1)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
abbrev Field (N : ℕ) := E (N+1) × ℝ → ℝ
end CrossDiffusion.Parabolic.Compactness
end
end
section
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
abbrev ST (N : ℕ) := E (N+1) × ℝ
variable {U : ℕ → Field N} {u v : Field N}
end CrossDiffusion.Parabolic.Compactness
end
end
section
noncomputable section
namespace FluxIteration
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {f g : ℕ → X → ℝ} {u v : X → ℝ}
variable {N : ℕ} {Ω : Set (E (N+1))}
abbrev Z (n : ℕ) := E (n+1) × ℝ
abbrev cyl {n : ℕ} (Ω : Set (E (n+1))) : Measure (Z n) := volume.restrict (spaceTime Ω 1)
abbrev Vec (N : ℕ) := Z N → Fin (N+1) → ℝ
end FluxIteration
end
end
section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def pdist (z w : E (N+1) × ℝ) : ℝ :=
  dist z.1 w.1 + Real.sqrt |z.2 - w.2|
def ParabolicHolderOn (S : Set (E (N+1) × ℝ)) (u : E (N+1) × ℝ → ℝ) (β K : ℝ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, |u z - u w| ≤ K * pdist z w ^ β
end OMA.S_arxiv_2304_04329.Sobolev
end
end
section
noncomputable section
namespace FluxIteration
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {N : ℕ} {Ω : Set (E (N+1))}
def cost (μ : Measure X) (u v : X → ℝ) := ∫ x, ‖u x - v x‖ ∂μ
variable {a b : E (N+1) → ℝ}
end FluxIteration
end
noncomputable section
namespace FluxIteration
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
structure Profile (N : ℕ) where
  r : Z N → ℝ
  m : Z N → ℝ
  gr : Vec N
  gm : Vec N
  q : Z N → E (N+1)
def Profile.s (p : Profile N) (z : Z N) := p.r z + p.m z
def Profile.d (p : Profile N) (z : Z N) := p.r z - p.m z
def extraWeight (s : ℝ) := 1 + 1/s
def outside (x : ℝ) := min 1 (max 0 (20*|x-1/2|-1))
def amount (Ω : Set (E (N+1))) (p : Profile N) := ∫ z, ‖p.q z‖ ∂(cyl Ω)
def weighted (Ω : Set (E (N+1))) (p : Profile N) :=
  ∫ z, extraWeight (p.s z)*‖p.q z‖ ∂(cyl Ω)
def distant (Ω : Set (E (N+1))) (p : Profile N) :=
  ∫ z, outside (p.d z/p.s z)*extraWeight (p.s z)*‖p.q z‖ ∂(cyl Ω)
lemma outside_spec {x : ℝ} :
    0 ≤ outside x ∧ outside x ≤ 1 ∧
    (|x-1/2| ≤ 1/20 → outside x = 0) ∧
    (outside x < 1 → 1/3 < x ∧ x < 2/3) := by
  unfold outside
  refine ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _,?_,?_⟩
  · intro hx
    rw [max_eq_left (by linarith),min_eq_right zero_le_one]
  · intro hx
    have h : 20*|x-1/2|-1 < 1 :=
      lt_of_le_of_lt (le_max_right _ _) ((min_lt_iff.mp hx).resolve_left (lt_irrefl _))
    constructor <;> linarith [le_abs_self (x-1/2), neg_le_abs (x-1/2)]
lemma amount_nonneg (Ω : Set (E (N+1))) (p : Profile N) : 0 ≤ amount Ω p :=
  integral_nonneg fun _ => norm_nonneg _
structure Approx (Ω : Set (E (N+1))) (w : Profile N) : Prop where
  pos : ∀ p ∈ spaceTime Ω 1, 0 ≤ w.r p ∧ 0 ≤ w.m p
  gradR : AEMeasurable w.r (cyl Ω) ∧ ∀ i, Integrable (fun z => w.gr z i) (cyl Ω)
  gradM : AEMeasurable w.m (cyl Ω) ∧ ∀ i, Integrable (fun z => w.gm z i) (cyl Ω)
structure Valid (Ω : Set (E (N+1))) (p : Profile N) : Prop where
  approx : Approx Ω p
  int : Integrable p.q (cyl Ω)
  wgt : Integrable (fun z => extraWeight (p.s z)*‖p.q z‖) (cyl Ω)
end FluxIteration
end
end
section
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {f : ST N × ℝ → ℝ} {w : Field N}
def kSlope (f : ST N × ℝ → ℝ) (x : ST N × ℝ) := deriv (fun y => f (x.1,y)) x.2
def kGrad (f : ST N × ℝ → ℝ) (i : Fin (N+1)) (x : ST N × ℝ) :=
  partialX (fun q => f (q,x.2)) x.1 i
lemma kSlope_eq (hf : ContDiff ℝ 1 f) (x) :
    kSlope f x = fderiv ℝ f x (0,1) := by
  have hd := (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
  exact ((hf.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt x.2 hd).deriv
lemma kGrad_eq (hf : ContDiff ℝ 1 f) (i) (x) :
    kGrad f i x = fderiv ℝ f x ((EuclideanSpace.single i 1,0),0) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 x.1 (𝕜 := ℝ))
  unfold kGrad partialX
  rw [show (fun q => f (q,x.2)) = f ∘ (fun q => (id q,x.2)) from rfl,
    ((hf.differentiable one_ne_zero x).hasFDerivAt.comp x.1 hd).fderiv]
  rfl
end CrossDiffusion.Parabolic.Compactness
end
end
section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
variable {z : E (N+1) × ℝ} {I : Set ℝ} {u : E (N+1) × ℝ → ℝ}
  {g : E (N+1) × ℝ → Fin (N+1) → ℝ} {Λ R r d : ℝ}
theorem volume_real_prod (Ω : Set (E (N+1))) (I : Set ℝ) :
    volume.real (Ω ×ˢ I) = volume.real Ω * volume.real I := by
  change ((volume.prod volume) (Ω ×ˢ I)).toReal = (volume Ω).toReal * (volume I).toReal
  rw [Measure.prod_prod,ENNReal.toReal_mul]
end OMA.S_arxiv_2304_04329.Sobolev
end
end
end
section
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
abbrev LevelFlow (N : ℕ) := ST N × ℝ → Fin (N+1) → ℝ
variable {h : ST N × ℝ → ℝ} {s d S D : Field N} {K : ℝ}
  {V : LevelFlow N}
def axis (i : Fin (N+1)) : ST N := (EuclideanSpace.single i 1,0)
def dbase (f : ST N × ℝ → ℝ) (v : ST N) (x : ST N × ℝ) := fderiv ℝ f x (v,0)
def shiftProfile (Φ : LevelFlow N) (x : ST N × ℝ) :=
  x.2 + ∑ i, dbase (fun z => Φ z i) (axis i) x
def shiftVector (Φ : LevelFlow N) (x : ST N × ℝ) (i : Fin (N+1)) :=
  dbase (fun z => Φ z i) (0,1) x
variable {Φ : LevelFlow N}
lemma dbase_cont {f : ST N × ℝ → ℝ} (hc : ContDiff ℝ 2 f) (v : ST N) :
    ContDiff ℝ 1 (dbase f v) :=
  (hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply
    (contDiff_const (c := (v,0)))
lemma dbase_eq {f : ST N × ℝ → ℝ} (hc : ContDiff ℝ 1 f) (v p : ST N) (k : ℝ) :
    fderiv ℝ (fun q => f (q,k)) p v = dbase f v (p,k) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const k p (𝕜 := ℝ))
  rw [show (fun q => f (q,k)) = f ∘ (fun q => (id q,k)) from rfl,
    ((hc.differentiable one_ne_zero (p,k)).hasFDerivAt.comp p hd).fderiv]
  rfl
lemma shiftProfile_reg (hc : ∀ i, ContDiff ℝ 2 (fun x => Φ x i)) :
    ContDiff ℝ 1 (shiftProfile Φ) :=
  contDiff_snd.add (ContDiff.sum fun i _ => dbase_cont (hc i) (axis i))
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory
noncomputable section
namespace TravellingCell
def pressure (S D : ℝ) := S + (S^2-D^2)/4
def weight (S : ℝ) := 1+1/S
def response (s d c σ D p q : ℝ) : ℝ :=
  -c*(D-d) - (1-(s+σ)/2)*q - D*p/2
def basicPrim (s c V σ D : ℝ) := -c*V-(1-s/2)*D-D*σ/2
def secondPrim (s d σ D : ℝ) :=
  (1+s/2)*D*σ-D^3/6-d*pressure (s+σ) D
def coefficient (s : ℝ) := weight s + 2/s^2
theorem split_error (s d c σ D p q : ℝ) :
    response s d c σ D p q =
      σ*q + (-c*(D-d)-(1-s/2)*q-(q*σ+D*p)/2) := by unfold response; ring
theorem mixed_error (s d c σ D p q : ℝ)
    (h : (1+(s+σ)/2)*p-D*q/2 = -c*σ) :
    σ*response s d c σ D p q =
      -2*(σ*q)+q*σ^2/2 + ((1+s/2)*(q*σ+D*p)-(3*D^2*q)/6-d*(-c*σ)) := by
  unfold response
  linear_combination -D * h
theorem weight_step {s σ : ℝ} (hs : 0 < s) (hS : 0 < s+σ) (x : ℝ) :
    weight (s+σ) * x = weight s*x-σ*x/s^2+x*σ^2/(s^2*(s+σ)) := by
  unfold weight
  field_simp
  ring
end TravellingCell
end
open MeasureTheory Function
open scoped ContDiff NNReal Topology
noncomputable section
namespace TravellingCell
def cycleAvg (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, f t) / T
variable {T s d c Q : ℝ} {σ D f g F : ℝ → ℝ}
theorem cycleAvg_const (hT : T ≠ 0) (r : ℝ) :
    cycleAvg T (fun _ => r) = r := by
  simp [cycleAvg, smul_eq_mul, mul_comm T r, hT]
theorem cycleAvg_add (T : ℝ) (hf : Continuous f) (hg : Continuous g) :
    cycleAvg T (fun x => f x + g x) = cycleAvg T f + cycleAvg T g := by
  unfold cycleAvg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    add_div]
theorem cycleAvg_sub (T : ℝ) (hf : Continuous f) (hg : Continuous g) :
    cycleAvg T (fun x => f x - g x) = cycleAvg T f - cycleAvg T g := by
  unfold cycleAvg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    sub_div]
theorem cycleAvg_const_mul (T r : ℝ) (f : ℝ → ℝ) :
    cycleAvg T (fun x => r * f x) = r * cycleAvg T f := by
  unfold cycleAvg
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]
theorem cycleAvg_div (T r : ℝ) (f : ℝ → ℝ) :
    cycleAvg T (fun x => f x / r) = cycleAvg T f / r := by
  unfold cycleAvg
  rw [intervalIntegral.integral_div]
  ring
theorem cycleAvg_derivative (hf : Continuous f) (hF : F T = F 0)
    (hd : ∀ x, HasDerivAt F (f x) x) : cycleAvg T f = 0 := by
  unfold cycleAvg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hf.intervalIntegrable _ _), hF, sub_self, zero_div]
theorem cycleAvg_eq_of_difference (hf : Continuous f) (hg : Continuous g)
    (hF : F T = F 0) (hd : ∀ x, HasDerivAt F (f x - g x) x) :
    cycleAvg T f = cycleAvg T g := by
  apply sub_eq_zero.mp
  rw [← cycleAvg_sub T hf hg]
  exact cycleAvg_derivative (hf.sub hg) hF hd
structure PeriodicProfile (s d c T : ℝ) (σ D : ℝ → ℝ) : Prop where
  period_ne : T ≠ 0
  speed_ne : c ≠ 0
  osc_per : Periodic σ T
  dif_per : Periodic D T
  osc_reg : ContDiff ℝ 1 σ
  dif_reg : ContDiff ℝ 1 D
  dif_mean : cycleAvg T D = d
  ode : ∀ x, (1+(s+σ x)/2)*deriv σ x - D x*deriv D x/2 = -c*σ x
def profileError (s d c : ℝ) (σ D : ℝ → ℝ) (x : ℝ) :=
  response s d c (σ x) (D x) (deriv σ x) (deriv D x)
namespace PeriodicProfile
variable (p : PeriodicProfile s d c T σ D)
include p
theorem error_continuous : Continuous (profileError s d c σ D) := by
  have hσ := p.osc_reg.continuous
  have hD := p.dif_reg.continuous
  have hσ' := p.osc_reg.continuous_deriv le_rfl
  have hD' := p.dif_reg.continuous_deriv le_rfl
  unfold profileError response
  fun_prop
theorem pressure_eq (x : ℝ) :
    HasDerivAt (fun z => pressure (s+σ z) (D z)) (-c*σ x) x := by
  have hσ := ((p.osc_reg.differentiable one_ne_zero) x).hasDerivAt
  have hD := ((p.dif_reg.differentiable one_ne_zero) x).hasDerivAt
  have hS := hσ.const_add s
  unfold pressure
  rw [← p.ode x]
  convert! hS.add (((hS.pow 2).sub (hD.pow 2)).div_const 4) using 1
  ring
theorem osc_mean : cycleAvg T σ = 0 := by
  have h := cycleAvg_derivative (T := T) (continuous_const.mul p.osc_reg.continuous)
    (F := fun z => pressure (s+σ z) (D z)) (by rw [p.osc_per.eq, p.dif_per.eq]) p.pressure_eq
  change cycleAvg T (fun x => -c * σ x) = 0 at h
  rw [cycleAvg_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr p.speed_ne)
theorem first_identity :
    cycleAvg T (profileError s d c σ D) = cycleAvg T (fun x => σ x * deriv D x) := by
  let V (x : ℝ) := ∫ t in (0 : ℝ)..x, (D t - d)
  have hv : Continuous (fun t => D t - d) := p.dif_reg.continuous.sub continuous_const
  have hzero : V T = V 0 := by
    have h := cycleAvg_sub T p.dif_reg.continuous (continuous_const (y := d))
    rw [p.dif_mean, cycleAvg_const p.period_ne, sub_self] at h
    unfold cycleAvg at h
    unfold V
    rw [intervalIntegral.integral_same]
    exact (div_eq_zero_iff.mp h).resolve_right p.period_ne
  let F (x : ℝ) := basicPrim s c (V x) (σ x) (D x)
  have hf : F T = F 0 := by unfold F; rw [p.osc_per.eq, p.dif_per.eq, hzero]
  refine cycleAvg_eq_of_difference p.error_continuous
    (p.osc_reg.continuous.mul (p.dif_reg.continuous_deriv le_rfl)) hf ?_
  intro x
  have hσ := ((p.osc_reg.differentiable one_ne_zero) x).hasDerivAt
  have hD := ((p.dif_reg.differentiable one_ne_zero) x).hasDerivAt
  have hV : HasDerivAt V (D x-d) x :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  unfold F basicPrim profileError
  convert! ((hV.const_mul (-c)).sub (hD.const_mul (1-s/2))).sub
    ((hD.mul hσ).div_const 2) using 1
  rw [split_error]
  ring
theorem second_identity :
    cycleAvg T (fun x => σ x * profileError s d c σ D x) =
      -2 * cycleAvg T (profileError s d c σ D) +
       cycleAvg T (fun x => deriv D x * σ x ^ 2) / 2 := by
  have hσ := p.osc_reg.continuous
  have hD' := p.dif_reg.continuous_deriv le_rfl
  have hprod := hσ.mul hD'
  have hsq := hD'.mul (hσ.pow 2)
  have hl : Continuous (fun x => -2 * (σ x * deriv D x)) := (continuous_const (y := (-2 : ℝ))).mul hprod
  have hr : Continuous (fun x => deriv D x * σ x^2 / 2) := hsq.div_const 2
  rw [p.first_identity, ← cycleAvg_const_mul, ← cycleAvg_div, ← cycleAvg_add T hl hr]
  let F (x : ℝ) := secondPrim s d (σ x) (D x)
  have hf : F T = F 0 := by unfold F; rw [p.osc_per.eq, p.dif_per.eq]
  refine cycleAvg_eq_of_difference (hσ.mul p.error_continuous) (hl.add hr) hf ?_
  intro x
  have hsx := ((p.osc_reg.differentiable one_ne_zero) x).hasDerivAt
  have hDx := ((p.dif_reg.differentiable one_ne_zero) x).hasDerivAt
  unfold F secondPrim profileError
  convert! (((hDx.const_mul (1+s/2)).mul hsx).sub ((hDx.pow 3).div_const 6)).sub
    ((p.pressure_eq x).const_mul d) using 1
  rw [mixed_error _ _ _ _ _ _ _ (p.ode x)]
  ring
end PeriodicProfile
namespace PeriodicProfile
variable (p : PeriodicProfile s d c T σ D)
include p
theorem weighted_identity (hs : 0 < s) (hS : ∀ x, 0 < s+σ x)
    (hn : ∀ x, 0 ≤ Q + profileError s d c σ D x) :
    cycleAvg T (fun x => weight (s+σ x) * |Q + profileError s d c σ D x|) =
      weight s * Q + coefficient s * cycleAvg T (profileError s d c σ D) -
      cycleAvg T (fun x => deriv D x * σ x ^ 2) / (2*s^2) +
      cycleAvg T (fun x => (Q + profileError s d c σ D x) * σ x ^ 2 / (s ^ 2 * (s+σ x))) := by
  let e := profileError s d c σ D
  have he : Continuous e := p.error_continuous
  have hσ := p.osc_reg.continuous
  have hQ := (continuous_const (y := Q)).add he
  have h1 : Continuous (fun x => weight s * (Q+e x)) := (continuous_const (y := weight s)).mul hQ
  have h2 : Continuous (fun x => Q*σ x + σ x*e x) := ((continuous_const (y := Q)).mul hσ).add (hσ.mul he)
  have h3 := h2.div_const (s^2)
  have h4 : Continuous (fun x => (Q + e x) * σ x ^ 2 / (s ^ 2 * (s+σ x))) :=
    (hQ.mul (hσ.pow 2)).div (continuous_const.mul (continuous_const.add hσ))
      (fun x => (mul_pos (sq_pos_of_pos hs) (hS x)).ne')
  have eq : (fun x => weight (s+σ x) * |Q + e x|) =
      (fun x => weight s * (Q+e x) - (Q*σ x + σ x*e x)/s^2 +
         (Q+e x)*σ x^2 / (s^2*(s+σ x))) := by
    funext x
    rw [abs_of_nonneg (show 0 ≤ Q + e x from hn x), weight_step hs (hS x)]
    ring
  change cycleAvg T (fun x => weight (s+σ x) * |Q + e x|) = _
  have h13 : Continuous (fun x => weight s*(Q+e x) - (Q*σ x + σ x*e x)/s^2) := h1.sub h3
  have h21 : Continuous (fun x => Q * σ x) := continuous_const.mul hσ
  have h22 : Continuous (fun x => σ x * e x) := hσ.mul he
  rw [eq, cycleAvg_add T h13 h4, cycleAvg_sub T h1 h3,
    cycleAvg_const_mul, cycleAvg_add T continuous_const he, cycleAvg_const p.period_ne,
    cycleAvg_div, cycleAvg_add T h21 h22,
    cycleAvg_const_mul, p.osc_mean]
  unfold e
  rw [p.second_identity]
  unfold coefficient
  ring
end PeriodicProfile
section Linear
variable {a k B : ℝ} {u v : ℝ → ℝ}
def expPrimitive (k : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.exp (k*t) * f t
def linearInverse (a c T : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(c/a*x)) * (expPrimitive (c/a) f x +
    expPrimitive (c/a) f T / (Real.exp (c/a*T)-1)) / a
def linearSlope (a c T : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x - c * linearInverse a c T f x) / a
theorem expPrimitive_deriv (k x : ℝ) (hf : Continuous f) :
    HasDerivAt (expPrimitive k f) (Real.exp (k*x) * f x) x := by
  have h : Continuous (fun t => Real.exp (k*t) * f t) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
theorem expPrimitive_shift (k x : ℝ) (hf : Continuous f) (hp : Periodic f T) :
    expPrimitive k f (x+T) =
      expPrimitive k f T + Real.exp (k*T) * expPrimitive k f x := by
  let F (t : ℝ) := Real.exp (k*t) * f t
  have h : Continuous F := by unfold F; fun_prop
  have hshift : (fun t => F (t+T)) = (fun t => Real.exp (k*T) * F t) := by
    funext t
    unfold F
    rw [hp t, mul_add, Real.exp_add]
    ring
  have hi := intervalIntegral.integral_comp_add_right (a := 0) (b := x) F T
  rw [zero_add, hshift, intervalIntegral.integral_const_mul] at hi
  change (∫ t in (0 : ℝ)..x+T, F t) =
    (∫ t in (0 : ℝ)..T, F t) + Real.exp (k*T) * (∫ t in (0 : ℝ)..x, F t)
  rw [hi, intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]
theorem linearInverse_per (ha : a ≠ 0) (hc : c ≠ 0) (hT : T ≠ 0)
    (hf : Continuous f) (hp : Periodic f T) : Periodic (linearInverse a c T f) T := by
  have he : Real.exp (c/a*T) - 1 ≠ 0 :=
    sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero (div_ne_zero hc ha) hT))
  intro x
  unfold linearInverse
  rw [expPrimitive_shift _ _ hf hp, mul_add (c/a) x T, neg_add, Real.exp_add, Real.exp_neg (c/a*T)]
  have hne := Real.exp_ne_zero (c/a*T)
  generalize Real.exp (c/a*T) = r at he hne ⊢
  field_simp
  ring
theorem linearInverse_deriv (ha : a ≠ 0) (c T x : ℝ) (hf : Continuous f) :
    HasDerivAt (linearInverse a c T f) (linearSlope a c T f x) x := by
  have hg := (((hasDerivAt_id' x).const_mul (c/a)).neg).exp
  have hj := (expPrimitive_deriv (c/a) x hf).add_const
    (expPrimitive (c/a) f T / (Real.exp (c/a*T)-1))
  unfold linearSlope linearInverse
  convert! (hg.mul hj).div_const a using 1
  simp only [Pi.neg_apply, Real.exp_neg]
  field_simp
  ring
theorem linearSlope_continuous (ha : a ≠ 0) (c T : ℝ) (hf : Continuous f) :
    Continuous (linearSlope a c T f) := by
  have hu : Continuous (linearInverse a c T f) :=
    continuous_iff_continuousAt.mpr fun x => (linearInverse_deriv ha c T x hf).continuousAt
  exact (hf.sub (continuous_const.mul hu)).div_const a
theorem linearSlope_per (ha : a ≠ 0) (hc : c ≠ 0) (hT : T ≠ 0)
    (hf : Continuous f) (hp : Periodic f T) : Periodic (linearSlope a c T f) T := by
  intro x
  unfold linearSlope
  rw [hp x, linearInverse_per ha hc hT hf hp x]
end Linear
section Estimates
variable {a B : ℝ} {u v p q : ℝ → ℝ}
theorem periodic_deriv (hf : Periodic f T) : Periodic (deriv f) T := by
  intro x
  rw [← deriv_comp_add_const f T x, hf.funext]
theorem periodic_peak (hT : T ≠ 0) (hu : Continuous u) (hp : Periodic u T) :
    ∃ x, deriv u x = 0 ∧ ∀ t, |u t| ≤ |u x| := by
  have ht : Periodic (fun t => |u t|) T := hp.comp abs
  obtain ⟨m, ⟨x, rfl⟩, hm⟩ :=
    (ht.compact_of_continuous hT hu.abs).exists_isGreatest (Set.range_nonempty _)
  have hx : ∀ t, |u t| ≤ |u x| := fun t => hm (Set.mem_range_self t)
  refine ⟨x, ?_, hx⟩
  rcases le_total 0 (u x) with h | h
  · have hm' : IsLocalMax u x := Filter.Eventually.of_forall fun t =>
      (le_abs_self _).trans ((hx t).trans_eq (abs_of_nonneg h))
    exact hm'.deriv_eq_zero
  · have hm' : IsLocalMin u x := Filter.Eventually.of_forall fun t => by
      have hd := (neg_le_abs (u t)).trans ((hx t).trans_eq (abs_of_nonpos h))
      exact neg_le_neg_iff.mp hd
    exact hm'.deriv_eq_zero
theorem periodic_residual_bound (hT : T ≠ 0) (hp : Periodic u T)
    (hd : ∀ x, HasDerivAt u (p x) x)
    (hb : ∀ x, |a * p x + c * u x| ≤ B) (t : ℝ) : |c * u t| ≤ B := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x, hx, hmax⟩ := periodic_peak hT hu hp
  rw [(hd x).deriv] at hx
  have h := hb x
  rw [hx, mul_zero, zero_add, abs_mul] at h
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hmax t) (abs_nonneg c)).trans h
theorem slope_algebra (ha : a ≠ 0) (c T : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    a * linearSlope a c T f x + c * linearInverse a c T f x = f x := by
  unfold linearSlope
  field_simp
  ring
theorem linearInverse_bound (ha : a ≠ 0) (hc : c ≠ 0) (hT : T ≠ 0)
    (hf : Continuous f) (hp : Periodic f T) (hb : ∀ x, |f x| ≤ B) (t : ℝ) :
    |c * linearInverse a c T f t| ≤ B := by
  apply periodic_residual_bound (a := a) hT (linearInverse_per ha hc hT hf hp)
    (fun x => linearInverse_deriv ha c T x hf) _ t
  intro x
  rw [slope_algebra ha]
  exact hb x
theorem linearSlope_bound (ha : 0 < a) (hc : c ≠ 0) (hT : T ≠ 0)
    (hf : Continuous f) (hp : Periodic f T) (hb : ∀ x, |f x| ≤ B) (t : ℝ) :
    a * |linearSlope a c T f t| ≤ 2*B := by
  calc
    _ = |f t - c * linearInverse a c T f t| := by
      rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
      exact congrArg abs (eq_sub_of_add_eq (slope_algebra ha.ne' _ _ _ _))
    _ ≤ _ := (abs_sub _ _).trans (by
      rw [two_mul]
      exact add_le_add (hb t) (linearInverse_bound ha.ne' hc hT hf hp hb t))
theorem linearSlope_sub_bound (ha : 0 < a) (hc : c ≠ 0) (hT : T ≠ 0)
    (hf : Continuous f) (hp : Periodic f T) (hg : Continuous g) (hq : Periodic g T)
    (hb : ∀ x, |f x - g x| ≤ B) (t : ℝ) :
    a * |linearSlope a c T f t - linearSlope a c T g t| ≤ 2*B := by
  let U := linearInverse a c T f
  let V := linearInverse a c T g
  let P := linearSlope a c T f
  let R := linearSlope a c T g
  have hper : Periodic (fun x => U x - V x) T :=
    (linearInverse_per ha.ne' hc hT hf hp).sub (linearInverse_per ha.ne' hc hT hg hq)
  have hd : ∀ x, HasDerivAt (fun y => U y - V y) (P x - R x) x :=
    fun x => (linearInverse_deriv ha.ne' c T x hf).sub (linearInverse_deriv ha.ne' c T x hg)
  have halg : ∀ x, a * (P x - R x) + c * (U x - V x) = f x - g x := by
    intro x
    unfold P R U V
    linear_combination slope_algebra ha.ne' c T f x - slope_algebra ha.ne' c T g x
  have hu : |c * (U t - V t)| ≤ B :=
    periodic_residual_bound (a := a) hT hper hd (fun x => by rw [halg]; exact hb x) t
  calc
    _ = |f t - g t - c * (U t - V t)| := by
      rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
      exact congrArg abs (eq_sub_of_add_eq (halg t))
    _ ≤ _ := (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hb t) hu)
theorem linearSlope_deriv (ha : a ≠ 0) (c T : ℝ) (hf : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (linearSlope a c T f) ((deriv f x - c * linearSlope a c T f x) / a) x :=
  ((hf x).hasDerivAt.sub ((linearInverse_deriv ha c T x hf.continuous).const_mul c)).div_const a
theorem linearSlope_fast_bound (ha : a ≠ 0) (hc : c ≠ 0) (hT : T ≠ 0)
    (hf : Differentiable ℝ f) (hp : Periodic f T)
    (hb : ∀ x, |deriv f x| ≤ B) (t : ℝ) : |c * linearSlope a c T f t| ≤ B := by
  apply periodic_residual_bound (a := a) hT (linearSlope_per ha hc hT hf.continuous hp)
    (linearSlope_deriv ha c T hf) _ t
  intro x
  rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  exact hb x
end Estimates
section Banach
open scoped BoundedContinuousFunction
variable {R : ℝ} {u v : ℝ → ℝ}
structure CellBall (T R : ℝ) (u : ℝ → ℝ) : Prop where
  cont : Continuous u
  per : Periodic u T
  bound : ∀ x, |u x| ≤ R
def closedCellBall (T R : ℝ) : Set (ℝ →ᵇ ℝ) :=
  {u | Periodic (⇑u) T} ∩ {u | ∀ x, |u x| ≤ R}
theorem closedCellBall_closed (T R : ℝ) : IsClosed (closedCellBall T R) := by
  unfold closedCellBall Periodic
  apply IsClosed.inter
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq (continuous_eval_const (x+T)) (continuous_eval_const x)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le (continuous_eval_const x).abs continuous_const
def CellBall.pack (hu : CellBall T R u) : closedCellBall T R :=
  ⟨BoundedContinuousFunction.mkOfBound ⟨u, hu.cont⟩ (R+R) (fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (hu.bound x) (hu.bound y))), hu.per, hu.bound⟩
theorem closedCellBall_unpack (x : closedCellBall T R) : CellBall T R (⇑x.val) :=
  ⟨x.val.continuous, x.property.1, x.property.2⟩
theorem periodic_contraction (hR : 0 ≤ R) (P : (ℝ → ℝ) → ℝ → ℝ)
    (hmap : ∀ u, CellBall T R u → CellBall T R (P u))
    (hL : ∀ u v, CellBall T R u → CellBall T R v → ∀ δ : ℝ,
      (∀ t, |u t - v t| ≤ δ) → ∀ t, |P u t - P v t| ≤ δ / 2) :
    ∃! u, CellBall T R u ∧ P u = u := by
  let X := closedCellBall T R
  have zero : CellBall T R (fun _ => 0) :=
    ⟨continuous_const, fun _ => rfl, fun _ => by simpa using hR⟩
  let : Nonempty X := ⟨zero.pack⟩
  let : IsClosed X := closedCellBall_closed T R
  let : CompleteSpace X := IsClosed.completeSpace_coe
  let A : X → X := fun u => (hmap _ (closedCellBall_unpack u)).pack
  have hA : ContractingWith (1/2) A := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro t
    rw [Real.dist_eq, one_div, inv_mul_eq_div]
    apply hL _ _ (closedCellBall_unpack u) (closedCellBall_unpack v) _ _ t
    intro x
    rw [← Real.dist_eq, Subtype.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist x
  let z := hA.fixedPoint A
  have hz : A z = z := hA.fixedPoint_isFixedPt
  have hz' : P (⇑z.val) = ⇑z.val := by
    exact congrArg (fun w : X => (⇑w.val : ℝ → ℝ)) hz
  refine ⟨⇑z.val, ⟨closedCellBall_unpack z, hz'⟩, ?_⟩
  rintro u ⟨hu, he⟩
  have hu' : A hu.pack = hu.pack := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    exact congrFun he
  exact congrArg (fun w : X => (⇑w.val : ℝ → ℝ)) (hA.fixedPoint_unique' hu' hz)
end Banach
section Nonlinear
variable {a b δ : ℝ} {u v h : ℝ → ℝ}
def cellForcing (h u : ℝ → ℝ) (x : ℝ) := h x - u x^2 / 4
def cellStep (a c T : ℝ) (h u : ℝ → ℝ) : ℝ → ℝ :=
  linearSlope a c T (cellForcing h u)
theorem cellForcing_cont (hh : Continuous h) (hu : Continuous u) :
    Continuous (cellForcing h u) := by
  unfold cellForcing
  fun_prop
theorem cellForcing_per (hh : Periodic h T) (hu : Periodic u T) :
    Periodic (cellForcing h u) T := by
  intro x
  unfold cellForcing
  rw [hh x, hu x]
theorem cellStep_error (ha : 0 < a) (hc : c ≠ 0) (hT : T ≠ 0)
    (hh : Continuous h) (hp : Periodic h T) (hu : CellBall T (2*b) u) (t : ℝ) :
    a * |cellStep a c T h u t - linearSlope a c T h t| ≤ 2*b^2 := by
  apply linearSlope_sub_bound ha hc hT (cellForcing_cont hh hu.cont)
    (cellForcing_per hp hu.per) hh hp _ t
  intro x
  unfold cellForcing
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ u x^2/4)]
  have hh' := pow_le_pow_left₀ (abs_nonneg _) (hu.bound x) 2
  rw [sq_abs] at hh'
  linarith
theorem cellStep_lipschitz (ha : 0 < a) (hc : c ≠ 0) (hT : T ≠ 0)
    (hh : Continuous h) (hp : Periodic h T) (hsmall : 4*b ≤ a)
    (hu : CellBall T (2*b) u) (hv : CellBall T (2*b) v)
    (hd : ∀ x, |u x - v x| ≤ δ) (t : ℝ) :
    |cellStep a c T h u t - cellStep a c T h v t| ≤ δ/2 := by
  have hd0 : 0 ≤ δ := (abs_nonneg _).trans (hd 0)
  have hcF : ∀ x, |cellForcing h u x - cellForcing h v x| ≤ b*δ := by
    intro x
    have huv := (abs_add_le (u x) (v x)).trans (add_le_add (hu.bound x) (hv.bound x))
    rw [show cellForcing h u x - cellForcing h v x =
      -(u x + v x)*(u x - v x)/4 by unfold cellForcing; ring,
      abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hprod := mul_le_mul huv (hd x) (abs_nonneg _) ((abs_nonneg _).trans huv)
    linarith
  have hstep := linearSlope_sub_bound ha hc hT
    (cellForcing_cont hh hu.cont) (cellForcing_per hp hu.per)
    (cellForcing_cont hh hv.cont) (cellForcing_per hp hv.per) hcF t
  apply (mul_le_mul_iff_right₀ ha).mp
  exact hstep.trans (by linarith [mul_le_mul_of_nonneg_right hsmall hd0])
theorem unique_cell_fixed_point (ha : 0 < a) (hc : c ≠ 0) (hT : T ≠ 0)
    (hh : Continuous h) (hp : Periodic h T)
    (hb : ∀ x, |linearSlope a c T h x| ≤ b) (hsmall : 4*b ≤ a) :
    ∃! u, CellBall T (2*b) u ∧ cellStep a c T h u = u := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  refine periodic_contraction (by positivity) (cellStep a c T h) ?_
    (fun _ _ hu hv _ hd => cellStep_lipschitz ha hc hT hh hp hsmall hu hv hd)
  intro u hu
  refine ⟨linearSlope_continuous ha.ne' c T (cellForcing_cont hh hu.cont),
    linearSlope_per ha.ne' hc hT (cellForcing_cont hh hu.cont) (cellForcing_per hp hu.per), ?_⟩
  intro t
  have hd := cellStep_error ha hc hT hh hp hu t
  have hde : |cellStep a c T h u t - linearSlope a c T h t| ≤ b := by
    apply (mul_le_mul_iff_right₀ ha).mp
    exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_right hsmall hb0])
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hde)).trans
    (by linarith [hb t])
end Nonlinear
section Smooth
variable {a b : ℝ} {u h : ℝ → ℝ}
structure CellSolution (a c T : ℝ) (h u : ℝ → ℝ) : Prop where
  per : Periodic u T
  reg : ContDiff ℝ ∞ u
  ode : ∀ x, (a+u x/2)*deriv u x + c*u x = deriv h x
theorem cell_fixed_smooth (ha : 0 < a) (hh : ContDiff ℝ ∞ h)
    (hsmall : 4*b ≤ a) (hu : CellBall T (2*b) u) (he : cellStep a c T h u = u) :
    CellSolution a c T h u := by
  let V := linearInverse a c T (cellForcing h u)
  have dV : ∀ x, HasDerivAt V (u x) x := by
    intro x
    have hd : HasDerivAt V (cellStep a c T h u x) x :=
      linearInverse_deriv ha.ne' c T x (cellForcing_cont hh.continuous hu.cont)
    rwa [he] at hd
  have halg : ∀ x, a*u x + u x^2/4 + c*V x = h x := by
    intro x
    have hz := slope_algebra ha.ne' c T (cellForcing h u) x
    change a*cellStep a c T h u x + c*V x = h x - u x^2/4 at hz
    rw [he] at hz
    linarith
  let A (x : ℝ) := 4*(a^2+h x-c*V x)
  have hpos : ∀ x, 0 < 2*a+u x := by
    intro x
    linarith [(neg_le_abs _).trans (hu.bound x)]
  have hsq : ∀ x, A x = (2*a+u x)^2 := by
    intro x
    unfold A
    linear_combination -4 * halg x
  have hsqrt : (fun x => Real.sqrt (A x) - 2*a) = u := by
    funext x
    rw [hsq, Real.sqrt_sq (hpos x).le]
    ring
  have hreg : ContDiff ℝ ∞ u := by
    apply contDiff_infty.mpr
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, contDiff_zero] using hu.cont
    | succ n ih =>
      have hV : ContDiff ℝ (n.succ : ℕ) V := by
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨fun x => (dV x).differentiableAt, ?_, ?_⟩
        · simp
        · rw [show deriv V = u from funext fun x => (dV x).deriv]
          exact ih
      have hh' := contDiff_infty.mp hh n.succ
      have hA : ContDiff ℝ (n.succ : ℕ) A := by unfold A; fun_prop
      have hs := hA.sqrt (fun x => by rw [hsq]; exact (sq_pos_of_pos (hpos x)).ne')
      rw [← hsqrt]
      exact hs.sub contDiff_const
  refine ⟨hu.per, hreg, ?_⟩
  intro x
  have hd := ((hreg.differentiable (by simp)) x).hasDerivAt
  have eq : (fun t => a*u t + u t^2/4 + c*V t) = h := funext halg
  have hk : HasDerivAt (fun t => a*u t + u t^2/4 + c*V t)
      (a*deriv u x + 2*u x*deriv u x/4 + c*u x) x := by
    convert! ((hd.const_mul a).add ((hd.pow 2).div_const 4)).add ((dV x).const_mul c) using 1
    ring
  rw [eq] at hk
  rw [hk.deriv]
  ring
theorem exists_cell_solution (ha : 0 < a) (hc : c ≠ 0) (hT : T ≠ 0)
    (hh : ContDiff ℝ ∞ h) (hp : Periodic h T)
    (hb : ∀ x, |linearSlope a c T h x| ≤ b) (hsmall : 4*b ≤ a) :
    ∃ u, CellSolution a c T h u ∧ (∀ x, |u x| ≤ 2*b) ∧
      ∀ x, a * |u x - linearSlope a c T h x| ≤ 2*b^2 := by
  obtain ⟨u, ⟨hu, he⟩, _⟩ :=
    unique_cell_fixed_point ha hc hT hh.continuous hp hb hsmall
  refine ⟨u, cell_fixed_smooth ha hh hsmall hu he, hu.bound, fun x => ?_⟩
  have err := cellStep_error ha hc hT hh.continuous hp hu x
  rwa [he] at err
end Smooth
section ProfileBounds
variable {a b B C K : ℝ} {u h : ℝ → ℝ}
namespace CellSolution
variable (P : CellSolution a c T h u)
include P
theorem diff : Differentiable ℝ u := P.reg.differentiable (by simp)
theorem speed_bound (hT : T ≠ 0) (hb : ∀ x, |deriv h x| ≤ B) (t : ℝ) :
    |c * u t| ≤ B := by
  obtain ⟨x, hx, hm⟩ := periodic_peak hT P.reg.continuous P.per
  have eq := P.ode x
  rw [hx, mul_zero, zero_add] at eq
  have h' := hb x
  rw [← eq, abs_mul] at h'
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hm t) (abs_nonneg c)).trans h'
theorem deriv_bound (ha : 0 < a) (hT : T ≠ 0) (hb : ∀ x, |deriv h x| ≤ B)
    (hu : ∀ x, |u x| ≤ a) (t : ℝ) : a * |deriv u t| ≤ 4*B := by
  have hp : a/2 ≤ a + u t/2 := by linarith [(neg_le_abs _).trans (hu t)]
  have hmul : (a/2)*|deriv u t| ≤ 2*B := by
    calc
      _ ≤ (a+u t/2) * |deriv u t| := mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      _ = |deriv h t - c*u t| := by
        rw [← P.ode t, add_sub_cancel_right, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a+u t/2)]
      _ ≤ _ := (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hb t) (P.speed_bound hT hb t))
  linarith
end CellSolution
def waveDriver (d : ℝ) (D : ℝ → ℝ) (x : ℝ) := (D x^2 - d^2)/4
theorem waveDriver_reg (d : ℝ) (hD : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (waveDriver d D) := by
  unfold waveDriver
  fun_prop
theorem waveDriver_per (d : ℝ) (hD : Periodic D T) : Periodic (waveDriver d D) T :=
  fun x => by unfold waveDriver; rw [hD x]
theorem waveDriver_deriv (d : ℝ) (hD : Differentiable ℝ D) (x : ℝ) :
    deriv (waveDriver d D) x = D x * deriv D x / 2 := by
  have h := ((((hD x).hasDerivAt.pow 2).sub_const (d^2)).div_const 4).deriv
  unfold waveDriver
  change deriv (fun y => (D y^2 - d^2)/4) x = _
  erw [h]
  ring
theorem CellSolution.to_profile (P : CellSolution (1+s/2) c T (waveDriver d D) σ)
    (hc : c ≠ 0) (hT : T ≠ 0) (hp : Periodic D T) (hD : ContDiff ℝ ∞ D)
    (hm : cycleAvg T D = d) : PeriodicProfile s d c T σ D := by
  refine ⟨hT, hc, P.per, hp, P.reg.of_le (by simp), hD.of_le (by simp), hm, ?_⟩
  intro x
  have h := P.ode x
  rw [waveDriver_deriv d (hD.differentiable (by simp))] at h
  linarith
end ProfileBounds
section Stability
variable {a b B : ℝ} {u v h k w A : ℝ → ℝ}
theorem pressure_control (hc : c ≠ 0) (hT : T ≠ 0) (hp : Periodic F T)
    (hd : ∀ x, HasDerivAt F (-c * w x) x)
    (he : ∀ x, |F x - A x * w x| ≤ B) (t : ℝ) : |A t * w t| ≤ 2*B := by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x, hx, hm⟩ := periodic_peak hT hcont hp
  rw [(hd x).deriv] at hx
  have hw := (mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr hc)
  have he' := he x
  rw [hw, mul_zero, sub_zero] at he'
  have h := he t
  rw [abs_sub_comm] at h
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans
    (by rw [two_mul]; exact add_le_add le_rfl ((hm t).trans he'))
def cellPressure (a : ℝ) (h u : ℝ → ℝ) (x : ℝ) := a*u x + u x^2/4 - h x
theorem CellSolution.pressure_deriv (P : CellSolution a c T h u) (hh : Differentiable ℝ h)
    (x : ℝ) : HasDerivAt (cellPressure a h u) (-c*u x) x := by
  have h' := (P.diff x).hasDerivAt
  unfold cellPressure
  convert! ((h'.const_mul a).add ((h'.pow 2).div_const 4)).sub ((hh x).hasDerivAt) using 1
  rw [← P.ode x]
  ring
theorem CellSolution.pressure_per (P : CellSolution a c T h u) (hp : Periodic h T) :
    Periodic (cellPressure a h u) T := by
  intro x
  unfold cellPressure
  rw [P.per x, hp x]
theorem CellSolution.stability (P : CellSolution a c T h u) (R : CellSolution b c T k v)
    (hc : c ≠ 0) (hT : T ≠ 0) (hh : Differentiable ℝ h) (hk : Differentiable ℝ k)
    (hp : Periodic h T) (hq : Periodic k T)
    (he : ∀ x, |(a-b)*v x - (h x - k x)| ≤ B) (t : ℝ) :
    |(a+(u t+v t)/4) * (u t-v t)| ≤ 2*B := by
  let J (x : ℝ) := cellPressure a h u x - cellPressure b k v x
  have hJ : Periodic J T := (P.pressure_per hp).sub (R.pressure_per hq)
  have hd : ∀ x, HasDerivAt J (-c*(u x-v x)) x := by
    intro x
    rw [mul_sub]
    exact (P.pressure_deriv hh x).sub (R.pressure_deriv hk x)
  refine pressure_control (A := fun x => a+(u x+v x)/4) hc hT hJ hd ?_ t
  intro x
  rw [show J x - (a+(u x+v x)/4)*(u x-v x) =
    (a-b)*v x - (h x - k x) by unfold J cellPressure; ring]
  exact he x
theorem CellSolution.unique (P : CellSolution a c T h u) (R : CellSolution a c T h v)
    (hc : c ≠ 0) (hT : T ≠ 0) (hh : Differentiable ℝ h) (hp : Periodic h T)
    (hpos : ∀ x, 0 < a+(u x+v x)/4) : u = v := by
  funext t
  have h := P.stability R hc hT hh hh hp hp (B := 0) (by simp) t
  rw [mul_zero, abs_nonpos_iff] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hpos t).ne')
theorem CellSolution.level_lipschitz {s₁ s₂ : ℝ}
    (P : CellSolution (1+s₁/2) c T h u) (R : CellSolution (1+s₂/2) c T h v)
    (hc : c ≠ 0) (hT : T ≠ 0) (hh : Differentiable ℝ h) (hp : Periodic h T)
    (ha : 0 < 1+s₁/2)
    (hu : ∀ x, |u x| ≤ (1+s₁/2)/4) (hv : ∀ x, |v x| ≤ (1+s₁/2)/4) (t : ℝ) :
    |u t-v t| ≤ |s₁-s₂|/2 := by
  let a := 1+s₁/2
  have he : ∀ x, |(1+s₁/2-(1+s₂/2))*v x - (h x - h x)| ≤ |s₁-s₂|/2*(a/4) := by
    intro x
    rw [sub_self, sub_zero, show 1+s₁/2-(1+s₂/2) = (s₁-s₂)/2 by ring, abs_mul,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hv x) (by positivity)
  have h := P.stability R hc hT hh hh hp hp he t
  have hlo : a/2 ≤ |a+(u t+v t)/4| := by
    apply le_trans _ (le_abs_self _)
    unfold a
    linarith [(neg_le_abs _).trans (hu t), (neg_le_abs _).trans (hv t)]
  rw [abs_mul] at h
  apply (mul_le_mul_iff_right₀ (show 0 < a/2 by unfold a; positivity)).mp
  exact (mul_le_mul_of_nonneg_right hlo (abs_nonneg _)).trans (h.trans (by unfold a; linarith))
end Stability
section AverageBounds
variable {A B : ℝ}
theorem cycleAvg_abs_bound (hT : 0 < T) (hb : ∀ x, |f x| ≤ B) :
    |cycleAvg T f| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (f := f) (C := B) (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at h
  rw [cycleAvg, abs_div, abs_of_pos hT]
  exact (div_le_iff₀ hT).mpr h
theorem cycleAvg_abs_scaled (hT : 0 < T) (hA : 0 < A) (hb : ∀ x, A*|f x| ≤ B) :
    A * |cycleAvg T f| ≤ B := by
  rw [← abs_of_pos hA, ← abs_mul, ← cycleAvg_const_mul]
  apply cycleAvg_abs_bound hT
  intro x
  rw [abs_mul, abs_of_pos hA]
  exact hb x
theorem cycleAvg_mono (hT : 0 < T) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, f x ≤ g x) : cycleAvg T f ≤ cycleAvg T g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hT.le
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun x _ => he x)) hT.le
def waveCost (S D p q : ℝ) : ℝ :=
  |(p+q)/2| + |(p-q)/2| + |(S+D)/2 * ((p-q)/2)| + |(S-D)/2 * ((p+q)/2)|
def profileCost (s : ℝ) (σ D : ℝ → ℝ) (x : ℝ) : ℝ :=
  waveCost (s+σ x) (D x) (deriv σ x) (deriv D x)
theorem waveCost_nonneg (S D p q : ℝ) : 0 ≤ waveCost S D p q := by
  unfold waveCost
  positivity
theorem waveCost_bound {S d p q : ℝ} (hS : |S| ≤ A) (hd : |d| ≤ A)
    (hp : |p| + |q| ≤ B) : waveCost S d p q ≤ (1+A)*B := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hS
  have h1 : |(S+d)/2| ≤ A := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le S d]
  have h2 : |(S-d)/2| ≤ A := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub S d]
  have h3 : |(p+q)/2| + |(p-q)/2| ≤ B := by
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le p q, abs_sub p q]
  unfold waveCost
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg ((p-q)/2)),
    mul_le_mul_of_nonneg_right h2 (abs_nonneg ((p+q)/2)),
    mul_le_mul_of_nonneg_left h3 hA]
end AverageBounds
section Selection
variable {a b : ℝ} {u h : ℝ → ℝ}
open Classical in
def selectedCell (a c T : ℝ) (h : ℝ → ℝ) : ℝ → ℝ :=
  if w : ∃ u, CellSolution a c T h u ∧ ∀ x, |u x| ≤ a/2 then w.choose else fun _ => 0
def selectedProfile (s d c T : ℝ) (D : ℝ → ℝ) : ℝ → ℝ :=
  selectedCell (1+s/2) c T (waveDriver d D)
theorem selectedCell_eq (ha : 0 < a) (hc : c ≠ 0) (hT : T ≠ 0)
    (hh : Differentiable ℝ h) (hp : Periodic h T) (P : CellSolution a c T h u)
    (hu : ∀ x, |u x| ≤ a/2) : selectedCell a c T h = u := by
  have w : ∃ u, CellSolution a c T h u ∧ ∀ x, |u x| ≤ a/2 := ⟨u, P, hu⟩
  rw [selectedCell, dif_pos w]
  apply w.choose_spec.1.unique P hc hT hh hp
  intro x
  linarith [(neg_le_abs _).trans (hu x), (neg_le_abs _).trans (w.choose_spec.2 x)]
theorem selectedCell_spec (ha : 0 < a) (hc : c ≠ 0) (hT : T ≠ 0)
    (hh : ContDiff ℝ ∞ h) (hp : Periodic h T)
    (hb : ∀ x, |linearSlope a c T h x| ≤ b) (hsmall : 4*b ≤ a) :
    CellSolution a c T h (selectedCell a c T h) ∧ ∀ x, |selectedCell a c T h x| ≤ 2*b := by
  obtain ⟨u, P, hu, _⟩ := exists_cell_solution ha hc hT hh hp hb hsmall
  rw [selectedCell_eq ha hc hT (hh.differentiable (by simp)) hp P
    (fun t => by linarith [hu t])]
  exact ⟨P, hu⟩
end Selection
section Modes
abbrev phasePeriod : ℝ := 2 * Real.pi
abbrev level (s : ℝ) := 1+s/2
theorem phasePeriod_pos : 0 < phasePeriod := Real.two_pi_pos
def modeD (d δ x : ℝ) : ℝ := d + δ * Real.cos x
def modeOsc (s d k δ : ℝ) := selectedProfile s d (-k) phasePeriod (modeD d δ)
def modeQ (k δ : ℝ) := 32*k*δ
theorem modeD_per (d δ : ℝ) : Periodic (modeD d δ) phasePeriod :=
  fun x => by unfold modeD phasePeriod; rw [Real.cos_periodic x]
theorem modeD_reg (d δ : ℝ) : ContDiff ℝ ∞ (modeD d δ) := by unfold modeD; fun_prop
theorem modeD_deriv (d δ x : ℝ) : deriv (modeD d δ) x = δ * (-Real.sin x) :=
  (((Real.hasDerivAt_cos x).const_mul δ).const_add d).deriv
theorem modeD_mean (d δ : ℝ) : cycleAvg phasePeriod (modeD d δ) = d := by
  have h : Continuous (fun x => δ * Real.cos x) := by fun_prop
  unfold modeD
  rw [cycleAvg_add phasePeriod continuous_const h, cycleAvg_const phasePeriod_pos.ne',
    cycleAvg_const_mul]
  simp [cycleAvg, phasePeriod, integral_cos, Real.sin_two_pi]
structure ConeData (s d k δ : ℝ) : Prop where
  pos : 0 < s
  low : s/4 ≤ d
  high : d ≤ 3*s/4
  freqLow : level s/2 ≤ k
  freqHigh : k ≤ 2*level s
  amp : 0 ≤ δ
  tiny : 10000000*δ ≤ s
namespace ConeData
variable {k δ : ℝ} (H : ConeData s d k δ)
include H
theorem a_pos : 0 < level s := by unfold level; linarith [H.pos]
theorem a_one : 1 ≤ level s := by unfold level; linarith [H.pos]
omit H in
theorem twice_a : s ≤ 2*level s := by unfold level; linarith
theorem k_pos : 0 < k := by linarith [H.freqLow, H.a_pos]
theorem d_pos : 0 < d := by linarith [H.low, H.pos]
theorem scaled {r : ℝ} (hr : r ∈ Set.Icc 0 1) : ConeData s d k (r*δ) := by
  refine ⟨H.pos, H.low, H.high, H.freqLow, H.freqHigh, mul_nonneg hr.1 H.amp, ?_⟩
  linarith [mul_le_mul_of_nonneg_right hr.2 H.amp, H.tiny]
theorem perturb_bound (t : ℝ) : |modeD d δ t - d| ≤ δ := by
  unfold modeD
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg H.amp]
  exact mul_le_of_le_one_right H.amp (Real.abs_cos_le_one _)
theorem D_bound (t : ℝ) : |modeD d δ t| ≤ 4*s/5 := by
  have h := H.perturb_bound t
  apply (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans
  rw [abs_of_pos H.d_pos]
  linarith [H.high, H.tiny, H.amp]
theorem D_deriv_bound (t : ℝ) : |deriv (modeD d δ) t| ≤ δ := by
  rw [modeD_deriv, abs_mul, abs_neg, abs_of_nonneg H.amp]
  exact mul_le_of_le_one_right H.amp (Real.abs_sin_le_one _)
theorem driver_bound (t : ℝ) :
    |deriv (waveDriver d (modeD d δ)) t| ≤ s*δ/2 := by
  rw [waveDriver_deriv _ ((modeD_reg _ _).differentiable (by simp)), abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul ((H.D_bound t).trans (by linarith [H.pos])) (H.D_deriv_bound t)
    (abs_nonneg _) H.pos.le
theorem solution :
    CellSolution (level s) (-k) phasePeriod (waveDriver d (modeD d δ)) (modeOsc s d k δ) ∧
      ∀ t, |modeOsc s d k δ t| ≤ 2*(s*δ / level s) := by
  have hh := waveDriver_reg d (modeD_reg d δ)
  have hp := waveDriver_per d (modeD_per d δ)
  refine selectedCell_spec H.a_pos (neg_ne_zero.mpr H.k_pos.ne') phasePeriod_pos.ne'
    hh hp ?_ ?_
  · intro x
    have hz := linearSlope_fast_bound H.a_pos.ne' (neg_ne_zero.mpr H.k_pos.ne')
      phasePeriod_pos.ne' (hh.differentiable (by simp)) hp H.driver_bound x
    rw [abs_mul, abs_neg, abs_of_pos H.k_pos] at hz
    rw [le_div_iff₀ H.a_pos]
    have hi := mul_le_mul_of_nonneg_right H.freqLow
      (abs_nonneg (linearSlope (level s) (-k) phasePeriod (waveDriver d (modeD d δ)) x))
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ H.a_pos]
    have h : 8*δ ≤ level s := by linarith [(twice_a (s := s)), H.tiny, H.amp]
    nlinarith [mul_le_mul_of_nonneg_right (twice_a (s := s)) H.amp,
      mul_le_mul_of_nonneg_right h H.a_pos.le]
theorem profile : PeriodicProfile s d (-k) phasePeriod (modeOsc s d k δ) (modeD d δ) :=
  H.solution.1.to_profile (neg_ne_zero.mpr H.k_pos.ne') phasePeriod_pos.ne'
    (modeD_per _ _) (modeD_reg _ _) (modeD_mean _ _)
theorem osc_scaled_bound (t : ℝ) : level s * |modeOsc s d k δ t| ≤ 2*s*δ := by
  have h := H.solution.2 t
  rw [← mul_div_assoc, le_div_iff₀ H.a_pos] at h
  linarith
theorem osc_bound (t : ℝ) : |modeOsc s d k δ t| ≤ 4*δ := by
  apply (mul_le_mul_iff_right₀ H.a_pos).mp
  exact (H.osc_scaled_bound t).trans
    (by linarith [mul_le_mul_of_nonneg_right (twice_a (s := s)) H.amp])
theorem osc_deriv_bound (t : ℝ) : |deriv (modeOsc s d k δ) t| ≤ 4*δ := by
  have hb : ∀ x, |modeOsc s d k δ x| ≤ level s := fun x =>
    (H.osc_bound x).trans (by linarith [(twice_a (s := s)), H.tiny, H.amp])
  have h := H.solution.1.deriv_bound H.a_pos phasePeriod_pos.ne' H.driver_bound hb t
  apply (mul_le_mul_iff_right₀ H.a_pos).mp
  exact h.trans (by linarith [mul_le_mul_of_nonneg_right (twice_a (s := s)) H.amp])
theorem S_bounds (t : ℝ) : 9*s/10 ≤ s+modeOsc s d k δ t ∧ s+modeOsc s d k δ t ≤ 2*s := by
  have h := abs_le.mp (H.osc_bound t)
  constructor <;> linarith [h.1, h.2, H.tiny, H.amp]
theorem admissible (t : ℝ) : |modeD d δ t| < s+modeOsc s d k δ t := by
  linarith [H.D_bound t, (H.S_bounds t).1, H.pos]
end ConeData
end Modes
namespace ConeData
variable {k δ : ℝ} (H : ConeData s d k δ)
include H
theorem S_pos (t : ℝ) : 0 < s+modeOsc s d k δ t :=
  (abs_nonneg _).trans_lt (H.admissible t)
theorem q_bounds : 16*level s*δ ≤ modeQ k δ ∧ modeQ k δ ≤ 64*level s*δ := by
  unfold modeQ
  constructor <;> linarith [mul_le_mul_of_nonneg_right H.freqLow H.amp,
    mul_le_mul_of_nonneg_right H.freqHigh H.amp]
theorem cost_pointwise (t : ℝ) :
    profileCost s (modeOsc s d k δ) (modeD d δ) t ≤ 2*modeQ k δ := by
  have hs : |s+modeOsc s d k δ t| ≤ 2*s := by
    rw [abs_of_pos (H.S_pos t)]
    exact (H.S_bounds t).2
  have hd := (H.D_bound t).trans (show 4*s/5 ≤ 2*s by linarith [H.pos])
  refine (waveCost_bound hs hd (add_le_add (H.osc_deriv_bound t) (H.D_deriv_bound t))).trans ?_
  have h := H.q_bounds.1
  unfold level at h
  linarith [H.amp, mul_nonneg H.pos.le H.amp]
theorem cost_avg :
    cycleAvg phasePeriod (profileCost s (modeOsc s d k δ) (modeD d δ)) ≤ 2*modeQ k δ := by
  apply le_trans (le_abs_self _)
  apply cycleAvg_abs_bound phasePeriod_pos
  intro x
  rw [abs_of_nonneg (show 0 ≤ profileCost _ _ _ _ from waveCost_nonneg _ _ _ _)]
  exact H.cost_pointwise x
theorem error_pointwise (t : ℝ) :
    |profileError s d (-k) (modeOsc s d k δ) (modeD d δ) t| ≤ modeQ k δ/2 := by
  let u := modeOsc s d k δ
  let D := modeD d δ
  have h1 : |k * (D t - d)| ≤ 2*level s*δ := by
    rw [abs_mul, abs_of_pos H.k_pos]
    exact mul_le_mul H.freqHigh (H.perturb_bound t) (abs_nonneg _) (by linarith [H.a_pos])
  have hcoef : |1-(s+u t)/2| ≤ 2*level s := by
    apply (abs_sub _ _).trans
    rw [abs_one, abs_div, abs_of_pos (H.S_pos t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold level
    linarith [(H.S_bounds t).2]
  have h2 : |(1-(s+u t)/2) * deriv D t| ≤ 2*level s*δ := by
    rw [abs_mul]
    exact mul_le_mul hcoef (H.D_deriv_bound t) (abs_nonneg _) (by linarith [H.a_pos])
  have h3 : |D t * deriv u t / 2| ≤ 4*level s*δ := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hD : |D t| ≤ 2*level s := (H.D_bound t).trans (by linarith [H.pos, (twice_a (s := s))])
    have hprod := mul_le_mul hD (H.osc_deriv_bound t) (abs_nonneg _) (by linarith [H.a_pos])
    unfold u D at *
    linarith
  unfold profileError response
  rw [neg_neg]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  linarith [H.q_bounds.1]
theorem residual_nonneg (t : ℝ) :
    0 ≤ modeQ k δ + profileError s d (-k) (modeOsc s d k δ) (modeD d δ) t := by
  have h := H.error_pointwise t
  linarith [abs_nonneg (profileError s d (-k) (modeOsc s d k δ) (modeD d δ) t),
    (neg_le_abs _).trans h]
end ConeData
section LinearMode
variable {k δ : ℝ}
def modeFactor (s d k δ : ℝ) := d*δ / (2*(level s^2+k^2))
def linearMode (s d k δ x : ℝ) :=
  modeFactor s d k δ * (level s * Real.cos x + k * Real.sin x)
def linearModePressure (s d k δ x : ℝ) :=
  modeFactor s d k δ * k * (level s * Real.sin x - k * Real.cos x)
theorem linearModePressure_per (s d k δ : ℝ) :
    Periodic (linearModePressure s d k δ) phasePeriod := by
  intro x
  unfold linearModePressure phasePeriod
  rw [Real.sin_periodic, Real.cos_periodic]
theorem linearModePressure_deriv (s d k δ x : ℝ) :
    HasDerivAt (linearModePressure s d k δ) (k * linearMode s d k δ x) x := by
  unfold linearModePressure linearMode
  convert! (((Real.hasDerivAt_sin x).const_mul (level s)).sub
    ((Real.hasDerivAt_cos x).const_mul k)).const_mul (modeFactor s d k δ * k) using 1
  ring
theorem linearMode_mean (s d k δ : ℝ) : cycleAvg phasePeriod
    (fun t => linearMode s d k δ t * deriv (modeD d δ) t) = -modeFactor s d k δ * δ * k / 2 := by
  let a := level s
  let L := modeFactor s d k δ
  let J (x : ℝ) := (-L*δ/2) * (a*Real.sin x^2 - k*(Real.sin x*Real.cos x))
  have hj : J phasePeriod = J 0 := by simp [J, phasePeriod, Real.sin_two_pi]
  have hcont : Continuous (fun t => linearMode s d k δ t * deriv (modeD d δ) t) := by
    have hd := (modeD_reg d δ).continuous_deriv (by simp)
    unfold linearMode
    fun_prop
  rw [← cycleAvg_const phasePeriod_pos.ne' (-modeFactor s d k δ*δ*k/2)]
  apply cycleAvg_eq_of_difference hcont continuous_const hj
  intro x
  have hsin := Real.hasDerivAt_sin x
  have hcos := Real.hasDerivAt_cos x
  unfold J
  rw [modeD_deriv]
  convert! (((hsin.pow 2).const_mul a).sub ((hsin.mul hcos).const_mul k)).const_mul
    (-L*δ/2) using 1
  change L*(a*Real.cos x+k*Real.sin x) * (δ * -Real.sin x) - -L*δ*k/2 = _
  linear_combination (-L*δ*k/2) * Real.sin_sq_add_cos_sq x
namespace ConeData
variable (H : ConeData s d k δ)
include H
theorem factor_eq : modeFactor s d k δ * (level s^2+k^2) = d*δ/2 := by
  have h : 0 < level s^2+k^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos H.a_pos) (sq_nonneg _)
  unfold modeFactor
  generalize level s^2 + k^2 = r at h ⊢
  field_simp
theorem linear_pressure_eq (x : ℝ) :
    linearModePressure s d k δ x =
      level s * linearMode s d k δ x - d*δ*Real.cos x/2 := by
  unfold linearModePressure linearMode
  linear_combination -Real.cos x * H.factor_eq
theorem osc_remainder (t : ℝ) :
    level s * |modeOsc s d k δ t - linearMode s d k δ t| ≤ 9*δ^2 := by
  let u := modeOsc s d k δ
  let h := waveDriver d (modeD d δ)
  let J (x : ℝ) := cellPressure (level s) h u x - linearModePressure s d k δ x
  have P : CellSolution (level s) (-k) phasePeriod h u := H.solution.1
  have hp : Periodic J phasePeriod :=
    (P.pressure_per (waveDriver_per d (modeD_per d δ))).sub (linearModePressure_per _ _ _ _)
  have hd : ∀ x, HasDerivAt J (-(-k)*(u x-linearMode s d k δ x)) x := by
    intro x
    rw [mul_sub]
    apply (P.pressure_deriv ((waveDriver_reg d (modeD_reg d δ)).differentiable (by simp)) x).sub
    rw [neg_neg]
    exact linearModePressure_deriv _ _ _ _ _
  have he : ∀ x, |J x - level s*(u x-linearMode s d k δ x)| ≤ 17*δ^2/4 := by
    intro x
    have heq : J x - level s*(u x-linearMode s d k δ x) =
        (u x^2 - (modeD d δ x-d)^2)/4 := by
      unfold J cellPressure h waveDriver
      rw [H.linear_pressure_eq]
      unfold modeD
      ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hu : |u x| ≤ 4*δ := H.osc_bound x
    have hu2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hd2 := pow_le_pow_left₀ (abs_nonneg _) (H.perturb_bound x) 2
    rw [sq_abs] at hu2 hd2
    have hsub := abs_sub (u x^2) ((modeD d δ x-d)^2)
    rw [abs_of_nonneg (sq_nonneg (u x)), abs_of_nonneg (sq_nonneg (modeD d δ x - d))] at hsub
    linarith
  have hi := pressure_control (A := fun _ => level s) (neg_ne_zero.mpr H.k_pos.ne')
    phasePeriod_pos.ne' hp hd he t
  rw [abs_mul, abs_of_pos H.a_pos] at hi
  exact hi.trans (by linarith [sq_nonneg δ])
end ConeData
end LinearMode
def weightedResidual (s d c Q : ℝ) (σ D : ℝ → ℝ) (x : ℝ) :=
  weight (s+σ x) * |Q + profileError s d c σ D x|
namespace ConeData
variable {k δ : ℝ} (H : ConeData s d k δ)
include H
theorem factor_lower : s*δ ≤ 32 * level s * modeFactor s d k δ * k := by
  have hL : 0 ≤ modeFactor s d k δ := by
    unfold modeFactor
    have := H.amp
    have := H.d_pos
    positivity
  have ha : level s^2 + k^2 ≤ 4*level s*k := by
    linarith [mul_le_mul_of_nonneg_right H.freqLow H.a_pos.le,
      mul_le_mul_of_nonneg_right H.freqHigh H.k_pos.le]
  linarith [mul_le_mul_of_nonneg_left ha hL, H.factor_eq,
    mul_le_mul_of_nonneg_right H.low H.amp]
theorem mean_drop :
    level s * cycleAvg phasePeriod (profileError s d (-k) (modeOsc s d k δ) (modeD d δ))
      ≤ -(s*δ^2)/128 := by
  let D := modeD d δ
  let u := modeOsc s d k δ
  let z := linearMode s d k δ
  have herr : ∀ t, level s * |u t * deriv D t - z t * deriv D t| ≤ 9*δ^3 := by
    intro t
    rw [← sub_mul, abs_mul, ← mul_assoc]
    refine (mul_le_mul (H.osc_remainder t) (H.D_deriv_bound t) (abs_nonneg _)
      (by positivity)).trans (by linarith)
  have hm := cycleAvg_abs_scaled phasePeriod_pos H.a_pos herr
  have hD : Continuous (deriv D) := (modeD_reg d δ).continuous_deriv (by simp)
  have hu : Continuous (fun t => u t * deriv D t) := H.solution.1.reg.continuous.mul hD
  have hz : Continuous (fun t => z t * deriv D t) := by unfold z linearMode; fun_prop
  rw [cycleAvg_sub phasePeriod hu hz] at hm
  unfold u z D at hm
  rw [linearMode_mean] at hm
  rw [H.profile.first_identity]
  have hmain := (mul_le_mul_of_nonneg_left (le_abs_self _) H.a_pos.le).trans hm
  linarith [mul_le_mul_of_nonneg_right H.factor_lower H.amp,
    mul_le_mul_of_nonneg_right H.tiny (sq_nonneg δ), pow_nonneg H.amp 3]
theorem square_remainder :
    level s^2 * |cycleAvg phasePeriod (fun x =>
      deriv (modeD d δ) x * modeOsc s d k δ x^2)| ≤ 4*s^2*δ^3 := by
  apply cycleAvg_abs_scaled phasePeriod_pos (sq_pos_of_pos H.a_pos)
  intro t
  rw [abs_mul, abs_of_nonneg (sq_nonneg (modeOsc s d k δ t))]
  have hu := pow_le_pow_left₀ (mul_nonneg H.a_pos.le (abs_nonneg _)) (H.osc_scaled_bound t) 2
  rw [mul_pow, sq_abs] at hu
  have h := mul_le_mul (H.D_deriv_bound t) hu
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) H.amp
  linarith
theorem division_remainder :
    (level s^2 * s^2) * |cycleAvg phasePeriod (fun x =>
      (modeQ k δ + profileError s d (-k) (modeOsc s d k δ) (modeD d δ) x) *
        modeOsc s d k δ x^2 / (s^2 * (s + modeOsc s d k δ x)))| ≤ 16*modeQ k δ*s*δ^2 := by
  apply cycleAvg_abs_scaled phasePeriod_pos (mul_pos (sq_pos_of_pos H.a_pos) (sq_pos_of_pos H.pos))
  intro t
  let Q := modeQ k δ
  let e := profileError s d (-k) (modeOsc s d k δ) (modeD d δ) t
  let u := modeOsc s d k δ t
  have hQ : 0 ≤ Q := by
    have := H.amp
    have := H.k_pos
    unfold Q modeQ
    positivity
  have he : Q+e ≤ 2*Q := by
    have h : |e| ≤ Q/2 := H.error_pointwise t
    linarith [le_abs_self e]
  have hn : 0 ≤ Q+e := H.residual_nonneg t
  have hS : 0 < s+u := H.S_pos t
  have hs := H.pos
  have hu := pow_le_pow_left₀ (mul_nonneg H.a_pos.le (abs_nonneg _)) (H.osc_scaled_bound t) 2
  rw [mul_pow, sq_abs] at hu
  have hm := mul_le_mul he hu (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  have hS' : s/2 ≤ s+u := by unfold u; linarith [(H.S_bounds t).1]
  have hmul := mul_le_mul_of_nonneg_left hS' (show 0 ≤ 16*Q*s*δ^2 by positivity)
  change level s^2*s^2 * |(Q+e)*u^2/(s^2*(s+u))| ≤ 16*Q*s*δ^2
  rw [abs_of_nonneg (by positivity : 0 ≤ (Q+e)*u^2/(s^2*(s+u))), ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  change (Q+e)*(level s^2 * u^2) ≤ _ at hm
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg s),
    mul_le_mul_of_nonneg_right hmul (sq_nonneg s)]
end ConeData
def coneGain : ℝ := 1 / (256 * 64 * 200000000)
theorem coneGain_pos : 0 < coneGain := by unfold coneGain; norm_num
theorem weighted_deficit_scaled {a J M E R : ℝ} (hs : 0 < s)
    (h : J = weight s*Q + coefficient s*M - E/(2*s^2) + R) :
    a^2*s^2*(J-weight s*Q) =
      a*(s^2+s+2)*(a*M) - a^2*E/2 + (a^2*s^2)*R := by
  rw [h]
  unfold coefficient weight
  field_simp
  ring
namespace ConeData
variable {k δ : ℝ} (H : ConeData s d k δ)
include H
theorem small_remainders :
    2*s*δ + 16*modeQ k δ ≤ (level s)^3/256 := by
  have ht : 10000000*δ ≤ 2*level s := H.tiny.trans (twice_a (s := s))
  have h1 := mul_le_mul_of_nonneg_left ht H.a_pos.le
  have h2 := mul_le_mul_of_nonneg_right H.a_one (sq_nonneg (level s))
  have h3 := mul_le_mul_of_nonneg_right (twice_a (s := s)) H.amp
  linarith [H.q_bounds.2, sq_nonneg (level s)]
theorem scaled_drop :
    level s^2*s^2 * (cycleAvg phasePeriod
      (weightedResidual s d (-k) (modeQ k δ) (modeOsc s d k δ) (modeD d δ)) -
        weight s*modeQ k δ) ≤ -(level s^3*s*δ^2)/256 := by
  have hs := H.pos
  have ha := H.a_pos
  have hcoef : level s^2 ≤ s^2+s+2 := by unfold level; nlinarith [sq_nonneg s]
  have hmain := mul_le_mul_of_nonneg_left H.mean_drop
    (show 0 ≤ level s*(s^2+s+2) by positivity)
  have hcoef' := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ level s*s*δ^2 by positivity)
  have herr := mul_le_mul_of_nonneg_right H.small_remainders (show 0 ≤ s*δ^2 by positivity)
  have hsquare := (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)).trans H.square_remainder
  have hdiv := (mul_le_mul_of_nonneg_left (le_abs_self _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans H.division_remainder
  have eq := weighted_deficit_scaled (a := level s) hs
    (H.profile.weighted_identity hs H.S_pos H.residual_nonneg)
  unfold weightedResidual
  rw [eq]
  linarith only [hmain, hcoef', herr, hsquare, hdiv]
theorem weighted_drop (hsize : s ≤ 200000000*δ) :
    cycleAvg phasePeriod
      (weightedResidual s d (-k) (modeQ k δ) (modeOsc s d k δ) (modeD d δ)) ≤
        (weight s - coneGain) * modeQ k δ := by
  have ha := H.a_pos
  have hs := H.pos
  have hd := H.amp
  have hq := mul_le_mul_of_nonneg_left H.q_bounds.2 hs.le
  have hz := mul_le_mul_of_nonneg_right hsize (show 0 ≤ 64*level s*δ by positivity)
  have hbound : s * modeQ k δ ≤ 64*200000000*level s*δ^2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hbound (show 0 ≤ level s^2*s by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < level s^2*s^2 by positivity)).mp
  unfold coneGain
  linarith only [H.scaled_drop, hm]
end ConeData
def totalD (d r : ℝ) (v : ℝ → ℝ) (x : ℝ) := d + r * v x
def waveOsc (s d c r : ℝ) (v : ℝ → ℝ) :=
  selectedProfile s d c phasePeriod (totalD d r v)
def waveError (s d c : ℝ) (v : ℝ → ℝ) :=
  profileError s d c (waveOsc s d c 1 v) (totalD d 1 v)
def waveWeighted (s d c Q : ℝ) (v : ℝ → ℝ) :=
  weightedResidual s d c Q (waveOsc s d c 1 v) (totalD d 1 v)
def waveExpense (s d c : ℝ) (v : ℝ → ℝ) :=
  profileCost s (waveOsc s d c 1 v) (totalD d 1 v)
structure ValidWave (s d c : ℝ) (v : ℝ → ℝ) : Prop where
  speed : c ≠ 0
  smooth : ContDiff ℝ ∞ v
  per : Periodic v phasePeriod
  mean : cycleAvg phasePeriod v = 0
  profile : ∀ r ∈ Set.Icc (0 : ℝ) 1,
    PeriodicProfile s d c phasePeriod (waveOsc s d c r v) (totalD d r v)
  osc_smooth : ∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (waveOsc s d c r v)
  small : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t, |waveOsc s d c r v t| ≤ level s / 8
  positive : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t, |totalD d r v t| < s+waveOsc s d c r v t
def modeWave (δ x : ℝ) := δ * Real.cos x
theorem mode_total (d r δ : ℝ) : totalD d r (modeWave δ) = modeD d (r*δ) := by
  funext x
  unfold totalD modeWave modeD
  ring
theorem ConeData.valid {k δ : ℝ} (H : ConeData s d k δ) :
    ValidWave s d (-k) (modeWave δ) := by
  refine ⟨(neg_ne_zero.mpr H.k_pos.ne'), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold modeWave
    fun_prop
  · intro x
    unfold modeWave phasePeriod
    rw [Real.cos_periodic x]
  · unfold modeWave
    rw [cycleAvg_const_mul]
    simp [cycleAvg, phasePeriod, integral_cos, Real.sin_two_pi]
  · intro r hr
    unfold waveOsc
    rw [mode_total]
    exact (H.scaled hr).profile
  · intro r hr
    unfold waveOsc
    rw [mode_total]
    exact (H.scaled hr).solution.1.reg
  · intro r hr t
    unfold waveOsc
    rw [mode_total]
    have ht := H.scaled hr
    exact (ht.osc_bound t).trans (by linarith [ht.tiny, (ConeData.twice_a (s := s)), ht.amp])
  · intro r hr t
    unfold waveOsc
    rw [mode_total]
    exact (H.scaled hr).admissible t
theorem ConeData.performance {k δ : ℝ} (H : ConeData s d k δ) (hsize : s ≤ 200000000*δ) :
    cycleAvg phasePeriod (waveWeighted s d (-k) (modeQ k δ) (modeWave δ)) ≤
      (weight s - coneGain) * modeQ k δ ∧
    cycleAvg phasePeriod (waveExpense s d (-k) (modeWave δ)) ≤ 2 * modeQ k δ := by
  unfold waveWeighted waveExpense waveOsc
  rw [mode_total, one_mul]
  exact ⟨H.weighted_drop hsize, H.cost_avg⟩
theorem cone_local_data (hs : 0 < s) (hl : s/3 ≤ d) (hu : d ≤ 2*s/3) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (s,d),
      ConeData z.1 z.2 (level s) (s/100000000) ∧ z.1 ≤ 200000000*(s/100000000) := by
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,d),
      s-s/100 < z.1 ∧ z.1 < s+s/100 ∧ d-s/100 < z.2 ∧ z.2 < d+s/100 := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    all_goals
      apply ContinuousAt.eventually_lt
      · fun_prop
      · fun_prop
      · dsimp; linarith
  filter_upwards [hnear] with z hz
  rcases hz with ⟨ha, hb, hc, hd⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try unfold level) <;> linarith
theorem local_central_wave (hs : 0 < s) (hl : s/3 ≤ d) (hu : d ≤ 2*s/3) :
    ∃ c Q : ℝ, ∃ v : ℝ → ℝ, c ≠ 0 ∧ 0 < Q ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (s,d), ValidWave z.1 z.2 c v ∧
        cycleAvg phasePeriod (waveWeighted z.1 z.2 c Q v) ≤ (weight z.1 - coneGain) * Q ∧
        cycleAvg phasePeriod (waveExpense z.1 z.2 c v) ≤ 2 * Q := by
  have h : 0 < level s := by unfold level; positivity
  refine ⟨-level s, modeQ (level s) (s/100000000), modeWave (s/100000000),
    neg_ne_zero.mpr h.ne', ?_, ?_⟩
  · unfold modeQ
    positivity
  · filter_upwards [cone_local_data hs hl hu] with z hz
    exact ⟨hz.1.valid, hz.1.performance hz.2⟩
section Pulses
open Real
variable {r R ρ μ : ℝ}
def smoothPulse (r R x : ℝ) :=
  Real.smoothTransition ((Real.cos (x-Real.pi)-Real.cos R)/(Real.cos r-Real.cos R))
theorem smoothPulse_reg (r R : ℝ) : ContDiff ℝ ∞ (smoothPulse r R) := by
  unfold smoothPulse
  exact Real.smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun x => (Real.cos (x-Real.pi)-Real.cos R)/(Real.cos r-Real.cos R)))
theorem smoothPulse_per (r R : ℝ) : Periodic (smoothPulse r R) phasePeriod := by
  intro x
  unfold smoothPulse
  rw [show x+phasePeriod-Real.pi = (x-Real.pi)+phasePeriod by ring]
  unfold phasePeriod
  rw [Real.cos_periodic]
theorem smoothPulse_core (hr : 0 < r) (hrR : r < R) (hR : R ≤ Real.pi)
    {x : ℝ} (hx : |x-Real.pi| ≤ r) : smoothPulse r R x = 1 := by
  have hd := Real.cos_lt_cos_of_nonneg_of_le_pi hr.le hR hrR
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hrR.le.trans hR) hx
  rw [Real.cos_abs] at h
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (sub_pos.mpr hd)]
  linarith
theorem smoothPulse_off (hr : 0 < r) (hrR : r < R) (hR : R ≤ Real.pi)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) phasePeriod) (hl : R ≤ |x-Real.pi|) :
    smoothPulse r R x = 0 := by
  have hd := Real.cos_lt_cos_of_nonneg_of_le_pi hr.le hR hrR
  have hm : |x-Real.pi| ≤ Real.pi := by
    unfold phasePeriod at hx
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (hr.le.trans hrR.le) hm hl
  rw [Real.cos_abs] at h
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hd.le))
theorem phase_split (hf : Continuous f) (r : ℝ) :
    phasePeriod * cycleAvg phasePeriod f =
      (∫ t in (0 : ℝ)..Real.pi-r, f t) +
      (∫ t in Real.pi-r..Real.pi+r, f t) +
      (∫ t in Real.pi+r..phasePeriod, f t) := by
  rw [cycleAvg, mul_div_cancel₀ _ phasePeriod_pos.ne',
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
theorem phase_plateau_lower (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hr : 0 < r) (hπ : r ≤ Real.pi) (hc : ∀ t, |t-Real.pi| ≤ r → f t = 1) :
    2*r ≤ phasePeriod * cycleAvg phasePeriod f := by
  have hl := intervalIntegral.integral_nonneg_of_forall (μ := volume) (sub_nonneg.mpr hπ) hn
  have hm : (∫ t in Real.pi-r..Real.pi+r, f t) = 2*r := by
    have h : Set.EqOn f (fun _ => (1 : ℝ)) (Set.uIcc (Real.pi-r) (Real.pi+r)) := by
      rw [Set.uIcc_of_le (by linarith : Real.pi-r ≤ Real.pi+r)]
      intro x hx
      exact hc x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hu := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    (show Real.pi+r ≤ phasePeriod by unfold phasePeriod; linarith) hn
  rw [phase_split hf r, hm]
  linarith
theorem phase_support_upper (hf : Continuous f) (hb : ∀ t, f t ≤ 1)
    (hR : 0 < R) (hπ : R ≤ Real.pi)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) phasePeriod, R ≤ |t-Real.pi| → f t = 0) :
    phasePeriod * cycleAvg phasePeriod f ≤ 2*R := by
  have hl : (∫ t in (0 : ℝ)..Real.pi-R, f t) = 0 := by
    have h : Set.EqOn f (fun _ => (0 : ℝ)) (Set.uIcc 0 (Real.pi-R)) := by
      rw [Set.uIcc_of_le (sub_nonneg.mpr hπ)]
      intro x hx
      apply hc x
      · exact ⟨hx.1, by unfold phasePeriod; linarith [hx.2]⟩
      · exact le_trans (by linarith [hx.2]) (neg_le_abs (x-Real.pi))
    rw [intervalIntegral.integral_congr h]
    simp
  have hu : (∫ t in Real.pi+R..phasePeriod, f t) = 0 := by
    have h : Set.EqOn f (fun _ => (0 : ℝ)) (Set.uIcc (Real.pi+R) phasePeriod) := by
      rw [Set.uIcc_of_le (by unfold phasePeriod; linarith : Real.pi+R ≤ phasePeriod)]
      intro x hx
      apply hc x
      · exact ⟨by linarith [hx.1], hx.2⟩
      · exact le_trans (by linarith [hx.1]) (le_abs_self (x-Real.pi))
    rw [intervalIntegral.integral_congr h]
    simp
  have hm := intervalIntegral.integral_mono_on (μ := volume)
    (show Real.pi-R ≤ Real.pi+R by linarith) (hf.intervalIntegrable _ _)
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _) (fun t _ => hb t)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  rw [phase_split hf R, hl, hu]
  linarith
end Pulses
section PulseMass
variable {ρ μ : ℝ}
def pulseMean (φ : ℝ → ℝ) := cycleAvg phasePeriod φ
def pulseRate (φ : ℝ → ℝ) (t : ℝ) := φ t / pulseMean φ
structure Pulse (ρ μ : ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  per : Periodic φ phasePeriod
  nonneg : ∀ t, 0 ≤ φ t
  bounded : ∀ t, φ t ≤ 1
  pos : 0 < pulseMean φ
  small : pulseMean φ ≤ μ
  transfer : ∀ B : ℝ → ℝ, Continuous B → (∀ t, B t ≤ 1) →
    (∀ t, φ t = 1 → B t = 0) → cycleAvg phasePeriod (fun t => B t * pulseRate φ t) ≤ ρ
theorem pulse_exists (hρ : 0 < ρ) (hμ : 0 < μ) : ∃ φ, Pulse ρ μ φ := by
  let R := min Real.pi (Real.pi * μ)
  let r := R/(1+ρ)
  have hR : 0 < R := by unfold R; positivity
  have hπ : R ≤ Real.pi := min_le_left _ _
  have hRμ : R ≤ Real.pi*μ := min_le_right _ _
  have hr : 0 < r := by unfold r; positivity
  have hrR : r < R := (div_lt_iff₀ (by positivity : (0 : ℝ) < 1+ρ)).mpr (by nlinarith)
  have heq : R = r*(1+ρ) := by unfold r; rw [div_mul_cancel₀ _ (by positivity : 1+ρ ≠ 0)]
  let φ := smoothPulse r R
  have hs : ContDiff ℝ ∞ φ := smoothPulse_reg r R
  have h0 : ∀ t, 0 ≤ φ t := fun _ => Real.smoothTransition.nonneg _
  have h1 : ∀ t, φ t ≤ 1 := fun _ => Real.smoothTransition.le_one _
  have hplateau : ∀ t, |t-Real.pi| ≤ r → φ t = 1 :=
    fun _ => smoothPulse_core hr hrR hπ
  have hl : 2*r ≤ phasePeriod * pulseMean φ :=
    phase_plateau_lower hs.continuous h0 hr (hrR.le.trans hπ) hplateau
  have hu : phasePeriod * pulseMean φ ≤ 2*R :=
    phase_support_upper hs.continuous h1 hR hπ (fun _ => smoothPulse_off hr hrR hπ)
  have hpos : 0 < pulseMean φ := pos_of_mul_pos_right (by linarith : 0 < phasePeriod*pulseMean φ)
    phasePeriod_pos.le
  refine ⟨φ, hs, smoothPulse_per _ _, h0, h1, hpos, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ phasePeriod_pos).mp
    exact hu.trans (by unfold phasePeriod; linarith)
  · intro B hB hb hzero
    have hc : Continuous (fun t => B t * φ t) := hB.mul hs.continuous
    have hsub : Continuous (fun t => φ t - B t*φ t) := hs.continuous.sub hc
    have hsmall := phase_plateau_lower hsub
      (fun t => sub_nonneg.mpr (mul_le_of_le_one_left (h0 t) (hb t)))
      hr (hrR.le.trans hπ) (fun t ht => by rw [hzero t (hplateau t ht), hplateau t ht]; ring)
    rw [cycleAvg_sub phasePeriod hs.continuous hc] at hsmall
    change 2*r ≤ phasePeriod * (pulseMean φ - _) at hsmall
    have hrho := mul_le_mul_of_nonneg_left hl hρ.le
    have haux : cycleAvg phasePeriod (fun t => B t * φ t) ≤ ρ * pulseMean φ := by
      apply (mul_le_mul_iff_right₀ phasePeriod_pos).mp
      linarith only [hsmall, hrho, hu, heq]
    unfold pulseRate
    simp_rw [← mul_div_assoc]
    rw [cycleAvg_div]
    exact (div_le_iff₀ hpos).mpr haux
theorem Pulse.rate_mean {φ : ℝ → ℝ} (H : Pulse ρ μ φ) :
    cycleAvg phasePeriod (pulseRate φ) = 1 := by
  unfold pulseRate
  rw [cycleAvg_div]
  exact div_self H.pos.ne'
theorem Pulse.rate_nonneg {φ : ℝ → ℝ} (H : Pulse ρ μ φ) (t : ℝ) : 0 ≤ pulseRate φ t :=
  div_nonneg (H.nonneg t) H.pos.le
theorem Pulse.rate_cont {φ : ℝ → ℝ} (H : Pulse ρ μ φ) : Continuous (pulseRate φ) :=
  H.smooth.continuous.div_const _
end PulseMass
section FastGeometry
variable {μ ρ A y b : ℝ} {φ : ℝ → ℝ}
def offCone (x : ℝ) := min 1 (max 0 (20*|x-1/2| - 1))
theorem offCone_cont : Continuous offCone := by unfold offCone; fun_prop
theorem offCone_nonneg (x : ℝ) : 0 ≤ offCone x :=
  le_min zero_le_one (le_max_left _ _)
theorem offCone_le_one (x : ℝ) : offCone x ≤ 1 := min_le_left _ _
theorem offCone_eq_zero {x y : ℝ} (hy : 0 < y) (h : 20*|x-y/2| ≤ y) :
    offCone (x/y) = 0 := by
  have he : 20*|x/y-1/2| ≤ 1 := by
    rw [show x/y-1/2 = (x-y/2)/y by field_simp, abs_div, abs_of_pos hy,
      ← mul_div_assoc, div_le_iff₀ hy, one_mul]
    exact h
  unfold offCone
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]
def fastWave (A : ℝ) (φ : ℝ → ℝ) (x : ℝ) := A * (φ x - pulseMean φ)
def fastSpeed (A Q : ℝ) (φ : ℝ → ℝ) := -Q / (A * pulseMean φ)
structure FastShape (s d μ ρ A : ℝ) (φ : ℝ → ℝ) : Prop where
  gap : 0 < μ
  thin : 128*μ ≤ s
  room : |d| + 16*μ ≤ s
  target : |d+A-s/2| ≤ μ
  amp_ne : A ≠ 0
  pulse : Pulse ρ (μ / |A|) φ
def FastNear (s d μ y b : ℝ) : Prop := |y-s| ≤ μ ∧ |b-d| ≤ μ
theorem fastShape_exists (hs : |d| < s) (hρ : 0 < ρ) :
    ∃ μ A φ, FastShape s d μ ρ A φ := by
  let μ := min ((s-|d|)/16) (s/128)
  have hμ : 0 < μ := by
    have hs' : 0 < s := (abs_nonneg _).trans_lt hs
    unfold μ
    exact lt_min (by linarith) (by linarith)
  have hroom : |d| + 16*μ ≤ s := by linarith [show μ ≤ (s-|d|)/16 from min_le_left _ _]
  have hthin : 128*μ ≤ s := by linarith [show μ ≤ s/128 from min_le_right _ _]
  obtain ⟨A, hn, ht⟩ : ∃ A : ℝ, A ≠ 0 ∧ |d+A-s/2| ≤ μ := by
    by_cases he : d = s/2
    · refine ⟨μ, hμ.ne', ?_⟩
      rw [he, add_sub_cancel_left, abs_of_pos hμ]
    · exact ⟨s/2-d, sub_ne_zero.mpr (Ne.symm he), by rw [add_sub_cancel, sub_self, abs_zero]; exact hμ.le⟩
  obtain ⟨φ, hp⟩ := pulse_exists hρ (div_pos hμ (abs_pos.mpr hn))
  exact ⟨μ, A, φ, hμ, hthin, hroom, ht, hn, hp⟩
theorem fastNear_eventually (s d : ℝ) (hμ : 0 < μ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (s,d), FastNear s d μ z.1 z.2 := by
  have h : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,d), |z.1-s| < μ ∧ |z.2-d| < μ := by
    refine Filter.Eventually.and ?_ ?_
    all_goals
      apply ContinuousAt.eventually_lt
      · fun_prop
      · fun_prop
      · simpa using hμ
  exact h.mono fun _ hz => ⟨hz.1.le, hz.2.le⟩
namespace FastShape
variable (H : FastShape s d μ ρ A φ)
include H
theorem pos : 0 < s := by linarith [H.gap, H.thin]
theorem shift : |A| * pulseMean φ ≤ μ :=
  (mul_comm _ _).trans_le ((le_div_iff₀ (abs_pos.mpr H.amp_ne)).mp H.pulse.small)
theorem smooth : ContDiff ℝ ∞ (fastWave A φ) := by
  have h := H.pulse.smooth
  unfold fastWave
  fun_prop
theorem per : Periodic (fastWave A φ) phasePeriod := by
  intro x
  unfold fastWave
  rw [H.pulse.per x]
theorem mean : cycleAvg phasePeriod (fastWave A φ) = 0 := by
  unfold fastWave
  rw [cycleAvg_const_mul, cycleAvg_sub phasePeriod H.pulse.smooth.continuous continuous_const,
    cycleAvg_const phasePeriod_pos.ne']
  unfold pulseMean
  ring
theorem total_mean (b r : ℝ) : cycleAvg phasePeriod (totalD b r (fastWave A φ)) = b := by
  have he : Continuous (fun t => r * fastWave A φ t) := continuous_const.mul H.smooth.continuous
  unfold totalD
  rw [cycleAvg_add phasePeriod continuous_const he, cycleAvg_const phasePeriod_pos.ne',
    cycleAvg_const_mul, H.mean]
  ring
theorem rate_identity (Q t : ℝ) :
    Q + -fastSpeed A Q φ * fastWave A φ t = Q * pulseRate φ t := by
  have ha := H.amp_ne
  have hm := H.pulse.pos
  unfold fastSpeed fastWave pulseRate
  field_simp
  ring
theorem speed_ne (hQ : 0 < Q) : fastSpeed A Q φ ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr hQ.ne') (mul_ne_zero H.amp_ne H.pulse.pos.ne')
theorem total_bound {r : ℝ} (hn : FastNear s d μ y b) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) : |totalD b r (fastWave A φ) t| ≤ s-14*μ := by
  have hc : |d+A| ≤ s-16*μ := by
    have he := H.target
    have hz := (abs_sub_abs_le_abs_sub (d+A) (s/2)).trans he
    rw [abs_of_pos (half_pos H.pos)] at hz
    linarith [H.thin, H.gap]
  have h0 := H.pulse.nonneg t
  have h1 := H.pulse.bounded t
  have hrφ : 0 ≤ r*φ t := mul_nonneg hr.1 h0
  have hrφ' : r*φ t ≤ 1 := (mul_le_of_le_one_left h0 hr.2).trans h1
  have hd : |(1-r*φ t)*d + (r*φ t)*(d+A)| ≤ s-16*μ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hrφ, abs_of_nonneg (sub_nonneg.mpr hrφ')]
    linarith [mul_le_mul_of_nonneg_left hc hrφ,
      mul_le_mul_of_nonneg_left H.room (sub_nonneg.mpr hrφ')]
  have hm : |r*(A*pulseMean φ)| ≤ μ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_pos H.pulse.pos]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) H.pulse.pos.le) hr.2).trans H.shift
  rw [show totalD b r (fastWave A φ) t =
    ((1-r*φ t)*d + (r*φ t)*(d+A)) + (b-d) - r*(A*pulseMean φ)
      by unfold totalD fastWave; ring]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hd hn.2))
    hm).trans (by linarith [H.gap]))
theorem plateau {t U : ℝ} (hn : FastNear s d μ y b) (hU : |U| ≤ μ) (ht : φ t = 1) :
    offCone (totalD b 1 (fastWave A φ) t / (y+U)) = 0 := by
  have hy := abs_le.mp hn.1
  have hb := abs_le.mp hn.2
  have hu := abs_le.mp hU
  have hp := abs_le.mp H.target
  have hm : |A*pulseMean φ| ≤ μ := by
    rw [abs_mul, abs_of_pos H.pulse.pos]
    exact H.shift
  have hm' := abs_le.mp hm
  have hs : 0 < y+U := by linarith [H.thin, H.gap, hy.1, hu.1]
  apply offCone_eq_zero hs
  have hz : |totalD b 1 (fastWave A φ) t - (y+U)/2| ≤ 4*μ := by
    unfold totalD fastWave
    rw [ht, abs_le]
    constructor <;> linarith [hy.1, hy.2, hb.1, hb.2, hu.1, hu.2, hp.1, hp.2, hm'.1, hm'.2]
  linarith [H.thin, H.gap, hy.1, hu.1]
end FastShape
end FastGeometry
section FastSize
variable {μ ρ A B η y b : ℝ} {φ : ℝ → ℝ}
def fastBudget (s B : ℝ) := (1+2*s)*(B+2*s*B)
structure FastData (s d μ ρ A B η Q : ℝ) (φ : ℝ → ℝ) : Prop where
  shape : FastShape s d μ ρ A φ
  tol : 0 < ρ
  bound : ∀ t, |deriv (fastWave A φ) t| ≤ B
  amp_pos : 0 < η
  amp_gap : η ≤ μ
  amp_small : η ≤ 1/8
  amp_weight : η ≤ ρ*(s/2)^2
  size_pos : 0 < Q
  rapid : s*B ≤ |fastSpeed A Q φ| * η
  cost : fastBudget s B ≤ ρ*Q
theorem periodic_deriv_bounded {v : ℝ → ℝ} (hp : Periodic v phasePeriod)
    (hv : ContDiff ℝ ∞ v) : ∃ B : ℝ, ∀ t, |deriv v t| ≤ B := by
  have h : Periodic (fun x => |deriv v x|) phasePeriod := (periodic_deriv hp).comp abs
  have hcompact := h.compact_of_continuous phasePeriod_pos.ne' (hv.continuous_deriv (by simp)).abs
  obtain ⟨B, _, hb⟩ := hcompact.exists_isGreatest (Set.range_nonempty _)
  exact ⟨B, fun t => hb (Set.mem_range_self t)⟩
theorem fastData_exists (hs : |d| < s) (hρ : 0 < ρ) :
    ∃ μ A B η Q φ, FastData s d μ ρ A B η Q φ := by
  obtain ⟨μ, A, φ, h⟩ := fastShape_exists hs hρ
  obtain ⟨B, hB⟩ := periodic_deriv_bounded h.per h.smooth
  let η := min μ (min (1/8) (ρ*(s/2)^2))
  have hs' := h.pos
  have hμ := h.gap
  have hη : 0 < η := by unfold η; positivity
  let L := s*B*|A*pulseMean φ|/η
  let M := fastBudget s B/ρ
  let Q := max 1 (max L M)
  have hQ : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL : L ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hM : M ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨μ, A, B, η, Q, φ, h, hρ, hB, hη, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    hQ, ?_, ?_⟩
  · have hn := abs_pos.mpr (mul_ne_zero h.amp_ne h.pulse.pos.ne')
    rw [fastSpeed, abs_div, abs_neg, abs_of_pos hQ, div_mul_eq_mul_div, le_div_iff₀ hn]
    exact (div_le_iff₀ hη).mp hL
  · rw [mul_comm]
    exact (div_le_iff₀ hρ).mp hM
theorem totalD_reg {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (b r : ℝ) :
    ContDiff ℝ ∞ (totalD b r v) := by unfold totalD; fun_prop
theorem totalD_per {v : ℝ → ℝ} (hv : Periodic v T) (b r : ℝ) :
    Periodic (totalD b r v) T := fun x => by unfold totalD; rw [hv x]
theorem totalD_deriv {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (b r t : ℝ) :
    deriv (totalD b r v) t = r * deriv v t :=
  ((((hv.differentiable (by simp)) t).hasDerivAt.const_mul r).const_add b).deriv
namespace FastData
variable (H : FastData s d μ ρ A B η Q φ)
include H
theorem speed_ne : fastSpeed A Q φ ≠ 0 := H.shape.speed_ne H.size_pos
theorem level_one (hn : FastNear s d μ y b) : 1 ≤ level y := by
  unfold level
  linarith [(abs_le.mp hn.1).1, H.shape.thin, H.shape.gap]
theorem deriv_D {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (b t : ℝ) :
    |deriv (totalD b r (fastWave A φ)) t| ≤ B := by
  rw [totalD_deriv H.shape.smooth, abs_mul, abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (H.bound t)
theorem driver_bound {r : ℝ} (hn : FastNear s d μ y b) (hr : r ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    |deriv (waveDriver b (totalD b r (fastWave A φ))) t| ≤ s*B/2 := by
  rw [waveDriver_deriv _ ((totalD_reg H.shape.smooth _ _).differentiable (by simp)),
    abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul ((H.shape.total_bound hn hr t).trans (by linarith [H.shape.gap]))
    (H.deriv_D hr b t) (abs_nonneg _) H.shape.pos.le
theorem solution {r : ℝ} (hn : FastNear s d μ y b) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    CellSolution (level y) (fastSpeed A Q φ) phasePeriod
      (waveDriver b (totalD b r (fastWave A φ))) (waveOsc y b (fastSpeed A Q φ) r (fastWave A φ)) ∧
      ∀ t, |waveOsc y b (fastSpeed A Q φ) r (fastWave A φ) t| ≤ η := by
  have ha : 0 < level y := lt_of_lt_of_le zero_lt_one (H.level_one hn)
  have hh := waveDriver_reg b (totalD_reg H.shape.smooth b r)
  have hp := waveDriver_per b (totalD_per H.shape.per b r)
  have hz := selectedCell_spec (b := η/2) ha H.speed_ne phasePeriod_pos.ne' hh hp
    (fun t => by
      have hs := linearSlope_fast_bound ha.ne' H.speed_ne phasePeriod_pos.ne'
        (hh.differentiable (by simp)) hp (H.driver_bound hn hr) t
      rw [abs_mul] at hs
      apply (mul_le_mul_iff_right₀ (abs_pos.mpr H.speed_ne)).mp
      exact hs.trans (by linarith [H.rapid]))
    (by linarith [H.amp_small, H.level_one hn])
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hz
  exact hz
theorem S_bounds {r : ℝ} (hn : FastNear s d μ y b) (hr : r ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    s/2 ≤ y+waveOsc y b (fastSpeed A Q φ) r (fastWave A φ) t ∧
      y+waveOsc y b (fastSpeed A Q φ) r (fastWave A φ) t ≤ 2*s := by
  have h := abs_le.mp ((H.solution hn hr).2 t)
  have hy := abs_le.mp hn.1
  constructor <;> linarith [H.shape.thin, H.shape.gap, H.amp_gap, h.1, h.2, hy.1, hy.2]
theorem osc_deriv {r : ℝ} (hn : FastNear s d μ y b) (hr : r ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    |deriv (waveOsc y b (fastSpeed A Q φ) r (fastWave A φ)) t| ≤ 2*s*B := by
  have h := H.solution hn hr
  have ha := H.level_one hn
  have he := h.1.deriv_bound (lt_of_lt_of_le zero_lt_one ha) phasePeriod_pos.ne'
    (H.driver_bound hn hr) (fun x => (h.2 x).trans (by linarith [H.amp_small])) t
  exact (le_mul_of_one_le_left (abs_nonneg _) ha).trans (he.trans (by linarith))
theorem valid (hn : FastNear s d μ y b) :
    ValidWave y b (fastSpeed A Q φ) (fastWave A φ) := by
  refine ⟨H.speed_ne, H.shape.smooth, H.shape.per, H.shape.mean, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact (H.solution hn hr).1.to_profile H.speed_ne phasePeriod_pos.ne'
      (totalD_per H.shape.per b r) (totalD_reg H.shape.smooth b r) (H.shape.total_mean b r)
  · exact fun _ hr => (H.solution hn hr).1.reg
  · exact fun _ hr t => ((H.solution hn hr).2 t).trans (by linarith [H.amp_small, H.level_one hn])
  · intro r hr t
    have h := (H.solution hn hr).2 t
    linarith [H.shape.total_bound hn hr t, H.shape.gap, H.amp_gap, (abs_le.mp hn.1).1,
      (abs_le.mp h).1]
end FastData
end FastSize
def waveRaw (s d c Q : ℝ) (v : ℝ → ℝ) (x : ℝ) := |Q + waveError s d c v x|
def waveBad (s d c Q : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  offCone (totalD d 1 v x / (s + waveOsc s d c 1 v x)) * waveWeighted s d c Q v x
def fastWeight (s : ℝ) := 1+1/(s/2)
theorem fastWeight_pos (hs : 0 < s) : 0 < fastWeight s := by unfold fastWeight; positivity
theorem weight_bound {S : ℝ} (hs : 0 < s) (hS : s/2 ≤ S) :
    0 < weight S ∧ weight S ≤ fastWeight s := by
  have hpos := (half_pos hs).trans_le hS
  unfold weight fastWeight
  exact ⟨by positivity, add_le_add_right (one_div_le_one_div_of_le (half_pos hs) hS) _⟩
theorem weight_close {u y ρ : ℝ} (hs : 0 < s) (hy : s/2 ≤ y) (hu : s/2 ≤ y+u)
    (hρ : 0 < ρ) (he : |u| ≤ ρ*(s/2)^2) : |weight (y+u) - weight y| ≤ ρ := by
  have hy' := (half_pos hs).trans_le hy
  have hu' := (half_pos hs).trans_le hu
  rw [show weight (y+u) - weight y = -u/(y*(y+u)) by unfold weight; field_simp; ring,
    abs_div, abs_neg, abs_of_pos (mul_pos hy' hu'), div_le_iff₀ (mul_pos hy' hu')]
  rw [sq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul hy hu (half_pos hs).le hy'.le) hρ.le)
theorem upper_cutoff : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
namespace FastData
variable {μ ρ A B η y b : ℝ} {φ : ℝ → ℝ} (H : FastData s d μ ρ A B η Q φ)
include H
theorem S_positive (hn : FastNear s d μ y b) (t : ℝ) :
    0 < y+waveOsc y b (fastSpeed A Q φ) 1 (fastWave A φ) t :=
  (half_pos H.shape.pos).trans_le (H.S_bounds hn upper_cutoff t).1
theorem expense_bound (hn : FastNear s d μ y b) (t : ℝ) :
    waveExpense y b (fastSpeed A Q φ) (fastWave A φ) t ≤ ρ*Q := by
  have hs := H.S_bounds hn upper_cutoff t
  have h1 := (abs_of_pos (H.S_positive hn t)).trans_le hs.2
  have h2 := (H.shape.total_bound hn upper_cutoff t).trans (show s-14*μ ≤ 2*s by
    linarith [H.shape.gap, H.shape.pos])
  refine (waveCost_bound h1 h2 (add_le_add (H.osc_deriv hn upper_cutoff t)
    (H.deriv_D upper_cutoff b t))).trans ?_
  rw [add_comm (2*s*B)]
  exact H.cost
theorem error_bound (hn : FastNear s d μ y b) (t : ℝ) :
    |Q + waveError y b (fastSpeed A Q φ) (fastWave A φ) t - Q*pulseRate φ t| ≤ ρ*Q := by
  let u := waveOsc y b (fastSpeed A Q φ) 1 (fastWave A φ)
  let D := totalD b 1 (fastWave A φ)
  have hs := H.S_bounds hn upper_cutoff t
  have hcoef : |1-(y+u t)/2| ≤ 1+2*s := by
    apply (abs_sub _ _).trans
    rw [abs_one, abs_div, abs_of_pos (H.S_positive hn t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hs.2, H.shape.pos]
  have h1 : |(1-(y+u t)/2)*deriv D t| ≤ (1+2*s)*B := by
    rw [abs_mul]
    exact mul_le_mul hcoef (H.deriv_D upper_cutoff b t) (abs_nonneg _) ((abs_nonneg _).trans hcoef)
  have h2 : |D t*deriv u t/2| ≤ (1+2*s)*(2*s*B) := by
    have hD : |D t| ≤ 2*(1+2*s) := (H.shape.total_bound hn upper_cutoff t).trans
      (by linarith [H.shape.pos, H.shape.gap])
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul hD (H.osc_deriv hn upper_cutoff t) (abs_nonneg _) ((abs_nonneg _).trans hD)
    change |D t| * |deriv u t| ≤ _ at h
    linarith
  have hd : D t - b = fastWave A φ t := by unfold D totalD; ring
  rw [← H.shape.rate_identity Q t]
  change |Q + (-fastSpeed A Q φ*(D t-b) - (1-(y+u t)/2)*deriv D t - D t*deriv u t/2) -
    (Q + -fastSpeed A Q φ*fastWave A φ t)| ≤ _
  rw [hd, show Q + (-fastSpeed A Q φ*fastWave A φ t - (1-(y+u t)/2)*deriv D t - D t*deriv u t/2)
      - (Q + -fastSpeed A Q φ*fastWave A φ t) =
      -((1-(y+u t)/2)*deriv D t + D t*deriv u t/2) by ring, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← mul_add]
  exact H.cost
theorem raw_pointwise (hn : FastNear s d μ y b) (t : ℝ) :
    |waveRaw y b (fastSpeed A Q φ) Q (fastWave A φ) t / Q - pulseRate φ t| ≤ ρ := by
  have h := (abs_abs_sub_abs_le_abs_sub _ _).trans (H.error_bound hn t)
  rw [abs_of_nonneg (mul_nonneg H.size_pos.le (H.shape.pulse.rate_nonneg t))] at h
  unfold waveRaw
  rw [div_sub' H.size_pos.ne', abs_div, abs_of_pos H.size_pos, div_le_iff₀ H.size_pos]
  exact h
theorem weight_pointwise (hn : FastNear s d μ y b) (t : ℝ) :
    |weight (y+waveOsc y b (fastSpeed A Q φ) 1 (fastWave A φ) t) - weight y| ≤ ρ := by
  have hy : s/2 ≤ y := by linarith [H.shape.thin, (abs_le.mp hn.1).1, H.shape.gap]
  exact weight_close H.shape.pos hy (H.S_bounds hn upper_cutoff t).1 H.tol
    (((H.solution hn upper_cutoff).2 t).trans H.amp_weight)
end FastData
section Transfer
variable {ρ C W : ℝ} {χ U w B : ℝ → ℝ}
theorem phase_error_bound (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, |f x| ≤ g x) : |cycleAvg phasePeriod f| ≤ cycleAvg phasePeriod g := by
  rw [abs_le]
  refine ⟨?_, cycleAvg_mono phasePeriod_pos hf hg (fun x => (abs_le.mp (he x)).2)⟩
  have h := cycleAvg_mono phasePeriod_pos (f := fun x => -g x) hg.neg hf
    (fun x => (abs_le.mp (he x)).1)
  unfold cycleAvg at h ⊢
  rwa [intervalIntegral.integral_neg, neg_div] at h
theorem phase_raw_estimate (hu : Continuous U) (hχ : Continuous χ)
    (hm : cycleAvg phasePeriod χ = 1) (he : ∀ x, |U x-χ x| ≤ ρ) :
    |cycleAvg phasePeriod U - 1| ≤ ρ := by
  rw [← hm, ← cycleAvg_sub phasePeriod hu hχ]
  exact cycleAvg_abs_bound phasePeriod_pos he
theorem phase_weight_estimate (hu : Continuous U) (hχ : Continuous χ)
    (hm : cycleAvg phasePeriod χ = 1) (hn : ∀ x, 0 ≤ χ x) (he : ∀ x, |U x-χ x| ≤ ρ)
    (hw : Continuous w) (hb : ∀ x, 0 < w x ∧ w x ≤ C) (hd : ∀ x, |w x-W| ≤ ρ) :
    |cycleAvg phasePeriod (fun x => w x * U x) - W| ≤ C*ρ + ρ := by
  have h1 : Continuous (fun x => w x * U x) := hw.mul hu
  have h2 : Continuous (fun x => W * χ x) := continuous_const.mul hχ
  have h3 : Continuous (fun x => ρ * χ x) := continuous_const.mul hχ
  have haux : ∀ x, |w x*U x - W*χ x| ≤ C*ρ + ρ*χ x := by
    intro x
    rw [show w x*U x - W*χ x = w x*(U x-χ x)+(w x-W)*χ x by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (hb x).1, abs_of_nonneg (hn x)]
    exact add_le_add (mul_le_mul (hb x).2 (he x) (abs_nonneg _) ((hb x).1.le.trans (hb x).2))
      (mul_le_mul_of_nonneg_right (hd x) (hn x))
  have hh := phase_error_bound (f := fun x => w x*U x - W*χ x)
    (g := fun x => C*ρ + ρ*χ x) (h1.sub h2) (continuous_const.add h3) haux
  rw [cycleAvg_sub phasePeriod h1 h2, cycleAvg_const_mul, hm, mul_one,
    cycleAvg_add phasePeriod continuous_const h3, cycleAvg_const phasePeriod_pos.ne',
    cycleAvg_const_mul, hm, mul_one] at hh
  exact hh
theorem phase_bad_estimate (hρ : 0 < ρ) (hu : Continuous U) (hχ : Continuous χ)
    (hn : ∀ x, 0 ≤ χ x) (he : ∀ x, |U x-χ x| ≤ ρ)
    (hw : Continuous w) (hb : ∀ x, 0 < w x ∧ w x ≤ C)
    (hB : Continuous B) (h0 : ∀ x, 0 ≤ B x) (h1 : ∀ x, B x ≤ 1)
    (ht : cycleAvg phasePeriod (fun x => B x * χ x) ≤ ρ) :
    cycleAvg phasePeriod (fun x => B x * (w x * U x)) ≤ 2*C*ρ := by
  have hc : Continuous (fun x => B x * χ x) := hB.mul hχ
  have hg : Continuous (fun x => C * (B x * χ x)) := continuous_const.mul hc
  have haux : ∀ x, B x*(w x*U x) ≤ C*ρ + C*(B x*χ x) := by
    intro x
    have hC := (hb x).1.le.trans (hb x).2
    have hx : U x ≤ ρ+χ x := sub_le_iff_le_add.mp ((le_abs_self _).trans (he x))
    have hy := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hx (hb x).1.le).trans
      (mul_le_mul_of_nonneg_right (hb x).2 (add_nonneg hρ.le (hn x)))) (h0 x)
    linarith [mul_le_mul_of_nonneg_right (h1 x) (mul_nonneg hC hρ.le)]
  have hmono := cycleAvg_mono phasePeriod_pos (f := fun x => B x*(w x*U x))
    (g := fun x => C*ρ+C*(B x*χ x)) (hB.mul (hw.mul hu)) (continuous_const.add hg) haux
  rw [cycleAvg_add phasePeriod continuous_const hg, cycleAvg_const phasePeriod_pos.ne',
    cycleAvg_const_mul] at hmono
  exact hmono.trans (by
    linarith [mul_le_mul_of_nonneg_left ht ((hb 0).1.le.trans (hb 0).2)])
end Transfer
section FastTransfer
variable {μ ρ A B η y b ζ : ℝ} {φ : ℝ → ℝ}
theorem FastData.performance (H : FastData s d μ ρ A B η Q φ)
    (hn : FastNear s d μ y b) (ht : 4*(fastWeight s+1)*ρ = ζ) :
    |cycleAvg phasePeriod (waveRaw y b (fastSpeed A Q φ) Q (fastWave A φ)) / Q - 1| +
    |cycleAvg phasePeriod (waveWeighted y b (fastSpeed A Q φ) Q (fastWave A φ)) / Q - weight y| < ζ ∧
    (cycleAvg phasePeriod (waveBad y b (fastSpeed A Q φ) Q (fastWave A φ)) +
      cycleAvg phasePeriod (waveExpense y b (fastSpeed A Q φ) (fastWave A φ))) / Q < ζ := by
  let v := fastWave A φ
  let c := fastSpeed A Q φ
  let S (x : ℝ) := y + waveOsc y b c 1 v x
  let D := totalD b 1 v
  let U (x : ℝ) := waveRaw y b c Q v x / Q
  let w (x : ℝ) := weight (S x)
  let G (x : ℝ) := offCone (D x / S x)
  have P : PeriodicProfile y b c phasePeriod (waveOsc y b c 1 v) D :=
    (H.valid hn).profile 1 upper_cutoff
  have hS : Continuous S := continuous_const.add P.osc_reg.continuous
  have hSpos : ∀ x, 0 < S x := H.S_positive hn
  have hU : Continuous U :=
    ((continuous_const.add P.error_continuous).abs).div_const Q
  have hw : Continuous w :=
    continuous_const.add (continuous_const.div hS (fun x => (hSpos x).ne'))
  have hG : Continuous G := offCone_cont.comp
    (P.dif_reg.continuous.div hS (fun x => (hSpos x).ne'))
  have hb : ∀ x, 0 < w x ∧ w x ≤ fastWeight s :=
    fun x => weight_bound H.shape.pos (H.S_bounds hn upper_cutoff x).1
  have he : ∀ x, |U x - pulseRate φ x| ≤ ρ := H.raw_pointwise hn
  have hd : ∀ x, |w x - weight y| ≤ ρ := H.weight_pointwise hn
  have hp := H.shape.pulse
  have hg : cycleAvg phasePeriod (fun t => G t * pulseRate φ t) ≤ ρ :=
    hp.transfer G hG (fun _ => offCone_le_one _)
      (fun t hx => H.shape.plateau hn (((H.solution hn upper_cutoff).2 t).trans H.amp_gap) hx)
  have h1 := phase_raw_estimate hU hp.rate_cont hp.rate_mean he
  have h2 := phase_weight_estimate hU hp.rate_cont hp.rate_mean hp.rate_nonneg he hw hb hd
  have h3 := phase_bad_estimate H.tol hU hp.rate_cont hp.rate_nonneg he hw hb hG
    (fun _ => offCone_nonneg _) (fun _ => offCone_le_one _) hg
  have h4 : cycleAvg phasePeriod (waveExpense y b c v) / Q ≤ ρ := by
    apply (div_le_iff₀ H.size_pos).mpr
    apply le_trans (le_abs_self _)
    apply cycleAvg_abs_bound phasePeriod_pos
    intro t
    rw [abs_of_nonneg (show 0 ≤ waveExpense _ _ _ _ _ from waveCost_nonneg _ _ _ _)]
    exact H.expense_bound hn t
  have hwU : (fun x => w x * U x) = (fun x => waveWeighted y b c Q v x / Q) := by
    funext x
    change weight (S x) * (waveRaw y b c Q v x / Q) = weight (S x) * waveRaw y b c Q v x / Q
    rw [mul_div_assoc]
  have hgU : (fun x => G x * (w x * U x)) = (fun x => waveBad y b c Q v x / Q) := by
    funext x
    rw [congrFun hwU x]
    change G x * (waveWeighted y b c Q v x / Q) = G x * waveWeighted y b c Q v x / Q
    rw [mul_div_assoc]
  unfold U at h1
  rw [cycleAvg_div] at h1
  rw [hwU, cycleAvg_div] at h2
  rw [hgU, cycleAvg_div] at h3
  have hpos := mul_pos (fastWeight_pos H.shape.pos) H.tol
  constructor
  · change |cycleAvg phasePeriod (waveRaw y b c Q v) / Q - 1| +
      |cycleAvg phasePeriod (waveWeighted y b c Q v) / Q - weight y| < ζ
    linarith only [h1, h2, ht, hpos, H.tol]
  · change (cycleAvg phasePeriod (waveBad y b c Q v) +
      cycleAvg phasePeriod (waveExpense y b c v)) / Q < ζ
    rw [add_div]
    linarith only [h3, h4, ht, hpos, H.tol]
theorem local_fast_wave {ζ : ℝ} (hs : |d| < s) (hζ : 0 < ζ) :
    ∃ c Q : ℝ, ∃ v : ℝ → ℝ, c ≠ 0 ∧ 0 < Q ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (s,d), ValidWave z.1 z.2 c v ∧
        |cycleAvg phasePeriod (waveRaw z.1 z.2 c Q v) / Q - 1| +
        |cycleAvg phasePeriod (waveWeighted z.1 z.2 c Q v) / Q - weight z.1| < ζ ∧
        (cycleAvg phasePeriod (waveBad z.1 z.2 c Q v) +
          cycleAvg phasePeriod (waveExpense z.1 z.2 c v)) / Q < ζ := by
  let ρ := ζ / (4*(fastWeight s+1))
  have hw := fastWeight_pos ((abs_nonneg _).trans_lt hs)
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨μ, A, B, η, Q, φ, H⟩ := fastData_exists hs hρ
  refine ⟨fastSpeed A Q φ, Q, fastWave A φ, H.speed_ne, H.size_pos, ?_⟩
  filter_upwards [fastNear_eventually s d H.shape.gap] with z hn
  exact ⟨H.valid hn, H.performance hn (mul_div_cancel₀ _ (by positivity))⟩
end FastTransfer
section PhaseAlgebra
open scoped BoundedContinuousFunction
def phaseAlgebra : Subalgebra ℝ (ℝ →ᵇ ℝ) where
  carrier := {v | Periodic (⇑v) phasePeriod}
  zero_mem' := fun _ => rfl
  one_mem' := fun _ => rfl
  add_mem' := fun {_ _} hf hg => Periodic.add hf hg
  mul_mem' := fun {_ _} hf hg => Periodic.mul hf hg
  algebraMap_mem' := fun _ _ => rfl
abbrev Phase := ↥phaseAlgebra
theorem phaseAlgebra_closed : IsClosed (phaseAlgebra : Set (ℝ →ᵇ ℝ)) := by
  change IsClosed {v : ℝ →ᵇ ℝ | ∀ x, v (x+phasePeriod) = v x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_eval_const (x+phasePeriod)) (continuous_eval_const x)
instance phase_complete : CompleteSpace Phase := by
  let : IsClosed (phaseAlgebra : Set (ℝ →ᵇ ℝ)) := phaseAlgebra_closed
  exact IsClosed.completeSpace_coe
namespace Phase
def fn (u : Phase) : ℝ → ℝ := ⇑u.val
theorem per (u : Phase) : Periodic (fn u) phasePeriod := u.property
theorem cont (u : Phase) : Continuous (fn u) := u.val.continuous
def pack (v : ℝ → ℝ) (hc : Continuous v) (hp : Periodic v phasePeriod) : Phase :=
  ⟨⟨⟨v,hc⟩, Metric.isBounded_range_iff.mp (hp.isBounded_of_continuous phasePeriod_pos.ne' hc)⟩, hp⟩
theorem ext {u v : Phase} (h : ∀ x, fn u x = fn v x) : u = v :=
  Subtype.ext (BoundedContinuousFunction.ext h)
theorem eval_bound (u : Phase) (t : ℝ) : |fn u t| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact u.val.norm_coe_le_norm t
theorem norm_le {u : Phase} {B : ℝ} (h : ∀ t, |fn u t| ≤ B) : ‖u‖ ≤ B := by
  change ‖u.val‖ ≤ B
  exact BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x =>
    by rw [Real.norm_eq_abs]; exact h x
def eval (t : ℝ) : Phase →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ t).comp phaseAlgebra.toSubmodule.subtypeL
theorem eval_apply (u : Phase) (t : ℝ) : eval t u = fn u t := rfl
theorem fn_add (u v : Phase) (t : ℝ) : fn (u+v) t = fn u t + fn v t := rfl
theorem fn_sub (u v : Phase) (t : ℝ) : fn (u-v) t = fn u t - fn v t := rfl
theorem fn_smul (u : Phase) (a t : ℝ) : fn (a • u) t = a * fn u t := rfl
theorem fn_mul (u v : Phase) (t : ℝ) : fn (u*v) t = fn u t * fn v t := rfl
end Phase
end PhaseAlgebra
instance phase_space : NormedSpace ℝ Phase := NormedAlgebra.toNormedSpace Phase
section PhaseTranslation
variable {v : ℝ → ℝ} {B : ℝ}
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
theorem translate_remainder (hv : ContDiff ℝ ∞ v) (hB : ∀ t, |deriv (deriv v) t| ≤ B)
    (x h : ℝ) : |v (x+h) - v x - h*deriv v x| ≤ B * |h| * |h| := by
  let g (t : ℝ) := v (x+t*h)
  have hv' := hv.differentiable (by simp)
  have hg : ∀ t, HasDerivAt g (deriv v (x+t*h)*h) t := by
    intro t
    have hd := (((hasDerivAt_id' t).mul_const h).const_add x)
    simpa only [one_mul] using! (hv' _).hasDerivAt.comp t hd
  have hd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope g (a := 0) (b := 1) zero_lt_one
    hd.continuous.continuousOn hd.differentiableOn
  rw [(hg t).deriv] at he
  simp only [g, one_mul, zero_mul, add_zero, sub_zero, div_one] at he
  have h₁ := (contDiff_infty_iff_deriv.mp hv).2.differentiable (by simp)
  have h₂ := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := deriv v) (x := x) (y := x+t*h) (fun z _ => h₁ z)
    (fun z _ => by rw [Real.norm_eq_abs]; exact hB z) (Set.mem_univ _) (Set.mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_mul, abs_of_pos ht.1] at h₂
  have hB0 := (abs_nonneg _).trans (hB x)
  rw [← he, mul_comm h (deriv v x), ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2.le) hB0))
    (abs_nonneg _)
namespace Phase
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
def shift (hv : ContDiff ℝ ∞ v) (hp : Periodic v phasePeriod) (θ : ℝ) : Phase :=
  pack (fun x => v (x+θ)) (hv.continuous.comp (continuous_id.add continuous_const))
    (hp.add_const θ)
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
theorem fn_shift (hv : ContDiff ℝ ∞ v) (hp : Periodic v phasePeriod) (θ x : ℝ) :
    fn (shift hv hp θ) x = v (x+θ) := rfl
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
theorem shift_deriv (hv : ContDiff ℝ ∞ v) (hp : Periodic v phasePeriod) (θ : ℝ) :
    HasDerivAt (shift hv hp)
      (shift (contDiff_infty_iff_deriv.mp hv).2 (periodic_deriv hp) θ) θ := by
  obtain ⟨B, hb⟩ := periodic_deriv_bounded (periodic_deriv hp) (contDiff_infty_iff_deriv.mp hv).2
  apply (hasDerivAt_iff_isLittleO_nhds_zero (f := shift hv hp)
    (f' := shift (contDiff_infty_iff_deriv.mp hv).2 (periodic_deriv hp) θ) (x := θ)).mpr
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0, B*|h| < ε := by
    apply ContinuousAt.eventually_lt
    · fun_prop
    · fun_prop
    · simpa using hε
  filter_upwards [hsmall] with h hh
  rw [Real.norm_eq_abs]
  apply norm_le
  intro t
  rw [fn_sub, fn_sub, fn_smul, fn_shift, fn_shift, fn_shift, ← add_assoc]
  exact (translate_remainder hv hb (t+θ) h).trans (mul_le_mul_of_nonneg_right hh.le (abs_nonneg _))
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
theorem shift_smooth (hv : ContDiff ℝ ∞ v) (hp : Periodic v phasePeriod) :
    ContDiff ℝ ∞ (shift hv hp) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing v with
  | zero =>
    erw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun θ => (shift_deriv hv hp θ).continuousAt
  | succ n ih =>
    erw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun θ => (shift_deriv hv hp θ).differentiableAt, by simp, ?_⟩
    have he : deriv (shift hv hp) =
        shift (contDiff_infty_iff_deriv.mp hv).2 (periodic_deriv hp) :=
      funext fun θ => HasDerivAt.deriv (f := shift hv hp)
        (f' := shift (contDiff_infty_iff_deriv.mp hv).2 (periodic_deriv hp) θ) (x := θ)
        (shift_deriv hv hp θ)
    rw [he]
    exact ih _ _
end Phase
end PhaseTranslation
section LinearCharacterization
variable {a : ℝ} {u V : ℝ → ℝ}
theorem linearSlope_of_potential (ha : a ≠ 0) (hc : c ≠ 0) (hf : Continuous f)
    (hp : Periodic f phasePeriod) (hv : Periodic V phasePeriod)
    (hd : ∀ x, HasDerivAt V (u x) x) (he : ∀ x, a*u x+c*V x = f x) :
    linearSlope a c phasePeriod f = u := by
  have hv' := hv.sub (linearInverse_per ha hc phasePeriod_pos.ne' hf hp)
  have hd' : ∀ x, HasDerivAt (V - linearInverse a c phasePeriod f)
      (u x - linearSlope a c phasePeriod f x) x :=
    fun x => (hd x).sub (linearInverse_deriv ha c phasePeriod x hf)
  have hz : ∀ x, |a*(u x - linearSlope a c phasePeriod f x) +
      c*(V - linearInverse a c phasePeriod f) x| ≤ 0 := by
    intro x
    rw [abs_nonpos_iff, Pi.sub_apply]
    linear_combination he x - slope_algebra ha c phasePeriod f x
  funext x
  have h := periodic_residual_bound phasePeriod_pos.ne' hv' hd' hz x
  rw [abs_nonpos_iff, Pi.sub_apply] at h
  have hvx := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)
  have huh := he x
  rw [hvx] at huh
  apply (mul_left_cancel₀ ha)
  linarith [slope_algebra ha c phasePeriod f x]
theorem linearSlope_add (ha : a ≠ 0) (hc : c ≠ 0) (hf : Continuous f) (hg : Continuous g)
    (hp : Periodic f phasePeriod) (hq : Periodic g phasePeriod) :
    linearSlope a c phasePeriod (f+g) =
      linearSlope a c phasePeriod f + linearSlope a c phasePeriod g := by
  apply linearSlope_of_potential ha hc (hf.add hg) (hp.add hq)
    ((linearInverse_per ha hc phasePeriod_pos.ne' hf hp).add
      (linearInverse_per ha hc phasePeriod_pos.ne' hg hq))
    (fun x => (linearInverse_deriv ha c phasePeriod x hf).add
      (linearInverse_deriv ha c phasePeriod x hg))
  intro x
  simp only [Pi.add_apply]
  linear_combination slope_algebra ha c phasePeriod f x + slope_algebra ha c phasePeriod g x
theorem linearSlope_smul (ha : a ≠ 0) (hc : c ≠ 0) (hf : Continuous f)
    (hp : Periodic f phasePeriod) (r : ℝ) :
    linearSlope a c phasePeriod (r • f) = r • linearSlope a c phasePeriod f := by
  apply linearSlope_of_potential ha hc (continuous_const.mul hf) (hp.smul r)
    ((linearInverse_per ha hc phasePeriod_pos.ne' hf hp).smul r)
    (fun x => (linearInverse_deriv ha c phasePeriod x hf).const_mul r)
  intro x
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  linear_combination r * slope_algebra ha c phasePeriod f x
end LinearCharacterization
section PhaseOperator
variable {a : ℝ}
namespace Phase
def slopeLinear (ha : 0 < a) (hc : c ≠ 0) : Phase →ₗ[ℝ] Phase where
  toFun u := pack (linearSlope a c phasePeriod u.fn)
    (linearSlope_continuous ha.ne' _ _ u.cont)
    (linearSlope_per ha.ne' hc phasePeriod_pos.ne' u.cont u.per)
  map_add' u v := ext fun x => congrFun (linearSlope_add ha.ne' hc u.cont v.cont u.per v.per) x
  map_smul' r u := ext fun x => congrFun (linearSlope_smul ha.ne' hc u.cont u.per r) x
def slope (ha : 0 < a) (hc : c ≠ 0) : Phase →L[ℝ] Phase :=
  LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := Phase) (F := Phase)
    (slopeLinear ha hc) (2/a) (fun (u : Phase) => by
    apply norm_le
    intro t
    have h := linearSlope_bound ha hc phasePeriod_pos.ne' u.cont u.per u.eval_bound t
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    exact h)
end Phase
end PhaseOperator
section AbstractImplicit
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
theorem implicit_fixed_branch {p : E} {u : X} {U : Set X} (G : E × X → X)
    (hG : ContDiff ℝ ∞ G) (hfix : G (p,u) = u) (hU : U ∈ 𝓝 u)
    (hlip : LipschitzOnWith (1/2) (fun x => G (p,x)) U) :
    ∃ f : E → X, ContDiffAt ℝ ∞ f p ∧ f p = u ∧ ∀ᶠ y in 𝓝 p, G (y,f y) = f y := by
  let R (z : E × X) := z.2 - G z
  have hR : ContDiffAt ℝ ∞ R (p,u) := contDiffAt_snd.sub hG.contDiffAt
  let L := fderiv ℝ (fun x => G (p,x)) u
  have hL : ‖L‖ < 1 := (norm_fderiv_le_of_lipschitzOn ℝ hU hlip).trans_lt (by norm_num)
  have hz : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hpart : (fderiv ℝ R (p,u)).comp (ContinuousLinearMap.inr ℝ E X) = 1-L := by
    have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) p u
    have hd := (hR.differentiableAt hz).hasFDerivAt.comp u hi
    have hg : DifferentiableAt ℝ (fun x => G (p,x)) u :=
      ((hG.differentiable hz) (p,u)).comp u hi.differentiableAt
    have hd' := (hasFDerivAt_id (𝕜 := ℝ) u).sub hg.hasFDerivAt
    exact hd.unique hd'
  have inv : ((fderiv ℝ R (p,u)).comp (ContinuousLinearMap.inr ℝ E X)).IsInvertible := by
    rw [hpart]
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ X (Units.oneSub L hL), rfl⟩
  refine ⟨hR.implicitFunction hz inv, hR.contDiffAt_implicitFunction hz inv,
    hR.implicitFunction_apply_self hz inv, ?_⟩
  filter_upwards [hR.eventually_apply_implicitFunction hz inv] with y hy
  unfold R at hy
  rw [hfix, sub_self] at hy
  exact (sub_eq_zero.mp hy).symm
end AbstractImplicit
section Frozen
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem frozenPoly_smooth {X : Type*} [NormedCommRing X] [NormedAlgebra ℝ X]
    (a : ℝ) (L : X →L[ℝ] X) :
    ContDiff ℝ ∞ (fun z : (ℝ × X) × X =>
      L (z.1.2 - (1/4 : ℝ) • (z.2*z.2) - (z.1.1-a) • z.2)) := by
  fun_prop
namespace Phase
variable {a b : ℝ}
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
def frozenRhs (a b : ℝ) (h u : Phase) : Phase :=
  h - (1/4 : ℝ) • (u*u) - (b-a) • u
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
def frozenStep (ha : 0 < a) (hc : c ≠ 0) (z : (ℝ × Phase) × Phase) : Phase :=
  slope ha hc (frozenRhs a z.1.1 z.1.2 z.2)
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem fn_frozenRhs (a b : ℝ) (h u : Phase) (x : ℝ) :
    fn (frozenRhs a b h u) x = cellForcing h.fn u.fn x - (b-a)*u.fn x := by
  unfold frozenRhs
  rw [fn_sub, fn_sub, fn_smul, fn_mul, fn_smul]
  unfold cellForcing
  ring
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem fn_frozenStep_base (ha : 0 < a) (hc : c ≠ 0) (h u : Phase) :
    fn (frozenStep ha hc ((a,h),u)) = cellStep a c phasePeriod h.fn u.fn := by
  have he : fn (frozenRhs a a h u) = cellForcing h.fn u.fn := by
    funext x
    rw [fn_frozenRhs, sub_self, zero_mul, sub_zero]
  change linearSlope a c phasePeriod (fn (frozenRhs a a h u)) = _
  rw [he]
  rfl
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem frozenStep_smooth (ha : 0 < a) (hc : c ≠ 0) :
    ContDiff ℝ ∞ (frozenStep ha hc) := by
  exact frozenPoly_smooth (X := Phase) a (slope ha hc)
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem mem_cellBall (_ha : 0 < a) {u : Phase} (hu : u ∈ Metric.ball (0 : Phase) (a/2)) :
    CellBall phasePeriod (2*(a/4)) u.fn := by
  erw [Metric.mem_ball, dist_zero_right (E := Phase)] at hu
  exact ⟨u.cont, u.per, fun x => (u.eval_bound x).trans (by linarith)⟩
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem frozenStep_lip (ha : 0 < a) (hc : c ≠ 0) (h : Phase) :
    LipschitzOnWith (1/2) (fun u => frozenStep ha hc ((a,h),u))
      (Metric.ball (0 : Phase) (a/2)) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro u hu v hv
  erw [dist_eq_norm (E := Phase), dist_eq_norm (E := Phase), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    one_div, inv_mul_eq_div]
  apply norm_le
  intro x
  rw [fn_sub, fn_frozenStep_base, fn_frozenStep_base]
  exact cellStep_lipschitz ha hc phasePeriod_pos.ne' h.cont h.per
    (show 4*(a/4) ≤ a by linarith) (mem_cellBall ha hu) (mem_cellBall ha hv)
    (fun t => (u-v).eval_bound t) x
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem frozenStep_base_eq (ha : 0 < a) (hc : c ≠ 0) (h u : Phase)
    (hh : Differentiable ℝ h.fn) (P : CellSolution a c phasePeriod h.fn u.fn) :
    frozenStep ha hc ((a,h),u) = u := by
  let V (x : ℝ) := cellPressure a h.fn u.fn x / (-c)
  have hp : Periodic V phasePeriod := fun t => by unfold V; rw [P.pressure_per h.per t]
  have hd : ∀ x, HasDerivAt V (u.fn x) x := by
    intro x
    have hh' := (P.pressure_deriv hh x).div_const (-c)
    rwa [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hc)] at hh'
  have he : ∀ x, a * u.fn x + c * V x = cellForcing h.fn u.fn x := by
    intro x
    unfold V cellPressure cellForcing
    field_simp
    ring
  have hstep := linearSlope_of_potential ha.ne' hc
    (cellForcing_cont h.cont u.cont) (cellForcing_per h.per u.per) hp hd he
  apply ext
  rw [fn_frozenStep_base]
  exact congrFun hstep
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem frozenStep_solution (ha : 0 < a) (hc : c ≠ 0) (hb : 0 < b) (h u : Phase)
    (hh : ContDiff ℝ ∞ h.fn) (hu : ‖u‖ ≤ b/2)
    (he : frozenStep ha hc ((b,h),u) = u) :
    CellSolution b c phasePeriod h.fn u.fn := by
  let G := frozenRhs a b h u
  let V := linearInverse a c phasePeriod G.fn
  have hs : linearSlope a c phasePeriod G.fn = u.fn := congrArg fn he
  have hp : Periodic V phasePeriod := linearInverse_per ha.ne' hc phasePeriod_pos.ne' G.cont G.per
  have hd : ∀ x, HasDerivAt V (u.fn x) x := by
    intro x
    rw [← congrFun hs x]
    exact linearInverse_deriv ha.ne' c phasePeriod x G.cont
  have hz : ∀ x, b * u.fn x + c * V x = cellForcing h.fn u.fn x := by
    intro x
    have h₀ := slope_algebra ha.ne' c phasePeriod G.fn x
    rw [hs] at h₀
    change a*u.fn x + c*V x = fn (frozenRhs a b h u) x at h₀
    rw [fn_frozenRhs] at h₀
    linarith
  have hstep := linearSlope_of_potential hb.ne' hc
    (cellForcing_cont h.cont u.cont) (cellForcing_per h.per u.per) hp hd hz
  exact cell_fixed_smooth hb hh (b := b/4) (by linarith)
    ⟨u.cont, u.per, fun x => (u.eval_bound x).trans (by linarith)⟩ hstep
end Phase
end Frozen
section LocalBranch
namespace Phase
variable {a : ℝ}
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem implicit_branch (ha : 0 < a) (hc : c ≠ 0) (h u : Phase)
    (hh : Differentiable ℝ h.fn) (P : CellSolution a c phasePeriod h.fn u.fn)
    (hu : ‖u‖ ≤ a/8) :
    ∃ f : ℝ × Phase → Phase, ContDiffAt ℝ ∞ f (a,h) ∧ f (a,h) = u ∧
      ∀ᶠ z : ℝ × Phase in 𝓝 (a,h), 0 < z.1 ∧ ‖f z‖ ≤ a/4 ∧ ‖f z‖ ≤ z.1/2 ∧
        (ContDiff ℝ ∞ z.2.fn → CellSolution z.1 c phasePeriod z.2.fn (f z).fn) := by
  have hn : Metric.ball (0 : Phase) (a/2) ∈ 𝓝 u := by
    apply Metric.isOpen_ball.mem_nhds
    erw [Metric.mem_ball, dist_zero_right (E := Phase)]
    linarith
  obtain ⟨f,hf,h0,hg⟩ := implicit_fixed_branch (E := ℝ × Phase) (X := Phase)
    (p := (a,h)) (u := u) (frozenStep ha hc) (frozenStep_smooth ha hc)
    (frozenStep_base_eq ha hc h u hh P) hn (frozenStep_lip ha hc h)
  have hnear : ∀ᶠ z : ℝ × Phase in 𝓝 (a,h), a/2 < z.1 := by
    apply ContinuousAt.eventually_lt continuousAt_const continuousAt_fst
    dsimp
    linarith
  have hnorm : ∀ᶠ z : ℝ × Phase in 𝓝 (a,h), ‖f z‖ < a/4 := by
    apply ContinuousAt.eventually_lt (ContinuousAt.norm (E := Phase) hf.continuousAt)
      continuousAt_const
    rw [h0]
    linarith
  refine ⟨f,hf,h0, ?_⟩
  filter_upwards [hg, hnear, hnorm] with z hz hy hm
  have hz' : 0 < z.1 := by linarith
  have hm' : ‖f z‖ ≤ z.1/2 := by linarith
  exact ⟨hz', hm.le, hm', fun hgz => frozenStep_solution ha hc hz' z.2 (f z) hgz hm' hz⟩
end Phase
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem CellSolution.translate {a : ℝ} {u h : ℝ → ℝ} (P : CellSolution a c T h u) (r : ℝ) :
    CellSolution a c T (fun x => h (x+r)) (fun x => u (x+r)) := by
  refine ⟨P.per.add_const r, P.reg.comp (contDiff_id.add contDiff_const), ?_⟩
  intro x
  rw [deriv_comp_add_const, deriv_comp_add_const]
  exact P.ode (x+r)
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem ValidWave.level_pos {v : ℝ → ℝ} (H : ValidWave s d c v) : 0 < level s := by
  have hm := H.small 1 upper_cutoff 0
  have hp := (abs_nonneg _).trans_lt (H.positive 1 upper_cutoff 0)
  unfold level at *
  linarith [le_abs_self (waveOsc s d c 1 v 0)]
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem ValidWave.zero_cutoff {v : ℝ → ℝ} (H : ValidWave s d c v) :
    waveOsc s d c 0 v = fun _ => 0 := by
  have he : waveDriver d (totalD d 0 v) = fun _ => 0 := by
    funext t
    simp [waveDriver, totalD]
  unfold waveOsc selectedProfile
  rw [he]
  have P : CellSolution (level s) c phasePeriod (fun _ => 0) (fun _ => 0) :=
    ⟨fun _ => rfl, contDiff_const, fun _ => by simp⟩
  exact selectedCell_eq H.level_pos H.speed phasePeriod_pos.ne' (differentiable_const _)
    (fun _ => rfl) P (fun _ => by rw [abs_zero]; exact (half_pos H.level_pos).le)
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem ValidWave.solution {v : ℝ → ℝ} {r : ℝ} (H : ValidWave s d c v)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    CellSolution (level s) c phasePeriod (waveDriver d (totalD d r v)) (waveOsc s d c r v) := by
  have h := H.profile r hr
  refine ⟨h.osc_per, H.osc_smooth r hr, ?_⟩
  intro x
  rw [waveDriver_deriv _ (h.dif_reg.differentiable one_ne_zero)]
  unfold level
  linarith [h.ode x]
end LocalBranch
section ShiftedInputs
abbrev WaveArgs := ℝ × ℝ × ℝ × ℝ
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem phasePolynomial_smooth {X : Type*} [NormedCommRing X] [NormedAlgebra ℝ X]
    {V : ℝ → X} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞
    (fun z : WaveArgs =>
      (level z.1, ((z.2.1*z.2.2.1/2) • V z.2.2.2 +
        (z.2.2.1^2/4) • (V z.2.2.2 * V z.2.2.2)))) := by
  unfold level
  fun_prop
variable {v : ℝ → ℝ}
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
def shiftedInputs (hv : ContDiff ℝ ∞ v) (hp : Periodic v phasePeriod)
    (z : WaveArgs) : ℝ × Phase :=
  let V := Phase.shift hv hp z.2.2.2
  (level z.1, (z.2.1*z.2.2.1/2) • V + (z.2.2.1^2/4) • (V*V))
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem shiftedInputs_smooth (hv : ContDiff ℝ ∞ v) (hp : Periodic v phasePeriod) :
    ContDiff ℝ ∞ (shiftedInputs hv hp) :=
  phasePolynomial_smooth (X := Phase) (Phase.shift_smooth hv hp)
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem shiftedInputs_fn (hv : ContDiff ℝ ∞ v) (hp : Periodic v phasePeriod) (z : WaveArgs) :
    (shiftedInputs hv hp z).2.fn = fun x =>
      waveDriver z.2.1 (totalD z.2.1 z.2.2.1 v) (x+z.2.2.2) := by
  funext x
  dsimp only [shiftedInputs]
  rw [Phase.fn_add, Phase.fn_smul, Phase.fn_smul, Phase.fn_mul, Phase.fn_shift]
  unfold waveDriver totalD
  ring
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem shiftedInputs_reg (hv : ContDiff ℝ ∞ v) (hp : Periodic v phasePeriod) (z : WaveArgs) :
    ContDiff ℝ ∞ (shiftedInputs hv hp z).2.fn := by
  rw [shiftedInputs_fn]
  exact (waveDriver_reg _ (totalD_reg hv _ _)).comp (contDiff_id.add contDiff_const)
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem shiftedInputs_identify (hv : ContDiff ℝ ∞ v) (hp : Periodic v phasePeriod)
    (z : WaveArgs) (hc : c ≠ 0) (ha : 0 < level z.1) (u : Phase)
    (P : CellSolution (level z.1) c phasePeriod (shiftedInputs hv hp z).2.fn u.fn)
    (hu : ‖u‖ ≤ level z.1/2) (x : ℝ) :
    u.fn x = waveOsc z.1 z.2.1 c z.2.2.1 v (x+z.2.2.2) := by
  rw [shiftedInputs_fn] at P
  have hshift := P.translate (-z.2.2.2)
  have he : (fun x => waveDriver z.2.1 (totalD z.2.1 z.2.2.1 v) (x + -z.2.2.2 + z.2.2.2)) =
      waveDriver z.2.1 (totalD z.2.1 z.2.2.1 v) := by
    funext t
    simp
  rw [he] at hshift
  have hu' : ∀ t, |u.fn (t + -z.2.2.2)| ≤ level z.1/2 :=
    fun t => (u.eval_bound _).trans hu
  have hsel := selectedCell_eq ha hc phasePeriod_pos.ne'
    ((waveDriver_reg _ (totalD_reg hv _ _)).differentiable (by simp))
    (waveDriver_per _ (totalD_per hp _ _)) hshift hu'
  unfold waveOsc selectedProfile
  change _ = selectedCell (level z.1) _ _ _ _
  rw [hsel]
  simp
end ShiftedInputs
section Joint
namespace ValidWave
variable {v : ℝ → ℝ} {r : ℝ} (H : ValidWave s d c v)
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem joint_branch (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    ∃ f : WaveArgs → Phase, ContDiffAt ℝ ∞ f (s,d,r,θ) ∧
      ∀ᶠ z in 𝓝 ((s,d,r,θ) : WaveArgs), ‖f z‖ ≤ level s/4 ∧
        CellSolution (level z.1) c phasePeriod (shiftedInputs H.smooth H.per z).2.fn (f z).fn ∧
        ∀ x, (f z).fn x = waveOsc z.1 z.2.1 c z.2.2.1 v (x+z.2.2.2) := by
  let p : WaveArgs := (s,d,r,θ)
  let A := shiftedInputs H.smooth H.per
  let h := (A p).2
  have P := (H.solution hr).translate θ
  let u := Phase.pack (fun x => waveOsc s d c r v (x+θ)) P.reg.continuous P.per
  have Pu : CellSolution (level s) c phasePeriod h.fn u.fn := by
    change CellSolution (level s) c phasePeriod (shiftedInputs H.smooth H.per p).2.fn u.fn
    rw [shiftedInputs_fn]
    exact P
  have hu : ‖u‖ ≤ level s/8 := Phase.norm_le (fun t => H.small r hr (t+θ))
  have hh : Differentiable ℝ h.fn := (shiftedInputs_reg H.smooth H.per p).differentiable (by simp)
  obtain ⟨g,hg,_,he⟩ := Phase.implicit_branch H.level_pos H.speed h u hh Pu hu
  have hA : ContDiff ℝ ∞ A := shiftedInputs_smooth H.smooth H.per
  have hgA : ContDiffAt ℝ ∞ g (A p) := hg
  refine ⟨g ∘ A, hgA.comp p hA.contDiffAt, ?_⟩
  have he' : ∀ᶠ z in 𝓝 (A p), 0 < z.1 ∧ ‖g z‖ ≤ level s/4 ∧ ‖g z‖ ≤ z.1/2 ∧
      (ContDiff ℝ ∞ z.2.fn → CellSolution z.1 c phasePeriod z.2.fn (g z).fn) := he
  have hAt : Filter.Tendsto A (𝓝 p) (𝓝 (A p)) := hA.continuous.continuousAt
  filter_upwards [hAt.eventually he'] with z hz
  have hw := hz.2.2.2 (shiftedInputs_reg H.smooth H.per z)
  exact ⟨hz.2.1, hw, shiftedInputs_identify H.smooth H.per z H.speed hz.1 (g (A z)) hw hz.2.2.1⟩
include H in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
theorem joint_smooth (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ =>
      waveOsc z.1 z.2.1 c z.2.2.1 v z.2.2.2) (s,d,r,θ) := by
  obtain ⟨f,hf,he⟩ := H.joint_branch hr θ
  have heval : ContDiff ℝ ∞ (Phase.eval 0) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Phase) (F := ℝ) (Phase.eval 0)
  apply (heval.contDiffAt.comp (s,d,r,θ) hf).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  rw [Function.comp_apply, Phase.eval_apply, hz.2.2 0, zero_add]
end ValidWave
end Joint
theorem deriv_half_of_local {u : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ u x)
    (hb : ∀ᶠ y in 𝓝 x, |u x - u y| ≤ |x-y|/2) : |deriv u x| ≤ 1/2 := by
  apply le_of_tendsto hd.hasDerivAt.tendsto_slope_zero.abs
  have ht : Filter.Tendsto (fun h => x+h) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    have h : ContinuousWithinAt (fun h => x+h) {(0 : ℝ)}ᶜ 0 := by fun_prop
    simpa using h.tendsto
  filter_upwards [ht.eventually hb, eventually_mem_nhdsWithin] with h he hn
  have hn' : h ≠ 0 := hn
  rw [abs_sub_comm, show x-(x+h) = -h by ring, abs_neg] at he
  rw [smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div, div_le_iff₀ (abs_pos.mpr hn')]
  exact he.trans (by linarith)
namespace ValidWave
variable {v : ℝ → ℝ} {r : ℝ} (H : ValidWave s d c v)
include H
theorem level_local (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    ∀ᶠ y in 𝓝 s, |waveOsc s d c r v θ - waveOsc y d c r v θ| ≤ |s-y|/2 := by
  obtain ⟨f,_,he⟩ := H.joint_branch hr θ
  let p : WaveArgs := (s,d,r,θ)
  have he0 := he.self_of_nhds
  let h := (shiftedInputs H.smooth H.per p).2
  have P : CellSolution (level s) c phasePeriod h.fn (f p).fn := he0.2.1
  have hh : Differentiable ℝ h.fn :=
    (shiftedInputs_reg H.smooth H.per p).differentiable (by simp)
  have ht : Filter.Tendsto (fun y => (y,d,r,θ)) (𝓝 s) (𝓝 p) :=
    (show Continuous (fun y : ℝ => (y,d,r,θ)) by fun_prop).continuousAt
  filter_upwards [ht.eventually he] with y hy
  have R : CellSolution (level y) c phasePeriod h.fn (f (y,d,r,θ)).fn := hy.2.1
  have hb := P.level_lipschitz R H.speed phasePeriod_pos.ne' hh h.per H.level_pos
    (fun t => ((f p).eval_bound t).trans he0.1)
    (fun t => ((f (y,d,r,θ)).eval_bound t).trans hy.1) 0
  unfold p at hb
  rw [he0.2.2 0, hy.2.2 0, zero_add] at hb
  exact hb
theorem level_deriv (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    |deriv (fun y => waveOsc y d c r v θ) s| ≤ 1/2 := by
  have ht : ContDiffAt ℝ ∞ (fun y : ℝ => (y,d,r,θ)) s := by fun_prop
  have hg : ContDiffAt ℝ ∞ (fun y => waveOsc y d c r v θ) s :=
    ContDiffAt.comp (f := fun y : ℝ => (y,d,r,θ))
      (g := fun z : WaveArgs => waveOsc z.1 z.2.1 c z.2.2.1 v z.2.2.2)
      s (H.joint_smooth hr θ) ht
  exact deriv_half_of_local (hg.differentiableAt (by simp)) (H.level_local hr θ)
end ValidWave
end TravellingCell
end
end
section
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section
namespace FluxIteration
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
section Localization
variable {ι : Type} [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
structure Cores (U : ι → Set X) where
  tags : Finset ι
  K : ι → Set X
  sub : ∀ i ∈ tags, K i ⊆ U i
  cp : ∀ i ∈ tags, IsCompact (K i)
  disj : (tags : Set ι).PairwiseDisjoint K
def Cores.join {U : ι → Set X} (D : Cores U) := ⋃ i ∈ D.tags, D.K i
lemma Cores.meas {U : ι → Set X} (D : Cores U) : MeasurableSet D.join :=
  D.tags.measurableSet_biUnion fun i hi => (D.cp i hi).measurableSet
variable [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
lemma cores_finite {U : ι → Set X} (hu : ∀ i, IsOpen (U i)) (t : Finset ι)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ D : Cores U, D.tags = t ∧ μ ((⋃ i ∈ t, U i) \ D.join) < ε := by
  classical
  induction t using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨⟨∅,fun _ => ∅, by simp, by simp,by simp⟩,rfl,?_⟩
    simpa using he
  | @insert a t hnot ih =>
    obtain ⟨D,hD,hsmall⟩ := ih (ENNReal.half_pos he.ne')
    subst t
    have hA : MeasurableSet (U a \ D.join) := (hu a).measurableSet.inter D.meas.compl
    obtain ⟨K,hk,hcp,hks⟩ := hA.exists_isCompact_sdiff_lt (measure_lt_top μ _).ne
      (ENNReal.half_pos he.ne').ne'
    let L : ι → Set X := Function.update D.K a K
    have ha : L a = K := Function.update_self ..
    have hj (i) (hi : i ∈ D.tags) : L i = D.K i :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have hdis : ((insert a D.tags : Finset ι) : Set ι).PairwiseDisjoint L := by
      rw [Finset.coe_insert, pairwiseDisjoint_insert_of_notMem hnot]
      constructor
      · intro i hi j hj' hij
        change Disjoint (L i) (L j)
        rw [hj i hi,hj j hj']
        exact D.disj hi hj' hij
      · intro i hi
        rw [ha,hj i hi]
        exact (disjoint_sdiff_left.mono_left hk).mono_right (subset_biUnion_of_mem hi)
    let W : Cores U := ⟨insert a D.tags,L,by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · rw [ha]; exact hk.trans sdiff_subset
        · rw [hj i hi]; exact D.sub i hi,by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · rw [ha]; exact hcp
        · rw [hj i hi]; exact D.cp i hi,hdis⟩
    have hw : W.join = K ∪ D.join := by
      change (⋃ i ∈ insert a D.tags, L i) = K ∪ D.join
      rw [Finset.set_biUnion_insert,ha]
      exact congrArg (K ∪ ·) (iUnion_congr fun i => iUnion_congr fun hi => hj i hi)
    refine ⟨W,rfl,?_⟩
    rw [Finset.set_biUnion_insert,hw]
    refine lt_of_le_of_lt (measure_mono (show (U a ∪ ⋃ i ∈ D.tags, U i) \ (K ∪ D.join) ⊆
        ((U a \ D.join) \ K) ∪ ((⋃ i ∈ D.tags, U i) \ D.join) by grind))
      ((measure_union_le _ _).trans_lt ?_)
    exact (ENNReal.add_lt_add hks hsmall).trans_eq (ENNReal.add_halves ε)
lemma cores_cover {U : ι → Set X} (hu : ∀ i, IsOpen (U i))
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ D : Cores U, μ ((⋃ i, U i) \ D.join) < ε := by
  obtain ⟨K,hK,hcp,houter⟩ :=
    (isOpen_iUnion hu).measurableSet.exists_isCompact_sdiff_lt (measure_lt_top μ _).ne
      (ENNReal.half_pos he.ne').ne'
  obtain ⟨t,ht⟩ := hcp.elim_finite_subcover U hu hK
  obtain ⟨D,_,hd⟩ := cores_finite (μ := μ) hu t (ENNReal.half_pos he.ne')
  refine ⟨D,lt_of_le_of_lt (measure_mono ?_) ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add houter hd).trans_eq (ENNReal.add_halves ε)))⟩
  intro x hx
  by_cases hk : x ∈ K
  · exact Or.inr ⟨ht hk,hx.2⟩
  · exact Or.inl ⟨hx.1,hk⟩
omit [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] in
lemma small_mass {g : X → ℝ} (hg : Integrable g μ) {η : ℝ} (he : 0 < η) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ A : Set X, μ A < ε → (∫ x in A, g x ∂μ) < η := by
  have ht := hg.tendsto_setIntegral_nhds_zero (s := id)
     (l := comap (⇑μ) (𝓝 0)) tendsto_comap
  have h := eventually_comap.mp (ht.eventually (gt_mem_nhds he))
  obtain ⟨ε,hε,h'⟩ := ENNReal.nhds_zero_basis.eventually_iff.mp h
  exact ⟨ε,hε,fun A hA => h' hA A rfl⟩
omit [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
lemma Cores.sum {U : ι → Set X} (D : Cores U) {g : X → ℝ}
    (hg : Integrable g μ) :
    ∑ i ∈ D.tags, (∫ x in D.K i, g x ∂μ) = ∫ x in D.join, g x ∂μ :=
  (integral_biUnion_finset D.tags (fun i hi => (D.cp i hi).measurableSet) D.disj
    (fun _ _ => hg.integrableOn)).symm
theorem localize_gain {U : ι → Set X} (hu : ∀ i, IsOpen (U i))
    {g : X → ℝ} (hg : Integrable g μ) (hz : ∀ᵐ x ∂μ, x ∉ (⋃ i, U i) → g x = 0)
    {η : ℝ} (he : 0 < η) :
    ∃ D : Cores U, (∫ x in D.joinᶜ, g x ∂μ) < η := by
  obtain ⟨ε,hε,hsmall⟩ := small_mass hg he
  obtain ⟨D,hD⟩ := cores_cover (μ := μ) hu hε
  have hm := (isOpen_iUnion hu).measurableSet
  refine ⟨D,lt_of_eq_of_lt ?_ (hsmall _ hD)⟩
  rw [sdiff_eq, inter_comm,← setIntegral_indicator hm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hz] with x hx
  by_cases h : x ∈ ⋃ i, U i
  · exact (indicator_of_mem h g).symm
  · rw [indicator_of_notMem h,hx h]
end Localization
section Cutoffs
open Metric
open scoped ContDiff
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} {ι : Type} {U : ι → Set Y}
omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma Cores.separated (D : Cores U) :
    ∃ δ : ℝ, 0 < δ ∧ (D.tags : Set ι).PairwiseDisjoint (fun i => cthickening δ (D.K i)) := by
  have hall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i ∈ D.tags, ∀ j ∈ D.tags,
      i ≠ j → Disjoint (cthickening δ (D.K i)) (cthickening δ (D.K j)) := by
    refine D.tags.eventually_all.mpr fun i hi => D.tags.eventually_all.mpr fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hd : Disjoint (D.K i) (D.K j) := D.disj hi hj hij
    obtain ⟨δ,hδ,h⟩ := hd.exists_cthickenings (D.cp i hi) (D.cp j hj).isClosed
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with a ha _
    exact h.mono (cthickening_mono (le_of_lt ha) _) (cthickening_mono (le_of_lt ha) _)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h⟩ := (hpos.and hall).exists
  exact ⟨δ,hδ,fun i hi j hj => h i hi j hj⟩
structure Bump (K U : Set Y) where
  f : Y → ℝ
  smooth : ContDiff ℝ ∞ f
  cp : HasCompactSupport f
  support : tsupport f ⊆ U
  range : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  flat : ∀ x ∈ K, f =ᶠ[𝓝 x] (fun _ => 1)
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma bump_exists {K V : Set Y} (hk : IsCompact K) (hv : IsOpen V)
    (hkv : K ⊆ V) (hb : IsCompact (closure V)) : Nonempty (Bump K V) := by
  obtain ⟨f,hf,hc,hr⟩ := hv.exists_contDiff_support_eq (n := ⊤)
  have hp (x) (hx : x ∈ K) : 0 < f x := by
    have hh : x ∈ Function.support f := hf.symm ▸ hkv hx
    exact lt_of_le_of_ne (hr ⟨x,rfl⟩).1 (Ne.symm hh)
  obtain ⟨a,ha,hlo⟩ := hk.exists_forall_le' hc.continuous.continuousOn hp
  let g := fun x => Real.smoothTransition ((f x * 3 - a) / a)
  have hg : tsupport g ⊆ V := by
    have hs : Function.support g ⊆ {x | a ≤ f x * 3} := by
      intro x hx
      by_contra! h
      exact hx (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp h).le) ha.le))
    intro x hx
    have hi : a ≤ f x * 3 :=
      closure_minimal hs (isClosed_le continuous_const (hc.continuous.mul continuous_const)) hx
    rw [← hf]
    exact show f x ≠ 0 by linarith
  refine ⟨g,Real.smoothTransition.contDiff.comp (by fun_prop),
    hb.of_isClosed_subset (isClosed_tsupport _) (hg.trans subset_closure),hg,
    fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
  intro x hx
  have hx' : 2*a/3 < f x := by linarith [hlo x hx]
  filter_upwards [hc.continuous.continuousAt.eventually (lt_mem_nhds hx')] with y hy
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ ha]
  change 2*a/3 < f y at hy
  linarith
end Cutoffs
end FluxIteration
end
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section
namespace FluxIteration
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ} {p : Profile N} {M : ℝ}
  {ι : Type} {U : ι → Set (Z N)}
lemma cylinder_finite (hΩ : IsBoundedLipschitzDomain Ω) : IsFiniteMeasure (cyl Ω) := by
  apply isFiniteMeasure_restrict.mpr
  have hm : volume (spaceTime Ω 1) = volume Ω * volume (Ioo (0:ℝ) 1) := Measure.prod_prod _ _
  rw [hm,Real.volume_Ioo]
  exact (ENNReal.mul_lt_top hΩ.2.2.1.measure_lt_top ENNReal.ofReal_lt_top).ne
lemma on_cyl (hΩ : IsBoundedLipschitzDomain Ω) : ∀ᵐ z ∂(cyl Ω), z ∈ spaceTime Ω 1 :=
  ae_restrict_mem (hΩ.1.measurableSet.prod measurableSet_Ioo)
def Profile.L (p : Profile N) (z : Z N) := ‖p.q z‖
def Profile.J (p : Profile N) (z : Z N) := extraWeight (p.s z) * p.L z
def Profile.B (p : Profile N) (z : Z N) := outside (p.d z / p.s z) * p.J z
def Profile.G (p : Profile N) (z : Z N) := max 0 (p.L z - p.B z)
def Profile.central (p : Profile N) (z : Z N) :=
  p.q z ≠ 0 ∧ 1/3 < p.d z / p.s z ∧ p.d z / p.s z < 2/3
lemma Valid.intL (h : Valid Ω p) : Integrable p.L (cyl Ω) := h.int.norm
lemma Valid.intJ (h : Valid Ω p) : Integrable p.J (cyl Ω) := h.wgt
lemma Valid.j_bounds (h : Valid Ω p) (z : Z N) (hz : z ∈ spaceTime Ω 1) :
    p.L z ≤ p.J z ∧ 0 ≤ p.B z ∧ p.B z ≤ p.J z := by
  have hs : 0 ≤ p.s z := add_nonneg (h.approx.pos z hz).1 (h.approx.pos z hz).2
  have hn : 0 ≤ p.L z := norm_nonneg _
  have hw : 1 ≤ extraWeight (p.s z) := le_add_of_nonneg_right (by positivity)
  have hj : p.L z ≤ p.J z := le_mul_of_one_le_left hn hw
  have hb := outside_spec (x := p.d z / p.s z)
  exact ⟨hj,mul_nonneg hb.1 (hn.trans hj),mul_le_of_le_one_left (hn.trans hj) hb.2.1⟩
lemma Valid.intB (h : Valid Ω p) : Integrable p.B (cyl Ω) := by
  have hr : AEMeasurable p.r (cyl Ω) := h.approx.gradR.1
  have hm : AEMeasurable p.m (cyl Ω) := h.approx.gradM.1
  have hout : Continuous outside := by unfold outside; fun_prop
  have hd : AEMeasurable (fun z => p.d z / p.s z) (cyl Ω) :=
    (hr.sub hm).div (hr.add hm)
  refine h.intJ.bdd_mul (c := 1) (hout.measurable.comp_aemeasurable hd).aestronglyMeasurable ?_
  filter_upwards with z
  have hp := outside_spec (x := p.d z / p.s z)
  exact (Real.norm_of_nonneg hp.1).le.trans hp.2.1
lemma Valid.intG (h : Valid Ω p) : Integrable p.G (cyl Ω) :=
  (integrable_zero _ _ _).sup (h.intL.sub h.intB)
lemma Profile.integralB (p : Profile N) (Ω : Set (E (N+1))) :
    (∫ z, p.B z ∂(cyl Ω)) = distant Ω p := by
  simp only [Profile.B,Profile.J,Profile.L,distant,mul_assoc]
lemma Valid.gain (h : Valid Ω p) :
    amount Ω p - distant Ω p ≤ ∫ z, p.G z ∂(cyl Ω) := by
  rw [← p.integralB]
  change (∫ z, p.L z ∂(cyl Ω)) - _ ≤ _
  rw [← integral_sub h.intL h.intB]
  exact integral_mono (h.intL.sub h.intB) h.intG fun _ => le_max_right _ _
lemma Valid.gle (h : Valid Ω p) (z) (hz : z ∈ spaceTime Ω 1) : p.G z ≤ p.L z :=
  max_le (norm_nonneg _) (sub_le_self _ (h.j_bounds z hz).2.1)
lemma Valid.zeroG (h : Valid Ω p) (z) (hz : z ∈ spaceTime Ω 1)
    (hn : ¬p.central z) : p.G z = 0 := by
  by_cases hq : p.q z = 0
  · exact le_antisymm ((h.gle z hz).trans (by simp [Profile.L,hq])) (le_max_left _ _)
  have hb := outside_spec (x := p.d z / p.s z)
  have he : outside (p.d z / p.s z) = 1 := le_antisymm hb.2.1
    (not_lt.mp fun hlt => hn ⟨hq,hb.2.2.2 hlt⟩)
  unfold Profile.G Profile.B
  rw [he,one_mul,max_eq_left (sub_nonpos.mpr (h.j_bounds z hz).1)]
theorem capture_fast (hΩ : IsBoundedLipschitzDomain Ω) (h : Valid Ω p)
    (hu : ∀ i, IsOpen (U i))
    (hc : ∀ z ∈ spaceTime Ω 1, p.q z ≠ 0 → z ∈ ⋃ i, U i) {η : ℝ} (he : 0 < η) :
    ∃ D : Cores U, (∫ z in D.joinᶜ, p.B z ∂(cyl Ω)) < η := by
  let _ := cylinder_finite hΩ
  apply localize_gain hu h.intB _ he
  filter_upwards [on_cyl hΩ] with z hz hn
  have hq : p.q z = 0 := by_contradiction fun hq => hn (hc z hz hq)
  simp only [Profile.B,Profile.J,Profile.L,hq,norm_zero,mul_zero]
theorem capture_moderate (hΩ : IsBoundedLipschitzDomain Ω) (h : Valid Ω p)
    (hu : ∀ i, IsOpen (U i))
    (hc : ∀ z ∈ spaceTime Ω 1, p.central z → z ∈ ⋃ i, U i) {η : ℝ} (he : 0 < η) :
    ∃ D : Cores U, amount Ω p - distant Ω p - η ≤ ∫ z in D.join, p.L z ∂(cyl Ω) := by
  let _ := cylinder_finite hΩ
  have hz : ∀ᵐ z ∂(cyl Ω), z ∉ (⋃ i, U i) → p.G z = 0 := by
    filter_upwards [on_cyl hΩ] with z hz hn
    exact h.zeroG z hz (fun h => hn (hc z hz h))
  obtain ⟨D,hD⟩ := localize_gain hu h.intG hz he
  have hmono : (∫ z in D.join, p.G z ∂(cyl Ω)) ≤ ∫ z in D.join, p.L z ∂(cyl Ω) :=
    integral_mono_ae h.intG.integrableOn h.intL.integrableOn <|
      ae_restrict_of_ae ((on_cyl hΩ).mono h.gle)
  refine ⟨D,?_⟩
  have hh := h.gain
  rw [← integral_add_compl D.meas h.intG] at hh
  linarith only [hh,hmono,hD]
lemma Valid.cap (h : Valid Ω p) (V : Set (Z N)) :
    (∫ z in V, p.L z ∂(cyl Ω)) ≤ amount Ω p :=
  setIntegral_le_integral h.intL (Eventually.of_forall fun _ => norm_nonneg _)
def bill (Ω : Set (E (N+1))) (D : Cores U) (f : ι → Z N → ℝ) :=
  ∑ i ∈ D.tags, ∫ z in D.K i, f i z ∂(cyl Ω)
def LocalInt (Ω : Set (E (N+1))) (U : ι → Set (Z N)) (f : ι → Z N → ℝ) :=
  ∀ i K, IsCompact K → K ⊆ U i → IntegrableOn (f i) K (cyl Ω)
lemma bill_le (D : Cores U) {f : ι → Z N → ℝ} (hf : LocalInt Ω U f)
    {c : ℝ} (hdom : ∀ i z, z ∈ U i → f i z ≤ c * p.L z)
    (h : Valid Ω p) :
    bill Ω D f ≤ c * (∫ z in D.join, p.L z ∂(cyl Ω)) := by
  rw [← integral_const_mul,← D.sum (h.intL.const_mul c)]
  exact Finset.sum_le_sum fun i hi =>
    setIntegral_mono_on (hf i _ (D.cp i hi) (D.sub i hi)) (h.intL.const_mul c).integrableOn
      (D.cp i hi).measurableSet (fun z hz => hdom i z (D.sub i hi hz))
lemma bill_cap (D : Cores U) {f : ι → Z N → ℝ} (hf : LocalInt Ω U f)
    {c : ℝ} (hc : 0 ≤ c) (hdom : ∀ i z, z ∈ U i → f i z ≤ c * p.L z)
    (h : Valid Ω p) :
    bill Ω D f ≤ c * amount Ω p :=
  (bill_le D hf hdom h).trans (mul_le_mul_of_nonneg_left (h.cap D.join) hc)
structure Price (ι : Type) (N : ℕ) where
  deltaJ : ι → Z N → ℝ
  diffL : ι → Z N → ℝ
  newB : ι → Z N → ℝ
  expense : ι → Z N → ℝ
end FluxIteration
end
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section
namespace FluxIteration
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
open TravellingCell
variable {N : ℕ} {Ω : Set (E (N+1))} {p : Profile N} {M : ℝ}
  {ι : Type} {U : ι → Set (Z N)}
structure Interior (Ω : Set (E (N+1))) (p : Profile N) : Prop where
  s : ContinuousOn p.s (spaceTime Ω 1)
  d : ContinuousOn p.d (spaceTime Ω 1)
  q : ContinuousOn p.q (spaceTime Ω 1)
  pos : ∀ z ∈ spaceTime Ω 1, |p.d z| < p.s z
structure Pulse (N : ℕ) where
  q : E (N+1)
  pos : q ≠ 0
  c : ℝ
  Q : ℝ
  v : ℝ → ℝ
  Qpos : 0 < Q
namespace Pulse
def raw (s d c Q : ℝ) (v : ℝ → ℝ) (t : ℝ) := |Q + waveError s d c v t|
def bad (s d c Q : ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  outside (totalD d 1 v t / (s + waveOsc s d c 1 v t)) * waveWeighted s d c Q v t
def uJ (s d c Q : ℝ) (v : ℝ → ℝ) := cycleAvg phasePeriod (waveWeighted s d c Q v) / Q
def uL (s d c Q : ℝ) (v : ℝ → ℝ) := cycleAvg phasePeriod (raw s d c Q v) / Q
def uB (s d c Q : ℝ) (v : ℝ → ℝ) := cycleAvg phasePeriod (bad s d c Q v) / Q
def uC (s d c Q : ℝ) (v : ℝ → ℝ) := cycleAvg phasePeriod (waveExpense s d c v) / Q
def mismatch (w : Pulse N) (p : Profile N) (z : Z N) :=
  extraWeight (p.s z)*‖w.q - p.q z‖
def deltaJ (w : Pulse N) (p : Profile N) (z : Z N) :=
  ‖w.q‖ * uJ (p.s z) (p.d z) w.c w.Q w.v - p.J z + w.mismatch p z
def diffL (w : Pulse N) (p : Profile N) (z : Z N) :=
  |‖w.q‖ * uL (p.s z) (p.d z) w.c w.Q w.v - p.L z| + w.mismatch p z
def newB (w : Pulse N) (p : Profile N) (z : Z N) :=
  ‖w.q‖ * uB (p.s z) (p.d z) w.c w.Q w.v + w.mismatch p z
def expense (w : Pulse N) (p : Profile N) (z : Z N) :=
  ‖w.q‖ * uC (p.s z) (p.d z) w.c w.Q w.v
def prices (p : Profile N) (w : ι → Pulse N) : Price ι N :=
  ⟨fun i => (w i).deltaJ p,fun i => (w i).diffL p,
   fun i => (w i).newB p,fun i => (w i).expense p⟩
def allowed (w : Pulse N) (p : Profile N) (z : Z N) :=
  ∀ᶠ a : ℝ × ℝ in 𝓝 (p.s z,p.d z), ValidWave a.1 a.2 w.c w.v
def FastAt (ζ s d c Q : ℝ) (v : ℝ → ℝ) :=
  ValidWave s d c v ∧ |uL s d c Q v - 1| + |uJ s d c Q v - weight s| < ζ ∧
    uB s d c Q v + uC s d c Q v < ζ
def FastExistence :=
  ∀ (s d ζ : ℝ), |d| < s → 0 < ζ → ∃ c Q : ℝ, ∃ v : ℝ → ℝ, c ≠ 0 ∧ 0 < Q ∧
    ∀ᶠ z : ℝ × ℝ in 𝓝 (s,d), FastAt ζ z.1 z.2 c Q v
lemma unit_nonnegative {s d c Q : ℝ} {v : ℝ → ℝ} (h : ValidWave s d c v) (hq : 0 < Q) :
    0 ≤ uB s d c Q v ∧ 0 ≤ uC s d c Q v := by
  constructor
  · refine div_nonneg (div_nonneg (intervalIntegral.integral_nonneg phasePeriod_pos.le ?_)
      phasePeriod_pos.le) hq.le
    intro t _
    have hp := h.positive 1 ⟨zero_le_one,le_rfl⟩ t
    have hs : 0 < s + waveOsc s d c 1 v t := (abs_nonneg _).trans_lt hp
    apply mul_nonneg outside_spec.1
    unfold waveWeighted weightedResidual weight
    positivity
  · refine div_nonneg (div_nonneg (intervalIntegral.integral_nonneg phasePeriod_pos.le ?_)
      phasePeriod_pos.le) hq.le
    exact fun _ _ => waveCost_nonneg ..
structure Nearby (w : Pulse N) (p : Profile N) (z : Z N) (ε : ℝ) : Prop where
  hs : 0 < p.s z
  low : p.L z / 2 ≤ ‖w.q‖
  high : ‖w.q‖ ≤ 2 * p.L z
  dist : w.mismatch p z ≤ ε * p.L z
variable {w : Pulse N} {z : Z N} {ε : ℝ}
lemma Nearby.weighted (h : w.Nearby p z ε) :
    extraWeight (p.s z) * (‖w.q‖ - p.L z) ≤ w.mismatch p z := by
  have hs := h.hs
  have hN := norm_sub_norm_le w.q (p.q z)
  exact mul_le_mul_of_nonneg_left hN (by unfold extraWeight; positivity)
lemma Nearby.raw_diff (h : w.Nearby p z ε) : |‖w.q‖ - p.L z| ≤ w.mismatch p z := by
  have hs := h.hs
  exact (abs_norm_sub_norm_le w.q (p.q z)).trans (le_mul_of_one_le_left (norm_nonneg _)
    (le_add_of_nonneg_right (by positivity)))
lemma fast_rates (h : w.Nearby p z ε)
    (hu : FastAt ε (p.s z) (p.d z) w.c w.Q w.v) :
    w.deltaJ p z ≤ 4 * ε * p.L z ∧ w.diffL p z ≤ 4 * ε * p.L z ∧
    w.newB p z ≤ 4 * ε * p.L z ∧ w.expense p z ≤ 4 * ε * p.L z := by
  obtain ⟨hv,hw,hb⟩ := hu
  obtain ⟨hn,hc⟩ := unit_nonnegative hv w.Qpos
  have he : 0 ≤ ε := (add_nonneg hn hc).trans hb.le
  have h0 : 0 ≤ ε * p.L z := mul_nonneg he (norm_nonneg _)
  have hm := h.dist
  have hb' := mul_le_mul_of_nonneg_left hb.le (norm_nonneg w.q)
  have he' := mul_le_mul_of_nonneg_left h.high he
  have a := h.weighted
  let j := uJ (p.s z) (p.d z) w.c w.Q w.v
  let l := uL (p.s z) (p.d z) w.c w.Q w.v
  have j1 : ‖w.q‖ * (j - extraWeight (p.s z)) ≤ ‖w.q‖*ε := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change j - weight (p.s z) ≤ ε
    exact (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hw.le)
  have l1 : ‖w.q‖ * |l - 1| ≤ ‖w.q‖*ε :=
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg _)).trans hw.le) (norm_nonneg _)
  refine ⟨?_,?_,?_,?_⟩
  · change ‖w.q‖ * j - extraWeight (p.s z)*p.L z + w.mismatch p z ≤ _
    linarith only [hm,j1,a,he']
  · have hl : ‖w.q‖ * l - p.L z = ‖w.q‖ * (l-1) + (‖w.q‖ - p.L z) := by ring
    change |‖w.q‖*l-p.L z| + w.mismatch p z ≤ _
    rw [hl]
    have ht := abs_add_le (‖w.q‖ * (l-1)) (‖w.q‖ - p.L z)
    rw [abs_mul,abs_of_nonneg (norm_nonneg w.q)] at ht
    linarith only [ht,l1,hm,h.raw_diff,he']
  · unfold newB
    linarith only [hb',mul_nonneg (norm_nonneg w.q) hc,hm,he',h0]
  · unfold expense
    linarith only [hb',mul_nonneg (norm_nonneg w.q) hn,he',h0]
lemma mid_rates (h : w.Nearby p z (coneGain / 8))
    (hj : cycleAvg phasePeriod (waveWeighted (p.s z) (p.d z) w.c w.Q w.v) ≤
      (weight (p.s z) - coneGain) * w.Q)
    (hc : cycleAvg phasePeriod (waveExpense (p.s z) (p.d z) w.c w.v) ≤ 2 * w.Q) :
    w.deltaJ p z ≤ -(coneGain/4) * p.L z ∧ w.expense p z ≤ 4 * p.L z := by
  have j : uJ (p.s z) (p.d z) w.c w.Q w.v ≤ extraWeight (p.s z)-coneGain :=
    (div_le_iff₀ w.Qpos).mpr hj
  have c : uC (p.s z) (p.d z) w.c w.Q w.v ≤ 2 := (div_le_iff₀ w.Qpos).mpr hc
  constructor
  · unfold deltaJ Profile.J
    linarith only [mul_le_mul_of_nonneg_left j (norm_nonneg w.q),h.weighted,h.dist,
      mul_le_mul_of_nonneg_left h.low coneGain_pos.le]
  · unfold expense
    linarith only [mul_le_mul_of_nonneg_left c (norm_nonneg w.q),h.high]
lemma space_open (hΩ : IsBoundedLipschitzDomain Ω) : IsOpen (spaceTime Ω 1) :=
  hΩ.1.prod isOpen_Ioo
lemma near_anchor (hΩ : IsBoundedLipschitzDomain Ω) (hp : Interior Ω p)
    (hz : z ∈ spaceTime Ω 1) (hw : w.q = p.q z) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 z, w.Nearby p y ε := by
  have hq := hp.q.continuousAt ((space_open hΩ).mem_nhds hz)
  have hs := hp.s.continuousAt ((space_open hΩ).mem_nhds hz)
  have h0 : 0 < p.s z := (abs_nonneg _).trans_lt (hp.pos z hz)
  have h1 : 0 < p.L z := norm_pos_iff.mpr (hw ▸ w.pos)
  have hn : ContinuousAt p.L z := hq.norm
  have hc : ContinuousAt (w.mismatch p) z :=
    (continuousAt_const.add (continuousAt_const.div hs h0.ne')).mul
      ((continuousAt_const.sub hq).norm)
  have hz0 : w.mismatch p z = 0 := by simp [mismatch, hw]
  have hl : p.L z / 2 < ‖w.q‖ := by
    rw [hw]; exact half_lt_self h1
  have hu : ‖w.q‖ < 2*p.L z := by
    rw [hw]; change p.L z < _; linarith
  have hd : w.mismatch p z < ε*p.L z := hz0.trans_lt (mul_pos he h1)
  have hd' : ContinuousAt (fun y => ε*p.L y) z := continuousAt_const.mul hn
  have hl' : ContinuousAt (fun y => p.L y / 2) z :=
    hn.div continuousAt_const (by norm_num)
  have hu' : ContinuousAt (fun y => 2*p.L y) z := continuousAt_const.mul hn
  filter_upwards [hs.eventually (lt_mem_nhds h0),hl'.eventually_lt continuousAt_const hl,
    continuousAt_const.eventually_lt hu' hu,hc.eventually_lt hd' hd] with y hy hly huy hdy
  exact ⟨hy,hly.le,huy.le,hdy.le⟩
structure Site (Ω : Set (E (N+1))) (p : Profile N) (η : ℝ)
    (w : Pulse N) (V : Set (Z N)) : Prop where
  op : IsOpen V
  inside : V ⊆ spaceTime Ω 1
  wave : ∀ y ∈ V, w.allowed p y
  small : ∃ (W : Set (E (N+1))) (H C : ℝ), IsOpen W ∧ volume W < ⊤ ∧
    0 < H ∧ 0 < C ∧ volume.real W * C < η/2 ∧
    (∀ u ∈ Icc 0 (2*H+10), |u * Real.log u| ≤ C) ∧
    ∀ y ∈ V, y.1 ∈ W ∧ p.s y ≤ H
lemma small_window (x : E (N+1)) {η H : ℝ} (hη : 0 < η) :
    ∃ (W : Set (E (N+1))) (C : ℝ), x ∈ W ∧ IsOpen W ∧ volume W < ⊤ ∧
      0 < C ∧ volume.real W * C < η/2 ∧ ∀ u ∈ Icc 0 (2*H+10), |u * Real.log u| ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2*H+10)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  let C := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx : volume ({x} : Set (E (N+1))) = 0 := measure_singleton _
  obtain ⟨W,hw,ho,hf,hm⟩ :=
    (measurableSet_singleton x).exists_isOpen_sdiff_lt (hx.trans_ne ENNReal.zero_ne_top)
      (ENNReal.ofReal_pos.mpr (div_pos (half_pos hη) hC)).ne'
  rw [measure_sdiff_null hx] at hm
  refine ⟨W,C,hw (mem_singleton _),ho,hf,hC,
    (lt_div_iff₀ hC).mp (ENNReal.toReal_lt_of_lt_ofReal hm),?_⟩
  intro u hu
  rw [← Real.norm_eq_abs]
  exact (hB u hu).trans (le_max_right _ _)
lemma site_of_local {η : ℝ} (hΩ : IsBoundedLipschitzDomain Ω) (hp : Interior Ω p)
    (hη : 0 < η) (hz : z ∈ spaceTime Ω 1)
    {good : Z N → Prop} (hgood : ∀ᶠ y in 𝓝 z, w.allowed p y ∧ good y) :
    ∃ V, Site Ω p η w V ∧ z ∈ V ∧ ∀ y ∈ V, good y := by
  let H := p.s z + 1
  have hs := hp.s.continuousAt ((space_open hΩ).mem_nhds hz)
  have hH : p.s z < H := lt_add_one _
  have h0 : 0 < p.s z := (abs_nonneg _).trans_lt (hp.pos z hz)
  obtain ⟨W,C,hw,ho,hf,hC,hm,hb⟩ := small_window (H := H) z.1 hη
  have he : ∀ᶠ y in 𝓝 z, (w.allowed p y ∧ good y) ∧ y ∈ spaceTime Ω 1 ∧
      y.1 ∈ W ∧ p.s y < H :=
    hgood.and (((space_open hΩ).eventually_mem hz).and
      ((continuous_fst.continuousAt.eventually (ho.eventually_mem hw)).and
        (hs.eventually (gt_mem_nhds hH))))
  obtain ⟨V,hV,hVo,hzV⟩ := _root_.mem_nhds_iff.mp he
  refine ⟨V,⟨hVo,fun y hy => (hV hy).2.1,fun y hy => (hV hy).1.1,
    W,H,C,ho,hf,h0.trans hH,hC,hm,hb,fun y hy =>
    ⟨(hV hy).2.2.1,(hV hy).2.2.2.le⟩⟩,hzV,fun y hy => (hV hy).1.2⟩
lemma move_site {R : ℝ × ℝ → Prop} (hΩ : IsBoundedLipschitzDomain Ω)
    (hp : Interior Ω p) (hz : z ∈ spaceTime Ω 1)
    (hl : ∀ᶠ x : ℝ × ℝ in 𝓝 (p.s z,p.d z), R x)
    (hvw : ∀ x, R x → ValidWave x.1 x.2 w.c w.v) :
    ∀ᶠ y in 𝓝 z, w.allowed p y ∧ R (p.s y,p.d y) := by
  have hO := (space_open hΩ).mem_nhds hz
  have ht : ContinuousAt (fun y => (p.s y,p.d y)) z :=
    (hp.s.continuousAt hO).prodMk (hp.d.continuousAt hO)
  filter_upwards [ht.eventually hl.eventually_nhds] with y hy
  exact ⟨hy.mono hvw,hy.self_of_nhds⟩
lemma site_fast (hΩ : IsBoundedLipschitzDomain Ω) (hp : Interior Ω p) (he : FastExistence)
    {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (hz : z ∈ spaceTime Ω 1) (hq : p.q z ≠ 0) :
    ∃ w : Pulse N, ∃ V, Site Ω p η w V ∧ z ∈ V ∧ ∀ y ∈ V,
      w.deltaJ p y ≤ α * p.L y ∧ w.diffL p y ≤ α * p.L y ∧
      w.newB p y ≤ α * p.L y ∧ w.expense p y ≤ α * p.L y := by
  have h4 : 0 < α/4 := by positivity
  obtain ⟨c,Q,v,_,hQ,hW⟩ := he _ _ _ (hp.pos z hz) h4
  let w : Pulse N := ⟨p.q z,hq,c,Q,v,hQ⟩
  refine ⟨w,site_of_local hΩ hp hη hz ?_⟩
  filter_upwards [move_site (w := w) hΩ hp hz hW (fun _ h => h.1),
    near_anchor (w := w) hΩ hp hz rfl h4] with y hy hn
  have rates := fast_rates hn hy.2
  rw [show 4*(α/4) = α by ring] at rates
  exact ⟨hy.1,rates⟩
lemma site_mid (hΩ : IsBoundedLipschitzDomain Ω) (hp : Interior Ω p)
    {η : ℝ} (hη : 0 < η) (hz : z ∈ spaceTime Ω 1) (hc : p.central z) :
    ∃ w : Pulse N, ∃ V, Site Ω p η w V ∧ z ∈ V ∧ ∀ y ∈ V,
      w.deltaJ p y ≤ -(coneGain/4) * p.L y ∧ w.expense p y ≤ 4 * p.L y := by
  have hs : 0 < p.s z := (abs_nonneg _).trans_lt (hp.pos z hz)
  have hl := (lt_div_iff₀ hs).mp hc.2.1
  have hu := (div_lt_iff₀ hs).mp hc.2.2
  obtain ⟨c,Q,v,_,hQ,hW⟩ := local_central_wave (d := p.d z) hs (by linarith) (by linarith)
  let w : Pulse N := ⟨p.q z,hc.1,c,Q,v,hQ⟩
  have h8 : 0 < coneGain/8 := div_pos coneGain_pos (by norm_num)
  refine ⟨w,site_of_local hΩ hp hη hz ?_⟩
  filter_upwards [move_site (w := w) hΩ hp hz hW (fun _ h => h.1),
    near_anchor (w := w) hΩ hp hz rfl h8] with y hy hn
  exact ⟨hy.1,mid_rates hn hy.2.2.1 hy.2.2.2⟩
theorem fast_existence : FastExistence := by
  intro s d ζ hs hζ
  obtain ⟨c,Q,v,hc,hq,hV⟩ := local_fast_wave hs hζ
  refine ⟨c,Q,v,hc,hq,?_⟩
  filter_upwards [hV] with z hz
  have h := hz.2.2
  rw [add_div] at h
  exact ⟨hz.1,hz.2.1,h⟩
variable {stable : Profile N → ℝ → Prop}
end Pulse
end FluxIteration
end
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace FluxIteration.TimePulse
open intervalIntegral
structure Shape where
  β : ℝ → ℝ
  σ : ℝ
  small : σ < 1/4
  positive : 0 < σ
  smooth : ContDiff ℝ ∞ β
  bound : ∀ t, 0 ≤ β t ∧ β t ≤ 1
  flat : ∀ t ∈ Icc σ (1 - σ), β t = 1
  away : tsupport β ⊆ Ioo 0 1
variable (B : Shape)
theorem shape_exists (s : ℝ) (hs : 0 < s) (ht : s < 1/4) : ∃ B : Shape, B.σ = s := by
  have hk : Icc s (1-s) ⊆ Ioo (0:ℝ) 1 :=
    Icc_subset_Ioo hs (sub_lt_self _ hs)
  have h : IsCompact (closure (Ioo (0:ℝ) 1)) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal Ioo_subset_Icc_self isClosed_Icc)
  obtain ⟨f⟩ := bump_exists isCompact_Icc isOpen_Ioo hk h
  exact ⟨⟨f.f,s,ht,hs,f.smooth,f.range,fun t h => (f.flat t h).eq_of_nhds,f.support⟩,rfl⟩
def Shape.area (B : Shape) := ∫ x in (0:ℝ)..1, B.β x
lemma Shape.narrow : B.σ ≤ 1-B.σ := by linarith [B.small]
lemma Shape.lower : 1-2*B.σ ≤ B.area := by
  have h := integral_mono_interval (μ := volume) B.positive.le B.narrow
    (sub_le_self 1 B.positive.le) (Eventually.of_forall fun x => (B.bound x).1)
    (B.smooth.continuous.intervalIntegrable _ _)
  have he : (∫ t in B.σ..1-B.σ, B.β t) = ∫ _ in B.σ..1-B.σ, (1:ℝ) := by
    apply integral_congr
    rw [uIcc_of_le B.narrow]
    exact B.flat
  rw [he,intervalIntegral.integral_const,smul_eq_mul] at h
  unfold Shape.area
  linarith
lemma Shape.upper : B.area ≤ 1 := by
  refine le_trans (integral_mono_on (μ := volume) zero_le_one
    (B.smooth.continuous.intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ)))
    (fun t _ => (B.bound t).2)) ?_
  simp
lemma Shape.area_pos : 0 < B.area := by linarith [B.lower, B.small]
lemma Shape.half : 1/2 ≤ B.area := by linarith [B.lower, B.small]
lemma Shape.zero {t : ℝ} (ht : t ∉ Ioo (0:ℝ) 1) : B.β t = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => ht (B.away h))
lemma Shape.integral_ext {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) :
    (∫ t in a..b, B.β t) = B.area := by
  have h1 : (∫ t in a..0, B.β t) = 0 := by
    suffices (∫ t in a..0, B.β t) = (∫ _ in a..0, (0:ℝ)) by simpa using this
    apply integral_congr
    rw [uIcc_of_le ha]
    exact fun t ht => B.zero (fun h => h.1.not_ge ht.2)
  have h2 : (∫ t in (1:ℝ)..b, B.β t) = 0 := by
    suffices (∫ t in (1:ℝ)..b, B.β t) = (∫ _ in (1:ℝ)..b, (0:ℝ)) by simpa using this
    apply integral_congr
    rw [uIcc_of_le hb]
    exact fun t ht => B.zero (fun h => h.2.not_ge ht.1)
  have ic := B.smooth.continuous
  rw [← integral_add_adjacent_intervals (ic.intervalIntegrable a 0) (ic.intervalIntegrable 0 b),
    ← integral_add_adjacent_intervals (ic.intervalIntegrable 0 1) (ic.intervalIntegrable 1 b),
    h1,h2,zero_add,add_zero]
  rfl
lemma Shape.deriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv B.β x| ≤ C := by
  have h : HasCompactSupport B.β :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (B.away.trans Ioo_subset_Icc_self)
  obtain ⟨C,hC⟩ := h.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp B.smooth).2.continuous
  exact ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x => (Real.norm_eq_abs _).symm.le.trans ((hC x).trans (le_max_right _ _))⟩
structure Train where
  n : ℕ
  lag : ℝ
  r : ℝ
  hn : 0 < n
  hw : 0 ≤ lag
  hr : 0 < r
  fit : lag + r ≤ 1/n
namespace Train
variable (R : Train)
def edge (R : Train) (j : ℕ) := (j:ℝ) / R.n
def left (R : Train) (j : ℕ) := R.edge j + R.lag
def slot (R : Train) (j : ℕ) := Icc (R.edge j) (R.edge (j+1))
def active (R : Train) (j : ℕ) := Ioo (R.left j) (R.left j + R.r)
def piece (R : Train) (B : Shape) (j : ℕ) (t : ℝ) := B.β ((t-R.left j)/R.r)
def pulse (R : Train) (B : Shape) (t : ℝ) := ∑ j ∈ Finset.range R.n, R.piece B j t
lemma pos : (0:ℝ) < R.n := Nat.cast_pos.mpr R.hn
@[simp] lemma edge_zero : R.edge 0 = 0 := by simp [edge]
@[simp] lemma edge_last : R.edge R.n = 1 := by unfold edge; exact div_self R.pos.ne'
lemma stride (j : ℕ) : R.edge (j+1) = R.edge j + 1/R.n := by
  simp [edge,add_div]
lemma inc : Monotone R.edge :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) R.pos.le
lemma in_slot (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ j ∈ Finset.range R.n, t ∈ R.slot j := by
  let S := {j ∈ Finset.range R.n | R.edge j ≤ t}
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr R.hn,by rw [R.edge_zero];exact ht.1⟩
  have hS : S.Nonempty := ⟨_,h0⟩
  let j := S.max' hS
  have h : j ∈ S := S.max'_mem hS
  obtain ⟨hr,hj⟩ := Finset.mem_filter.mp h
  refine ⟨j,hr,hj,?_⟩
  rcases (show j+1 ≤ R.n from Finset.mem_range.mp hr).eq_or_lt with hh|hh
  · rw [hh,R.edge_last]; exact ht.2
  · by_contra! hl
    have hj' : j+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh,hl.le⟩
    exact (Nat.lt_succ_self j).not_ge (S.le_max' _ hj')
lemma start (j : ℕ) : R.edge j ≤ R.left j := le_add_of_nonneg_right R.hw
lemma finish (j : ℕ) : R.left j+R.r ≤ R.edge (j+1) := by
  rw [R.stride]
  unfold left
  linarith [R.fit]
lemma within {j : ℕ} {t : ℝ} (ht : t ∈ R.active j) :
    R.edge j < t ∧ t < R.edge (j+1) :=
  ⟨(R.start j).trans_lt ht.1,ht.2.trans_le (R.finish j)⟩
lemma other {i j : ℕ} {t : ℝ} (ht : t ∈ R.slot j) (hij : i ≠ j) : t ∉ R.active i := by
  intro h
  rcases lt_or_gt_of_ne hij with hi|hi
  · exact (R.within h).2.not_ge ((R.inc hi).trans ht.1)
  · exact (R.within h).1.not_ge (ht.2.trans (R.inc hi))
lemma smooth_piece (j) : ContDiff ℝ ∞ (R.piece B j) := by
  unfold piece
  exact B.smooth.comp (by fun_prop)
lemma smooth : ContDiff ℝ ∞ (R.pulse B) := by
  unfold pulse
  exact ContDiff.sum (fun i _ => R.smooth_piece B i)
lemma away_piece {j : ℕ} {t : ℝ} (ht : t ∉ R.active j) :
    R.piece B j =ᶠ[𝓝 t] (fun _ => 0) := by
  have hh : (t-R.left j)/R.r ∉ tsupport B.β := by
    intro h
    have hu := B.away h
    exact ht ⟨sub_pos.mp ((div_pos_iff_of_pos_right R.hr).mp hu.1),
      by linarith [(div_lt_iff₀ R.hr).mp hu.2]⟩
  have hc : Continuous (fun y => (y-R.left j)/R.r) := by fun_prop
  filter_upwards [hc.continuousAt.eventually ((isClosed_tsupport _).isOpen_compl.eventually_mem hh)]
    with y hy
  exact image_eq_zero_of_notMem_tsupport (f := B.β) hy
lemma pulse_local {j : ℕ} (hj : j ∈ Finset.range R.n)
    {t : ℝ} (ht : t ∈ R.slot j) : R.pulse B =ᶠ[𝓝 t] R.piece B j := by
  have ho : ∀ᶠ y in 𝓝 t, ∀ i ∈ Finset.range R.n, i ≠ j → R.piece B i y = 0 := by
    refine (Finset.range R.n).eventually_all.mpr fun i _ => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    filter_upwards [R.away_piece B (R.other ht hij)] with y hy
    exact fun _ => hy
  filter_upwards [ho] with y hy
  exact Finset.sum_eq_single_of_mem j hj hy
lemma pulse_in (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ R.pulse B t ∧ R.pulse B t ≤ 1 := by
  obtain ⟨j,hj,h⟩ := R.in_slot t ht
  rw [(R.pulse_local B hj h).eq_of_nhds]
  exact B.bound _
lemma pulse_zero {j : ℕ} (hj : j ∈ Finset.range R.n) {t : ℝ} (ht : t ∈ R.slot j)
    (hh : t ∉ R.active j) : R.pulse B =ᶠ[𝓝 t] (fun _ => 0) :=
  (R.pulse_local B hj ht).trans (R.away_piece B hh)
lemma pulse_deriv {j : ℕ} (hj : j ∈ Finset.range R.n) {t : ℝ} (ht : t ∈ R.slot j) :
    deriv (R.pulse B) t = deriv B.β ((t-R.left j)/R.r) / R.r := by
  rw [(R.pulse_local B hj ht).deriv_eq]
  have hd : HasDerivAt (fun y => (y - R.left j)/R.r) (1/R.r) t :=
    ((hasDerivAt_id' t).sub_const _).div_const _
  change deriv (B.β ∘ fun y : ℝ => (y - R.left j) / R.r) t = _
  simpa only [mul_one_div] using
    (DifferentiableAt.hasDerivAt (f := B.β) (x := (t-R.left j)/R.r)
      ((contDiff_infty_iff_deriv.mp B.smooth).1 _)).comp t hd |>.deriv
lemma pulse_uniform {C : ℝ} (hc : ∀ x, |deriv B.β x| ≤ C)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |deriv (R.pulse B) t| ≤ C/R.r := by
  obtain ⟨j,hj,h⟩ := R.in_slot t ht
  rw [R.pulse_deriv B hj h,abs_div,abs_of_pos R.hr]
  exact div_le_div_of_nonneg_right (hc _) R.hr.le
lemma piece_area (j : ℕ) :
    (∫ t in R.edge j..R.edge (j+1), R.piece B j t) = R.r * B.area := by
  unfold piece
  rw [integral_comp_sub_right (fun y => B.β (y/R.r)),integral_comp_div B.β R.hr.ne',
    smul_eq_mul,B.integral_ext]
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (R.start j)) R.hr.le
  · rw [le_div_iff₀ R.hr]
    linarith [R.finish j]
lemma slot_area {j : ℕ} (hj : j < R.n) :
    (∫ t in R.edge j..R.edge (j+1), R.pulse B t) = R.r * B.area := by
  rw [← R.piece_area B j]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (R.inc j.le_succ)]
  exact fun _ ht => (R.pulse_local B (Finset.mem_range.mpr hj) ht).eq_of_nhds
lemma area_prefix {k : ℕ} (hk : k ≤ R.n) :
    (∫ t in (0:ℝ)..R.edge k, R.pulse B t) = k*(R.r*B.area) := by
  have hi := sum_integral_adjacent_intervals (μ := volume) (a := R.edge) (n := k)
    (fun j _ => (R.smooth B).continuous.intervalIntegrable _ _)
  rw [R.edge_zero] at hi
  rw [← hi,Finset.sum_congr rfl (g := fun _ => R.r * B.area)
    (fun j hj => R.slot_area B ((Finset.mem_range.mp hj).trans_le hk))]
  simp
def primitive (R : Train) (B : Shape) (t : ℝ) :=
  ∫ y in (0:ℝ)..t, R.pulse B y
lemma primitive_deriv (t : ℝ) : HasDerivAt (R.primitive B) (R.pulse B t) t := by
  have h := (R.smooth B).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
lemma primitive_smooth : ContDiff ℝ ∞ (R.primitive B) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (R.primitive_deriv B t).differentiableAt,?_⟩
  rw [show deriv (R.primitive B) = R.pulse B from funext fun t => (R.primitive_deriv B t).deriv]
  exact R.smooth B
lemma pulse_nonneg (t : ℝ) : 0 ≤ R.pulse B t :=
  Finset.sum_nonneg fun _ _ => (B.bound _).1
lemma primitive_mono : Monotone (R.primitive B) := by
  intro s t h
  unfold primitive
  rw [← sub_nonneg,integral_interval_sub_left ((R.smooth B).continuous.intervalIntegrable _ _)
    ((R.smooth B).continuous.intervalIntegrable _ _)]
  exact integral_nonneg h (fun x _ => R.pulse_nonneg B x)
def saw (R : Train) (B : Shape) (p k t : ℝ) := k * R.primitive B t - p*t
lemma saw_deriv (p k t : ℝ) :
    HasDerivAt (R.saw B p k) (k * R.pulse B t - p) t := by
  have hl := (R.primitive_deriv B t).const_mul k
  have hr := (hasDerivAt_id' t).const_mul p
  rw [mul_one] at hr
  exact hl.sub hr
lemma saw_smooth (p k : ℝ) : ContDiff ℝ ∞ (R.saw B p k) :=
  (contDiff_const.mul (R.primitive_smooth B)).sub (contDiff_const.mul contDiff_id)
lemma saw_reset {p k : ℝ} (h : k * (R.r * B.area) = p / R.n) (j : ℕ)
    (hj : j ≤ R.n) : R.saw B p k (R.edge j) = 0 := by
  unfold saw primitive
  rw [R.area_prefix B hj]
  unfold edge
  linear_combination (j : ℝ)*h
lemma saw_bound {p k : ℝ} (hp : 0 < p) (hk : 0 < k) (h : k * (R.r * B.area) = p / R.n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : |R.saw B p k t| ≤ p/R.n := by
  obtain ⟨j,hj,ht'⟩ := R.in_slot t ht
  have hr := Finset.mem_range.mp hj
  have h1 := R.saw_reset B h j hr.le
  have h2 := R.saw_reset B h (j+1) hr
  have h3 := mul_le_mul_of_nonneg_left (R.primitive_mono B ht'.1) hk.le
  have h4 := mul_le_mul_of_nonneg_left (R.primitive_mono B ht'.2) hk.le
  have h5 := mul_le_mul_of_nonneg_left ht'.1 hp.le
  have h6 := mul_le_mul_of_nonneg_left ht'.2 hp.le
  have h7 : p * R.edge (j+1) = p * R.edge j + p/R.n := by rw [R.stride]; ring
  unfold saw at *
  exact abs_le.mpr ⟨by linarith only [h1,h3,h6,h7],by linarith only [h2,h4,h5,h7]⟩
def times (R : Train) := ⋃ j ∈ Finset.range R.n, R.active j
lemma times_open : IsOpen R.times :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
lemma times_small : volume R.times ≤ ENNReal.ofReal (R.n * R.r) := by
  unfold times
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp [active,Real.volume_Ioo,ENNReal.ofReal_natCast,ENNReal.ofReal_mul]
lemma off_times {t : ℝ} (h : t ∉ R.times) : R.pulse B =ᶠ[𝓝 t] (fun _ => 0) := by
  have ho : ∀ᶠ y in 𝓝 t, ∀ i ∈ Finset.range R.n, R.piece B i y = 0 := by
    refine (Finset.range R.n).eventually_all.mpr fun i hi => ?_
    exact R.away_piece B (fun ht => h (mem_iUnion₂.mpr ⟨i,hi,ht⟩))
  filter_upwards [ho] with y hy
  exact Finset.sum_eq_zero hy
lemma slot_unit {j : ℕ} (hj : j < R.n) : R.slot j ⊆ Icc (0:ℝ) 1 := by
  have h₁ := R.inc (Nat.zero_le j)
  have h₂ := R.inc (show j+1 ≤ R.n from hj)
  rw [R.edge_zero] at h₁
  rw [R.edge_last] at h₂
  exact Icc_subset_Icc h₁ h₂
def rise (R : Train) (B : Shape) (j : ℕ) := R.left j + B.σ * R.r
def fall (R : Train) (B : Shape) (j : ℕ) := R.left j + (1 - B.σ) * R.r
lemma core_order (j : ℕ) :
    R.left j ≤ R.rise B j ∧ R.rise B j ≤ R.fall B j ∧ R.fall B j ≤ R.left j + R.r := by
  unfold rise fall
  have h := mul_nonneg B.positive.le R.hr.le
  exact ⟨le_add_of_nonneg_right h,add_le_add le_rfl (mul_le_mul_of_nonneg_right B.narrow R.hr.le),
    by linarith⟩
lemma core_slot (j : ℕ) : Icc (R.rise B j) (R.fall B j) ⊆ R.slot j :=
  Icc_subset_Icc ((R.start j).trans (R.core_order B j).1)
    ((R.core_order B j).2.2.trans (R.finish j))
lemma core_flat {j : ℕ} (hj : j < R.n)
    {t : ℝ} (ht : t ∈ Icc (R.rise B j) (R.fall B j)) : R.pulse B t = 1 := by
  rw [(R.pulse_local B (Finset.mem_range.mpr hj) (R.core_slot B j ht)).eq_of_nhds]
  apply B.flat
  obtain ⟨hl,hu⟩ := ht
  unfold rise at hl
  unfold fall at hu
  exact ⟨(le_div_iff₀ R.hr).mpr (by linarith),(div_le_iff₀ R.hr).mpr (by linarith)⟩
lemma core_width (j : ℕ) : R.fall B j - R.rise B j = (1-2*B.σ) * R.r := by
  unfold fall rise
  ring
lemma separate {S : Train} (hs : R.n = S.n) (hl : R.lag + R.r ≤ S.lag) :
    Disjoint R.times S.times := by
  have he (j : ℕ) : R.edge j = S.edge j := by rw [edge,edge,hs]
  rw [Set.disjoint_left]
  intro t hR hS
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hR
  obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hS
  rcases lt_trichotomy i j with h|h|h
  · have h' := R.inc (show i+1 ≤ j from h)
    rw [he j] at h'
    exact (R.within hi).2.not_ge (h'.trans (S.within hj).1.le)
  · subst j
    have h1 := hi.2
    have h2 := hj.1
    unfold left at h1 h2
    rw [he i] at h1
    linarith
  · have h' := S.inc (show j+1 ≤ i from h)
    rw [← he i] at h'
    exact (S.within hj).2.not_ge (h'.trans (R.within hi).1.le)
end Train
end FluxIteration.TimePulse
end
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace FluxIteration.TimePulse
open intervalIntegral
variable {f g : ℝ → ℝ} {K T a b : ℝ}
def avg (T : ℝ) (f : ℝ → ℝ) := (∫ t in (0:ℝ)..T, f t)/T
lemma abs_integral {a b K : ℝ} (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, |f x| ≤ K) :
    |∫ t in a..b, f t| ≤ K*(b-a) := by
  rw [← Real.norm_eq_abs]
  nth_rw 1 [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hab]
  exact fun t ht => (Real.norm_eq_abs _).le.trans (hf t (Ioc_subset_Icc_self ht))
lemma abs_avg (ht : 0 < T) (h : ∀ x, |f x| ≤ K) : |avg T f| ≤ K := by
  rw [avg,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  simpa using abs_integral ht.le (fun x _ => h x)
lemma periodic_remainder (hf : Continuous f) (hp : Function.Periodic f T)
    (ht : 0 < T) (h : ∀ x, |f x| ≤ K) (a b : ℝ) :
    |(∫ x in a..b, f x) - (b-a)*avg T f| ≤ 2*K*T := by
  let n : ℤ := ⌊(b-a)/T⌋
  let d := a + (n:ℝ) * T
  have hl : d ≤ b := by
    have h1 := (le_div_iff₀ ht).mp (Int.floor_le ((b-a)/T))
    unfold d n
    linarith
  have hu : b-d ≤ T := by
    have h2 := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one ((b-a)/T))
    unfold d n
    linarith
  have he : (∫ x in a..d, f x) = (d-a)*avg T f := by
    have eq := hp.intervalIntegral_add_zsmul_eq n a (fun _ _ => hf.intervalIntegrable _ _)
    rw [hp.intervalIntegral_add_eq a 0,zero_add,zsmul_eq_mul,zsmul_eq_mul] at eq
    unfold d avg
    rw [eq]
    field_simp
    ring
  have hB := abs_avg ht h
  have hk : 0 ≤ K := (abs_nonneg _).trans hB
  have hsmall := abs_integral hl (fun t _ => h t)
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable a d)
    (hf.intervalIntegrable d b),he]
  have hid : (d-a)*avg T f + (∫ x in d..b, f x) - (b-a)*avg T f =
      (∫ x in d..b, f x) - (b-d)*avg T f := by ring
  rw [hid]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
  have h1 := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hl)
  have h2 := mul_le_mul_of_nonneg_left hu hk
  linarith only [h1,h2,hsmall]
theorem affine_remainder (hf : Continuous f) (hp : Function.Periodic f T)
    (ht : 0 < T) (h : ∀ x, |f x| ≤ K) (a b u : ℝ) {v : ℝ} (hv : v ≠ 0) :
    |(∫ x in a..b, f (u+v*x)) - (b-a)*avg T f| ≤ 2*K*T/|v| := by
  rw [integral_comp_add_mul f hv,smul_eq_mul]
  let y := u+v*a
  let z := u+v*b
  have he : (b-a)*avg T f = v⁻¹*((z-y)*avg T f) := by
    unfold z y; field_simp; ring
  rw [he,← mul_sub,abs_mul,abs_inv,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (periodic_remainder hf hp ht h y z) (by positivity)
lemma interval_error {a b K : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc a b, |f x - g x| ≤ K) :
    |(∫ t in a..b, f t) - ∫ t in a..b, g t| ≤ K*(b-a) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact abs_integral hab h
lemma trim_integral {a b l r : ℝ} (ha : a ≤ l) (hl : l ≤ r) (hr : r ≤ b) (hf : Continuous f)
    (hs : ∀ x ∈ Icc a b, x ∉ Ioo l r → f x = 0) :
    (∫ t in a..b, f t) = ∫ t in l..r, f t := by
  have h₁ : (∫ t in a..l, f t) = 0 := by
    refine Eq.trans (b := (∫ _ in a..l, (0:ℝ))) ?_ (by simp)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    exact fun t ht => hs t ⟨ht.1,ht.2.trans (hl.trans hr)⟩ fun h => h.1.not_ge ht.2
  have h₂ : (∫ t in r..b, f t) = 0 := by
    refine Eq.trans (b := (∫ _ in r..b, (0:ℝ))) ?_ (by simp)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    exact fun t ht => hs t ⟨(ha.trans hl).trans ht.1,ht.2⟩ fun h => h.2.not_ge ht.1
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable a l) (hf.intervalIntegrable l b),
    ← integral_add_adjacent_intervals (hf.intervalIntegrable l r) (hf.intervalIntegrable r b),
    h₁,h₂,add_zero,zero_add]
variable {R : Train} {B : Shape} {j : ℕ}
lemma ramp_bound (B : Shape) {j : ℕ} (hf : Continuous f) (h : ∀ x ∈ R.slot j, |f x| ≤ K)
    (hs : ∀ x ∈ R.slot j, x ∉ R.active j → f x = 0) :
    |(∫ t in R.edge j..R.edge (j+1), f t) - ∫ t in R.rise B j..R.fall B j, f t| ≤
    2*K*B.σ*R.r := by
  have h0 := R.start j
  have h4 := R.finish j
  obtain ⟨h1,h2,h3⟩ := R.core_order B j
  rw [trim_integral h0 (le_add_of_nonneg_right R.hr.le) h4 hf hs]
  have hl := abs_integral h1 (fun t ht => h t (Icc_subset_Icc h0 (h2.trans (h3.trans h4)) ht))
  have hr := abs_integral h3 (fun t ht => h t (Icc_subset_Icc ((h0.trans h1).trans h2) h4 ht))
  have hl' : R.rise B j - R.left j = B.σ * R.r := by unfold Train.rise; ring
  have hr' : R.left j + R.r - R.fall B j = B.σ * R.r := by unfold Train.fall; ring
  rw [hl'] at hl
  rw [hr'] at hr
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable (R.left j) (R.rise B j))
       (hf.intervalIntegrable (R.rise B j) (R.left j + R.r)),
      ← integral_add_adjacent_intervals (hf.intervalIntegrable (R.rise B j) (R.fall B j))
       (hf.intervalIntegrable (R.fall B j) (R.left j+R.r)),← add_assoc,add_right_comm,add_sub_cancel_right]
  exact (abs_add_le _ _).trans ((add_le_add hl hr).trans_eq (by ring))
lemma average_core_error (R : Train) (B : Shape) {j : ℕ} {m : ℝ} (hm : |m| ≤ K) :
    |(R.fall B j - R.rise B j)*m - R.r * B.area * m| ≤ 2*K*B.σ*R.r := by
  rw [R.core_width,← sub_mul,abs_mul]
  have hl : |(1-2*B.σ)*R.r - R.r*B.area| ≤ 2*B.σ*R.r := by
    rw [abs_of_nonpos]
    · linarith only [mul_le_mul_of_nonneg_right B.upper R.hr.le]
    · linarith only [mul_le_mul_of_nonneg_right B.lower R.hr.le]
  exact (mul_le_mul hl hm (abs_nonneg _) ((abs_nonneg _).trans hl)).trans_eq (by ring)
lemma avg_slot {ε : ℝ} (he : 0 ≤ ε) (hg : Continuous g)
    {m : ℝ} (hm : ∀ t ∈ R.slot j, |m - g t| ≤ ε) (B : Shape) :
    |R.r * B.area * m - (R.n*(R.r*B.area))*(∫ t in R.edge j..R.edge (j+1), g t)| ≤ ε*R.r := by
  have hd := interval_error (R.inc j.le_succ) (continuous_const (y := m)) hg hm
  rw [intervalIntegral.integral_const,smul_eq_mul,R.stride,add_sub_cancel_left] at hd
  have hc : 0 ≤ R.n*(R.r*B.area) := mul_nonneg R.pos.le (mul_nonneg R.hr.le B.area_pos.le)
  have hid : R.r * B.area * m = (R.n*(R.r*B.area))*((1/R.n)*m) := by
    have h := R.pos.ne'
    field_simp
  rw [hid,← mul_sub,abs_mul,abs_of_nonneg hc,R.stride]
  apply le_trans (mul_le_mul_of_nonneg_left hd hc)
  calc
    _ = ε*R.r*B.area := by have h := R.pos.ne';field_simp
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg he R.hr.le) B.upper
lemma slot_estimate {u v ε : ℝ} (ht : 0 < T) (hv : v ≠ 0) (he : 0 ≤ ε)
    (hf : Continuous f) (hg : Continuous g) (hbound : ∀ x ∈ R.slot j, |f x| ≤ K)
    (hs : ∀ x ∈ R.slot j, x ∉ R.active j → f x = 0)
    {F : ℝ → ℝ} (hF : Continuous F) (hper : Function.Periodic F T) (hk : ∀ x, |F x| ≤ K)
    (hslow : ∀ t ∈ Icc (R.rise B j) (R.fall B j), |f t - F (u+v*t)| ≤ ε)
    (ha : ∀ t ∈ R.slot j, |avg T F - g t| ≤ ε) :
    |(∫ t in R.edge j..R.edge (j+1), f t) -
      (R.n*(R.r*B.area))*(∫ t in R.edge j..R.edge (j+1), g t)| ≤
      (4*K*B.σ + 2*ε)*R.r + 2*K*T/|v| := by
  have h₁ := ramp_bound B hf hbound hs
  have h₂ := interval_error (R.core_order B j).2.1 hf
    (hF.comp (show Continuous (fun t : ℝ => u+v*t) by fun_prop)) hslow
  have h₂' : ε*(R.fall B j - R.rise B j) ≤ ε*R.r := by
    have hc := R.core_order B j
    exact mul_le_mul_of_nonneg_left (by linarith [hc.1,hc.2.2]) he
  have h₃ := affine_remainder hF hper ht hk (R.rise B j) (R.fall B j) u hv
  have h₄ := average_core_error R B (j := j) (abs_avg ht hk)
  have h₅ := avg_slot he hg ha B
  simp only [Function.comp_apply] at h₂
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith only [h₁,h₂,h₂',h₃,h₄,h₅]
lemma sum_slots {R : Train} {A c : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ j < R.n, |(∫ t in R.edge j..R.edge (j+1), f t) -
      c * ∫ t in R.edge j..R.edge (j+1), g t| ≤ A) :
    |(∫ t in (0:ℝ)..1, f t) - c * ∫ t in (0:ℝ)..1, g t| ≤ (R.n:ℝ) * A := by
  have h1 := sum_integral_adjacent_intervals (μ := volume) (a := R.edge) (n := R.n)
    (fun j _ => hf.intervalIntegrable _ _)
  have h2 := sum_integral_adjacent_intervals (μ := volume) (a := R.edge) (n := R.n)
    (fun j _ => hg.intervalIntegrable _ _)
  rw [R.edge_zero,R.edge_last] at h1 h2
  rw [← h1, ← h2, Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh := Finset.sum_le_card_nsmul (Finset.range R.n) _ A
    (fun j hj => h j (Finset.mem_range.mp hj))
  simpa only [Finset.card_range,nsmul_eq_mul] using hh
lemma average_diff {ε : ℝ} (ht : 0 < T) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |f x - g x| ≤ ε) : |avg T f - avg T g| ≤ ε := by
  unfold avg
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  simpa only [sub_zero] using interval_error ht.le hf hg (fun t _ => h t)
def oscillate (R : Train) (B : Shape) (G : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) :=
  G t (R.pulse B t) (u+v*t)
theorem average_pulses (R : Train) (B : Shape) {ε : ℝ} (he : 0 ≤ ε)
    (ht : 0 < T) (u : ℝ) {v : ℝ} (hv : v ≠ 0) (G : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (oscillate R B G u v))
    (hg : Continuous fun t => avg T (G t 1))
    (hG : ∀ t, Continuous (G t 1)) (hp : ∀ t, Function.Periodic (G t 1) T)
    (hz : ∀ t x, G t 0 x = 0)
    (hK : ∀ t ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ x, |G t b x| ≤ K)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |t-y| ≤ 1/R.n →
      ∀ x, |G t 1 x - G y 1 x| ≤ ε) :
    |(∫ t in (0:ℝ)..1, oscillate R B G u v t) -
      (R.n*(R.r*B.area))*(∫ t in (0:ℝ)..1, avg T (G t 1))| ≤
      (R.n:ℝ)*((4*K*B.σ + 2*ε)*R.r + 2*K*T/|v|) := by
  apply sum_slots hf hg
  intro j hj
  have hj' := Finset.mem_range.mpr hj
  have hl : R.edge j ∈ Icc (0:ℝ) 1 := R.slot_unit hj ⟨le_rfl,R.inc j.le_succ⟩
  have hdist (t) (h : t ∈ R.slot j) : |t-R.edge j| ≤ 1/R.n := by
    have hu := h.2
    rw [R.stride] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith
  refine slot_estimate (R := R) (B := B) ht hv he hf hg ?_ ?_ (hG (R.edge j))
    (hp (R.edge j)) (hK _ hl 1 ⟨zero_le_one,le_rfl⟩) (u := u) ?_ ?_
  · exact fun x hx => hK _ (R.slot_unit hj hx) _ (R.pulse_in B x (R.slot_unit hj hx)) _
  · intro x hx hx'
    unfold oscillate
    rw [(R.pulse_zero B hj' hx hx').eq_of_nhds]
    exact hz _ _
  · intro t h
    have hs := R.core_slot B j h
    unfold oscillate
    rw [R.core_flat B hj h]
    exact hm _ (R.slot_unit hj hs) _ hl (hdist t hs) _
  · intro t h
    exact average_diff ht (hG _) (hG _) (hm _ hl _ (R.slot_unit hj h)
      ((abs_sub_comm _ _).trans_le (hdist t h)))
end FluxIteration.TimePulse
end
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace FluxIteration.TimePulse
open intervalIntegral
variable {X : Type} [MetricSpace X] {T : ℝ} {K : Set X}
structure Signal (X : Type) [MetricSpace X] (T : ℝ) where
  val : X × ℝ × ℝ × ℝ → ℝ
  cont : Continuous val
  per : ∀ x t b, Function.Periodic (fun y => val (x,t,b,y)) T
  zero : ∀ x t y, val (x,t,0,y) = 0
namespace Signal
variable (G : Signal X T)
def mean (G : Signal X T) (z : X × ℝ) := avg T (fun y => G.val (z.1,z.2,1,y))
def sample (G : Signal X T) (R : Train) (B : Shape) (u : X → ℝ) (v : ℝ) (z : X × ℝ) :=
  G.val (z.1,z.2,R.pulse B z.2,u z.1 + v*z.2)
lemma mean_ct : Continuous G.mean := by
  let f (z : X × ℝ) (y : ℝ) := G.val (z.1,z.2,1,y)
  have he : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f
    exact G.cont.comp (by fun_prop)
  exact (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) he 0 T).div_const _
lemma sample_ct (R : Train) (B : Shape) {u : X → ℝ} (hu : Continuous u) (v : ℝ) :
    Continuous (G.sample R B u v) := by
  have h := (R.smooth B).continuous
  unfold sample
  exact G.cont.comp (by fun_prop)
lemma phase_reduce (ht : 0 < T) (y : ℝ) :
    ∃ z ∈ Icc 0 T, ∀ x t b, G.val (x,t,b,z) = G.val (x,t,b,y) := by
  let n : ℤ := ⌊y/T⌋
  have hl := (le_div_iff₀ ht).mp (Int.floor_le (y/T))
  have hu := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (y/T))
  refine ⟨y-n • T,?_,fun x t b => (G.per x t b).sub_zsmul_eq n⟩
  rw [zsmul_eq_mul]
  unfold n
  exact ⟨by linarith,by linarith⟩
def Window (K : Set X) (T : ℝ) :=
  K ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) T
lemma window_compact (hk : IsCompact K) : IsCompact (Window K T) :=
  hk.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
def UniformCap (G : Signal X T) (K : Set X) (A : ℝ) :=
  ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ y, |G.val (x,t,b,y)| ≤ A
def Osc (G : Signal X T) (K : Set X) (h ε : ℝ) :=
  ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, |t-r| ≤ h →
    ∀ y, |G.val (x,t,1,y) - G.val (x,r,1,y)| ≤ ε
lemma cap (ht : 0 < T) (hk : IsCompact K) : ∃ A : ℝ, 0 < A ∧ G.UniformCap K A := by
  obtain ⟨A,h⟩ := (window_compact hk (T := T)).exists_bound_of_continuousOn G.cont.continuousOn
  refine ⟨max 1 A, lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx t ht' b hb y
  obtain ⟨z,hz,hzy⟩ := G.phase_reduce ht y
  rw [← hzy,← Real.norm_eq_abs]
  exact (h _ ⟨hx,ht',hb,hz⟩).trans (le_max_right _ _)
lemma uniform_osc (ht : 0 < T) (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ G.Osc K δ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((window_compact hk (T := T)).uniformContinuousOn_of_continuous G.cont.continuousOn) ε he
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro x hx t ht' r hr htr y
  obtain ⟨z,hz,hzy⟩ := G.phase_reduce ht y
  rw [← hzy x t,← hzy x r,← Real.dist_eq]
  refine (hd _ ⟨hx,ht',⟨zero_le_one,le_rfl⟩,hz⟩ _ ⟨hx,hr,⟨zero_le_one,le_rfl⟩,hz⟩ ?_).le
  simp only [Prod.dist_eq,dist_self,Real.dist_eq]
  simp only [max_lt_iff]
  grind
variable {A ε ℓ m c : ℝ} {R : Train} {B : Shape} {u : X → ℝ}
lemma raw_estimate (ht : 0 < T) (hK : G.UniformCap K A)
    (he : 0 ≤ ε) (hvar : G.Osc K (1/R.n) ε)
    (B : Shape) (u v : ℝ) (hv : v ≠ 0) {x : X} (hx : x ∈ K) :
    |(∫ t in (0:ℝ)..1, G.sample R B (fun _ => u) v (x,t)) -
      R.n*(R.r*B.area) * (∫ t in (0:ℝ)..1, G.mean (x,t))| ≤
      (R.n:ℝ)*((4*A*B.σ+2*ε)*R.r + 2*A*T/|v|) := by
  let F := fun t b y => G.val (x,t,b,y)
  exact average_pulses R B he ht u hv F
    ((G.sample_ct R B (u := fun _ => u) continuous_const v).comp
      (continuous_const.prodMk continuous_id))
    (G.mean_ct.comp (continuous_const.prodMk continuous_id))
    (fun t => G.cont.comp (show Continuous (fun y : ℝ => (x,t,(1:ℝ),y)) by fun_prop))
    (fun t => G.per x t 1) (fun t => G.zero x t) (hK x hx) (hvar x hx)
def allowance (A T c m ℓ ε : ℝ) (R : Train) (B : Shape) :=
  2*m*(4*A*B.σ + 2*ε) + (2*A*T/|c|)*(R.n*ℓ)
lemma norm_estimate (ht : 0 < T) (hK : G.UniformCap K A) (hA : 0 ≤ A)
    (he : 0 ≤ ε) (hvar : G.Osc K (1/R.n) ε) (hl : 0 < ℓ) (hc : c ≠ 0)
    (hr : R.n*(R.r*B.area) = ℓ*m) (u : X → ℝ) {x : X} (hx : x ∈ K) :
    |((∫ t in (0:ℝ)..1, G.sample R B u (-c/ℓ^2) (x,t)) -
      ℓ*m * (∫ t in (0:ℝ)..1, G.mean (x,t))) / ℓ| ≤ allowance A T c m ℓ ε R B := by
  rw [abs_div,abs_of_pos hl,div_le_iff₀ hl]
  have hv : -c/ℓ^2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by positivity)
  have h := G.raw_estimate ht hK he hvar B (u x) _ hv hx
  rw [hr,abs_div,abs_neg,abs_of_pos (by positivity : 0 < ℓ^2)] at h
  refine le_trans h ?_
  have h₁ : (R.n:ℝ)*R.r ≤ 2*m*ℓ := by
    have h := mul_le_mul_of_nonneg_left B.half (mul_nonneg R.pos.le R.hr.le)
    linarith only [h,hr]
  unfold allowance
  let d := 4*A*B.σ + 2*ε
  have hd : 0 ≤ d := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA)
    B.positive.le) (mul_nonneg (by norm_num) he)
  have hf : 2*A*T/(|c|/ℓ^2) = (2*A*T/|c|)*ℓ^2 := by rw [div_div_eq_mul_div]; ring
  rw [hf]
  have hm := mul_le_mul_of_nonneg_right h₁ hd
  unfold d at hm
  linarith only [hm]
variable [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
abbrev timeMeasure : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
lemma int_slab {f : X × ℝ → ℝ} (hf : Continuous f)
    (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K) :
    Integrable f (μ.prod timeMeasure) := by
  obtain ⟨C,h⟩ := (hk.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.measurable.norm measurable_const)).mpr
  filter_upwards [hs] with x hx
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
    with t ht
  exact h _ ⟨hx,Ioo_subset_Icc_self ht⟩
lemma on_slab {f g : X × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K) {a b d : ℝ}
    (h : ∀ x ∈ K, |((∫ t in (0:ℝ)..1, f (x,t)) - a * (∫ t in (0:ℝ)..1, g (x,t))) / b| ≤ d) :
    |((∫ z, f z ∂μ.prod timeMeasure) - a*(∫ z, g z ∂μ.prod timeMeasure)) / b| ≤
      d * μ.real univ := by
  have hi := int_slab hf hk hs
  have hj := int_slab hg hk hs
  rw [integral_prod f hi,integral_prod g hj,← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_sub hi.integral_prod_left (hj.integral_prod_left.const_mul a),
    ← MeasureTheory.integral_div,← Real.norm_eq_abs]
  apply MeasureTheory.norm_integral_le_of_norm_le_const
  filter_upwards [hs] with x hx
  have hp := h x hx
  rw [integral_of_le zero_le_one,integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at hp
  exact (Real.norm_eq_abs _).le.trans hp
lemma slab_estimate (ht : 0 < T) (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    (hK : G.UniformCap K A) (hA : 0 ≤ A) (he : 0 ≤ ε) (hvar : G.Osc K (1/R.n) ε)
    (hl : 0 < ℓ) (hc : c ≠ 0) (hr : R.n*(R.r*B.area) = ℓ*m) (hu : Continuous u) :
    |(∫ z, G.sample R B u (-c/ℓ^2) z / ℓ ∂μ.prod timeMeasure) -
      m*(∫ z, G.mean z ∂μ.prod timeMeasure)| ≤ allowance A T c m ℓ ε R B * μ.real univ := by
  have h := on_slab (G.sample_ct R B hu (-c/ℓ^2)) G.mean_ct hk hs
    (a := ℓ*m) (b := ℓ) (d := allowance A T c m ℓ ε R B)
    (fun _ hx => G.norm_estimate ht hK hA he hvar hl hc hr u hx)
  rw [sub_div,mul_assoc,mul_div_cancel_left₀ _ hl.ne'] at h
  rw [MeasureTheory.integral_div]
  exact h
end Signal
end FluxIteration.TimePulse
end
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace FluxIteration.TimePulse
variable {I : Type} {m : I → ℝ}
def ramps : Filter Shape := comap Shape.σ (𝓝[>] (0:ℝ))
instance ramps_live : NeBot ramps := by
  apply comap_neBot_iff_frequently.mpr
  apply Eventually.frequently
  have h : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
    with x hx hx'
  exact shape_exists x hx hx'
abbrev micro := ramps.curry ((atTop : Filter ℕ).curry (𝓝[>] (0:ℝ)))
structure Schedule (m : I → ℝ) where
  B : Shape
  n : ℕ
  ℓ : ℝ
  hn : 0 < n
  hl : 0 < ℓ
  R : I → Train
  sync : ∀ i, (R i).n = n
  width : ∀ i, (n:ℝ)*((R i).r*B.area) = ℓ*m i
  apart : Pairwise (fun i j => Disjoint (R i).times (R j).times)
def Schedule.point (S : Schedule m) := (S.B,S.n,S.ℓ)
def refinePulse (m : I → ℝ) : Filter (Schedule m) := comap Schedule.point micro
lemma micro_iff {P : Shape × ℕ × ℝ → Prop} :
    (∀ᶠ a in micro, P a) ↔
      ∀ᶠ B in ramps, ∀ᶠ n : ℕ in atTop, ∀ᶠ ℓ : ℝ in 𝓝[>] 0, P (B,n,ℓ) := Iff.rfl
lemma allocate [Fintype I] (hm : ∀ i, 0 < m i) (B : Shape)
    (n : ℕ) (hn : 0 < n) {ℓ : ℝ} (hl : 0 < ℓ)
    (hfit : ∀ i, ℓ*m i/B.area ≤ 1/((Fintype.card I:ℝ)+1)) :
    (B,n,ℓ) ∈ Set.range (Schedule.point (m := m)) := by
  let a := Fintype.equivFin I
  let step : ℝ := 1/((Fintype.card I:ℝ)+1)
  have hstep : 0 < step := by unfold step; positivity
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let lag (i : I) := ((a i).val:ℝ)*step/n
  let w (i : I) := ℓ*m i/B.area/n
  have fit (i : I) : lag i + w i ≤ 1/n := by
    unfold lag w
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    have hcard : ((a i).val:ℝ) ≤ Fintype.card I :=
      by exact_mod_cast (a i).isLt.le
    have ke : ((Fintype.card I:ℝ)+1)*step = 1 := by unfold step;field_simp
    have hh : ℓ*m i/B.area ≤ step := hfit i
    linarith only [ke,hh,mul_le_mul_of_nonneg_right hcard hstep.le]
  let R (i : I) : Train := ⟨n,lag i,w i,hn,by unfold lag; positivity,
    by unfold w; have := hm i; have := B.area_pos; positivity,fit i⟩
  have ordered (i j : I) (hij : (a i).val < (a j).val) :
      Disjoint (R i).times (R j).times := by
    apply (R i).separate (S := R j) rfl
    change lag i+w i ≤ lag j
    unfold lag w
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    have he : ((a i).val:ℝ) + 1 ≤ (a j).val := by exact_mod_cast hij
    have hh : ℓ*m i/B.area ≤ step := hfit i
    linarith only [hh,mul_le_mul_of_nonneg_right he hstep.le]
  refine ⟨⟨B,n,ℓ,hn,hl,R,fun _ => rfl,?_,?_⟩,rfl⟩
  · intro i
    change (n:ℝ)*(w i * B.area) = _
    unfold w; have := B.area_pos;field_simp
  · intro i j hij
    rcases lt_or_gt_of_ne (show (a i).val ≠ (a j).val from
      fun h => hij (a.injective (Fin.ext h))) with h|h
    · exact ordered _ _ h
    · exact (ordered _ _ h).symm
instance micro_live : NeBot micro := by
  constructor
  intro h
  have hem : ∀ᶠ _ in micro, False := by rw [h];simp
  obtain ⟨_,hs⟩ := (micro_iff.mp hem).exists
  obtain ⟨_,ht⟩ := hs.exists
  exact ht.exists.choose_spec
theorem schedules_exist [Fintype I] (hm : ∀ i, 0 < m i) : NeBot (refinePulse m) := by
  apply comap_neBot_iff_frequently.mpr
  apply Eventually.frequently
  rw [micro_iff]
  refine Eventually.of_forall fun B => ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hℓ : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ := self_mem_nhdsWithin
  have h : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ i, ℓ*m i/B.area ≤ 1/((Fintype.card I:ℝ)+1) := by
    refine eventually_all.mpr fun i => ?_
    have hh : Continuous (fun x : ℝ => x*m i/B.area) := by fun_prop
    have hu : (0:ℝ)*m i/B.area < 1/((Fintype.card I:ℝ)+1) := by
      rw [zero_mul,zero_div]; positivity
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hh.continuousAt.eventually (gt_mem_nhds hu))]
      with ℓ h
    exact le_of_lt h
  filter_upwards [hℓ,h] with ℓ hl hfit
  exact allocate hm B n hn hl hfit
lemma sched_map : Tendsto (Schedule.point (m := m)) (refinePulse m) micro := tendsto_comap
lemma sched_ramps : Tendsto (fun S : Schedule m => S.B.σ) (refinePulse m) (𝓝 0) :=
  ((tendsto_comap (f := Shape.σ) (x := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds).comp
    ((sched_map.mono_right curry_le_prod).fst)
lemma sched_n : Tendsto (fun S : Schedule m => S.n) (refinePulse m) atTop :=
  (((sched_map.mono_right curry_le_prod).snd).mono_right curry_le_prod).fst
lemma sched_h : Tendsto (fun S : Schedule m => 1/(S.n:ℝ)) (refinePulse m) (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp sched_n
theorem sched_micro {A : Type} {L : Filter A} {f : Shape → ℕ → ℝ → A}
    (hf : ∀ B n, Tendsto (f B n) (𝓝[>] 0) L) :
    Tendsto (fun S : Schedule m => f S.B S.n S.ℓ) (refinePulse m) L := by
  have h : Tendsto (fun a : Shape × ℕ × ℝ => f a.1 a.2.1 a.2.2) micro L := by
    intro s hs
    exact micro_iff.mpr (Eventually.of_forall fun B =>
      Eventually.of_forall fun n => hf B n hs)
  exact h.comp sched_map
lemma sched_ell : Tendsto (fun S : Schedule m => S.ℓ) (refinePulse m) (𝓝 0) :=
  sched_micro (f := fun _ _ x => x) (fun _ _ => tendsto_id.mono_left nhdsWithin_le_nhds)
lemma sched_nell : Tendsto (fun S : Schedule m => (S.n:ℝ) * S.ℓ) (refinePulse m) (𝓝 0) := by
  apply sched_micro (f := fun _ n x => (n:ℝ)*x)
  intro _ n
  simpa only [mul_zero] using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (n:ℝ)
variable {X : Type} [MetricSpace X] {K : Set X} {T : ℝ}
lemma Schedule.width_eq (S : Schedule m) (i : I) :
    (S.R i).n * ((S.R i).r * S.B.area) = S.ℓ*m i := by
  rw [S.sync,S.width]
lemma sched_osc (G : Signal X T) (ht : 0 < T) (hk : IsCompact K) (i : I) :
    ∀ᶠ S : Schedule m in refinePulse m, G.Osc K (1/(S.R i).n) S.B.σ := by
  have h : ∀ᶠ q in micro, G.Osc K (1/q.2.1) q.1.σ := by
    rw [micro_iff]
    refine Eventually.of_forall fun B => ?_
    obtain ⟨δ,hδ,hd⟩ := G.uniform_osc ht hk B.positive
    filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn
    refine Eventually.of_forall fun ℓ => ?_
    exact fun x hx t ht y hy hl => hd x hx t ht y hy (hl.trans (le_of_lt hn))
  filter_upwards [(sched_map (m := m)).eventually h] with S hs
  rw [S.sync]
  exact hs
lemma allowance_zero (i : I) (A T c : ℝ) :
    Tendsto (fun S : Schedule m =>
      Signal.allowance A T c (m i) S.ℓ S.B.σ (S.R i) S.B)
      (refinePulse m) (𝓝 0) := by
  have h := ((sched_ramps (m := m)).const_mul (4*A)).add (sched_ramps.const_mul 2)
  have h' := (h.const_mul (2*m i)).add (sched_nell.const_mul (2*A*T/|c|))
  simp only [Signal.allowance,Schedule.sync]
  simpa only [mul_zero,add_zero] using h'
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
theorem train_averaging (G : Signal X T) (ht : 0 < T) (hk : IsCompact K)
    (hs : ∀ᵐ x ∂μ, x ∈ K) {c : ℝ} (hc : c ≠ 0) (i : I)
    (u : Schedule m → X → ℝ) (hu : ∀ S, Continuous (u S)) :
    Tendsto (fun S : Schedule m =>
      ∫ z, G.sample (S.R i) S.B (u S) (-c/S.ℓ^2) z / S.ℓ ∂μ.prod Signal.timeMeasure)
      (refinePulse m) (𝓝 (m i * (∫ z, G.mean z ∂μ.prod Signal.timeMeasure))) := by
  obtain ⟨A,hA,hbound⟩ := G.cap ht hk
  have ha := (allowance_zero (m := m) i A T c).mul_const (μ.real univ)
  rw [zero_mul] at ha
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ha.eventually (gt_mem_nhds he),sched_osc (m := m) G ht hk i] with S hS hosc
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (G.slab_estimate ht hk hs hbound hA.le S.B.positive.le hosc
    S.hl hc (S.width_eq i) (hu S)) hS
namespace Schedule
variable (S : Schedule m)
def amplitude (S : Schedule m) (i : I) := (S.R i).pulse S.B
def correction (S : Schedule m) (i : I) (p Q : ℝ) := (S.R i).saw S.B p (Q/S.ℓ)
def live (S : Schedule m) := ⋃ i, (S.R i).times
lemma corr_size (i : I) {p Q : ℝ} (hp : 0 < p) (hQ : 0 < Q)
    (h : m i = p/Q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |S.correction i p Q t| ≤ p/S.n := by
  have h1 := S.width_eq i
  rw [h] at h1
  have h2 := (S.R i).pos
  have h3 := S.hl
  have ha : Q/S.ℓ*((S.R i).r*S.B.area) = p/(S.R i).n := by
    rw [eq_div_iff h2.ne']
    calc
      _ = Q/S.ℓ*((S.R i).n*((S.R i).r*S.B.area)) := by ring
      _ = _ := by rw [h1];field_simp
  simpa only [correction,S.sync] using (S.R i).saw_bound S.B hp (div_pos hQ h3) ha ht
lemma corr_time (i : I) (p Q t : ℝ) :
    HasDerivAt (S.correction i p Q) ((Q/S.ℓ)*S.amplitude i t - p) t :=
  (S.R i).saw_deriv S.B p (Q/S.ℓ) t
lemma unique {i j : I} {t : ℝ} (hi : t ∈ (S.R i).times)
    (hj : t ∈ (S.R j).times) : i = j :=
  by_contradiction fun h => Set.disjoint_left.mp (S.apart h) hi hj
lemma small (i : I) : volume (S.R i).times ≤ ENNReal.ofReal (2*m i*S.ℓ) := by
  refine (S.R i).times_small.trans (ENNReal.ofReal_le_ofReal ?_)
  have h := mul_le_mul_of_nonneg_left S.B.half
    (mul_nonneg (S.R i).pos.le (S.R i).hr.le)
  linarith only [h, S.width_eq i]
lemma live_small [Fintype I] (hm : ∀ i, 0 < m i) :
    volume S.live ≤ ENNReal.ofReal ((∑ i, 2*m i)*S.ℓ) := by
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hm i).le) S.hl.le)]
  unfold live
  exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => S.small i)
def rampBound (B : Shape) := B.deriv_bound.choose
lemma ramp_bound_pos : 0 < rampBound S.B := S.B.deriv_bound.choose_spec.1
lemma speed (i : I) (hi : 0 < m i) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    S.ℓ * |deriv (S.amplitude i) t| ≤ rampBound S.B * S.n / m i := by
  have hb := (S.R i).pulse_uniform S.B S.B.deriv_bound.choose_spec.2 t ht
  refine (mul_le_mul_of_nonneg_left hb S.hl.le).trans ?_
  have hn : 0 < (S.n:ℝ) := Nat.cast_pos.mpr S.hn
  have hr := (S.R i).hr
  rw [le_div_iff₀ hi,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hr]
  have hw := S.width i
  have hh := mul_le_mul_of_nonneg_left S.B.upper (mul_nonneg hn.le hr.le)
  have hk : S.ℓ*m i ≤ (S.n:ℝ)*(S.R i).r := by linarith only [hw,hh]
  change S.ℓ * rampBound S.B * m i ≤ _
  linarith only [mul_le_mul_of_nonneg_left hk S.ramp_bound_pos.le]
end Schedule
end FluxIteration.TimePulse
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {c s d r : ℝ} {v : ℝ → ℝ}
open Function
lemma osc_periodic (s d c r : ℝ) (v : ℝ → ℝ) :
    Periodic (waveOsc s d c r v) phasePeriod := by
  unfold waveOsc selectedProfile selectedCell
  split
  · rename_i h
    exact h.choose_spec.1.per
  · exact fun _ => rfl
def U (c : ℝ) (v : ℝ → ℝ) (x : WaveArgs) : ℝ :=
  waveOsc x.1 x.2.1 c x.2.2.1 v x.2.2.2
def Df (v : ℝ → ℝ) (x : WaveArgs) : ℝ := totalD x.2.1 x.2.2.1 v x.2.2.2
def press (c : ℝ) (v : ℝ → ℝ) (x : WaveArgs) : ℝ :=
  TravellingCell.pressure (x.1 + U c v x) (Df v x)
def tau (c : ℝ) (v : ℝ → ℝ) (x : WaveArgs) : ℝ :=
  (press c v (x.1,x.2.1,0,x.2.2.2) - press c v x) / c
lemma tau_zero (s d c t : ℝ) (v : ℝ → ℝ) :
    tau c v (s,d,0,t) = 0 := by simp [tau]
lemma tau_value (H : ValidWave s d c v) (r t : ℝ) :
    tau c v (s,d,r,t) = (TravellingCell.pressure s d -
      TravellingCell.pressure (s+waveOsc s d c r v t) (totalD d r v t)) / c := by
  simp [tau,press,U,Df,H.zero_cutoff,totalD]
theorem tau_derivative (H : ValidWave s d c v) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun y => tau c v (s,d,r,y)) (waveOsc s d c r v t) t := by
  simp_rw [tau_value H]
  have hd := (((H.profile r hr).pressure_eq t).const_sub
    (TravellingCell.pressure s d)).div_const c
  have he : -(-c * waveOsc s d c r v t)/c = waveOsc s d c r v t := by
    field_simp [H.speed]
  rw [he] at hd
  exact hd
lemma U_reg (H : ValidWave s d c v) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ContDiffAt ℝ ∞ (U c v) (s,d,r,t) := H.joint_smooth hr t
lemma press_reg (H : ValidWave s d c v) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ContDiffAt ℝ ∞ (press c v) (s,d,r,t) := by
  have h := U_reg H hr t
  have hg := H.smooth
  unfold press TravellingCell.pressure Df totalD
  fun_prop
theorem tau_reg (H : ValidWave s d c v) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ContDiffAt ℝ ∞ (tau c v) (s,d,r,t) := by
  unfold tau
  exact ((ContDiffAt.comp (f := fun x : WaveArgs => (x.1,x.2.1,(0:ℝ),x.2.2.2))
    (s,d,r,t) (press_reg H (left_mem_Icc.mpr zero_le_one) t) (by fun_prop)).sub
      (press_reg H hr t)).div_const c
def phaseAxis : WaveArgs := (0,0,0,1)
def massAxis : WaveArgs := (1,0,0,0)
def phaseAdd (x : WaveArgs) (t : ℝ) := x+t • phaseAxis
lemma shift_arg (s d r θ t : ℝ) :
    phaseAdd (s,d,r,θ) t = (s,d,r,θ+t) := by
  simp [phaseAdd,phaseAxis,Prod.smul_mk,Prod.mk_add_mk]
lemma tau_per (hp : Periodic v phasePeriod) (c : ℝ) (x : WaveArgs) :
    tau c v (phaseAdd x phasePeriod) = tau c v x := by
  obtain ⟨s,d,r,t⟩ := x
  rw [shift_arg]
  simp only [tau,press,U,Df,osc_periodic s d c r v t,osc_periodic s d c 0 v t,
    totalD,hp t]
def Repeats {Y : Type} (f : WaveArgs → Y) : Prop :=
  ∀ x, f (phaseAdd x phasePeriod) = f x
lemma Repeats.differential {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : WaveArgs → Y} (hf : Repeats f) : Repeats (fderiv ℝ f) := by
  intro x
  let a := phasePeriod • phaseAxis
  have ht (y) := (hasFDerivAt_id (𝕜 := ℝ) y).add_const a
  have he : f ∘ (fun y => id y + a) = f := funext hf
  by_cases hd : DifferentiableAt ℝ f (x+a)
  · have heq := hd.hasFDerivAt.comp x (ht x)
    rw [he] at heq
    exact heq.fderiv.symm
  · have hn : ¬ DifferentiableAt ℝ f x := by
      intro hx
      have hx' : DifferentiableAt ℝ f (id (x+a)-a) := by simpa using hx
      have hx'' := hx'.comp (x+a) (differentiableAt_id.sub_const a)
      have hh : f ∘ (fun y => id y - a) = f := by
        funext y
        have := hf (y-a)
        change f (y-a+a) = _ at this
        simpa using this.symm
      rw [hh] at hx''
      exact hd hx''
    exact (fderiv_zero_of_not_differentiableAt hd).trans (fderiv_zero_of_not_differentiableAt hn).symm
lemma Repeats.all {Y : Type} {f : WaveArgs → Y} (hf : Repeats f) (s d r : ℝ) :
    Periodic (fun t => f (s,d,r,t)) phasePeriod := by
  intro x
  simpa only [shift_arg] using hf (s,d,r,x)
def anti (v : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, v x
lemma anti_deriv (hv : Continuous v) (t) : HasDerivAt (anti v) (v t) t :=
  intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
lemma anti_regular (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (anti v) := by
  apply contDiff_infty_iff_deriv.mpr
  have hd (t) := anti_deriv hv.continuous t
  exact ⟨fun t => (hd t).differentiableAt,(show deriv (anti v) = v from
    funext fun t => (hd t).deriv).symm ▸ hv⟩
lemma anti_per (H : ValidWave s d c v) : Periodic (anti v) phasePeriod := by
  intro t
  have hn := H.mean
  unfold cycleAvg at hn
  have hc := H.smooth.continuous
  have h0 := H.per.intervalIntegral_add_eq t 0
  rw [zero_add] at h0
  unfold anti
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (t+phasePeriod)),h0]
  have hp := phasePeriod_pos
  have hi : (∫ z in (0:ℝ)..phasePeriod, v z) = 0 := by
    field_simp at hn
    simpa only [mul_zero] using hn
  rw [hi,add_zero]
lemma tau_dir (H : ValidWave s d c v) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    fderiv ℝ (tau c v) (s,d,r,t) phaseAxis = waveOsc s d c r v t := by
  have hp := ((hasDerivAt_const t s).prodMk ((hasDerivAt_const t d).prodMk
    ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))))
  exact (((tau_reg H hr t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (l := tau c v) t hp).unique
    (tau_derivative H hr t)
lemma U_dir (H : ValidWave s d c v) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    fderiv ℝ (U c v) (s,d,r,t) phaseAxis = deriv (waveOsc s d c r v) t := by
  have hp := ((hasDerivAt_const t s).prodMk ((hasDerivAt_const t d).prodMk
    ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))))
  exact (((U_reg H hr t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp).deriv.symm
lemma U_mass (H : ValidWave s d c v) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    |fderiv ℝ (U c v) (s,d,r,t) massAxis| ≤ 1/2 := by
  have hp := ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (d,r,t)))
  have he : deriv (fun y => waveOsc y d c r v t) s = fderiv ℝ (U c v) (s,d,r,t) massAxis :=
    (((U_reg H hr t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (l := U c v) s hp).deriv
  rw [← he]
  exact H.level_deriv hr t
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω D D' U U' : Set (E (N+1))} {I I' : Set ℝ} {T : ℝ}
    {u v φ ψ A : E (N+1) × ℝ → ℝ} {g G F : E (N+1) × ℝ → Fin (N+1) → ℝ}
    {z : E (N+1) × ℝ} {r R a : ℝ}
section SpatialShift
local instance interior_addHaar (n : ℕ) :
    (volume : Measure (E (n+1) × ℝ)).IsAddHaarMeasure := by
  change ((volume : Measure (E (n+1))).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
variable {S W : Set (E (N+1) × ℝ)} {w : E (N+1) × ℝ}
end SpatialShift
section DifferenceQuotients
variable {S : Set (E (N+1) × ℝ)} {V : Set ℝ}
def spatialAxis (i : Fin (N+1)) : E (N+1) × ℝ := (EuclideanSpace.single i 1, 0)
end DifferenceQuotients
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω D D' U U' : Set (E (N+1))} {I I' : Set ℝ} {T : ℝ}
    {u v φ ψ A : E (N+1) × ℝ → ℝ} {g G F : E (N+1) × ℝ → Fin (N+1) → ℝ}
    {z : E (N+1) × ℝ} {r R a : ℝ}
section KernelConstruction
def int_kernel (f : E (N+1) → ℝ) (b : ℝ → ℝ) (r : ℝ) (p : E (N+1) × ℝ) :=
  (r ^ Module.finrank ℝ (E (N+1)))⁻¹ * f (r⁻¹ • p.1) * b p.2
variable {f : E (N+1) → ℝ} {b : ℝ → ℝ} {τ C : ℝ}
theorem int_kernel_smooth (hf : ContDiff ℝ 1 f) (hb : ContDiff ℝ 1 b) (r : ℝ) :
    ContDiff ℝ 1 (int_kernel f b r) := by
  unfold int_kernel
  fun_prop
theorem int_prod_mul (f : E (N+1) → ℝ) (b : ℝ → ℝ) :
    (∫ p : E (N+1) × ℝ, f p.1 * b p.2) = (∫ x, f x) * ∫ t, b t :=
  integral_prod_mul (μ := volume) (ν := volume) f b
theorem int_kernel_mass (hf : (∫ x, f x) = 1) (hb : (∫ t, b t) = 1) (hr : 0 < r) :
    (∫ p, int_kernel f b r p) = 1 := by
  unfold int_kernel
  rw [int_prod_mul (fun x => (r ^ Module.finrank ℝ (E (N+1)))⁻¹ * f (r⁻¹ • x)) b,
    integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hr.le,
    smul_eq_mul, hf, hb, mul_one, mul_one, inv_mul_cancel₀ (by positivity)]
theorem int_ray_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (hf : ContDiff ℝ 1 f) (x v : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f (x+t • v) v) t := by
  have h : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
theorem int_kernel_partial (hf : ContDiff ℝ 1 f) (hb : ContDiff ℝ 1 b) (r : ℝ)
    (p : E (N+1) × ℝ) (i : Fin (N+1)) :
    partialX (int_kernel f b r) p i =
      (r ^ Module.finrank ℝ (E (N+1)))⁻¹ * r⁻¹ *
        grad f (r⁻¹ • p.1) i * b p.2 := by
  have h₁ := int_ray_deriv (int_kernel_smooth hf hb r) p (spatialAxis i) 0
  have h₂ := ((int_ray_deriv hf (r⁻¹ • p.1) (r⁻¹ • EuclideanSpace.single i 1) 0).const_mul
    (r ^ Module.finrank ℝ (E (N+1)))⁻¹).mul_const (b p.2)
  simp only [zero_smul, add_zero] at h₁ h₂
  have heq : (fun s : ℝ => int_kernel f b r (p + s • spatialAxis i)) =
      (fun s : ℝ => (r ^ Module.finrank ℝ (E (N+1)))⁻¹ *
        f (r⁻¹ • p.1 + s • r⁻¹ • EuclideanSpace.single i 1) * b p.2) := by
    funext s
    simp only [int_kernel, spatialAxis, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, smul_zero, add_zero, smul_add, smul_comm r⁻¹ s]
  rw [heq] at h₁
  have h := h₁.unique h₂
  rw [map_smul, smul_eq_mul, ← mul_assoc] at h
  exact h
theorem int_kernel_support (hr : 0 < r)
    (hf : tsupport f ⊆ closedBall 0 1) (hb : tsupport b ⊆ closedBall 0 τ) :
    tsupport (int_kernel f b r) ⊆ closedBall 0 r ×ˢ closedBall 0 τ := by
  apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
  intro p hp
  have h₁ : f (r⁻¹ • p.1) ≠ 0 := fun h => hp (by simp [int_kernel,h])
  have h₂ : b p.2 ≠ 0 := fun h => hp (by simp [int_kernel,h])
  refine ⟨?_,hb (subset_tsupport _ h₂)⟩
  have h := mem_closedBall.mp (hf (subset_tsupport _ h₁))
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr, mul_one] at h
  exact mem_closedBall.mpr (by rwa [dist_zero_right])
end KernelConstruction
section TranslatedKernel
variable {r τ C : ℝ} {w : E (N+1) × ℝ} {S : Set (E (N+1) × ℝ)}
def int_rect (z : E (N+1) × ℝ) (r τ : ℝ) := closedBall z.1 r ×ˢ closedBall z.2 τ
theorem int_rect_subset (z : E (N+1) × ℝ) {δ : ℝ} (hr : r ≤ δ) (ht : τ ≤ δ) :
    int_rect z r τ ⊆ closedBall z δ := by
  intro p hp
  rw [mem_closedBall, Prod.dist_eq]
  exact max_le ((mem_closedBall.mp hp.1).trans hr) ((mem_closedBall.mp hp.2).trans ht)
end TranslatedKernel
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω D D' U U' : Set (E (N+1))} {I I' : Set ℝ} {T : ℝ}
    {u v φ ψ A : E (N+1) × ℝ → ℝ} {g G F : E (N+1) × ℝ → Fin (N+1) → ℝ}
    {z : E (N+1) × ℝ} {r R a : ℝ}
def InteriorBounded (Ω : Set (E (N+1))) (T : ℝ)
    (g : E (N+1) × ℝ → Fin (N+1) → ℝ) : Prop :=
  ∀ S : Set (E (N+1) × ℝ), IsCompact S → S ⊆ spaceTime Ω T → ∃ M : ℝ, 0 < M ∧
    ∀ p ∈ S, ∀ i, |g p i| ≤ M
def InteriorLipschitz (Ω : Set (E (N+1))) (T : ℝ) (u : E (N+1) × ℝ → ℝ) : Prop :=
  ∀ S : Set (E (N+1) × ℝ), IsCompact S → S ⊆ spaceTime Ω T →
    ∃ L : ℝ, 0 < L ∧ ParabolicHolderOn S u 1 L
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open CrossDiffusion.Parabolic
open scoped NNReal ENNReal RealInnerProductSpace
namespace FluxIteration
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p : Profile N} {M M' t₀ t₁ δ : ℝ} {u v S D φ ψ : Z N → ℝ}
    {g h GS GD F G Ψ : Vec N}
def Profile.gs (p : Profile N) (z : Z N) (i : Fin (N+1)) := p.gr z i + p.gm z i
def Profile.gd (p : Profile N) (z : Z N) (i : Fin (N+1)) := p.gr z i - p.gm z i
def psiDiv (Ψ : Vec N) (z : Z N) := ∑ i, partialX (fun p => Ψ p i) z i
def psiTime (Ψ : Vec N) (z : Z N) (i : Fin (N+1)) := partialT (fun p => Ψ p i) z
def sumFlux (S D : Z N → ℝ) (GS GD : Vec N) (z : Z N) (i : Fin (N+1)) :=
  (1 + S z / 2) * GS z i - D z * GD z i / 2
def diffFlux (S D : Z N → ℝ) (GS GD : Vec N) (z : Z N) (i : Fin (N+1)) :=
  (1 - S z / 2) * GD z i + D z * GS z i / 2
end FluxIteration
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open CrossDiffusion.Parabolic
open scoped NNReal ENNReal RealInnerProductSpace
namespace FluxIteration
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p : Profile N} {M M' t₀ t₁ δ : ℝ} {u v S D φ ψ : Z N → ℝ}
    {g h GS GD F G Ψ : Vec N}
theorem psiDiv_C2 (h : ∀ i, ContDiff ℝ 3 (fun p => Ψ p i)) : ContDiff ℝ 2 (psiDiv Ψ) := by
  unfold psiDiv
  apply ContDiff.sum
  intro i _
  exact ((h i).fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
    (contDiff_const (c := spatialAxis i))
end FluxIteration
end
end
section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
open FluxIteration FluxIteration.TimePulse
namespace CrossDiffusion.Parabolic.Compactness.Cell
variable {I : Type} {m : I → ℝ}
    {N : ℕ} {Ω : Set (E (N+1))} {t₀ C : ℝ} {p : Profile N}
    {e A : Schedule m → ℝ} {W : Field N}
    {f g gz : Schedule m → Field N}
def lit (S : Schedule m) : Set (ST N) := {y | y.2 ∈ S.live}
theorem lit_measurable (N : ℕ) (S : Schedule m) :
    MeasurableSet (lit (N := N) S) := by
  have h : IsOpen S.live := isOpen_iUnion (fun i => (S.R i).times_open)
  exact h.measurableSet.preimage measurable_snd
theorem measure_bound [Fintype I] (_hΩ : IsBoundedLipschitzDomain Ω) (t₀ : ℝ)
    (hm : ∀ i, 0 < m i) :
    ∃ D : ℝ, 0 < D ∧ ∀ S : Schedule m,
      (volume.restrict (Ω ×ˢ Ioo t₀ 1)).real (lit S) ≤ D * S.ℓ := by
  have hm₀ : 0 ≤ ∑ i, 2*m i :=
    Finset.sum_nonneg fun i _ => mul_nonneg zero_le_two (hm i).le
  refine ⟨volume.real Ω * (∑ i, 2*m i) + 1,by positivity,?_⟩
  intro S
  have he : lit S ∩ (Ω ×ˢ Ioo t₀ 1) = Ω ×ˢ (S.live ∩ Ioo t₀ 1) := by
    ext y
    simp only [lit,mem_prod,mem_inter_iff,mem_ofPred_eq,and_left_comm]
  have hs := S.hl
  have hv : volume.real (S.live ∩ Ioo t₀ 1) ≤ (∑ i, 2*m i)*S.ℓ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (inter_subset_left (s := S.live) (t := Ioo t₀ 1))).trans (S.live_small hm))
    rw [ENNReal.toReal_ofReal (mul_nonneg hm₀ hs.le)] at h
    exact h
  rw [measureReal_restrict_apply (lit_measurable N S),he,volume_real_prod]
  refine le_trans (mul_le_mul_of_nonneg_left hv measureReal_nonneg) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.le
theorem amp_clock {k : ℕ} (hk : k ≤ 2*(N+3))
    (hA : ∀ᶠ S in refinePulse m, 1 ≤ A S)
    (hscale : Tendsto (fun S => A S ^ (2*(N+3)) * S.ℓ) (refinePulse m) (𝓝 0)) :
    Tendsto (fun S => A S ^ k * S.ℓ) (refinePulse m) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale ?_ ?_
  · filter_upwards [hA] with S hS
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hS) _) S.hl.le
  filter_upwards [hA] with S hS
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS hk) S.hl.le
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
def unit (w : Pulse N) (j : Fin (N+1)) := w.q j / ‖w.q‖
def ratio (w : Pulse N) := ‖w.q‖ / w.Q
def spacePhase (w : Pulse N) (ℓ : ℝ) (x : E (N+1)) :=
  (∑ j, w.unit j * x j) / ℓ
def phase (w : Pulse N) (ℓ : ℝ) (z : Z N) :=
  w.spacePhase ℓ z.1 + (-w.c / ℓ^2) * z.2
def oscS (w : Pulse N) (s d μ y : ℝ) :=
  if μ = 0 then 0 else waveOsc s d w.c μ w.v y
def oscD (w : Pulse N) (μ y : ℝ) := μ * w.v y
def oscGS (w : Pulse N) (s d μ y : ℝ) :=
  if μ = 0 then 0 else deriv (waveOsc s d w.c μ w.v) y
def oscGD (w : Pulse N) (μ y : ℝ) := μ * deriv w.v y
def oscQ (w : Pulse N) (s d μ y : ℝ) :=
  μ * w.Q + response s d w.c (w.oscS s d μ y) (d + w.oscD μ y)
    (w.oscGS s d μ y) (w.oscGD μ y)
structure Layout (Ω : Set (E (N+1))) (p : Profile N) (η : ℝ) (I : Type) where
  U : I → Set (Z N)
  K : I → Set (Z N)
  w : I → Pulse N
  χ : ∀ i, Bump (K i) (U i)
  site : ∀ i, Site Ω p η (w i) (U i)
  compact : ∀ i, IsCompact (K i)
  inside : ∀ i, K i ⊆ U i
  nonempty : ∀ i, (K i).Nonempty
  apart : Pairwise (fun i j => Disjoint (tsupport (χ i).f) (tsupport (χ j).f))
namespace Layout
variable (P : Layout Ω p η I)
def m (P : Layout Ω p η I) (i : I) := (P.w i).ratio
def amp (S : Schedule P.m) (i : I) (z : Z N) := (P.χ i).f z * S.amplitude i z.2
def angle (S : Schedule P.m) (i : I) (z : Z N) := (P.w i).phase S.ℓ z
def termS (S : Schedule P.m) (i : I) (z : Z N) :=
  (P.w i).oscS (p.s z) (p.d z) (P.amp S i z) (P.angle S i z)
def termD (S : Schedule P.m) (i : I) (z : Z N) :=
  (P.w i).oscD (P.amp S i z) (P.angle S i z)
def termGS (S : Schedule P.m) (i : I) (z : Z N) (j : Fin (N+1)) :=
  (P.w i).unit j * (P.w i).oscGS (p.s z) (p.d z) (P.amp S i z) (P.angle S i z) / S.ℓ
def termGD (S : Schedule P.m) (i : I) (z : Z N) (j : Fin (N+1)) :=
  (P.w i).unit j * (P.w i).oscGD (P.amp S i z) (P.angle S i z) / S.ℓ
def termQ (S : Schedule P.m) (i : I) (z : Z N) (j : Fin (N+1)) :=
  (P.w i).unit j * (P.w i).oscQ (p.s z) (p.d z) (P.amp S i z) (P.angle S i z) / S.ℓ -
    (P.χ i).f z * (P.w i).q j
variable [Fintype I]
def leadS (S : Schedule P.m) (z : Z N) := p.s z + ∑ i, P.termS S i z
def leadD (S : Schedule P.m) (z : Z N) := p.d z + ∑ i, P.termD S i z
def leadGS (S : Schedule P.m) (z : Z N) (j : Fin (N+1)) := p.gs z j + ∑ i, P.termGS S i z j
def leadGD (S : Schedule P.m) (z : Z N) (j : Fin (N+1)) := p.gd z j + ∑ i, P.termGD S i z j
def leadQ (S : Schedule P.m) (z : Z N) (j : Fin (N+1)) := p.q z j + ∑ i, P.termQ S i z j
def region (P : Layout Ω p η I) := ⋃ i, tsupport (P.χ i).f
structure Expansion (δ : ℝ) (S : Schedule P.m) (ε : ℝ) (r : Profile N) : Prop where
  approx : Approx Ω r
  int : Integrable r.q (cyl Ω)
  wgt : Integrable r.J (cyl Ω)
  early : ∀ z ∈ spaceTime Ω 1, z ∉ P.region → r.s z = p.s z ∧ r.d z = p.d z ∧ r.q z = p.q z
  earlyGrad : ∀ᵐ z ∂cyl Ω, z ∉ P.region → r.gs z = p.gs z ∧ r.gd z = p.gd z
  lower : ∀ z ∈ spaceTime Ω 1, z ∈ P.region → δ ≤ r.s z
  s : ∀ z ∈ spaceTime Ω 1, |r.s z - P.leadS S z| ≤ ε
  d : ∀ z ∈ spaceTime Ω 1, |r.d z - P.leadD S z| ≤ ε
  q : ∀ j, cost (cyl Ω) (fun z => r.q z j) (fun z => P.leadQ S z j) ≤ ε
  gs : ∀ j, cost (cyl Ω) (fun z => r.gs z j) (fun z => P.leadGS S z j) ≤ ε
  gd : ∀ j, cost (cyl Ω) (fun z => r.gd z j) (fun z => P.leadGD S z j) ≤ ε
end Layout
end FluxIteration.Pulse
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
section Responses
theorem Site.valid (h : Site Ω p η w U) (hz : z ∈ U) :
    ValidWave (p.s z) (p.d z) w.c w.v := (h.wave z hz).self_of_nhds
theorem ratio_pos (w : Pulse N) : 0 < w.ratio :=
  div_pos (norm_pos_iff.mpr w.pos) w.Qpos
theorem spacePhase_cont (w : Pulse N) (ℓ : ℝ) : Continuous (w.spacePhase ℓ) := by
  unfold spacePhase
  fun_prop
theorem oscS_eq (hv : ValidWave s d w.c w.v) :
    w.oscS s d μ y = waveOsc s d w.c μ w.v y := by
  unfold oscS
  split
  · subst μ
    rw [hv.zero_cutoff]
  · rfl
theorem oscGS_eq (hv : ValidWave s d w.c w.v) :
    w.oscGS s d μ y = deriv (waveOsc s d w.c μ w.v) y := by
  unfold oscGS
  split
  · subst μ
    rw [hv.zero_cutoff]
    simp
  · rfl
theorem oscGD_eq (hv : ValidWave s d w.c w.v) :
    w.oscGD μ y = deriv (totalD d μ w.v) y :=
  (totalD_deriv hv.smooth d μ y).symm
theorem osc_positive (hv : ValidWave s d w.c w.v) (hμ : μ ∈ Icc (0:ℝ) 1) (y : ℝ) :
    |d + w.oscD μ y| < s + w.oscS s d μ y := by
  rw [oscS_eq hv]
  exact hv.positive μ hμ y
theorem osc_pos (hv : ValidWave s d w.c w.v) (hμ : μ ∈ Icc (0:ℝ) 1) (y : ℝ) :
    0 < s + w.oscS s d μ y :=
  (abs_nonneg _).trans_lt (osc_positive hv hμ y)
theorem oscGS_formula (hv : ValidWave s d w.c w.v) (hμ : μ ∈ Icc (0:ℝ) 1) :
    w.oscGS s d μ y = ((d + w.oscD μ y)*w.oscGD μ y/2 - w.c*w.oscS s d μ y) /
      (1 + (s+w.oscS s d μ y)/2) := by
  apply (eq_div_iff (show 1 + (s+w.oscS s d μ y)/2 ≠ 0 by
    have := osc_pos hv hμ y
    positivity)).mpr
  rw [oscGS_eq hv,oscS_eq hv,oscGD_eq hv]
  change _ = totalD d μ w.v y * _ / 2 - _
  linarith [(hv.profile μ hμ).ode y]
theorem oscQ_one (hv : ValidWave s d w.c w.v) (y : ℝ) :
    w.oscQ s d 1 y = w.Q + waveError s d w.c w.v y := by
  rw [oscQ,oscS_eq hv,oscGS_eq hv,oscGD_eq hv,one_mul]
  rfl
theorem oscS_zero (w : Pulse N) (s d y : ℝ) : w.oscS s d 0 y = 0 := by simp [oscS]
theorem oscD_zero (w : Pulse N) (y : ℝ) : w.oscD 0 y = 0 := zero_mul _
theorem oscGS_zero (w : Pulse N) (s d y : ℝ) : w.oscGS s d 0 y = 0 := by simp [oscGS]
theorem oscGD_zero (w : Pulse N) (y : ℝ) : w.oscGD 0 y = 0 := zero_mul _
theorem oscQ_zero (w : Pulse N) (s d y : ℝ) : w.oscQ s d 0 y = 0 := by
  simp [oscQ,response,oscS_zero,oscGS_zero,oscD_zero,oscGD_zero]
end Responses
inductive Gauge
  | weighted
  | raw
  | distant
  deriving DecidableEq
def Gauge.factor : Gauge → ℝ → ℝ → ℝ
  | .weighted, s, _ => extraWeight s
  | .raw, _, _ => 1
  | .distant, s, d => outside (d/s) * extraWeight s
def Gauge.density (k : Gauge) (p : Profile N) (z : Z N) :=
  k.factor (p.s z) (p.d z) * p.L z
theorem Gauge.densityJ (p : Profile N) : Gauge.weighted.density p = p.J := rfl
theorem Gauge.densityL (p : Profile N) : Gauge.raw.density p = p.L := by
  funext z
  exact one_mul _
theorem Gauge.densityB (p : Profile N) : Gauge.distant.density p = p.B := by
  funext z
  exact mul_assoc _ _ _
theorem Gauge.integrable (k : Gauge) (hp : Valid Ω p) :
    Integrable (k.density p) (cyl Ω) := by
  cases k
  · exact hp.intJ
  · rw [densityL]
    exact hp.intL
  · rw [densityB]
    exact hp.intB
inductive Meter
  | gauge (k : Gauge)
  | expense
  | signedQ
  | signedGS
  | signedGD
  deriving DecidableEq
instance : Fintype Meter :=
  ⟨{.gauge .weighted,.gauge .raw,.gauge .distant,.expense,.signedQ,.signedGS,.signedGD},by
    intro i
    cases i with
    | gauge k => cases k <;> simp
    | _ => simp⟩
def Meter.read : Meter → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | .gauge k, s, d, _, _, Q => k.factor s d * |Q|
  | .expense, s, d, u, v, _ => waveCost s d u v
  | .signedQ, _, _, _, _, Q => Q
  | .signedGS, _, _, u, _, _ => u
  | .signedGD, _, _, _, v, _ => v
def output (w : Pulse N) (k : Meter) (s d μ y : ℝ) := k.read
  (s+w.oscS s d μ y) (d+w.oscD μ y)
  (w.oscGS s d μ y) (w.oscGD μ y) (w.oscQ s d μ y)
theorem output_zero (w : Pulse N) (k : Meter) (s d y : ℝ) : w.output k s d 0 y = 0 := by
  cases k <;> simp [output,Meter.read,oscS_zero,oscD_zero,oscGS_zero,oscGD_zero,oscQ_zero,
    waveCost]
theorem output_periodic (k : Meter) (hv : ValidWave s d w.c w.v)
    (hμ : μ ∈ Icc (0:ℝ) 1) :
    Function.Periodic (w.output k s d μ) phasePeriod := by
  intro y
  simp only [output,oscQ,oscS_eq hv,oscD,oscGS_eq hv,oscGD,hv.per y,
    periodic_deriv hv.per y,(hv.profile μ hμ).osc_per y,
    periodic_deriv (hv.profile μ hμ).osc_per y]
theorem output_J (hv : ValidWave s d w.c w.v) :
    w.output (.gauge .weighted) s d 1 = waveWeighted s d w.c w.Q w.v := by
  funext y
  rw [output,Meter.read,Gauge.factor,oscQ_one hv,oscS_eq hv]
  rfl
theorem output_L (hv : ValidWave s d w.c w.v) :
    w.output (.gauge .raw) s d 1 = raw s d w.c w.Q w.v := by
  funext y
  rw [output,Meter.read,Gauge.factor,oscQ_one hv,one_mul]
  rfl
theorem output_B (hv : ValidWave s d w.c w.v) :
    w.output (.gauge .distant) s d 1 = bad s d w.c w.Q w.v := by
  funext y
  rw [output,Meter.read,Gauge.factor,oscQ_one hv,oscS_eq hv,mul_assoc]
  rfl
theorem output_C (hv : ValidWave s d w.c w.v) :
    w.output .expense s d 1 = waveExpense s d w.c w.v := by
  funext y
  rw [output,Meter.read,oscS_eq hv,oscGS_eq hv,oscGD_eq hv]
  rfl
section OutputContinuity
variable {X : Type*} [TopologicalSpace X] {V : Set X}
    {S D A Y G H L : X → ℝ}
theorem Gauge.cont (k : Gauge) (hs : ContinuousOn S V) (hd : ContinuousOn D V)
    (hp : ∀ x ∈ V, 0 < S x) : ContinuousOn (fun x => k.factor (S x) (D x)) V := by
  have hj : ContinuousOn (fun x => extraWeight (S x)) V :=
    continuousOn_const.add (continuousOn_const.div hs (fun x hx => (hp x hx).ne'))
  cases k with
  | weighted => exact hj
  | raw => exact continuousOn_const
  | distant =>
    have h := hd.div hs (fun x hx => (hp x hx).ne')
    have h₁ : ContinuousOn (fun t : ℝ => outside t) univ := by unfold outside; fun_prop
    exact ((continuousOn_univ.mp h₁).comp_continuousOn h).mul hj
theorem Meter.cont (k : Meter) (hs : ContinuousOn S V) (hd : ContinuousOn D V)
    (hg : ContinuousOn G V) (hh : ContinuousOn H V) (hl : ContinuousOn L V)
    (hp : ∀ x ∈ V, 0 < S x) :
    ContinuousOn (fun x => k.read (S x) (D x) (G x) (H x) (L x)) V := by
  cases k with
  | gauge k => exact (k.cont hs hd hp).mul hl.abs
  | expense =>
    simp only [read,waveCost]
    fun_prop
  | signedQ => exact hl
  | signedGS => exact hg
  | signedGD => exact hh
theorem output_contOn (w : Pulse N) (k : Meter)
    (hs : ContinuousOn S V) (hd : ContinuousOn D V) (ha : ContinuousOn A V)
    (hy : ContinuousOn Y V) (hv : ∀ x ∈ V, ValidWave (S x) (D x) w.c w.v)
    (he : ∀ x ∈ V, A x ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun x => w.output k (S x) (D x) (A x) (Y x)) V := by
  rcases V.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h]
    exact continuousOn_empty _
  have h₀ := (hv x hx).smooth
  have h₁ := (contDiff_infty_iff_deriv.mp h₀).2.continuous
  have hS : ContinuousOn (fun x => w.oscS (S x) (D x) (A x) (Y x)) V := by
    refine ContinuousOn.congr
      (f := fun x => waveOsc (S x) (D x) w.c (A x) w.v (Y x)) ?_
      (fun x hx => oscS_eq (hv x hx))
    intro x hx
    exact ((hv x hx).joint_smooth (he x hx) (Y x)).continuousAt.comp_continuousWithinAt
      (f := fun x => (S x,D x,A x,Y x)) ((hs.prodMk (hd.prodMk (ha.prodMk hy))) x hx)
  have hD : ContinuousOn (fun x => w.oscD (A x) (Y x)) V :=
    ha.mul (h₀.continuous.comp_continuousOn hy)
  have hGD : ContinuousOn (fun x => w.oscGD (A x) (Y x)) V :=
    ha.mul (h₁.comp_continuousOn hy)
  have hsum := hs.add hS
  have hdiff := hd.add hD
  have hpos (x) (hx : x ∈ V) : 0 < S x + w.oscS (S x) (D x) (A x) (Y x) :=
    osc_pos (hv x hx) (he x hx) (Y x)
  have hp (x) (hx : x ∈ V) : 1 + (S x + w.oscS (S x) (D x) (A x) (Y x))/2 ≠ 0 := by
    have := hpos x hx
    positivity
  have hGS : ContinuousOn (fun x => w.oscGS (S x) (D x) (A x) (Y x)) V :=
    ((((hdiff.mul hGD).div_const 2).sub (continuousOn_const.mul hS)).div
      (continuousOn_const.add (hsum.div_const 2)) hp).congr (fun x hx => oscGS_formula (hv x hx) (he x hx))
  have hQ : ContinuousOn (fun x => w.oscQ (S x) (D x) (A x) (Y x)) V := by
    unfold oscQ response
    fun_prop
  exact k.cont hsum hdiff hGS hGD hQ hpos
end OutputContinuity
def tariff (w : Pulse N) (p : Profile N) (k : Meter) (z : Z N) :=
  w.ratio * cycleAvg phasePeriod (w.output k (p.s z) (p.d z) 1)
theorem tariffJ (hv : ValidWave (p.s z) (p.d z) w.c w.v) :
    w.deltaJ p z = w.tariff p (.gauge .weighted) z - p.J z + w.mismatch p z := by
  rw [tariff,output_J hv,deltaJ,ratio,uJ]
  ring
theorem tariffL (hv : ValidWave (p.s z) (p.d z) w.c w.v) :
    w.diffL p z = |w.tariff p (.gauge .raw) z - p.L z| + w.mismatch p z := by
  rw [tariff,output_L hv,diffL,ratio,uL,div_mul_eq_mul_div,mul_div_assoc]
theorem tariffB (hv : ValidWave (p.s z) (p.d z) w.c w.v) :
    w.newB p z = w.tariff p (.gauge .distant) z + w.mismatch p z := by
  rw [tariff,output_B hv,newB,ratio,uB]
  ring
theorem tariffC (hv : ValidWave (p.s z) (p.d z) w.c w.v) :
    w.expense p z = w.tariff p .expense z := by
  rw [tariff,output_C hv,expense,ratio,uC]
  ring
theorem Site.tariff_cont (hh : Site Ω p η w U) (hi : Interior Ω p) (k : Meter) :
    ContinuousOn (w.tariff p k) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F : U → ℝ → ℝ := fun z y => w.output k (p.s z) (p.d z) 1 y
  have hg : ContinuousOn (fun x : U × ℝ => p.s x.1) univ :=
    (((hi.s.mono hh.inside).comp_continuous continuous_subtype_val (fun z => z.property)).comp
      continuous_fst).continuousOn
  have hd : ContinuousOn (fun x : U × ℝ => p.d x.1) univ :=
    (((hi.d.mono hh.inside).comp_continuous continuous_subtype_val (fun z => z.property)).comp
      continuous_fst).continuousOn
  have h : Continuous (Function.uncurry F) := continuousOn_univ.mp
    (output_contOn w k hg hd continuousOn_const continuous_snd.continuousOn
      (fun x _ => hh.valid x.1.property) (fun _ _ => upper_cutoff))
  exact continuous_const.mul
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) h 0 phasePeriod).div_const _)
theorem Site.mismatch_cont (hh : Site Ω p η w U) (hi : Interior Ω p) :
    ContinuousOn (w.mismatch p) U :=
  (Gauge.weighted.cont (hi.s.mono hh.inside) (hi.d.mono hh.inside)
    (fun z hz => (abs_nonneg _).trans_lt (hi.pos z (hh.inside hz)))).mul
      (continuousOn_const.sub (hi.q.mono hh.inside)).norm
theorem Site.local_prices (hh : Site Ω p η w U) (hi : Interior Ω p) :
    ContinuousOn (w.deltaJ p) U ∧ ContinuousOn (w.diffL p) U ∧
      ContinuousOn (w.newB p) U ∧ ContinuousOn (w.expense p) U := by
  have hs := hi.s.mono hh.inside
  have hd := hi.d.mono hh.inside
  have hl : ContinuousOn p.L U := (hi.q.mono hh.inside).norm
  have hj : ContinuousOn p.J U :=
    (Gauge.weighted.cont hs hd
      (fun z hz => (abs_nonneg _).trans_lt (hi.pos z (hh.inside hz)))).mul hl
  have hm := hh.mismatch_cont hi
  exact ⟨(((hh.tariff_cont hi (.gauge .weighted)).sub hj).add hm).congr
      (fun _ hz => tariffJ (hh.valid hz)),
    (((hh.tariff_cont hi (.gauge .raw)).sub hl).abs.add hm).congr
      (fun _ hz => tariffL (hh.valid hz)),
    ((hh.tariff_cont hi (.gauge .distant)).add hm).congr (fun _ hz => tariffB (hh.valid hz)),
    (hh.tariff_cont hi .expense).congr (fun _ hz => tariffC (hh.valid hz))⟩
theorem local_prices {W : I → Pulse N} {V : I → Set (Z N)}
    (hi : Interior Ω p) (hs : ∀ i, Site Ω p η (W i) (V i)) :
    LocalInt Ω V (prices p W).deltaJ ∧ LocalInt Ω V (prices p W).diffL ∧
    LocalInt Ω V (prices p W).newB ∧ LocalInt Ω V (prices p W).expense :=
  ⟨fun i _ hK h => (((hs i).local_prices hi).1.mono h).integrableOn_compact hK,
   fun i _ hK h => (((hs i).local_prices hi).2.1.mono h).integrableOn_compact hK,
   fun i _ hK h => (((hs i).local_prices hi).2.2.1.mono h).integrableOn_compact hK,
   fun i _ hK h => (((hs i).local_prices hi).2.2.2.mono h).integrableOn_compact hK⟩
end FluxIteration.Pulse
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
def ampClip (b : ℝ) := min 1 (max 0 b)
theorem ampClip_mem (b : ℝ) : ampClip b ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
theorem ampClip_eq (hb : μ ∈ Icc (0:ℝ) 1) : ampClip μ = μ := by
  rw [ampClip,max_eq_right hb.1,min_eq_right hb.2]
theorem amp_range (h : s ∈ Icc (0:ℝ) 1) (g : d ∈ Icc (0:ℝ) 1) :
    s*d ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg h.1 g.1,mul_le_one₀ h.2 g.1 g.2⟩
def sampler (χ : Bump K U) (w : Pulse N) (p : Profile N) (k : Meter)
    (x : E (N+1) × ℝ × ℝ × ℝ) :=
  let z := (x.1,x.2.1)
  w.output k (p.s z) (p.d z) (χ.f z * ampClip x.2.2.1) x.2.2.2
theorem sampler_off (χ : Bump K U) (w : Pulse N) (p : Profile N) (k : Meter)
    (x : E (N+1) × ℝ × ℝ × ℝ) (h : (x.1,x.2.1) ∉ tsupport χ.f) :
    sampler χ w p k x = 0 := by
  have e : χ.f (x.1,x.2.1) = 0 := not_ne_iff.mp (fun hn => h (subset_tsupport _ hn))
  simp only [sampler,e,zero_mul,output_zero]
theorem sampler_cont (h : Site Ω p η w U) (hi : Interior Ω p) (χ : Bump K U) (k : Meter) :
    Continuous (sampler χ w p k) := by
  let f := fun x : E (N+1) × ℝ × ℝ × ℝ => (x.1,x.2.1)
  have hf : Continuous f := by unfold f; fun_prop
  have hs : ContinuousOn (sampler χ w p k) (f ⁻¹' U) := by
    have ha : Continuous (fun x : E (N+1) × ℝ × ℝ × ℝ => χ.f (f x) * ampClip x.2.2.1) := by
      have hc := χ.smooth.continuous
      unfold ampClip
      fun_prop
    exact output_contOn w k ((hi.s.mono h.inside).comp hf.continuousOn (mapsTo_preimage _ _))
      ((hi.d.mono h.inside).comp hf.continuousOn (mapsTo_preimage _ _))
      ha.continuousOn (continuous_snd.snd.snd.continuousOn)
      (fun _ hx => h.valid hx) (fun x _ => amp_range (χ.range _) (ampClip_mem _))
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : f x ∈ tsupport χ.f
  · exact hs.continuousAt ((h.op.preimage hf).mem_nhds (χ.support hx))
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [hf.continuousAt.eventually ((isClosed_tsupport _).isOpen_compl.eventually_mem hx)]
    with y hy
  exact (sampler_off χ w p k y hy).symm
def Site.signal (h : Site Ω p η w U) (hi : Interior Ω p) (χ : Bump K U) (k : Meter) :
    Signal (E (N+1)) phasePeriod where
  val := sampler χ w p k
  cont := sampler_cont h hi χ k
  per x t b := by
    by_cases hz : (x,t) ∈ tsupport χ.f
    · exact output_periodic k (h.valid (χ.support hz)) (amp_range (χ.range (x,t)) (ampClip_mem b))
    intro y
    exact (sampler_off χ w p k _ hz).trans (sampler_off χ w p k _ hz).symm
  zero x t y := by simp [sampler,ampClip,output_zero]
def clipped (χ : Bump K U) (w : Pulse N) (p : Profile N) (k : Meter) (z : Z N) :=
  w.ratio * cycleAvg phasePeriod (w.output k (p.s z) (p.d z) (χ.f z))
theorem clipped_one (χ : Bump K U) (w : Pulse N) (p : Profile N) (k : Meter)
    (hz : z ∈ K) : clipped χ w p k z = w.tariff p k z := by
  have hc : χ.f z = 1 := (χ.flat z hz).eq_of_nhds
  rw [clipped,hc]
  rfl
theorem clipped_zero (χ : Bump K U) (w : Pulse N) (p : Profile N) (k : Meter)
    (hz : z ∉ tsupport χ.f) : clipped χ w p k z = 0 := by
  have h : χ.f z = 0 := not_ne_iff.mp (fun hn => hz (subset_tsupport _ hn))
  simp [clipped,h,cycleAvg,funext (output_zero w k (p.s z) (p.d z))]
theorem Site.clipped_eq (h : Site Ω p η w U) (hi : Interior Ω p)
    (χ : Bump K U) (k : Meter) :
    clipped χ w p k = fun z => w.ratio * (h.signal hi χ k).mean z := by
  funext z
  simp only [clipped,Signal.mean,signal,sampler,ampClip_eq upper_cutoff,mul_one]
  rfl
theorem Site.clipped_cont (h : Site Ω p η w U) (hi : Interior Ω p)
    (χ : Bump K U) (k : Meter) : Continuous (clipped χ w p k) := by
  rw [h.clipped_eq hi]
  exact continuous_const.mul (h.signal hi χ k).mean_ct
theorem cyl_as_prod (Ω : Set (E (N+1))) :
    cyl Ω = (volume.restrict Ω).prod Signal.timeMeasure :=
  (Measure.prod_restrict Ω (Ioo 0 (1:ℝ))).symm
theorem cyl_int_cont (hΩ : IsBoundedLipschitzDomain Ω) {u : Z N → ℝ} (hu : Continuous u) :
    Integrable u (cyl Ω) :=
  (hu.continuousOn.integrableOn_compact
    (hΩ.2.2.1.prod (Metric.isBounded_Ioo (0:ℝ) 1)).isCompact_closure).mono_set subset_closure
namespace Layout
variable (P : Layout Ω p η I)
theorem m_pos (i : I) : 0 < P.m i := ratio_pos _
theorem speed (i : I) : (P.w i).c ≠ 0 := by
  obtain ⟨z,hz⟩ := P.nonempty i
  exact ((P.site i).valid (P.inside i hz)).speed
theorem amp_mem (S : Schedule P.m) (i : I) (hz : z ∈ spaceTime Ω 1) :
    P.amp S i z ∈ Icc (0:ℝ) 1 :=
  amp_range ((P.χ i).range z) ((S.R i).pulse_in S.B z.2 (Ioo_subset_Icc_self hz.2))
def sample (S : Schedule P.m) (i : I) (k : Meter) (z : Z N) :=
  (P.w i).output k (p.s z) (p.d z) (P.amp S i z) (P.angle S i z) / S.ℓ
theorem sample_eq (hi : Interior Ω p) (S : Schedule P.m) (i : I) (k : Meter)
    (hz : z ∈ spaceTime Ω 1) :
    P.sample S i k z =
      ((P.site i).signal hi (P.χ i) k).sample (S.R i) S.B
        ((P.w i).spacePhase S.ℓ) (-(P.w i).c/S.ℓ^2) z / S.ℓ := by
  have h := (S.R i).pulse_in S.B z.2 (Ioo_subset_Icc_self hz.2)
  simp only [Signal.sample,Site.signal,sampler,ampClip_eq h]
  rfl
theorem sample_int (hΩ : IsBoundedLipschitzDomain Ω) (hi : Interior Ω p)
    (S : Schedule P.m) (i : I) (k : Meter) : Integrable (P.sample S i k) (cyl Ω) := by
  have h := ((P.site i).signal hi (P.χ i) k).sample_ct (S.R i) S.B
    ((P.w i).spacePhase_cont S.ℓ) (-(P.w i).c/S.ℓ^2)
  exact ((cyl_int_cont hΩ h).div_const S.ℓ).congr
    ((on_cyl hΩ).mono fun _ hz => (P.sample_eq hi S i k hz).symm)
theorem sample_limit (hΩ : IsBoundedLipschitzDomain Ω) (hi : Interior Ω p)
    (i : I) (k : Meter) :
    Tendsto (fun S : Schedule P.m => ∫ z, P.sample S i k z ∂cyl Ω) (refinePulse P.m)
      (𝓝 (∫ z, clipped (P.χ i) (P.w i) p k z ∂cyl Ω)) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  have hm : ∀ᵐ x ∂volume.restrict Ω, x ∈ closure Ω :=
    (ae_restrict_mem hΩ.1.measurableSet).mono fun _ hx => subset_closure hx
  have h := train_averaging (m := P.m) ((P.site i).signal hi (P.χ i) k)
    phasePeriod_pos hΩ.2.2.1.isCompact_closure hm (P.speed i) i
    (fun S => (P.w i).spacePhase S.ℓ) (fun S => (P.w i).spacePhase_cont S.ℓ)
  rw [← cyl_as_prod] at h
  rw [(P.site i).clipped_eq hi,integral_const_mul]
  refine h.congr' (Eventually.of_forall fun S => integral_congr_ae ?_)
  exact (on_cyl hΩ).mono fun _ hz => (P.sample_eq hi S i k hz).symm
end Layout
end FluxIteration.Pulse
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
section Collar
def collarRate (w : Pulse N) (p : Profile N) (z : Z N) := extraWeight (p.s z) * ‖w.q‖
def collar (χ : Bump K U) := tsupport χ.f \ K
theorem collar_meas (χ : Bump K U) (hK : IsCompact K) : MeasurableSet (collar χ) :=
  (isClosed_tsupport _).measurableSet.diff hK.measurableSet
theorem inside_support (χ : Bump K U) : K ⊆ tsupport χ.f := by
  intro z hz
  exact subset_tsupport _ ((χ.flat z hz).eq_of_nhds.trans_ne one_ne_zero)
theorem Site.collar_cont (h : Site Ω p η w U) (hi : Interior Ω p) :
    ContinuousOn (w.collarRate p) U :=
  (Gauge.weighted.cont (hi.s.mono h.inside) (hi.d.mono h.inside)
    (fun z hz => (abs_nonneg _).trans_lt (hi.pos z (h.inside hz)))).mul continuousOn_const
theorem Site.collar_int (h : Site Ω p η w U) (hi : Interior Ω p) (χ : Bump K U) :
    IntegrableOn (w.collarRate p) (collar χ) (cyl Ω) :=
  (((h.collar_cont hi).mono χ.support).integrableOn_compact χ.cp).mono_set sdiff_subset
theorem Site.collar_cap (h : Site Ω p η w U) (hi : Interior Ω p)
    {V : Set (Z N)} (hV : IsCompact V) (hs : V ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ (∀ z ∈ V, |w.collarRate p z| ≤ C) ∧
      ∀ (χ : Bump K U) (k : Meter), ∀ z ∈ V, |clipped χ w p k z| ≤ C := by
  let A := V ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) phasePeriod
  have hc : IsCompact A := hV.prod (isCompact_Icc.prod isCompact_Icc)
  have hh (k : Meter) : ∃ B : ℝ, ∀ x ∈ A,
      ‖w.output k (p.s x.1) (p.d x.1) x.2.1 x.2.2‖ ≤ B := by
    apply hc.exists_bound_of_continuousOn
    have hz : MapsTo Prod.fst A (spaceTime Ω 1) := fun _ hx => h.inside (hs hx.1)
    exact output_contOn w k (hi.s.comp continuous_fst.continuousOn hz)
      (hi.d.comp continuous_fst.continuousOn hz) continuous_snd.fst.continuousOn
      continuous_snd.snd.continuousOn (fun _ hx => h.valid (hs hx.1)) (fun _ hx => hx.2.1)
  choose B hB using hh
  obtain ⟨C,hC⟩ := (Set.finite_range B).bddAbove
  obtain ⟨D,hD⟩ := hV.exists_bound_of_continuousOn ((h.collar_cont hi).mono hs)
  refine ⟨max 1 (max D (w.ratio*C)),lt_max_of_lt_left zero_lt_one,?_,?_⟩
  · intro z hz
    rw [← Real.norm_eq_abs]
    exact (hD z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro χ k z hz
    rw [clipped,abs_mul,abs_of_pos (ratio_pos w)]
    refine le_trans (b := w.ratio*C) ?_ ((le_max_right _ _).trans (le_max_right _ _))
    apply mul_le_mul_of_nonneg_left _ (ratio_pos w).le
    rw [cycleAvg,abs_div,abs_of_pos phasePeriod_pos,div_le_iff₀ phasePeriod_pos]
    have hbound (y : ℝ) (hy : y ∈ Icc 0 phasePeriod) :
        |w.output k (p.s z) (p.d z) (χ.f z) y| ≤ C :=
      (Real.norm_eq_abs _).symm.le.trans
        ((hB k (z,χ.f z,y) ⟨hz,χ.range z,hy⟩).trans (hC (mem_range_self k)))
    simpa only [sub_zero] using TimePulse.abs_integral phasePeriod_pos.le hbound
end Collar
theorem clipped_split (hΩ : IsBoundedLipschitzDomain Ω) (h : Site Ω p η w U)
    (hi : Interior Ω p) (χ : Bump K U) (hK : IsCompact K) (k : Meter) :
    (∫ z, clipped χ w p k z ∂cyl Ω) - (∫ z in K, w.tariff p k z ∂cyl Ω) =
      ∫ z in collar χ, clipped χ w p k z ∂cyl Ω := by
  have h₁ := cyl_int_cont hΩ (h.clipped_cont hi χ k)
  have h₂ := setIntegral_congr_fun (μ := cyl Ω) hK.measurableSet
    (show EqOn (clipped χ w p k) (w.tariff p k) K from fun _ hz => clipped_one χ w p k hz)
  rw [← h₂, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport χ.f) (fun _ hz => clipped_zero χ w p k hz)]
  exact (setIntegral_sdiff hK.measurableSet h₁.integrableOn (inside_support χ)).symm
structure GoodCut (Ω : Set (E (N+1))) (p : Profile N) (w : Pulse N)
    (χ : Bump K U) (ε : ℝ) : Prop where
  rate : (∫ z in collar χ, w.collarRate p z ∂cyl Ω) ≤ ε
  mean : ∀ k, |(∫ z, clipped χ w p k z ∂cyl Ω) -
      (∫ z in K, w.tariff p k z ∂cyl Ω)| ≤ ε
theorem Site.good_cutoff (h : Site Ω p η w U) (hΩ : IsBoundedLipschitzDomain Ω)
    (hi : Interior Ω p) (hK : IsCompact K) (hs : K ⊆ U) (he : 0 < ε) (hd : 0 < δ) :
    ∃ χ : Bump K U, tsupport χ.f ⊆ cthickening δ K ∧ GoodCut Ω p w χ ε := by
  let _ := cylinder_finite hΩ
  obtain ⟨ρ,hρ,hsub⟩ := hK.exists_cthickening_subset_open h.op hs
  obtain ⟨C,hC,hc,hg⟩ := h.collar_cap (K := K) hi hK.cthickening hsub
  obtain ⟨r,hr,hsmall⟩ := small_mass (μ := cyl Ω) (integrable_const C) he
  obtain ⟨W,hw,how,_,hm⟩ := hK.measurableSet.exists_isOpen_sdiff_lt
    (measure_lt_top (cyl Ω) _).ne hr.ne'
  let V := W ∩ thickening δ K ∩ thickening ρ K
  have ho : IsOpen V := (how.inter isOpen_thickening).inter isOpen_thickening
  have hin : K ⊆ V := subset_inter (subset_inter hw (self_subset_thickening hd _))
    (self_subset_thickening hρ _)
  have hb : V ⊆ cthickening ρ K := inter_subset_right.trans (thickening_subset_cthickening _ _)
  have hv := hK.cthickening.of_isClosed_subset isClosed_closure
    (closure_minimal hb isClosed_cthickening)
  obtain ⟨f⟩ := bump_exists hK ho hin hv
  let χ : Bump K U := ⟨f.f,f.smooth,f.cp,f.support.trans (hb.trans hsub),f.range,f.flat⟩
  have hn : (cyl Ω) (collar χ) < r := (measure_mono (show collar χ ⊆ W \ K from
    fun _ hz => ⟨(f.support hz.1).1.1,hz.2⟩)).trans_lt hm
  have hbound (v : Z N → ℝ) (hv : IntegrableOn v (collar χ) (cyl Ω))
      (hcap : ∀ z ∈ cthickening ρ K, |v z| ≤ C) :
      |∫ z in collar χ, v z ∂cyl Ω| ≤ ε := by
    refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on hv.abs
      (integrable_const C) (collar_meas χ hK) (fun _ hz => hcap _ (hb (f.support hz.1)))).trans
        (hsmall _ hn).le)
  refine ⟨χ,fun _ hz => thickening_subset_cthickening _ _ (f.support hz).1.2,
    (le_abs_self _).trans (hbound _ (h.collar_int hi χ) hc),?_⟩
  intro k
  rw [clipped_split hΩ h hi χ hK k]
  exact hbound _ (cyl_int_cont hΩ (h.clipped_cont hi χ k)).integrableOn (hg χ k)
namespace Layout
variable [Fintype I] (P : Layout Ω p η I)
def invoice (f : Pulse N → Profile N → Z N → ℝ) :=
  ∑ i, ∫ z in P.K i, f (P.w i) p z ∂cyl Ω
def removed (k : Gauge) := P.invoice (fun _ => k.density)
def due (k : Meter) := P.invoice (fun w p => w.tariff p k)
def adjusted (k : Meter) := ∑ i, ∫ z, clipped (P.χ i) (P.w i) p k z ∂cyl Ω
def fringe := ∑ i, ∫ z in collar (P.χ i), (P.w i).collarRate p z ∂cyl Ω
structure Fine (ε : ℝ) : Prop where
  rate : P.fringe ≤ ε
  mean : ∀ k, |P.adjusted k - P.due k| ≤ ε
theorem fine_of_good (he : 0 < ε)
    (hc : ∀ i, GoodCut Ω p (P.w i) (P.χ i) (ε / (Fintype.card I+1))) :
    P.Fine ε := by
  have bound (f : I → ℝ) (hf : ∀ i, f i ≤ ε / (Fintype.card I+1)) : ∑ i, f i ≤ ε := by
    have h := Finset.sum_le_card_nsmul Finset.univ f _ (fun i _ => hf i)
    rw [Finset.card_univ,nsmul_eq_mul,← mul_div_assoc] at h
    exact h.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨bound _ (fun i => (hc i).rate),?_⟩
  intro k
  unfold adjusted due invoice
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (bound _ (fun i => (hc i).mean k))
def samples (S : Schedule P.m) (k : Meter) (z : Z N) := ∑ i, P.sample S i k z
theorem samples_int (hΩ : IsBoundedLipschitzDomain Ω) (hi : Interior Ω p)
    (S : Schedule P.m) (k : Meter) : Integrable (P.samples S k) (cyl Ω) :=
  integrable_finsetSum _ (fun i _ => P.sample_int hΩ hi S i k)
theorem samples_limit (hΩ : IsBoundedLipschitzDomain Ω) (hi : Interior Ω p)
    (k : Meter) :
    Tendsto (fun S : Schedule P.m => ∫ z, P.samples S k z ∂cyl Ω)
      (refinePulse P.m) (𝓝 (P.adjusted k)) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => P.sample_limit hΩ hi i k)
  exact h.congr' (Eventually.of_forall fun S =>
    (integral_finsetSum _ (fun i _ => P.sample_int hΩ hi S i k)).symm)
theorem samples_near (hΩ : IsBoundedLipschitzDomain Ω) (hi : Interior Ω p) (he : 0 < ε) :
    ∀ᶠ S in refinePulse P.m, ∀ k, |(∫ z, P.samples S k z ∂cyl Ω) - P.adjusted k| ≤ ε := by
  apply eventually_all.mpr
  intro k
  filter_upwards [(P.samples_limit hΩ hi k).eventually (Metric.ball_mem_nhds _ he)] with S hS
  rw [Real.dist_eq] at hS
  exact hS.le
end Layout
theorem fitted_layout {W : I → Pulse N} {V : I → Set (Z N)}
    (hΩ : IsBoundedLipschitzDomain Ω) (hi : Interior Ω p)
    (hs : ∀ i, Site Ω p η (W i) (V i)) (D : Cores V) (he : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (P : Layout Ω p η J), P.Fine ε ∧
      ∀ f : Pulse N → Profile N → Z N → ℝ,
      P.invoice f = bill Ω D (fun i => f (W i) p) := by
  classical
  let tags := D.tags.filter fun i => (D.K i).Nonempty
  let J := ↥tags
  have hm (i : J) : i.val ∈ D.tags := (Finset.mem_filter.mp i.property).1
  have hn (i : J) : (D.K i).Nonempty := (Finset.mem_filter.mp i.property).2
  obtain ⟨δ,hδ,hd⟩ := D.separated
  have hε : 0 < ε / (Fintype.card J+1) := by positivity
  choose χ hχ hc using fun i : J =>
    (hs i).good_cutoff hΩ hi (D.cp i (hm i)) (D.sub i (hm i)) hε hδ
  have hd' : Pairwise (fun i j : J => Disjoint (tsupport (χ i).f) (tsupport (χ j).f)) := by
    intro i j h
    have hij : i.val ≠ j.val := fun e => h (Subtype.ext e)
    exact (hd (hm i) (hm j) hij).mono (hχ i) (hχ j)
  let P : Layout Ω p η J := ⟨fun i => V i,fun i => D.K i,fun i => W i,χ,fun i => hs i,
    fun i => D.cp i (hm i),fun i => D.sub i (hm i),hn,hd'⟩
  refine ⟨J,inferInstance,P,P.fine_of_good he hc,?_⟩
  intro f
  let g := fun i => ∫ z in D.K i, f (W i) p z ∂cyl Ω
  have h₁ : ∑ i ∈ tags, g i = ∑ i : J, g i :=
    tags.sum_subtype (p := fun i => i ∈ tags) (fun _ => Iff.rfl) g
  have h₂ : ∑ i ∈ tags, g i = ∑ i ∈ D.tags, g i := by
    apply Finset.sum_filter_of_ne
    intro i _ hne
    by_contra h
    simp [g,Set.not_nonempty_iff_eq_empty.mp h] at hne
  exact h₁.symm.trans h₂
end FluxIteration.Pulse
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
namespace Layout
variable [Fintype I] (P : Layout Ω p η I)
omit [Fintype I] in
theorem tariff_int (hi : Interior Ω p) (i : I) (k : Meter) :
    IntegrableOn ((P.w i).tariff p k) (P.K i) (cyl Ω) :=
  (((P.site i).tariff_cont hi k).mono (P.inside i)).integrableOn_compact (P.compact i)
omit [Fintype I] in
theorem mismatch_int (hi : Interior Ω p) (i : I) :
    IntegrableOn ((P.w i).mismatch p) (P.K i) (cyl Ω) :=
  (((P.site i).mismatch_cont hi).mono (P.inside i)).integrableOn_compact (P.compact i)
theorem invoiceJ (hp : Valid Ω p) (hi : Interior Ω p) :
    P.invoice deltaJ = P.due (.gauge .weighted) - P.removed .weighted + P.invoice mismatch := by
  unfold due removed invoice
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  simp only [Gauge.densityJ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_sub (P.tariff_int hi i _) hp.intJ.integrableOn,
    ← integral_add ((P.tariff_int hi i _).sub' hp.intJ.integrableOn) (P.mismatch_int hi i)]
  exact setIntegral_congr_fun (P.compact i).measurableSet
    (fun _ hz => tariffJ ((P.site i).valid (P.inside i hz)))
theorem invoiceL (hp : Valid Ω p) (hi : Interior Ω p) :
    |P.due (.gauge .raw) - P.removed .raw| + P.invoice mismatch ≤ P.invoice diffL := by
  unfold due removed invoice
  rw [← Finset.sum_sub_distrib]
  simp only [Gauge.densityL]
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_sub (P.tariff_int hi i _) hp.intL.integrableOn]
  refine (add_le_add abs_integral_le_integral_abs le_rfl).trans ?_
  rw [← integral_add ((P.tariff_int hi i _).sub' hp.intL.integrableOn).abs (P.mismatch_int hi i)]
  exact (setIntegral_congr_fun (P.compact i).measurableSet
    (fun _ hz => tariffL ((P.site i).valid (P.inside i hz)))).symm.le
theorem invoiceB (hi : Interior Ω p) :
    P.invoice newB = P.due (.gauge .distant) + P.invoice mismatch := by
  unfold due invoice
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add (P.tariff_int hi i _) (P.mismatch_int hi i)]
  exact setIntegral_congr_fun (P.compact i).measurableSet
    (fun _ hz => tariffB ((P.site i).valid (P.inside i hz)))
theorem invoiceC : P.invoice expense = P.due .expense := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact setIntegral_congr_fun (P.compact i).measurableSet
    (fun _ hz => tariffC ((P.site i).valid (P.inside i hz)))
def Priced (r : Profile N) (ε : ℝ) :=
  ∀ k : Gauge, |(∫ z, k.density r z ∂cyl Ω) - (∫ z, k.density p z ∂cyl Ω) +
    P.removed k - P.due (.gauge k)| ≤ P.invoice mismatch + ε
theorem Priced.weighted_le {P : Layout Ω p η I} (h : P.Priced r ε)
    (hp : Valid Ω p) (hi : Interior Ω p) :
    weighted Ω r ≤ weighted Ω p + P.invoice deltaJ + ε := by
  have he := (abs_le.mp (h .weighted)).2
  rw [P.invoiceJ hp hi]
  change (∫ z, Gauge.weighted.density r z ∂cyl Ω) ≤
    (∫ z, Gauge.weighted.density p z ∂cyl Ω) + _ + _
  linarith
theorem Priced.amount_le {P : Layout Ω p η I} (h : P.Priced r ε)
    (hp : Valid Ω p) (hi : Interior Ω p) :
    |amount Ω r - amount Ω p| ≤ P.invoice diffL + ε := by
  have he := h .raw
  rw [Gauge.densityL,Gauge.densityL] at he
  change |(∫ z, r.L z ∂cyl Ω) - (∫ z, p.L z ∂cyl Ω)| ≤ _
  have hle := P.invoiceL hp hi
  have h₁ := le_abs_self (P.due (.gauge .raw) - P.removed .raw)
  have h₂ := neg_le_abs (P.due (.gauge .raw) - P.removed .raw)
  rw [abs_le] at he ⊢
  constructor <;> linarith
theorem Priced.distant_le {P : Layout Ω p η I} (h : P.Priced r ε)
    (hi : Interior Ω p) :
    distant Ω r ≤ distant Ω p - P.removed .distant + P.invoice newB + ε := by
  have he := (abs_le.mp (h .distant)).2
  rw [Gauge.densityB,Gauge.densityB,Profile.integralB,Profile.integralB] at he
  rw [P.invoiceB hi]
  linarith
end Layout
end FluxIteration.Pulse
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
theorem euclidean_sum_bound (v : E (N+1)) : ‖v‖ ≤ ∑ i, |v i| := by
  have h := (EuclideanSpace.basisFun (Fin (N+1)) ℝ).sum_repr v
  calc
    _ = ‖∑ i, v i • EuclideanSpace.single i (1:ℝ)‖ := by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        congrArg norm h.symm
    _ ≤ ∑ i, ‖v i • EuclideanSpace.single i (1:ℝ)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one,
      Real.norm_eq_abs]
def direction (w : Pulse N) := ‖w.q‖⁻¹ • w.q
theorem direction_apply (w : Pulse N) (j : Fin (N+1)) : w.direction j = w.unit j := by
  change ‖w.q‖⁻¹ * w.q j = w.q j / ‖w.q‖
  rw [div_eq_inv_mul]
theorem direction_norm (w : Pulse N) : ‖w.direction‖ = 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr w.pos)
theorem unit_le (w : Pulse N) (j : Fin (N+1)) : |w.unit j| ≤ 1 := by
  rw [← direction_apply,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le w.direction j).trans w.direction_norm.le
namespace Layout
variable [Fintype I] (P : Layout Ω p η I)
def base (z : Z N) := p.q z - ∑ i, (P.χ i).f z • (P.w i).q
def kick (S : Schedule P.m) (z : Z N) := ∑ i, P.sample S i .signedQ z • (P.w i).direction
theorem base_int (hΩ : IsBoundedLipschitzDomain Ω) (hp : Valid Ω p) :
    Integrable P.base (cyl Ω) := by
  apply hp.int.sub
  apply integrable_finsetSum
  intro i _
  exact (cyl_int_cont hΩ (P.χ i).smooth.continuous).smul_const _
theorem kick_int (hΩ : IsBoundedLipschitzDomain Ω) (hi : Interior Ω p) (S : Schedule P.m) :
    Integrable (P.kick S) (cyl Ω) :=
  integrable_finsetSum _ (fun i _ => (P.sample_int hΩ hi S i .signedQ).smul_const _)
theorem leadQ_eq (S : Schedule P.m) (z : Z N) (j : Fin (N+1)) :
    P.leadQ S z j = (P.base z + P.kick S z) j := by
  simp only [leadQ,base,kick,termQ,sample,output,Meter.read,WithLp.ofLp_add,
    WithLp.ofLp_sub,WithLp.ofLp_sum,WithLp.ofLp_smul,Pi.add_apply,Pi.sub_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,direction_apply,Finset.sum_sub_distrib]
  simp only [mul_div_assoc,mul_comm _ ((P.w _).unit j)]
  ring
theorem leadGS_eq (S : Schedule P.m) (z : Z N) (j : Fin (N+1)) :
    P.leadGS S z j = p.gs z j + ∑ i, (P.w i).unit j * P.sample S i .signedGS z := by
  simp only [leadGS,termGS,sample,output,Meter.read,mul_div_assoc]
theorem leadGD_eq (S : Schedule P.m) (z : Z N) (j : Fin (N+1)) :
    P.leadGD S z j = p.gd z j + ∑ i, (P.w i).unit j * P.sample S i .signedGD z := by
  simp only [leadGD,termGD,sample,output,Meter.read,mul_div_assoc]
theorem leadGS_int (hΩ : IsBoundedLipschitzDomain Ω) (hp : Valid Ω p)
    (hi : Interior Ω p) (S : Schedule P.m) (j : Fin (N+1)) :
    Integrable (fun z => P.leadGS S z j) (cyl Ω) := by
  simp only [leadGS_eq]
  exact ((hp.approx.gradR.2 j).add (hp.approx.gradM.2 j)).add
    (integrable_finsetSum _ (fun i _ => (P.sample_int hΩ hi S i _).const_mul _))
theorem leadGD_int (hΩ : IsBoundedLipschitzDomain Ω) (hp : Valid Ω p)
    (hi : Interior Ω p) (S : Schedule P.m) (j : Fin (N+1)) :
    Integrable (fun z => P.leadGD S z j) (cyl Ω) := by
  simp only [leadGD_eq]
  exact ((hp.approx.gradR.2 j).sub (hp.approx.gradM.2 j)).add
    (integrable_finsetSum _ (fun i _ => (P.sample_int hΩ hi S i _).const_mul _))
end Layout
namespace Layout
variable (P : Layout Ω p η I) (S : Schedule P.m)
def quiet (z : Z N) := ∀ i, P.amp S i z = 0
theorem amp_space (i : I) (hz : z ∉ tsupport (P.χ i).f) : P.amp S i z = 0 := by
  have h : (P.χ i).f z = 0 := not_ne_iff.mp (fun hn => hz (subset_tsupport _ hn))
  rw [amp,h,zero_mul]
theorem amp_time (i : I) (hz : z.2 ∉ (S.R i).times) : P.amp S i z = 0 := by
  have h : S.amplitude i z.2 = 0 := ((S.R i).off_times S.B hz).eq_of_nhds
  rw [amp,h,mul_zero]
theorem quiet_off (hz : z.2 ∉ S.live) : P.quiet S z :=
  fun i => P.amp_time S i (fun hn => hz (mem_iUnion.mpr ⟨i,hn⟩))
theorem quiet_none (hz : ∀ i, z ∉ tsupport (P.χ i).f) : P.quiet S z :=
  fun i => P.amp_space S i (hz i)
theorem amp_unique {i j : I} (hi : P.amp S i z ≠ 0) (hj : P.amp S j z ≠ 0) : i = j :=
  S.unique (Classical.byContradiction fun hn => hi (P.amp_time S i hn))
    (Classical.byContradiction fun hn => hj (P.amp_time S j hn))
theorem amp_inside {i : I} (h : P.amp S i z ≠ 0) : z ∈ P.U i :=
  (P.χ i).support (Classical.byContradiction fun hn => h (P.amp_space S i hn))
theorem sample_zero {i : I} (k : Meter) (h : P.amp S i z = 0) : P.sample S i k z = 0 := by
  rw [sample,h,output_zero,zero_div]
variable [Fintype I]
theorem quiet_eq (h : P.quiet S z) :
    P.leadS S z = p.s z ∧ P.leadD S z = p.d z ∧
    P.leadGS S z = p.gs z ∧ P.leadGD S z = p.gd z ∧
    P.kick S z = 0 ∧ ∀ k, P.samples S k z = 0 := by
  unfold quiet at h
  have hs (k : Meter) : ∀ i, P.sample S i k z = 0 := fun i => P.sample_zero S k (h i)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [leadS,termS,h,oscS_zero,Finset.sum_const_zero,add_zero]
  · simp only [leadD,termD,h,oscD_zero,Finset.sum_const_zero,add_zero]
  · funext j
    simp only [leadGS_eq,hs,mul_zero,Finset.sum_const_zero,add_zero]
  · funext j
    simp only [leadGD_eq,hs,mul_zero,Finset.sum_const_zero,add_zero]
  · simp only [kick,hs,zero_smul,Finset.sum_const_zero]
  · intro k
    simp only [samples,hs,Finset.sum_const_zero]
theorem active_eq {i : I} (h : P.amp S i z ≠ 0) :
    P.leadS S z = p.s z + P.termS S i z ∧
    P.leadD S z = p.d z + P.termD S i z ∧
    (∀ j, P.leadGS S z j = p.gs z j + P.termGS S i z j) ∧
    (∀ j, P.leadGD S z j = p.gd z j + P.termGD S i z j) ∧
    P.kick S z = P.sample S i .signedQ z • (P.w i).direction ∧
    ∀ k, P.samples S k z = P.sample S i k z := by
  have ho (l : I) (hne : l ≠ i) : P.amp S l z = 0 :=
    not_ne_iff.mp fun hl => hne (P.amp_unique S hl h)
  refine ⟨congrArg (p.s z + ·) (Fintype.sum_eq_single i ?_),
    congrArg (p.d z + ·) (Fintype.sum_eq_single i ?_),
    fun j => congrArg (p.gs z j + ·) (Fintype.sum_eq_single i ?_),
    fun j => congrArg (p.gd z j + ·) (Fintype.sum_eq_single i ?_),
    Fintype.sum_eq_single i ?_,fun k => Fintype.sum_eq_single i ?_⟩
  · intro l hl
    rw [termS,ho l hl,oscS_zero]
  · intro l hl
    rw [termD,ho l hl,oscD_zero]
  · intro l hl
    rw [termGS,ho l hl,oscGS_zero,mul_zero,zero_div]
  · intro l hl
    rw [termGD,ho l hl,oscGD_zero,mul_zero,zero_div]
  · intro l hl
    rw [P.sample_zero S _ (ho l hl),zero_smul]
  · intro l hl
    exact P.sample_zero S _ (ho l hl)
end Layout
theorem waveCost_scale {u ℓ A B : ℝ} (hu : |u| ≤ 1) (hl : 0 < ℓ) (s d : ℝ) :
    waveCost s d (u*A/ℓ) (u*B/ℓ) ≤ waveCost s d A B / ℓ := by
  have e : waveCost s d (u*A/ℓ) (u*B/ℓ) = |u| * (waveCost s d A B / ℓ) := by
    have h₁ : (u*A/ℓ+u*B/ℓ)/2 = u*((A+B)/2)/ℓ := by ring
    have h₂ : (u*A/ℓ-u*B/ℓ)/2 = u*((A-B)/2)/ℓ := by ring
    simp only [waveCost,h₁,h₂,abs_mul,abs_div,abs_of_pos hl]
    ring
  rw [e]
  exact mul_le_of_le_one_left (div_nonneg (waveCost_nonneg ..) hl.le) hu
namespace Layout
variable [Fintype I] (P : Layout Ω p η I)
variable (S : Schedule P.m)
theorem lead_bounds (hi : Interior Ω p) (hz : z ∈ spaceTime Ω 1) :
    |P.leadD S z| < P.leadS S z ∧ P.leadS S z ≤ 2 * p.s z + 1 := by
  have hs := (abs_nonneg _).trans_lt (hi.pos z hz)
  by_cases h : P.quiet S z
  · obtain ⟨h₁,h₂,_⟩ := P.quiet_eq S h
    rw [h₁,h₂]
    exact ⟨hi.pos z hz,by linarith⟩
  unfold quiet at h
  push Not at h
  obtain ⟨i,ha⟩ := h
  obtain ⟨h₁,h₂,_⟩ := P.active_eq S ha
  have hv := (P.site i).valid (P.amp_inside S ha)
  have hm := P.amp_mem S i hz
  rw [h₁,h₂]
  refine ⟨osc_positive hv hm _,?_⟩
  rw [termS,oscS_eq hv]
  have hh := (le_abs_self _).trans (hv.small _ hm (P.angle S i z))
  unfold level at hh
  linarith
theorem samples_gauge (k : Gauge) (z : Z N) :
    P.samples S (.gauge k) z =
      k.factor (P.leadS S z) (P.leadD S z) * ‖P.kick S z‖ := by
  by_cases h : P.quiet S z
  · obtain ⟨_,_,_,_,h₁,h₂⟩ := P.quiet_eq S h
    rw [h₁,h₂,norm_zero,mul_zero]
  unfold quiet at h
  push Not at h
  obtain ⟨i,ha⟩ := h
  obtain ⟨hs,hd,_,_,hq,he⟩ := P.active_eq S ha
  rw [hs,hd,hq,he,norm_smul,direction_norm,mul_one,Real.norm_eq_abs]
  simp only [sample,output,Meter.read,termS,termD,abs_div,abs_of_pos S.hl,mul_div_assoc]
theorem kick_norm (z : Z N) : ‖P.kick S z‖ = P.samples S (.gauge .raw) z := by
  rw [samples_gauge,Gauge.factor,one_mul]
theorem expense_bound (z : Z N) (j : Fin (N+1)) :
    waveCost (P.leadS S z) (P.leadD S z) (P.leadGS S z j - p.gs z j)
      (P.leadGD S z j - p.gd z j) ≤ P.samples S .expense z := by
  by_cases h : P.quiet S z
  · obtain ⟨_,_,hg,hb,_,he⟩ := P.quiet_eq S h
    simp [hg,hb,he,waveCost]
  unfold quiet at h
  push Not at h
  obtain ⟨i,ha⟩ := h
  obtain ⟨hs,hd,hg,hb,_,he⟩ := P.active_eq S ha
  rw [hs,hd,hg,hb,he,add_sub_cancel_left,add_sub_cancel_left]
  exact waveCost_scale ((P.w i).unit_le j) S.hl _ _
theorem expense_nonneg (z : Z N) : 0 ≤ P.samples S .expense z :=
  (waveCost_nonneg ..).trans (P.expense_bound S z 0)
end Layout
end FluxIteration.Pulse
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
namespace Layout
variable [Fintype I] (P : Layout Ω p η I)
def living (S : Schedule P.m) : Set (Z N) := Prod.snd ⁻¹' S.live
omit [Fintype I] in
theorem living_meas (S : Schedule P.m) : MeasurableSet (P.living S) :=
  ((isOpen_iUnion fun i => (S.R i).times_open).preimage continuous_snd).measurableSet
theorem living_small (hΩ : IsBoundedLipschitzDomain Ω) :
    Tendsto ((⇑(cyl Ω)) ∘ P.living) (refinePulse P.m) (𝓝 0) := by
  have hl := (sched_ell (m := P.m)).const_mul (∑ i, 2*P.m i)
  rw [mul_zero] at hl
  have hu := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hl)
    (Or.inr hΩ.2.2.1.measure_lt_top.ne : ENNReal.ofReal 0 ≠ 0 ∨ volume Ω ≠ ⊤)
  rw [ENNReal.ofReal_zero,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) ?_
  intro S
  simp only [Function.comp_apply,cyl,Measure.restrict_apply (P.living_meas S)]
  have hs : P.living S ∩ spaceTime Ω 1 ⊆ Ω ×ˢ S.live := fun _ hx => ⟨hx.2.1,hx.1⟩
  exact (measure_mono hs).trans ((Measure.prod_prod (μ := volume) (ν := volume) Ω S.live).le.trans
    (by gcongr; exact S.live_small P.m_pos))
theorem living_limit (hΩ : IsBoundedLipschitzDomain Ω) {f : Z N → ℝ}
    (hf : Integrable f (cyl Ω)) :
    Tendsto (fun S : Schedule P.m => ∫ z in P.living S, f z ∂cyl Ω) (refinePulse P.m) (𝓝 0) :=
  hf.tendsto_setIntegral_nhds_zero (P.living_small hΩ)
structure Buffer (δ : ℝ) where
  κ : ℝ
  C : ℝ
  small : 0 < κ
  gap : 2 * κ ≤ δ
  large : 1 ≤ C
  bounds : ∀ z ∈ spaceTime Ω 1, z ∈ P.region → 2 * κ ≤ p.s z ∧ 2 * p.s z + 2 ≤ C
end Layout
namespace Layout
variable [Fintype I] {P : Layout Ω p η I} {S : Schedule P.m}
    (H : P.Expansion δ S ε r)
include H
theorem Expansion.sum_close (hz : z ∈ spaceTime Ω 1) :
    |r.r z - (P.leadS S z + P.leadD S z)/2| ≤ ε ∧
    |r.m z - (P.leadS S z - P.leadD S z)/2| ≤ ε := by
  have hs := abs_le.mp (H.s z hz)
  have hd := abs_le.mp (H.d z hz)
  unfold Profile.s Profile.d at *
  constructor <;> rw [abs_le] <;> constructor <;> linarith
theorem Expansion.quiet_close (hz : z ∈ spaceTime Ω 1) (hq : P.quiet S z) :
    |r.r z - p.r z| ≤ ε ∧ |r.m z - p.m z| ≤ ε := by
  obtain ⟨h₁,h₂,_⟩ := P.quiet_eq S hq
  have hs := abs_le.mp (H.s z hz)
  have hd := abs_le.mp (H.d z hz)
  rw [h₁] at hs
  rw [h₂] at hd
  simp only [Profile.s,Profile.d] at hs hd
  constructor <;> rw [abs_le] <;> constructor <;> linarith
theorem Expansion.identical (hz : z ∈ spaceTime Ω 1) (ht : z ∉ P.region) :
    r.r z = p.r z ∧ r.m z = p.m z ∧ r.q z = p.q z := by
  obtain ⟨hs,hd,hq⟩ := H.early z hz ht
  simp only [Profile.s,Profile.d] at hs hd
  exact ⟨by linarith,by linarith,hq⟩
theorem Expansion.upper (hi : Interior Ω p) (he : ε ≤ 1) (hz : z ∈ spaceTime Ω 1) :
    r.s z ≤ 2 * p.s z + 2 := by
  linarith [(abs_le.mp (H.s z hz)).2,(P.lead_bounds S hi hz).2]
theorem Expansion.late (B : P.Buffer δ) (hz : z ∈ spaceTime Ω 1) (ht : z ∈ P.region) :
    2*B.κ ≤ r.s z := by
  exact B.gap.trans (H.lower z hz ht)
theorem Expansion.late_model (B : P.Buffer δ) (he : ε ≤ B.κ)
    (hz : z ∈ spaceTime Ω 1) (ht : z ∈ P.region) : B.κ ≤ P.leadS S z := by
  linarith [(abs_le.mp (H.s z hz)).2,H.late B hz ht]
theorem Expansion.bounds (hi : Interior Ω p) (B : P.Buffer δ) (he : ε ≤ 1)
    (hz : z ∈ spaceTime Ω 1) (ht : z ∈ P.region) :
    p.r z ∈ Icc 0 B.C ∧ p.m z ∈ Icc 0 B.C ∧
    r.r z ∈ Icc 0 B.C ∧ r.m z ∈ Icc 0 B.C := by
  have h₁ := abs_lt.mp (hi.pos z hz)
  have h₂ := (B.bounds z hz ht).2
  have h₃ := H.upper hi he hz
  have h₄ : 0 ≤ r.r z ∧ 0 ≤ r.m z := H.approx.pos z hz
  unfold Profile.s Profile.d at h₁
  unfold Profile.s at h₂ h₃
  simp only [mem_Icc]
  constructor
  · constructor <;> linarith
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith
end Layout
def entVal (x : ℝ) := |x * Real.log x|
theorem entVal_uniform (C : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc 0 C, ∀ y ∈ Icc 0 C, |x-y| ≤ δ →
      entVal x ≤ entVal y + ε := by
  have h : Continuous entVal := Real.continuous_mul_log.abs
  obtain ⟨d,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := C)).uniformContinuousOn_of_continuous h.continuousOn) ε he
  refine ⟨d/2,half_pos hd,?_⟩
  intro x hx y hy hxy
  have h' := hh x hx y hy ((Real.dist_eq x y).trans_lt (hxy.trans_lt (half_lt_self hd)))
  rw [Real.dist_eq] at h'
  linarith [le_abs_self (entVal x - entVal y)]
theorem entVal_budget (Ω : Set (E (N+1))) (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ volume.real Ω * ε ≤ η / 2 := by
  have hp : 0 ≤ volume.real Ω := measureReal_nonneg
  refine ⟨(η/2)/(volume.real Ω+1),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith
namespace Layout
variable [Fintype I] {P : Layout Ω p η I} {S : Schedule P.m}
    (H : P.Expansion δ S ε r)
include H
theorem Expansion.charge (hi : Interior Ω p) (hη : 0 < η) (he : ε ≤ 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ F : E (N+1) → ℝ, IntegrableOn F Ω ∧ (∫ x in Ω, F x) ≤ η/2 ∧
      (∀ x, 0 ≤ F x) ∧ ∀ x ∈ Ω, ¬P.quiet S (x,t) →
        entVal (r.r (x,t)) ≤ F x ∧ entVal (r.m (x,t)) ≤ F x ∧
        entVal (p.r (x,t)) ≤ F x ∧ entVal (p.m (x,t)) ≤ F x := by
  by_cases h : t ∈ S.live
  · obtain ⟨i,hi'⟩ := mem_iUnion.mp h
    obtain ⟨W,A,C,ho,hW,hA,hC,hsmall,hb,hz⟩ := (P.site i).small
    let F := W.indicator (fun _ => C)
    have hF : Integrable F volume := (integrable_indicator_iff ho.measurableSet).mpr
      (integrableOn_const hW.ne)
    have hn (x : E (N+1)) : 0 ≤ F x := by
      by_cases h : x ∈ W
      · exact hC.le.trans_eq (indicator_of_mem h (fun _ => C)).symm
      · exact (indicator_of_notMem h (fun _ => C)).symm.le
    refine ⟨F,hF.integrableOn,?_,hn,?_⟩
    · refine (setIntegral_le_integral hF (Eventually.of_forall hn)).trans ?_
      rw [show F = W.indicator (fun _ => C) from rfl,integral_indicator ho.measurableSet,
        setIntegral_const,smul_eq_mul]
      exact hsmall.le
    · intro x hx hx'
      unfold quiet at hx'
      push Not at hx'
      obtain ⟨j,hj⟩ := hx'
      have ha : t ∈ (S.R j).times := Classical.byContradiction fun h =>
        hj (P.amp_time S j h)
      have heq := S.unique ha hi'
      subst j
      obtain ⟨hxw,hs⟩ := hz (x,t) (P.amp_inside S hj)
      have hu := H.upper hi he (show (x,t) ∈ spaceTime Ω 1 from ⟨hx,ht⟩)
      have hp : 0 ≤ r.r (x,t) ∧ 0 ≤ r.m (x,t) := H.approx.pos (x,t) ⟨hx,ht⟩
      have hold := abs_lt.mp (hi.pos (x,t) ⟨hx,ht⟩)
      unfold Profile.s Profile.d at hold
      unfold Profile.s at hu hs
      rw [show F x = C from indicator_of_mem hxw _]
      exact ⟨hb _ ⟨hp.1,by linarith⟩,hb _ ⟨hp.2,by linarith⟩,
        hb _ ⟨by linarith,by linarith⟩,hb _ ⟨by linarith,by linarith⟩⟩
  · exact ⟨fun _ => 0,integrable_zero _ _ _,by simp; positivity,fun _ => le_rfl,
      fun _ _ hn => (hn (P.quiet_off S h)).elim⟩
end Layout
end FluxIteration.Pulse
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
def oldSize (p : Profile N) (z : Z N) :=
  1 + ∑ j, (|p.gr z j| + |p.gm z j|)
theorem oldSize_int (hΩ : IsBoundedLipschitzDomain Ω) (hp : Valid Ω p) :
    Integrable (oldSize p) (cyl Ω) := by
  let _ := cylinder_finite hΩ
  exact (integrable_const (1:ℝ)).add (integrable_finsetSum _ fun i _ =>
    (hp.approx.gradR.2 i).abs.add (hp.approx.gradM.2 i).abs)
theorem oldSize_one (p : Profile N) (z : Z N) : 1 ≤ oldSize p z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
theorem oldSize_bound (p : Profile N) (z : Z N) (j : Fin (N+1)) :
    |p.gr z j| ≤ oldSize p z ∧ |p.gm z j| ≤ oldSize p z := by
  have h : |p.gr z j| + |p.gm z j| ≤ ∑ i, (|p.gr z i| + |p.gm z i|) :=
    Finset.single_le_sum (f := fun i => |p.gr z i| + |p.gm z i|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
  unfold oldSize
  constructor <;> linarith [abs_nonneg (p.gr z j),abs_nonneg (p.gm z j)]
theorem waveCost_control {S D A B F : ℝ} (h : waveCost S D A B ≤ F) :
    |(A+B)/2| ≤ F ∧ |(A-B)/2| ≤ F ∧
    |(S+D)/2 * ((A-B)/2)| ≤ F ∧ |(S-D)/2 * ((A+B)/2)| ≤ F := by
  unfold waveCost at h
  have h₁ := abs_nonneg ((A+B)/2)
  have h₂ := abs_nonneg ((A-B)/2)
  have h₃ := abs_nonneg ((S+D)/2*((A-B)/2))
  have h₄ := abs_nonneg ((S-D)/2*((A+B)/2))
  constructor
  · linarith
  refine ⟨by linarith,by linarith,by linarith⟩
theorem product_bound {u v U p q h F E C L A : ℝ}
    (hv : |v| ≤ C) (hU : |v-U| ≤ ε) (ha : |v-u| ≤ A) (hp : |p| ≤ L)
    (hh : |h| ≤ F) (hF : |U*h| ≤ F) (he : |q-p-h| ≤ E) :
    |v*q - u*p| ≤ (1+ε)*F + C*E + A*L := by
  have h := calc
    |v*q - u*p| = |(U*h + (v-U)*h) + v*(q-p-h) + (v-u)*p| := by congr 1; ring
    _ ≤ |U*h + (v-U)*h| + |v*(q-p-h)| + |(v-u)*p| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |U*h| + |(v-U)*h| + |v*(q-p-h)| + |(v-u)*p| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ F + ε*F + C*E + A*L := by
      rw [abs_mul (v-U),abs_mul v,abs_mul (v-u)]
      exact add_le_add (add_le_add
        (add_le_add hF (mul_le_mul hU hh (abs_nonneg _) ((abs_nonneg _).trans hU)))
        (mul_le_mul hv he (abs_nonneg _) ((abs_nonneg _).trans hv)))
        (mul_le_mul ha hp (abs_nonneg _) ((abs_nonneg _).trans ha))
  exact h.trans (by linarith)
namespace Layout
variable [Fintype I] (P : Layout Ω p η I)
def gradErr (S : Schedule P.m) (r : Profile N) (z : Z N) :=
  ∑ j, (|r.gs z j - P.leadGS S z j| + |r.gd z j - P.leadGD S z j|)
def residualErr (S : Schedule P.m) (r : Profile N) (z : Z N) :=
  ‖r.q z - (P.base z + P.kick S z)‖
theorem gradErr_nonneg (S : Schedule P.m) (r : Profile N) (z : Z N) :
    0 ≤ P.gradErr S r z :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem gradErr_controls (S : Schedule P.m) (r : Profile N) (z : Z N) (j : Fin (N+1)) :
    |r.gr z j - p.gr z j -
      ((P.leadGS S z j - p.gs z j) + (P.leadGD S z j - p.gd z j))/2| ≤ P.gradErr S r z ∧
    |r.gm z j - p.gm z j -
      ((P.leadGS S z j - p.gs z j) - (P.leadGD S z j - p.gd z j))/2| ≤ P.gradErr S r z := by
  let A := r.gs z j - P.leadGS S z j
  let B := r.gd z j - P.leadGD S z j
  have h : |A| + |B| ≤ P.gradErr S r z :=
    Finset.single_le_sum (f := fun i => |r.gs z i - P.leadGS S z i| +
      |r.gd z i - P.leadGD S z i|) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ j)
  have h₁ : |(A+B)/2| ≤ |A|+|B| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_add_le A B,abs_nonneg A,abs_nonneg B]
  have h₂ : |(A-B)/2| ≤ |A|+|B| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_sub A B,abs_nonneg A,abs_nonneg B]
  constructor
  · refine le_trans ?_ (h₁.trans h)
    exact le_of_eq (congrArg abs (by unfold A B Profile.gs Profile.gd; ring))
  · refine le_trans ?_ (h₂.trans h)
    exact le_of_eq (congrArg abs (by unfold A B Profile.gs Profile.gd; ring))
variable {P} {S : Schedule P.m} (H : P.Expansion δ S ε r)
include H
theorem Expansion.gradErr_le (hΩ : IsBoundedLipschitzDomain Ω)
    (hp : Valid Ω p) (hi : Interior Ω p) :
    Integrable (P.gradErr S r) (cyl Ω) ∧
      (∫ z, P.gradErr S r z ∂cyl Ω) ≤ (N+1:ℝ)*(2*ε) := by
  have hs (j) : Integrable (fun z => |r.gs z j - P.leadGS S z j|) (cyl Ω) :=
    (((H.approx.gradR.2 j).add (H.approx.gradM.2 j)).sub (P.leadGS_int hΩ hp hi S j)).abs
  have hd (j) : Integrable (fun z => |r.gd z j - P.leadGD S z j|) (cyl Ω) :=
    (((H.approx.gradR.2 j).sub (H.approx.gradM.2 j)).sub (P.leadGD_int hΩ hp hi S j)).abs
  let f := fun j z => |r.gs z j - P.leadGS S z j| + |r.gd z j - P.leadGD S z j|
  have hf (j) : Integrable (f j) (cyl Ω) := (hs j).add (hd j)
  refine ⟨integrable_finsetSum _ (fun j _ => hf j),?_⟩
  change (∫ z, ∑ j, f j z ∂cyl Ω) ≤ _
  rw [integral_finsetSum _ (fun j _ => hf j)]
  have hj (j) : (∫ z, f j z ∂cyl Ω) ≤ 2*ε := by
    unfold f
    rw [integral_add (hs j) (hd j),two_mul]
    have h₁ := H.gs j
    have h₂ := H.gd j
    simp only [cost,Real.norm_eq_abs] at h₁ h₂
    exact add_le_add h₁ h₂
  simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    using Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hj j)
theorem Expansion.residualErr_le (hΩ : IsBoundedLipschitzDomain Ω)
    (hp : Valid Ω p) (hi : Interior Ω p) :
    Integrable (P.residualErr S r) (cyl Ω) ∧
      (∫ z, P.residualErr S r z ∂cyl Ω) ≤ (N+1:ℝ)*ε := by
  let v := fun z => r.q z - (P.base z + P.kick S z)
  have hv : Integrable v (cyl Ω) := H.int.sub ((P.base_int hΩ hp).add (P.kick_int hΩ hi S))
  have hf (j) : Integrable (fun z => |v z j|) (cyl Ω) := (integrable_piLp_iff.mp hv j).abs
  refine ⟨hv.norm,(integral_mono hv.norm (integrable_finsetSum _ (fun j _ => hf j))
    (fun z => euclidean_sum_bound (v z))).trans ?_⟩
  rw [integral_finsetSum _ (fun j _ => hf j)]
  have hj (j) : (∫ z, |v z j| ∂cyl Ω) ≤ ε := by
    have h := H.q j
    simp only [cost,Real.norm_eq_abs,P.leadQ_eq] at h
    exact h
  simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    using Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hj j)
end Layout
structure PointChange (p r : Profile N) (z : Z N) (A : ℝ) : Prop where
  r_le : |r.r z - p.r z| ≤ A
  m_le : |r.m z - p.m z| ≤ A
  gr : ∀ j, |r.gr z j - p.gr z j| ≤ A
  gm : ∀ j, |r.gm z j - p.gm z j| ≤ A
  rm : ∀ j, |r.r z*r.gm z j - p.r z*p.gm z j| ≤ A
  mr : ∀ j, |r.m z*r.gr z j - p.m z*p.gr z j| ≤ A
theorem point_identical {A : ℝ} (ha : 0 ≤ A) (hr : r.r z = p.r z) (hm : r.m z = p.m z)
    (hs : r.gs z = p.gs z) (hd : r.gd z = p.gd z) : PointChange p r z A := by
  have he (i) : r.gr z i = p.gr z i ∧ r.gm z i = p.gm z i := by
    have h₁ := congrFun hs i
    have h₂ := congrFun hd i
    unfold Profile.gs at h₁
    unfold Profile.gd at h₂
    constructor <;> linarith
  have h₁ (i) := (he i).1
  have h₂ (i) := (he i).2
  constructor <;> simp only [hr,hm,h₁,h₂,sub_self,abs_zero] <;> intros <;> exact ha
theorem point_quadratic {A C F E : ℝ} {s d : ℝ} {g h : Fin (N+1) → ℝ}
    (hc : 1 ≤ C) (he : 0 ≤ ε) (hA : 0 ≤ A) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (h₁ : |r.r z| ≤ C) (h₂ : |r.m z| ≤ C)
    (hr : |r.r z - (s+d)/2| ≤ ε) (hm : |r.m z - (s-d)/2| ≤ ε)
    (hr' : |r.r z - p.r z| ≤ A) (hm' : |r.m z - p.m z| ≤ A)
    (hg : ∀ j, |r.gr z j - p.gr z j - (g j + h j)/2| ≤ E ∧
      |r.gm z j - p.gm z j - (g j - h j)/2| ≤ E)
    (hcost : ∀ j, waveCost s d (g j) (h j) ≤ F) :
    PointChange p r z ((1+ε)*F + C*E + A*oldSize p z) := by
  have hC : 0 ≤ C := zero_le_one.trans hc
  have hh := oldSize_one p z
  have hA' := le_mul_of_one_le_right hA hh
  have hE' := le_mul_of_one_le_left hE hc
  have hF' := le_mul_of_one_le_left hF (le_add_of_nonneg_right he : 1 ≤ 1+ε)
  have hh' : A ≤ (1+ε)*F + C*E + A*oldSize p z := by linarith
  have hg' {x y : ℝ} (hx : |x-y| ≤ E) (hy : |y| ≤ F) :
      |x| ≤ (1+ε)*F + C*E + A*oldSize p z := by
    have hxy := abs_add_le (x-y) y
    rw [sub_add_cancel] at hxy
    linarith
  have hb (i) := waveCost_control (hcost i)
  exact ⟨hr'.trans hh',hm'.trans hh',
    fun i => hg' (hg i).1 (hb i).1,fun i => hg' (hg i).2 (hb i).2.1,
    fun i => product_bound h₁ hr hr' (oldSize_bound p z i).2 (hb i).2.1
      (hb i).2.2.1 (hg i).2,
    fun i => product_bound h₂ hm hm' (oldSize_bound p z i).1 (hb i).1
      (hb i).2.2.2 (hg i).1⟩
namespace Layout
variable [Fintype I] {P : Layout Ω p η I} {S : Schedule P.m}
    (H : P.Expansion δ S ε r)
def changeRate (P : Layout Ω p η I) (S : Schedule P.m) (r : Profile N)
    (ε C : ℝ) (z : Z N) :=
  (1+ε)*P.samples S .expense z + C*P.gradErr S r z +
    (ε*oldSize p z + C*(P.living S).indicator (oldSize p) z)
include H
theorem Expansion.change_point (hΩ : IsBoundedLipschitzDomain Ω)
    (hi : Interior Ω p) (B : P.Buffer δ) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ∀ᵐ z ∂cyl Ω, PointChange p r z (P.changeRate S r ε B.C z) := by
  filter_upwards [on_cyl hΩ,H.earlyGrad] with z hz hd
  have hC := zero_le_one.trans B.large
  have hE := P.gradErr_nonneg S r z
  have hF := P.expense_nonneg S z
  have hL := zero_le_one.trans (oldSize_one p z)
  have hI : 0 ≤ (P.living S).indicator (oldSize p) z := by
    by_cases h : z ∈ P.living S
    · rw [indicator_of_mem h]
      exact hL
    rw [indicator_of_notMem h]
  by_cases ht : z ∈ P.region
  swap
  · obtain ⟨hr,hm,_⟩ := H.identical hz ht
    obtain ⟨hs,hg⟩ := hd ht
    refine point_identical ?_ hr hm hs hg
    unfold changeRate
    positivity
  obtain ⟨hp,hq,hr,hm⟩ := H.bounds hi B he' hz ht
  obtain ⟨h₁,h₂⟩ := H.sum_close hz
  have h₃ : |r.r z| ≤ B.C := (abs_of_nonneg hr.1).le.trans hr.2
  have h₄ : |r.m z| ≤ B.C := (abs_of_nonneg hm.1).le.trans hm.2
  have hg := P.gradErr_controls S r z
  have hc := P.expense_bound S z
  unfold changeRate
  by_cases hl : z ∈ P.living S
  · rw [indicator_of_mem hl,← add_mul]
    exact point_quadratic B.large he (add_nonneg he hC) hE hF h₃ h₄ h₁ h₂
      (by rw [abs_le]; exact ⟨by linarith [hr.1,hp.2],by linarith [hr.2,hp.1]⟩)
      (by rw [abs_le]; exact ⟨by linarith [hm.1,hq.2],by linarith [hm.2,hq.1]⟩) hg hc
  rw [indicator_of_notMem hl,mul_zero,add_zero]
  obtain ⟨h₅,h₆⟩ := H.quiet_close hz (P.quiet_off S hl)
  exact point_quadratic B.large he he hE hF h₃ h₄ h₁ h₂ h₅ h₆ hg hc
end Layout
end FluxIteration.Pulse
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
theorem Gauge.bound (k : Gauge) (hs : 0 < s) (d : ℝ) :
    0 ≤ k.factor s d ∧ k.factor s d ≤ extraWeight s := by
  have he : 1 ≤ extraWeight s := le_add_of_nonneg_right (by positivity)
  cases k with
  | weighted => exact ⟨zero_le_one.trans he,le_rfl⟩
  | raw => exact ⟨zero_le_one,he⟩
  | distant =>
    exact ⟨mul_nonneg outside_spec.1 (zero_le_one.trans he),
      mul_le_of_le_one_left (zero_le_one.trans he) outside_spec.2.1⟩
theorem Gauge.range {κ : ℝ} (k : Gauge) (hκ : 0 < κ) (hs : κ ≤ s) (d : ℝ) :
    0 ≤ k.factor s d ∧ k.factor s d ≤ extraWeight κ := by
  obtain ⟨h₁,h₂⟩ := k.bound (hκ.trans_le hs) d
  exact ⟨h₁,h₂.trans (add_le_add le_rfl (one_div_le_one_div_of_le hκ hs))⟩
def ClosedCone (κ C : ℝ) := Icc κ C ×ˢ Icc (-C) C
def GoodTolerance (κ C ε ν : ℝ) :=
  ∀ k : Gauge, ∀ x ∈ ClosedCone κ C, ∀ y ∈ ClosedCone κ C,
    |x.1 - y.1| ≤ ε → |x.2 - y.2| ≤ ε →
      |k.factor x.1 x.2 - k.factor y.1 y.2| ≤ ν
theorem cone_of_abs {κ C x y : ℝ} (h : κ ≤ x) (hh : x ≤ C) (hy : |y| ≤ x) :
    (x,y) ∈ ClosedCone κ C := ⟨⟨h,hh⟩,abs_le.mp (hy.trans hh)⟩
theorem perturbed_norm {a b W ν : ℝ} {q v : E (N+1)}
    (ha : 0 ≤ a) (hW : a ≤ W) (hν : |a-b| ≤ ν) :
    |a*‖q‖ - b*‖v‖| ≤ W*‖q-v‖ + ν*‖v‖ := by
  have e : a*‖q‖ - b*‖v‖ = a*(‖q‖-‖v‖) + (a-b)*‖v‖ := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (norm_nonneg _)]
  exact add_le_add (mul_le_mul hW (abs_norm_sub_norm_le q v) (abs_nonneg _) (ha.trans hW))
    (mul_le_mul_of_nonneg_right hν (norm_nonneg _))
theorem moving_norm {a b c W ν : ℝ} {q u v : E (N+1)}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hW : a ≤ W) (hC : c ≤ W)
    (hν : |a-b| ≤ ν) :
    |a*‖q‖ - c*‖u‖ - b*‖v‖| ≤ W*‖q-(u+v)‖ + ν*(‖u‖+‖v‖) + (2*W)*‖u‖ := by
  have h₁ := perturbed_norm (q := q) (v := v) ha hW hν
  have h₂ : ‖q-v‖ ≤ ‖q-(u+v)‖ + ‖u‖ := by
    simpa only [show q-(u+v)+u = q-v by abel] using norm_add_le (q-(u+v)) u
  have h₃ := mul_le_mul_of_nonneg_left h₂ (ha.trans hW)
  have h₄ := mul_le_mul_of_nonneg_right hC (norm_nonneg u)
  have h₅ := mul_nonneg ((abs_nonneg _).trans hν) (norm_nonneg u)
  rw [sub_right_comm]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hc (norm_nonneg _))]
  linarith
theorem cut_factor_bound (k : Gauge) (χ : Bump K U) (w : Pulse N) (p : Profile N)
    (hz : z ∈ tsupport χ.f) (hs : 0 < p.s z) :
    |k.factor (p.s z) (p.d z) * ‖p.q z - χ.f z • w.q‖ - k.density p z +
      K.indicator (k.density p) z| ≤ K.indicator (w.mismatch p) z +
      (collar χ).indicator (w.collarRate p) z := by
  obtain ⟨ha,hb⟩ := k.bound hs (p.d z)
  by_cases hk : z ∈ K
  · have hc : z ∉ collar χ := fun hn => hn.2 hk
    have hf : χ.f z = 1 := (χ.flat z hk).eq_of_nhds
    rw [indicator_of_mem hk,indicator_of_mem hk,indicator_of_notMem hc,hf,one_smul,
      sub_add_cancel,add_zero,abs_of_nonneg (mul_nonneg ha (norm_nonneg _)),norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hc : z ∈ collar χ := ⟨hz,hk⟩
  rw [indicator_of_notMem hk,indicator_of_notMem hk,indicator_of_mem hc,add_zero,zero_add,
    Gauge.density,Profile.L,← mul_sub,abs_mul,abs_of_nonneg ha]
  have hsub := abs_norm_sub_norm_le (p.q z - χ.f z • w.q) (p.q z)
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (χ.range z).1] at hsub
  exact mul_le_mul hb (hsub.trans (mul_le_of_le_one_left (norm_nonneg _) (χ.range z).2))
    (abs_nonneg _) (ha.trans hb)
namespace Layout
variable [Fintype I] (P : Layout Ω p η I)
def debit (k : Gauge) (z : Z N) :=
  ∑ i, (P.K i).indicator (k.density p) z
def baseToll (z : Z N) := ∑ i,
    ((P.K i).indicator ((P.w i).mismatch p) z +
      (collar (P.χ i)).indicator ((P.w i).collarRate p) z)
theorem base_off (h : ∀ i, z ∉ tsupport (P.χ i).f) : P.base z = p.q z ∧
    (∀ k, P.debit k z = 0) ∧ P.baseToll z = 0 := by
  have hf (i) : (P.χ i).f z = 0 := not_ne_iff.mp (fun hn => h i (subset_tsupport _ hn))
  have hk (i) : z ∉ P.K i := fun hn => h i (inside_support (P.χ i) hn)
  have hc (i) : z ∉ collar (P.χ i) := fun hn => h i hn.1
  refine ⟨?_,?_,?_⟩
  · simp only [base,hf,zero_smul,Finset.sum_const_zero,sub_zero]
  · intro k
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (hk i) _
  · exact Finset.sum_eq_zero fun i _ => by
      rw [indicator_of_notMem (hk i),indicator_of_notMem (hc i),zero_add]
theorem base_bound (k : Gauge) (hs : 0 < p.s z) :
    |k.factor (p.s z) (p.d z) * ‖P.base z‖ - k.density p z + P.debit k z| ≤ P.baseToll z := by
  by_cases h : ∀ i, z ∉ tsupport (P.χ i).f
  · obtain ⟨h₁,h₂,h₃⟩ := P.base_off h
    rw [h₁,h₂,h₃,Gauge.density,Profile.L,sub_self,add_zero,abs_zero]
  push Not at h
  obtain ⟨i,hi⟩ := h
  have ho (j) (hne : j ≠ i) : z ∉ tsupport (P.χ j).f :=
    fun hj => Set.disjoint_left.mp (P.apart hne) hj hi
  have hk (j) (hne : j ≠ i) : z ∉ P.K j := fun hj => ho j hne (inside_support _ hj)
  have hc (j) (hne : j ≠ i) : z ∉ collar (P.χ j) := fun hj => ho j hne hj.1
  have hf (j) (hne : j ≠ i) : (P.χ j).f z = 0 :=
    not_ne_iff.mp fun hj => ho j hne (subset_tsupport _ hj)
  unfold base debit baseToll
  rw [Fintype.sum_eq_single i (fun j h => by rw [hf j h,zero_smul]),
    Fintype.sum_eq_single i (fun j h => indicator_of_notMem (hk j h) _),
    Fintype.sum_eq_single i (fun j h => by
      rw [indicator_of_notMem (hk j h),indicator_of_notMem (hc j h),zero_add])]
  exact cut_factor_bound k (P.χ i) (P.w i) p hi hs
end Layout
namespace Layout
variable [Fintype I] (P : Layout Ω p η I)
theorem debit_result (k : Gauge) (hp : Valid Ω p) :
    Integrable (P.debit k) (cyl Ω) ∧ (∫ z, P.debit k z ∂cyl Ω) = P.removed k := by
  have h (i) := (k.integrable hp).indicator (P.compact i).measurableSet
  refine ⟨integrable_finsetSum _ (fun i _ => h i),?_⟩
  unfold debit
  rw [integral_finsetSum _ (fun i _ => h i)]
  exact Finset.sum_congr rfl (fun i _ => integral_indicator (P.compact i).measurableSet)
theorem baseToll_result (hi : Interior Ω p) :
    Integrable P.baseToll (cyl Ω) ∧
      (∫ z, P.baseToll z ∂cyl Ω) = P.invoice mismatch + P.fringe := by
  let f (i : I) := (P.K i).indicator ((P.w i).mismatch p)
  let g (i : I) := (collar (P.χ i)).indicator ((P.w i).collarRate p)
  have hf (i) : Integrable (f i) (cyl Ω) :=
    (integrable_indicator_iff (P.compact i).measurableSet).mpr (P.mismatch_int hi i)
  have hg (i) : Integrable (g i) (cyl Ω) :=
    (integrable_indicator_iff (collar_meas _ (P.compact i))).mpr ((P.site i).collar_int hi _)
  have hh (i) : Integrable (fun z => f i z + g i z) (cyl Ω) := (hf i).add (hg i)
  refine ⟨integrable_finsetSum _ (fun i _ => hh i),?_⟩
  change (∫ z, ∑ i, (f i z + g i z) ∂cyl Ω) = _
  rw [integral_finsetSum _ (fun i _ => hh i),invoice,fringe,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (hf i) (hg i)]
  exact congrArg₂ (· + ·) (integral_indicator (P.compact i).measurableSet)
    (integral_indicator (collar_meas _ (P.compact i)))
end Layout
namespace Layout
variable [Fintype I] {P : Layout Ω p η I} {S : Schedule P.m}
    (H : P.Expansion δ S ε r)
def driftRate (P : Layout Ω p η I) (S : Schedule P.m) (r : Profile N)
    (W ν : ℝ) (z : Z N) :=
  W*P.residualErr S r z + ν*(‖P.base z‖ + ‖P.kick S z‖) +
    (2*W)*(P.living S).indicator (fun z => ‖P.base z‖) z
variable {ν : ℝ}
include H
theorem Expansion.drift_point (hi : Interior Ω p) (B : P.Buffer δ)
    (he : ε ≤ 1) (he' : ε ≤ B.κ) (hn : 0 ≤ ν) (hc : GoodTolerance B.κ B.C ε ν)
    (k : Gauge) (hz : z ∈ spaceTime Ω 1) :
    |k.density r z - k.factor (p.s z) (p.d z)*‖P.base z‖ - P.samples S (.gauge k) z| ≤
      P.driftRate S r (extraWeight B.κ) ν z := by
  have hκ := B.small
  have hW : 0 ≤ extraWeight B.κ := by unfold extraWeight; positivity
  have hi' : 0 ≤ (P.living S).indicator (fun z => ‖P.base z‖) z := by
    by_cases h : z ∈ P.living S
    · rw [indicator_of_mem h]
      exact norm_nonneg _
    rw [indicator_of_notMem h]
  have hr : 0 ≤ P.residualErr S r z := norm_nonneg _
  unfold driftRate
  by_cases ht : z ∈ P.region
  swap
  · have hf : ∀ i, z ∉ tsupport (P.χ i).f := fun i h => ht (mem_iUnion.mpr ⟨i,h⟩)
    obtain ⟨hs,hd,hq⟩ := H.early z hz ht
    obtain ⟨hb,_⟩ := P.base_off hf
    obtain ⟨_,_,_,_,_,ha⟩ := P.quiet_eq S (P.quiet_none S hf)
    rw [Gauge.density,Profile.L,hs,hd,hq,hb,ha,sub_self,sub_zero,abs_zero]
    positivity
  have h₁ := H.late B hz ht
  have h₂ := H.late_model B he' hz ht
  have h₃ := H.upper hi he hz
  obtain ⟨h₄,h₅⟩ := B.bounds z hz ht
  have h₆ := P.lead_bounds S hi hz
  have h₇ : |r.d z| ≤ r.s z := by
    have h : 0 ≤ r.r z ∧ 0 ≤ r.m z := H.approx.pos z hz
    unfold Profile.s Profile.d
    rw [abs_le]
    constructor <;> linarith
  have h₈ : B.κ ≤ r.s z := by linarith
  have h₉ : B.κ ≤ p.s z := by linarith
  have ha := k.range hκ h₈ (r.d z)
  have hb := k.range hκ h₉ (p.d z)
  have hdiff := hc k _ (cone_of_abs h₈ (h₃.trans h₅) h₇)
    _ (cone_of_abs h₂ (by linarith [h₆.2]) h₆.1.le) (H.s z hz) (H.d z hz)
  rw [Gauge.density,Profile.L,P.samples_gauge]
  by_cases hl : z ∈ P.living S
  · rw [indicator_of_mem hl]
    exact moving_norm ha.1 hb.1 ha.2 hb.2 hdiff
  obtain ⟨hs,hd,_,_,hq,_⟩ := P.quiet_eq S (P.quiet_off S hl)
  rw [indicator_of_notMem hl,residualErr,hq,norm_zero,add_zero,add_zero,mul_zero,sub_zero,
    mul_zero,add_zero]
  change |k.factor (r.s z) (r.d z) - k.factor (P.leadS S z) (P.leadD S z)| ≤ ν at hdiff
  rw [hs,hd] at hdiff
  exact perturbed_norm ha.1 ha.2 hdiff
theorem Expansion.price_point (hi : Interior Ω p) (B : P.Buffer δ)
    (he : ε ≤ 1) (he' : ε ≤ B.κ) (hn : 0 ≤ ν) (hc : GoodTolerance B.κ B.C ε ν)
    (k : Gauge) (hz : z ∈ spaceTime Ω 1) :
    |k.density r z - k.density p z + P.debit k z - P.samples S (.gauge k) z| ≤
      P.baseToll z + P.driftRate S r (extraWeight B.κ) ν z := by
  have h₁ := P.base_bound k ((abs_nonneg _).trans_lt (hi.pos z hz))
  have h₂ := H.drift_point hi B he he' hn hc k hz
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  rw [abs_le]
  constructor <;> linarith
end Layout
namespace Layout
variable [Fintype I] {P : Layout Ω p η I} {S : Schedule P.m}
    (H : P.Expansion δ S ε r)
variable {ν : ℝ}
def driftBound (P : Layout Ω p η I) (S : Schedule P.m) (W ε ν : ℝ) :=
  W*((N+1:ℝ)*ε) +
    ν*((∫ z, ‖P.base z‖ ∂cyl Ω) + (∫ z, P.samples S (.gauge .raw) z ∂cyl Ω)) +
    (2*W)*(∫ z in P.living S, ‖P.base z‖ ∂cyl Ω)
include H
theorem Expansion.drift_integral (hΩ : IsBoundedLipschitzDomain Ω)
    (hp : Valid Ω p) (hi : Interior Ω p) {W : ℝ} (hW : 0 ≤ W) (ν : ℝ) :
    Integrable (P.driftRate S r W ν) (cyl Ω) ∧
    (∫ z, P.driftRate S r W ν z ∂cyl Ω) ≤ P.driftBound S W ε ν := by
  obtain ⟨hr,hr'⟩ := H.residualErr_le hΩ hp hi
  have hb := (P.base_int hΩ hp).norm
  have hk := (P.kick_int hΩ hi S).norm
  have hbk : Integrable (fun z => ‖P.base z‖ + ‖P.kick S z‖) (cyl Ω) := hb.add hk
  have ha : Integrable (fun z => W*P.residualErr S r z + ν*(‖P.base z‖ + ‖P.kick S z‖))
      (cyl Ω) := (hr.const_mul _).add (hbk.const_mul _)
  have hd := (hb.indicator (P.living_meas S)).const_mul (2*W)
  refine ⟨ha.add hd,?_⟩
  unfold driftRate driftBound
  rw [integral_add ha hd,integral_add (hr.const_mul W) (hbk.const_mul ν),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hb hk,
    integral_indicator (P.living_meas S)]
  simp only [P.kick_norm]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr' hW) le_rfl) le_rfl
theorem Expansion.price_integral (hΩ : IsBoundedLipschitzDomain Ω)
    (hp : Valid Ω p) (hi : Interior Ω p) (hr : Valid Ω r)
    (B : P.Buffer δ) (he : ε ≤ 1) (he' : ε ≤ B.κ)
    (hn : 0 ≤ ν) (hc : GoodTolerance B.κ B.C ε ν) (k : Gauge) :
    |(∫ z, k.density r z ∂cyl Ω) - (∫ z, k.density p z ∂cyl Ω) + P.removed k -
      (∫ z, P.samples S (.gauge k) z ∂cyl Ω)| ≤
        P.invoice mismatch + P.fringe + P.driftBound S (extraWeight B.κ) ε ν := by
  have hW : 0 ≤ extraWeight B.κ := by
    have := B.small
    unfold extraWeight
    positivity
  obtain ⟨hd,hd'⟩ := H.drift_integral hΩ hp hi hW ν
  obtain ⟨hb,hb'⟩ := P.baseToll_result hi
  obtain ⟨hf,hf'⟩ := P.debit_result k hp
  have hrs := k.integrable hr
  have hps := k.integrable hp
  have hm : Integrable (fun z => k.density r z - k.density p z) (cyl Ω) := hrs.sub hps
  have hmf : Integrable (fun z => k.density r z - k.density p z + P.debit k z) (cyl Ω) :=
    hm.add hf
  rw [← hf',← integral_sub hrs hps,← integral_add hm hf,
    ← integral_sub hmf (P.samples_int hΩ hi S _)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (hb.add hd) ((on_cyl hΩ).mono fun _ hz => H.price_point hi B he he' hn hc k hz)).trans ?_)
  exact (integral_add hb hd).le.trans (add_le_add hb'.le hd')
end Layout
end FluxIteration.Pulse
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 TravellingCell
open scoped ContDiff NNReal ENNReal RealInnerProductSpace
namespace FluxIteration.Pulse
open TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {p r : Profile N} {M η ε t₀ δ : ℝ}
    {I : Type} {K U : Set (Z N)} {w : Pulse N}
    {z : Z N} {t y s d μ c Q : ℝ}
    {stable : Profile N → ℝ → Prop}
namespace Layout
variable [Fintype I] (P : Layout Ω p η I)
def changeBound (S : Schedule P.m) (C ε : ℝ) :=
  (1+ε)*(∫ z, P.samples S .expense z ∂cyl Ω) + C*((N+1:ℝ)*(2*ε)) +
    (ε*(∫ z, oldSize p z ∂cyl Ω) + C*(∫ z in P.living S, oldSize p z ∂cyl Ω))
theorem change_fine (hΩ : IsBoundedLipschitzDomain Ω) (hp : Valid Ω p)
    (hi : Interior Ω p) (hη : 0 < η) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ S in refinePulse P.m,
      P.changeBound S C ε ≤ P.adjusted .expense + η/4 := by
  let f := fun ε : ℝ => (1+ε)*P.adjusted .expense + C*((N+1:ℝ)*(2*ε)) +
    (ε*(∫ z, oldSize p z ∂cyl Ω) + C*0)
  have hc : Continuous f := by unfold f; fun_prop
  have hs : f 0 < P.adjusted .expense + η/4 := by unfold f; simp; positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds hs))] with ε hε
  have ht : Tendsto (fun S => P.changeBound S C ε) (refinePulse P.m) (𝓝 (f ε)) :=
    (((P.samples_limit hΩ hi .expense).const_mul (1+ε)).add_const _).add
      (((P.living_limit hΩ (oldSize_int hΩ hp)).const_mul C).const_add _)
  exact (ht.eventually (gt_mem_nhds (show f ε < _ from hε))).mono fun _ hh => hh.le
theorem drift_fine (hΩ : IsBoundedLipschitzDomain Ω) (hp : Valid Ω p)
    (hi : Interior Ω p) (hη : 0 < η) (W : ℝ) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ S in refinePulse P.m,
      P.driftBound S W ε ν ≤ η/4 := by
  let f := fun ν ε : ℝ => W*((N+1:ℝ)*ε) +
    ν*((∫ z, ‖P.base z‖ ∂cyl Ω) + P.adjusted (.gauge .raw)) + (2*W)*0
  have hc : Continuous (fun ν => f ν 0) := by unfold f; fun_prop
  have hs : f 0 0 < η/4 := by unfold f; simp; positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds hs))] with ν hν
  have hc' : Continuous (f ν) := by unfold f; fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hc'.continuousAt.preimage_mem_nhds (gt_mem_nhds (show f ν 0 < η/4 from hν)))] with ε hε
  have ht : Tendsto (fun S => P.driftBound S W ε ν) (refinePulse P.m) (𝓝 (f ν ε)) :=
    ((((P.samples_limit hΩ hi (.gauge .raw)).const_add _).const_mul ν).const_add _).add
      ((P.living_limit hΩ (P.base_int hΩ hp).norm).const_mul (2*W))
  exact (ht.eventually (gt_mem_nhds (show f ν ε < η/4 from hε))).mono fun _ hh => hh.le
end Layout
namespace Layout
variable [Fintype I] {P : Layout Ω p η I} {S : Schedule P.m}
    (H : P.Expansion δ S ε r)
variable {ν : ℝ}
include H
theorem Expansion.priced (hΩ : IsBoundedLipschitzDomain Ω)
    (hp : Valid Ω p) (hi : Interior Ω p) (hr : Valid Ω r)
    (B : P.Buffer δ) (he : ε ≤ 1) (he' : ε ≤ B.κ)
    (hn : 0 ≤ ν) (hc : GoodTolerance B.κ B.C ε ν)
    (hf : P.Fine (η/4)) (hd : P.driftBound S (extraWeight B.κ) ε ν ≤ η/4)
    (hs : ∀ k, |(∫ z, P.samples S k z ∂cyl Ω) - P.adjusted k| ≤ η/4) :
    P.Priced r η := by
  intro k
  have h₁ := abs_le.mp (H.price_integral hΩ hp hi hr B he he' hn hc k)
  have h₂ := abs_le.mp (hs (.gauge k))
  have h₃ := abs_le.mp (hf.mean (.gauge k))
  rw [abs_le]
  constructor <;> linarith [hf.rate]
end Layout
end FluxIteration.Pulse
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Function
variable {c s d r : ℝ} {v : ℝ → ℝ} {D : Set (ℝ × ℝ)}
def block (D : Set (ℝ × ℝ)) : Set WaveArgs :=
  {x | (x.1,x.2.1) ∈ D ∧ x.2.2.1 ∈ Icc (0:ℝ) 1 ∧ x.2.2.2 ∈ Icc (0:ℝ) phasePeriod}
lemma block_compact (hc : IsCompact D) : IsCompact (block D) := by
  let P : (ℝ × ℝ) × ℝ × ℝ → WaveArgs := fun x => (x.1.1,x.1.2,x.2.1,x.2.2)
  have he : block D = P '' (D ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) phasePeriod) := by
    ext x
    constructor
    · exact fun h => ⟨((x.1,x.2.1),x.2.2),h,rfl⟩
    · rintro ⟨⟨⟨a,b⟩,c,d⟩,h,rfl⟩
      exact h
  rw [he]
  exact (hc.prod (isCompact_Icc.prod isCompact_Icc)).image (by unfold P;fun_prop)
lemma Repeats.bound {Y : Type} [NormedAddCommGroup Y] {f : WaveArgs → Y} (hr : Repeats f)
    (hc : IsCompact D) (hf : ContinuousOn f (block D)) :
    ∃ B : ℝ, ∀ x : WaveArgs, (x.1,x.2.1) ∈ D → x.2.2.1 ∈ Icc (0:ℝ) 1 → ‖f x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (block_compact hc).exists_bound_of_continuousOn hf
  refine ⟨B,?_⟩
  rintro ⟨s,d,r,t⟩ hs hr'
  obtain ⟨y,hy,hy'⟩ := (hr.all s d r).exists_mem_Ico phasePeriod_pos t 0
  rw [zero_add] at hy
  rw [hy']
  exact hB (s,d,r,y) ⟨hs,hr',Ico_subset_Icc_self hy⟩
lemma U_repeats (c : ℝ) (v : ℝ → ℝ) : Repeats (U c v) := by
  rintro ⟨s,d,r,t⟩
  rw [shift_arg]
  exact osc_periodic s d c r v t
lemma Df_repeats (hp : Periodic v phasePeriod) : Repeats (Df v) := by
  rintro ⟨s,d,r,t⟩
  rw [shift_arg]
  exact totalD_per hp d r t
lemma Df_reg (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (Df v) := by
  unfold Df totalD
  fun_prop
lemma tau_derivs (hc : IsCompact D) (hp : Periodic v phasePeriod)
    (hh : ∀ x ∈ D, ValidWave x.1 x.2 c v) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : WaveArgs, (x.1,x.2.1) ∈ D → x.2.2.1 ∈ Icc (0:ℝ) 1 →
      |tau c v x| ≤ B ∧ ‖fderiv ℝ (tau c v) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (tau c v)) x‖ ≤ B ∧ ‖fderiv ℝ (U c v) x‖ ≤ B := by
  have hp' : Repeats (tau c v) := tau_per hp c
  have h (x) (hx : x ∈ block D) : ContDiffAt ℝ ∞ (tau c v) x :=
    tau_reg (hh _ hx.1) hx.2.1 _
  have h' (x) (hx : x ∈ block D) : ContDiffAt ℝ ∞ (U c v) x :=
    U_reg (hh _ hx.1) hx.2.1 _
  obtain ⟨B₀,h₀⟩ := hp'.bound hc fun x hx => (h x hx).continuousAt.continuousWithinAt
  obtain ⟨B₁,h₁⟩ := hp'.differential.bound hc
    fun x hx => ((h x hx).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B₂,h₂⟩ := hp'.differential.differential.bound hc fun x hx =>
    (((h x hx).fderiv_right (m := ∞) (by simp)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B₃,h₃⟩ := (U_repeats c v).differential.bound hc
    fun x hx => ((h' x hx).continuousAt_fderiv (by simp)).continuousWithinAt
  refine ⟨max 1 (max (max B₀ B₁) (max B₂ B₃)),by positivity,?_⟩
  intro x hx hy
  have a := h₀ x hx hy
  rw [Real.norm_eq_abs] at a
  exact ⟨a.trans (by simp), (h₁ x hx hy).trans (by simp), (h₂ x hx hy).trans (by simp),
    (h₃ x hx hy).trans (by simp)⟩
lemma gap_on_block (hc : IsCompact D) (hp : Periodic v phasePeriod) (hv : ContDiff ℝ ∞ v)
    (hh : ∀ x ∈ D, ValidWave x.1 x.2 c v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : WaveArgs, (x.1,x.2.1) ∈ D → x.2.2.1 ∈ Icc (0:ℝ) 1 →
      |Df v x| + δ ≤ x.1 + U c v x := by
  let g : WaveArgs → ℝ := fun z => z.1 + U c v z - |Df v z|
  have h1 : ContinuousOn (U c v) (block D) :=
    fun x hx => (U_reg (hh _ hx.1) hx.2.1 _).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (block D) :=
    (continuousOn_fst.add h1).sub (Df_reg hv).continuous.abs.continuousOn
  have hr : Repeats g := by
    intro z
    simp only [g,U_repeats c v z,Df_repeats hp z]
    simp [phaseAdd,phaseAxis]
  by_cases he : (block D).Nonempty
  · obtain ⟨x,hx,hhx⟩ := (block_compact hc).exists_isMinOn he hg
    have hδ : 0 < g x := sub_pos.mpr ((hh _ hx.1).positive _ hx.2.1 _)
    refine ⟨g x,hδ,?_⟩
    rintro ⟨s,d,r,t⟩ hs h'
    obtain ⟨y,hy,hy'⟩ := (hr.all s d r).exists_mem_Ico phasePeriod_pos t 0
    rw [zero_add] at hy
    have hz : g x ≤ g (s,d,r,t) := hy'.symm ▸ (hhx (show (s,d,r,y) ∈ block D from
      ⟨hs,h',Ico_subset_Icc_self hy⟩))
    exact add_le_of_le_sub_left (by simpa only [g] using hz)
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx hr
    exact (he ⟨(x.1,x.2.1,x.2.2.1,0),hx,hr,left_mem_Icc.mpr phasePeriod_pos.le⟩).elim
structure Safe (D : Set (ℝ × ℝ)) (c : ℝ) (v : ℝ → ℝ) : Prop where
  comp : IsCompact D
  good : ∀ x ∈ D, ValidWave x.1 x.2 c v
lemma safe_tube {X : Type} [TopologicalSpace X] {A : Set X} {f : X → ℝ × ℝ}
    (hA : IsCompact A) (hf : ContinuousOn f A)
    (hh : ∀ z ∈ A, ∀ᶠ y in 𝓝 (f z), ValidWave y.1 y.2 c v) :
    ∃ D : Set (ℝ × ℝ), Safe D c v ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ A, ∀ s d, |s-(f z).1| ≤ δ → |d-(f z).2| ≤ δ → (s,d) ∈ D := by
  let W : Set (ℝ × ℝ) := {y | ValidWave y.1 y.2 c v}
  have hc := hA.image_of_continuousOn hf
  have hs : f '' A ⊆ interior W := by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hh z hz)
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_cthickening_subset_open isOpen_interior hs
  refine ⟨cthickening δ (f '' A),⟨hc.cthickening,fun x h => (show x ∈ W from interior_subset (hsub h))⟩,
    δ,hδ,?_⟩
  intro z hz s d ha hb
  apply mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem f hz)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le ha hb
structure Saturation (δ : ℝ) (β : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ β
  unmodified : ∀ k, |k| ≤ δ/4 → β k = k
  global : ∀ k, |β k| ≤ δ
  slope : ∀ k, |deriv β k| ≤ 1
theorem saturate {δ : ℝ} (hd : 0 < δ) : ∃ β, Saturation δ β := by
  have hI : Icc (-(δ/4)) (δ/4) ⊆ Ioo (-(δ/2)) (δ/2) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  obtain ⟨b⟩ := bump_exists isCompact_Icc isOpen_Ioo hI
    ((isBounded_Ioo _ _).isCompact_closure)
  have hc := b.smooth.continuous
  refine ⟨anti b.f,anti_regular b.smooth,?_,?_,?_⟩
  · intro k hk
    have hh : uIcc 0 k ⊆ Icc (-(δ/4)) (δ/4) :=
      uIcc_subset_Icc ⟨by linarith,by linarith⟩ (abs_le.mp hk)
    unfold anti
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))
      (fun x hx => (b.flat x (hh hx)).eq_of_nhds)]
    simp
  · intro k
    have hi : Integrable b.f volume := hc.integrable_of_hasCompactSupport b.cp
    have ha : Integrable (Set.indicator (Ioo (-(δ/2)) (δ/2)) (fun _ => (1:ℝ))) volume :=
      (integrableOn_const (measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
    have he : (∫ x, ‖b.f x‖) ≤ δ := by
      have hm : (fun x => ‖b.f x‖) ≤ Set.indicator (Ioo (-(δ/2)) (δ/2)) (fun _ => (1:ℝ)) := by
        intro x
        simp only [Real.norm_of_nonneg (b.range x).1]
        by_cases hx : x ∈ Ioo (-(δ/2)) (δ/2)
        · rw [Set.indicator_of_mem hx]; exact (b.range x).2
        · rw [Set.indicator_of_notMem hx]
          exact le_of_eq (not_ne_iff.mp (fun hz => hx (b.support (subset_tsupport _ hz))))
      refine (integral_mono hi.norm ha hm).trans ?_
      rw [integral_indicator measurableSet_Ioo,setIntegral_const,Measure.real,Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
      linarith
    rw [anti,← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
      ((setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans he)
  · intro k
    rw [(anti_deriv hc k).deriv,abs_of_nonneg (b.range k).1]
    exact (b.range k).2
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {w : Pulse N}
open FluxIteration.Pulse
lemma unit_sq (w : Pulse N) : ∑ i, w.unit i * w.unit i = 1 := by
  have he : ∑ i, w.q i * w.q i = ‖w.q‖ ^ 2 := by
    simpa only [PiLp.inner_apply,Real.inner_apply, RCLike.conj_to_real] using
      (real_inner_self_eq_norm_sq w.q)
  simp only [Pulse.unit,div_mul_div_comm,← Finset.sum_div,he,pow_two]
  exact div_self (by have := norm_pos_iff.mpr w.pos; positivity)
lemma unit_bound (w : Pulse N) (i) : |w.unit i| ≤ 1 := by
  have hx := norm_pos_iff.mpr w.pos
  rw [Pulse.unit,abs_div,abs_of_pos hx,div_le_one hx,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _
lemma unit_mul (w : Pulse N) (i) : w.unit i * ‖w.q‖ = w.q i :=
  div_mul_cancel₀ _ (norm_pos_iff.mpr w.pos).ne'
def xproject (i : Fin (N+1)) : E (N+1) →L[ℝ] ℝ := PiLp.proj 2 _ i
lemma phase_linear (w : Pulse N) (ℓ : ℝ) :
    ∃ L : ST N →L[ℝ] ℝ, w.phase ℓ = L ∧
      (∀ i, L (axis i) = w.unit i / ℓ) ∧ L (0,1) = -w.c/ℓ^2 := by
  let L : E (N+1) →L[ℝ] ℝ := ∑ i, w.unit i • xproject i
  let F : ST N →L[ℝ] ℝ := ℓ⁻¹ • (L.comp (.fst ℝ _ _)) +
    (-w.c/ℓ^2) • (.snd ℝ _ _)
  refine ⟨F,?_,?_,?_⟩
  · funext z
    simp [F,L,xproject,Pulse.phase,Pulse.spacePhase,div_eq_inv_mul]
  · intro i
    have he : L (EuclideanSpace.single i 1) = w.unit i := by
      simp [L,xproject]
    simp [F,axis,he,div_eq_inv_mul]
  · simp [F]
lemma phase_smooth (w : Pulse N) (ℓ : ℝ) : ContDiff ℝ ∞ (w.phase ℓ) := by
  obtain ⟨L,hL,_⟩ := phase_linear w ℓ
  exact hL.symm ▸ L.contDiff
lemma phase_X (w : Pulse N) (ℓ : ℝ) (p : ST N) (i) :
    partialX (w.phase ℓ) p i = w.unit i/ℓ := by
  obtain ⟨L,hL,h,_⟩ := phase_linear w ℓ
  rw [partialX,hL,L.hasFDerivAt.fderiv]
  exact h i
lemma phase_T (w : Pulse N) (ℓ : ℝ) (p : ST N) :
    partialT (w.phase ℓ) p = -w.c/ℓ^2 := by
  obtain ⟨L,hL,_,h⟩ := phase_linear w ℓ
  rw [partialT,hL,L.hasFDerivAt.fderiv]
  exact h
structure Packet (N : ℕ) where
  w : Pulse N
  χ : Field N
  s : Field N
  d : Field N
  A : ℝ → ℝ
  α : ℝ → ℝ
  β : ℝ → ℝ
  ℓ : ℝ
  γ : ℝ
namespace Packet
variable (P : Packet N)
def eta (p : ST N) := P.α p.2
def offset (p : ST N) := P.A p.2
def scale (p : ST N) := P.χ p * P.eta p
def angle (p : ST N) := P.w.phase P.ℓ p
def dirgrad (f : Field N) (p : ST N) := ∑ i, P.w.unit i * partialX f p i
def lateral (p : ST N) := P.dirgrad P.χ p
def baseD (p : ST N) := P.d p + P.lateral p * P.offset p
def baseS (z : ST N × ℝ) := P.s z.1 + P.β z.2
def slow (z : ST N × ℝ) : WaveArgs :=
  (P.baseS z,P.baseD z.1,P.scale z.1,0)
def X (z : ST N × ℝ) : WaveArgs :=
  (P.baseS z,P.baseD z.1,P.scale z.1,P.angle z.1)
def Θ (p : ST N) := P.offset p + P.ℓ * P.eta p * anti P.w.v (P.angle p)
def Ψ (p : ST N) (i : Fin (N+1)) := P.w.unit i * (P.χ p * P.Θ p)
def U₀ (z : ST N × ℝ) := U P.w.c P.w.v (P.X z)
def τ₀ (z : ST N × ℝ) := tau P.w.c P.w.v (P.X z)
def Φ (z : ST N × ℝ) (i : Fin (N+1)) :=
  (P.γ*P.ℓ*P.w.unit i) * P.τ₀ z
def Y (z : ST N × ℝ) := ∑ i, dbase (fun x => P.Φ x i) (axis i) z
def H (z : ST N × ℝ) := z.2 + P.Y z
def V (z : ST N × ℝ) := shiftVector P.Φ z
def Z (p : ST N) := psiDiv P.Ψ p
structure Smooth (P : Packet N) : Prop where
  positive : 0 < P.ℓ
  shape : ContDiff ℝ ∞ P.χ
  s : ContDiff ℝ ∞ P.s
  d : ContDiff ℝ ∞ P.d
  offset : ContDiff ℝ ∞ P.A
  amp : ContDiff ℝ ∞ P.α
  beta : ContDiff ℝ ∞ P.β
  wave : ContDiff ℝ ∞ P.w.v
  valid : ∀ p ∈ tsupport P.χ, ∀ k, ValidWave (P.baseS (p,k)) (P.baseD p) P.w.c P.w.v
  range : ∀ p ∈ tsupport P.χ, P.scale p ∈ Icc (0:ℝ) 1
variable {P}
lemma Smooth.lateral (h : P.Smooth) : ContDiff ℝ ∞ P.lateral := by
  unfold Packet.lateral dirgrad
  apply ContDiff.sum
  intro i _
  have hf : ContDiff ℝ ∞ (fderiv ℝ P.χ) := h.shape.fderiv_right (by simp)
  exact contDiff_const.mul (hf.clm_apply (contDiff_const (c := axis i)))
lemma Smooth.X (h : P.Smooth) : ContDiff ℝ ∞ P.X := by
  exact ((h.s.comp contDiff_fst).add (h.beta.comp contDiff_snd)).prodMk
    (((h.d.add (h.lateral.mul (h.offset.comp contDiff_snd))).comp contDiff_fst).prodMk
      (((h.shape.mul (h.amp.comp contDiff_snd)).comp contDiff_fst).prodMk
        ((phase_smooth P.w P.ℓ).comp contDiff_fst)))
lemma Smooth.slow (h : P.Smooth) : ContDiff ℝ ∞ P.slow := by
  have ha := h.X
  exact ha.fst.prodMk (ha.snd.fst.prodMk (ha.snd.snd.fst.prodMk contDiff_const))
lemma Smooth.theta (h : P.Smooth) : ContDiff ℝ ∞ P.Θ :=
  (h.offset.comp contDiff_snd).add ((contDiff_const.mul (h.amp.comp contDiff_snd)).mul
    ((anti_regular h.wave).comp (phase_smooth P.w P.ℓ)))
lemma Smooth.psi (h : P.Smooth) (i) : ContDiff ℝ ∞ (fun p => P.Ψ p i) :=
  contDiff_const.mul (h.shape.mul h.theta)
lemma tau_off {p : ST N} (hp : P.χ p = 0) (k) : P.τ₀ (p,k) = 0 := by
  simp [τ₀,Packet.X,scale,hp,tau_zero]
lemma Smooth.phiBase (h : P.Smooth) : ContDiff ℝ ∞ P.τ₀ := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨p,k⟩
  by_cases hx : p ∈ tsupport P.χ
  · exact (tau_reg (h.valid p hx k) (h.range p hx) (P.angle p)).comp (p,k) h.X.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)] with z hz
    exact tau_off (not_ne_iff.mp (fun hh => hz (subset_tsupport _ hh))) z.2
lemma Smooth.phi (h : P.Smooth) (i) : ContDiff ℝ ∞ (fun z => P.Φ z i) :=
  contDiff_const.mul h.phiBase
end Packet
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open FluxIteration.Pulse
section Directional
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {u v : E' → ℝ} {x : E'}
lemma diff_mul (a : E') (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun y => u y * v y) x a =
      u x * fderiv ℝ v x a + v x * fderiv ℝ u x a := by
  rw [fderiv_fun_mul hu hv,add_apply,smul_apply,smul_apply]
  rfl
lemma diff_scale (a : E') (hu : DifferentiableAt ℝ u x) (c : ℝ) :
    fderiv ℝ (fun y => c * u y) x a = c * fderiv ℝ u x a := by
  rw [fderiv_const_mul hu c,smul_apply]
  rfl
lemma diff_add (a : E') (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun y => u y + v y) x a =
      fderiv ℝ u x a + fderiv ℝ v x a := by
  rw [fderiv_fun_add hu hv,add_apply]
lemma diff_comp (a : E') (hu : DifferentiableAt ℝ u x)
    {f : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt f c (u x)) :
    fderiv ℝ (fun y => f (u y)) x a = c * fderiv ℝ u x a := by
  exact congrArg (fun L : E' →L[ℝ] ℝ => L a) (hd.comp_hasFDerivAt x hu.hasFDerivAt).fderiv
lemma diff_snd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a x : X × ℝ) {f : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt f c x.2) :
    fderiv ℝ (fun z : X × ℝ => f z.2) x a = c * a.2 := by
  have h0 : DifferentiableAt ℝ (@Prod.snd X ℝ) x := differentiableAt_snd
  rw [diff_comp a h0 hd,hasFDerivAt_snd.fderiv]
  rfl
lemma diff_sum {I : Type} [Fintype I] {f : I → E' → ℝ} (a : E')
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    fderiv ℝ (fun y => ∑ i, f i y) x a = ∑ i, fderiv ℝ (f i) x a := by
  rw [fderiv_fun_sum (fun i _ => hf i),sum_apply]
end Directional
namespace Packet
variable {P : Packet N} {p : ST N}
lemma Smooth.offset_reg (h : P.Smooth) : ContDiff ℝ ∞ P.offset :=
  h.offset.comp contDiff_snd
lemma Smooth.eta_reg (h : P.Smooth) : ContDiff ℝ ∞ P.eta :=
  h.amp.comp contDiff_snd
lemma Smooth.amp_reg (h : P.Smooth) : ContDiff ℝ ∞ P.scale :=
  h.shape.mul h.eta_reg
lemma angle_reg (P : Packet N) : ContDiff ℝ ∞ P.angle := phase_smooth P.w P.ℓ
lemma Smooth.angle_anti (h : P.Smooth) :
    ContDiff ℝ ∞ (fun p => anti P.w.v (P.angle p)) :=
  (anti_regular h.wave).comp P.angle_reg
lemma Smooth.theta_dir (h : P.Smooth) (p a : ST N) :
    fderiv ℝ P.Θ p a =
      deriv P.A p.2 * a.2 + P.ℓ * P.eta p * (P.w.v (P.angle p) * fderiv ℝ P.angle p a) +
        anti P.w.v (P.angle p) * (P.ℓ * (deriv P.α p.2 * a.2)) := by
  have he := (h.eta_reg.differentiable (by simp)) p
  have ha := (h.angle_anti.differentiable (by simp)) p
  unfold Θ
  rw [diff_add a (h.offset_reg.differentiable (by simp) p)
      ((he.const_mul P.ℓ).fun_mul ha),diff_mul a (he.const_mul P.ℓ) ha,
    diff_scale a he, diff_comp a (P.angle_reg.differentiable (by simp) p)
      (anti_deriv h.wave.continuous _)]
  unfold eta Packet.offset
  rw [diff_snd a p ((h.offset.differentiable (by simp) _).hasDerivAt),
    diff_snd a p ((h.amp.differentiable (by simp) _).hasDerivAt)]
  ring
end Packet
namespace Packet
variable {P : Packet N} (h : P.Smooth)
include h
lemma Smooth.theta_X (p : ST N) (i) :
    partialX P.Θ p i = P.eta p * P.w.v (P.angle p) * P.w.unit i := by
  have he : fderiv ℝ P.angle p (axis i) = P.w.unit i / P.ℓ := phase_X _ _ _ _
  change fderiv ℝ P.Θ p (axis i) = _
  rw [h.theta_dir,he]
  change _ * 0 + _ + _ * (_ * (_ * (0:ℝ))) = _
  field_simp [h.positive.ne']
  ring
lemma Smooth.psi_dir (p : ST N) (i) (a : ST N) :
    fderiv ℝ (fun z => P.Ψ z i) p a =
      P.w.unit i * (P.χ p * fderiv ℝ P.Θ p a + P.Θ p * fderiv ℝ P.χ p a) := by
  have hc := h.shape.differentiable (by simp) p
  have ht := h.theta.differentiable (by simp) p
  unfold Ψ
  rw [diff_scale a (hc.fun_mul ht),diff_mul a hc ht]
theorem Smooth.div_formula (p : ST N) :
    P.Z p = P.scale p * P.w.v (P.angle p) + P.Θ p * P.lateral p := by
  have hx (i) : partialX (fun z => P.Ψ z i) p i =
      (P.scale p * P.w.v (P.angle p)) * (P.w.unit i * P.w.unit i) +
        P.Θ p * (P.w.unit i * partialX P.χ p i) := by
    change fderiv ℝ _ p (axis i) = _
    rw [h.psi_dir]
    change P.w.unit i * (P.χ p * partialX P.Θ p i + P.Θ p * partialX P.χ p i) = _
    rw [h.theta_X]
    unfold scale
    ring
  unfold Z psiDiv
  simp_rw [hx]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,unit_sq,mul_one]
  rfl
theorem Smooth.psi_time (p : ST N) (i)
    (hA : deriv P.A p.2 = P.w.Q/P.ℓ * P.eta p - ‖P.w.q‖) :
    psiTime P.Ψ p i =
      P.w.unit i * ((P.scale p * P.w.Q - P.w.c * (P.scale p * P.w.v (P.angle p)))/P.ℓ +
        P.χ p * anti P.w.v (P.angle p) * (P.ℓ * deriv P.α p.2) +
        P.Θ p * partialT P.χ p) - P.χ p * P.w.q i := by
  have he : fderiv ℝ P.angle p (0,1) = -P.w.c / P.ℓ^2 := phase_T _ _ _
  unfold psiTime partialT
  rw [h.psi_dir,h.theta_dir,hA,he]
  simp only [mul_one]
  rw [← unit_mul P.w i]
  unfold scale
  field_simp [h.positive.ne']
  ring
end Packet
namespace Packet
variable {P : Packet N} (h : P.Smooth)
include h
lemma Smooth.scale_X (p : ST N) (i) :
    partialX P.scale p i = P.eta p * partialX P.χ p i := by
  have ht : fderiv ℝ P.eta p (axis i) = 0 := by
    unfold eta
    rw [diff_snd (axis i) p ((h.amp.differentiable (by simp) _).hasDerivAt)]
    simp [axis]
  change fderiv ℝ (fun z => P.χ z * P.eta z) p (axis i) = _
  rw [diff_mul _ (h.shape.differentiable (by simp) p)
    (h.eta_reg.differentiable (by simp) p),ht,mul_zero,zero_add]
  rfl
theorem Smooth.gradient_Z (p : ST N) (i) :
    partialX P.Z p i =
      P.w.unit i * (P.scale p * deriv P.w.v (P.angle p)) / P.ℓ +
      (P.eta p * partialX P.χ p i * P.w.v (P.angle p) +
        P.Θ p * partialX P.lateral p i +
        P.lateral p * (P.eta p * P.w.v (P.angle p) * P.w.unit i)) := by
  have hh := h.amp_reg.differentiable (by simp) p
  have hd := P.angle_reg.differentiable (by simp) p
  have hv := (h.wave.differentiable (by simp) (P.angle p))
  have hq : DifferentiableAt ℝ (fun z => P.w.v (P.angle z)) p := hv.comp p hd
  have ht := h.theta.differentiable (by simp) p
  have hl := h.lateral.differentiable (by simp) p
  rw [show P.Z = _ from funext h.div_formula]
  change fderiv ℝ _ p (axis i) = _
  rw [diff_add _ (hh.fun_mul hq) (ht.fun_mul hl),diff_mul _ hh hq,diff_mul _ ht hl,
    diff_comp _ hd hv.hasDerivAt]
  have hX : fderiv ℝ P.angle p (axis i) = P.w.unit i / P.ℓ := phase_X _ _ _ _
  have hy : fderiv ℝ P.scale p (axis i) = P.eta p * partialX P.χ p i := h.scale_X p i
  have hz : fderiv ℝ P.Θ p (axis i) = P.eta p * P.w.v (P.angle p) * P.w.unit i := h.theta_X p i
  rw [hX,hy,hz,show fderiv ℝ P.lateral p (axis i) = partialX P.lateral p i from rfl]
  ring
lemma Smooth.offset_X (p : ST N) (i) :
    partialX P.offset p i = 0 := by
  unfold partialX Packet.offset
  rw [diff_snd _ p ((h.offset.differentiable (by simp) _).hasDerivAt)]
  simp
lemma Smooth.baseD_X (p : ST N) (i) :
    partialX P.baseD p i = partialX P.d p i + P.offset p * partialX P.lateral p i := by
  have hl := h.lateral.differentiable (by simp) p
  have ho := h.offset_reg.differentiable (by simp) p
  have hd := h.d.differentiable (by simp) p
  have hx := h.offset_X p i
  unfold partialX at hx ⊢
  unfold Packet.baseD
  rw [diff_add _ hd (hl.fun_mul ho),diff_mul _ hl ho,hx,mul_zero,zero_add]
end Packet
open Packet
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse
namespace Packet
variable {P : Packet N} {z : ST N × ℝ}
def regular (P : Packet N) (z : ST N × ℝ) :=
  ValidWave (P.baseS z) (P.baseD z.1) P.w.c P.w.v ∧ P.scale z.1 ∈ Icc (0:ℝ) 1
lemma arg_deriv (P : Packet N) (x : ST N × ℝ) :
    P.X x = P.slow x + P.angle x.1 • phaseAxis := by
  simp [X,slow,phaseAxis,Prod.mk_add_mk,Prod.smul_mk]
lemma Smooth.split_X (h : P.Smooth) (z a : ST N × ℝ) :
    fderiv ℝ P.X z a = fderiv ℝ P.slow z a + fderiv ℝ P.angle z.1 a.1 • phaseAxis := by
  have h1 := (h.slow.differentiable (by simp) z).hasFDerivAt
  have h2 := ((P.angle_reg.differentiable (by simp) z.1).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ))).smul_const phaseAxis
  simp only [Function.comp_apply] at h2
  rw [funext (arg_deriv P),(h1.fun_add h2).fderiv,add_apply]
  rfl
def mot (P : Packet N) (z : ST N × ℝ) (i : Fin (N+1)) :=
  fderiv ℝ P.slow z (axis i,0)
def corr (P : Packet N) (z : ST N × ℝ) :=
  ∑ i, P.w.unit i * (fderiv ℝ (tau P.w.c P.w.v) (P.X z) (P.mot z i))
lemma Smooth.tau_X (h : P.Smooth) (hz : P.regular z) (a : ST N × ℝ) :
    fderiv ℝ P.τ₀ z a = fderiv ℝ (tau P.w.c P.w.v) (P.X z) (fderiv ℝ P.slow z a)
      + fderiv ℝ P.angle z.1 a.1 * P.U₀ z := by
  have ht : ContDiffAt ℝ ∞ (tau P.w.c P.w.v) (P.X z) := tau_reg hz.1 hz.2 _
  have hθ : fderiv ℝ (tau P.w.c P.w.v) (P.X z) phaseAxis = P.U₀ z :=
    tau_dir hz.1 hz.2 _
  have he := (ht.differentiableAt (by simp)).hasFDerivAt.comp z
    (h.X.differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (tau P.w.c P.w.v ∘ P.X) z a = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply,h.split_X z a,map_add,map_smul,hθ,smul_eq_mul]
theorem Smooth.Y_formula (h : P.Smooth) (hz : P.regular z) :
    P.Y z = P.γ * (P.U₀ z + P.ℓ * P.corr z) := by
  have h1 (i) : dbase (fun x => P.Φ x i) (axis i) z =
      P.γ * (P.U₀ z * (P.w.unit i * P.w.unit i) +
        P.ℓ * (P.w.unit i * (fderiv ℝ (tau P.w.c P.w.v) (P.X z) (P.mot z i)))) := by
    have h2 : fderiv ℝ P.angle z.1 (axis i) = P.w.unit i/P.ℓ := phase_X _ _ _ _
    unfold dbase Φ
    rw [diff_scale _ (h.phiBase.differentiable (by simp) z),h.tau_X hz]
    simp only [h2,mot]
    field_simp [h.positive.ne']
    ring
  unfold Y
  simp_rw [h1]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,unit_sq,
    mul_one]
  rfl
theorem Smooth.V_formula (h : P.Smooth) (hz : P.regular z) (i) :
    P.V z i = (P.γ*P.w.unit i) * (P.ℓ * fderiv ℝ (tau P.w.c P.w.v) (P.X z)
      (fderiv ℝ P.slow z ((0,1),0)) - P.w.c * P.U₀ z / P.ℓ) := by
  have he : fderiv ℝ P.angle z.1 (0,1) = -P.w.c / P.ℓ^2 := phase_T _ _ _
  unfold V shiftVector dbase Φ
  rw [diff_scale _ (h.phiBase.differentiable (by simp) z),h.tau_X hz]
  simp only [he]
  field_simp [h.positive.ne']
  ring
end Packet
open Packet
namespace Packet
variable {P : Packet N} {z : ST N × ℝ}
def mot2 (P : Packet N) (z a : ST N × ℝ) (i : Fin (N+1)) :=
  fderiv ℝ (fderiv ℝ P.slow) z a (axis i,0)
def termCorr (P : Packet N) (z a : ST N × ℝ) (i : Fin (N+1)) :=
  fderiv ℝ (tau P.w.c P.w.v) (P.X z) (P.mot2 z a i) +
  fderiv ℝ (fderiv ℝ (tau P.w.c P.w.v)) (P.X z) (fderiv ℝ P.X z a) (P.mot z i)
lemma Smooth.mot_diff (h : P.Smooth) (z : ST N × ℝ) (i) :
    DifferentiableAt ℝ (fun z => P.mot z i) z := by
  have hx : ContDiff ℝ ∞ (fderiv ℝ P.slow) := h.slow.fderiv_right (by simp)
  exact (hx.clm_apply (contDiff_const (c := (axis i,0)))).differentiable (by simp) z
lemma Smooth.mot_dir (h : P.Smooth) (z a : ST N × ℝ) (i) :
    fderiv ℝ (fun x => P.mot x i) z a = P.mot2 z a i := by
  have hx : ContDiff ℝ ∞ (fderiv ℝ P.slow) := h.slow.fderiv_right (by simp)
  unfold mot
  rw [fderiv_clm_apply (hx.differentiable (by simp) z) (differentiableAt_const _)]
  simp only [fderiv_const_apply,add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add]
  rfl
lemma Smooth.corr_diff (h : P.Smooth) (hz : P.regular z) :
    DifferentiableAt ℝ P.corr z := by
  have hf : ContDiffAt ℝ ∞ (tau P.w.c P.w.v) (P.X z) := tau_reg hz.1 hz.2 _
  have hf' : ContDiffAt ℝ ∞ (fderiv ℝ (tau P.w.c P.w.v)) (P.X z) := hf.fderiv_right (by simp)
  have hh := (hf'.differentiableAt (by simp)).comp z (h.X.differentiable (by simp) z)
  unfold corr
  exact DifferentiableAt.fun_sum (fun i _ => (hh.clm_apply (h.mot_diff z i)).const_mul _)
lemma Smooth.corr_dir (h : P.Smooth) (hz : P.regular z) (a : ST N × ℝ) :
    fderiv ℝ P.corr z a = ∑ i, P.w.unit i * P.termCorr z a i := by
  have hf : ContDiffAt ℝ ∞ (tau P.w.c P.w.v) (P.X z) := tau_reg hz.1 hz.2 _
  have hf' : ContDiffAt ℝ ∞ (fderiv ℝ (tau P.w.c P.w.v)) (P.X z) := hf.fderiv_right (by simp)
  have hX := h.X.differentiable (by simp) z
  have hh := (hf'.differentiableAt (by simp)).comp z hX
  let F := fderiv ℝ (tau P.w.c P.w.v) ∘ P.X
  let y (i : Fin (N+1)) (r : ST N × ℝ) := F r (P.mot r i)
  have hm (i) : DifferentiableAt ℝ (y i) z := hh.clm_apply (h.mot_diff z i)
  have hc : P.corr = fun x => ∑ i, P.w.unit i * y i x := rfl
  rw [hc,diff_sum a (fun i => (hm i).const_mul (P.w.unit i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [diff_scale a (hm i)]
  unfold y F
  rw [fderiv_clm_apply hh (h.mot_diff z i),add_apply,ContinuousLinearMap.comp_apply,
    h.mot_dir z a i,fderiv_comp z (hf'.differentiableAt (by simp)) hX]
  rfl
end Packet
namespace Packet
variable {P : Packet N} {z : ST N × ℝ}
lemma Smooth.regY (h : P.Smooth) : ContDiff ℝ 1 P.Y :=
  ContDiff.sum fun i _ => dbase_cont ((h.phi i).of_le (show (2:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) _
theorem Smooth.Y_dir (h : P.Smooth) (hz : ∀ᶠ y in 𝓝 z, P.regular y) (a : ST N × ℝ) :
    fderiv ℝ P.Y z a =
      P.γ * (fderiv ℝ (U P.w.c P.w.v) (P.X z) (fderiv ℝ P.X z a) +
        P.ℓ * ∑ i, P.w.unit i * P.termCorr z a i) := by
  have he : P.Y =ᶠ[𝓝 z] fun y => P.γ * (P.U₀ y + P.ℓ * P.corr y) :=
    hz.mono fun _ hy => h.Y_formula hy
  have hs := hz.self_of_nhds
  have ht : ContDiffAt ℝ ∞ (U P.w.c P.w.v) (P.X z) := U_reg hs.1 hs.2 _
  have hd := ht.differentiableAt (by simp)
  have hX := h.X.differentiable (by simp) z
  have hf : DifferentiableAt ℝ P.U₀ z := hd.comp z hX
  have hc := h.corr_diff hs
  rw [he.fderiv_eq,diff_scale a (hf.fun_add (hc.const_mul P.ℓ)),diff_add a hf (hc.const_mul P.ℓ),
    diff_scale a hc,h.corr_dir hs]
  change P.γ * (fderiv ℝ (U P.w.c P.w.v ∘ P.X) z a + _) = _
  rw [fderiv_comp z hd hX,ContinuousLinearMap.comp_apply]
def D₀ (P : Packet N) (z : ST N × ℝ) :=
  deriv (waveOsc (P.baseS z) (P.baseD z.1) P.w.c (P.scale z.1) P.w.v) (P.angle z.1)
theorem Smooth.Y_space (h : P.Smooth) (hz : ∀ᶠ y in 𝓝 z, P.regular y) (j) :
    kGrad P.Y j z = P.γ * (P.w.unit j / P.ℓ * P.D₀ z +
      (fderiv ℝ (U P.w.c P.w.v) (P.X z) (P.mot z j) +
        P.ℓ * ∑ i, P.w.unit i * P.termCorr z (axis j,0) i)) := by
  have hs := hz.self_of_nhds
  have he : fderiv ℝ (U P.w.c P.w.v) (P.X z) phaseAxis = P.D₀ z := U_dir hs.1 hs.2 _
  have hr : fderiv ℝ P.angle z.1 (axis j) = P.w.unit j / P.ℓ := phase_X _ _ _ _
  rw [kGrad_eq h.regY]
  change fderiv ℝ P.Y z (axis j,0) = _
  rw [h.Y_dir hz,h.split_X,map_add,map_smul,he,smul_eq_mul]
  simp only [hr,mot]
  ring
end Packet
open Packet
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse
namespace Packet
variable {P : Packet N} (h : P.Smooth)
include h
lemma Smooth.baseD_reg : ContDiff ℝ ∞ P.baseD :=
  h.d.add (h.lateral.mul h.offset_reg)
lemma Smooth.slow_dir (z a : ST N × ℝ) :
    fderiv ℝ P.slow z a =
      (fderiv ℝ P.s z.1 a.1 + deriv P.β z.2 * a.2,
        fderiv ℝ P.baseD z.1 a.1, fderiv ℝ P.scale z.1 a.1, 0) := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hs := (h.s.differentiable (by simp) z.1).hasFDerivAt.comp z hf
  have hd := (h.baseD_reg.differentiable (by simp) z.1).hasFDerivAt.comp z hf
  have hr := (h.amp_reg.differentiable (by simp) z.1).hasFDerivAt.comp z hf
  have hb := ((h.beta.differentiable (by simp) z.2).hasDerivAt).comp_hasFDerivAt z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have h0 := hasFDerivAt_const (0:ℝ) z (𝕜 := ℝ)
  have he : HasFDerivAt P.slow _ z := (hs.fun_add hb).prodMk (hd.prodMk (hr.prodMk h0))
  rw [he.fderiv]
  rfl
lemma Smooth.mot_eq (z : ST N × ℝ) (i) :
    P.mot z i = (partialX P.s z.1 i,partialX P.d z.1 i + P.offset z.1 *
      partialX P.lateral z.1 i,P.eta z.1 * partialX P.χ z.1 i,0) := by
  rw [mot,h.slow_dir,← h.baseD_X,← h.scale_X]
  simp only [mul_zero,add_zero]
  rfl
lemma Smooth.slow_k (z : ST N × ℝ) :
    fderiv ℝ P.X z (0,1) = deriv P.β z.2 • massAxis := by
  rw [h.split_X,h.slow_dir]
  simp [massAxis, Prod.smul_mk]
end Packet
namespace Packet
variable {P : Packet N} (h : P.Smooth)
include h
lemma Smooth.mot2_k (z : ST N × ℝ) (j) :
    P.mot2 z (0,1) j = 0 := by
  rw [← h.mot_dir]
  have hd := (h.mot_diff z j).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
  have hz : (fun y => P.mot (z.1,y) j) = (fun _ => P.mot z j) := by
    funext t
    rw [h.mot_eq,h.mot_eq]
  apply hd.unique
  change HasDerivAt (fun y => P.mot (z.1,y) j) 0 z.2
  rw [hz]
  exact hasDerivAt_const z.2 (P.mot z j)
omit h in
lemma partial_reg {f : Field N} (hf : ContDiff ℝ ∞ f) (j : Fin (N+1)) :
    ContDiff ℝ ∞ (fun p => partialX f p j) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := axis j))
end Packet
namespace Packet
variable {P : Packet N}
def second (f : Field N) (i j : Fin (N+1)) (p : ST N) :=
  partialX (fun t => partialX f t i) p j
def field1 (P : Packet N) (i : Fin (N+1)) (p : ST N) :=
  (partialX P.s p i,partialX P.d p i+P.offset p*partialX P.lateral p i,
    P.eta p*partialX P.χ p i,(0:ℝ))
theorem Smooth.second_X (h : P.Smooth) (z : ST N × ℝ) (j i) :
    P.mot2 z (axis j,0) i =
      (second P.s i j z.1,second P.d i j z.1 + P.offset z.1 * second P.lateral i j z.1,
        P.eta z.1 * second P.χ i j z.1,0) := by
  have hs := (partial_reg h.s i).differentiable (by simp) z.1
  have hd := (partial_reg h.d i).differentiable (by simp) z.1
  have hl := (partial_reg h.lateral i).differentiable (by simp) z.1
  have hx := (partial_reg h.shape i).differentiable (by simp) z.1
  have ho := h.offset_reg.differentiable (by simp) z.1
  have ha := h.eta_reg.differentiable (by simp) z.1
  have he : HasFDerivAt (P.field1 i) _ z.1 := hs.hasFDerivAt.prodMk
    ((hd.fun_add (ho.fun_mul hl)).hasFDerivAt.prodMk
      ((ha.fun_mul hx).hasFDerivAt.prodMk (hasFDerivAt_const (0:ℝ) z.1)))
  have hm : (fun x => P.mot x i) = P.field1 i ∘ Prod.fst :=
    funext fun t => h.mot_eq t i
  rw [← h.mot_dir,hm,(he.comp z (hasFDerivAt_fst (p := z))).fderiv]
  have ha' : fderiv ℝ P.eta z.1 (axis j) = 0 := by
    unfold eta
    rw [diff_snd _ z.1 ((h.amp.differentiable (by simp) _).hasDerivAt)]
    simp [axis]
  have ho' : fderiv ℝ P.offset z.1 (axis j) = 0 := h.offset_X z.1 j
  simp only [ContinuousLinearMap.comp_apply,show ContinuousLinearMap.fst ℝ (ST N) ℝ (axis j,0) = axis j from rfl,
    ContinuousLinearMap.prod_apply, zero_apply]
  rw [diff_add _ hd (ho.fun_mul hl),diff_mul _ ho hl,diff_mul _ ha hx,ha',ho',
    mul_zero,mul_zero,add_zero,add_zero]
  rfl
end Packet
open Packet
namespace Packet
variable {P : Packet N} (h : P.Smooth)
include h
lemma Smooth.slow_time (z : ST N × ℝ) :
    fderiv ℝ P.slow z ((0,1),0) =
      (partialT P.s z.1,partialT P.d z.1 +
        (P.lateral z.1 * deriv P.A z.1.2 + P.offset z.1 * partialT P.lateral z.1),
        P.χ z.1 * deriv P.α z.1.2 + P.eta z.1 * partialT P.χ z.1,0) := by
  have hl := h.lateral.differentiable (by simp) z.1
  have ho := h.offset_reg.differentiable (by simp) z.1
  have hx := h.shape.differentiable (by simp) z.1
  have ha := h.eta_reg.differentiable (by simp) z.1
  rw [h.slow_dir]
  simp only [mul_zero,add_zero]
  unfold Packet.baseD scale
  rw [diff_add _ (h.d.differentiable (by simp) z.1) (hl.fun_mul ho),diff_mul _ hl ho,
    diff_mul _ hx ha]
  unfold Packet.offset Packet.eta
  rw [diff_snd (0,1) z.1 ((h.offset.differentiable (by simp) _).hasDerivAt),
    diff_snd (0,1) z.1 ((h.amp.differentiable (by simp) _).hasDerivAt),
    mul_one,mul_one]
  rfl
end Packet
open Packet
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
section Bound
variable {J : Type*} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f g : J → E} {u v : J → ℝ}
def Bdd (f : J → E) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖f j‖ ≤ C
lemma bdd_of {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) : Bdd f :=
  ⟨max C 0,le_max_right _ _,fun i => (h i).trans (le_max_left _ _)⟩
lemma bdd_abs {C : ℝ} (h : ∀ i, |u i| ≤ C) : Bdd u :=
  bdd_of (C := C) fun i => (Real.norm_eq_abs _).le.trans (h i)
lemma bdd_const (x : E) : Bdd (fun _ : J => x) := bdd_of fun _ => le_rfl
namespace Bdd
lemma estimate (h : Bdd u) : ∃ C : ℝ, 0 < C ∧ ∀ j, |u j| ≤ C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C+1,by positivity,fun j => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (h j).trans (le_add_of_nonneg_right zero_le_one)
lemma congr (h : Bdd f) (he : ∀ j, f j = g j) : Bdd g := funext he ▸ h
lemma add (h : Bdd f) (k : Bdd g) : Bdd (fun j => f j + g j) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  exact ⟨C+D,by positivity,fun j => (norm_add_le _ _).trans (add_le_add (h j) (k j))⟩
lemma neg (h : Bdd f) : Bdd (fun j => -f j) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun j => (norm_neg _).le.trans (h j)⟩
lemma sub (h : Bdd f) (k : Bdd g) : Bdd (fun j => f j - g j) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg _ _).symm
lemma prod {p : J → F} (h : Bdd f) (k : Bdd p) : Bdd (fun j => (f j,p j)) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨max C D,by positivity,fun j => ?_⟩
  rw [Prod.norm_def]
  exact max_le_max (h j) (k j)
lemma mul (h : Bdd u) (k : Bdd v) : Bdd (fun j => u j * v j) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  exact ⟨C*D,by positivity,fun j =>
    (norm_mul_le _ _).trans (mul_le_mul (h j) (k j) (norm_nonneg _) hC)⟩
lemma smul [NormedSpace ℝ E] (h : Bdd u) (k : Bdd f) : Bdd (fun j => u j • f j) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  exact ⟨C*D,by positivity,fun j =>
    (norm_smul_le _ _).trans (mul_le_mul (h j) (k j) (norm_nonneg _) hC)⟩
lemma act [NormedSpace ℝ E] [NormedSpace ℝ F] {L : J → E →L[ℝ] F}
    (h : Bdd L) (k : Bdd f) : Bdd (fun j => L j (f j)) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  exact ⟨C*D,by positivity,fun j =>
    ((L j).le_opNorm _).trans (mul_le_mul (h j) (k j) (norm_nonneg _) hC)⟩
end Bdd
end Bound
section Bound
variable {J : Type*} {E : Type*} [NormedAddCommGroup E] {u v : J → ℝ}
  {I : Type*} [Fintype I] {f : I → J → E}
lemma Bdd.sum (h : ∀ i, Bdd (f i)) : Bdd (fun j => ∑ i, f i j) := by
  choose C hC h using h
  exact ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,
    fun j => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i j)⟩
lemma Bdd.divConst (h : Bdd u) (c : ℝ) : Bdd (fun j => u j / c) :=
  (h.mul (bdd_const c⁻¹)).congr fun _ => (div_eq_mul_inv _ _).symm
lemma Bdd.invBound {a : ℝ} (ha : 0 < a) (h : ∀ i, a ≤ u i) :
    Bdd (fun i => (u i)⁻¹) :=
  bdd_abs (C := a⁻¹) fun i => by
    rw [abs_inv,abs_of_pos (ha.trans_le (h i))]
    exact inv_anti₀ ha (h i)
lemma Bdd.divLower {a : ℝ} (h : Bdd u) (ha : 0 < a) (hv : ∀ i, a ≤ v i) :
    Bdd (fun j => u j / v j) :=
  (h.mul (Bdd.invBound ha hv)).congr fun _ => (div_eq_mul_inv _ _).symm
end Bound
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {J : Type} {P : J → Packet N} {z : J → ST N × ℝ}
structure Family (P : J → Packet N) (z : J → ST N × ℝ) : Prop where
  smooth : ∀ j, (P j).Smooth
  regular : ∀ j, ∀ᶠ x in 𝓝 (z j), (P j).regular x
  ℓ : Bdd fun j => (P j).ℓ
  beta : ∀ j, |deriv (P j).β (z j).2| ≤ 1
  offset : Bdd fun j => (P j).offset (z j).1
  eta : Bdd fun j => (P j).eta (z j).1
  gx : ∀ i, Bdd fun j => partialX (P j).χ (z j).1 i
  gl : ∀ i, Bdd fun j => partialX (P j).lateral (z j).1 i
  gs : ∀ i, Bdd fun j => partialX (P j).s (z j).1 i
  gd : ∀ i, Bdd fun j => partialX (P j).d (z j).1 i
  xx : ∀ i k, Bdd fun j => second (P j).χ i k (z j).1
  ll : ∀ i k, Bdd fun j => second (P j).lateral i k (z j).1
  ss : ∀ i k, Bdd fun j => (P j).ℓ * second (P j).s i k (z j).1
  dd : ∀ i k, Bdd fun j => (P j).ℓ * second (P j).d i k (z j).1
  τ1 : Bdd fun j => fderiv ℝ (tau (P j).w.c (P j).w.v) ((P j).X (z j))
  τ2 : Bdd fun j => fderiv ℝ (fderiv ℝ (tau (P j).w.c (P j).w.v)) ((P j).X (z j))
  U1 : Bdd fun j => fderiv ℝ (U (P j).w.c (P j).w.v) ((P j).X (z j))
lemma bdd_unit (P : J → Packet N) (i) :
    Bdd fun j => (P j).w.unit i := bdd_abs (C := 1) fun _ => unit_bound _ _
namespace Family
variable (h : Family P z)
include h
lemma mot (i) : Bdd fun j => (P j).mot (z j) i :=
  ((h.gs i).prod (((h.gd i).add (h.offset.mul (h.gl i))).prod
    ((h.eta.mul (h.gx i)).prod (bdd_const (0:ℝ))))).congr
    fun j => ((h.smooth j).mot_eq (z j) i).symm
lemma scaled_second (i k) :
    Bdd fun j => (P j).ℓ • (P j).mot2 (z j) (axis k,0) i := by
  refine ((h.ss i k).prod (((h.dd i k).add (h.ℓ.mul (h.offset.mul (h.ll i k)))).prod
    ((h.ℓ.mul (h.eta.mul (h.xx i k))).prod (bdd_const (0:ℝ))))).congr ?_
  intro j
  rw [(h.smooth j).second_X]
  simp only [Prod.smul_mk,smul_eq_mul,mul_add,mul_zero]
lemma scaled_X (i) :
    Bdd fun j => (P j).ℓ • fderiv ℝ (P j).X (z j) (axis i,0) := by
  refine ((h.ℓ.smul (h.mot i)).add ((bdd_unit P i).smul (bdd_const phaseAxis))).congr ?_
  intro j
  have hx : fderiv ℝ (P j).angle (z j).1 (axis i) = (P j).w.unit i / (P j).ℓ :=
    phase_X _ _ _ _
  rw [(h.smooth j).split_X,smul_add]
  simp only [hx,smul_smul,mul_div_cancel₀ _ (h.smooth j).positive.ne']
  rfl
lemma param :
    Bdd fun j => fderiv ℝ (P j).X (z j) (0,1) :=
  ((bdd_abs h.beta).smul (bdd_const massAxis)).congr fun j => ((h.smooth j).slow_k _).symm
lemma corr : Bdd fun j => (P j).corr (z j) :=
  Bdd.sum (f := fun i j => (P j).w.unit i * fderiv ℝ (tau (P j).w.c (P j).w.v)
      ((P j).X (z j)) ((P j).mot (z j) i))
    fun i => (bdd_unit P i).mul (h.τ1.act (h.mot i))
end Family
namespace Packet
def C1 (P : Packet N) (z : ST N × ℝ) :=
  ∑ i, P.w.unit i * P.termCorr z (0,1) i
def C2 (P : Packet N) (z : ST N × ℝ) (k) :=
  fderiv ℝ (U P.w.c P.w.v) (P.X z) (P.mot z k) +
    P.ℓ * ∑ i, P.w.unit i * P.termCorr z (axis k,0) i
end Packet
namespace Family
variable (h : Family P z)
include h
lemma param_corr (i) :
    Bdd fun j => (P j).termCorr (z j) (0,1) i := by
  refine ((h.τ2.act h.param).act (h.mot i)).congr ?_
  intro j
  rw [termCorr,(h.smooth j).mot2_k,map_zero,zero_add]
lemma spatial_corr (i k) :
    Bdd fun j => (P j).ℓ * (P j).termCorr (z j) (axis k,0) i := by
  refine ((h.τ1.act (h.scaled_second i k)).add
    ((h.τ2.act (h.scaled_X k)).act (h.mot i))).congr ?_
  intro j
  simp only [termCorr,map_smul,smul_apply,smul_eq_mul,mul_add]
lemma boundedC1 : Bdd fun j => (P j).C1 (z j) :=
  Bdd.sum (f := fun i j => (P j).w.unit i * (P j).termCorr (z j) (0,1) i)
    fun i => (bdd_unit P i).mul (h.param_corr i)
lemma boundedC2 (k) : Bdd fun j => (P j).C2 (z j) k := by
  refine ((h.U1.act (h.mot k)).add
    (Bdd.sum (f := fun i j => (P j).w.unit i * ((P j).ℓ * (P j).termCorr (z j) (axis k,0) i))
      fun i => (bdd_unit P i).mul (h.spatial_corr i k))).congr ?_
  intro j
  simp only [C2,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring
lemma U0 : Bdd fun j => (P j).U₀ (z j) := by
  refine (h.τ1.act (bdd_const phaseAxis)).congr ?_
  intro j
  have hs := (h.regular j).self_of_nhds
  exact tau_dir hs.1 hs.2 _
lemma D0 : Bdd fun j => (P j).D₀ (z j) := by
  refine (h.U1.act (bdd_const phaseAxis)).congr ?_
  intro j
  have hs := (h.regular j).self_of_nhds
  exact U_dir hs.1 hs.2 _
end Family
def tune (L t : ℝ) := 1 / (1 + 2*L*t)
lemma tune_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) : tune L t ∈ Icc (0:ℝ) 1 := by
  unfold tune
  exact ⟨by positivity,(div_le_one (by positivity)).2 (le_add_of_nonneg_right (by positivity))⟩
lemma tune_eq {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    tune L t - 1 = - 2*L*tune L t*t := by
  unfold tune
  field_simp
  ring
namespace Packet
variable {R : Packet N} {x : ST N × ℝ}
theorem Smooth.slope (hr : R.Smooth) (hx : ∀ᶠ y in 𝓝 x, R.regular y) {L : ℝ}
    (hL : 0 < L) (ht : R.γ = tune L R.ℓ)
    (hb : |deriv R.β x.2| ≤ 1) (hc : |R.C1 x| ≤ L) :
    |kSlope R.Y x| ≤ 1/2 := by
  have hs := hx.self_of_nhds
  have hd : |fderiv ℝ (U R.w.c R.w.v) (R.X x) massAxis| ≤ 1/2 := U_mass hs.1 hs.2 _
  have he := hr.positive
  rw [kSlope_eq hr.regY,hr.Y_dir hx,hr.slow_k,map_smul,smul_eq_mul,ht,
    abs_mul,abs_of_nonneg (tune_le hL he).1]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (tune_le hL he).1).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos he]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hb hd (abs_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_left hc he.le)) (tune_le hL he).1).trans ?_
  unfold tune
  field_simp
  linarith
end Packet
open Packet
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {J : Type} {P : J → Packet N} {z : J → ST N × ℝ}
variable {L : ℝ} {A : J → ℝ}
structure Tuned (P : J → Packet N) (z : J → ST N × ℝ) (L : ℝ) : Prop
    extends Family P z where
  pos : 0 < L
  tune_eq : ∀ j, (P j).γ = tune L (P j).ℓ
  slope : ∀ j, |(P j).C1 (z j)| ≤ L
namespace Tuned
variable (h : Tuned P z L)
include h
lemma gamma : Bdd (fun j => (P j).γ) := by
  refine bdd_abs (C := 1) ?_
  intro j
  rw [h.tune_eq]
  have h₀ := tune_le h.pos (h.smooth j).positive
  rw [abs_of_nonneg h₀.1]
  exact h₀.2
lemma small_gamma : Bdd (fun j => ((P j).γ - 1) / (P j).ℓ) := by
  refine ((bdd_const (-2*L)).mul h.gamma).congr ?_
  intro j
  rw [h.tune_eq,Cell.tune_eq h.pos (h.smooth j).positive,mul_div_cancel_right₀ _
    (h.smooth j).positive.ne']
lemma errY : Bdd (fun j => ((P j).Y (z j) - (P j).U₀ (z j)) / (P j).ℓ) := by
  refine ((h.small_gamma.mul h.U0).add (h.gamma.mul h.corr)).congr ?_
  intro j
  rw [(h.smooth j).Y_formula (h.regular j).self_of_nhds]
  field_simp [(h.smooth j).positive.ne']
  ring
lemma errGY (i) : Bdd (fun j => kGrad (P j).Y i (z j) -
    (P j).w.unit i * (P j).D₀ (z j) / (P j).ℓ) := by
  refine ((h.small_gamma.mul ((bdd_unit P i).mul h.D0)).add
    (h.gamma.mul (h.boundedC2 i))).congr ?_
  intro j
  rw [(h.smooth j).Y_space (h.regular j)]
  unfold C2
  ring
theorem slope_sum (j) :
    1/2 ≤ kSlope (P j).H (z j) ∧ kSlope (P j).H (z j) ≤ 3/2 := by
  have hy := (h.smooth j).slope (h.regular j) h.pos (h.tune_eq j) (h.beta j) (h.slope j)
  have ha := abs_le.mp hy
  have hd := (h.smooth j).regY.differentiable one_ne_zero (z j)
  have hH : ContDiff ℝ 1 (P j).H := contDiff_snd.add (h.smooth j).regY
  rw [kSlope_eq (h.smooth j).regY] at ha
  rw [kSlope_eq hH]
  unfold Packet.H
  rw [diff_add _ differentiableAt_snd hd,hasFDerivAt_snd.fderiv]
  change 1/2 ≤ 1 + _ ∧ 1 + _ ≤ 3/2
  constructor <;> linarith
end Tuned
open Tuned
structure Driven (P : J → Packet N) (z : J → ST N × ℝ) (L : ℝ) (A : J → ℝ) : Prop
    extends Tuned P z L where
  amp : ∀ j, 1 ≤ A j
  c : Bdd fun j => (P j).w.c
  χ : Bdd fun j => (P j).χ (z j).1
  lateral : Bdd fun j => (P j).lateral (z j).1
  χt : Bdd fun j => partialT (P j).χ (z j).1
  lt : Bdd fun j => partialT (P j).lateral (z j).1
  st : Bdd fun j => (P j).ℓ * partialT (P j).s (z j).1
  dt : Bdd fun j => (P j).ℓ * partialT (P j).d (z j).1
  atime : ∀ j, deriv (P j).A (z j).1.2 =
    (P j).w.Q/(P j).ℓ * (P j).eta (z j).1 - ‖(P j).w.q‖
  speed : Bdd fun j => (P j).ℓ * deriv (P j).α (z j).1.2 / A j
  Q : Bdd fun j => (P j).w.Q
  q : Bdd fun j => ‖(P j).w.q‖
  v : Bdd fun j => (P j).w.v ((P j).angle (z j).1)
  dv : Bdd fun j => deriv (P j).w.v ((P j).angle (z j).1)
  anti_v : Bdd fun j => anti (P j).w.v ((P j).angle (z j).1)
namespace Driven
variable (h : Driven P z L A)
include h
lemma posA (j) : 0 < A j := zero_lt_one.trans_le (h.amp j)
lemma scale : Bdd fun j => (P j).scale (z j).1 := h.χ.mul h.eta
lemma theta : Bdd fun j => (P j).Θ (z j).1 :=
  h.offset.add ((h.ℓ.mul h.eta).mul h.anti_v)
lemma dt_offset : Bdd fun j => (P j).ℓ * deriv (P j).A (z j).1.2 := by
  refine ((h.Q.mul h.eta).sub (h.ℓ.mul h.q)).congr ?_
  intro j
  rw [h.atime]
  field_simp [(h.smooth j).positive.ne']
lemma slow_time : Bdd fun j => ((P j).ℓ / A j) •
    fderiv ℝ (P j).slow (z j) ((0,1),0) := by
  have hd := h.dt.add ((h.lateral.mul h.dt_offset).add (h.ℓ.mul (h.offset.mul h.lt)))
  have hx := (h.χ.mul h.speed).add ((h.ℓ.mul (h.eta.mul h.χt)).divLower zero_lt_one h.amp)
  refine ((h.st.divLower zero_lt_one h.amp).prod
    ((hd.divLower zero_lt_one h.amp).prod (hx.prod (bdd_const (0:ℝ))))).congr ?_
  intro j
  rw [(h.smooth j).slow_time]
  simp only [Prod.smul_mk,smul_eq_mul,mul_zero,Prod.mk.injEq]
  refine ⟨by ring,by ring,by ring,trivial⟩
end Driven
namespace Packet
def diff0 (P : Packet N) (p : ST N) := P.scale p * P.w.v (P.angle p)
def diff1 (P : Packet N) (p : ST N) := P.scale p * deriv P.w.v (P.angle p)
def push (P : Packet N) (p : ST N) := P.scale p * P.w.Q - P.w.c * P.diff0 p
end Packet
namespace Driven
variable (h : Driven P z L A)
include h
lemma diff0 : Bdd fun j => (P j).diff0 (z j).1 := h.scale.mul h.v
lemma diff1 : Bdd fun j => (P j).diff1 (z j).1 := h.scale.mul h.dv
lemma errV (i) : Bdd fun j => ((P j).V (z j) i +
    (P j).w.unit i * (P j).w.c * (P j).U₀ (z j) / (P j).ℓ) / A j := by
  have hb := (h.gamma.mul (bdd_unit P i)).mul (h.τ1.act h.slow_time)
  have hc := (((h.small_gamma.mul (bdd_unit P i)).mul h.c).mul h.U0).divLower zero_lt_one h.amp
  refine (hb.sub hc).congr ?_
  intro j
  rw [(h.smooth j).V_formula (h.regular j).self_of_nhds,map_smul,smul_eq_mul]
  ring
lemma errZ : Bdd fun j => ((P j).Z (z j).1 -
    ((P j).lateral (z j).1 * (P j).offset (z j).1 + (P j).diff0 (z j).1)) / (P j).ℓ := by
  refine ((h.lateral.mul h.eta).mul h.anti_v).congr ?_
  intro j
  rw [(h.smooth j).div_formula]
  unfold Packet.diff0 Θ
  field_simp [(h.smooth j).positive.ne']
  ring
lemma errGZ (i) : Bdd fun j => partialX (P j).Z (z j).1 i -
    (P j).w.unit i * (P j).diff1 (z j).1 / (P j).ℓ := by
  have hb := ((h.eta.mul (h.gx i)).mul h.v).add (h.theta.mul (h.gl i))
  exact (hb.add (h.lateral.mul ((h.eta.mul h.v).mul (bdd_unit P i)))).congr fun j => by
    rw [(h.smooth j).gradient_Z]
    unfold Packet.diff1
    ring
lemma errPsi (i) : Bdd fun j => (psiTime (P j).Ψ (z j).1 i +
    (P j).χ (z j).1 * (P j).w.q i - (P j).w.unit i * (P j).push (z j).1 / (P j).ℓ) / A j := by
  have hb := ((h.χ.mul h.anti_v).mul h.speed).add
    ((h.theta.mul h.χt).divLower zero_lt_one h.amp)
  refine ((bdd_unit P i).mul hb).congr ?_
  intro j
  rw [(h.smooth j).psi_time _ i (h.atime j)]
  unfold push Packet.diff0
  ring
end Driven
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {J : Type} {P : J → Packet N} {z : J → ST N × ℝ}
def fS (s d g b : ℝ) := (1 + s/2) * g - d * b / 2
def fD (s d g b : ℝ) := (1 - s/2) * b + d * g / 2
namespace Packet
variable (R : Packet N) (x : ST N × ℝ) (s d g b : ℝ) (i : Fin (N+1))
def cellS := R.baseS x + R.U₀ x
def cellD := R.baseD x.1 + R.diff0 x.1
def finalS := s + R.H x
def finalD := d + R.Z x.1
def cellQ := R.push x.1 - fD (R.cellS x) (R.cellD x) (R.D₀ x) (R.diff1 x.1)
def gradS := g + kGrad R.Y i x
def gradD := b + partialX R.Z x.1 i
def driftS := R.V x i - (fS (R.finalS x s) (R.finalD x d)
  (R.gradS x g i) (R.gradD x b i) - fS s d g b)
def driftD := psiTime R.Ψ x.1 i + R.χ x.1 * R.w.q i -
  (fD (R.finalS x s) (R.finalD x d) (R.gradS x g i) (R.gradD x b i) - fD s d g b) -
    R.w.unit i * R.cellQ x / R.ℓ
lemma cell_ode (hx : R.regular x) :
    fS (R.cellS x) (R.cellD x) (R.D₀ x) (R.diff1 x.1) = -R.w.c * R.U₀ x := by
  have he := (hx.1.profile (R.scale x.1) hx.2).ode (R.angle x.1)
  rw [totalD_deriv hx.1.smooth] at he
  exact he
end Packet
lemma fS_id (s d S D g b a c e t : ℝ) :
    fS s d g b - e * fS S D a c / t =
      fS s d (g - e*a/t) (b - e*c/t) +
        e * (((s-S)/t * a - (d-D)/t * c)/2) := by
  unfold fS
  ring
lemma fD_id (s d S D g b a c e t : ℝ) :
    fD s d g b - e * fD S D a c / t =
      fD s d (g - e*a/t) (b - e*c/t) +
        e * (((d-D)/t * a - (s-S)/t * c)/2) := by
  unfold fD
  ring
variable {L : ℝ} {A s d : J → ℝ} {g b : J → Fin (N+1) → ℝ}
lemma Bdd.fsum {s d g b : J → ℝ} (hs : Bdd s) (hd : Bdd d) (hg : Bdd g) (hb : Bdd b) :
    Bdd fun j => fS (s j) (d j) (g j) (b j) :=
  (((bdd_const 1).add (hs.divConst 2)).mul hg).sub ((hd.mul hb).divConst 2)
lemma Bdd.fdiff {s d g b : J → ℝ} (hs : Bdd s) (hd : Bdd d) (hg : Bdd g) (hb : Bdd b) :
    Bdd fun j => fD (s j) (d j) (g j) (b j) :=
  (((bdd_const 1).sub (hs.divConst 2)).mul hb).add ((hd.mul hg).divConst 2)
structure InteriorFamily (P : J → Packet N) (z : J → ST N × ℝ) (L : ℝ)
    (A s d : J → ℝ) (g b : J → Fin (N+1) → ℝ) : Prop extends Driven P z L A where
  beta_eq : ∀ j, (P j).β (z j).2 = (z j).2
  level : Bdd fun j => (z j).2
  s0 : Bdd s
  d0 : Bdd d
  g0 : ∀ i, Bdd fun j => g j i
  b0 : ∀ i, Bdd fun j => b j i
  es : Bdd fun j => (s j - (P j).s (z j).1) / (P j).ℓ
  ed : Bdd fun j => (d j - (P j).d (z j).1) / (P j).ℓ
namespace InteriorFamily
variable (h : InteriorFamily P z L A s d g b)
include h
lemma errorS : Bdd fun j =>
    ((P j).finalS (z j) (s j) - (P j).cellS (z j)) / (P j).ℓ := by
  refine (h.es.add h.errY).congr ?_
  intro j
  unfold finalS cellS H baseS
  rw [h.beta_eq]
  ring
lemma errorD : Bdd fun j =>
    ((P j).finalD (z j) (d j) - (P j).cellD (z j)) / (P j).ℓ := by
  refine (h.ed.add h.errZ).congr ?_
  intro j
  unfold finalD cellD baseD
  ring
lemma newS : Bdd fun j => (P j).finalS (z j) (s j) := by
  refine ((h.s0.add h.level).add (h.gamma.mul (h.U0.add (h.ℓ.mul h.corr)))).congr ?_
  intro j
  unfold finalS H
  rw [(h.smooth j).Y_formula (h.regular j).self_of_nhds]
  ring
lemma newD : Bdd fun j => (P j).finalD (z j) (d j) := by
  refine (h.d0.add (h.diff0.add (h.theta.mul h.lateral))).congr ?_
  intro j
  unfold finalD Packet.diff0
  rw [(h.smooth j).div_formula]
lemma grS (i) : Bdd fun j => (P j).gradS (z j) (g j i) i -
    (P j).w.unit i * (P j).D₀ (z j) / (P j).ℓ :=
  ((h.g0 i).add (h.errGY i)).congr fun _ => (add_sub_assoc _ _ _).symm
lemma grD (i) : Bdd fun j => (P j).gradD (z j) (b j i) i -
    (P j).w.unit i * (P j).diff1 (z j).1 / (P j).ℓ :=
  ((h.b0 i).add (h.errGZ i)).congr fun _ => (add_sub_assoc _ _ _).symm
end InteriorFamily
namespace InteriorFamily
variable (h : InteriorFamily P z L A s d g b)
include h
lemma linearS (i) : Bdd fun j =>
    fS ((P j).finalS (z j) (s j)) ((P j).finalD (z j) (d j))
        ((P j).gradS (z j) (g j i) i) ((P j).gradD (z j) (b j i) i) -
      (P j).w.unit i * fS ((P j).cellS (z j)) ((P j).cellD (z j))
        ((P j).D₀ (z j)) ((P j).diff1 (z j).1) / (P j).ℓ := by
  have h1 := h.newS.fsum h.newD (h.grS i) (h.grD i)
  have h2 := (h.errorS.mul h.D0).sub (h.errorD.mul h.diff1)
  exact (h1.add ((bdd_unit P i).mul (h2.divConst 2))).congr
    fun j => (fS_id _ _ _ _ _ _ _ _ _ _).symm
lemma linearD (i) : Bdd fun j =>
    fD ((P j).finalS (z j) (s j)) ((P j).finalD (z j) (d j))
        ((P j).gradS (z j) (g j i) i) ((P j).gradD (z j) (b j i) i) -
      (P j).w.unit i * fD ((P j).cellS (z j)) ((P j).cellD (z j))
        ((P j).D₀ (z j)) ((P j).diff1 (z j).1) / (P j).ℓ := by
  have h1 := h.newS.fdiff h.newD (h.grS i) (h.grD i)
  have h2 := (h.errorD.mul h.D0).sub (h.errorS.mul h.diff1)
  exact (h1.add ((bdd_unit P i).mul (h2.divConst 2))).congr
    fun j => (fD_id _ _ _ _ _ _ _ _ _ _).symm
theorem enterS (i) : Bdd fun j =>
    (P j).driftS (z j) (s j) (d j) (g j i) (b j i) i / A j := by
  have h1 := (h.linearS i).sub (h.s0.fsum h.d0 (h.g0 i) (h.b0 i))
  refine ((h.errV i).sub (h1.divLower zero_lt_one h.amp)).congr ?_
  intro j
  rw [cell_ode _ _ (h.regular j).self_of_nhds]
  unfold driftS
  ring
theorem enterD (i) : Bdd fun j =>
    (P j).driftD (z j) (s j) (d j) (g j i) (b j i) i / A j := by
  have h1 := (h.linearD i).sub (h.s0.fdiff h.d0 (h.g0 i) (h.b0 i))
  refine ((h.errPsi i).sub (h1.divLower zero_lt_one h.amp)).congr ?_
  intro j
  unfold driftD cellQ
  ring
end InteriorFamily
open InteriorFamily
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet Function
variable {D : Set (ℝ × ℝ)} {w : Pulse N} {s d r : ℝ}
def bill (w : Pulse N) (x : WaveArgs) : ℝ × ℝ × ℝ :=
  (U w.c w.v x, fderiv ℝ (U w.c w.v) x phaseAxis,
    x.2.2.1 * w.Q - w.c * (Df w.v x - x.2.1) -
      fD (x.1 + U w.c w.v x) (Df w.v x) (fderiv ℝ (U w.c w.v) x phaseAxis)
        (fderiv ℝ (Df w.v) x phaseAxis))
lemma Df_dir {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (s d r t : ℝ) :
    fderiv ℝ (Df v) (s,d,r,t) phaseAxis = r * deriv v t := by
  have hp := ((hasDerivAt_const t s).prodMk ((hasDerivAt_const t d).prodMk
    ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))))
  have he : deriv (totalD d r v) t = fderiv ℝ (Df v) (s,d,r,t) phaseAxis :=
    (((Df_reg hv).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp).deriv
  rw [← he,totalD_deriv hv]
lemma bill_reg {x : WaveArgs} (hv : ValidWave x.1 x.2.1 w.c w.v)
    (hr : x.2.2.1 ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (bill w) x := by
  have hu : ContDiffAt ℝ ∞ (U w.c w.v) x := U_reg hv hr _
  have hd : ContDiffAt ℝ ∞ (Df w.v) x := (Df_reg hv.smooth).contDiffAt
  have hu' : ContDiffAt ℝ ∞ (fderiv ℝ (U w.c w.v)) x := hu.fderiv_right (by simp)
  have hd' : ContDiffAt ℝ ∞ (fderiv ℝ (Df w.v)) x := hd.fderiv_right (by simp)
  unfold bill fD
  fun_prop
lemma bill_per (w : Pulse N) (hv : Periodic w.v phasePeriod) :
    Repeats (bill w) := by
  intro x
  have he := U_repeats w.c w.v
  have hd := Df_repeats hv
  unfold bill
  rw [he x,hd x,he.differential x,hd.differential x]
  simp [phaseAdd,phaseAxis]
lemma bill_value (h : ValidWave s d w.c w.v) (hr : r ∈ Icc (0:ℝ) 1) (t) :
    bill w (s,d,r,t) = (w.oscS s d r t,w.oscGS s d r t,w.oscQ s d r t) := by
  rw [bill,U_dir h hr,Df_dir h.smooth]
  have h1 : w.oscS s d r t = U w.c w.v (s,d,r,t) := by
    unfold Pulse.oscS U
    dsimp
    split_ifs with hh
    · rw [hh,h.zero_cutoff]
    · rfl
  have h2 : w.oscGS s d r t = deriv (waveOsc s d w.c r w.v) t := by
    unfold Pulse.oscGS
    split_ifs with hh
    · rw [hh,h.zero_cutoff]
      simp
    · rfl
  rw [Pulse.oscQ,h1,h2]
  unfold response Df totalD Pulse.oscD Pulse.oscGD fD
  dsimp only
  congr 2
  ring
lemma bill_packet {P : Packet N} {z : ST N × ℝ} (hz : P.regular z) :
    bill P.w (P.X z) = (P.U₀ z,P.D₀ z,P.cellQ z) := by
  rw [bill]
  have he : fderiv ℝ (U P.w.c P.w.v) (P.X z) phaseAxis = P.D₀ z :=
    U_dir hz.1 hz.2 _
  have hd : fderiv ℝ (Df P.w.v) (P.X z) phaseAxis = P.diff1 z.1 :=
    Df_dir hz.1.smooth _ _ _ _
  rw [he,hd]
  unfold cellQ cellS cellD push U₀ Packet.X Df totalD Packet.diff0
  dsimp only
  rw [add_sub_cancel_left]
lemma bill_Lip (h : Safe D w.c w.v) (hw : Periodic w.v phasePeriod) :
    ∃ C : ℝ, 0 < C ∧ ∀ s d s' d' r t δ : ℝ, 0 ≤ δ →
      (∀ a b, |a-s| ≤ δ → |b-d| ≤ δ → (a,b) ∈ D) →
      r ∈ Icc (0:ℝ) 1 → |s'-s| ≤ δ → |d'-d| ≤ δ →
      ‖bill w (s',d',r,t) - bill w (s,d,r,t)‖ ≤ C * max |s'-s| |d'-d| := by
  have hc : ContinuousOn (fderiv ℝ (bill w)) (block D) :=
    fun x hx => ((bill_reg (h.good _ hx.1) hx.2.1).continuousAt_fderiv
      (by simp)).continuousWithinAt
  obtain ⟨K,hK⟩ := (bill_per w hw).differential.bound h.comp hc
  refine ⟨max K 1,by positivity,?_⟩
  intro s d s' d' r t δ hδ hd hr hs' hd'
  let A := closedBall s δ ×ˢ (closedBall d δ ×ˢ ((Icc (0:ℝ) 1) ×ˢ (univ : Set ℝ)))
  have ha : Convex ℝ A := (convex_closedBall s δ).prod
    ((convex_closedBall d δ).prod ((convex_Icc _ _).prod (convex_univ)))
  have hb (x : WaveArgs) (hx : x ∈ A) : (x.1,x.2.1) ∈ D :=
    hd _ _ (by simpa only [mem_closedBall,Real.dist_eq] using hx.1)
      (by simpa only [mem_closedBall,Real.dist_eq] using hx.2.1)
  have h0 : (s,d,r,t) ∈ A :=
    ⟨mem_closedBall_self hδ,mem_closedBall_self hδ,hr,mem_univ _⟩
  have h1 : (s',d',r,t) ∈ A :=
    ⟨by simpa only [mem_closedBall,Real.dist_eq] using hs',
     by simpa only [mem_closedBall,Real.dist_eq] using hd',hr,mem_univ _⟩
  have he := ha.norm_image_sub_le_of_norm_fderiv_le (f := bill w)
    (fun x hx => (bill_reg (h.good _ (hb x hx)) hx.2.2.1).differentiableAt (by simp))
    (fun x hx => (hK x (hb x hx) hx.2.2.1).trans (le_max_left K 1)) h0 h1
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_self,Real.norm_eq_abs,max_eq_left (abs_nonneg (d'-d))] using he
lemma bill_dist {x y : ℝ × ℝ × ℝ} {C : ℝ} (h : ‖x-y‖ ≤ C) :
    |x.1-y.1| ≤ C ∧ |x.2.1-y.2.1| ≤ C ∧ |x.2.2-y.2.2| ≤ C := by
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff] using h
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {p : Profile N} {η : ℝ} {I : Type} [Fintype I]
def peak {m : I → ℝ} (σ : Schedule m) :=
  1 + ∑ i, Schedule.rampBound σ.B * σ.n / m i
structure OnSite (P : Layout Ω p η I) (i : I) (K ρ C δ : ℝ) (σ : Schedule P.m)
    (R : Packet N) : Prop where
  shape : R.χ = (P.χ i).f
  smooth : R.Smooth
  slope : ∀ y ∈ tsupport R.χ, ∀ k : ℝ,
    1/2 ≤ kSlope R.H (y,k) ∧ kSlope R.H (y,k) ≤ 3/2
  silent : ∀ y ∈ tsupport R.χ, y.2 ∉ σ.live →
    |R.Z y| ≤ C * (σ.n:ℝ)⁻¹ ∧ R.H (y,0) = 0
  values : ∀ y ∈ tsupport R.χ, ∀ k : ℝ, |k| ≤ ρ →
    let s := p.s y + R.H (y,k)
    let d := p.d y + R.Z y
    let e := |k| + (σ.n:ℝ)⁻¹
    |d| + δ ≤ s ∧ s ≤ K ∧
    |s - (p.s y + P.termS σ i y)| ≤ C * e ∧ |d - (p.d y + P.termD σ i y)| ≤ C * e
  gradients : ∀ y, y ∈ tsupport R.χ → ∀ k : ℝ, |k| ≤ ρ → ∀ j,
    let s := p.s y + R.H (y,k)
    let d := p.d y + R.Z y
    let gs := p.gs y j + kGrad R.H j (y,k)
    let gd := p.gd y j + partialX R.Z y j
    let q := p.q y j + psiTime R.Ψ y j + diffFlux p.s p.d p.gs p.gd y j -
      ((1-s/2)*gd + d*gs/2)
    let e := |k| + (σ.n:ℝ)⁻¹
    let B := C * (e + {y : ST N | y.2 ∈ σ.live}.indicator (fun _ => peak σ + e / σ.ℓ) y)
    |gs - (p.gs y j + P.termGS σ i y j)| ≤ B ∧ |gd - (p.gd y j + P.termGD σ i y j)| ≤ B ∧
    |q - (p.q y j + P.termQ σ i y j)| ≤ B ∧
    |R.V (y,k) j - (((1+s/2)*gs - d*gd/2) - sumFlux p.s p.d p.gs p.gd y j)| ≤
      C * (|k| * |p.gs y j| + (σ.n:ℝ)⁻¹ + {y : ST N | y.2 ∈ σ.live}.indicator (fun _ => peak σ) y)
def SiteTrials (P : Layout Ω p η I) : Prop :=
  ∀ i : I, ∃ K ρ C δ : ℝ, 0 < K ∧ 0 < ρ ∧ 0 < C ∧ 0 < δ ∧
    ∀ᶠ σ in refinePulse P.m, ∃ R, OnSite P i K ρ C δ σ R
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {J : Type} {P : J → Packet N} {z : J → ST N × ℝ}
def AtRate (f e : J → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ j, |f j| ≤ C * e j
variable {f F u v : J → ℝ}
lemma rate_of (h : ∀ j, |f j| ≤ u j) : AtRate f u :=
  ⟨1,zero_lt_one,fun j => by rw [one_mul];exact h j⟩
lemma rate_div (hu : ∀ j, 0 < u j) (h : Bdd fun j => f j / u j) :
    AtRate f u := by
  obtain ⟨C,hC,h⟩ := h.estimate
  refine ⟨C,hC,fun j => ?_⟩
  have he := h j
  rwa [abs_div,abs_of_pos (hu j),div_le_iff₀ (hu j)] at he
namespace AtRate
lemma nonneg (h : AtRate f u) (j) : 0 ≤ u j := by
  obtain ⟨C,hC,h⟩ := h
  exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h j)) hC
lemma congr (h : AtRate f u) (he : ∀ j, f j = F j) : AtRate F u := funext he ▸ h
lemma weaken (h : AtRate f u) (h' : ∀ j, u j ≤ v j) : AtRate f v := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun j => (h j).trans (mul_le_mul_of_nonneg_left (h' j) hC.le)⟩
lemma add (h : AtRate f u) (k : AtRate F u) : AtRate (fun j => f j + F j) u := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C+D,by positivity,fun j => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h j) (k j))
lemma neg (h : AtRate f u) : AtRate (fun j => -f j) u := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun j => (abs_neg _).le.trans (h j)⟩
lemma sub (h : AtRate f u) (k : AtRate F u) : AtRate (fun j => f j - F j) u :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg _ _).symm
lemma bmul (h : AtRate f u) (k : Bdd F) : AtRate (fun j => F j * f j) u := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k.estimate
  refine ⟨D*C,by positivity,fun j => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (k j) (h j) (abs_nonneg _) hD.le
lemma div (h : AtRate f u) (v : J → ℝ) (hv : ∀ j, 0 < v j) :
    AtRate (fun j => f j / v j) (fun j => u j / v j) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun j => ?_⟩
  rw [abs_div,abs_of_pos (hv j),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h j) (hv j).le
lemma restr {v : J → Prop} (h : AtRate f u) :
    AtRate (fun j : Subtype v => f j) (fun j => u j) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun j => h j⟩
end AtRate
lemma Bdd.rate (h : Bdd f) (hv : ∀ j, 1 ≤ v j) : AtRate f v := by
  obtain ⟨C,hC,h⟩ := h.estimate
  exact ⟨C,hC,fun j => (h j).trans (le_mul_of_one_le_right hC.le (hv j))⟩
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {J : Type} {P : J → Packet N} {z : J → ST N × ℝ}
variable {L : ℝ} {A s d ν : J → ℝ} {g b : J → Fin (N+1) → ℝ}
namespace Packet
variable (R : Packet N) (x : ST N × ℝ) (s d : ℝ)
def targetS := R.w.oscS s d (R.scale x.1) (R.angle x.1)
def targetG := R.w.oscGS s d (R.scale x.1) (R.angle x.1)
def targetQ := R.w.oscQ s d (R.scale x.1) (R.angle x.1)
def billing := bill R.w (s,d,R.scale x.1,R.angle x.1)
def devS := R.finalS x s - (s + R.targetS x s d)
def devD (R : Packet N) (x : ST N × ℝ) (d : ℝ) :=
  R.finalD x d - (d + R.diff0 x.1)
def devGS (i) := kGrad R.Y i x - R.w.unit i * R.targetG x s d / R.ℓ
def devGD (R : Packet N) (x : ST N × ℝ) (i) :=
  partialX R.Z x.1 i - R.w.unit i * R.diff1 x.1 / R.ℓ
def devQ (g b : ℝ) (i) := psiTime R.Ψ x.1 i + R.χ x.1 * R.w.q i -
  (fD (R.finalS x s) (R.finalD x d) (R.gradS x g i) (R.gradD x b i) - fD s d g b) -
    R.w.unit i * R.targetQ x s d / R.ℓ
end Packet
def allowance (z : J → ST N × ℝ) (ν : J → ℝ) (j : J) := |(z j).2| + ν j
def rate (P : J → Packet N) (z : J → ST N × ℝ) (ν A : J → ℝ) (j : J) :=
  A j + allowance z ν j / (P j).ℓ
structure Priced (P : J → Packet N) (z : J → ST N × ℝ) (L : ℝ)
    (A s d : J → ℝ) (g b : J → Fin (N+1) → ℝ) (ν : J → ℝ) : Prop
    extends InteriorFamily P z L A s d g b where
  micro : ∀ j, (P j).ℓ ≤ ν j
  drift : AtRate (fun j => (P j).offset (z j).1) ν
  orig : ∀ j, ValidWave (s j) (d j) (P j).w.c (P j).w.v
  close : ∃ C : ℝ, 0 < C ∧ ∀ j,
    ‖bill (P j).w ((P j).X (z j)) - (P j).billing (z j) (s j) (d j)‖ ≤
      C * max |(P j).baseS (z j)-s j| |(P j).baseD (z j).1-d j|
namespace Priced
variable (h : Priced P z L A s d g b ν)
include h
lemma posℓ (j) : 0 < (P j).ℓ := (h.smooth j).positive
lemma posν (j) : 0 < ν j := (h.posℓ j).trans_le (h.micro j)
omit h in
lemma leE (z : J → ST N × ℝ) (ν : J → ℝ) (j) : ν j ≤ allowance z ν j := le_add_of_nonneg_left (abs_nonneg _)
lemma positive (j) : 0 < allowance z ν j := (h.posν j).trans_le (leE z ν j)
lemma ell_le (j) : (P j).ℓ ≤ allowance z ν j := (h.micro j).trans (leE z ν j)
lemma E_level : AtRate (fun j => (z j).2) (allowance z ν) :=
  rate_of fun j => le_add_of_nonneg_right (h.posν j).le
lemma baseS : AtRate (fun j => (P j).baseS (z j) - s j) (allowance z ν) := by
  have he := (rate_div h.posℓ h.es).weaken h.ell_le
  refine (h.E_level.sub he).congr ?_
  intro j
  unfold Packet.baseS
  rw [h.beta_eq]
  ring
lemma baseD : AtRate (fun j => (P j).baseD (z j).1 - d j) (allowance z ν) := by
  have he := (rate_div h.posℓ h.ed).weaken h.ell_le
  refine (((h.drift.weaken (leE z ν)).bmul h.lateral).sub he).congr ?_
  intro j
  unfold Packet.baseD
  ring
end Priced
namespace Priced
variable (h : Priced P z L A s d g b ν)
include h
lemma bills :
    (AtRate (fun j => (P j).U₀ (z j) - (P j).targetS (z j) (s j) (d j)) (allowance z ν)) ∧
    (AtRate (fun j => (P j).D₀ (z j) - (P j).targetG (z j) (s j) (d j)) (allowance z ν)) ∧
    (AtRate (fun j => (P j).cellQ (z j) - (P j).targetQ (z j) (s j) (d j)) (allowance z ν)) := by
  obtain ⟨C,hC,hD⟩ := h.close
  obtain ⟨S,hS,hs⟩ := h.baseS
  obtain ⟨D,hd,hb⟩ := h.baseD
  let K := C * max S D
  have hv : 0 < K := by unfold K; positivity
  have he (j : J) :
      |(P j).U₀ (z j) - (P j).targetS (z j) (s j) (d j)| ≤ K*allowance z ν j ∧
      |(P j).D₀ (z j) - (P j).targetG (z j) (s j) (d j)| ≤ K*allowance z ν j ∧
      |(P j).cellQ (z j) - (P j).targetQ (z j) (s j) (d j)| ≤ K*allowance z ν j := by
    have hr := (h.regular j).self_of_nhds
    have hx := hD j
    have hl : max |(P j).baseS (z j)-s j| |(P j).baseD (z j).1-d j| ≤
        max S D * allowance z ν j :=
      max_le ((hs j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.positive j).le))
        ((hb j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.positive j).le))
    have he := hx.trans (mul_le_mul_of_nonneg_left hl hC.le)
    unfold billing at he
    rw [bill_packet hr,bill_value (h.orig j) hr.2,← mul_assoc] at he
    exact bill_dist he
  exact ⟨⟨K,hv,fun j => (he j).1⟩,⟨K,hv,fun j => (he j).2.1⟩,⟨K,hv,fun j => (he j).2.2⟩⟩
lemma valueS : AtRate (fun j => (P j).devS (z j) (s j) (d j)) (allowance z ν) := by
  have he := (rate_div h.posℓ h.errY).weaken h.ell_le
  refine ((h.E_level.add he).add h.bills.1).congr ?_
  intro j
  unfold devS finalS H
  ring
lemma valueD : AtRate (fun j => (P j).devD (z j) (d j)) (allowance z ν) := by
  have he := (rate_div h.posℓ h.errZ).weaken h.ell_le
  refine (he.add ((h.drift.weaken (leE z ν)).bmul h.lateral)).congr ?_
  intro j
  unfold devD finalD
  ring
end Priced
namespace Priced
variable (h : Priced P z L A s d g b ν)
include h
lemma amp_le (j) : A j ≤ rate P z ν A j :=
  le_add_of_nonneg_right (div_pos (h.positive j) (h.posℓ j)).le
lemma unit_le (j) : 1 ≤ rate P z ν A j := (h.amp j).trans (h.amp_le j)
lemma rate_le (j) : allowance z ν j / (P j).ℓ ≤ rate P z ν A j :=
  le_add_of_nonneg_left (h.posA j).le
lemma derivS (i) :
    AtRate (fun j => (P j).devGS (z j) (s j) (d j) i) (rate P z ν A) := by
  have hr := (h.errGY i).rate h.unit_le
  have hk := (h.bills.2.1.bmul (bdd_unit P i)).div _ h.posℓ
  refine (hr.add (hk.weaken h.rate_le)).congr ?_
  intro j
  unfold devGS
  ring
lemma derivD (i) :
    AtRate (fun j => (P j).devGD (z j) i) (rate P z ν A) :=
  (h.errGZ i).rate h.unit_le
lemma derivQ (i) :
    AtRate (fun j => (P j).devQ (z j) (s j) (d j) (g j i) (b j i) i) (rate P z ν A) := by
  have hr := (rate_div h.posA (h.enterD i)).weaken h.amp_le
  have hk := (h.bills.2.2.bmul (bdd_unit P i)).div _ h.posℓ
  refine (hr.add (hk.weaken h.rate_le)).congr ?_
  intro j
  unfold devQ driftD
  ring
lemma derivFlux (i) :
    AtRate (fun j => (P j).driftS (z j) (s j) (d j) (g j i) (b j i) i) A :=
  rate_div h.posA (h.enterS i)
end Priced
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {J : Type} {P : J → Packet N} {z : J → ST N × ℝ}
variable {L : ℝ} {A s d ν : J → ℝ} {g b : J → Fin (N+1) → ℝ}
namespace Packet
def silent (P : Packet N) (p : ST N) :=
  P.α =ᶠ[𝓝 p.2] fun _ => 0
variable {R : Packet N} {x : ST N × ℝ} {y : ST N}
lemma silent.phi (hq : R.silent x.1) (i) :
    (fun u => R.Φ u i) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
  have hc : ContinuousAt (fun z : ST N × ℝ => z.1.2) x := continuousAt_fst.snd
  filter_upwards [hc.eventually hq] with z hz
  have he : R.α z.1.2 = 0 := hz
  simp only [Φ,τ₀,X,Packet.scale,eta,he,mul_zero,tau_zero]
lemma silent.YV (hq : R.silent x.1) :
    R.Y x = 0 ∧ (∀ i, R.V x i = 0) := by
  constructor
  · unfold Y
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dbase,(hq.phi i).fderiv_eq]
    simp
  · intro i
    rw [V,shiftVector,dbase,(hq.phi i).fderiv_eq]
    simp
lemma silent.grad (hq : R.silent x.1) (i) : kGrad R.Y i x = 0 := by
  have he : (fun p => R.Y (p,x.2)) =ᶠ[𝓝 x.1] fun _ => (0:ℝ) := by
    have hh : ∀ᶠ p in 𝓝 x.1, R.silent p := continuousAt_snd.eventually
      (show ∀ᶠ t in 𝓝 x.1.2, R.α =ᶠ[𝓝 t] fun _ => 0 from eventually_eventually_nhds.mpr hq)
    filter_upwards [hh] with p hp
    exact (silent.YV (x := (p,x.2)) hp).1
  rw [kGrad,partialX,he.fderiv_eq]
  simp
lemma silent.scale (hq : R.silent y) : R.scale y = 0 := by
  have he : R.α y.2 = 0 := hq.eq_of_nhds
  simp [Packet.scale,eta,he]
lemma silent.theta (hq : R.silent y) : R.Θ y = R.offset y := by
  have he : R.α y.2 = 0 := hq.eq_of_nhds
  simp [Θ,eta,he]
lemma silent.Z (hq : R.silent y) (h : R.Smooth) :
    R.Z y = R.offset y * R.lateral y := by
  rw [h.div_formula,hq.scale,hq.theta,zero_mul,zero_add]
lemma silent.gradient (hq : R.silent y) (h : R.Smooth) (i) :
    partialX R.Z y i = R.offset y * partialX R.lateral y i := by
  have he : R.eta y = 0 := hq.eq_of_nhds
  rw [h.gradient_Z,hq.scale,hq.theta,he]
  ring
lemma silent.psi (hq : R.silent y) (h : R.Smooth) (i)
    (ha : deriv R.A y.2 = R.w.Q/R.ℓ * R.eta y - ‖R.w.q‖) :
    psiTime R.Ψ y i + R.χ y * R.w.q i = R.w.unit i * (R.offset y * partialT R.χ y) := by
  have hd : deriv R.α y.2 = 0 := by
    rw [show deriv R.α y.2 = deriv (fun _ => (0:ℝ)) y.2 from
      Filter.EventuallyEq.deriv_eq hq]
    simp
  rw [h.psi_time y i ha,hq.scale,hq.theta,hd]
  ring
end Packet
namespace Packet
variable {R : Packet N} {x : ST N × ℝ}
lemma silent.devGS_zero (hq : R.silent x.1) (s d : ℝ) (i) :
    R.devGS x s d i = 0 := by
  rw [devGS,hq.grad]
  simp [targetG,hq.scale,Pulse.oscGS]
lemma silent.devGD_eq (hq : R.silent x.1) (h : R.Smooth) (i) :
    R.devGD x i = R.offset x.1 * partialX R.lateral x.1 i := by
  rw [devGD,hq.gradient h]
  simp [diff1,hq.scale]
lemma silent.pressure (hq : R.silent x.1) (h : R.Smooth) (s d g b : ℝ) (i) :
    R.driftS x s d g b i + x.2*g/2 =
      (R.lateral x.1*b + R.finalD x d * partialX R.lateral x.1 i)/2 * R.offset x.1 := by
  unfold driftS gradS gradD finalS H finalD fS
  have he := silent.YV (x := x) hq
  rw [he.2,hq.grad,he.1,hq.Z h,hq.gradient h]
  ring
lemma silent.price (hq : R.silent x.1) (h : R.Smooth) (s d g b : ℝ) (i)
    (ha : deriv R.A x.1.2 = R.w.Q/R.ℓ * R.eta x.1 - ‖R.w.q‖) :
    R.devQ x s d g b i = b/2*x.2 +
      (R.w.unit i * partialT R.χ x.1 - (1-(s+x.2)/2) * partialX R.lateral x.1 i -
        R.lateral x.1*g/2) * R.offset x.1 := by
  have ht : R.targetQ x s d = 0 := by
    simp [targetQ,hq.scale,Pulse.oscQ,Pulse.oscS,Pulse.oscD,Pulse.oscGS,Pulse.oscGD,response]
  rw [devQ,hq.psi h i ha,ht]
  unfold gradS gradD finalS H finalD fD
  have he := silent.YV (x := x) hq
  rw [hq.grad,he.1,hq.Z h,hq.gradient h]
  ring
lemma kGrad_H (h : R.Smooth) (i) (x : ST N × ℝ) : kGrad R.H i x = kGrad R.Y i x := by
  have hH : ContDiff ℝ 1 R.H := contDiff_snd.add h.regY
  rw [kGrad_eq hH,kGrad_eq h.regY]
  unfold H
  rw [diff_add _ differentiableAt_snd (h.regY.differentiable one_ne_zero x),
    hasFDerivAt_snd.fderiv]
  exact zero_add _
end Packet
lemma AtRate.onQuiet {f F e : J → ℝ} (h : AtRate f e)
    (hF : ∀ j, (P j).silent (z j).1 → f j = F j) :
    AtRate (fun j : {j // (P j).silent (z j).1} => F j) (fun j => e j) :=
  h.restr.congr fun j => hF j j.2
namespace Priced
variable (h : Priced P z L A s d g b ν)
include h
lemma quietZ : AtRate (fun j : {j // (P j).silent (z j).1} =>
    (P j).Z (z j).1) (fun j => ν j) := by
  refine (h.drift.bmul h.lateral).onQuiet (P := P) (z := z) (F := fun j =>
    (P j).Z (z j).1) ?_
  intro j hj
  rw [hj.Z (h.smooth j),mul_comm]
lemma quietD (i) : AtRate (fun j : {j // (P j).silent (z j).1} =>
    (P j).devGD (z j) i) (fun j => allowance z ν j) := by
  refine ((h.drift.weaken (leE z ν)).bmul (h.gl i)).onQuiet (P := P) (z := z) (F := fun j =>
    (P j).devGD (z j) i) ?_
  intro j hj
  rw [hj.devGD_eq (h.smooth j),mul_comm]
lemma quietQ (i) : AtRate (fun j : {j // (P j).silent (z j).1} =>
    (P j).devQ (z j) (s j) (d j) (g j i) (b j i) i) (fun j => allowance z ν j) := by
  have he := (h.E_level.bmul ((h.b0 i).divConst 2))
  have hl := (bdd_const 1).sub ((h.s0.add h.level).divConst 2)
  have ha := (((bdd_unit P i).mul h.χt).sub (hl.mul (h.gl i))).sub
    ((h.lateral.mul (h.g0 i)).divConst 2)
  refine (he.add ((h.drift.weaken (leE z ν)).bmul ha)).onQuiet (P := P) (z := z) (F := fun j =>
    (P j).devQ (z j) (s j) (d j) (g j i) (b j i) i) ?_
  intro j hj
  exact (silent.price hj (h.smooth j) _ _ _ _ i (h.atime j)).symm
lemma quietFlux (i) : AtRate (fun j : {j // (P j).silent (z j).1} =>
    (P j).driftS (z j) (s j) (d j) (g j i) (b j i) i + (z j).2*g j i/2)
    (fun j => ν j) := by
  have he := ((h.lateral.mul (h.b0 i)).add (h.newD.mul (h.gl i))).divConst 2
  refine (h.drift.bmul he).onQuiet (P := P) (z := z) (F := fun j =>
    (P j).driftS (z j) (s j) (d j) (g j i) (b j i) i + (z j).2*g j i/2) ?_
  intro j hj
  exact (silent.pressure hj (h.smooth j) _ _ _ _ i).symm
end Priced
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {J : Type} {P : J → Packet N} {z : J → ST N × ℝ}
variable {L : ℝ} {A s d ν : J → ℝ} {g b : J → Fin (N+1) → ℝ}
lemma AtRate.eventual {f e : J → ℝ} (h : AtRate f e) :
    ∀ᶠ C : ℝ in atTop, ∀ j, |f j| ≤ C * e j := by
  have he := h.nonneg
  obtain ⟨D,hD,h⟩ := h
  filter_upwards [eventually_ge_atTop D] with C hc j
  exact (h j).trans (mul_le_mul_of_nonneg_right hc (he j))
lemma AtRate.every {I : Type} [Fintype I] {f e : I → J → ℝ}
    (h : ∀ i, AtRate (f i) (e i)) :
    ∀ᶠ C : ℝ in atTop, ∀ i j, |f i j| ≤ C * e i j :=
  eventually_all.mpr fun i => (h i).eventual
structure Receipt (R : Packet N) (x : ST N × ℝ) (s d : ℝ) (g b : Fin (N+1) → ℝ)
    (ν A C : ℝ) : Prop where
  cap : R.finalS x s ≤ C
  toS : |R.finalS x s - R.cellS x| ≤ C * R.ℓ
  toD : |R.finalD x d - R.cellD x| ≤ C * R.ℓ
  valS : |R.devS x s d| ≤ C * (|x.2| + ν)
  valD : |R.devD x d| ≤ C * (|x.2| + ν)
  gasS : ∀ i, |R.devGS x s d i| ≤ C * (A + (|x.2| + ν)/R.ℓ)
  gasD : ∀ i, |R.devGD x i| ≤ C * (A + (|x.2| + ν)/R.ℓ)
  gasQ : ∀ i, |R.devQ x s d (g i) (b i) i| ≤ C * (A + (|x.2| + ν)/R.ℓ)
  gasV : ∀ i, |R.driftS x s d (g i) (b i) i| ≤ C * A
  calmZ : R.silent x.1 → |R.Z x.1| ≤ C * ν
  calmD : R.silent x.1 → ∀ i, |R.devGD x i| ≤ C * (|x.2| + ν)
  calmQ : R.silent x.1 → ∀ i, |R.devQ x s d (g i) (b i) i| ≤ C * (|x.2| + ν)
  calmV : R.silent x.1 → ∀ i,
    |R.driftS x s d (g i) (b i) i + x.2*g i/2| ≤ C * ν
theorem Priced.receipts (h : Priced P z L A s d g b ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j, Receipt (P j) (z j) (s j) (d j) (g j) (b j) (ν j) (A j) C := by
  obtain ⟨K,hK,hk⟩ := h.newS.estimate
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop K,
    (rate_div h.posℓ h.errorS).eventual,(rate_div h.posℓ h.errorD).eventual,
    h.valueS.eventual,h.valueD.eventual,AtRate.every h.derivS,AtRate.every h.derivD,
    AtRate.every h.derivQ,AtRate.every h.derivFlux,h.quietZ.eventual,AtRate.every h.quietD,
    AtRate.every h.quietQ,AtRate.every h.quietFlux]
    with C hc hc' hs hd hS hD hgs hgd hq hv hz hd' hq' hv'
  refine ⟨hc,fun j => ⟨(le_abs_self _).trans ((hk j).trans hc'),hs j,hd j,hS j,hD j,
    fun i => hgs i j,fun i => hgd i j,fun i => hq i j,fun i => hv i j,
    fun e => hz ⟨j,e⟩,fun e i => hd' i ⟨j,e⟩,fun e i => hq' i ⟨j,e⟩,fun e i => hv' i ⟨j,e⟩⟩⟩
namespace Receipt
variable {R : Packet N} {x : ST N × ℝ} {s d : ℝ} {g b : Fin (N+1) → ℝ}
  {ν A C δ : ℝ} (h : Receipt R x s d g b ν A C)
include h
lemma gap (hg : |R.cellD x| + δ ≤ R.cellS x) (ht : C * R.ℓ ≤ δ/4) :
    |R.finalD x d| + δ/2 ≤ R.finalS x s := by
  have hs := abs_le.mp h.toS
  have hd := (abs_sub_abs_le_abs_sub (R.finalD x d) (R.cellD x)).trans h.toD
  linarith
lemma silentV (hc : 1 ≤ C) (hq : R.silent x.1) (i) :
    |R.driftS x s d (g i) (b i) i| ≤ C * (|x.2| * |g i| + ν) := by
  have he := h.calmV hq i
  have ha : |x.2*g i/2| ≤ C*(|x.2| * |g i|) := by
    rw [abs_div,abs_mul]
    norm_num
    exact (half_le_self (by positivity)).trans (le_mul_of_one_le_left (by positivity) hc)
  rw [mul_add,add_comm]
  refine (le_trans ?_ (add_le_add he ha))
  exact (sub_le_iff_le_add.mp (by
    simpa only [sub_neg_eq_add,abs_neg] using
      (abs_sub_abs_le_abs_sub (R.driftS x s d (g i) (b i) i) (-(x.2*g i/2)))))
lemma joint (hc : 1 ≤ C) (hn : 0 < ν) (U : Set (ST N)) (hu : x.1 ∉ U → R.silent x.1) (i) :
    let e := |x.2| + ν
    let B := C * (e + U.indicator (fun _ => A + e / R.ℓ) x.1)
    |R.devGS x s d i| ≤ B ∧ |R.devGD x i| ≤ B ∧ |R.devQ x s d (g i) (b i) i| ≤ B ∧
    |R.driftS x s d (g i) (b i) i| ≤
      C * (|x.2| * |g i| + ν + U.indicator (fun _ => A) x.1) := by
  have hc' := zero_lt_one.trans_le hc
  dsimp only
  by_cases hx : x.1 ∈ U
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    have hb : C * (A + (|x.2| + ν)/R.ℓ) ≤ C * (|x.2| + ν + (A + (|x.2| + ν)/R.ℓ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hc'.le
    exact ⟨(h.gasS i).trans hb,(h.gasD i).trans hb,(h.gasQ i).trans hb,
      (h.gasV i).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hc'.le)⟩
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,add_zero,add_zero]
    have he := hu hx
    exact ⟨by rw [he.devGS_zero,abs_zero];positivity,h.calmD he i,h.calmQ he i,h.silentV hc he i⟩
end Receipt
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped ContDiff Convolution NNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω D D' U U' : Set (E (N+1))} {I I' : Set ℝ} {T : ℝ}
    {u v φ ψ A : E (N+1) × ℝ → ℝ} {g G F : E (N+1) × ℝ → Fin (N+1) → ℝ}
    {z : E (N+1) × ℝ} {r R a : ℝ}
local instance stableVolume6 (n : ℕ) : (volume : Measure (E (n + 1) × ℝ)).IsAddHaarMeasure := CrossDiffusion.Parabolic.interior_addHaar n
def intMoll (u φ : E (N+1) × ℝ → ℝ) :=
  convolution u φ (ContinuousLinearMap.mul ℝ ℝ) volume
def intDir (φ : E (N+1) × ℝ → ℝ) (v : E (N+1) × ℝ) (z : E (N+1) × ℝ) :=
  fderiv ℝ φ z v
theorem intDir_support (φ : E (N+1) × ℝ → ℝ) (w : E (N+1) × ℝ) :
    tsupport (intDir φ w) ⊆ tsupport φ :=
  (tsupport_comp_subset (g := fun f : E (N+1) × ℝ →L[ℝ] ℝ => f w) rfl _).trans
    (tsupport_fderiv_subset ℝ)
theorem intDir_compact (hc : HasCompactSupport φ) (w : E (N+1) × ℝ) :
    HasCompactSupport (intDir φ w) :=
  (hc.fderiv ℝ).comp_left (g := fun f : E (N+1) × ℝ →L[ℝ] ℝ => f w) rfl
theorem intDir_smooth (hφ : ContDiff ℝ ∞ φ) (w : E (N+1) × ℝ) :
    ContDiff ℝ ∞ (intDir φ w) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
theorem intMoll_smooth (hu : LocallyIntegrable u volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : ContDiff ℝ ∞ (intMoll u φ) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu hφ
theorem intMoll_dir (hu : LocallyIntegrable u volume) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (w : E (N+1) × ℝ) :
    intDir (intMoll u φ) w = intMoll u (intDir φ w) := by
  funext z
  have hf : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  unfold intDir intMoll
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu hf z).fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hu (hc.fderiv ℝ)
    (hf.continuous_fderiv one_ne_zero) z w
theorem intMoll_one (φ : E (N+1) × ℝ → ℝ) :
    intMoll (fun _ => 1) φ = fun _ => ∫ z, φ z := by
  funext z
  change (∫ y, (1:ℝ) * φ (z-y)) = ∫ y, φ y
  simp only [one_mul]
  exact integral_sub_left_eq_self φ volume z
theorem intDir_zero (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (w : E (N+1) × ℝ) : (∫ z, intDir φ w z) = 0 := by
  have h := intMoll_dir (u := fun _ => 1) continuous_const.locallyIntegrable hφ hc w
  rw [intMoll_one,intMoll_one] at h
  symm
  simpa only [intDir,fderiv_const_apply,zero_apply] using congrFun h 0
theorem intMoll_estimate (hu : LocallyIntegrable u volume) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {B : ℝ} {z : E (N+1) × ℝ}
    (hb : ∀ p, z-p ∈ tsupport φ → |u p - u z| ≤ B) :
    |intMoll u φ z - u z * (∫ y, φ y)| ≤ B * ∫ y, |φ y| := by
  have hi := hφ.integrable_of_hasCompactSupport hc (μ := volume)
  have hu' : Integrable (fun p => u p * φ (z-p)) volume :=
    hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hu hφ z
  have hv := (hi.comp_sub_left z).const_mul (u z)
  change |(∫ p, u p * φ (z-p)) - u z * (∫ y, φ y)| ≤ _
  rw [← integral_sub_left_eq_self φ volume z, ← integral_const_mul, ← integral_sub hu' hv,
      ← integral_sub_left_eq_self (fun y => |φ y|) volume z,← integral_const_mul,
      ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (hu'.sub hv).norm ((hi.comp_sub_left z).abs.const_mul B) ?_)
  intro p
  change ‖u p * φ (z-p) - u z * φ (z-p)‖ ≤ B * |φ (z-p)|
  rw [Real.norm_eq_abs,← sub_mul,abs_mul]
  by_cases h : φ (z-p) = 0
  · simp only [h,abs_zero,mul_zero,le_refl]
  exact mul_le_mul_of_nonneg_right (hb p (subset_tsupport _ h)) (abs_nonneg _)
section SmoothKernels
variable {f : E (N+1) → ℝ} {b : ℝ → ℝ} {τ C : ℝ}
def intScaledTime (τ : ℝ) (b : ℝ → ℝ) (t : ℝ) := τ⁻¹ * b (τ⁻¹ * t)
theorem intScaledTime_integral (hτ : 0 < τ) (b : ℝ → ℝ) :
    (∫ t, intScaledTime τ b t) = ∫ t, b t := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume b hτ.le
  simp only [Module.finrank_self,smul_eq_mul,pow_one] at h
  unfold intScaledTime
  rw [integral_const_mul,h,inv_mul_cancel_left₀ hτ.ne']
theorem intScaledTime_abs (hτ : 0 < τ) (b : ℝ → ℝ) :
    (∫ t, |intScaledTime τ b t|) = ∫ t, |b t| := by
  simpa only [intScaledTime,abs_mul,abs_of_pos (inv_pos.mpr hτ)] using
    intScaledTime_integral hτ (fun t => |b t|)
theorem intScaledTime_support (hτ : 0 < τ) (hb : tsupport b ⊆ closedBall 0 1) :
    tsupport (intScaledTime τ b) ⊆ closedBall 0 τ := by
  apply closure_minimal _ isClosed_closedBall
  intro t ht
  have hne : b (τ⁻¹*t) ≠ 0 := fun h => ht (by simp [intScaledTime,h])
  have h := mem_closedBall.mp (hb (subset_tsupport _ hne))
  rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hτ),
    inv_mul_le_iff₀ hτ,mul_one] at h
  exact mem_closedBall.mpr (by rwa [dist_zero_right,Real.norm_eq_abs])
def intSmoothKernel (f : E (N+1) → ℝ) (b : ℝ → ℝ) (r τ : ℝ) :=
  int_kernel f (intScaledTime τ b) r
theorem intSmoothKernel_smooth (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (r τ : ℝ) :
    ContDiff ℝ ∞ (intSmoothKernel f b r τ) := by
  unfold intSmoothKernel int_kernel intScaledTime
  fun_prop
theorem intSmoothKernel_abs (hr : 0 < r) (hτ : 0 < τ) (f : E (N+1) → ℝ) (b : ℝ → ℝ) :
    (∫ p, |intSmoothKernel f b r τ p|) = (∫ x, |f x|) * ∫ t, |b t| := by
  simp only [intSmoothKernel,int_kernel,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos hr _))]
  rw [int_prod_mul (fun x => (r ^ Module.finrank ℝ (E (N+1)))⁻¹ * |f (r⁻¹ • x)|)
    (fun t => |intScaledTime τ b t|),integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => |f x|) hr.le,
    intScaledTime_abs hτ,smul_eq_mul,inv_mul_cancel_left₀ (by positivity)]
end SmoothKernels
section SmoothKernels
variable {f : E (N+1) → ℝ} {b : ℝ → ℝ} {τ C : ℝ}
theorem intSmoothKernel_dx (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (r τ : ℝ) (i : Fin (N+1)) :
    intDir (intSmoothKernel f b r τ) (spatialAxis i) =
      r⁻¹ • intSmoothKernel (fun x => grad f x i) b r τ := by
  have hb' : ContDiff ℝ ∞ (intScaledTime τ b) := by unfold intScaledTime; fun_prop
  funext p
  change partialX (int_kernel f (intScaledTime τ b) r) p i = _
  rw [int_kernel_partial (hf.of_le (by simp)) (hb'.of_le (by simp))]
  simp only [Pi.smul_apply,smul_eq_mul,intSmoothKernel,int_kernel]
  ring
theorem intSmoothKernel_dt (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (r τ : ℝ) :
    intDir (intSmoothKernel f b r τ) (0,1) =
      τ⁻¹ • intSmoothKernel f (deriv b) r τ := by
  funext p
  have hs := intSmoothKernel_smooth hf hb r τ
  have h := int_ray_deriv (hs.of_le (by simp)) p (0,1) 0
  have h₁ : HasDerivAt (fun t : ℝ => τ⁻¹ * (p.2+t)) τ⁻¹ 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add p.2).const_mul τ⁻¹)
  have h₂ := ((hb.differentiable (by simp) _).hasDerivAt.comp (0:ℝ) h₁).const_mul τ⁻¹
  have h₃ := h₂.const_mul ((r ^ Module.finrank ℝ (E (N+1)))⁻¹ * f (r⁻¹ • p.1))
  simp only [intSmoothKernel,int_kernel,intScaledTime,zero_smul,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,smul_eq_mul,mul_one,add_zero,
    Function.comp_def] at h h₃
  unfold intDir intSmoothKernel
  rw [h.unique h₃]
  simp only [Pi.smul_apply,smul_eq_mul,int_kernel,intScaledTime]
  ring
theorem intDir_smul (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (w : E (N+1) × ℝ) :
    intDir (c • φ) w = c • intDir φ w := by
  funext p
  unfold intDir
  rw [fderiv_const_smul (hφ.differentiable (by simp) p)]
  rfl
theorem intGrad_smooth (hf : ContDiff ℝ ∞ f) (i : Fin (N+1)) :
    ContDiff ℝ ∞ (fun x => grad f x i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
theorem intSmoothKernel_dxx (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (r τ : ℝ) (i j : Fin (N+1)) :
    intDir (intDir (intSmoothKernel f b r τ) (spatialAxis i)) (spatialAxis j) =
      (r^2)⁻¹ • intSmoothKernel (fun x => grad (fun y => grad f y i) x j) b r τ := by
  rw [intSmoothKernel_dx hf hb,
    intDir_smul (intSmoothKernel_smooth (intGrad_smooth hf i) hb _ _),
    intSmoothKernel_dx (intGrad_smooth hf i) hb,smul_smul,← pow_two,inv_pow]
end SmoothKernels
structure SmoothKernel (N : ℕ) (r C : ℝ) (φ : E (N+1) × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ p, 0 ≤ φ p
  mass : (∫ p, φ p) = 1
  support : tsupport φ ⊆ closedBall (0 : E (N+1)) r ×ˢ closedBall (0 : ℝ) (r^2)
  dx : ∀ i, (∫ p, |intDir φ (spatialAxis i) p|) ≤ C/r
  dt : (∫ p, |intDir φ (0,1) p|) ≤ C/r^2
  dxx : ∀ i j, (∫ p, |intDir (intDir φ (spatialAxis i)) (spatialAxis j) p|) ≤ C/r^2
theorem smooth_kernel_abs_factor (hr : 0 < r) (hτ : 0 < a) (hc : 0 < R)
    (f : E (N+1) → ℝ) (b : ℝ → ℝ) :
    (∫ p, |(R⁻¹ • intSmoothKernel f b r a) p|) =
      ((∫ x, |f x|) * ∫ t, |b t|) / R := by
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hc)]
  rw [integral_const_mul,intSmoothKernel_abs hr hτ,div_eq_inv_mul]
theorem exists_smooth_kernel (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ r : ℝ, 0 < r → ∃ φ, SmoothKernel N r C φ := by
  let B : ContDiffBump (0 : E (N+1)) := ⟨1/2,1,by norm_num,by norm_num⟩
  let H : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let f := B.normed volume
  let b := H.normed volume
  have hf : ContDiff ℝ ∞ f := B.contDiff_normed (n := ⊤)
  have hb : ContDiff ℝ ∞ b := H.contDiff_normed (n := ⊤)
  let X (i : Fin (N+1)) := (∫ x, |grad f x i|) * ∫ t, |b t|
  let Y := (∫ x, |f x|) * ∫ t, |deriv b t|
  let Z (ij : Fin (N+1) × Fin (N+1)) :=
    (∫ x, |grad (fun y => grad f y ij.1) x ij.2|) * ∫ t, |b t|
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ X Finset.univ_nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ Z Finset.univ_nonempty
  refine ⟨max (max 1 Y) (max (X i) (Z k)),(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro r hr
  have h₂ := pow_pos hr 2
  refine ⟨intSmoothKernel f b r (r^2),intSmoothKernel_smooth hf hb _ _,?_,
    int_kernel_mass B.integral_normed ((intScaledTime_integral h₂ b).trans H.integral_normed) hr,
    int_kernel_support hr B.tsupport_normed_eq.subset
      (intScaledTime_support h₂ H.tsupport_normed_eq.subset),?_,?_,?_⟩
  · intro p
    exact mul_nonneg (mul_nonneg (by positivity) (B.nonneg_normed _))
      (mul_nonneg (inv_nonneg.mpr h₂.le) (H.nonneg_normed _))
  · intro j
    rw [intSmoothKernel_dx hf hb,smooth_kernel_abs_factor hr h₂ hr]
    exact div_le_div_of_nonneg_right ((hi j (Finset.mem_univ _)).trans
      ((le_max_left _ _).trans (le_max_right _ _))) hr.le
  · rw [intSmoothKernel_dt hf hb,smooth_kernel_abs_factor hr h₂ h₂]
    exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) h₂.le
  · intro j l
    rw [intSmoothKernel_dxx hf hb,smooth_kernel_abs_factor hr h₂ h₂]
    exact div_le_div_of_nonneg_right ((hk (j,l) (Finset.mem_univ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))) h₂.le
theorem intMoll_dir_estimate (hu : LocallyIntegrable u volume) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (w : E (N+1) × ℝ) {B : ℝ}
    (hb : ∀ p, z-p ∈ tsupport φ → |u p - u z| ≤ B) :
    |intDir (intMoll u φ) w z| ≤ B * ∫ y, |intDir φ w y| := by
  rw [intMoll_dir hu hφ hc]
  have h := intMoll_estimate (z := z) hu (intDir_smooth hφ w).continuous (intDir_compact hc w)
    (fun p hp => hb p (intDir_support _ w hp))
  rwa [intDir_zero hφ hc,mul_zero,sub_zero] at h
theorem SmoothKernel.compact {C : ℝ} (hφ : SmoothKernel N r C φ) :
    HasCompactSupport φ :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
    (isClosed_tsupport _) hφ.support
theorem SmoothKernel.estimate {C L : ℝ} (hφ : SmoothKernel N r C φ)
    (hu : LocallyIntegrable u volume) (hr : 0 < r) (hC : 1 ≤ C) (hL : 0 < L)
    (hb : ∀ p, z-p ∈ tsupport φ → |u p - u z| ≤ L*r) :
    |intMoll u φ z - u z| ≤ (L*C)*r ∧
    (∀ i, |partialX (intMoll u φ) z i| ≤ L*C) ∧
    r*|partialT (intMoll u φ) z| ≤ L*C ∧
    ∀ i j, r*|partialX (fun q => partialX (intMoll u φ) q i) z j| ≤ L*C := by
  have hd := intMoll_dir_estimate (z := z) hu hφ.smooth hφ.compact
  refine ⟨?_,?_,?_,?_⟩
  · have h := intMoll_estimate hu hφ.smooth.continuous hφ.compact hb
    simp only [abs_of_nonneg (hφ.nonneg _),hφ.mass,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL.le hC) hr.le)
  · intro i
    refine (hd (spatialAxis i) hb).trans ?_
    exact (mul_le_mul_of_nonneg_left (hφ.dx i) (mul_pos hL hr).le).trans (by field_simp; exact le_rfl)
  · refine (mul_le_mul_of_nonneg_left (hd (0,1) hb) hr.le).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hφ.dt (mul_pos hL hr).le) hr.le).trans ?_
    field_simp; exact le_rfl
  · intro i j
    change r * |intDir (intDir (intMoll u φ) (spatialAxis i)) (spatialAxis j) z| ≤ _
    rw [intMoll_dir hu hφ.smooth hφ.compact]
    have h := intMoll_dir_estimate (z := z) hu (intDir_smooth hφ.smooth (spatialAxis i))
      (intDir_compact hφ.compact _) (spatialAxis j)
      (fun p hp => hb p (intDir_support _ _ hp))
    refine (mul_le_mul_of_nonneg_left h hr.le).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hφ.dxx i j) (mul_pos hL hr).le) hr.le).trans ?_
    field_simp; exact le_rfl
theorem InteriorLipschitz.mollify (h : InteriorLipschitz Ω T u)
    (hc : ContinuousOn u (spaceTime Ω T)) (ho : IsOpen Ω)
    {S : Set (E (N+1) × ℝ)} (hS : IsCompact S) (hs : S ⊆ spaceTime Ω T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ in 𝓝[>] (0:ℝ), ∃ f : E (N+1) × ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ ∀ p ∈ S, |f p-u p| ≤ C*ℓ ∧
      (∀ i, |partialX f p i| ≤ C) ∧ ℓ*|partialT f p| ≤ C ∧
      ∀ i j, ℓ*|partialX (fun q => partialX f q i) p j| ≤ C := by
  obtain ⟨ε,hε,hε'⟩ := hS.exists_cthickening_subset_open (ho.prod isOpen_Ioo) hs
  let K := cthickening ε S
  have hk : IsCompact K := hS.cthickening
  obtain ⟨L,hL,hl⟩ := h K hk hε'
  let w := K.indicator u
  have hw : Integrable w volume :=
    (integrable_indicator_iff hk.measurableSet).mpr ((hc.mono hε').integrableOn_compact hk)
  obtain ⟨C,hC,hker⟩ := exists_smooth_kernel N
  refine ⟨(2*L)*C,mul_pos (by positivity) (zero_lt_one.trans_le hC),?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hε).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),
    (eventually_lt_nhds zero_lt_one).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))]
    with ℓ hℓ hℓ' hℓ₁
  have h₀ : 0 < ℓ := hℓ
  have h₂ : ℓ^2 ≤ ε := by nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr hℓ₁.le)]
  obtain ⟨φ,hφ⟩ := hker ℓ h₀
  refine ⟨intMoll w φ,intMoll_smooth hw.locallyIntegrable hφ.smooth hφ.compact,?_⟩
  intro z hz
  have hz' : z ∈ K := closedBall_subset_cthickening hz ε (mem_closedBall_self hε.le)
  have hzw : w z = u z := indicator_of_mem hz' _
  rw [← hzw]
  refine hφ.estimate hw.locallyIntegrable h₀ hC (by positivity) ?_
  intro p hp
  have hp' := hφ.support hp
  have hX : dist p.1 z.1 ≤ ℓ := by
    rw [dist_comm,dist_eq_norm]
    simpa only [Prod.fst_sub,dist_zero_right] using (mem_closedBall.mp hp'.1)
  have hT : dist p.2 z.2 ≤ ℓ^2 := by
    rw [dist_comm,dist_eq_norm]
    simpa only [Prod.snd_sub,dist_zero_right] using (mem_closedBall.mp hp'.2)
  have hK : p ∈ K := closedBall_subset_cthickening hz ε
    (int_rect_subset z hℓ'.le h₂ ⟨mem_closedBall.mpr hX,mem_closedBall.mpr hT⟩)
  have ht : Real.sqrt |p.2-z.2| ≤ ℓ := by
    rw [← Real.dist_eq]
    exact (Real.sqrt_le_iff).mpr ⟨h₀.le,hT⟩
  have e := hl p hK z hz'
  rw [Real.rpow_one,pdist] at e
  rw [hzw,show w p = u p from indicator_of_mem hK _]
  refine e.trans ((mul_le_mul_of_nonneg_left (add_le_add hX ht) hL.le).trans ?_)
  exact le_of_eq (by ring)
end CrossDiffusion.Parabolic
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {p : Profile N} {η : ℝ} {I : Type} {P : Layout Ω p η I}
  {i : I} {σ : Schedule P.m}
def active (P : Layout Ω p η I) (i : I) := tsupport (P.χ i).f
lemma active_cp (P : Layout Ω p η I) (i : I) : IsCompact (active P i) := (P.χ i).cp
lemma active_in (P : Layout Ω p η I) (i : I) : active P i ⊆ spaceTime Ω 1 :=
  (P.χ i).support.trans (P.site i).inside
lemma active_time {y} (hy : y ∈ active P i) : y.2 ∈ Icc (0:ℝ) 1 :=
  Ioo_subset_Icc_self (active_in P i hy).2
lemma active_wave (P : Layout Ω p η I) (i : I) :
    ∃ s d, ValidWave s d (P.w i).c (P.w i).v := by
  obtain ⟨y,hy⟩ := P.nonempty i
  have h := (P.site i).wave y (P.inside i hy)
  exact ⟨_,_,h.self_of_nhds⟩
lemma masses (P : Layout Ω p η I) (i) : 0 < P.m i :=
  div_pos (norm_pos_iff.mpr (P.w i).pos) (P.w i).Qpos
lemma peak_at [Fintype I] (σ : Schedule P.m) (i) :
    1 + Schedule.rampBound σ.B * σ.n / P.m i ≤ peak σ := by
  have hp (i : I) : 0 ≤ Schedule.rampBound σ.B * σ.n / P.m i := by
    have := σ.ramp_bound_pos
    have := masses P i
    positivity
  exact add_le_add_right (Finset.single_le_sum (f := fun j =>
    Schedule.rampBound σ.B * σ.n / P.m j) (fun j _ => hp j) (Finset.mem_univ i)) _
lemma peak_bound [Fintype I] (σ : Schedule P.m) : 1 ≤ peak σ := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg
    σ.ramp_bound_pos.le (Nat.cast_nonneg _)) (masses P i).le
lemma refine_ell (m : I → ℝ) :
    Tendsto (fun S : Schedule m => S.ℓ) (refinePulse m) (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨sched_ell,Eventually.of_forall fun S => S.hl⟩
lemma refine_inv (m : I → ℝ) :
    Tendsto (fun S : Schedule m => (S.n:ℝ)⁻¹) (refinePulse m) (𝓝 0) := by
  simpa only [one_div] using (sched_h (m := m))
lemma refine_tiny (m : I → ℝ) :
    ∀ᶠ S : Schedule m in refinePulse m, S.ℓ ≤ (S.n:ℝ)⁻¹ := by
  filter_upwards [(sched_nell (m := m)).eventually (gt_mem_nhds zero_lt_one)] with S hS
  rw [← one_div,le_div_iff₀ (Nat.cast_pos.mpr S.hn),mul_comm]
  exact le_of_lt hS
def layer (P : Layout Ω p η I) (i : I) (y : ST N) :=
  ∑ j, (P.w i).unit j * partialX (P.χ i).f y j
lemma layer_smooth (P : Layout Ω p η I) (i : I) :
    ContDiff ℝ ∞ (layer P i) :=
  ContDiff.sum fun j _ => contDiff_const.mul (partial_reg (P.χ i).smooth j)
def ripple (P : Layout Ω p η I) (i : I) (S : Schedule P.m) (u v : Field N)
    (β : ℝ → ℝ) (L : ℝ) : Packet N :=
  ⟨P.w i,(P.χ i).f,u,v,S.correction i ‖(P.w i).q‖ (P.w i).Q,
    S.amplitude i,β,S.ℓ,tune L S.ℓ⟩
lemma bdd_range {X : Type} [TopologicalSpace X] {K : Set X} {f : X → ℝ} {J : Type}
    (hK : IsCompact K) (hc : ContinuousOn f K) {y : J → X} (hy : ∀ j, y j ∈ K) :
    Bdd (fun j => f (y j)) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  exact bdd_of fun j => hC _ (hy j)
lemma bdd_wave {f : ℝ → ℝ} {J : Type} (hp : Function.Periodic f phasePeriod)
    (hc : Continuous f) (t : J → ℝ) : Bdd fun j => f (t j) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := phasePeriod)).exists_bound_of_continuousOn
    hc.continuousOn
  refine bdd_of (C := C) ?_
  intro j
  obtain ⟨y,hy,h⟩ := hp.exists_mem_Ico phasePeriod_pos (t j) 0
  rw [zero_add] at hy
  rw [h]
  exact hC y (Ico_subset_Icc_self hy)
lemma period_dv {f : ℝ → ℝ} (hp : Function.Periodic f phasePeriod)
    (hc : ContDiff ℝ ∞ f) : Function.Periodic (deriv f) phasePeriod := by
  intro t
  have he := (Df_repeats hp).differential (0,0,1,t)
  rw [shift_arg] at he
  simpa only [Df_dir hc,one_mul] using
    congrArg (fun L : WaveArgs →L[ℝ] ℝ => L phaseAxis) he
structure Smoothed (K : Set (ST N)) (s : Field N) (M ℓ : ℝ) (u : Field N) : Prop where
  smooth : ContDiff ℝ ∞ u
  atPoint : ∀ y ∈ K, |u y - s y| ≤ M*ℓ ∧
    (∀ j, |partialX u y j| ≤ M) ∧ ℓ*|partialT u y| ≤ M ∧
    ∀ j k, ℓ*|second u j k y| ≤ M
lemma smooth_exists {m : I → ℝ} {s : Field N} (ho : IsOpen Ω)
    (h : InteriorLipschitz Ω 1 s) (hc : ContinuousOn s (spaceTime Ω 1))
    {K : Set (ST N)} (hk : IsCompact K) (hs : K ⊆ spaceTime Ω 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ S in refinePulse m, ∃ u, Smoothed K s M S.ℓ u := by
  obtain ⟨M,hM,hm⟩ := h.mollify hc ho hk hs
  refine ⟨M,hM,?_⟩
  filter_upwards [(refine_ell m).eventually hm] with S hS
  obtain ⟨u,hu,hu'⟩ := hS
  exact ⟨u,hu,hu'⟩
structure Regular (Ω : Set (E (N+1))) (p : Profile N) : Prop extends Interior Ω p where
  op : IsOpen Ω
  lipS : InteriorLipschitz Ω 1 p.s
  lipD : InteriorLipschitz Ω 1 p.d
  gs : InteriorBounded Ω 1 p.gs
  gd : InteriorBounded Ω 1 p.gd
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {p : Profile N} {η : ℝ} {I : Type} {P : Layout Ω p η I}
  {i : I} {σ : Schedule P.m}
structure Ground (P : Layout Ω p η I) (i : I) where
  D : Set (ℝ × ℝ)
  r : ℝ
  β : ℝ → ℝ
  Ms : ℝ
  Md : ℝ
  B : ℝ
  H : ℝ
  regular : Regular Ω p
  safe : Safe D (P.w i).c (P.w i).v
  radius : 0 < r
  saturation : Saturation r β
  tube : ∀ y ∈ active P i, ∀ s d : ℝ,
    |s-p.s y| ≤ 4*r → |d-p.d y| ≤ 4*r → (s,d) ∈ D
  slopes : ∀ y, y ∈ active P i →
    ∀ j, |p.gs y j| ≤ B ∧ |p.gd y j| ≤ B
  bound : 0 < B
  lat : ∀ y ∈ active P i, |layer P i y| ≤ H
  hpos : 0 < H
  dataS : ∀ᶠ S in refinePulse P.m, ∃ u, Smoothed (active P i) p.s Ms S.ℓ u
  dataD : ∀ᶠ S in refinePulse P.m, ∃ v, Smoothed (active P i) p.d Md S.ℓ v
theorem ground (h : Regular Ω p) (P : Layout Ω p η I) (i : I) :
    Nonempty (Ground P i) := by
  have hk := active_cp P i
  have hi := active_in P i
  obtain ⟨Ms,_,hs⟩ := smooth_exists (m := P.m) h.op h.lipS h.s hk hi
  obtain ⟨Md,_,hd⟩ := smooth_exists (m := P.m) h.op h.lipD h.d hk hi
  obtain ⟨D,hD,δ,hδ,hT⟩ := safe_tube (f := fun y => (p.s y,p.d y))
    (c := (P.w i).c) (v := (P.w i).v) hk ((h.s.mono hi).prodMk (h.d.mono hi))
    (fun y hy => (P.site i).wave y ((P.χ i).support hy))
  obtain ⟨β,hb⟩ := saturate (by positivity : 0 < δ/4)
  obtain ⟨Bs,hBs,bgs⟩ := h.gs _ hk hi
  obtain ⟨Bd,hBd,bgd⟩ := h.gd _ hk hi
  obtain ⟨H,hl⟩ := hk.exists_bound_of_continuousOn (layer_smooth P i).continuous.continuousOn
  refine ⟨D,δ/4,β,Ms,Md,max Bs Bd,max H 1,h,hD,by positivity,hb,?_,?_,by positivity,
    ?_,by positivity,hs,hd⟩
  · intro y hy s d ha hb
    exact hT y hy s d (by dsimp;linarith) (by dsimp;linarith)
  · intro y hy j
    exact ⟨(bgs y hy j).trans (le_max_left _ _),(bgd y hy j).trans (le_max_right _ _)⟩
  · intro y hy
    rw [← Real.norm_eq_abs]
    exact (hl y hy).trans (le_max_left _ _)
variable {F : Ground P i} {u v : Field N}
structure Fit (F : Ground P i) (S : Schedule P.m) (u v : Field N) : Prop where
  width : S.ℓ ≤ (S.n:ℝ)⁻¹
  size : (S.n:ℝ)⁻¹ ≤ 1
  move_s : F.Ms * S.ℓ ≤ F.r
  move_d : F.Md * S.ℓ ≤ F.r
  move_o : F.H * (‖(P.w i).q‖ * (S.n:ℝ)⁻¹) ≤ F.r
  u : Smoothed (active P i) p.s F.Ms S.ℓ u
  v : Smoothed (active P i) p.d F.Md S.ℓ v
theorem Ground.smooth_data (F : Ground P i) : ∀ᶠ S in refinePulse P.m, ∃ u v, Fit F S u v := by
  have hs := (sched_ell (m := P.m)).const_mul F.Ms
  have hd := (sched_ell (m := P.m)).const_mul F.Md
  have hl := ((refine_inv P.m).const_mul ‖(P.w i).q‖).const_mul F.H
  rw [mul_zero] at hs hd
  rw [mul_zero,mul_zero] at hl
  filter_upwards [refine_tiny P.m,(refine_inv P.m).eventually (ge_mem_nhds zero_lt_one),
    hs.eventually (ge_mem_nhds F.radius),hd.eventually (ge_mem_nhds F.radius),
    hl.eventually (ge_mem_nhds F.radius),F.dataS,F.dataD]
    with S h₁ h₂ h₃ h₄ h₅ h₆ h₇
  obtain ⟨u,hu⟩ := h₆
  obtain ⟨v,hv⟩ := h₇
  exact ⟨u,v,h₁,h₂,h₃,h₄,h₅,hu,hv⟩
namespace Fit
variable (a : Fit F σ u v) {y : ST N}
include a
lemma off_le (L : ℝ) (hy : y ∈ active P i) :
    |(ripple P i σ u v F.β L).offset y| ≤ ‖(P.w i).q‖ * (σ.n:ℝ)⁻¹ := by
  have _ := a.width
  rw [← div_eq_mul_inv]
  exact σ.corr_size i (norm_pos_iff.mpr (P.w i).pos) (P.w i).Qpos rfl (active_time hy)
lemma approx (L : ℝ) (hy : y ∈ active P i) (k : ℝ) :
    let R := ripple P i σ u v F.β L
    |R.baseS (y,k)-p.s y| ≤ 2*F.r ∧ |R.baseD y-p.d y| ≤ 2*F.r := by
  let R := ripple P i σ u v F.β L
  have h1 := (a.u.atPoint y hy).1.trans a.move_s
  have h2 := (a.v.atPoint y hy).1.trans a.move_d
  have h3 : |R.lateral y * R.offset y| ≤ F.r := by
    rw [abs_mul]
    exact (mul_le_mul (F.lat y hy) (a.off_le L hy) (abs_nonneg _) F.hpos.le).trans a.move_o
  constructor
  · change |u y + F.β k - p.s y| ≤ _
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add h1 (F.saturation.global k)).trans (by linarith))
  · change |v y + R.lateral y * R.offset y - p.d y| ≤ _
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add h2 h3).trans (by linarith))
end Fit
lemma ripple_scale (P : Layout Ω p η I) (i : I) (S : Schedule P.m) (u v : Field N)
    (β : ℝ → ℝ) (L : ℝ) (y : ST N) (hy : y.2 ∈ Icc (0:ℝ) 1) :
    (ripple P i S u v β L).scale y ∈ Icc (0:ℝ) 1 := by
  have ht := (S.R i).pulse_in S.B _ hy
  have hs := (P.χ i).range y
  exact ⟨mul_nonneg hs.1 ht.1,(mul_le_mul hs.2 ht.2 ht.1 zero_le_one).trans (one_mul _).le⟩
namespace Fit
variable (a : Fit F σ u v) {y : ST N}
include a
lemma inD (L : ℝ) (hy : y ∈ active P i) (k : ℝ) :
    let R := ripple P i σ u v F.β L
    (R.baseS (y,k),R.baseD y) ∈ F.D := by
  have he := a.approx L hy k
  have hr := F.radius
  exact F.tube y hy _ _ (he.1.trans (by linarith)) (he.2.trans (by linarith))
lemma smooth (L : ℝ) : (ripple P i σ u v F.β L).Smooth := by
  obtain ⟨_,_,hw⟩ := active_wave P i
  exact ⟨σ.hl,(P.χ i).smooth,a.u.smooth,a.v.smooth,(σ.R i).saw_smooth σ.B _ _,
    (σ.R i).smooth σ.B,F.saturation.smooth,hw.smooth,
    fun _ hy k => F.safe.good _ (a.inD L hy k),
    fun y hy => ripple_scale _ _ _ _ _ _ _ _ (active_time (P := P) (i := i) hy)⟩
theorem near (L : ℝ) (hy : y ∈ active P i) (k : ℝ) :
    ∀ᶠ z in 𝓝 (y,k), (ripple P i σ u v F.β L).regular z := by
  let R := ripple P i σ u v F.β L
  have hh : R.Smooth := a.smooth L
  have hs : Continuous (fun z => |R.baseS z - p.s y|) :=
    (hh.X.continuous.fst.sub continuous_const).abs
  have hd : Continuous (fun z : ST N × ℝ => |R.baseD z.1 - p.d y|) :=
    (hh.X.continuous.snd.fst.sub continuous_const).abs
  have he := a.approx L hy k
  have hr := F.radius
  have h1 : |R.baseS (y,k)-p.s y| < 4*F.r := he.1.trans_lt (by linarith)
  have h2 : |R.baseD y-p.d y| < 4*F.r := he.2.trans_lt (by linarith)
  have h3 : y.2 ∈ Ioo (0:ℝ) 1 := (active_in P i hy).2
  have h4 : ContinuousAt (fun z : ST N × ℝ => z.1.2) (y,k) := continuousAt_fst.snd
  filter_upwards [(hs.continuousAt (x := (y,k))).eventually (gt_mem_nhds h1),
    (hd.continuousAt (x := (y,k))).eventually (gt_mem_nhds h2),
    h4.eventually (isOpen_Ioo.mem_nhds h3)] with z ha hb ht
  exact ⟨F.safe.good _ (F.tube y hy _ _ (le_of_lt ha) (le_of_lt hb)),
    ripple_scale _ _ _ _ _ _ _ _ (Ioo_subset_Icc_self ht)⟩
end Fit
open Fit
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {p : Profile N} {η : ℝ} {I : Type} {P : Layout Ω p η I}
  {i : I} {σ : Schedule P.m}
variable {F : Ground P i}
structure Sample (F : Ground P i) where
  S : Schedule P.m
  u : Field N
  v : Field N
  fit : Fit F S u v
  y : ST N
  at_site : y ∈ active P i
  k : ℝ
namespace Sample
variable (j : Sample F)
def pos := (j.y,j.k)
def R (L : ℝ) (j : Sample F) := ripple P i j.S j.u j.v F.β L
lemma regular (L : ℝ) : ∀ᶠ z in 𝓝 j.pos, (R L j).regular z :=
  j.fit.near _ j.at_site _
lemma memD (L : ℝ) :
    (((R L j).X j.pos).1,((R L j).X j.pos).2.1) ∈ F.D :=
  j.fit.inD _ j.at_site _
lemma range (L : ℝ) : ((R L j).X j.pos).2.2.1 ∈ Icc (0:ℝ) 1 :=
  (j.regular L).self_of_nhds.2
lemma small : j.S.ℓ ≤ 1 := j.fit.width.trans j.fit.size
lemma hη : (j.S.amplitude i) j.y.2 ∈ Icc (0:ℝ) 1 :=
  (j.S.R i).pulse_in j.S.B _ (active_time j.at_site)
lemma hτ : j.y.2 ∈ Icc (0:ℝ) 1 := active_time j.at_site
end Sample
lemma deriv_contX {f : Field N} (hf : ContDiff ℝ ∞ f) (i) :
    Continuous (fun y => partialX f y i) := (partial_reg hf i).continuous
lemma deriv_contXX {f : Field N} (hf : ContDiff ℝ ∞ f) (i j) :
    Continuous (second f i j) := deriv_contX (partial_reg hf i) j
lemma deriv_contT {f : Field N} (hf : ContDiff ℝ ∞ f) : Continuous (partialT f) :=
  (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (0,1)))
lemma bdd_partial {J : Type} {K : Set (ST N)} {y : J → ST N} {f : Field N}
    (hk : IsCompact K) (hy : ∀ j, y j ∈ K) (hf : ContDiff ℝ ∞ f) (i) :
    Bdd (fun j => partialX f (y j) i) :=
  bdd_range hk (deriv_contX hf i).continuousOn hy
lemma bdd_second {J : Type} {K : Set (ST N)} {y : J → ST N} {f : Field N}
    (hk : IsCompact K) (hy : ∀ j, y j ∈ K) (hf : ContDiff ℝ ∞ f) (i k) :
    Bdd (fun j => second f i k (y j)) :=
  bdd_range hk (deriv_contXX hf i k).continuousOn hy
namespace Sample
variable {J : Type} (q : J → Sample F)
lemma family (L : ℝ) : Family (fun j => R L (q j)) (fun j => (q j).pos) := by
  obtain ⟨_,_,hw⟩ := active_wave P i
  obtain ⟨B,_,hB⟩ := tau_derivs F.safe.comp hw.per F.safe.good
  have ht (j : J) := hB _ ((q j).memD L) ((q j).range L)
  have hm (j) := (q j).at_site
  have hk := active_cp P i
  refine ⟨fun j => (q j).fit.smooth L,fun j => (q j).regular L,
    bdd_abs (C := 1) ?_,fun j => F.saturation.slope _,
    bdd_abs (C := ‖(P.w i).q‖) ?_,bdd_abs (C := 1) ?_,
    bdd_partial hk hm (P.χ i).smooth,
    bdd_partial hk hm (layer_smooth P i),
    fun r => bdd_abs (C := F.Ms) ?_,fun r => bdd_abs (C := F.Md) ?_,
    bdd_second hk hm (P.χ i).smooth,bdd_second hk hm (layer_smooth P i),
    fun r t => bdd_abs (C := F.Ms) ?_,fun r t => bdd_abs (C := F.Md) ?_,
    bdd_of (C := B) (fun j => (ht j).2.1),
    bdd_of (C := B) (fun j => (ht j).2.2.1),
    bdd_of (C := B) (fun j => (ht j).2.2.2)⟩
  · intro j
    exact (abs_of_pos (q j).S.hl).le.trans (q j).small
  · intro j
    exact ((q j).fit.off_le L (hm j)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (q j).fit.size)
  · intro j
    exact (abs_of_nonneg (q j).hη.1).le.trans (q j).hη.2
  · exact fun j => ((q j).fit.u.atPoint _ (hm j)).2.1 _
  · exact fun j => ((q j).fit.v.atPoint _ (hm j)).2.1 _
  · intro j
    rw [abs_mul,abs_of_pos (show 0 < (R L (q j)).ℓ from (q j).S.hl)]
    exact ((q j).fit.u.atPoint _ (hm j)).2.2.2 _ _
  · intro j
    rw [abs_mul,abs_of_pos (show 0 < (R L (q j)).ℓ from (q j).S.hl)]
    exact ((q j).fit.v.atPoint _ (hm j)).2.2.2 _ _
lemma tune_exists (F : Ground P i) :
    ∃ L : ℝ, 0 < L ∧ ∀ j : Sample F, |(R L j).C1 j.pos| ≤ L := by
  obtain ⟨L,hL,h⟩ := (family (F := F) id 1).boundedC1.estimate
  exact ⟨L,hL,fun j => h j⟩
end Sample
structure Setting (F : Ground P i) where
  L : ℝ
  pos : 0 < L
  limit : ∀ j : Sample F, |(Sample.R L j).C1 j.pos| ≤ L
namespace Setting
open Sample
variable (B : Setting F)
include B
lemma tuned {J : Type} (q : J → Sample F) :
    Tuned (fun j => R B.L (q j)) (fun j => (q j).pos) B.L :=
  ⟨family q B.L,B.pos,fun _ => rfl,fun j => B.limit (q j)⟩
theorem slope {u v : Field N} (h : Fit F σ u v) (y : ST N) (hy : y ∈ active P i)
    (k : ℝ) :
    let W := ripple P i σ u v F.β B.L
    1/2 ≤ kSlope W.H (y,k) ∧ kSlope W.H (y,k) ≤ 3/2 :=
  (B.tuned id).slope_sum ⟨σ,u,v,h,y,hy,k⟩
end Setting
open Setting
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {p : Profile N} {η : ℝ} {I : Type} {P : Layout Ω p η I}
  {i : I} {σ : Schedule P.m}
variable {F : Ground P i}
open Sample
variable [Fintype I]
lemma peak_speed (S : Schedule P.m) (i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |S.ℓ * deriv (S.amplitude i) t / peak S| ≤ 1 := by
  have hp := zero_lt_one.trans_le (peak_bound S)
  rw [abs_div,abs_of_pos hp,div_le_one hp,abs_mul,abs_of_pos S.hl]
  exact (S.speed i (masses P i) ht).trans
    ((le_add_of_nonneg_left zero_le_one).trans (peak_at S i))
namespace Setting
variable (B : Setting F)
include B
lemma driven {J : Type} (q : J → Sample F) :
    Driven (fun j => R B.L (q j)) (fun j => (q j).pos) B.L (fun j => peak (q j).S) := by
  obtain ⟨_,_,hw⟩ := active_wave P i
  have hm (j) := (q j).at_site
  let t (j : J) := (R B.L (q j)).angle (q j).y
  have hk := active_cp P i
  have hd := (contDiff_infty_iff_deriv.mp hw.smooth).2.continuous
  refine ⟨B.tuned q,fun j => peak_bound (q j).S,bdd_const (P.w i).c,
    bdd_range hk (P.χ i).smooth.continuous.continuousOn hm,
    bdd_range hk (layer_smooth P i).continuous.continuousOn hm,
    bdd_range hk (deriv_contT (P.χ i).smooth).continuousOn hm,
    bdd_range hk (deriv_contT (layer_smooth P i)).continuousOn hm,
    bdd_abs (C := F.Ms) ?_, bdd_abs (C := F.Md) ?_, ?_,
    bdd_abs (C := 1) ?_,bdd_const (P.w i).Q,bdd_const ‖(P.w i).q‖,
    bdd_wave hw.per hw.smooth.continuous t,bdd_wave (period_dv hw.per hw.smooth) hd t,
    bdd_wave (anti_per hw) (anti_regular hw.smooth).continuous t⟩
  · intro j
    rw [abs_mul,abs_of_pos (show 0 < (R B.L (q j)).ℓ from (q j).S.hl)]
    exact ((q j).fit.u.atPoint _ (hm j)).2.2.1
  · intro j
    rw [abs_mul,abs_of_pos (show 0 < (R B.L (q j)).ℓ from (q j).S.hl)]
    exact ((q j).fit.v.atPoint _ (hm j)).2.2.1
  · intro j
    exact ((q j).S.corr_time i ‖(P.w i).q‖ (P.w i).Q (q j).y.2).deriv
  · intro j
    exact peak_speed (q j).S i _ (q j).hτ
end Setting
structure EvalPoint (F : Ground P i) extends Sample F where
  near : |k| ≤ F.r / 4
  g : Fin (N+1) → ℝ
  b : Fin (N+1) → ℝ
  slope : ∀ j, |g j| ≤ F.B ∧ |b j| ≤ F.B
namespace EvalPoint
def arg (j : EvalPoint F) := j.toSample
def nInv (j : EvalPoint F) := (j.S.n:ℝ)⁻¹
lemma norm_error {ℓ D u s : ℝ} (h : |u-s| ≤ D*ℓ) (hℓ : 0 < ℓ) :
    |(s-u)/ℓ| ≤ D := by
  rw [abs_div,abs_of_pos hℓ,div_le_iff₀ hℓ,abs_sub_comm]
  exact h
variable (B : Setting F)
include B
lemma int_family :
    InteriorFamily (fun j : EvalPoint F => R B.L j.arg) (fun j => j.pos)
      B.L (fun j => peak j.S) (fun j => p.s j.y) (fun j => p.d j.y)
      (fun j => j.g) (fun j => j.b) := by
  have hc := active_cp P i
  have hi := active_in P i
  have hm (j : EvalPoint F) := j.at_site
  refine ⟨B.driven arg,fun j => F.saturation.unmodified _ j.near,
    bdd_abs (C := F.r/4) fun j => j.near,
    bdd_range hc (F.regular.s.mono hi) hm,bdd_range hc (F.regular.d.mono hi) hm,
    fun m => bdd_abs (C := F.B) fun j => (j.slope m).1,
    fun m => bdd_abs (C := F.B) fun j => (j.slope m).2,
    bdd_abs (C := F.Ms) ?_,bdd_abs (C := F.Md) ?_⟩
  · exact fun j => norm_error (j.fit.u.atPoint _ j.at_site).1 j.S.hl
  · exact fun j => norm_error (j.fit.v.atPoint _ j.at_site).1 j.S.hl
lemma priced :
    Priced (fun j : EvalPoint F => R B.L j.arg) (fun j => j.pos)
      B.L (fun j => peak j.S) (fun j => p.s j.y) (fun j => p.d j.y)
      (fun j => j.g) (fun j => j.b) nInv := by
  obtain ⟨_,_,hw⟩ := active_wave P i
  refine ⟨int_family B,fun j => j.fit.width,⟨‖(P.w i).q‖,norm_pos_iff.mpr (P.w i).pos,
    fun j => j.fit.off_le _ j.at_site⟩,?_,?_⟩
  · intro j
    exact ((P.site i).wave j.y ((P.χ i).support j.at_site)).self_of_nhds
  obtain ⟨C,hC,h⟩ := bill_Lip (w := P.w i) F.safe hw.per
  refine ⟨C,hC,?_⟩
  intro j
  have he := j.fit.approx B.L j.at_site j.k
  have hh : 2 * F.r ≤ 4 * F.r := by linarith [F.radius]
  exact h _ _ _ _ _ _ (4*F.r) (by have := F.radius;positivity)
    (F.tube j.y j.at_site) (j.toSample.range B.L)
    (he.1.trans hh) (he.2.trans hh)
end EvalPoint
def SiteBudget (F : Ground P i) (σ : Schedule P.m) (R : Packet N) (C δ : ℝ) :=
  ∀ y ∈ active P i, ∀ k : ℝ, |k| ≤ F.r/4 → ∀ g b : Fin (N+1) → ℝ,
    (∀ j, |g j| ≤ F.B ∧ |b j| ≤ F.B) →
    Receipt R (y,k) (p.s y) (p.d y) g b (σ.n:ℝ)⁻¹ (peak σ) C ∧
    |p.d y + R.Z y| + δ ≤ p.s y + R.H (y,k)
theorem Setting.budgets (B : Setting F) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ᶠ S in refinePulse P.m,
      ∃ u v, Fit F S u v ∧ SiteBudget F S (ripple P i S u v F.β B.L) C δ := by
  obtain ⟨C,hC,h⟩ := (EvalPoint.priced B).receipts
  obtain ⟨_,_,hw⟩ := active_wave P i
  obtain ⟨δ,hδ,hgap⟩ := gap_on_block F.safe.comp hw.per hw.smooth F.safe.good
  refine ⟨C,δ/2,hC,half_pos hδ,?_⟩
  have hℓ := (sched_ell (m := P.m)).const_mul C
  rw [mul_zero] at hℓ
  filter_upwards [hℓ.eventually (ge_mem_nhds (show 0 < δ/4 by positivity)),
    F.smooth_data] with S hs hS
  obtain ⟨u,v,hf⟩ := hS
  refine ⟨u,v,hf,?_⟩
  intro y hy k hk g b hgb
  let j : EvalPoint F := ⟨⟨S,u,v,hf,y,hy,k⟩,hk,g,b,hgb⟩
  have ha := h j
  exact ⟨ha,ha.gap (hgap _ (j.arg.memD B.L) (j.arg.range B.L)) hs⟩
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open Pulse Packet
variable {p : Profile N} {η : ℝ} {I : Type} {P : Layout Ω p η I}
  {i : I} {σ : Schedule P.m}
variable {F : Ground P i}
variable [Fintype I] {u v : Field N} {C δ : ℝ}
omit [Fintype I] in
lemma ripple_silent (P : Layout Ω p η I) (i : I) (S : Schedule P.m) (u v : Field N)
    (β : ℝ → ℝ) (L : ℝ) (y : ST N) (h : y.2 ∉ S.live) :
    (ripple P i S u v β L).silent y :=
  (S.R i).off_times S.B (fun he => h (mem_iUnion.mpr ⟨i,he⟩))
lemma devQ_eq (R : Packet N) (p : Profile N) (x : ST N × ℝ) (j) :
    (p.q x.1 j + psiTime R.Ψ x.1 j + diffFlux p.s p.d p.gs p.gd x.1 j -
      fD (R.finalS x (p.s x.1)) (R.finalD x (p.d x.1))
        (R.gradS x (p.gs x.1 j) j) (R.gradD x (p.gd x.1 j) j)) -
      (p.q x.1 j + (R.w.unit j * R.targetQ x (p.s x.1) (p.d x.1) / R.ℓ -
        R.χ x.1 * R.w.q j)) =
      R.devQ x (p.s x.1) (p.d x.1) (p.gs x.1 j) (p.gd x.1 j) j := by
  unfold devQ diffFlux fD
  ring
theorem Setting.contract (B : Setting F) (hC : 1 ≤ C) (hf : Fit F σ u v)
    (h : SiteBudget F σ (ripple P i σ u v F.β B.L) C δ) :
    OnSite P i C (F.r / 4) C δ σ (ripple P i σ u v F.β B.L) := by
  let R := ripple P i σ u v F.β B.L
  have h0 (j : Fin (N+1)) : |(0:Fin (N+1) → ℝ) j| ≤ F.B ∧ |(0:Fin (N+1) → ℝ) j| ≤ F.B :=
    by simp [F.bound.le]
  refine ⟨rfl,hf.smooth B.L,B.slope hf,?_,?_,?_⟩
  · intro y hy hq
    have ht : R.silent y := ripple_silent _ _ _ _ _ _ _ _ hq
    obtain ⟨he,_⟩ := h y hy 0 (by rw [abs_zero];have := F.radius;positivity) 0 0 h0
    have hz : R.Y (y,0) = 0 := (silent.YV (x := (y,0)) ht).1
    exact ⟨he.calmZ ht,(zero_add _).trans hz⟩
  · intro y hy k hk
    obtain ⟨he,hg⟩ := h y hy k hk 0 0 h0
    exact ⟨hg,he.cap,he.valS,he.valD⟩
  · intro y
    have hs := F.slopes y
    intro hy k hk j
    have hn : 0 < (σ.n:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr σ.hn)
    obtain ⟨he,_⟩ := h y hy k hk (p.gs y) (p.gd y) (hs hy)
    obtain ⟨ha,hb,hq,hv⟩ := he.joint hC hn {y : ST N | y.2 ∈ σ.live}
      (ripple_silent P i σ u v F.β B.L y) j
    dsimp only
    rw [kGrad_H (hf.smooth B.L)]
    refine ⟨?_,?_,?_,hv⟩
    · rw [add_sub_add_left_eq_sub]
      exact ha
    · rw [add_sub_add_left_eq_sub]
      exact hb
    · have hx := devQ_eq R p (y,k) j
      exact (congrArg abs hx).le.trans hq
theorem site_trials (h : Regular Ω p) (P : Layout Ω p η I) : SiteTrials P := by
  intro i
  obtain ⟨F⟩ := ground h P i
  obtain ⟨L,hL,hw⟩ := Sample.tune_exists F
  let B : Setting F := ⟨L,hL,hw⟩
  obtain ⟨C,δ,hC,hδ,h⟩ := B.budgets
  have hc := zero_lt_one.trans_le hC
  refine ⟨C,F.r/4,C,δ,hc,by have := F.radius; positivity,hc,hδ,?_⟩
  filter_upwards [h] with S hS
  obtain ⟨u,v,hu,hv⟩ := hS
  exact ⟨_,B.contract hC hu hv⟩
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness.Cell
open FluxIteration FluxIteration.TimePulse
variable {N : ℕ} {Ω K₀ K₁ : Set (E (N+1))} {a b : E (N+1) → ℝ}
    {M η t₀ τ τ₂ τ₃ K ρ C δ : ℝ} {p : Profile N} {I : Type} [Fintype I]
    {P : Pulse.Layout Ω p η I} {σ : Schedule P.m}
    {Ψ : Vec N}
    {R : I → Packet N} {y : ST N} {i : I}
theorem peak_power_limit {m : I → ℝ} (d : ℕ) :
    Tendsto (fun σ : Schedule m => peak σ ^ d * σ.ℓ) (refinePulse m) (𝓝 0) := by
  apply sched_micro (f := fun B n x =>
    (1 + ∑ i, Schedule.rampBound B * (n:ℝ) / m i) ^ d * x)
  intro B n
  simpa only [mul_zero] using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds).const_mul
      ((1 + ∑ i, Schedule.rampBound B * (n:ℝ) / m i) ^ d)
theorem peak_layout (P : Pulse.Layout Ω p η I) (σ : Schedule P.m) : 1 ≤ peak σ := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
  exact div_nonneg (mul_nonneg σ.ramp_bound_pos.le (Nat.cast_nonneg _))
    (div_nonneg (norm_nonneg _) (P.w i).Qpos.le)
def footprint (P : Pulse.Layout Ω p η I) : Set (ST N) := ⋃ i, tsupport (P.χ i).f
theorem footprint_compact (P : Pulse.Layout Ω p η I) : IsCompact (footprint P) :=
  isCompact_iUnion (fun i => (P.χ i).cp)
omit [Fintype I] in
theorem footprint_inside (P : Pulse.Layout Ω p η I) : footprint P ⊆ spaceTime Ω 1 :=
  iUnion_subset fun i => (P.χ i).support.trans (P.site i).inside
theorem OnSite.weaken {K' ρ' C' δ' : ℝ} {r : Packet N}
    (H : OnSite P i K ρ C δ σ r)
    (hK : K ≤ K') (hρ : ρ' ≤ ρ) (hC : C ≤ C') (hδ : δ' ≤ δ) :
    OnSite P i K' ρ' C' δ' σ r := by
  have he (k : ℝ) : 0 ≤ |k| + (σ.n:ℝ)⁻¹ := by positivity
  have hA := zero_le_one.trans (peak_layout P σ)
  refine ⟨H.shape,H.smooth,H.slope,?_,?_,?_⟩
  · intro y hy hq
    obtain ⟨hz,hs⟩ := H.silent y hy hq
    exact ⟨hz.trans (mul_le_mul_of_nonneg_right hC (by positivity)),hs⟩
  · intro y hy k hk
    obtain ⟨hg,hu,hs,hd⟩ := H.values y hy k (hk.trans hρ)
    exact ⟨(add_le_add_right hδ _).trans hg, hu.trans hK,
      hs.trans (mul_le_mul_of_nonneg_right hC (he k)),
      hd.trans (mul_le_mul_of_nonneg_right hC (he k))⟩
  intro y
  have hy := H.gradients y
  intro hmem k hk j
  obtain ⟨hs,hd,hq,hv⟩ := hy hmem k (hk.trans hρ) j
  have h' := mul_le_mul_of_nonneg_right hC
    (add_nonneg (he k) (indicator_nonneg (s := lit σ) (f := fun _ : ST N =>
      peak σ + (|k| + (σ.n:ℝ)⁻¹) / σ.ℓ) (fun _ _ =>
        add_nonneg hA (div_nonneg (he k) σ.hl.le)) y))
  exact ⟨hs.trans h',hd.trans h',hq.trans h',hv.trans (mul_le_mul_of_nonneg_right hC
    (add_nonneg (by positivity) (indicator_nonneg (s := lit σ)
      (f := fun _ : ST N => peak σ) (fun _ _ => hA) y)))⟩
theorem uniform_floor {f : I → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ f i := by
  obtain ⟨r,hr,hl⟩ := (finite_range f).isCompact.exists_forall_le' continuousOn_id
    (a := (0 : ℝ)) (by rintro _ ⟨i,rfl⟩; exact hf i)
  exact ⟨r,hr,fun i => hl _ ⟨i,rfl⟩⟩
theorem SiteTrials.uniform (hs : SiteTrials P) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧
      ∀ᶠ σ in refinePulse P.m, ∃ R : I → Packet N, ∀ i, OnSite P i C δ C δ σ (R i) := by
  choose κ r c g _hκ hr _hc hg H using hs
  obtain ⟨K',hK'⟩ := (finite_range κ).bddAbove
  obtain ⟨C',hC'⟩ := (finite_range c).bddAbove
  obtain ⟨u,hu,hur⟩ := uniform_floor hr
  obtain ⟨v,hv,hvg⟩ := uniform_floor hg
  refine ⟨max K' (max C' 1), min u v, (le_max_right _ _).trans (le_max_right _ _),
    lt_min hu hv,?_⟩
  filter_upwards [eventually_all.mpr H] with σ hσ
  choose R hR using hσ
  exact ⟨R,fun i => (hR i).weaken ((hK' ⟨i,rfl⟩).trans (le_max_left _ _))
    ((min_le_left _ _).trans (hur i)) ((hC' ⟨i,rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
    ((min_le_right _ _).trans (hvg i))⟩
def collectedPhi (R : I → Packet N) : LevelFlow N :=
  fun x j => ∑ i, (R i).Φ x j
def collectedPsi (R : I → Packet N) : Vec N :=
  fun y j => ∑ i, (R i).Ψ y j
theorem collectedPhi_smooth (hr : ∀ i, (R i).Smooth) (j : Fin (N+1)) :
    ContDiff ℝ ∞ (fun x => collectedPhi R x j) :=
  ContDiff.sum (fun i _ => (hr i).phi j)
theorem collectedPsi_smooth (hr : ∀ i, (R i).Smooth) (j : Fin (N+1)) :
    ContDiff ℝ ∞ (fun y => collectedPsi R y j) :=
  ContDiff.sum (fun i _ => (hr i).psi j)
structure Agrees (Φ Φ' : LevelFlow N) (Ψ Ψ' : Vec N) (y : ST N) : Prop where
  germ : ∀ᶠ z in 𝓝 y,
    (∀ k j, Φ (z,k) j = Φ' (z,k) j) ∧ (∀ j, Ψ z j = Ψ' z j)
namespace Agrees
variable {Φ Φ' : LevelFlow N} {Ψ' : Vec N} (h : Agrees Φ Φ' Ψ Ψ' y)
include h
theorem nearby : ∀ᶠ z in 𝓝 y, Agrees Φ Φ' Ψ Ψ' z :=
  h.germ.eventually_nhds.mono fun _ hz => ⟨hz⟩
theorem time (j : Fin (N+1)) : psiTime Ψ y j = psiTime Ψ' y j := by
  have hg : (fun z => Ψ z j) =ᶠ[𝓝 y] fun z => Ψ' z j := h.germ.mono fun _ hz => hz.2 j
  rw [psiTime,psiTime,partialT,partialT,hg.fderiv_eq]
theorem divergence : psiDiv Ψ y = psiDiv Ψ' y := by
  apply Finset.sum_congr rfl
  intro j _
  have hg : (fun z => Ψ z j) =ᶠ[𝓝 y] fun z => Ψ' z j := h.germ.mono fun _ hz => hz.2 j
  rw [partialX,partialX,hg.fderiv_eq]
theorem gradD (j : Fin (N+1)) : partialX (psiDiv Ψ) y j = partialX (psiDiv Ψ') y j := by
  have hg : psiDiv Ψ =ᶠ[𝓝 y] psiDiv Ψ' := h.nearby.mono fun _ hz => hz.divergence
  rw [partialX,partialX,hg.fderiv_eq]
theorem derivative (k : ℝ) (j : Fin (N+1)) (v : ST N) :
    dbase (fun z => Φ z j) v (y,k) = dbase (fun z => Φ' z j) v (y,k) := by
  have hg : (fun z => Φ z j) =ᶠ[𝓝 (y,k)] fun z => Φ' z j := by
    filter_upwards [continuousAt_fst.eventually h.germ] with z hz
    exact hz.1 z.2 j
  rw [dbase,dbase,hg.fderiv_eq]
theorem profile (k : ℝ) : shiftProfile Φ (y,k) = shiftProfile Φ' (y,k) := by
  unfold shiftProfile
  exact congrArg (k + ·) (Finset.sum_congr rfl (fun j _ => h.derivative k j _))
theorem vector (k : ℝ) (j : Fin (N+1)) :
    shiftVector Φ (y,k) j = shiftVector Φ' (y,k) j := h.derivative k j _
theorem gradS (k : ℝ) (j : Fin (N+1)) :
    kGrad (shiftProfile Φ) j (y,k) = kGrad (shiftProfile Φ') j (y,k) := by
  have hg : (fun z => shiftProfile Φ (z,k)) =ᶠ[𝓝 y] fun z => shiftProfile Φ' (z,k) :=
    h.nearby.mono fun _ hz => hz.profile k
  change partialX (fun z => shiftProfile Φ (z,k)) y j =
    partialX (fun z => shiftProfile Φ' (z,k)) y j
  rw [partialX,partialX,hg.fderiv_eq]
theorem slope (k : ℝ) :
    kSlope (shiftProfile Φ) (y,k) = kSlope (shiftProfile Φ') (y,k) :=
  congrArg (fun f : ℝ → ℝ => deriv f k) (funext h.profile)
end Agrees
omit [Fintype I] in
theorem cutoff_off (hy : y ∉ footprint P) (i : I) : (P.χ i).f y = 0 :=
  not_ne_iff.mp fun hn => hy (mem_iUnion.mpr ⟨i,subset_tsupport _ hn⟩)
theorem cutoff_single (hy : y ∈ tsupport (P.χ i).f) :
    ∀ᶠ z in 𝓝 y, ∀ l, l ≠ i → (P.χ l).f z = 0 := by
  refine eventually_all.mpr fun l => ?_
  by_cases hl : l = i
  · exact Eventually.of_forall fun _ hn => False.elim (hn hl)
  have ho : y ∉ tsupport (P.χ l).f := fun h => Set.disjoint_left.mp (P.apart hl) h hy
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ho] with z hz
  exact fun _ => not_ne_iff.mp fun hn => hz (subset_tsupport _ hn)
theorem packet_vanish {r : Packet N} (hr : r.χ y = 0) :
    (∀ k j, r.Φ (y,k) j = 0) ∧ ∀ j, r.Ψ y j = 0 := by
  constructor
  · intro k j
    rw [Packet.Φ,Packet.tau_off hr k,mul_zero]
  intro j
  rw [Packet.Ψ,hr,zero_mul,mul_zero]
theorem collect_single (hs : ∀ i, (R i).χ = (P.χ i).f) (hy : y ∈ tsupport (P.χ i).f) :
    Agrees (collectedPhi R) (R i).Φ (collectedPsi R) (R i).Ψ y := by
  constructor
  filter_upwards [cutoff_single hy] with z hz
  have h (l : I) (hl : l ≠ i) : (R l).χ z = 0 := by rw [hs,hz l hl]
  exact ⟨fun k j => Fintype.sum_eq_single i fun l hl => (packet_vanish (h l hl)).1 k j,
    fun j => Fintype.sum_eq_single i fun l hl => (packet_vanish (h l hl)).2 j⟩
theorem collect_off (hs : ∀ i, (R i).χ = (P.χ i).f) (hy : y ∉ footprint P) :
    Agrees (collectedPhi R) 0 (collectedPsi R) 0 y := by
  constructor
  filter_upwards [(footprint_compact P).isClosed.isOpen_compl.mem_nhds hy] with z hz
  have h (i : I) : (R i).χ z = 0 := by rw [hs,cutoff_off hz i]
  exact ⟨fun k j => Finset.sum_eq_zero fun i _ => (packet_vanish (h i)).1 k j,
    fun j => Finset.sum_eq_zero fun i _ => (packet_vanish (h i)).2 j⟩
theorem zero_profile (N : ℕ) : shiftProfile (0 : LevelFlow N) = Prod.snd := by
  funext x
  simp [shiftProfile,dbase]
theorem zero_vector (N : ℕ) : shiftVector (0 : LevelFlow N) = 0 := by
  funext x j
  simp [shiftVector,dbase]
theorem zero_divergence (N : ℕ) : psiDiv (0 : Vec N) = 0 := by
  funext x
  simp [psiDiv,partialX]
theorem zero_time (N : ℕ) : psiTime (0 : Vec N) = 0 := by
  funext x j
  simp [psiTime,partialT]
omit [Fintype I] in
theorem cutoff_leads (σ : Schedule P.m) (hy : (P.χ i).f y = 0) :
    P.termS σ i y = 0 ∧ P.termD σ i y = 0 ∧
      ∀ j, P.termGS σ i y j = 0 ∧ P.termGD σ i y j = 0 ∧ P.termQ σ i y j = 0 := by
  simp [Pulse.Layout.termS,Pulse.Layout.termD,Pulse.Layout.termGS,Pulse.Layout.termGD,
    Pulse.Layout.termQ,Pulse.Layout.amp,Pulse.oscS,Pulse.oscD,Pulse.oscGS,Pulse.oscGD,
    Pulse.oscQ,TravellingCell.response,hy]
theorem leads_off (σ : Schedule P.m) (hy : y ∉ footprint P) :
    P.leadS σ y = p.s y ∧ P.leadD σ y = p.d y ∧
      ∀ j, P.leadGS σ y j = p.gs y j ∧ P.leadGD σ y j = p.gd y j ∧ P.leadQ σ y j = p.q y j := by
  have h (i : I) := cutoff_leads σ (cutoff_off hy i)
  unfold Pulse.Layout.leadS Pulse.Layout.leadD Pulse.Layout.leadGS Pulse.Layout.leadGD
    Pulse.Layout.leadQ
  refine ⟨?_,?_,fun j => ⟨?_,?_,?_⟩⟩
  · rw [Finset.sum_eq_zero (fun i _ => (h i).1),add_zero]
  · rw [Finset.sum_eq_zero (fun i _ => (h i).2.1),add_zero]
  · rw [Finset.sum_eq_zero (fun i _ => ((h i).2.2 j).1),add_zero]
  · rw [Finset.sum_eq_zero (fun i _ => ((h i).2.2 j).2.1),add_zero]
  · rw [Finset.sum_eq_zero (fun i _ => ((h i).2.2 j).2.2),add_zero]
theorem leads_single (σ : Schedule P.m) (hy : y ∈ tsupport (P.χ i).f) :
    P.leadS σ y = p.s y + P.termS σ i y ∧ P.leadD σ y = p.d y + P.termD σ i y ∧
      ∀ j, P.leadGS σ y j = p.gs y j + P.termGS σ i y j ∧
        P.leadGD σ y j = p.gd y j + P.termGD σ i y j ∧
        P.leadQ σ y j = p.q y j + P.termQ σ i y j := by
  have h (l : I) (hl : l ≠ i) :=
    cutoff_leads σ ((cutoff_single hy).self_of_nhds l hl)
  refine ⟨congrArg (p.s y + ·) (Fintype.sum_eq_single i (fun l hl => (h l hl).1)),
    congrArg (p.d y + ·) (Fintype.sum_eq_single i (fun l hl => (h l hl).2.1)),?_⟩
  intro j
  exact ⟨congrArg (p.gs y j + ·)
      (Fintype.sum_eq_single i (fun l hl => ((h l hl).2.2 j).1)),
    congrArg (p.gd y j + ·) (Fintype.sum_eq_single i (fun l hl => ((h l hl).2.2 j).2.1)),
    congrArg (p.q y j + ·) (Fintype.sum_eq_single i (fun l hl => ((h l hl).2.2 j).2.2))⟩
end CrossDiffusion.Parabolic.Compactness.Cell
end
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse FluxIteration.Pulse
variable {N : ℕ} {Ω : Set (E (N+1))} {I : Type} {p r : Profile N}
  {η ε δ κ C L : ℝ} {P : Layout Ω p η I} {σ : Schedule P.m}
  {R : I → Packet N} {y : ST N} {K : Set (ST N)}
def pack (s d : Field N) (g b : Vec N) (q : ST N → E (N+1)) : Profile N :=
  ⟨fun y => (s y+d y)/2, fun y => (s y-d y)/2,
   fun y i => (g y i+b y i)/2, fun y i => (g y i-b y i)/2,q⟩

variable {s d : Field N} {g b : Vec N} {q : ST N → E (N+1)}

lemma pack_s : (pack s d g b q).s = s := by
  funext y
  simp only [Profile.s,pack]
  ring
lemma pack_d : (pack s d g b q).d = d := by
  funext y
  simp only [Profile.d,pack]
  ring
lemma pack_gs : (pack s d g b q).gs = g := by
  funext y i
  simp only [Profile.gs,pack]
  ring
lemma pack_gd : (pack s d g b q).gd = b := by
  funext y i
  simp only [Profile.gd,pack]
  ring
lemma pack_q : (pack s d g b q).q = q := rfl

lemma pack_valid (hΩ : IsBoundedLipschitzDomain Ω)
    (hs : ContinuousOn s (spaceTime Ω 1)) (hd : ContinuousOn d (spaceTime Ω 1))
    (hq : ContinuousOn q (spaceTime Ω 1))
    (hgap : ∀ z ∈ spaceTime Ω 1, |d z| < s z)
    (hg : ∀ i, Integrable (fun z => g z i) (cyl Ω))
    (hb : ∀ i, Integrable (fun z => b z i) (cyl Ω))
    (hw : Integrable (fun z => extraWeight (s z)*‖q z‖) (cyl Ω)) :
    Valid Ω (pack s d g b q) := by
  have hm := (space_open hΩ).measurableSet
  refine ⟨⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩,?_,?_⟩
  · intro z hz
    simp only [pack]
    constructor <;> linarith [(abs_lt.mp (hgap z hz)).1,(abs_lt.mp (hgap z hz)).2]
  · exact ((hs.add hd).div_const 2).aestronglyMeasurable hm |>.aemeasurable
  · exact fun i => ((hg i).add (hb i)).div_const _
  · exact ((hs.sub hd).div_const 2).aestronglyMeasurable hm |>.aemeasurable
  · exact fun i => ((hg i).sub (hb i)).div_const _
  · refine hw.mono' (hq.aestronglyMeasurable hm) ?_
    filter_upwards [on_cyl hΩ] with z hz
    have hpos := (abs_nonneg _).trans_lt (hgap z hz)
    exact le_mul_of_one_le_left (norm_nonneg (q z)) (le_add_of_nonneg_right (by positivity))
  · rwa [pack_s,pack_q]

theorem integrable_modify {X F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [NormedAddCommGroup F] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {Y K : Set X} (hm : MeasurableSet Y) (hk : IsCompact K) (_hsub : K ⊆ Y)
    {f u : X → F} (hf : IntegrableOn f Y μ) (hu : ContinuousOn u K)
    (hout : ∀ y ∉ K, u y = f y) : IntegrableOn u Y μ := by
  have h : IntegrableOn u (Y \ K) μ := by
    refine (hf.mono_set sdiff_subset).congr_fun ?_ (hm.diff hk.measurableSet)
    exact fun y hy => (hout y hy.2).symm
  exact ((integrableOn_union.mpr ⟨hu.integrableOn_compact hk,h⟩) :
    IntegrableOn u (K ∪ (Y \ K)) μ).mono_set (by grind)

lemma weighted_modify (hm : MeasurableSet (spaceTime Ω 1)) (hk : IsCompact K)
    (hsub : K ⊆ spaceTime Ω 1) {u : Field N} {w : ST N → E (N+1)}
    (hw : IntegrableOn (fun y => (1+1/s y)*‖q y‖) (spaceTime Ω 1))
    (hu : ContinuousOn u K) (hp : ContinuousOn w K)
    (hpos : ∀ y ∈ K, 0 < u y) (hout : ∀ y ∉ K, u y = s y ∧ w y = q y) :
    IntegrableOn (fun y => (1+1/u y)*‖w y‖) (spaceTime Ω 1) := by
  refine integrable_modify hm hk hsub hw ?_ ?_
  · exact (continuousOn_const.add
      (continuousOn_const.div hu (fun y hy => (hpos y hy).ne'))).mul hp.norm
  · intro y hy
    rw [(hout y hy).1,(hout y hy).2]

lemma interior_bdd (h : ContinuousOn g (spaceTime Ω 1)) :
    InteriorBounded Ω 1 g := by
  intro K hk hi
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (h.mono hi)
  refine ⟨max C 1,by positivity,fun y hy i => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (g y) i).trans ((hC _ hy).trans (le_max_left _ _))

lemma continuous_of_lip (hΩ : IsBoundedLipschitzDomain Ω)
    (h : InteriorLipschitz Ω 1 s) : ContinuousOn s (spaceTime Ω 1) := by
  intro y hy
  obtain ⟨a,ha,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((space_open hΩ).mem_nhds hy)
  have hK := Metric.closedBall_mem_nhds y ha
  obtain ⟨L,hL,hh⟩ := h _ (isCompact_closedBall y a) hi
  have hq : ContinuousAt (fun z : ST N => L*(dist z.1 y.1+Real.sqrt |z.2-y.2|)) y := by
    fun_prop
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  have hm := hq.eventually (gt_mem_nhds (by simpa using he :
    L*(dist y.1 y.1+Real.sqrt |y.2-y.2|) < ε))
  filter_upwards [hK,hm] with z hz hε
  rw [Real.dist_eq]
  have hl := hh z hz y (mem_of_mem_nhds hK)
  rw [Real.rpow_one] at hl
  exact hl.trans_lt hε

lemma input_regular (hΩ : IsBoundedLipschitzDomain Ω)
    (hp : ∀ y ∈ spaceTime Ω 1, |d y| < s y)
    (hc : ContinuousOn (fun y => (g y,b y,q y)) (spaceTime Ω 1))
    (hl : ∀ K, IsCompact K → K ⊆ spaceTime Ω 1 → ∃ C : ℝ, ∀ y ∈ K, ∀ z ∈ K,
      |s y-s z|+|d y-d z| ≤ C*(dist y.1 z.1+Real.sqrt |y.2-z.2|))
    (hw : IntegrableOn (fun y => (1+1/s y)*‖q y‖) (spaceTime Ω 1))
    (hg : ∀ i, IntegrableOn (fun y => (g y i,b y i)) (spaceTime Ω 1)) :
    let p := pack s d g b q
    Valid Ω p ∧ Regular Ω p ∧ ContinuousOn p.gs (spaceTime Ω 1) ∧
      ContinuousOn p.gd (spaceTime Ω 1) := by
  have hsd : InteriorLipschitz Ω 1 s ∧ InteriorLipschitz Ω 1 d := by
    constructor <;> intro K hk hi <;> obtain ⟨C,hC⟩ := hl K hk hi <;>
      refine ⟨max C 1,by positivity,?_⟩ <;> intro y hy z hz <;> rw [Real.rpow_one] <;>
      refine le_trans ?_ ((hC y hy z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) <;>
      first | exact le_add_of_nonneg_right (abs_nonneg _) | exact le_add_of_nonneg_left (abs_nonneg _)
  have hs := continuous_of_lip hΩ hsd.1
  have hd := continuous_of_lip hΩ hsd.2
  dsimp only
  rw [pack_gs,pack_gd]
  refine ⟨pack_valid hΩ hs hd hc.snd.snd hp (fun i => (hg i).fst)
    (fun i => (hg i).snd) hw, ?_,hc.fst,hc.snd.fst⟩
  constructor
  · constructor <;> simp only [pack_s,pack_d,pack_q]
    · exact hs
    · exact hd
    · exact hc.snd.snd
    · exact hp
  · exact hΩ.1
  · rw [pack_s]; exact hsd.1
  · rw [pack_d]; exact hsd.2
  · rw [pack_gs]; exact interior_bdd hc.fst
  · rw [pack_gd]; exact interior_bdd hc.snd.fst

end CrossDiffusion.Parabolic.Compactness.Cell
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse FluxIteration.Pulse
variable {N : ℕ} {Ω : Set (E (N+1))} {I : Type} {p r : Profile N}
  {η ε δ κ C L : ℝ} {P : Layout Ω p η I} {σ : Schedule P.m}
  {R : I → Packet N} {y : ST N} {K : Set (ST N)}
variable [Fintype I]

structure Laid (P : Layout Ω p η I) (C δ : ℝ) (σ : Schedule P.m) (R : I → Packet N) : Prop where
  hc : 1 ≤ C
  hd : 0 < δ
  one : ∀ i, OnSite P i C δ C δ σ (R i)

def lifted (R : I → Packet N) (k : ℝ) (y : ST N) := shiftProfile (collectedPhi R) (y,k)
def potential (R : I → Packet N) (k : ℝ) (y : ST N) := collectedPhi R (y,k)
def raised (p : Profile N) (R : I → Packet N) (k : ℝ) := p.s + lifted R k
def turned (p : Profile N) (R : I → Packet N) := p.d + psiDiv (collectedPsi R)
def raisedG (p : Profile N) (R : I → Packet N) (k : ℝ) := p.gs + partialX (lifted R k)
def turnedG (p : Profile N) (R : I → Packet N) := p.gd + partialX (psiDiv (collectedPsi R))
def kicked (p : Profile N) (R : I → Packet N) (k : ℝ) (y : ST N) : E (N+1) :=
  WithLp.toLp 2 fun j => p.q y j + psiTime (collectedPsi R) y j +
    diffFlux p.s p.d p.gs p.gd y j -
    diffFlux (raised p R k) (turned p R) (raisedG p R k) (turnedG p R) y j
def frozen (p : Profile N) (R : I → Packet N) :=
  pack (raised p R 0) (turned p R) (raisedG p R 0) (turnedG p R) (kicked p R 0)
def fee {m : I → ℝ} (σ : Schedule m) (C a : ℝ) (y : ST N) :=
  let e := a + (σ.n:ℝ)⁻¹
  C * (e + (lit σ).indicator (fun _ => peak σ + e / σ.ℓ) y)

lemma kicked_eval (p : Profile N) (R : I → Packet N) (k : ℝ) (y : ST N) (j) :
    kicked p R k y j = p.q y j + psiTime (collectedPsi R) y j +
      diffFlux p.s p.d p.gs p.gd y j -
      diffFlux (raised p R k) (turned p R) (raisedG p R k) (turnedG p R) y j := rfl

namespace Laid
variable (H : Laid P C δ σ R)
include H
lemma shape (i) : (R i).χ = (P.χ i).f := (H.one i).shape
lemma smooth (i) : (R i).Smooth := (H.one i).smooth
lemma reg_h (k : ℝ) : ContDiff ℝ 1 (lifted R k) := by
  have hc := shiftProfile_reg (Φ := collectedPhi R)
    (fun i => (collectedPhi_smooth H.smooth i).of_le 
      (show (2:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
  exact hc.comp (contDiff_id.prodMk contDiff_const)
lemma reg_z : ContDiff ℝ 2 (psiDiv (collectedPsi R)) :=
  psiDiv_C2 (fun i => (collectedPsi_smooth H.smooth i).of_le 
      (show (3:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top)))
lemma reg_a : ContDiff ℝ ∞ (collectedPsi R) :=
  contDiff_pi.mpr (collectedPsi_smooth H.smooth)
lemma reg_f : ContDiff ℝ ∞ (Function.uncurry (potential R)) := by
  have hc : ContDiff ℝ ∞ (collectedPhi R) := contDiff_pi.mpr (collectedPhi_smooth H.smooth)
  exact hc.comp (contDiff_snd.prodMk contDiff_fst)
lemma h_eq (k : ℝ) :
    (fun y => k + psiDiv (potential R k) y) = lifted R k := by
  funext y
  exact congrArg (k + ·) (Finset.sum_congr rfl fun i _ =>
    dbase_eq ((collectedPhi_smooth H.smooth i).of_le (by simp)) (axis i) y k)
lemma t_eq (k : ℝ) (y : ST N) (i : Fin (N+1)) :
    psiTime (potential R k) y i = shiftVector (collectedPhi R) (y,k) i :=
  dbase_eq ((collectedPhi_smooth H.smooth i).of_le (by simp)) _ _ _
lemma support (hy : y ∉ footprint P) :
    collectedPsi R y = 0 ∧ ∀ k, potential R k y = 0 := by
  obtain ⟨ha,hb⟩ := (collect_off H.shape hy).germ.self_of_nhds
  exact ⟨funext hb,fun k => funext (ha k)⟩
lemma slope (y : ST N) (k : ℝ) :
    |deriv (fun t => lifted R t y) k - 1| ≤ 1/2 := by
  change |kSlope (shiftProfile (collectedPhi R)) (y,k) - 1| ≤ 1/2
  by_cases hy : y ∈ footprint P
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    rw [(collect_single H.shape hi).slope k]
    obtain ⟨hl,hu⟩ := (H.one i).slope y (by rwa [H.shape]) k
    change |kSlope (R i).H (y,k) - 1| ≤ 1/2
    rw [abs_le]
    constructor <;> linarith
  rw [(collect_off H.shape hy).slope,zero_profile]
  simp [kSlope]
lemma quiet (hy : y ∈ footprint P) (ht : y ∉ lit σ) :
    |lifted R 0 y| + |psiDiv (collectedPsi R) y| ≤ C * (σ.n:ℝ)⁻¹ := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  have h := collect_single H.shape hi
  obtain ⟨hz,hh⟩ := (H.one i).silent y (by rwa [H.shape]) ht
  unfold lifted
  rw [h.profile,h.divergence]
  change |(R i).H (y,0)| + |(R i).Z y| ≤ _
  rwa [hh,abs_zero,zero_add]
lemma value (hy : y ∈ footprint P) {k : ℝ} (hk : |k| ≤ δ) :
    |turned p R y| + δ ≤ raised p R k y ∧ raised p R k y ≤ C ∧
    |raised p R k y - P.leadS σ y| ≤ C * (|k|+(σ.n:ℝ)⁻¹) ∧
    |turned p R y - P.leadD σ y| ≤ C * (|k|+(σ.n:ℝ)⁻¹) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  obtain ⟨hs,hd,_⟩ := leads_single σ hi
  have h := collect_single H.shape hi
  simp only [turned,raised,lifted,Pi.add_apply]
  rw [h.divergence,h.profile,hs,hd]
  exact (H.one i).values y (by rwa [H.shape]) k hk

lemma estimate (hy : y ∈ footprint P) {k : ℝ} (hk : |k| ≤ δ) (j) :
    |raisedG p R k y j - P.leadGS σ y j| ≤ fee σ C |k| y ∧
    |turnedG p R y j - P.leadGD σ y j| ≤ fee σ C |k| y ∧
    |kicked p R k y j - P.leadQ σ y j| ≤ fee σ C |k| y ∧
    |shiftVector (collectedPhi R) (y,k) j -
      (sumFlux (raised p R k) (turned p R) (raisedG p R k) (turnedG p R) y j -
        sumFlux p.s p.d p.gs p.gd y j)| ≤
      C * (|k| * |p.gs y j| + (σ.n:ℝ)⁻¹ + (lit σ).indicator (fun _ => peak σ) y) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  have h := collect_single H.shape hi
  obtain ⟨hs,hd,hq⟩ := (leads_single σ hi).2.2 j
  have ht : partialX (lifted R k) y j = kGrad (R i).H j (y,k) := h.gradS k j
  have hr : lifted R k y = (R i).H (y,k) := h.profile k
  simp only [kicked_eval,diffFlux,sumFlux,raised,turned,raisedG,turnedG,Pi.add_apply]
  rw [ht,hr,h.gradD,h.time,h.divergence,h.vector,hs,hd,hq]
  exact (H.one i).gradients y (by rwa [H.shape]) k hk j

lemma off (hy : y ∉ footprint P) :
    raised p R 0 y = p.s y ∧ turned p R y = p.d y ∧ kicked p R 0 y = p.q y ∧
    raisedG p R 0 y = p.gs y ∧ turnedG p R y = p.gd y := by
  have h := collect_off H.shape hy
  have ha : raised p R 0 y = p.s y := by
    simp only [raised,Pi.add_apply,lifted,h.profile,zero_profile,add_zero]
  have hb : turned p R y = p.d y := by
    simp only [turned,Pi.add_apply,h.divergence,zero_divergence,Pi.zero_apply,add_zero]
  have hc : raisedG p R 0 y = p.gs y := by
    funext j
    have ht : partialX (lifted R 0) y j = kGrad (shiftProfile (0 : LevelFlow N)) j (y,0) :=
      h.gradS 0 j
    simp only [raisedG,Pi.add_apply,ht,zero_profile]
    simp [kGrad,partialX]
  have hd : turnedG p R y = p.gd y := by
    funext j
    simp only [turnedG,Pi.add_apply,h.gradD,zero_divergence]
    simp [partialX]
  refine ⟨ha,hb,?_,hc,hd⟩
  ext j
  simp only [kicked_eval,diffFlux,ha,hb,hc,hd,h.time,zero_time,Pi.zero_apply,
    add_zero,add_sub_cancel_right]

lemma comparisons (y : ST N) :
    |raised p R 0 y - P.leadS σ y| ≤ C*(σ.n:ℝ)⁻¹ ∧
    |turned p R y - P.leadD σ y| ≤ C*(σ.n:ℝ)⁻¹ ∧
    ∀ j, |raisedG p R 0 y j - P.leadGS σ y j| ≤ fee σ C 0 y ∧
      |turnedG p R y j - P.leadGD σ y j| ≤ fee σ C 0 y ∧
      |kicked p R 0 y j - P.leadQ σ y j| ≤ fee σ C 0 y := by
  have hk : |(0:ℝ)| ≤ δ := by simpa using H.hd.le
  by_cases hy : y ∈ footprint P
  · obtain ⟨_,_,hs,hd⟩ := H.value hy hk
    rw [abs_zero,zero_add] at hs hd
    refine ⟨hs,hd,fun j => ?_⟩
    obtain ⟨h₁,h₂,h₃,_⟩ := H.estimate hy hk j
    rw [abs_zero] at h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨ha,hb,hc,hd,he⟩ := H.off hy
  obtain ⟨hs,hg,hq⟩ := leads_off σ hy
  have hC := zero_le_one.trans H.hc
  have hA := zero_le_one.trans (peak_layout P σ)
  have hℓ := σ.hl
  have hn : 0 ≤ fee σ C 0 y := by
    unfold fee
    dsimp only
    by_cases hl : y ∈ lit σ
    · rw [indicator_of_mem hl]; positivity
    · rw [indicator_of_notMem hl]; positivity
  rw [ha,hs,hb,hg,sub_self,sub_self,abs_zero]
  refine ⟨by positivity,by positivity,fun j => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hq j
  simp only [hc,hd,he,h₁,h₂,h₃,sub_self,abs_zero,and_self,hn]

end Laid
end CrossDiffusion.Parabolic.Compactness.Cell
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse FluxIteration.Pulse
variable {N : ℕ} {Ω : Set (E (N+1))} {I : Type} {p r : Profile N}
  {η ε δ κ C L : ℝ} {P : Layout Ω p η I} {σ : Schedule P.m}
  {R : I → Packet N} {y : ST N} {K : Set (ST N)}
variable [Fintype I]

lemma cut_buffer (P : Layout Ω p η I) (hi : Interior Ω p) (hd : 0 < δ) :
    Nonempty (P.Buffer δ) := by
  have hc := footprint_compact P
  have hk := footprint_inside P
  have hs := hi.s.mono hk
  obtain ⟨u,hu,hb⟩ := hc.exists_forall_le' hs
    (fun y hy => (abs_nonneg _).trans_lt (hi.pos y (hk hy)))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hs
  refine ⟨min u δ/2,max (2*B+2) 1,half_pos (lt_min hu hd),?_,le_max_right _ _,?_⟩
  · linarith [min_le_right u δ]
  · intro y _ hy
    have hle := (le_abs_self (p.s y)).trans (hB y hy)
    exact ⟨by linarith [(min_le_left u δ).trans (hb y hy)],
      (show 2*p.s y+2 ≤ 2*B+2 by linarith).trans (le_max_left _ _)⟩

lemma fee_int (hΩ : IsBoundedLipschitzDomain Ω) (σ : Schedule P.m) (C m : ℝ) :
    Integrable (fee (N := N) σ C m) (cyl Ω) := by
  have := cylinder_finite hΩ
  exact ((integrable_const _).add ((integrable_const _).indicator
    (lit_measurable N σ))).const_mul _

def eventCost (Ω : Set (E (N+1))) (C D t : ℝ) := C * (volume.real (spaceTime Ω 1)*t+D*(t+t))

lemma fee_control (hΩ : IsBoundedLipschitzDomain Ω) (σ : Schedule P.m)
    (hC : 1 ≤ C) {D t m : ℝ} (hD : 0 < D) (hm : 0 ≤ m)
    (hℓ : peak σ * σ.ℓ ≤ t) (hn : (σ.n:ℝ)⁻¹ ≤ t)
    (hl : (cyl Ω).real (lit σ) ≤ D * σ.ℓ) :
    (∫ y, fee σ C m y ∂cyl Ω) ≤ eventCost Ω C D (m+t) := by
  have := cylinder_finite hΩ
  have hA := zero_le_one.trans (peak_layout P σ)
  have hw := σ.hl
  let e := m + (σ.n:ℝ)⁻¹
  have he : 0 ≤ e := by unfold e; positivity
  let v := peak σ + e / σ.ℓ
  have hv : 0 ≤ v := by unfold v; positivity
  have he' : e ≤ m+t := add_le_add le_rfl hn
  have h₁ := (integrable_const (μ := cyl Ω) v).indicator (lit_measurable N σ)
  change (∫ y, C * (e + (lit σ).indicator (fun _ => v) y) ∂cyl Ω) ≤ _
  rw [integral_const_mul,integral_add (integrable_const _) h₁,integral_indicator (lit_measurable N σ),
    setIntegral_const,smul_eq_mul,setIntegral_const,smul_eq_mul]
  unfold eventCost
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (zero_le_one.trans hC)
  · exact mul_le_mul_of_nonneg_left he' measureReal_nonneg
  · refine (mul_le_mul_of_nonneg_right hl hv).trans ?_
    have heq : D * σ.ℓ * v = D*(peak σ*σ.ℓ+e) := by unfold v; field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left (add_le_add (hℓ.trans (le_add_of_nonneg_left hm)) he') hD.le

lemma fee_mono {m n : ℝ} (hC : 1 ≤ C) (hm : m ≤ n) (σ : Schedule P.m) (y : ST N) :
    fee σ C m y ≤ fee σ C n y := by
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm le_rfl) ?_)
    (zero_le_one.trans hC)
  by_cases hy : y ∈ lit σ
  · rw [indicator_of_mem hy,indicator_of_mem hy]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hm le_rfl) σ.hl.le)
  rw [indicator_of_notMem hy,indicator_of_notMem hy]

lemma cont_X {f : Field N} (hc : ContDiff ℝ 1 f) (j : Fin (N+1)) :
    Continuous (fun y => partialX f y j) :=
  (hc.continuous_fderiv (by simp)).clm_apply continuous_const

lemma cont_diff {s d : Field N} {g b : Vec N}
    (hs : ContinuousOn s K) (hd : ContinuousOn d K)
    (hg : ContinuousOn g K) (hb : ContinuousOn b K) (j : Fin (N+1)) :
    ContinuousOn (fun y => diffFlux s d g b y j) K :=
  ((continuousOn_const.sub (hs.div_const 2)).mul (continuousOn_pi.mp hb j)).add
    ((hd.mul (continuousOn_pi.mp hg j)).div_const _)

namespace Laid
variable (H : Laid P C δ σ R)
include H

lemma variable_grad {m : ℝ} {z : ST N → ℝ} (hz : ∀ y, |z y| ≤ m) (hm : m ≤ δ)
    (hy : y ∈ footprint P) (i) :
    |partialX (lifted R (z y)) y i - partialX (lifted R 0) y i| ≤ 2 * fee σ C m y := by
  have ha := ((H.estimate hy ((hz y).trans hm) i).1).trans (fee_mono H.hc (hz y) σ y)
  have h₀ : |(0:ℝ)| ≤ m := by rw [abs_zero]; exact (abs_nonneg _).trans (hz y)
  have hb := ((H.estimate hy (h₀.trans hm) i).1).trans (fee_mono H.hc h₀ σ y)
  simp only [raisedG,Pi.add_apply,abs_le] at ha hb
  rw [abs_le]
  constructor <;> linarith

lemma valid (hΩ : IsBoundedLipschitzDomain Ω) (hp : Valid Ω p) (hi : Interior Ω p)
    (hg : ContinuousOn p.gs (spaceTime Ω 1)) (hb : ContinuousOn p.gd (spaceTime Ω 1)) :
    Valid Ω (frozen p R) := by
  have hs : ContinuousOn (raised p R 0) (spaceTime Ω 1) :=
    hi.s.add (H.reg_h 0).continuous.continuousOn
  have hd : ContinuousOn (turned p R) (spaceTime Ω 1) :=
    hi.d.add H.reg_z.continuous.continuousOn
  have hG : ContinuousOn (raisedG p R 0) (spaceTime Ω 1) := by
    refine hg.add (continuousOn_pi.mpr fun j => ?_)
    exact (cont_X (H.reg_h 0) j).continuousOn
  have hB : ContinuousOn (turnedG p R) (spaceTime Ω 1) := by
    refine hb.add (continuousOn_pi.mpr fun j => ?_)
    exact (cont_X (H.reg_z.of_le (by norm_num)) j).continuousOn
  have hq : ContinuousOn (kicked p R 0) (spaceTime Ω 1) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (N+1) => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro j
    have hc : Continuous (fun y => psiTime (collectedPsi R) y j) :=
      ((collectedPsi_smooth H.smooth j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hj : ContinuousOn (fun y => p.q y j) (spaceTime Ω 1) :=
      (PiLp.continuous_apply 2 _ j).comp_continuousOn hi.q
    exact ((hj.add hc.continuousOn).add (cont_diff hi.s hi.d hg hb j)).sub
      (cont_diff hs hd hG hB j)
  have hgap : ∀ y ∈ spaceTime Ω 1, |turned p R y| < raised p R 0 y := by
    intro y hy
    by_cases h : y ∈ footprint P
    · exact (lt_add_of_pos_right _ H.hd).trans_le
        (H.value h (show |(0:ℝ)| ≤ δ by simpa using H.hd.le)).1
    rw [(H.off h).1,(H.off h).2.1]
    exact hi.pos y hy
  have hm := (space_open hΩ).measurableSet
  have hk := footprint_compact P
  have hsub := footprint_inside P
  refine pack_valid hΩ hs hd hq hgap (fun i => ?_) (fun i => ?_) ?_
  · exact integrable_modify hm hk hsub ((hp.approx.gradR.2 i).add (hp.approx.gradM.2 i))
      ((continuousOn_pi.mp hG i).mono hsub)
      (fun y hy => congrFun (H.off hy).2.2.2.1 i)
  · exact integrable_modify hm hk hsub ((hp.approx.gradR.2 i).sub (hp.approx.gradM.2 i))
      ((continuousOn_pi.mp hB i).mono hsub)
      (fun y hy => congrFun (H.off hy).2.2.2.2 i)
  · exact weighted_modify hm hk hsub (s := p.s) (q := p.q) hp.wgt
      (hs.mono hsub) (hq.mono hsub) (fun y hy => (abs_nonneg _).trans_lt (hgap y (hsub hy)))
      (fun y hy => ⟨(H.off hy).1,(H.off hy).2.2.1⟩)

lemma expand (hΩ : IsBoundedLipschitzDomain Ω) (hr : Valid Ω (frozen p R))
    (hn : C*(σ.n:ℝ)⁻¹ ≤ ε) (hfee : (∫ y, fee σ C 0 y ∂cyl Ω) ≤ ε) :
    P.Expansion δ σ ε (frozen p R) := by
  have hcost {a b : Field N} (h : ∀ y, |a y-b y| ≤ fee σ C 0 y) :
      cost (cyl Ω) a b ≤ ε := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (fee_int hΩ σ C 0) ?_).trans hfee
    exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using h y
  refine ⟨hr.approx,hr.int,hr.wgt,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [frozen,pack_s,pack_d,pack_gs,pack_gd,pack_q]
  · exact fun _ _ hy => ⟨(H.off hy).1,(H.off hy).2.1,(H.off hy).2.2.1⟩
  · exact Eventually.of_forall fun _ hy => (H.off hy).2.2.2
  · intro y _ hy
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (H.value hy
      (show |(0:ℝ)| ≤ δ by simpa using H.hd.le)).1
  · exact fun y _ => (H.comparisons y).1.trans hn
  · exact fun y _ => (H.comparisons y).2.1.trans hn
  · exact fun i => hcost fun y => ((H.comparisons y).2.2 i).2.2
  · exact fun i => hcost fun y => ((H.comparisons y).2.2 i).1
  · exact fun i => hcost fun y => ((H.comparisons y).2.2 i).2.1

end Laid
end CrossDiffusion.Parabolic.Compactness.Cell
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse FluxIteration.Pulse
variable {N : ℕ} {Ω : Set (E (N+1))} {I : Type} {p r : Profile N}
  {η ε δ κ C L : ℝ} {P : Layout Ω p η I} {σ : Schedule P.m}
  {R : I → Packet N} {y : ST N} {K : Set (ST N)}
def six (s d g b : ℝ) := ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
def bundle (p : Profile N) (y : ST N) (j : Fin (N+1)) :=
  six (p.s y) (p.d y) (p.gs y j) (p.gd y j)
def chg (p r : Profile N) (K : Set (ST N)) (j : Fin (N+1)) :=
  ∫ y in K, ‖bundle r y j - bundle p y j‖
def ent (p r : Profile N) (K : Set (ST N)) (t j : ℝ) :=
  ∫ x in {x | (x,t) ∈ K},
    |entVal ((r.s (x,t)+j*r.d (x,t))/2) - entVal ((p.s (x,t)+j*p.d (x,t))/2)|

lemma six_le {A : ℝ} (h : PointChange p r y A) (j) :
    ‖bundle r y j - bundle p y j‖ ≤ 4*A := by
  have h₀ := (abs_nonneg _).trans h.r_le
  have ha := abs_le.mp h.r_le
  have hb := abs_le.mp h.m_le
  have hc := abs_le.mp (h.gr j)
  have hd := abs_le.mp (h.gm j)
  have he := abs_le.mp (h.rm j)
  have hf := abs_le.mp (h.mr j)
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4*A)).mpr fun i => ?_
  fin_cases i <;> simp [bundle,six,Profile.s,Profile.d,Profile.gs,Profile.gd,abs_le] <;>
    constructor <;> linarith

lemma bill_limited {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Y K : Set X} (hm : MeasurableSet K) (he : K ⊆ Y) {f g : X → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hg : IntegrableOn g Y μ)
    (h : ∀ᵐ y ∂μ.restrict Y, f y ≤ g y) : (∫ y in K, f y ∂μ) ≤ ∫ y in Y, g y ∂μ := by
  have hn := h.mono fun y hy => (hf y).trans hy
  have hb := integral_mono_of_nonneg (Eventually.of_forall hf) hg.integrableOn
    (ae_restrict_of_ae (s := K) h)
  rw [Measure.restrict_restrict hm,inter_eq_self_of_subset_left he] at hb
  apply hb.trans
  have hl := setIntegral_le_integral (s := K) hg hn
  rwa [Measure.restrict_restrict hm,inter_eq_self_of_subset_left he] at hl

variable [Fintype I]

lemma total_change (H : P.Expansion δ σ ε r) (hΩ : IsBoundedLipschitzDomain Ω)
    (hp : Valid Ω p) (hi : Interior Ω p) (B : P.Buffer δ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (i) :
    chg p r (footprint P) i ≤ 4*P.changeBound σ B.C ε := by
  obtain ⟨hE,hE'⟩ := H.gradErr_le hΩ hp hi
  have hF := P.samples_int hΩ hi σ .expense
  have hL := oldSize_int hΩ hp
  have hI := hL.indicator (P.living_meas σ)
  have h₁ : Integrable (fun z => (1+ε)*P.samples σ .expense z + B.C*P.gradErr σ r z)
      (cyl Ω) := (hF.const_mul _).add (hE.const_mul _)
  have h₂ : Integrable (fun z => ε*oldSize p z +
      B.C*(P.living σ).indicator (oldSize p) z) (cyl Ω) :=
    (hL.const_mul _).add (hI.const_mul _)
  have h : Integrable (P.changeRate σ r ε B.C) (cyl Ω) := h₁.add h₂
  refine (bill_limited (footprint_compact P).measurableSet (footprint_inside P)
    (fun y => norm_nonneg _) (h.const_mul 4)
    ((H.change_point hΩ hi B he he').mono fun _ h => six_le h i)).trans ?_
  change (∫ z, 4 * P.changeRate σ r ε B.C z ∂cyl Ω) ≤ _
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold Layout.changeRate Layout.changeBound
  rw [integral_add h₁ h₂,integral_add (hF.const_mul _) (hE.const_mul _),
    integral_add (hL.const_mul _) (hI.const_mul _)]
  simp only [integral_const_mul,integral_indicator (P.living_meas σ)]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE'
    (zero_le_one.trans B.large))) le_rfl

lemma ent_one {Y : Set (E (N+1))} {u v : E (N+1) → ℝ} {F : E (N+1) → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hY : MeasurableSet Y) (hy : Y ⊆ Ω)
    (hF : IntegrableOn F Ω) (h₀ : ∀ x, 0 ≤ F x) (hB : (∫ x in Ω,F x) ≤ η/2)
    (he : 0 < ε) (hv : volume.real Ω * ε ≤ η/2)
    (hh : ∀ x ∈ Y, |entVal (u x)-entVal (v x)| ≤ F x + ε) :
    (∫ x in Y,|entVal (u x)-entVal (v x)|) ≤ η := by
  have hc : IntegrableOn (fun _ => ε) Ω := integrableOn_const hΩ.2.2.1.measure_lt_top.ne
  have hc' : IntegrableOn (fun x => F x+ε) Ω := hF.add hc
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (hc'.mono_set hy) ((ae_restrict_mem hY).mono hh)).trans ?_
  have h := setIntegral_mono_set hc' (Eventually.of_forall fun x => add_nonneg (h₀ x) he.le)
    (Eventually.of_forall fun _ h => hy h)
  refine h.trans ?_
  rw [integral_add hF hc,setIntegral_const, smul_eq_mul]
  linarith

lemma entropy_change (H : P.Expansion δ σ ε r) (hΩ : IsBoundedLipschitzDomain Ω)
    (hi : Interior Ω p) (B : P.Buffer δ) (hη : 0 < η) (he : ε ≤ 1)
    (hκ : 0 < κ) (hv : volume.real Ω * κ ≤ η/2)
    (hh : ∀ x ∈ Icc 0 B.C, ∀ y ∈ Icc 0 B.C, |x-y| ≤ ε → entVal x ≤ entVal y + κ)
    (t j : ℝ) (hj : |j| = 1) : ent p r (footprint P) t j ≤ η := by
  let Y := {x | (x,t) ∈ footprint P}
  have hY : MeasurableSet Y := (footprint_compact P).measurableSet.preimage
    (measurable_id.prodMk measurable_const)
  have hy : Y ⊆ Ω := fun _ h => (footprint_inside P h).1
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · obtain ⟨F,hF,hB,h₀,hH⟩ := H.charge hi hη he ht
    refine ent_one hΩ hY hy hF h₀ hB hκ hv ?_
    intro x hx
    have hxy := footprint_inside P hx
    have hb : |entVal (r.r (x,t)) - entVal (p.r (x,t))| ≤ F x+κ ∧
        |entVal (r.m (x,t)) - entVal (p.m (x,t))| ≤ F x+κ := by
      by_cases q : P.quiet σ (x,t)
      · obtain ⟨hp,hm,hr,hs⟩ := H.bounds hi B he hxy hx
        obtain ⟨ha,hb⟩ := H.quiet_close hxy q
        have h₁ := hh _ hr _ hp ha
        have h₂ := hh _ hp _ hr (by rwa [abs_sub_comm])
        have h₃ := hh _ hs _ hm hb
        have h₄ := hh _ hm _ hs (by rwa [abs_sub_comm])
        constructor <;> rw [abs_le] <;> constructor <;> linarith [h₀ x]
      obtain ⟨ha,hb,hc,hd⟩ := hH x (hy hx) q
      have he0 (u) : 0 ≤ entVal u := abs_nonneg _
      constructor <;> rw [abs_le] <;> constructor <;> linarith [he0 (r.r (x,t)),
        he0 (r.m (x,t)),he0 (p.r (x,t)),he0 (p.m (x,t))]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hj with e|e
    · have hx' (p : Profile N) : (p.s (x,t)+j*p.d (x,t))/2=p.r (x,t) := by
        rw [e,Profile.s,Profile.d]; ring
      simpa only [hx'] using hb.1
    · have hx' (p : Profile N) : (p.s (x,t)+j*p.d (x,t))/2=p.m (x,t) := by
        rw [e,Profile.s,Profile.d]; ring
      simpa only [hx'] using hb.2
  have hY' : {x | (x,t) ∈ footprint P} = ∅ :=
    eq_empty_of_forall_notMem fun _ hx => ht (footprint_inside P hx).2
  simp only [ent,hY',setIntegral_empty]
  exact hη.le
end CrossDiffusion.Parabolic.Compactness.Cell
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse FluxIteration.Pulse
variable {N : ℕ} {Ω : Set (E (N+1))} {I : Type} {p r : Profile N}
  {η ε δ κ C L : ℝ} {P : Layout Ω p η I} {σ : Schedule P.m}
  {R : I → Packet N} {y : ST N} {K : Set (ST N)}
def pulseShape (p r : Profile N) (K : Set (ST N)) (L δ ρ : ℝ) : Prop :=
  ∃ (a : Vec N) (f : ℝ → Vec N) (A : ℝ) (W : Set (ST N)) (h : ℝ → Field N),
    W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ A ∧ A^(2*(N+3))*volume.real W ≤ ρ ∧
    ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
    (∀ y ∉ K, a y = 0 ∧ ∀ k, f k y = 0) ∧
    (∀ k y, k + psiDiv (f k) y = h k y) ∧
    (∀ y k, |deriv (h · y) k - 1| ≤ 1/2) ∧
    (∀ y ∈ K, y ∉ W → |h 0 y|+|psiDiv a y| ≤ ρ) ∧
    (∀ y ∈ K, ∀ k, |k| ≤ δ →
      let u := p.s y + h k y
      |r.d y|+δ ≤ u ∧ u ≤ L ∧ ∀ i,
        |psiTime (f k) y i + sumFlux p.s p.d p.gs p.gd y i -
          sumFlux (p.s+h k) r.d (p.gs+partialX (h k)) r.gd y i| ≤
          L*(|k|+ρ+W.indicator (fun _ => A) y)) ∧
    (∀ z : ST N → ℝ, ∀ m, Measurable z → (∀ y, |z y| ≤ m) → m ≤ δ → ∀ i,
      (∫ y in K, |partialX (h (z y)) y i - partialX (h 0) y i|) ≤ L*(m+ρ)) ∧
    r.s = p.s+h 0 ∧ r.d = p.d+psiDiv a ∧ r.gs = p.gs+partialX (h 0) ∧
    r.gd = p.gd+partialX (psiDiv a) ∧
    r.q = (fun y => WithLp.toLp 2 (fun i => p.q y i + psiTime a y i +
      diffFlux p.s p.d p.gs p.gd y i - diffFlux r.s r.d r.gs r.gd y i))

def spanCost (Ω : Set (E (N+1))) (C D B : ℝ) :=
  max C (max (C*B) (2*eventCost Ω C D 1))

lemma fee_nonneg [Fintype I] (σ : Schedule P.m) (hC : 1 ≤ C)
    {m : ℝ} (hm : 0 ≤ m) (y : ST N) : 0 ≤ fee σ C m y := by
  have hA := zero_le_one.trans (peak_layout P σ)
  have hc := zero_le_one.trans hC
  have hℓ := σ.hl
  exact mul_nonneg hc (add_nonneg (by positivity) (indicator_nonneg
    (s := lit σ) (fun _ _ => by positivity) y))

lemma pressure_control {x y z a v t w C B ρ : ℝ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hz : 0 ≤ z) (ha : 0 ≤ a) (hr : 0 ≤ ρ)
    (hb : |v| ≤ B) (ht : t ≤ ρ)
    (h : |x - (y - w)| ≤ C*(z*|v|+t+a)) {L : ℝ} (hl : C*B ≤ L) :
    |x+w-y| ≤ L*(z+ρ+a) := by
  rw [show x+w-y = x-(y-w) by ring]
  have hc := zero_le_one.trans hC
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hb hz]) hc

variable [Fintype I]
lemma fee_restrict (hΩ : IsBoundedLipschitzDomain Ω) (hC : 1 ≤ C)
    {m : ℝ} (hm : 0 ≤ m) (σ : Schedule P.m) {f : Field N}
    (hf : ∀ y ∈ footprint P, |f y| ≤ 2 * fee σ C m y) :
    (∫ y in footprint P, |f y|) ≤ 2 * ∫ y, fee σ C m y ∂cyl Ω := by
  have hk := (footprint_compact P).measurableSet
  have hi := footprint_inside P
  have ht : IntegrableOn (fun y => 2 * fee σ C m y) (spaceTime Ω 1) :=
    (fee_int hΩ σ C m).const_mul 2
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (ht.mono_set hi) ((ae_restrict_mem hk).mono hf)).trans ?_
  rw [← integral_const_mul]
  exact setIntegral_mono_set ht (Eventually.of_forall fun y =>
    mul_nonneg zero_le_two (fee_nonneg σ hC hm y)) (Eventually.of_forall fun _ h => hi h)

lemma Laid.result (H : Laid P C δ σ R) (hΩ : IsBoundedLipschitzDomain Ω)
    {D B ρ : ℝ} (hD : 0 < D) (hB : 1 ≤ B)
    (hb : ∀ y ∈ footprint P, ∀ i, |p.gs y i| ≤ B)
    (hr : 0 < ρ) (hℓ : peak σ*σ.ℓ ≤ ρ) (hn : (σ.n:ℝ)⁻¹ ≤ ρ)
    (hC : C*(σ.n:ℝ)⁻¹ ≤ ρ)
    (hl : (cyl Ω).real (lit σ) ≤ D*σ.ℓ)
    (ha : peak σ^(2*(N+3))*(cyl Ω).real (lit σ) ≤ ρ) :
    pulseShape p (frozen p R) (footprint P) (spanCost Ω C D B) δ ρ := by
  let W := lit (N := N) σ ∩ footprint P
  have hA := peak_layout P σ
  have h₀ := zero_le_one.trans hA
  have hh : volume.real W ≤ (cyl Ω).real (lit σ) := by
    rw [cyl,measureReal_restrict_apply (lit_measurable N σ)]
    exact measureReal_mono (inter_subset_inter_right _ (footprint_inside P))
      ((measure_mono inter_subset_right).trans_lt
        (isFiniteMeasure_restrict.mp (cylinder_finite hΩ) |> lt_top_iff_ne_top.mpr)).ne
  refine ⟨collectedPsi R,potential R,peak σ,W,lifted R,
    inter_subset_right,(lit_measurable N σ).inter (footprint_compact P).measurableSet,hA,
    (mul_le_mul_of_nonneg_left hh (pow_nonneg h₀ _)).trans ha,H.reg_a,H.reg_f,
    fun _ h => H.support h,fun k => congrFun (H.h_eq k),H.slope,?_,?_,?_,?_⟩
  · intro y hy h
    exact (H.quiet hy (fun hl => h ⟨hl,hy⟩)).trans hC
  · intro y hy k hk
    obtain ⟨hgap,hu,_⟩ := H.value hy hk
    simp only [frozen,pack_d,pack_gd]
    refine ⟨hgap,hu.trans (le_max_left _ _),fun i => ?_⟩
    have he := (H.estimate hy hk i).2.2.2
    have hw : W.indicator (fun _ => peak σ) y = (lit σ).indicator (fun _ => peak σ) y := by
      by_cases hq : y ∈ lit σ <;> simp [W,hy,hq]
    rw [H.t_eq,hw]
    exact pressure_control H.hc hB (abs_nonneg k)
      (indicator_nonneg (s := lit σ) (fun _ _ => h₀) y) hr.le (hb y hy i) hn he
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro z m _ hz hm i
    have hm₀ := (abs_nonneg _).trans (hz 0)
    refine (fee_restrict (f := fun y => partialX (lifted R (z y)) y i -
      partialX (lifted R 0) y i) hΩ H.hc hm₀ σ
      (fun y hy => H.variable_grad hz hm hy i)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (fee_control hΩ σ H.hc hD hm₀ hℓ hn hl) zero_le_two).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity : 0 ≤ m+ρ))
    unfold eventCost
    exact le_of_eq (by ring)
  · simp only [frozen,pack_s,pack_d,pack_gs,pack_gd,pack_q]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end CrossDiffusion.Parabolic.Compactness.Cell
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse FluxIteration.Pulse
variable {N : ℕ} {Ω : Set (E (N+1))} {I : Type} {p r : Profile N}
  {η ε δ κ C L : ℝ} {P : Layout Ω p η I} {σ : Schedule P.m}
  {R : I → Packet N} {y : ST N} {K : Set (ST N)}
theorem tolerance_small {κ C ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), GoodTolerance κ C ε ν := by
  let _ : Fintype Gauge := ⟨{.weighted,.raw,.distant},by intro i; cases i <;> simp⟩
  unfold GoodTolerance
  apply eventually_all.mpr
  intro k
  have hK : IsCompact (ClosedCone κ C) := isCompact_Icc.prod isCompact_Icc
  have h := hK.uniformContinuousOn_of_continuous (k.cont continuous_fst.continuousOn
    continuous_snd.continuousOn (fun _ hx => hκ.trans_le hx.1.1))
  obtain ⟨d,hd,he⟩ := Metric.uniformContinuousOn_iff.mp h ν hν
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with ε hε
  intro x hx y hy h₁ h₂
  have hxy : dist x y < d := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact (max_le h₁ h₂).trans_lt hε
  rw [← Real.dist_eq]
  exact (he _ hx _ hy hxy).le

variable [Fintype I]

lemma small_cost (hΩ : IsBoundedLipschitzDomain Ω) (P : Layout Ω p η I)
    (hC : 1 ≤ C) (he : 0 < ε) :
    ∀ᶠ σ in refinePulse P.m,
      C*(σ.n:ℝ)⁻¹ ≤ ε ∧ (σ.n:ℝ)⁻¹ ≤ ε ∧ peak σ * σ.ℓ ≤ ε ∧
      peak σ^(2*(N+3))*(cyl Ω).real (lit σ) ≤ ε ∧
      (∫ y, fee σ C 0 y ∂cyl Ω) ≤ ε := by
  obtain ⟨D',hD',hd'⟩ := measure_bound hΩ 0 P.m_pos
  have hs : Tendsto (fun σ => peak σ * σ.ℓ) (refinePulse P.m) (𝓝 0) := by
    simpa only [pow_one] using (peak_power_limit (m := P.m) 1)
  have ha := (peak_power_limit (m := P.m) (2*(N+3))).const_mul D'
  have hn := (refine_inv P.m).const_mul C
  rw [mul_zero] at ha hn
  have hq : Continuous (eventCost Ω C D') := by unfold eventCost; fun_prop
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0, eventCost Ω C D' a ≤ ε :=
    mem_nhdsWithin_of_mem_nhds (hq.continuousAt.preimage_mem_nhds
      (ge_mem_nhds (show eventCost Ω C D' 0 < ε by simp [eventCost,he])))
  obtain ⟨a,ha₀,ha₁⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from
    self_mem_nhdsWithin).and hh).exists
  filter_upwards [hn.eventually (ge_mem_nhds he),
    (refine_inv P.m).eventually (ge_mem_nhds (lt_min he ha₀)),
    hs.eventually (ge_mem_nhds (lt_min he ha₀)),ha.eventually (ge_mem_nhds he)]
    with σ h₁ h₂ h₃ h₄
  have hb := zero_le_one.trans (peak_layout P σ)
  refine ⟨h₁,h₂.trans (min_le_left _ _),h₃.trans (min_le_left _ _),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (hd' σ) (pow_nonneg hb (2*(N+3)))).trans ?_
    rw [mul_left_comm]
    exact h₄
  · refine (fee_control hΩ σ hC hD' le_rfl (h₃.trans (min_le_right _ _))
      (h₂.trans (min_le_right _ _)) (hd' σ)).trans ?_
    rwa [zero_add]

lemma booked (hΩ : IsBoundedLipschitzDomain Ω)
    (hi : Regular Ω p) (hp : Valid Ω p)
    (hg : ContinuousOn p.gs (spaceTime Ω 1)) (hb : ContinuousOn p.gd (spaceTime Ω 1))
    (hη : 0 < η) (hf : P.Fine (η/4)) :
    ∃ L δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ∃ r,
      pulseShape p r (footprint P) L δ ρ ∧
      (∀ t j : ℝ, |j| = 1 → ent p r (footprint P) t j ≤ η) ∧
      P.Priced r η ∧ ∀ i, chg p r (footprint P) i ≤ 4*(P.due .expense+η) := by
  obtain ⟨C,δ,hC,hd,hσ⟩ := (site_trials hi P).uniform
  obtain ⟨B⟩ := cut_buffer P hi.toInterior hd
  obtain ⟨D,hD,hmeas⟩ := measure_bound hΩ 0 P.m_pos
  obtain ⟨b,_,hbound⟩ := hi.gs (footprint P) (footprint_compact P) (footprint_inside P)
  refine ⟨spanCost Ω C D (max b 1),δ,hd,?_⟩
  intro ρ hρ
  obtain ⟨u,hu,hu'⟩ := entVal_budget Ω hη
  obtain ⟨d,hd',hcont⟩ := entVal_uniform B.C hu
  have epos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨ν,hν,hν'⟩ :=
    (epos.and (P.drift_fine hΩ hp hi.toInterior hη (extraWeight B.κ))).exists
  have elow {t : ℝ} (ht : 0 < t) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ t :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ht)
  obtain ⟨ε,hε,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (epos.and ((elow zero_lt_one).and
    ((elow B.small).and ((elow hd').and ((tolerance_small (C := B.C) B.small hν).and
      (hν'.and (P.change_fine hΩ hp hi.toInterior hη B.C))))))).exists
  have : NeBot (refinePulse P.m) := schedules_exist P.m_pos
  obtain ⟨S,hs,hD',hC',⟨hN,_,_,_,hf₀⟩,⟨hN',hn',hℓ,ha,_⟩,R,hR⟩ :=
    ((P.samples_near hΩ hi.toInterior (show 0 < η/4 by positivity)).and
      (h₅.and (h₆.and ((small_cost hΩ P hC hε).and
      ((small_cost hΩ P hC hρ).and hσ))))).exists
  have h : Laid P C δ S R := ⟨hC,hd,hR⟩
  have hr := h.valid hΩ hp hi.toInterior hg hb
  have H := h.expand hΩ hr hN hf₀
  refine ⟨frozen p R,h.result hΩ hD (le_max_right _ _)
    (fun y hy i => (hbound y hy i).trans (le_max_left _ _)) hρ hℓ hn' hN' (hmeas S) ha,
    entropy_change H hΩ hi.toInterior B hη h₁ hu hu'
      (fun x hx y hy hxy => hcont x hx y hy (hxy.trans h₃)),
    H.priced hΩ hp hi.toInterior hr B h₁ h₂ hν.le h₄ hf hD' hs,?_⟩
  intro i
  refine (total_change H hΩ hp hi.toInterior B hε.le h₁ i).trans ?_
  have hadj := (abs_le.mp (hf.mean .expense)).2
  linarith

end CrossDiffusion.Parabolic.Compactness.Cell
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness.Cell
open TravellingCell FluxIteration FluxIteration.TimePulse FluxIteration.Pulse
variable {N : ℕ} {Ω : Set (E (N+1))} {I : Type} {p r : Profile N}
  {η ε δ κ C L : ℝ} {P : Layout Ω p η I} {σ : Schedule P.m}
  {R : I → Packet N} {y : ST N} {K : Set (ST N)}
theorem collect_payment (hΩ : IsBoundedLipschitzDomain Ω)
    (hi : Regular Ω p) (hp : Valid Ω p) (hg : ContinuousOn p.gs (spaceTime Ω 1))
    (hb : ContinuousOn p.gd (spaceTime Ω 1))
    (hη : 0 < η) {U : I → Set (ST N)} {w : I → Pulse N}
    (hs : ∀ i, Site Ω p η (w i) (U i)) (D : Cores U) :
    ∃ (K : Set (ST N)) (L δ : ℝ), IsCompact K ∧ K ⊆ spaceTime Ω 1 ∧
      0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ∃ r,
      pulseShape p r K L δ ρ ∧
      (∀ t j : ℝ, |j| = 1 → ent p r K t j ≤ η) ∧
      weighted Ω r ≤ weighted Ω p + FluxIteration.bill Ω D (prices p w).deltaJ + η ∧
      |amount Ω r-amount Ω p| ≤ FluxIteration.bill Ω D (prices p w).diffL + η ∧
      distant Ω r ≤ (∫ z in D.joinᶜ, p.B z ∂cyl Ω) +
        FluxIteration.bill Ω D (prices p w).newB + η ∧
      ∀ i, chg p r K i ≤ 4*(FluxIteration.bill Ω D (prices p w).expense+η) := by
  obtain ⟨J,jI,P,hF,hbill⟩ := fitted_layout hΩ hi.toInterior hs D (show 0 < η/4 by positivity)
  obtain ⟨L,δ,hd,h⟩ := booked hΩ hi hp hg hb hη hF
  refine ⟨footprint P,L,δ,footprint_compact P,footprint_inside P,hd,?_⟩
  intro ρ hρ
  obtain ⟨r,hr,hent,hp',hc⟩ := h ρ hρ
  have h₁ := hp'.weighted_le hp hi.toInterior
  have h₂ := hp'.amount_le hp hi.toInterior
  have h₃ := hp'.distant_le hi.toInterior
  rw [hbill] at h₁ h₂
  rw [← P.invoiceC,hbill] at hc
  have hrem : P.removed .distant = ∫ z in D.join, p.B z ∂cyl Ω := by
    rw [Layout.removed,hbill,FluxIteration.bill]
    simp only [Gauge.densityB]
    exact D.sum hp.intB
  have hcomp : distant Ω p - P.removed .distant = ∫ z in D.joinᶜ, p.B z ∂cyl Ω := by
    rw [hrem,← p.integralB,sub_eq_iff_eq_add]
    exact (integral_add_compl D.meas hp.intB).symm.trans (add_comm _ _)
  rw [hcomp,hbill] at h₃
  exact ⟨r,hr,hent,h₁,h₂,h₃,hc⟩

def earn (Ω : Set (E (N+1))) (p : Profile N) (ε : ℝ) (l : Bool) : Prop :=
  ∃ (K : Set (ST N)) (L δ : ℝ), IsCompact K ∧ K ⊆ spaceTime Ω 1 ∧
    0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ∃ r,
    pulseShape p r K L δ ρ ∧
    (∀ t j : ℝ, |j| = 1 → ent p r K t j ≤ ε) ∧
    weighted Ω r ≤ weighted Ω p + ε -
      (if l then 0 else 10^(-16:ℤ)*(amount Ω p-distant Ω p)) ∧
    (l=true → |amount Ω r-amount Ω p| + distant Ω r ≤ ε) ∧
    ∀ i, chg p r K i ≤ ε+if l then 0 else 64*amount Ω p

theorem fast_earn (hΩ : IsBoundedLipschitzDomain Ω)
    (hi : Regular Ω p) (hp : Valid Ω p) (hg : ContinuousOn p.gs (spaceTime Ω 1))
    (hb : ContinuousOn p.gd (spaceTime Ω 1)) (he : 0 < ε) : earn Ω p ε true := by
  have hl := amount_nonneg Ω p
  let α := ε / (8*(1+amount Ω p))
  have hα : 0 < α := by unfold α; positivity
  have hrel : α*(8*(1+amount Ω p)) = ε := div_mul_cancel₀ _ (by positivity)
  let I := {z : ST N // z ∈ spaceTime Ω 1 ∧ p.q z ≠ 0}
  choose w U hh using fun i : I => site_fast hΩ hi.toInterior fast_existence hα hα i.2.1 i.2.2
  obtain ⟨D,hD⟩ := capture_fast hΩ hp (fun i => (hh i).1.op)
    (fun z hz hq => mem_iUnion.mpr ⟨⟨z,hz,hq⟩,(hh ⟨z,hz,hq⟩).2.1⟩) hα
  obtain ⟨j,l,b,c⟩ := local_prices hi.toInterior (fun i => (hh i).1)
  obtain ⟨K,L,δ,hk,hs,hd,hr⟩ := collect_payment hΩ hi hp hg hb hα (fun i => (hh i).1) D
  refine ⟨K,L,δ,hk,hs,hd,?_⟩
  intro ρ hρ
  obtain ⟨r,ha,hen,hj,hl',hb',hc⟩ := hr ρ hρ
  have J := bill_cap D j hα.le (fun i z hz => ((hh i).2.2 z hz).1) hp
  have M := bill_cap D l hα.le (fun i z hz => ((hh i).2.2 z hz).2.1) hp
  have B := bill_cap D b hα.le (fun i z hz => ((hh i).2.2 z hz).2.2.1) hp
  have A := bill_cap D c hα.le (fun i z hz => ((hh i).2.2 z hz).2.2.2) hp
  have hh₀ := mul_nonneg hα.le hl
  refine ⟨r,ha,fun t a h => (hen t a h).trans ?_,?_,fun _ => ?_,fun i => (hc i).trans ?_⟩
  · linarith only [hα,hrel,hh₀]
  · simp only [if_true,sub_zero]
    linarith only [hα,hrel,hh₀,hj,J]
  · linarith only [hα,hrel,hh₀,hl',hb',hD,M,B]
  · simp only [if_true,add_zero]
    linarith only [hα,hrel,hh₀,A]

theorem mid_earn (hΩ : IsBoundedLipschitzDomain Ω)
    (hi : Regular Ω p) (hp : Valid Ω p) (hg : ContinuousOn p.gs (spaceTime Ω 1))
    (hb : ContinuousOn p.gd (spaceTime Ω 1)) (he : 0 < ε) : earn Ω p ε false := by
  have hl := amount_nonneg Ω p
  let α := ε / 8
  have hα : 0 < α := by unfold α; positivity
  have hrel : α*8 = ε := by unfold α; ring
  let I := {z : ST N // z ∈ spaceTime Ω 1 ∧ p.central z}
  choose w U hh using fun i : I => site_mid hΩ hi.toInterior hα i.2.1 i.2.2
  obtain ⟨D,hD⟩ := capture_moderate hΩ hp (fun i => (hh i).1.op)
    (fun z hz hq => mem_iUnion.mpr ⟨⟨z,hz,hq⟩,(hh ⟨z,hz,hq⟩).2.1⟩) hα
  obtain ⟨j,_,_,c⟩ := local_prices hi.toInterior (fun i => (hh i).1)
  obtain ⟨K,L,δ,hk,hs,hd,hr⟩ := collect_payment hΩ hi hp hg hb hα (fun i => (hh i).1) D
  refine ⟨K,L,δ,hk,hs,hd,?_⟩
  intro ρ hρ
  obtain ⟨r,ha,hen,hj,_,_,hc⟩ := hr ρ hρ
  have J := bill_le D j (fun i z hz => ((hh i).2.2 z hz).1) hp
  have A := bill_cap D c (by norm_num : (0:ℝ) ≤ 4) (fun i z hz => ((hh i).2.2 z hz).2) hp
  have hn : 0 ≤ ∫ z in D.join, p.L z ∂cyl Ω := integral_nonneg fun _ => norm_nonneg _
  refine ⟨r,ha,fun t a h => (hen t a h).trans ?_,?_,by simp,fun i => (hc i).trans ?_⟩
  · linarith only [hα,hrel]
  · simp only [Bool.false_eq_true,if_false]
    norm_num [coneGain] at J ⊢
    linarith only [hα,hrel,hj,J,hD,hn]
  · simp only [Bool.false_eq_true,if_false]
    linarith only [hα,hrel,hl,A]

end CrossDiffusion.Parabolic.Compactness.Cell
end
open MeasureTheory Set
open OMA.S_arxiv_2304_04329
open FluxIteration CrossDiffusion.Parabolic.Compactness.Cell

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_arxiv_2304_04329_R1_H2_R1.H1 := by
  intro N Ω hΩ
  dsimp only
  intro s d g b q hpos hc hl hj hg ε l hε
  obtain ⟨hp,hi,hs,hb⟩ := input_regular hΩ hpos hc hl hj hg
  have h : earn Ω (pack s d g b q) ε l := by
    cases l
    · exact mid_earn hΩ hi hp hs hb hε
    · exact fast_earn hΩ hi hp hs hb hε
  obtain ⟨K,L,δ,hK,hKY,hδ,h⟩ := h
  refine ⟨K,L,δ,hK,hKY,hδ,?_⟩
  intro ρ hρ
  obtain ⟨r,hshape,hen,hJ,hfast,hchange⟩ := h ρ hρ
  obtain ⟨a,f,A,W,H,hW,hM,hA,hsmall,hα,hf,hoff,hlevel,hder,hquiet,hval,hvar,
    hS,hD,hG,hB,hQ⟩ := hshape
  have hlev : (fun k y => k+psiDiv (f k) y) = H := funext (fun k => funext (hlevel k))
  subst H
  simp only [pack_s,pack_d,pack_gs,pack_gd,pack_q] at hS hD hG hB hQ hval
  have hres : r.q = (fun y => WithLp.toLp 2 fun i =>
      q y i + psiTime a y i +
      ((1+(-(s y))/2)*b y i - (-(d y))*g y i/2) -
      ((1+(-(r.s y))/2)*r.gd y i - (-(r.d y))*r.gs y i/2)) := by
    rw [hQ]
    funext y
    refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
    unfold diffFlux
    ring
  have hbill : amount Ω (pack s d g b q) - distant Ω (pack s d g b q) =
      ∫ y in spaceTime Ω 1, ‖q y‖ - outside (d y/s y)*(extraWeight (s y)*‖q y‖) := by
    rw [← (pack s d g b q).integralB]
    change (∫ y, (pack s d g b q).L y ∂cyl Ω) - _ = _
    rw [← integral_sub hp.intL hp.intB]
    simp only [Profile.B,Profile.J,Profile.L,pack_s,pack_d,pack_q]
  rw [hbill] at hJ
  simp only [weighted,hres,hS,hD,hB,hG,pack_s,pack_q] at hJ
  rw [← r.integralB] at hfast
  simp only [amount,Profile.B,Profile.J,Profile.L,hres,hS,hD,hB,hG,pack_q] at hfast
  simp only [ent,pack_s,pack_d,hS,hD] at hen
  simp only [chg,bundle,pack_s,pack_d,pack_gs,pack_gd,hS,hD,hG,hB,amount,pack_q] at hchange
  simp only [sumFlux,hD,hB] at hval
  exact ⟨a,f,A,W,hW,hM,hA,hsmall,hα,hf,hoff,hder,hquiet,hval,hen,hvar,hJ,hfast,hchange⟩
