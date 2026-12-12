import OMAReductions.R_erdos_689_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain. -/

section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun
structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)
abbrev W21 := W1 2 ℂ
section lemmas
lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const
end lemmas
namespace CS
variable {f : CS n E} {R x v : ℝ}
instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun
instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩
def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2
instance : Neg (CS n E) where neg := neg
@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl
def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩
instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul
@[simp] lemma smul_apply : (R • f) x = R • f x := rfl
lemma continuous (f : CS n E) : Continuous f := f.h1.continuous
noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv
lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt
end CS
namespace trunc
end trunc
namespace W1
instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun
lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous
lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)
lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]
noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)
lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt
def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)
instance : Sub (W1 n E) where sub := sub
lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)
noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz
end W1
namespace W21
variable {f : W21}
noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)
noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun
noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz
def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv
instance : Coe (CS 2 ℂ) W21 where coe := ofCS2
instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩
instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f
lemma hf (f : W21) : Integrable f := f.integrable zero_le_two
end W21
end

section
open Complex Set Topology
open scoped Interval
variable {z w : ℂ} {c : ℝ}
namespace Rectangle
lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]
end Rectangle
@[simp] theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl
@[simp] theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl
end

section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im
theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module
def HasSimplePolesOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z
lemma HasSimplePolesOn.mono {f : ℂ → ℂ} {s t : Set ℂ}
    (h : HasSimplePolesOn f t) (hst : s ⊆ t) : HasSimplePolesOn f s := by
  intro z hz
  exact h z (hst hz)
end

section
open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate
variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]
instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)
lemma continuous_multiplicative_ofAdd : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩
lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf
section nabla
variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}
end nabla
lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith
variable (f x) in
@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl
local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩
theorem set_integral_ofReal {f : ℝ → ℝ} {s : Set ℝ} : ∫ x in s, (f x : ℂ) = ∫ x in s, f x :=
  integral_ofReal
section auto_cheby
variable {f : ℕ → ℝ}
end auto_cheby
end

section
section SWShims
open ArithmeticFunction Complex
end SWShims
open DirichletCharacter Complex
set_option maxHeartbeats 1000000 in
lemma LFunctionTrivChar_ne_zero_of_one_lt {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 1 < σ) :
    LFunctionTrivChar N (σ : ℂ) ≠ 0 := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  rw [show LFunctionTrivChar N (σ : ℂ) = (1 : DirichletCharacter ℂ N).LFunction (σ : ℂ) from rfl,
    DirichletCharacter.LFunction_eq_LSeries _ hs]
  exact LSeries_ne_zero_of_one_lt_re _ hs
set_option maxHeartbeats 1000000 in
lemma g_bounded (N : ℕ) [NeZero N] : ∃ K : ℝ, ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
    ‖-deriv (LFunctionTrivChar₁ N) (σ : ℂ) / LFunctionTrivChar₁ N (σ : ℂ)‖ ≤ K := by
  have hcont := continuousOn_neg_logDeriv_LFunctionTrivChar₁ N
  set S : Set ℂ := (fun σ : ℝ => (σ : ℂ)) '' Set.Icc 1 2 with hS
  have hcompact : IsCompact S := (isCompact_Icc).image (by fun_prop)
  have hsub : S ⊆ {s | s = 1 ∨ LFunctionTrivChar N s ≠ 0} := by
    rintro s ⟨σ, hσ, rfl⟩
    rcases eq_or_lt_of_le hσ.1 with h1 | h1
    · left; rw [← h1]; norm_num
    · exact Or.inr (LFunctionTrivChar_ne_zero_of_one_lt h1)
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn (hcont.mono hsub)
  exact ⟨K, fun σ h1 h2 => hK _ ⟨σ, ⟨h1, h2⟩, rfl⟩⟩
set_option maxHeartbeats 1000000 in
open scoped ArithmeticFunction in
lemma twist_eq_pole_plus_g {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 1 < σ) :
    LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ)
      = 1 / ((σ : ℂ) - 1)
        + (-deriv (LFunctionTrivChar₁ N) (σ : ℂ) / LFunctionTrivChar₁ N (σ : ℂ)) := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : (σ : ℂ) ≠ 1 := by exact_mod_cast ne_of_gt hσ
  have hs1' : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero_of_ne hs1
  have hLne : LFunctionTrivChar N (σ : ℂ) ≠ 0 := LFunctionTrivChar_ne_zero_of_one_lt hσ
  have htwist : LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ)
      = -deriv (LFunctionTrivChar N) (σ : ℂ) / LFunctionTrivChar N (σ : ℂ) := by
    rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq _ hs,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hs,
      ← DirichletCharacter.LFunction_eq_LSeries _ hs]
  rw [htwist]
  have hup : LFunctionTrivChar₁ N (σ : ℂ) = ((σ : ℂ) - 1) * LFunctionTrivChar N (σ : ℂ) := by
    rw [LFunctionTrivChar₁, Function.update_of_ne hs1]
  have hd : deriv (LFunctionTrivChar₁ N) (σ : ℂ)
      = ((σ : ℂ) - 1) * deriv (LFunctionTrivChar N) (σ : ℂ) + LFunctionTrivChar N (σ : ℂ) :=
    deriv_LFunctionTrivChar₁_apply_of_ne_one N hs1
  rw [hup, hd]; field_simp; ring
set_option maxHeartbeats 1000000 in
open scoped ArithmeticFunction in
lemma pole_bound (N : ℕ) [NeZero N] : ∃ K : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ)).re ≤ 1 / (σ - 1) + K := by
  obtain ⟨K, hK⟩ := g_bounded N
  refine ⟨K, fun σ hσ1 hσ2 => ?_⟩
  rw [twist_eq_pole_plus_g hσ1, Complex.add_re]
  have h1 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show ((σ : ℂ) - 1) = (((σ - 1 : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_one,
      ← Complex.ofReal_div]
    exact Complex.ofReal_re _
  rw [h1]
  have h2 : (-deriv (LFunctionTrivChar₁ N) (σ : ℂ) / LFunctionTrivChar₁ N (σ : ℂ)).re ≤ K :=
    le_trans (Complex.re_le_norm _) (hK σ (le_of_lt hσ1) hσ2)
  linarith
set_option maxHeartbeats 1000000 in
open ArithmeticFunction Complex in
open scoped ArithmeticFunction in
theorem twist_re_le_uniform : ∃ K : ℝ, ∀ (N : ℕ) [NeZero N],
    ∀ (χ : DirichletCharacter ℂ N), ∀ t σ : ℝ, 1 < σ → σ ≤ 2 →
    (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + t * I)).re ≤ 1 / (σ - 1) + K := by
  obtain ⟨K, hK⟩ := pole_bound 1
  refine ⟨K, fun N _ χ t σ hσ1 hσ2 => ?_⟩
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hsre : s.re = σ := by
    rw [hs]
    simp
  have hσre : 1 < s.re := by rw [hsre]; exact hσ1
  have hsumΛ : LSeriesSummable ((fun n : ℕ ↦ (Λ n : ℂ))) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσre
  have hsumχ : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) s :=
    DirichletCharacter.LSeriesSummable_mul _ hsumΛ
  have hσre1 : 1 < ((σ : ℂ)).re := by simpa using hσ1
  have hsumΛσ : LSeriesSummable ((fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσre1
  have hsum1 : LSeriesSummable ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_mul _ hsumΛσ

  have hpt : ∀ n : ℕ, (LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) s n).re
      ≤ (LSeries.term ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ) n).re := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [LSeries.term_zero, LSeries.term_zero]
    have hne : n ≠ 0 := hn0.ne'
    rw [LSeries.term_of_ne_zero hne, LSeries.term_of_ne_zero hne]
    have hnormpow : ‖((n : ℂ)) ^ s‖ = (n : ℝ) ^ σ := by
      rw [Complex.norm_natCast_cpow_of_pos hn0, hsre]
    have hpow1 : ((n : ℂ)) ^ ((σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [show ((n : ℂ)) = (((n : ℝ)) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have h1app : ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) n = ((Λ n : ℝ) : ℂ) := by
      show (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * ((Λ n : ℝ) : ℂ) = _
      have h1 : ((n : ZMod 1)) = 1 := Subsingleton.elim _ _
      rw [h1, MulChar.map_one, one_mul]
    calc ((((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) n) / ((n : ℂ)) ^ s).re
        ≤ ‖((((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) n) / ((n : ℂ)) ^ s)‖ := Complex.re_le_norm _
      _ = ‖((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) n‖ / (n : ℝ) ^ σ := by rw [norm_div, hnormpow]
      _ ≤ Λ n / (n : ℝ) ^ σ := by
          apply div_le_div_of_nonneg_right _
            (Real.rpow_pos_of_pos (show (0:ℝ) < (n:ℝ) by exact_mod_cast hn0) σ).le
          show ‖χ (n : ZMod N) * ((Λ n : ℝ) : ℂ)‖ ≤ Λ n
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc ‖χ ((n : ZMod N))‖ * Λ n ≤ 1 * Λ n := by
                apply mul_le_mul_of_nonneg_right (χ.norm_le_one _)
                  ArithmeticFunction.vonMangoldt_nonneg
            _ = Λ n := one_mul _
      _ = (((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) n / ((n : ℂ)) ^ ((σ : ℂ))).re := by
          rw [h1app, hpow1]
          rw [show (((Λ n : ℝ)) : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)
              = (((Λ n / (n : ℝ) ^ σ : ℝ)) : ℂ) by push_cast; ring]
          rw [Complex.ofReal_re]

  have hre1 : (LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ)).re
      = ∑' n, (LSeries.term ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ) n).re :=
    ((Complex.hasSum_re hsum1.hasSum).tsum_eq).symm
  have hreχ : (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) s).re
      = ∑' n, (LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) s n).re :=
    ((Complex.hasSum_re hsumχ.hasSum).tsum_eq).symm
  calc (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + t * I)).re
      = ∑' n, (LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) s n).re := hreχ
    _ ≤ ∑' n, (LSeries.term ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ) n).re := by
        apply Summable.tsum_mono
        · exact (Complex.hasSum_re hsumχ.hasSum).summable
        · exact (Complex.hasSum_re hsum1.hasSum).summable
        · intro n
          exact hpt n
    _ = (LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ)).re := hre1.symm
    _ ≤ 1 / (σ - 1) + K := hK σ hσ1 hσ2
set_option maxHeartbeats 1000000 in
open Finset in
lemma char_range_period (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∑ j ∈ Finset.range N, χ ((j : ZMod N)) = 0 := by
  have hbij : ∑ j ∈ Finset.range N, χ ((j : ZMod N)) = ∑ a : ZMod N, χ a := by
    apply Finset.sum_nbij' (i := fun j : ℕ => ((j : ZMod N))) (j := fun a : ZMod N => a.val)
    · intro j _
      exact Finset.mem_univ _
    · intro a _
      rw [Finset.mem_range]
      exact ZMod.val_lt a
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ZMod.val_natCast_of_lt hj
    · intro a _
      exact ZMod.natCast_rightInverse a
    · intro j _
      rfl
  rw [hbij]
  exact MulChar.sum_eq_zero_of_ne_one hχ
set_option maxHeartbeats 1000000 in
open Finset in
lemma char_partial_sum_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (x : ℕ) : ‖∑ n ∈ Finset.range x, χ ((n : ZMod N))‖ ≤ N := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)

  have hfull : ∀ k : ℕ, ∑ n ∈ Finset.range (N * k), χ ((n : ZMod N)) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      have hshift : ∀ j : ℕ, χ (((N * k + j : ℕ) : ZMod N)) = χ ((j : ZMod N)) := by
        intro j
        congr 1
        push_cast
        simp [ZMod.natCast_self]
      rw [Finset.sum_congr rfl (fun j _ => hshift j)]
      exact char_range_period N χ hχ

  have hsplit : ∑ n ∈ Finset.range x, χ ((n : ZMod N))
      = ∑ n ∈ Finset.range (N * (x / N) + x % N), χ ((n : ZMod N)) := by
    rw [Nat.div_add_mod]
  rw [hsplit, Finset.sum_range_add, hfull, zero_add]
  have hshift : ∀ j : ℕ, χ (((N * (x / N) + j : ℕ) : ZMod N)) = χ ((j : ZMod N)) := by
    intro j
    congr 1
    push_cast
    simp [ZMod.natCast_self]
  rw [Finset.sum_congr rfl (fun j _ => hshift j)]
  calc ‖∑ j ∈ Finset.range (x % N), χ ((j : ZMod N))‖
      ≤ ∑ j ∈ Finset.range (x % N), ‖χ ((j : ZMod N))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (x % N), 1 :=
        Finset.sum_le_sum (fun j _ => χ.norm_le_one _)
    _ = ((x % N : ℕ) : ℝ) := by simp
    _ ≤ N := by
        have h := (Nat.mod_lt x hN0).le
        exact_mod_cast h
set_option maxHeartbeats 1000000 in
open intervalIntegral in
lemma cpow_diff_kernel_bound (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hσ : 0 < s.re) :
    ‖((n : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s)‖
      ≤ (‖s‖ / s.re) * ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hab : (n:ℝ) ≤ ((n+1 : ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
  have h0notin : (0:ℝ) ∉ Set.uIcc ((n:ℝ)) (((n+1 : ℕ)):ℝ) := by
    rw [Set.uIcc_of_le hab]
    intro h0
    rw [Set.mem_Icc] at h0
    linarith [h0.1]

  have hr : (-s - 1 : ℂ) ≠ -1 := by
    intro h
    apply hs0
    have : -s = 0 := by linear_combination h
    linear_combination -this
  have hint := integral_cpow (a := (n:ℝ)) (b := ((n+1 : ℕ):ℝ)) (r := -s - 1)
    (Or.inr ⟨hr, h0notin⟩)
  have hexp : (-s - 1 : ℂ) + 1 = -s := by ring
  rw [hexp] at hint
  have hFTC : ((n : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s)
      = s * ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ((x:ℂ)) ^ (-s - 1) := by
    rw [hint]
    have hcast1 : (((n:ℝ)) : ℂ) = ((n : ℕ) : ℂ) := by push_cast; rfl
    have hcast2 : ((((n+1 : ℕ)):ℝ) : ℂ) = (((n+1) : ℕ) : ℂ) := by push_cast; rfl
    rw [hcast1, hcast2]
    field_simp
    ring
  rw [hFTC, norm_mul]

  have hnorm_int : ‖∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ((x:ℂ)) ^ (-s - 1)‖
      ≤ ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), x ^ (-s.re - 1) := by
    have h1 : ‖∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ((x:ℂ)) ^ (-s - 1)‖
        ≤ ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ‖((x:ℂ)) ^ (-s - 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2 : ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ‖((x:ℂ)) ^ (-s - 1)‖
        = ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), x ^ (-s.re - 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      dsimp only
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      norm_num
    linarith [h1, h2.le, h2.ge]
  have hreal : ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), x ^ (-s.re - 1)
      = ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re := by
    have hrne : (-s.re - 1 : ℝ) ≠ -1 := by
      intro h
      have : s.re = 0 := by linarith
      linarith
    have h := integral_rpow (a := (n:ℝ)) (b := ((n+1 : ℕ):ℝ)) (r := -s.re - 1)
      (Or.inr ⟨hrne, h0notin⟩)
    rw [show (-s.re - 1 : ℝ) + 1 = -s.re by ring] at h
    rw [h]
    field_simp
    ring
  rw [hreal] at hnorm_int
  have hσne : s.re ≠ 0 := hσ.ne'
  have hmono : 0 ≤ ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-s.re) := by
      apply Real.rpow_le_rpow_of_nonpos (by linarith) hab (by linarith)
    linarith
  calc ‖s‖ * ‖∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ((x:ℂ)) ^ (-s - 1)‖
      ≤ ‖s‖ * (((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re) :=
        mul_le_mul_of_nonneg_left hnorm_int (norm_nonneg s)
    _ = (‖s‖ / s.re) * ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
        field_simp
set_option maxHeartbeats 1000000 in
open Finset in
lemma char_twisted_partial_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (s : ℂ) (hσ : 0 < s.re) (x : ℕ) :
    ‖∑ n ∈ Finset.range x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)‖
      ≤ (N : ℝ) * (2 + ‖s‖ / s.re) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hNnn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hfac : (0:ℝ) ≤ 2 + ‖s‖ / s.re := by positivity
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  ·
    interval_cases x
    · simp
      positivity
    · rw [Finset.sum_range_one]
      rw [show ((0 : ℕ) : ℂ) ^ (-s) = 0 by
        rw [Nat.cast_zero]; exact Complex.zero_cpow (neg_ne_zero.mpr hs0)]
      rw [mul_zero, norm_zero]
      positivity

  have habel := Finset.sum_range_by_parts
    (f := fun n : ℕ => ((n : ℂ)) ^ (-s)) (g := fun n : ℕ => χ ((n : ZMod N))) (n := x)
  simp only [smul_eq_mul] at habel
  have hswap : ∑ n ∈ Finset.range x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)
      = ∑ n ∈ Finset.range x, ((n : ℂ)) ^ (-s) * χ ((n : ZMod N)) := by
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hswap, habel]
  set A : ℕ → ℂ := fun t => ∑ j ∈ Finset.range t, χ ((j : ZMod N)) with hA
  have hAbound : ∀ t, ‖A t‖ ≤ N := fun t => char_partial_sum_bound N χ hχ t

  have hstep : ∀ i ∈ Finset.range (x - 1),
      ‖(((i + 1 : ℕ) : ℂ) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
      ≤ (if i = 0 then (1:ℝ)
         else (‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))) * N := by
    intro i _
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [if_pos rfl]
      apply mul_le_mul _ (hAbound 1) (norm_nonneg _) (by norm_num)
      rw [show ((0 : ℕ) : ℂ) ^ (-s) = 0 by
        rw [Nat.cast_zero]; exact Complex.zero_cpow (neg_ne_zero.mpr hs0)]
      rw [sub_zero]
      rw [show (((0 + 1 : ℕ)) : ℂ) = 1 by norm_num, Complex.one_cpow, norm_one]
    · rw [if_neg hi0.ne']
      apply mul_le_mul _ (hAbound (i + 1)) (norm_nonneg _) ?_
      · rw [← norm_neg]
        rw [show -(((i + 1 : ℕ) : ℂ) ^ (-s) - ((i : ℂ)) ^ (-s))
            = ((i : ℂ)) ^ (-s) - ((i + 1 : ℕ) : ℂ) ^ (-s) by ring]
        exact cpow_diff_kernel_bound i hi0 s hσ
      · have := cpow_diff_kernel_bound i hi0 s hσ
        have h0 : (0:ℝ) ≤ ‖((i : ℂ)) ^ (-s) - ((i + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_nonneg _
        linarith

  have htele : ∑ i ∈ Finset.range (x - 1),
      (if i = 0 then (1:ℝ)
       else (‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re)))
      ≤ 1 + ‖s‖ / s.re := by
    have hm : 1 ≤ x - 1 := by omega
    rw [show x - 1 = 1 + (x - 2) by omega, Finset.sum_range_add]
    rw [Finset.sum_range_one, if_pos rfl]
    have hrest : ∑ i ∈ Finset.range (x - 2),
        (if 1 + i = 0 then (1:ℝ)
         else (‖s‖ / s.re) * (((1 + i : ℕ) : ℝ) ^ (-s.re) - ((1 + i + 1 : ℕ) : ℝ) ^ (-s.re)))
        ≤ ‖s‖ / s.re := by
      have hcongr : ∀ i ∈ Finset.range (x - 2),
          (if 1 + i = 0 then (1:ℝ)
           else (‖s‖ / s.re) * (((1 + i : ℕ) : ℝ) ^ (-s.re) - ((1 + i + 1 : ℕ) : ℝ) ^ (-s.re)))
          = (‖s‖ / s.re) * (((i + 1 : ℕ) : ℝ) ^ (-s.re) - ((i + 2 : ℕ) : ℝ) ^ (-s.re)) := by
        intro i _
        rw [if_neg (by omega), show 1 + i = i + 1 from by omega]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
      have htel : ∑ i ∈ Finset.range (x - 2),
          (((i + 1 : ℕ) : ℝ) ^ (-s.re) - ((i + 2 : ℕ) : ℝ) ^ (-s.re))
          = ((1 : ℕ) : ℝ) ^ (-s.re) - ((x - 1 : ℕ) : ℝ) ^ (-s.re) := by
        have h := Finset.sum_range_sub' (f := fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ (-s.re))
          (n := x - 2)
        calc ∑ i ∈ Finset.range (x - 2),
            (((i + 1 : ℕ) : ℝ) ^ (-s.re) - ((i + 2 : ℕ) : ℝ) ^ (-s.re))
            = ∑ i ∈ Finset.range (x - 2),
              ((((i + 1 : ℕ)) : ℝ) ^ (-s.re) - (((i + 1 + 1 : ℕ)) : ℝ) ^ (-s.re)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [show (i + 2 : ℕ) = i + 1 + 1 from by omega]
          _ = (((0 + 1 : ℕ)) : ℝ) ^ (-s.re) - (((x - 2 + 1 : ℕ)) : ℝ) ^ (-s.re) := h
          _ = ((1 : ℕ) : ℝ) ^ (-s.re) - ((x - 1 : ℕ) : ℝ) ^ (-s.re) := by
              rw [show (0 + 1 : ℕ) = 1 from rfl, show x - 2 + 1 = x - 1 from by omega]
      rw [htel]
      have h1 : ((1 : ℕ) : ℝ) ^ (-s.re) = 1 := by
        norm_num
      have h2 : (0:ℝ) ≤ ((x - 1 : ℕ) : ℝ) ^ (-s.re) := by positivity
      rw [h1]
      have hq : (0:ℝ) ≤ ‖s‖ / s.re := by positivity
      nlinarith [mul_nonneg hq h2]
    exact add_le_add (le_refl (1:ℝ)) hrest

  calc ‖((x - 1 : ℕ) : ℂ) ^ (-s) * A x
        - ∑ i ∈ Finset.range (x - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
      ≤ ‖((x - 1 : ℕ) : ℂ) ^ (-s) * A x‖
        + ‖∑ i ∈ Finset.range (x - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖ := norm_sub_le _ _
    _ ≤ 1 * (N : ℝ)
        + ∑ i ∈ Finset.range (x - 1),
            (if i = 0 then (1:ℝ)
             else (‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))) * N := by
        apply add_le_add
        · rw [norm_mul]
          apply mul_le_mul _ (hAbound x) (norm_nonneg _) (by norm_num)
          rw [show ((x - 1 : ℕ) : ℂ) = (((x - 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.sub_pos_of_lt (by omega))]
          simp only [Complex.neg_re]
          apply Real.rpow_le_one_of_one_le_of_nonpos
          · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
          · linarith
        · exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum hstep)
    _ = 1 * (N : ℝ) + (∑ i ∈ Finset.range (x - 1),
            (if i = 0 then (1:ℝ)
             else (‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re)))) * N := by
        rw [Finset.sum_mul]
    _ ≤ 1 * (N : ℝ) + (1 + ‖s‖ / s.re) * N := by
        have := mul_le_mul_of_nonneg_right htele hNnn
        linarith
    _ = (N : ℝ) * (2 + ‖s‖ / s.re) := by ring
set_option maxHeartbeats 1000000 in
open Finset in
lemma char_twisted_tail_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (s : ℂ) (hσ : 0 < s.re) (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y) :
    ‖∑ n ∈ Finset.Ico x y, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)‖
      ≤ (N : ℝ) * ((x : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re)) := by
  have hNnn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hxR : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have hxσ : (0:ℝ) < (x:ℝ) ^ (-s.re) := by positivity
  set A : ℕ → ℂ := fun t => ∑ j ∈ Finset.range t, χ ((j : ZMod N)) with hA
  have hAbound : ∀ t, ‖A t‖ ≤ N := fun t => char_partial_sum_bound N χ hχ t
  have hnormpow : ∀ k : ℕ, 1 ≤ k → ‖((k : ℂ)) ^ (-s)‖ = (k : ℝ) ^ (-s.re) := by
    intro k hk
    rw [Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
  have hanti : ∀ k : ℕ, x ≤ k → ((k : ℝ)) ^ (-s.re) ≤ ((x : ℝ)) ^ (-s.re) := by
    intro k hk
    apply Real.rpow_le_rpow_of_nonpos (by linarith) (by exact_mod_cast hk) (by linarith)

  have habel := Finset.sum_Ico_by_parts
    (f := fun n : ℕ => ((n : ℂ)) ^ (-s)) (g := fun n : ℕ => χ ((n : ZMod N))) hxy
  simp only [smul_eq_mul] at habel
  have hswap : ∑ n ∈ Finset.Ico x y, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)
      = ∑ n ∈ Finset.Ico x y, ((n : ℂ)) ^ (-s) * χ ((n : ZMod N)) :=
    Finset.sum_congr rfl (fun n _ => by ring)
  rw [hswap, habel]

  have hp1 : ‖((y - 1 : ℕ) : ℂ) ^ (-s) * A y‖ ≤ (x : ℝ) ^ (-s.re) * N := by
    rw [norm_mul, hnormpow (y - 1) (by omega)]
    apply mul_le_mul (hanti (y - 1) (by omega)) (hAbound y) (norm_nonneg _) hxσ.le
  have hp2 : ‖((x : ℕ) : ℂ) ^ (-s) * A x‖ ≤ (x : ℝ) ^ (-s.re) * N := by
    rw [norm_mul, hnormpow x hx]
    apply mul_le_mul le_rfl (hAbound x) (norm_nonneg _) hxσ.le
  have hp3 : ‖∑ i ∈ Finset.Ico x (y - 1),
      ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
      ≤ (‖s‖ / s.re) * (x : ℝ) ^ (-s.re) * N := by
    calc ‖∑ i ∈ Finset.Ico x (y - 1),
        ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
        ≤ ∑ i ∈ Finset.Ico x (y - 1),
          ‖((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico x (y - 1),
          ((‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))) * N := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_Ico] at hi
          rw [norm_mul]
          refine mul_le_mul ?_ (hAbound (i + 1)) (norm_nonneg _) ?_
          · rw [← norm_neg, show -(((((i + 1 : ℕ) : ℂ)) ^ (-s)) - ((i : ℂ)) ^ (-s))
                = ((i : ℂ)) ^ (-s) - (((i + 1 : ℕ) : ℂ)) ^ (-s) by ring]
            exact cpow_diff_kernel_bound i (by omega) s hσ
          · have h := cpow_diff_kernel_bound i (by omega) s hσ
            have h0 : (0:ℝ) ≤ ‖((i : ℂ)) ^ (-s) - (((i + 1 : ℕ) : ℂ)) ^ (-s)‖ :=
              norm_nonneg _
            linarith
      _ = (‖s‖ / s.re) * (∑ i ∈ Finset.Ico x (y - 1),
            ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))) * N := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (‖s‖ / s.re) * (x : ℝ) ^ (-s.re) * N := by
          apply mul_le_mul_of_nonneg_right _ hNnn
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases Nat.lt_or_ge x (y - 1) with hlt | hge
          · have htel : ∑ i ∈ Finset.Ico x (y - 1),
                ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))
                = (x : ℝ) ^ (-s.re) - ((y - 1 : ℕ) : ℝ) ^ (-s.re) := by
              rw [Finset.sum_Ico_eq_sum_range]
              have hcongr : ∀ j ∈ Finset.range (y - 1 - x),
                  (((x + j : ℕ) : ℝ) ^ (-s.re) - (((x + j) + 1 : ℕ) : ℝ) ^ (-s.re))
                  = (fun t : ℕ => ((x + t : ℕ) : ℝ) ^ (-s.re)) j
                    - (fun t : ℕ => ((x + t : ℕ) : ℝ) ^ (-s.re)) (j + 1) := by
                intro j _
                rfl
              rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub']
              rw [show x + 0 = x from by omega, show x + (y - 1 - x) = y - 1 from by omega]
            rw [htel]
            have h2 : (0:ℝ) ≤ ((y - 1 : ℕ) : ℝ) ^ (-s.re) := by positivity
            linarith
          · have hempty : Finset.Ico x (y - 1) = ∅ := Finset.Ico_eq_empty (by omega)
            rw [hempty, Finset.sum_empty]
            positivity
  calc ‖((y - 1 : ℕ) : ℂ) ^ (-s) * A y - ((x : ℕ) : ℂ) ^ (-s) * A x
        - ∑ i ∈ Finset.Ico x (y - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
      ≤ ‖((y - 1 : ℕ) : ℂ) ^ (-s) * A y - ((x : ℕ) : ℂ) ^ (-s) * A x‖
        + ‖∑ i ∈ Finset.Ico x (y - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖ := norm_sub_le _ _
    _ ≤ (‖((y - 1 : ℕ) : ℂ) ^ (-s) * A y‖ + ‖((x : ℕ) : ℂ) ^ (-s) * A x‖)
        + ‖∑ i ∈ Finset.Ico x (y - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖ := by
        have := norm_sub_le (((y - 1 : ℕ) : ℂ) ^ (-s) * A y) (((x : ℕ) : ℂ) ^ (-s) * A x)
        linarith
    _ ≤ ((x : ℝ) ^ (-s.re) * N + (x : ℝ) ^ (-s.re) * N)
        + (‖s‖ / s.re) * (x : ℝ) ^ (-s.re) * N := by
        linarith [hp1, hp2, hp3]
    _ = (N : ℝ) * ((x : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re)) := by ring
set_option maxHeartbeats 1000000 in
open Finset in
lemma twisted_partial_differentiable (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ℕ) :
    Differentiable ℂ (fun s : ℂ =>
      ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)) := by
  apply Differentiable.fun_sum
  intro n hn
  rw [Finset.mem_Ico] at hn
  have hne : ((n : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mp hn.1
  apply Differentiable.const_mul
  exact (differentiable_neg).const_cpow (Or.inl hne)
set_option maxHeartbeats 1000000 in
open Finset in
lemma twisted_partial_tendsto (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ) (hs : 1 < s.re) :
    Filter.Tendsto (fun x : ℕ =>
        ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s))
      Filter.atTop (nhds (LSeries ((fun n : ℕ ↦ (χ n : ℂ))) s)) := by
  have hσ : 0 < s.re := lt_trans one_pos hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hsum : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ))) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
    intro n hn
    exact χ.norm_le_one _
  have hterm_eq : ∀ n : ℕ, 1 ≤ n →
      LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) s n = χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s) := by
    intro n hn
    rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_neg, div_eq_mul_inv]
  have hbridge : ∀ x : ℕ, ∑ n ∈ Finset.range x, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) s n
      = ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s) := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hx0]
    rw [show ∑ n ∈ Finset.Ico 0 1, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) s n = 0 by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [LSeries.term_zero]]
    rw [zero_add]
    exact Finset.sum_congr rfl (fun n hn => hterm_eq n (Finset.mem_Ico.mp hn).1)
  have htend := hsum.hasSum.tendsto_sum_nat
  rw [show (fun x : ℕ => ∑ n ∈ Finset.range x, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) s n)
      = (fun x : ℕ => ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)) from
    funext hbridge] at htend
  exact htend
set_option maxHeartbeats 1000000 in
open Finset Filter in
lemma twisted_partial_uniformCauchy (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (σ₀ R : ℝ) (hσ₀ : 0 < σ₀) (hR : 0 ≤ R) :
    UniformCauchySeqOn (fun x : ℕ => fun s : ℂ =>
        ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s))
      Filter.atTop {s : ℂ | σ₀ ≤ s.re ∧ ‖s‖ ≤ R} := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  set C : ℝ := (N:ℝ) * (2 + R / σ₀) + 1 with hCdef
  have hC : (0:ℝ) < C := by positivity
  have htend : Filter.Tendsto (fun k : ℕ => C * (k : ℝ) ^ (-σ₀))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun k : ℕ => ((k : ℝ)) ^ (-σ₀)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hσ₀).comp tendsto_natCast_atTop_atTop
    simpa using h2.const_mul C
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨max K₀ 1, fun m hm n hn s hsmem => ?_⟩
  obtain ⟨hs1, hs2⟩ := hsmem
  have hσ : 0 < s.re := lt_of_lt_of_le hσ₀ hs1

  have hside : ∀ a b : ℕ, max K₀ 1 ≤ a → a < b →
      dist (∑ k ∈ Finset.Ico 1 a, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
        (∑ k ∈ Finset.Ico 1 b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s)) < ε := by
    intro a b ha hab
    have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
    have haK : K₀ ≤ a := le_trans (le_max_left _ _) ha
    have hsplit : ∑ k ∈ Finset.Ico 1 b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s)
        = (∑ k ∈ Finset.Ico 1 a, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
          + ∑ k ∈ Finset.Ico a b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s) :=
      (Finset.sum_Ico_consecutive _ ha1 hab.le).symm
    rw [dist_eq_norm, hsplit]
    rw [show (∑ k ∈ Finset.Ico 1 a, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
        - ((∑ k ∈ Finset.Ico 1 a, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
          + ∑ k ∈ Finset.Ico a b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
        = -(∑ k ∈ Finset.Ico a b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s)) by ring]
    rw [norm_neg]
    have htail := char_twisted_tail_bound N χ hχ s hσ a b ha1 hab
    have haR : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha1
    have hmono1 : ((a:ℝ)) ^ (-s.re) ≤ ((a:ℝ)) ^ (-σ₀) :=
      Real.rpow_le_rpow_of_exponent_le haR (by linarith)
    have hmono2 : ‖s‖ / s.re ≤ R / σ₀ := by
      gcongr
    have hbound2 : (N : ℝ) * ((a : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re))
        ≤ C * (a : ℝ) ^ (-σ₀) := by
      have h1 : (0:ℝ) ≤ (a:ℝ) ^ (-s.re) := by positivity
      have h2 : (0:ℝ) ≤ 2 + ‖s‖ / s.re := by positivity
      have h3 : (a : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re)
          ≤ (a : ℝ) ^ (-σ₀) * (2 + R / σ₀) := by
        apply mul_le_mul hmono1 (by linarith) h2 (by positivity)
      have h4 : (N:ℝ) * ((a : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re))
          ≤ (N:ℝ) * ((a : ℝ) ^ (-σ₀) * (2 + R / σ₀)) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N)
      have h5 : (N:ℝ) * ((a : ℝ) ^ (-σ₀) * (2 + R / σ₀))
          ≤ C * (a : ℝ) ^ (-σ₀) := by
        rw [hCdef]
        have h6 : (0:ℝ) ≤ (a:ℝ) ^ (-σ₀) := by positivity
        nlinarith
      linarith
    calc ‖∑ k ∈ Finset.Ico a b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s)‖
        ≤ (N : ℝ) * ((a : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re)) := htail
      _ ≤ C * (a : ℝ) ^ (-σ₀) := hbound2
      _ < ε := hK₀ a haK
  rcases lt_trichotomy m n with h | h | h
  · exact hside m n hm h
  · subst h
    rw [dist_self]
    exact hε
  · rw [dist_comm]
    exact hside n m hn h
set_option maxHeartbeats 1000000 in
open Finset Filter in
theorem LFunction_strip_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (s : ℂ) (hσ : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * (2 + ‖s‖ / s.re) := by
  classical
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUconv : Convex ℝ U := convex_halfSpace_re_gt 0
  set P : ℕ → ℂ → ℂ := fun x z =>
    ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-z) with hP

  have hcau : ∀ z ∈ U, CauchySeq (fun x => P x z) := by
    intro z hz
    have hz' : 0 < z.re := hz
    have huc := twisted_partial_uniformCauchy N χ hχ (z.re) (‖z‖) hz' (norm_nonneg z)
    have hmem : z ∈ {w : ℂ | z.re ≤ w.re ∧ ‖w‖ ≤ ‖z‖} := ⟨le_refl _, le_refl _⟩
    exact huc.cauchySeq hmem
  set F : ℂ → ℂ := fun z => limUnder Filter.atTop (fun x => P x z) with hF
  have hFtend : ∀ z ∈ U, Filter.Tendsto (fun x => P x z) Filter.atTop (nhds (F z)) := by
    intro z hz
    exact (hcau z hz).tendsto_limUnder

  have hlocal : TendstoLocallyUniformlyOn P F Filter.atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen]
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    ·
      obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne
        (Complex.continuous_re.continuousOn)
      obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
      have hσ₀ : 0 < z₀.re := hKU hz₀K
      have hsub : K ⊆ {w : ℂ | z₀.re ≤ w.re ∧ ‖w‖ ≤ max R 0} := by
        intro w hw
        constructor
        · exact hz₀min hw
        · have := hR hw
          rw [Metric.mem_ball, dist_zero_right] at this
          exact le_trans this.le (le_max_left _ _)
      have huc := twisted_partial_uniformCauchy N χ hχ (z₀.re) (max R 0) hσ₀
        (le_max_right _ _)
      have hucK := huc.mono hsub
      exact hucK.tendstoUniformlyOn_of_tendsto (fun z hz => hFtend z (hKU hz))

  have hFdiff : DifferentiableOn ℂ F U :=
    hlocal.differentiableOn
      (Filter.Eventually.of_forall (fun x => (twisted_partial_differentiable N χ x).differentiableOn))
      hUopen

  have hagree : ∀ z : ℂ, 1 < z.re → F z = DirichletCharacter.LFunction χ z := by
    intro z hz
    have h1 := hFtend z (by simp only [hU, Set.mem_setOf_eq]; linarith)
    have h2 := twisted_partial_tendsto N χ z hz
    have := tendsto_nhds_unique h1 h2
    rw [this, DirichletCharacter.LFunction_eq_LSeries _ hz]

  have hLdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have heq : Set.EqOn F (DirichletCharacter.LFunction χ) U := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hFdiff.analyticOnNhd hUopen) (hLdiff.analyticOnNhd hUopen)
      hUconv.isPreconnected (show (2 : ℂ) ∈ U by simp [hU])
    have hV : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) := by
      apply IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
      simp
    exact Filter.eventuallyEq_of_mem hV (fun z hz => hagree z hz)

  have hsU : s ∈ U := hσ
  rw [← heq hsU]
  have htends := hFtend s hsU
  apply le_of_tendsto htends.norm
  apply Filter.Eventually.of_forall
  intro x

  have hzero : χ (((0 : ℕ) : ZMod N)) * (((0 : ℕ) : ℂ)) ^ (-s) = 0 := by
    rw [show (((0 : ℕ)) : ℂ) ^ (-s) = 0 by
      rw [Nat.cast_zero]
      exact Complex.zero_cpow (neg_ne_zero.mpr (fun h => by simp [h] at hσ))]
    rw [mul_zero]
  have hbridge : P x s = ∑ n ∈ Finset.range x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp [hP]
    rw [hP]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hx0]
    rw [show ∑ n ∈ Finset.Ico (0:ℕ) 1, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s) = 0 by
      rw [Finset.sum_Ico_eq_sum_range]
      simpa using hzero]
    rw [zero_add]
  rw [hbridge]
  exact char_twisted_partial_bound N χ hχ s hσ x
set_option maxHeartbeats 1000000 in
lemma LFunction_window_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (σ₀ R : ℝ) (hσ₀ : 0 < σ₀) (hR : 0 ≤ R) (s : ℂ)
    (hs1 : σ₀ ≤ s.re) (hs2 : ‖s‖ ≤ R) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * (2 + R / σ₀) := by
  have hσ : 0 < s.re := lt_of_lt_of_le hσ₀ hs1
  calc ‖DirichletCharacter.LFunction χ s‖
      ≤ (N : ℝ) * (2 + ‖s‖ / s.re) := LFunction_strip_bound N χ hχ s hσ
    _ ≤ (N : ℝ) * (2 + R / σ₀) := by
        gcongr
set_option maxHeartbeats 1000000 in
open Finset in
lemma LFunction_two_lower_uniform (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    2 - Real.pi ^ 2 / 6 ≤ ‖DirichletCharacter.LFunction χ 2‖ := by
  have h2re : (1:ℝ) < ((2:ℂ)).re := by norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries _ h2re]
  have hsum : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ))) 2 := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ h2re
    intro n hn
    exact χ.norm_le_one _

  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hterm0 : LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 0 = 0 := LSeries.term_zero _ _
  have hterm1 : LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp
  have hhead : ∑ i ∈ Finset.range 2, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 i = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hterm0, hterm1, zero_add]

  have hbasel : Summable (fun n : ℕ => (1:ℝ) / ((n:ℝ)) ^ 2) := hasSum_zeta_two.summable
  have htails : Summable (fun i : ℕ => (1:ℝ) / (((i + 2 : ℕ)):ℝ) ^ 2) := by
    exact_mod_cast (summable_nat_add_iff 2).mpr hbasel
  have htermbound : ∀ i : ℕ, ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖ ≤ (1:ℝ) / (((i + 2 : ℕ)):ℝ) ^ 2 := by
    intro i
    rw [LSeries.term_of_ne_zero (by omega)]
    rw [norm_div]
    have hpow : ‖(((i + 2 : ℕ)) : ℂ) ^ (2 : ℂ)‖ = (((i + 2 : ℕ)):ℝ) ^ 2 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      rw [show ((2:ℂ)).re = (2:ℝ) by norm_num]
      rw [Real.rpow_two]
    rw [hpow]
    have hnum : ‖((fun n : ℕ ↦ (χ n : ℂ))) ((i + 2 : ℕ))‖ ≤ 1 := χ.norm_le_one _
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have htailnorm : ‖∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hsumtail : Summable (fun i : ℕ => LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)) :=
      (summable_nat_add_iff 2).mpr hsum
    calc ‖∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖
        ≤ ∑' i : ℕ, ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖ := norm_tsum_le_tsum_norm hsumtail.norm
      _ ≤ ∑' i : ℕ, (1:ℝ) / (((i + 2 : ℕ)):ℝ) ^ 2 :=
          Summable.tsum_mono hsumtail.norm htails (fun i => htermbound i)
      _ = Real.pi ^ 2 / 6 - 1 := by
          have hfull := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
          have hh : ∑ i ∈ Finset.range 2, (1:ℝ) / ((i:ℝ)) ^ 2 = 1 := by
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            norm_num
          rw [hh, hasSum_zeta_two.tsum_eq] at hfull
          have : ∑' (i : ℕ), (1:ℝ) / ((((i + 2 : ℕ)):ℝ)) ^ 2
              = Real.pi ^ 2 / 6 - 1 := by
            push_cast at hfull ⊢
            linarith
          exact this

  have hLS : LSeries ((fun n : ℕ ↦ (χ n : ℂ))) 2 = 1 + ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2) := by
    rw [LSeries, ← hsplit, hhead]
  rw [hLS]
  have htri := norm_sub_le (1 + ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2))
    (∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2))
  have hone : ‖(1 + ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2))
      - ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖ = 1 := by
    rw [show (1 + ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2))
        - ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2) = 1 by ring]
    norm_num
  rw [hone] at htri
  linarith [htailnorm, htri]
set_option maxHeartbeats 1000000 in
open Finset in
lemma logDeriv_sub_const (ρ z : ℂ) (hz : z ≠ ρ) :
    logDeriv (fun w => w - ρ) z = 1 / (z - ρ) := by
  rw [logDeriv_apply]
  rw [deriv_sub_const, deriv_id'']
set_option maxHeartbeats 1000000 in
open Metric Complex in
lemma exists_exp_eq_of_ne_zero (g : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hg : DifferentiableOn ℂ g (ball c R))
    (hne : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, h c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt h (deriv g z / g z) z) ∧
      ∀ z ∈ ball c R, g z = g c * Complex.exp (h z) := by
  by_cases hR : R ≤ 0
  · exact ⟨fun _ => 0, rfl, fun z hz => absurd hz (by simp [ball_eq_empty.mpr hR]),
      fun z hz => absurd hz (by simp [ball_eq_empty.mpr hR])⟩
  push_neg at hR
  have hcball : c ∈ ball c R := mem_ball_self hR

  have hganal : AnalyticOnNhd ℂ g (ball c R) := hg.analyticOnNhd isOpen_ball
  have hderivg : DifferentiableOn ℂ (deriv g) (ball c R) :=
    (hganal.deriv).differentiableOn
  have hφ : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c R) :=
    hderivg.div hg hne

  obtain ⟨h, hc0, hd⟩ := (hφ.isExactOn_ball).with_val_at c 0
  refine ⟨h, hc0, fun z hz => hd z hz, ?_⟩

  set k : ℂ → ℂ := fun z => g z * Complex.exp (-h z) with hk
  have hkderiv : ∀ z ∈ ball c R, HasDerivAt k 0 z := by
    intro z hz
    have h1 : HasDerivAt g (deriv g z) z :=
      ((hg.differentiableAt (isOpen_ball.mem_nhds hz))).hasDerivAt
    have h2 : HasDerivAt (fun w => Complex.exp (-h w))
        (Complex.exp (-h z) * (-(deriv g z / g z))) z := by
      have := ((hd z hz).neg).cexp
      simpa using this
    rw [hk]
    have hgφ : g z * (deriv g z / g z) = deriv g z := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (hne z hz)
    have h3 := h1.mul h2
    have heq : deriv g z * Complex.exp (-h z)
        + g z * (Complex.exp (-h z) * -(deriv g z / g z)) = 0 := by
      calc deriv g z * Complex.exp (-h z)
            + g z * (Complex.exp (-h z) * -(deriv g z / g z))
          = deriv g z * Complex.exp (-h z)
            - Complex.exp (-h z) * (g z * (deriv g z / g z)) := by ring
        _ = 0 := by rw [hgφ]; ring
    exact heq ▸ h3

  have hconst : ∀ z ∈ ball c R, k z = k c := by
    intro z hz
    apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball c R)
    · intro x hx
      exact ((hkderiv x hx).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [fderivWithin_of_isOpen isOpen_ball hx]
      exact ((hkderiv x hx).hasFDerivAt).fderiv.trans (by ext; simp)
    · exact hz
    · exact hcball
  intro z hz
  have hkz := hconst z hz
  rw [hk] at hkz
  simp only at hkz
  rw [hc0] at hkz
  simp at hkz
  rw [← hkz, mul_assoc, ← Complex.exp_add]
  simp
set_option maxHeartbeats 1000000 in
open Metric Complex in
lemma logDeriv_bound_of_ne_zero (g : ℂ → ℂ) (c : ℂ) (R Mb ml : ℝ)
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball c R))
    (hne : ∀ z ∈ ball c R, g z ≠ 0)
    (hMb : ∀ z ∈ ball c R, ‖g z‖ ≤ Mb) (hml : 0 < ml) (hlow : ml ≤ ‖g c‖)
    (z : ℂ) (hz : z ∈ ball c (R / 4)) :
    ‖deriv g z / g z‖ ≤ 8 * (Real.log (Mb / ml) + 1) / R := by
  obtain ⟨h, hc0, hd, hexp⟩ := exists_exp_eq_of_ne_zero g c R hg hne
  set M : ℝ := Real.log (Mb / ml) + 1 with hM
  have hcball : c ∈ ball c R := mem_ball_self hR
  have hgcpos : 0 < ‖g c‖ := lt_of_lt_of_le hml hlow
  have hMbml : ml ≤ Mb := le_trans hlow (hMb c hcball)
  have hM0 : 0 < M := by
    have : (0:ℝ) ≤ Real.log (Mb / ml) :=
      Real.log_nonneg ((one_le_div hml).mpr hMbml)
    linarith

  have hre : ∀ w ∈ ball c R, (h w).re ≤ M := by
    intro w hw
    have hnorm : ‖g w‖ = ‖g c‖ * Real.exp ((h w).re) := by
      rw [hexp w hw, norm_mul, Complex.norm_exp]
    have hgwpos : 0 < ‖g w‖ := norm_pos_iff.mpr (hne w hw)
    have hlog : Real.log ‖g w‖ = Real.log ‖g c‖ + (h w).re := by
      rw [hnorm, Real.log_mul hgcpos.ne' (Real.exp_ne_zero _), Real.log_exp]
    have h1 : Real.log ‖g w‖ ≤ Real.log Mb := Real.log_le_log hgwpos (hMb w hw)
    have h2 : Real.log ml ≤ Real.log ‖g c‖ := Real.log_le_log hml hlow
    have h3 : Real.log (Mb / ml) = Real.log Mb - Real.log ml :=
      Real.log_div (by linarith) hml.ne'
    rw [hM]
    linarith

  set h₀ : ℂ → ℂ := fun w => h (c + w) with hh₀
  have hmem : ∀ w : ℂ, w ∈ ball (0:ℂ) R → c + w ∈ ball c R := by
    intro w hw
    rw [mem_ball] at hw ⊢
    simpa [dist_eq_norm] using hw
  have hh₀0 : h₀ 0 = 0 := by
    rw [hh₀]
    simpa using hc0
  have hh₀diff : DifferentiableOn ℂ h₀ (ball 0 R) := by
    intro w hw
    exact (((hd (c + w) (hmem w hw)).differentiableAt).comp w
      ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
  have hh₀re : Set.MapsTo h₀ (ball 0 R) {w : ℂ | w.re ≤ M} := by
    intro w hw
    exact hre (c + w) (hmem w hw)

  have hhbound : ∀ w ∈ ball c (R / 2), ‖h w‖ ≤ 2 * M := by
    intro w hw
    have hwc : ‖w - c‖ < R / 2 := by
      rw [mem_ball, dist_eq_norm] at hw
      exact hw
    have hw0 : w - c ∈ ball (0:ℂ) R := by
      rw [mem_ball, dist_zero_right]
      linarith
    have hbc := Complex.borelCaratheodory hM0 hh₀diff hh₀re hR hw0
    have hval : h₀ (w - c) = h w := by
      rw [hh₀]
      simp
    have hzeroterm : ‖h₀ 0‖ = 0 := by
      rw [hh₀0, norm_zero]
    rw [hval, hzeroterm] at hbc
    simp only [zero_mul, zero_div, add_zero] at hbc
    have hden : R / 2 ≤ R - ‖w - c‖ := by linarith
    have hdenpos : (0:ℝ) < R - ‖w - c‖ := by linarith [norm_nonneg (w - c)]
    calc ‖h w‖ ≤ 2 * M * ‖w - c‖ / (R - ‖w - c‖) := hbc
      _ ≤ 2 * M * (R / 2) / (R / 2) := by
          gcongr <;> linarith
      _ = 2 * M := by field_simp

  have hzc : ‖z - c‖ < R / 4 := by
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have hzball : z ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hr4 : (0:ℝ) < R / 4 := by linarith
  have hsub : closedBall z (R / 4) ⊆ ball c R := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball, dist_eq_norm]
    calc ‖y - c‖ = ‖(y - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖y - z‖ + ‖z - c‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by linarith
      _ ≤ R := by linarith
  have hdiffh : DifferentiableOn ℂ h (ball c R) := by
    intro y hy
    exact ((hd y hy).differentiableAt).differentiableWithinAt
  have hdccl : DiffContOnCl ℂ h (ball z (R / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hr4.ne']
    exact hdiffh.mono hsub
  have hsphere : ∀ y ∈ sphere z (R / 4), ‖h y‖ ≤ 2 * M := by
    intro y hy
    rw [mem_sphere_iff_norm] at hy
    apply hhbound
    rw [mem_ball, dist_eq_norm]
    calc ‖y - c‖ = ‖(y - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖y - z‖ + ‖z - c‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by
          rw [hy]
          linarith
      _ = R / 2 := by ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr4 hdccl hsphere
  have hderiv_eq : deriv h z = deriv g z / g z := (hd z hzball).deriv
  rw [hderiv_eq] at hcauchy
  calc ‖deriv g z / g z‖ ≤ 2 * M / (R / 4) := hcauchy
    _ = 8 * M / R := by
        field_simp
        ring
set_option maxHeartbeats 1000000 in
open Metric Complex Finset in
lemma logDeriv_prod_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) (hz : ∀ ρ ∈ S, z ≠ ρ) :
    logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) z
      = ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
  have hfac : ∀ ρ ∈ S, (fun w : ℂ => (w - ρ) ^ (m ρ)) z ≠ 0 := by
    intro ρ hρ
    exact pow_ne_zero _ (sub_ne_zero_of_ne (hz ρ hρ))
  have hfacd : ∀ ρ ∈ S, DifferentiableAt ℂ (fun w : ℂ => (w - ρ) ^ (m ρ)) z := by
    intro ρ _
    exact ((differentiable_id.sub_const ρ).pow _).differentiableAt
  rw [show logDeriv (fun w : ℂ => ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) z
      = ∑ ρ ∈ S, logDeriv (fun w : ℂ => (w - ρ) ^ (m ρ)) z from
    logDeriv_prod hfac hfacd]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have h1 : logDeriv (fun w : ℂ => (w - ρ) ^ (m ρ)) z
      = (m ρ : ℂ) * logDeriv (fun w : ℂ => w - ρ) z := by
    have := logDeriv_fun_zpow (f := fun w : ℂ => w - ρ) (x := z)
      ((differentiable_id.sub_const ρ).differentiableAt) (m ρ : ℤ)
    simpa using this
  rw [h1, logDeriv_sub_const ρ z (hz ρ hρ)]
  ring
set_option maxHeartbeats 1000000 in
open Metric Complex Finset in
lemma landau_of_factorization (f g : ℂ → ℂ) (c : ℂ) (R Mb ml : ℝ) (S : Finset ℂ)
    (m : ℂ → ℕ) (hR : 0 < R)
    (hfac : ∀ z ∈ ball c R, f z = g z * ∏ ρ ∈ S, (z - ρ) ^ (m ρ))
    (hg : DifferentiableOn ℂ g (ball c R)) (hgne : ∀ z ∈ ball c R, g z ≠ 0)
    (hMb : ∀ z ∈ ball c R, ‖g z‖ ≤ Mb) (hml : 0 < ml) (hlow : ml ≤ ‖g c‖)
    (z : ℂ) (hz : z ∈ ball c (R / 4)) (hzS : ∀ ρ ∈ S, z ≠ ρ) :
    ‖logDeriv f z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖
      ≤ 8 * (Real.log (Mb / ml) + 1) / R := by
  have hzR : z ∈ ball c R := by
    rw [mem_ball] at hz ⊢
    linarith [hz]

  have hPne : (fun w : ℂ => ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) z ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ρ hρ
    exact pow_ne_zero _ (sub_ne_zero_of_ne (hzS ρ hρ))
  have hPd : DifferentiableAt ℂ (fun w : ℂ => ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) z := by
    apply DifferentiableAt.fun_finsetProd
    intro ρ _
    exact ((differentiable_id.sub_const ρ).pow _).differentiableAt
  have hgd : DifferentiableAt ℂ g z :=
    hg.differentiableAt (isOpen_ball.mem_nhds hzR)
  have hlog_eq : logDeriv f z = logDeriv g z + ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
    have hfeq : f =ᶠ[nhds z] (fun w => g w * ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) := by
      filter_upwards [isOpen_ball.mem_nhds hzR] with w hw
      exact hfac w hw
    rw [logDeriv_apply, Filter.EventuallyEq.deriv_eq hfeq, hfeq.eq_of_nhds,
      ← logDeriv_apply]
    rw [logDeriv_mul z (hgne z hzR) hPne hgd hPd]
    rw [logDeriv_prod_pow S m z hzS]
  rw [hlog_eq]
  rw [show logDeriv g z + ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)
      - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) = logDeriv g z by ring]
  rw [logDeriv_apply]
  exact logDeriv_bound_of_ne_zero g c R Mb ml hR hg hgne hMb hml hlow z hz
set_option maxHeartbeats 1000000 in
open Metric in
lemma zeros_finite_of_ne_center (f : ℂ → ℂ) (c : ℂ) (R₁ R : ℝ)
    (hR : 0 < R) (hRR : R < R₁)
    (hf : DifferentiableOn ℂ f (ball c R₁)) (hfc : f c ≠ 0) :
    {z | z ∈ closedBall c R ∧ f z = 0}.Finite := by
  have hanal : AnalyticOnNhd ℂ f (ball c R₁) := hf.analyticOnNhd isOpen_ball
  have hsub : closedBall c R ⊆ ball c R₁ := closedBall_subset_ball hRR
  have hcball : c ∈ ball c R₁ := mem_ball_self (lt_trans hR hRR)
  have hnotloc : ∀ z ∈ ball c R₁, ¬ (∀ᶠ w in nhds z, f w = 0) := by
    intro z hz hev
    have heq : Set.EqOn f 0 (ball c R₁) :=
      hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball c R₁).isPreconnected hz hev
    exact hfc (heq hcball)
  set Z : Set ℂ := {z | z ∈ closedBall c R ∧ f z = 0} with hZ

  have hfcont : ContinuousOn f (closedBall c R) := (hf.mono hsub).continuousOn
  have hZclosed : IsClosed Z := by
    have h1 : Z = closedBall c R ∩ f ⁻¹' {0} := by
      ext w
      simp [hZ, Set.mem_inter_iff]
    rw [h1]
    exact hfcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hZcompact : IsCompact Z :=
    (isCompact_closedBall c R).of_isClosed_subset hZclosed
      (by intro w hw; exact hw.1)

  have hZdisc : IsDiscrete Z := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hzZ
    obtain ⟨hzball, hz0⟩ := hzZ
    have hzb : z ∈ ball c R₁ := hsub hzball
    rcases (hanal z hzb).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (hnotloc z hzb)
    · rw [Filter.inf_principal_eq_bot]
      filter_upwards [h] with w hw
      intro hwZ
      exact hw hwZ.2
  exact hZcompact.finite hZdisc
set_option maxHeartbeats 1000000 in
open Metric in
lemma peel_zero (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (ρ : ℂ) (hρ : ρ ∈ U) (n : ℕ) (hn : analyticOrderAt f ρ = n) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ g ρ ≠ 0 ∧
      ∀ z ∈ U, f z = (z - ρ) ^ n * g z := by
  have hanal : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  obtain ⟨g₀, hg₀anal, hg₀ne, hg₀ev⟩ :=
    ((hanal ρ hρ).analyticOrderAt_eq_natCast).mp hn
  classical
  set g : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else f z / (z - ρ) ^ n with hg
  have hg_near : g =ᶠ[nhds ρ] g₀ := by
    filter_upwards [hg₀ev] with z hz
    by_cases hzρ : z = ρ
    · simp [hg, hzρ]
    · simp only [hg, if_neg hzρ]
      rw [hz, smul_eq_mul]
      field_simp [sub_ne_zero_of_ne hzρ]
  have hgρ : g ρ = g₀ ρ := by
    simp [hg]
  refine ⟨g, ?_, by rw [hgρ]; exact hg₀ne, ?_⟩
  ·
    intro z hz
    by_cases hzρ : z = ρ
    · subst hzρ
      exact ((hg₀anal.differentiableAt).congr_of_eventuallyEq hg_near
        ).differentiableWithinAt
    · have hev : g =ᶠ[nhds z] (fun w => f w / (w - ρ) ^ n) := by
        have hopen : IsOpen (U \ {ρ}) := hU.sdiff isClosed_singleton
        filter_upwards [hopen.mem_nhds ⟨hz, by simpa using hzρ⟩] with w hw
        simp only [hg, if_neg (show w ≠ ρ by simpa using hw.2)]
      have hd : DifferentiableAt ℂ (fun w => f w / (w - ρ) ^ n) z := by
        apply DifferentiableAt.div
        · exact hf.differentiableAt (hU.mem_nhds hz)
        · exact ((differentiable_id.sub_const ρ).pow n).differentiableAt
        · exact pow_ne_zero _ (sub_ne_zero_of_ne hzρ)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  ·
    intro z hz
    by_cases hzρ : z = ρ
    · rw [hzρ]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · have h0 := hg₀ev.self_of_nhds
        simp only [pow_zero, one_mul] at h0 ⊢
        simp [hg, h0]
      · have hfρ : f ρ = 0 := by
          have := hg₀ev.self_of_nhds
          rw [this]
          simp [zero_pow hn0.ne']
        rw [hfρ, sub_self, zero_pow hn0.ne', zero_mul]
    · simp only [hg, if_neg hzρ]
      field_simp [pow_ne_zero n (sub_ne_zero_of_ne hzρ)]
set_option maxHeartbeats 1000000 in
open Metric in
lemma analyticOrderAt_peel (f g : ℂ → ℂ) (ρ σ : ℂ) (n : ℕ) (hσρ : σ ≠ ρ)
    (hg : AnalyticAt ℂ g σ) (hev : ∀ᶠ z in nhds σ, f z = (z - ρ) ^ n * g z) :
    analyticOrderAt f σ = analyticOrderAt g σ := by
  have hpow : AnalyticAt ℂ (fun z : ℂ => (z - ρ) ^ n) σ :=
    ((analyticAt_id.sub analyticAt_const).pow n)
  have h1 : analyticOrderAt f σ
      = analyticOrderAt (fun z => (z - ρ) ^ n * g z) σ :=
    analyticOrderAt_congr hev
  have h2 : analyticOrderAt (fun z => (z - ρ) ^ n * g z) σ
      = analyticOrderAt (fun z : ℂ => (z - ρ) ^ n) σ + analyticOrderAt g σ := by
    have h := analyticOrderAt_smul (f := fun z : ℂ => (z - ρ) ^ n) (g := g)
      (z₀ := σ) hpow hg
    simp only [smul_eq_mul] at h
    exact h
  have h3 : analyticOrderAt (fun z : ℂ => (z - ρ) ^ n) σ = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    exact pow_ne_zero _ (sub_ne_zero_of_ne hσρ)
  rw [h1, h2, h3, zero_add]
set_option maxHeartbeats 1000000 in
open Metric in
lemma exists_zero_factorization' (c : ℂ) (R₁ R : ℝ) (hR : 0 < R) (hRR : R < R₁) :
    ∀ (k : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball c R₁) → f c ≠ 0 →
    ∀ (hfin : {z | z ∈ closedBall c R ∧ f z = 0}.Finite), hfin.toFinset.card = k →
    ∃ (S : Finset ℂ) (m : ℂ → ℕ) (g : ℂ → ℂ),
      (∀ ρ ∈ S, ρ ∈ closedBall c R ∧ f ρ = 0) ∧
      (∀ ρ ∈ S, m ρ = analyticOrderNatAt f ρ) ∧
      DifferentiableOn ℂ g (ball c R₁) ∧
      (∀ z ∈ closedBall c R, g z ≠ 0) ∧
      (∀ z ∈ ball c R₁, f z = g z * ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) := by
  intro k
  induction k with
  | zero =>
    intro f hf hfc hfin hcard
    refine ⟨∅, fun _ => 0, f, by simp, by simp, hf, ?_, by simp⟩
    intro z hz
    intro hz0
    have : z ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨hz, hz0⟩
    rw [Finset.card_eq_zero] at hcard
    rw [hcard] at this
    simp at this
  | succ k ih =>
    intro f hf hfc hfin hcard

    have hne : hfin.toFinset.Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    obtain ⟨ρ, hρmem⟩ := hne
    rw [Set.Finite.mem_toFinset] at hρmem
    obtain ⟨hρball, hρ0⟩ := hρmem
    have hρball' : ρ ∈ ball c R₁ := closedBall_subset_ball hRR hρball
    have hcball : c ∈ ball c R₁ := mem_ball_self (lt_trans hR hRR)

    have hanal : AnalyticOnNhd ℂ f (ball c R₁) := hf.analyticOnNhd isOpen_ball
    have hnotloc : ¬ (∀ᶠ w in nhds ρ, f w = 0) := by
      intro hev
      have heq : Set.EqOn f 0 (ball c R₁) :=
        hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball c R₁).isPreconnected hρball' hev
      exact hfc (heq hcball)
    have hordtop : analyticOrderAt f ρ ≠ ⊤ := by
      intro htop
      exact hnotloc (analyticOrderAt_eq_top.mp htop)
    set n : ℕ := analyticOrderNatAt f ρ with hn
    have hncast : (n : ℕ∞) = analyticOrderAt f ρ := Nat.cast_analyticOrderNatAt hordtop
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h
      · exfalso
        have hoz : analyticOrderAt f ρ = ((0 : ℕ) : ℕ∞) := by
          rw [← hncast, h0]
        rw [Nat.cast_zero, analyticOrderAt_eq_zero] at hoz
        rcases hoz with h | h
        · exact h (hanal ρ hρball')
        · exact h hρ0
      · exact h

    obtain ⟨g₁, hg₁diff, hg₁ρ, hg₁fac⟩ :=
      peel_zero f (ball c R₁) isOpen_ball hf ρ hρball' n hncast.symm

    have hg₁c : g₁ c ≠ 0 := by
      intro h0
      apply hfc
      rw [hg₁fac c hcball, h0, mul_zero]
    have hZeq : {z | z ∈ closedBall c R ∧ g₁ z = 0}
        = {z | z ∈ closedBall c R ∧ f z = 0} \ {ρ} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hwball, hw0⟩
        refine ⟨⟨hwball, ?_⟩, ?_⟩
        · rw [hg₁fac w (closedBall_subset_ball hRR hwball), hw0, mul_zero]
        · intro hwρ
          rw [hwρ] at hw0
          exact hg₁ρ hw0
      · rintro ⟨⟨hwball, hw0⟩, hwρ⟩
        refine ⟨hwball, ?_⟩
        have := hg₁fac w (closedBall_subset_ball hRR hwball)
        rw [this] at hw0
        rcases mul_eq_zero.mp hw0 with h | h
        · exact absurd h (pow_ne_zero _ (sub_ne_zero_of_ne hwρ))
        · exact h
    have hfin₁ : {z | z ∈ closedBall c R ∧ g₁ z = 0}.Finite := by
      rw [hZeq]
      exact hfin.diff
    have hcard₁ : hfin₁.toFinset.card = k := by
      have htf : hfin₁.toFinset = hfin.toFinset.erase ρ := by
        ext w
        simp only [Set.Finite.mem_toFinset, Finset.mem_erase]
        rw [hZeq]
        simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_setOf_eq]
        tauto
      rw [htf, Finset.card_erase_of_mem (by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hρball, hρ0⟩), hcard]
      omega

    obtain ⟨S₁, m₁, g, hS₁, hm₁, hgdiff, hgne, hgfac⟩ := ih g₁ hg₁diff hg₁c hfin₁ hcard₁

    have hρS₁ : ρ ∉ S₁ := by
      intro hmem
      have := (hS₁ ρ hmem).2
      exact hg₁ρ this
    refine ⟨insert ρ S₁, fun x => if x = ρ then n else m₁ x, g, ?_, ?_, hgdiff, hgne, ?_⟩
    · intro σ hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσ₁
      · exact ⟨hρball, hρ0⟩
      · obtain ⟨hσball, hσ0⟩ := hS₁ σ hσ₁
        refine ⟨hσball, ?_⟩
        rw [hg₁fac σ (closedBall_subset_ball hRR hσball), hσ0, mul_zero]
    · intro σ hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσ₁
      · dsimp only
        rw [if_pos rfl, hn]
      · have hσρ : σ ≠ ρ := by
          intro h
          rw [h] at hσ₁
          exact hρS₁ hσ₁
        dsimp only
        rw [if_neg hσρ, hm₁ σ hσ₁]
        have hσball' : σ ∈ ball c R₁ :=
          closedBall_subset_ball hRR (hS₁ σ hσ₁).1
        have hord : analyticOrderAt f σ = analyticOrderAt g₁ σ := by
          apply analyticOrderAt_peel f g₁ ρ σ n hσρ
            ((hg₁diff.analyticOnNhd isOpen_ball) σ hσball')
          filter_upwards [isOpen_ball.mem_nhds hσball'] with w hw
          exact hg₁fac w hw
        rw [analyticOrderNatAt, analyticOrderNatAt, hord]
    · intro z hz
      rw [hg₁fac z hz, hgfac z hz, Finset.prod_insert hρS₁]
      dsimp only
      rw [if_pos rfl]
      have hcongr : ∏ σ ∈ S₁, (z - σ) ^ (if σ = ρ then n else m₁ σ)
          = ∏ σ ∈ S₁, (z - σ) ^ (m₁ σ) := by
        apply Finset.prod_congr rfl
        intro σ hσ
        rw [if_neg (by
          intro h
          rw [h] at hσ
          exact hρS₁ hσ)]
      rw [hcongr]
      ring
set_option maxHeartbeats 1000000 in
open Metric in
lemma peeled_g_bounds (f g : ℂ → ℂ) (c : ℂ) (R₁ r R₂ Mb ml : ℝ) (S : Finset ℂ)
    (m : ℂ → ℕ) (hr : 0 < r) (hrR₂ : r < R₂) (hR₂R₁ : R₂ < R₁)
    (hfb : ∀ z ∈ ball c R₁, ‖f z‖ ≤ Mb) (hml : 0 < ml) (hmlc : ml ≤ ‖f c‖)
    (hS : ∀ ρ ∈ S, ρ ∈ closedBall c r ∧ f ρ = 0)
    (hgdiff : DifferentiableOn ℂ g (ball c R₁))
    (hfac : ∀ z ∈ ball c R₁, f z = g z * ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) :
    ml / r ^ (∑ ρ ∈ S, m ρ) ≤ ‖g c‖ ∧
    ∀ z ∈ closedBall c R₂, ‖g z‖ ≤ Mb / (R₂ - r) ^ (∑ ρ ∈ S, m ρ) := by
  set K : ℕ := ∑ ρ ∈ S, m ρ with hK
  have hcball : c ∈ ball c R₁ := mem_ball_self (by linarith)
  have hMb0 : 0 ≤ Mb := le_trans (norm_nonneg _) (hfb c hcball)
  have hfc0 : f c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hmlc
    linarith
  have hnorm_eq : ∀ w ∈ ball c R₁, ‖f w‖ = ‖g w‖ * ∏ ρ ∈ S, ‖w - ρ‖ ^ (m ρ) := by
    intro w hw
    rw [hfac w hw, norm_mul, norm_prod]
    congr 1
    exact Finset.prod_congr rfl (fun ρ _ => norm_pow _ _)
  constructor
  ·
    have hcρ : ∀ ρ ∈ S, c ≠ ρ := by
      intro ρ hρ hc
      exact hfc0 (hc ▸ (hS ρ hρ).2)
    have hprod_pos : (0:ℝ) < ∏ ρ ∈ S, ‖c - ρ‖ ^ (m ρ) :=
      Finset.prod_pos (fun ρ hρ =>
        pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_ne (hcρ ρ hρ))) _)
    have hprod_le : ∏ ρ ∈ S, ‖c - ρ‖ ^ (m ρ) ≤ r ^ K := by
      rw [hK, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod
      · intro ρ _
        positivity
      · intro ρ hρ
        apply pow_le_pow_left₀ (norm_nonneg _)
        have := (hS ρ hρ).1
        rwa [mem_closedBall, dist_comm, dist_eq_norm] at this
    have hgc_eq : ‖g c‖ = ‖f c‖ / ∏ ρ ∈ S, ‖c - ρ‖ ^ (m ρ) := by
      rw [hnorm_eq c hcball]
      field_simp
    rw [hgc_eq]
    calc ml / r ^ K ≤ ‖f c‖ / r ^ K := by gcongr
      _ ≤ ‖f c‖ / ∏ ρ ∈ S, ‖c - ρ‖ ^ (m ρ) := by
          gcongr
  ·
    have hRr : (0:ℝ) < R₂ - r := by linarith
    have hRrK : (0:ℝ) < (R₂ - r) ^ K := by positivity
    have hbdry : ∀ w ∈ sphere c R₂, ‖g w‖ ≤ Mb / (R₂ - r) ^ K := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hwball : w ∈ ball c R₁ := by
        rw [mem_ball, dist_eq_norm, hw]
        linarith
      have hprod_ge : (R₂ - r) ^ K ≤ ∏ ρ ∈ S, ‖w - ρ‖ ^ (m ρ) := by
        rw [hK, ← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_le_prod
        · intro ρ _
          exact pow_nonneg hRr.le _
        · intro ρ hρ
          apply pow_le_pow_left₀ hRr.le
          have hρr := (hS ρ hρ).1
          rw [mem_closedBall, dist_comm, dist_eq_norm] at hρr
          calc R₂ - r ≤ ‖w - c‖ - ‖c - ρ‖ := by
                rw [hw]
                linarith
            _ ≤ ‖w - ρ‖ := by
                have h1 := norm_add_le (w - ρ) (ρ - c)
                have h2 : (w - ρ) + (ρ - c) = w - c := by ring
                rw [h2] at h1
                have h3 : ‖ρ - c‖ = ‖c - ρ‖ := by rw [norm_sub_rev]
                linarith
      have h1 : ‖g w‖ * (R₂ - r) ^ K ≤ Mb := by
        calc ‖g w‖ * (R₂ - r) ^ K ≤ ‖g w‖ * ∏ ρ ∈ S, ‖w - ρ‖ ^ (m ρ) := by
              gcongr
          _ = ‖f w‖ := (hnorm_eq w hwball).symm
          _ ≤ Mb := hfb w hwball
      exact (le_div_iff₀ hRrK).mpr h1
    intro z hz
    have hR₂0 : R₂ ≠ 0 := by linarith
    have hdccl : DiffContOnCl ℂ g (ball c R₂) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball c hR₂0]
      exact hgdiff.mono (closedBall_subset_ball hR₂R₁)
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdccl
    · intro w hw
      rw [frontier_ball c hR₂0] at hw
      exact hbdry w hw
    · rw [closure_ball c hR₂0]
      exact hz
set_option maxHeartbeats 1000000 in
open Metric in
theorem landau_log_deriv (f : ℂ → ℂ) (c : ℂ) (R₁ R Mb ml : ℝ) (hR : 0 < R)
    (hRR : 2 * R < R₁) (hf : DifferentiableOn ℂ f (ball c R₁))
    (hfb : ∀ z ∈ ball c R₁, ‖f z‖ ≤ Mb) (hml : 0 < ml) (hmlc : ml ≤ ‖f c‖) :
    ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ S, ρ ∈ closedBall c R ∧ f ρ = 0) ∧
      (∀ ρ ∈ S, m ρ = analyticOrderNatAt f ρ) ∧
      (∀ ρ ∈ closedBall c R, f ρ = 0 → ρ ∈ S) ∧
      ∀ z ∈ ball c (R / 4), (∀ ρ ∈ S, z ≠ ρ) →
        ‖logDeriv f z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖
          ≤ 8 * (Real.log (Mb / ml) + 1) / R := by
  have hRR₁ : R < R₁ := by linarith
  have hfc0 : f c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hmlc
    linarith
  have hfin := zeros_finite_of_ne_center f c R₁ R hR hRR₁ hf hfc0
  obtain ⟨S, m, g, hSz, hm, hgdiff, hgne, hfac⟩ :=
    exists_zero_factorization' c R₁ R hR hRR₁ hfin.toFinset.card f hf hfc0 hfin rfl
  obtain ⟨hanchor, hsup⟩ :=
    peeled_g_bounds f g c R₁ R (2 * R) Mb ml S m hR (by linarith) hRR
      hfb hml hmlc hSz hgdiff hfac
  set K : ℕ := ∑ ρ ∈ S, m ρ with hK
  have hRK : (0:ℝ) < R ^ K := by positivity
  have h2RR : 2 * R - R = R := by ring
  rw [h2RR] at hsup
  have hcomplete : ∀ ρ₀ ∈ closedBall c R, f ρ₀ = 0 → ρ₀ ∈ S := by
    intro ρ₀ hρ₀ hf0
    by_contra hρS
    have hfaceq := hfac ρ₀ ((closedBall_subset_ball hRR₁) hρ₀)
    rw [hf0] at hfaceq
    have hg0 : g ρ₀ ≠ 0 := hgne ρ₀ hρ₀
    have hprod : ∏ ρ ∈ S, (ρ₀ - ρ) ^ (m ρ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro ρ hρ
      exact pow_ne_zero _ (sub_ne_zero_of_ne (fun hEq => hρS (hEq ▸ hρ)))
    exact (mul_ne_zero hg0 hprod) hfaceq.symm
  refine ⟨S, m, hSz, hm, hcomplete, ?_⟩
  intro z hz hzS
  have hbound := landau_of_factorization f g c R (Mb / R ^ K) (ml / R ^ K) S m hR
    (fun w hw => hfac w (ball_subset_ball hRR₁.le hw))
    (hgdiff.mono (ball_subset_ball hRR₁.le))
    (fun w hw => hgne w (ball_subset_closedBall hw))
    (fun w hw => hsup w (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hw)))
    (by positivity) hanchor z hz hzS
  have hratio : Mb / R ^ K / (ml / R ^ K) = Mb / ml := by
    field_simp
  rwa [hratio] at hbound
set_option maxHeartbeats 1000000 in
open scoped ArithmeticFunction ArithmeticFunction.Moebius in
lemma LFunction_anchor_euler (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ)
    (hs : 1 < s.re) :
    (∑' n : ℕ, 1 / (n : ℝ) ^ s.re)⁻¹ ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  set S : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ s.re with hSdef
  have hmaj : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hS1 : (1:ℝ) ≤ S := by
    have h1 : 1 / ((1:ℕ) : ℝ) ^ s.re = 1 := by norm_num
    calc (1:ℝ) = 1 / ((1:ℕ) : ℝ) ^ s.re := h1.symm
      _ ≤ S := hmaj.le_tsum 1 (fun i _ => by positivity)
  have hS0 : (0:ℝ) < S := by linarith
  have hμsum : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s :=
    DirichletCharacter.LSeriesSummable_mul χ
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)

  have hMle : ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ ≤ S := by
    calc ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ ≤ ∑' n, ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s n‖ :=
          norm_tsum_le_tsum_norm hμsum.norm
      _ ≤ S := by
          apply hμsum.norm.tsum_mono hmaj
          intro n
          dsimp only
          rcases Nat.eq_zero_or_pos n with rfl | hn0
          · simp [LSeries.term_zero]
            positivity
          · rw [LSeries.term_of_ne_zero hn0.ne']
            rw [norm_div, Complex.norm_natCast_cpow_of_pos hn0]
            apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos
              (show (0:ℝ) < (n:ℝ) by exact_mod_cast hn0) s.re).le
            show ‖χ ((n : ZMod N)) * ((μ n : ℤ) : ℂ)‖ ≤ 1
            rw [norm_mul]
            calc ‖χ ((n : ZMod N))‖ * ‖((μ n : ℤ) : ℂ)‖
                ≤ 1 * 1 := by
                  apply mul_le_mul (χ.norm_le_one _) _ (norm_nonneg _) zero_le_one
                  rw [Complex.norm_intCast]
                  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
              _ = 1 := one_mul 1

  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h1 : (1:ℝ) ≤ ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) s‖ * S := by
    calc (1:ℝ) = ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) s * LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ := by rw [hmul, norm_one]
      _ = ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) s‖ * ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ := norm_mul _ _
      _ ≤ ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) s‖ * S := by
          apply mul_le_mul_of_nonneg_left hMle (norm_nonneg _)
  rw [inv_eq_one_div, div_le_iff₀ hS0]
  linarith
set_option maxHeartbeats 1000000 in
lemma tsum_one_div_nat_rpow_le (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ σ / (σ - 1) := by
  have hσ0 : (0:ℝ) < σ := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ1' : (0:ℝ) < σ - 1 := by linarith
  have hmaj : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro N
  rcases Nat.lt_or_ge N 2 with hN | hN
  ·
    interval_cases N
    · simp
      positivity
    · rw [Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow (by linarith), div_zero]
      positivity
  ·
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2) hN]
    have hhead : ∑ i ∈ Finset.Ico (0:ℕ) 2, 1 / (i : ℝ) ^ σ = 1 := by
      rw [Nat.Ico_zero_eq_range]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [Nat.cast_zero, Real.zero_rpow (by linarith), div_zero, zero_add]
      norm_num
    have htail : ∑ i ∈ Finset.Ico 2 N, 1 / (i : ℝ) ^ σ ≤ 1 / (σ - 1) := by
      have hshift : ∑ i ∈ Finset.Ico 2 N, 1 / (i : ℝ) ^ σ
          = ∑ i ∈ Finset.Ico 1 (N - 1), (fun x : ℝ => x ^ (-σ)) ((i + 1 : ℕ) : ℝ) := by
        rw [show (2:ℕ) = 1 + 1 by rfl, show N = (N - 1) + 1 by omega]
        rw [← Finset.sum_Ico_add]
        apply Finset.sum_congr rfl
        intro i hi
        simp only
        rw [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]
        congr 2
        push_cast
        ring
      rw [hshift]
      have hab : (1:ℕ) ≤ N - 1 := by omega
      have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Icc ((1:ℕ):ℝ) ((N-1:ℕ):ℝ)) := by
        intro x hx y hy hxy
        simp only
        have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos (by exact_mod_cast hx.1)
        have hy0 : (0:ℝ) < y := lt_of_lt_of_le hx0 hxy
        rw [Real.rpow_neg hx0.le, Real.rpow_neg hy0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx0 σ)
          (Real.rpow_le_rpow hx0.le hxy hσ0.le)
      have hint := AntitoneOn.sum_le_integral_Ico hab hanti
      apply le_trans hint
      have hN1 : ((1:ℕ):ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hab
      have h0mem : (0:ℝ) ∉ Set.uIcc ((1:ℕ):ℝ) ((N-1:ℕ):ℝ) := by
        rw [Set.uIcc_of_le hN1]
        rintro ⟨h0, -⟩
        norm_num at h0
      rw [integral_rpow (Or.inr ⟨by linarith, h0mem⟩)]
      rw [Nat.cast_one, Real.one_rpow]
      have hpow0 : (0:ℝ) ≤ ((N - 1 : ℕ) : ℝ) ^ (-σ + 1) :=
        Real.rpow_nonneg (by linarith) _
      have heq : (((N - 1 : ℕ) : ℝ) ^ (-σ + 1) - 1) / (-σ + 1)
          = (1 - ((N - 1 : ℕ) : ℝ) ^ (-σ + 1)) / (σ - 1) := by
        rw [show (-σ + 1) = -(σ - 1) by ring, div_neg, ← neg_div]
        congr 1
        ring
      rw [heq]
      gcongr
      linarith
    calc ∑ i ∈ Finset.Ico (0:ℕ) 2, 1 / (i : ℝ) ^ σ + ∑ i ∈ Finset.Ico (2:ℕ) N, 1 / (i : ℝ) ^ σ
        ≤ 1 + 1 / (σ - 1) := by
          rw [hhead]
          linarith [htail]
      _ = σ / (σ - 1) := by
          field_simp
          ring
set_option maxHeartbeats 1000000 in
lemma LFunction_anchor_quantitative (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ) (hs : 1 < s.re) :
    (s.re - 1) / s.re ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hσ1' : (0:ℝ) < s.re - 1 := by linarith
  have hσ0 : (0:ℝ) < s.re := by linarith
  have hmaj : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hS1 : (1:ℝ) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
    have h1 : 1 / ((1:ℕ) : ℝ) ^ s.re = 1 := by norm_num
    calc (1:ℝ) = 1 / ((1:ℕ) : ℝ) ^ s.re := h1.symm
      _ ≤ _ := hmaj.le_tsum 1 (fun i _ => by positivity)
  have hS0 : (0:ℝ) < ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by linarith
  calc (s.re - 1) / s.re = (s.re / (s.re - 1))⁻¹ := by
        rw [inv_div]
    _ ≤ (∑' n : ℕ, 1 / (n : ℝ) ^ s.re)⁻¹ :=
        inv_anti₀ hS0 (tsum_one_div_nat_rpow_le s.re hs)
    _ ≤ ‖DirichletCharacter.LFunction χ s‖ := LFunction_anchor_euler N χ s hs
set_option maxHeartbeats 1000000 in
open Metric in
theorem landau_LFunction (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (σ₀ t : ℝ) (hσ₀ : 1 < σ₀) (hσ₀2 : σ₀ ≤ 2) :
    ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ S, ρ ∈ closedBall ((σ₀ : ℂ) + t * Complex.I) (1/5) ∧
        DirichletCharacter.LFunction χ ρ = 0) ∧
      (∀ ρ ∈ S, m ρ = analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) ∧
      (∀ ρ ∈ closedBall ((σ₀ : ℂ) + t * Complex.I) (1/5),
        DirichletCharacter.LFunction χ ρ = 0 → ρ ∈ S) ∧
      (∀ ρ ∈ S, 1 ≤ m ρ) ∧
      ∀ z ∈ ball ((σ₀ : ℂ) + t * Complex.I) (1/20), (∀ ρ ∈ S, z ≠ ρ) →
        ‖logDeriv (DirichletCharacter.LFunction χ) z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖
          ≤ 40 * (Real.log ((N : ℝ) * (2 * |t| + 7) * σ₀ / (σ₀ - 1)) + 1) := by
  set c : ℂ := (σ₀ : ℂ) + t * Complex.I with hc
  have hcre : c.re = σ₀ := by
    rw [hc]
    simp
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set Mb : ℝ := (N : ℝ) * (2 * |t| + 7) with hMb
  set ml : ℝ := (σ₀ - 1) / σ₀ with hml_def
  have hml : 0 < ml := div_pos (by linarith) (by linarith)
  have hmlc : ml ≤ ‖DirichletCharacter.LFunction χ c‖ := by
    have := LFunction_anchor_quantitative N χ c (by rw [hcre]; exact hσ₀)
    rwa [hcre] at this
  have hfb : ∀ z ∈ ball c (1/2), ‖DirichletCharacter.LFunction χ z‖ ≤ Mb := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hre : (1/2 : ℝ) ≤ z.re := by
      have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      have h2 : |z.re - c.re| < 1/2 := by
        rw [← Complex.sub_re]
        exact lt_of_le_of_lt h1 hz
      have h3 := (abs_lt.mp h2).1
      rw [hcre] at h3
      linarith
    have hnorm : ‖z‖ ≤ |t| + 5/2 := by
      have hcnorm : ‖c‖ ≤ σ₀ + |t| := by
        calc ‖c‖ ≤ ‖(σ₀ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |σ₀| + |t| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
              simp [Real.norm_eq_abs]
          _ = σ₀ + |t| := by rw [abs_of_pos (by linarith)]
      calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ (σ₀ + |t|) + 1/2 := by
            apply add_le_add hcnorm hz.le
        _ ≤ |t| + 5/2 := by linarith
    have hw := LFunction_window_bound N χ hχ (1/2) (|t| + 5/2) (by norm_num)
      (by positivity) z hre hnorm
    calc ‖DirichletCharacter.LFunction χ z‖ ≤ (N : ℝ) * (2 + (|t| + 5/2) / (1/2)) := hw
      _ = Mb := by
          rw [hMb]
          ring
  obtain ⟨S, m, hSz, hm, hcomp, hbound⟩ := landau_log_deriv
    (DirichletCharacter.LFunction χ) c (1/2) (1/5) Mb ml (by norm_num) (by norm_num)
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn) hfb hml hmlc
  have hLne : DirichletCharacter.LFunction χ 2 ≠ 0 := by
    have h2 := LFunction_two_lower_uniform N χ hχ
    intro h0
    rw [h0, norm_zero] at h2
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hmpos : ∀ ρ ∈ S, 1 ≤ m ρ := by
    intro ρ hρ
    have hLρ : DirichletCharacter.LFunction χ ρ = 0 := (hSz ρ hρ).2
    have hAnal : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ :=
      (DirichletCharacter.differentiable_LFunction hχ).analyticAt ρ
    have hordtop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
      intro htop
      have hev := analyticOrderAt_eq_top.mp htop
      have hanalU : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
        fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
      have hzero := hanalU.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ ρ) hev
      exact hLne (hzero (Set.mem_univ 2))
    have hordzero : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
      intro h0
      rcases analyticOrderAt_eq_zero.mp h0 with h | h
      · exact h hAnal
      · exact h hLρ
    rw [hm ρ hρ, analyticOrderNatAt]
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    rcases ENat.toNat_eq_zero.mp h0 with h | h
    · exact hordzero h
    · exact hordtop h
  refine ⟨S, m, hSz, hm, hcomp, hmpos, ?_⟩
  intro z hz hzS
  have hz' : z ∈ ball c ((1/5) / 4) := by
    rw [show ((1:ℝ)/5) / 4 = 1/20 by norm_num]
    exact hz
  have hb := hbound z hz' hzS
  have hconst : 8 * (Real.log (Mb / ml) + 1) / (1/5)
      = 40 * (Real.log (Mb / ml) + 1) := by ring
  have hratio : Mb / ml = (N : ℝ) * (2 * |t| + 7) * σ₀ / (σ₀ - 1) := by
    rw [hMb, hml_def]
    field_simp
  rw [hconst, hratio] at hb
  exact hb
set_option maxHeartbeats 1000000 in
open Metric ArithmeticFunction in
open scoped ArithmeticFunction in
theorem zero_bound_uniform (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (β γ : ℝ) (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + γ * Complex.I) = 0)
    (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hnear : σ - β ≤ 1/5) :
    (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + γ * Complex.I)).re
      ≤ 40 * (Real.log ((N : ℝ) * (2 * |γ| + 7) * σ / (σ - 1)) + 1) - 1 / (σ - β) := by
  set c : ℂ := (σ : ℂ) + γ * Complex.I with hc
  set ρ₀ : ℂ := (β : ℂ) + γ * Complex.I with hρ₀def
  have hcre : c.re = σ := by rw [hc]; simp
  have hρ₀re : ρ₀.re = β := by rw [hρ₀def]; simp
  have hcre1 : 1 < c.re := by rw [hcre]; exact hσ1

  have hzlt : ∀ w : ℂ, DirichletCharacter.LFunction χ w = 0 → w.re < 1 := by
    intro w hw
    by_contra hwre
    push_neg at hwre
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hwre hw
  have hβ1 : β < 1 := by
    have := hzlt ρ₀ hzero
    rwa [hρ₀re] at this
  have hβσ : β < σ := by linarith
  have hσβ0 : (0:ℝ) < σ - β := by linarith
  obtain ⟨S, m, hSz, hm, hcomp, hmpos, hbound⟩ := landau_LFunction N χ hχ σ γ hσ1 hσ2
  have hρ₀ball : ρ₀ ∈ closedBall c (1/5) := by
    rw [mem_closedBall, dist_eq_norm]
    have hdiff : ρ₀ - c = ((β - σ : ℝ) : ℂ) := by
      rw [hρ₀def, hc]
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hρ₀S : ρ₀ ∈ S := hcomp ρ₀ hρ₀ball hzero
  have hcz : c ∈ ball c (1/20) := mem_ball_self (by norm_num)
  have hzS : ∀ ρ ∈ S, c ≠ ρ := by
    intro ρ hρ hEq
    have hLρ := (hSz ρ hρ).2
    rw [← hEq] at hLρ
    have := hzlt c hLρ
    rw [hcre] at this
    linarith
  have hb := hbound c hcz hzS

  have hreS : ∀ ρ ∈ S, 0 ≤ ((m ρ : ℂ) / (c - ρ)).re := by
    intro ρ hρ
    have hρre : ρ.re < 1 := hzlt ρ (hSz ρ hρ).2
    rw [div_eq_mul_inv, show ((m ρ : ℕ) : ℂ) = (((m ρ : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.inv_re]
    apply mul_nonneg (Nat.cast_nonneg _)
    apply div_nonneg _ (Complex.normSq_nonneg _)
    rw [Complex.sub_re, hcre]
    linarith

  have hterm : 1 / (σ - β) ≤ ((m ρ₀ : ℂ) / (c - ρ₀)).re := by
    have hdiff : c - ρ₀ = ((σ - β : ℝ) : ℂ) := by
      rw [hρ₀def, hc]
      push_cast
      ring
    rw [hdiff, show ((m ρ₀ : ℕ) : ℂ) = (((m ρ₀ : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_div, Complex.ofReal_re]
    gcongr
    exact_mod_cast hmpos ρ₀ hρ₀S

  have hsum : 1 / (σ - β) ≤ (∑ ρ ∈ S, (m ρ : ℂ) / (c - ρ)).re := by
    rw [Complex.re_sum]
    calc 1 / (σ - β) ≤ ((m ρ₀ : ℂ) / (c - ρ₀)).re := hterm
      _ ≤ ∑ ρ ∈ S, ((m ρ : ℂ) / (c - ρ)).re :=
          Finset.single_le_sum hreS hρ₀S
  have hrediff : -(40 * (Real.log ((N : ℝ) * (2 * |γ| + 7) * σ / (σ - 1)) + 1))
      ≤ (logDeriv (DirichletCharacter.LFunction χ) c
          - ∑ ρ ∈ S, (m ρ : ℂ) / (c - ρ)).re := by
    have habs := (Complex.abs_re_le_norm _).trans hb
    linarith [(abs_le.mp habs).1]
  have hident : LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) c = - logDeriv (DirichletCharacter.LFunction χ) c := by
    rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq _ hcre1,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hcre1,
      ← DirichletCharacter.LFunction_eq_LSeries _ hcre1, neg_div, ← logDeriv_apply]
  rw [hident, Complex.neg_re]
  rw [Complex.sub_re] at hrediff
  linarith [hrediff, hsum]
set_option maxHeartbeats 1000000 in
open Metric ArithmeticFunction in
open scoped ArithmeticFunction in
theorem growth_bound_uniform (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (t σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + t * Complex.I)).re
      ≤ 40 * (Real.log ((N : ℝ) * (2 * |t| + 7) * σ / (σ - 1)) + 1) := by
  set c : ℂ := (σ : ℂ) + t * Complex.I with hc
  have hcre : c.re = σ := by rw [hc]; simp
  have hcre1 : 1 < c.re := by rw [hcre]; exact hσ1
  have hzlt : ∀ w : ℂ, DirichletCharacter.LFunction χ w = 0 → w.re < 1 := by
    intro w hw
    by_contra hwre
    push_neg at hwre
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hwre hw
  obtain ⟨S, m, hSz, hm, hcomp, hmpos, hbound⟩ := landau_LFunction N χ hχ σ t hσ1 hσ2
  have hcz : c ∈ ball c (1/20) := mem_ball_self (by norm_num)
  have hzS : ∀ ρ ∈ S, c ≠ ρ := by
    intro ρ hρ hEq
    have hLρ := (hSz ρ hρ).2
    rw [← hEq] at hLρ
    have := hzlt c hLρ
    rw [hcre] at this
    linarith
  have hb := hbound c hcz hzS
  have hreS : ∀ ρ ∈ S, 0 ≤ ((m ρ : ℂ) / (c - ρ)).re := by
    intro ρ hρ
    have hρre : ρ.re < 1 := hzlt ρ (hSz ρ hρ).2
    rw [div_eq_mul_inv, show ((m ρ : ℕ) : ℂ) = (((m ρ : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.inv_re]
    apply mul_nonneg (Nat.cast_nonneg _)
    apply div_nonneg _ (Complex.normSq_nonneg _)
    rw [Complex.sub_re, hcre]
    linarith
  have hsum : 0 ≤ (∑ ρ ∈ S, (m ρ : ℂ) / (c - ρ)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg hreS
  have hrediff : -(40 * (Real.log ((N : ℝ) * (2 * |t| + 7) * σ / (σ - 1)) + 1))
      ≤ (logDeriv (DirichletCharacter.LFunction χ) c
          - ∑ ρ ∈ S, (m ρ : ℂ) / (c - ρ)).re := by
    have habs := (Complex.abs_re_le_norm _).trans hb
    linarith [(abs_le.mp habs).1]
  have hident : LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) c = - logDeriv (DirichletCharacter.LFunction χ) c := by
    rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq _ hcre1,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hcre1,
      ← DirichletCharacter.LFunction_eq_LSeries _ hcre1, neg_div, ← logDeriv_apply]
  rw [hident, Complex.neg_re]
  rw [Complex.sub_re] at hrediff
  linarith [hrediff, hsum]
set_option maxHeartbeats 1000000 in
lemma three_four_one_complex (w : ℂ) (hw : ‖w‖ = 1) :
    0 ≤ (3 + 4 * w + w ^ 2).re := by
  have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h : (w.re * w.re + w.im * w.im : ℝ) = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]; norm_num
    nlinarith [h]
  have h2 : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_im, h2]
  nlinarith [sq_nonneg (w.re + 1), h1]
set_option maxHeartbeats 1000000 in
lemma three_four_one_char (w₀ u : ℂ) (h₀ : ‖w₀‖ = 1) (hu : ‖u‖ = 1) :
    0 ≤ (3 + 4 * (w₀ * u) + (w₀ * u) ^ 2).re := by
  apply three_four_one_complex
  rw [norm_mul, h₀, hu, mul_one]
set_option maxHeartbeats 1000000 in
open Complex in
lemma norm_nat_cpow_I (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : ‖(n : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp [Complex.mul_re, Complex.mul_im]
set_option maxHeartbeats 1000000 in
open Complex in
lemma term_combination_re_nonneg (n : ℕ) (hn : 1 ≤ n) (σ t : ℝ) (c0 c1 c2 : ℂ)
    (hcase : (c0 = 0 ∧ c1 = 0 ∧ c2 = 0) ∨ (c0 = 1 ∧ ‖c1‖ = 1 ∧ c2 = c1 ^ 2)) :
    0 ≤ (3 * (c0 * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (σ : ℂ))
       + 4 * (c1 * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + t * I))
       + (c2 * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + 2 * t * I))).re := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn
  rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · subst h0 h1 h2; simp
  · subst h0 h2
    have hd1 : (n : ℂ) ^ ((σ : ℂ) + t * I) = (n : ℂ) ^ (σ : ℂ) * (n : ℂ) ^ ((t : ℂ) * I) := by
      rw [← Complex.cpow_add _ _ hn0]
    have hd2 : (n : ℂ) ^ ((σ : ℂ) + 2 * t * I)
        = (n : ℂ) ^ (σ : ℂ) * ((n : ℂ) ^ ((t : ℂ) * I)) ^ 2 := by
      rw [show (σ : ℂ) + 2 * (t : ℂ) * I = (σ : ℂ) + (t : ℂ) * I + (t : ℂ) * I by ring,
        Complex.cpow_add _ _ hn0, Complex.cpow_add _ _ hn0, sq]
      try ring
    rw [hd1, hd2]
    set P : ℂ := (n : ℂ) ^ (σ : ℂ) with hP
    set U : ℂ := (n : ℂ) ^ ((t : ℂ) * I) with hU
    set vm : ℝ := ArithmeticFunction.vonMangoldt n with hvm
    have hUnorm : ‖U‖ = 1 := norm_nat_cpow_I n hn t
    have hUne : U ≠ 0 := by
      intro h; rw [h, norm_zero] at hUnorm; norm_num at hUnorm
    have hPreal : P = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [hP, ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ (n:ℝ))]
    have hPpos : (0 : ℝ) < (n : ℝ) ^ σ := by positivity
    have hPne : P ≠ 0 := by rw [hPreal]; exact_mod_cast ne_of_gt hPpos
    have key : 3 * ((1 : ℂ) * (vm : ℂ) / P) + 4 * (c1 * (vm : ℂ) / (P * U))
        + c1 ^ 2 * (vm : ℂ) / (P * U ^ 2)
        = (((vm / (n : ℝ) ^ σ : ℝ)) : ℂ) * (3 + 4 * (c1 * U⁻¹) + (c1 * U⁻¹) ^ 2) := by
      rw [hPreal]; push_cast; field_simp; try ring
    rw [key, Complex.re_ofReal_mul]
    apply mul_nonneg
    · apply div_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_of_lt hPpos)
    · exact three_four_one_char c1 U⁻¹ h1 (by rw [norm_inv, hUnorm, inv_one])
set_option maxHeartbeats 1000000 in
lemma char_triple_dichotomy {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (((1 : DirichletCharacter ℂ N) (n : ZMod N) = 0 ∧ χ (n : ZMod N) = 0
        ∧ (χ ^ 2) (n : ZMod N) = 0)
     ∨ ((1 : DirichletCharacter ℂ N) (n : ZMod N) = 1 ∧ ‖χ (n : ZMod N)‖ = 1
        ∧ (χ ^ 2) (n : ZMod N) = (χ (n : ZMod N)) ^ 2)) := by
  by_cases h : IsUnit (n : ZMod N)
  · right
    refine ⟨MulChar.one_apply h, ?_, MulChar.pow_apply' χ (by norm_num) _⟩
    obtain ⟨u, hu⟩ := h
    rw [← hu]; exact χ.unit_norm_eq_one u
  · exact Or.inl ⟨MulChar.map_nonunit _ h, MulChar.map_nonunit _ h, MulChar.map_nonunit _ h⟩
set_option maxHeartbeats 1000000 in
open ArithmeticFunction Complex in
open scoped ArithmeticFunction in
lemma logDeriv_combo_re_nonneg {N : ℕ} (χ : DirichletCharacter ℂ N) (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ (3 * LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ)
       + 4 * LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + t * I)
       + LSeries ((fun n : ℕ ↦ ((χ ^ 2) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + 2 * t * I)).re := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + t * I).re := by simp; linarith
  have hs2 : 1 < ((σ : ℂ) + 2 * t * I).re := by simp; linarith
  have S0 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ N) hs0
  have S1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have S2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hs2
  simp only [LSeries]
  have H := ((S0.hasSum.mul_left 3).add (S1.hasSum.mul_left 4)).add S2.hasSum
  rw [← H.tsum_eq, re_tsum H.summable]
  apply tsum_nonneg
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [Pi.mul_apply]
    exact term_combination_re_nonneg n (Nat.one_le_iff_ne_zero.mpr hn) σ t _ _ _
      (char_triple_dichotomy χ n)
set_option maxHeartbeats 1000000 in
lemma combined_bound_from_ingredients (β σ K A₀ A₁ A₂ : ℝ)
    (hcombo : 0 ≤ 3 * A₀ + 4 * A₁ + A₂)
    (hpole : A₀ ≤ 1 / (σ - 1) + K) (hzero : A₁ ≤ K - 1 / (σ - β)) (hgrowth : A₂ ≤ K) :
    1 / (σ - β) ≤ 3 / (4 * (σ - 1)) + 2 * K := by
  have hbridge : 3 / 4 * (1 / (σ - 1)) = 3 / (4 * (σ - 1)) := by
    rw [div_mul_div_comm]; norm_num
  linarith [hcombo, hpole, hzero, hgrowth, hbridge]
set_option maxHeartbeats 1000000 in
open ArithmeticFunction Complex in
open scoped ArithmeticFunction in
theorem dvp_zero_free_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ ≠ 1 → χ ^ 2 ≠ 1 → ∀ β γ : ℝ,
      DirichletCharacter.LFunction χ ((β : ℂ) + γ * Complex.I) = 0 →
      β ≤ 1 - 1 / (335 * (1360 + C) * (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20)) := by
  obtain ⟨KP, hKP⟩ := twist_re_le_uniform
  set KP' : ℝ := max KP 1 with hKP'def
  have hKP'1 : 1 ≤ KP' := le_max_right _ _
  have hKPle : KP ≤ KP' := le_max_left _ _
  refine ⟨KP', hKP'1, ?_⟩
  intro N _ χ hχ hχ2 β γ hzero
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h47 : (0:ℝ) < 4 * |γ| + 7 := by positivity
  have harg1 : (1:ℝ) ≤ (N : ℝ) * (4 * |γ| + 7) := by nlinarith [abs_nonneg γ]
  have hL₀ : 0 ≤ Real.log ((N : ℝ) * (4 * |γ| + 7)) := Real.log_nonneg harg1
  set M : ℝ := 80 * (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20) + 20 * KP' + 24000 with hMdef
  have hM25600 : 25600 ≤ M := by rw [hMdef]; nlinarith
  have hM0 : (0:ℝ) < M := by linarith
  set σ : ℝ := 1 + 1 / (100 * M) with hσdef
  have hinv0 : (0:ℝ) < 1 / (100 * M) := by
    apply div_pos one_pos
    linarith
  have hσ1 : 1 < σ := by rw [hσdef]; linarith
  have hσ0 : (0:ℝ) < σ := by linarith
  have hσ2 : σ ≤ 2 := by
    rw [hσdef]
    have h1 : 1 / (100 * M) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hσ1' : σ - 1 = 1 / (100 * M) := by rw [hσdef]; ring
  have hβ1 : β < 1 := by
    by_contra hβ'
    push_neg at hβ'
    have hre : (1:ℝ) ≤ ((β : ℂ) + γ * Complex.I).re := by simp; linarith
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hre hzero
  have hσβ0 : (0:ℝ) < σ - β := by linarith

  set sM : ℝ := M ^ ((1:ℝ)/2) with hsMdef
  have hsM0 : 0 ≤ sM := Real.rpow_nonneg hM0.le _
  have hsq : sM ^ (2:ℕ) = M := by
    rw [hsMdef, ← Real.rpow_natCast (M ^ ((1:ℝ)/2)) 2, ← Real.rpow_mul hM0.le]
    norm_num
  have h160 : 160 ≤ sM := by nlinarith [hsq, hM25600, hsM0]
  have hlogM : Real.log M ≤ 2 * sM := by
    have h := Real.log_le_rpow_div hM0.le (show (0:ℝ) < 1/2 by norm_num)
    rw [← hsMdef] at h
    linarith
  have h80s : 80 * sM ≤ M / 2 := by nlinarith [hsq, h160, hsM0]

  have hNne : ((N:ℝ)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hN1)
  have h47ne : (4 * |γ| + 7 : ℝ) ≠ 0 := ne_of_gt h47
  have hσne : σ ≠ 0 := ne_of_gt hσ0
  have hMne : M ≠ 0 := ne_of_gt hM0

  have hKA : 40 * (Real.log ((N : ℝ) * (4 * |γ| + 7) * σ / (σ - 1)) + 1) ≤ M := by
    have hlogσ : Real.log σ ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos hσ0
      have hσ1e : σ - 1 ≤ 1 := by
        rw [hσ1', div_le_one (by linarith)]
        linarith
      linarith
    have hlog100 : Real.log 100 ≤ 18 := by
      have h10 : Real.log 10 ≤ 9 := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)
        linarith
      have h100 : Real.log 100 = Real.log 10 + Real.log 10 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hsplit : (N : ℝ) * (4 * |γ| + 7) * σ / (σ - 1)
        = (N : ℝ) * (4 * |γ| + 7) * σ * (100 * M) := by
      rw [hσ1', div_eq_mul_inv, one_div, inv_inv]
    rw [hsplit]
    have hlogprod : Real.log ((N : ℝ) * (4 * |γ| + 7) * σ * (100 * M))
        = Real.log ((N : ℝ) * (4 * |γ| + 7)) + Real.log σ
          + (Real.log 100 + Real.log M) := by
      rw [Real.log_mul (mul_ne_zero (mul_ne_zero hNne h47ne) hσne)
          (by norm_num; exact hMne : (100 * M : ℝ) ≠ 0),
        Real.log_mul (mul_ne_zero hNne h47ne) hσne,
        Real.log_mul (by norm_num : (100:ℝ) ≠ 0) hMne]
    rw [hlogprod]
    have hM40 : 80 * Real.log ((N : ℝ) * (4 * |γ| + 7)) + 1600 ≤ M := by
      rw [hMdef]
      nlinarith
    nlinarith [hlogσ, hlog100, hlogM, h80s]

  rcases le_or_gt (σ - β) (1/5) with hnear | hfar
  swap
  · have hsmall : 1 / (100 * M) ≤ (1:ℝ) / 2560000 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith
    rw [hσdef] at hfar
    have hβfar : β < (0.81 : ℝ) := by linarith
    have hCbig : (10:ℝ) ≤ 335 * (1360 + KP')
        * (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20) := by nlinarith
    have hfrac : 1 / (335 * (1360 + KP') * (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20))
        ≤ 1/10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hCbig
    linarith

  · have hcombo := logDeriv_combo_re_nonneg χ σ γ hσ1
    have hlin : (3 * LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ)
         + 4 * LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + γ * I)
         + LSeries ((fun n : ℕ ↦ ((χ ^ 2) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + 2 * γ * I)).re
        = 3 * (LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ)).re
          + 4 * (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + γ * I)).re
          + (LSeries ((fun n : ℕ ↦ ((χ ^ 2) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + 2 * γ * I)).re := by
      simp [Complex.add_re, Complex.mul_re]
    rw [hlin] at hcombo
    have hpole : (LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ : ℂ)).re
        ≤ 1 / (σ - 1) + M := by
      have h := hKP N (1 : DirichletCharacter ℂ N) 0 σ hσ1 hσ2
      have hpt : ((σ : ℂ) + ((0:ℝ) : ℂ) * I) = (σ : ℂ) := by push_cast; ring
      rw [hpt] at h
      have hKPM : KP ≤ M := by
        rw [hMdef]
        nlinarith
      linarith
    have hzb := zero_bound_uniform N χ hχ β γ hzero σ hσ1 hσ2 hnear
    have hKU5 : 40 * (Real.log ((N : ℝ) * (2 * |γ| + 7) * σ / (σ - 1)) + 1)
        ≤ 40 * (Real.log ((N : ℝ) * (4 * |γ| + 7) * σ / (σ - 1)) + 1) := by
      have hle : (N : ℝ) * (2 * |γ| + 7) * σ / (σ - 1)
          ≤ (N : ℝ) * (4 * |γ| + 7) * σ / (σ - 1) := by
        apply div_le_div_of_nonneg_right _ (by rw [hσ1']; exact hinv0.le)
        have h1 : (N:ℝ) * (2 * |γ| + 7) ≤ (N:ℝ) * (4 * |γ| + 7) := by
          nlinarith [abs_nonneg γ]
        exact mul_le_mul_of_nonneg_right h1 hσ0.le
      have hpos : (0:ℝ) < (N : ℝ) * (2 * |γ| + 7) * σ / (σ - 1) := by
        rw [hσ1']
        have h27 : (0:ℝ) < (N:ℝ) * (2 * |γ| + 7) := by nlinarith [abs_nonneg γ]
        have := mul_pos h27 hσ0
        exact div_pos this hinv0
      have := Real.log_le_log hpos hle
      linarith
    have hzero' : (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + γ * I)).re ≤ M - 1 / (σ - β) := by
      linarith [hzb, hKA, hKU5]
    have hgb := growth_bound_uniform N (χ ^ 2) hχ2 (2 * γ) σ hσ1 hσ2
    have hpt2 : ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) = ((σ : ℂ) + 2 * (γ : ℂ) * I) := by
      push_cast
      ring
    rw [hpt2] at hgb
    have habs2 : (2:ℝ) * |2 * γ| + 7 = 4 * |γ| + 7 := by
      rw [abs_mul, abs_two]
      ring
    rw [habs2] at hgb
    have hgrowth : (LSeries ((fun n : ℕ ↦ ((χ ^ 2) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((σ : ℂ) + 2 * γ * I)).re ≤ M := by
      linarith [hKA]
    have hcb := combined_bound_from_ingredients β σ M _ _ _ hcombo hpole hzero' hgrowth
    have h34 : 3 / (4 * (σ - 1)) = 75 * M := by
      rw [hσ1']
      rw [div_eq_iff (by
        have : (0:ℝ) < 4 * (1 / (100 * M)) := by linarith
        exact ne_of_gt this)]
      field_simp
      ring
    rw [h34] at hcb
    have h77 : 1 / (σ - β) ≤ 77 * M := by linarith
    have hgap : 1 / (77 * M) ≤ σ - β := by
      have h77M0 : (0:ℝ) < 77 * M := by linarith
      rw [div_le_iff₀ h77M0]
      rw [div_le_iff₀ hσβ0] at h77
      nlinarith [h77]
    have hβbound : β ≤ 1 - 1 / (335 * M) := by
      have hstep : β ≤ σ - 1 / (77 * M) := by linarith
      rw [hσdef] at hstep
      have e1 : 1 / (100 * M) - 1 / (77 * M) = - (23 / (7700 * M)) := by
        field_simp
        ring
      have e2 : 1 / (335 * M) ≤ 23 / (7700 * M) := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 335 * M)
          (by linarith : (0:ℝ) < 7700 * M)]
        nlinarith
      linarith
    have hMC : 335 * M ≤ 335 * (1360 + KP')
        * (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20) := by
      rw [hMdef]
      nlinarith [hL₀, hKP'1]
    have hfinal : 1 / (335 * (1360 + KP') * (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20))
        ≤ 1 / (335 * M) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hMC
    linarith
section ConjSymmetry
open Finset Filter Metric Topology
end ConjSymmetry
section ZetaWindow
open Finset Filter Topology Metric
end ZetaWindow
section TrivCharHeight
open Metric
end TrivCharHeight
section Quad341
open Metric
end Quad341
open PowerSeries ArithmeticFunction Finset Filter
section LandauCount
open Metric
end LandauCount
open DirichletCharacter Complex Metric
section CrossFileInputs
open DirichletCharacter Complex Metric MeasureTheory
open DirichletCharacter Complex Metric MeasureTheory
namespace GoldbachChain
open Finset
namespace MinSum
open Finset
section VaughanDecomposition
open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
end VaughanDecomposition
end MinSum
open MinSum
open Finset
namespace MinorArc
end MinorArc
namespace MinorArc
open Finset
section VonMangoldtParseval
open ArithmeticFunction
open scoped ArithmeticFunction
end VonMangoldtParseval
section ArcDecomposition
open ArithmeticFunction
open scoped ArithmeticFunction
end ArcDecomposition
end MinorArc
open MinorArc
open scoped ArithmeticFunction
section CrossFileInputs
end CrossFileInputs
section CrossFileInputsD
end CrossFileInputsD
section CrossFileInputsE
end CrossFileInputsE
section CrossFileInputsMinor
end CrossFileInputsMinor
open scoped ArithmeticFunction
open Finset
section CrossFileInputs
end CrossFileInputs
namespace MajorArcMainTerm
end MajorArcMainTerm
open MajorArcMainTerm
open Finset
section B1
open MeasureTheory
end B1
section B2
open MeasureTheory
end B2
section B3
end B3
section B4
open MeasureTheory
end B4
open MeasureTheory
section Inputs
end Inputs
open Finset
section Inputs
end Inputs
section TruncationMinkowski
end TruncationMinkowski
section EpsSmall
open Filter Topology
end EpsSmall
section TruncFinal
open Filter Topology
end TruncFinal
section SingSeriesBridge
end SingSeriesBridge
section HabB
open MeasureTheory Finset
end HabB
open Finset
namespace GoldbachReduction
variable (Bad : ℕ → Prop) [DecidablePred Bad]
open ArithmeticFunction
open scoped ArithmeticFunction
section PhaseF
open scoped ArithmeticFunction
open ArithmeticFunction
end PhaseF
end GoldbachReduction
namespace GoldbachReduction
end GoldbachReduction
end GoldbachChain
end CrossFileInputs
end

/-- Step H1 of reductions/erdos-689.R1.H3.R1.H2.R1.H2.R1.lean: de la Vallée Poussin zero-free region for χ² ≠ 1
(Palomar 54f2725, GoldbachChainMaster.lean:2785 `dvp_zero_free_uniform`). -/
theorem OMA.solution : OMA.R_erdos_689_R1_H3_R1_H2_R1_H2_R1.H1 := dvp_zero_free_uniform
