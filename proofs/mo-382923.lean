import OMAStatements.S_mo_382923

open OMA.S_mo_382923 MeasureTheory
open scoped ContDiff
namespace DiffusionBalance
noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}
private abbrev Smooth (f : E n → ℝ) := ContDiff ℝ ∞ f

private theorem dp {f : E n → ℝ} (hf : Smooth f) (i : Fin n) : Smooth (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem prod {f g : E n → ℝ} (hf : Smooth f) (hg : Smooth g) (i : Fin n) (x : E n) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  have df := hf.differentiable (by simp) x
  have dg := hg.differentiable (by simp) x
  change pd i (f * g) x = _
  unfold pd
  rw [(df.hasFDerivAt.mul dg.hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

-- Carry integrability along with the integration by parts identity.
private structure Pair (u v : E n → ℝ) : Prop where
  left : Integrable u
  right : Integrable v
  eq : (∫ x, u x) = ∫ x, v x

private theorem sumPair {α : Type} [Fintype α] {u v : α → E n → ℝ}
    (h : ∀ i, Pair (u i) (v i)) :
    Pair (fun x => ∑ i, u i x) (fun x => ∑ i, v i x) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).left),
    integrable_finsetSum _ (fun i _ => (h i).right), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).left),
    integral_finsetSum _ (fun i _ => (h i).right)]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

private theorem ibp {f g : E n → ℝ} (hf : Smooth f) (cf : HasCompactSupport f)
    (hg : Smooth g) (i : Fin n) :
    Pair (fun x => f x * pd i g x) (fun x => -(pd i f x * g x)) := by
  have hi : Integrable (fun x => f x * pd i g x) :=
    (hf.continuous.mul (dp hg i).continuous).integrable_of_hasCompactSupport
      (cf.mul_right (f' := pd i g))
  have hj : Integrable (fun x => pd i f x * g x) :=
    ((dp hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      ((cf.fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_right (f' := g))
  refine ⟨hi, hj.neg, ?_⟩
  rw [integral_neg]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hj hi
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (cf.mul_right (f' := g)))
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

variable (b : E n → Fin n → ℝ) (σ : E n → Matrix (Fin n) (Fin n) ℝ)
private def drift (x : E n) (j : Fin n) : ℝ :=
  b x j - 1 / 2 * ∑ i, pd i (fun y => diffusion σ y j i) x

private def energy (f h : E n → ℝ) (x : E n) : ℝ :=
  ∑ k, (∑ i, pd i f x * σ x i k) * (∑ j, pd j h x * σ x j k)

private def weak (f h : E n → ℝ) (x : E n) : ℝ :=
  (∑ j, pd j f x * h x * drift b σ x j) - 1 / 2 * energy σ f h x

private theorem smoothA (hs : ∀ i j, Smooth (fun x => σ x i j)) (i j : Fin n) :
    Smooth (fun x => diffusion σ x i j) :=
  ContDiff.sum fun k _ => (hs i k).mul (hs j k)

private theorem flipA (i j : Fin n) :
    (fun y => diffusion σ y i j) = fun y => diffusion σ y j i := by
  funext y
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem energy_eq (f h : E n → ℝ) (x : E n) :
    energy σ f h x = ∑ j, ∑ i, pd j f x * (diffusion σ x i j * pd i h x) := by
  unfold energy diffusion
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

private theorem point (hs : ∀ i j, Smooth (fun x => σ x i j))
    (f h : E n → ℝ) (hh : Smooth h) (x : E n) :
    weak b σ f h x =
      -(∑ i, -(pd i f x * (h x * b x i))) +
        1 / 2 * ∑ i, ∑ j, -(pd j f x * pd i (fun y => diffusion σ y i j * h y) x) := by
  unfold weak
  rw [energy_eq, Finset.sum_neg_distrib, neg_neg]
  conv_rhs =>
    rhs
    rhs
    rw [Finset.sum_comm]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold drift
  have e : (∑ i, -(pd j f x * pd i (fun y => diffusion σ y i j * h y) x)) =
      -(pd j f x * h x * ∑ i, pd i (fun y => diffusion σ y j i) x) -
        ∑ i, pd j f x * (diffusion σ x i j * pd i h x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prod (smoothA σ hs i j) hh, flipA σ j i]
    ring
  rw [e]
  ring

private theorem pairing (hb : ∀ i, Smooth (fun x => b x i))
    (hs : ∀ i j, Smooth (fun x => σ x i j))
    {f h : E n → ℝ} (hf : Smooth f) (cf : HasCompactSupport f) (hh : Smooth h) :
    Pair (fun x => f x * dualGen b σ h x) (weak b σ f h) := by
  have a := sumPair (fun i => ibp hf cf (hh.mul (hb i)) i)
  have d := sumPair (fun i => sumPair (fun j =>
    ibp hf cf (dp ((smoothA σ hs i j).mul hh) i) j))
  have combine {u v w z : E n → ℝ} (hu : Pair u v) (hw : Pair w z) :
      Pair (fun x => -u x + 1 / 2 * w x) (fun x => -v x + 1 / 2 * z x) := by
    refine ⟨hu.left.neg.add (hw.left.const_mul _), hu.right.neg.add (hw.right.const_mul _), ?_⟩
    have inu : Integrable (fun x => -u x) := hu.left.neg
    have inv : Integrable (fun x => -v x) := hu.right.neg
    rw [integral_add inu (hw.left.const_mul (1 / 2 : ℝ)),
      integral_add inv (hw.right.const_mul (1 / 2 : ℝ)), integral_neg, integral_neg,
      integral_const_mul, integral_const_mul, hu.eq, hw.eq]
  have out := combine a d
  convert out using 1
  · funext x
    simp only [dualGen, mul_add, mul_neg, Finset.mul_sum, mul_left_comm (f x) (1 / 2 : ℝ)]
  · exact funext (point b σ hs f h hh)

private theorem swap (f h : E n → ℝ) (x : E n) : energy σ f h x = energy σ h f x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem sign (f : E n → ℝ) (x : E n) : 0 ≤ energy σ f f x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

-- Test with a function and its product with one coordinate.
private theorem coordinate (f : E n → ℝ) (hf : Smooth f) (j : Fin n) (x : E n) :
    weak b σ (fun y => f y * y j) f x - weak b σ f (fun y => f y * y j) x =
      f x * f x * drift b σ x j := by
  have coord : Smooth (fun y : E n => y j) := (EuclideanSpace.proj j : E n →L[ℝ] ℝ).contDiff
  have deriv (i : Fin n) : pd i (fun y : E n => y j) x = if j = i then 1 else 0 := by
    change (fderiv ℝ (EuclideanSpace.proj j : E n →L[ℝ] ℝ) x) _ = _
    rw [ContinuousLinearMap.fderiv]
    exact PiLp.single_apply 2 ℝ i 1 j
  unfold weak
  rw [swap σ _ f, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rw [prod hf coord, deriv, if_pos rfl]
    ring
  · intro i _ hne
    rw [prod hf coord, deriv, if_neg (Ne.symm hne)]
    ring
  · simp

private theorem detect {d : E n → ℝ} (hd : Continuous d)
    (h : ∀ f : E n → ℝ, Smooth f → HasCompactSupport f → (∫ x, f x * f x * d x) = 0)
    (x : E n) : d x = 0 := by
  have noPos (g : E n → ℝ) (hg : Continuous g)
      (hz : ∀ f : E n → ℝ, Smooth f → HasCompactSupport f → (∫ y, f y * f y * g y) = 0)
      (hp : 0 < g x) : False := by
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg) x hp
    let q : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hq : q x = 1 := q.one_of_mem_closedBall (Metric.mem_closedBall_self q.rIn_pos.le)
    have nn : 0 ≤ (fun y => q y * q y * g y) := by
      intro y
      change 0 ≤ q y * q y * g y
      by_cases h0 : q y = 0
      · simp [h0]
      have hy : y ∈ Function.support q := h0
      rw [q.support_eq] at hy
      exact mul_nonneg (mul_self_nonneg _) (le_of_lt (hs hy))
    have hc : HasCompactSupport (fun y => q y * q y * g y) :=
      (q.hasCompactSupport.mul_right (f' := ⇑q)).mul_right (f' := g)
    have hn : q x * q x * g x ≠ 0 := by rw [hq, one_mul, one_mul]; exact hp.ne'
    have pos : 0 < ∫ y, q y * q y * g y :=
      ((q.continuous.mul q.continuous).mul hg).integral_pos_of_hasCompactSupport_nonneg_nonzero
        hc nn hn
    exact (hz q q.contDiff q.hasCompactSupport).not_gt pos
  rcases lt_trichotomy (d x) 0 with hn | hz | hp
  · exfalso
    refine noPos (fun y => -d y) hd.neg ?_ (neg_pos.mpr hn)
    intro f hf cf
    simp only [mul_neg, integral_neg, h f hf cf, neg_zero]
  · exact hz
  · exact (noPos d hd h hp).elim

end
end DiffusionBalance

open DiffusionBalance

theorem OMA.solution : type_of% @OMA.S_mo_382923.main := by
  intro n b σ hb hs
  have pair := @pairing n b σ hb hs
  have balanced (h : ∀ x i, b x i = 1 / 2 * ∑ j, pd j (fun y => diffusion σ y i j) x)
      (f g : E n → ℝ) (x : E n) :
      weak b σ f g x = -(1 / 2 * energy σ f g x) := by
    have he (i : Fin n) : drift b σ x i = 0 := sub_eq_zero.mpr (h x i)
    simp [weak, he]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro sym x i
    apply sub_eq_zero.mp
    change drift b σ x i = 0
    have smooth : Smooth (fun y => drift b σ y i) :=
      (hb i).sub (contDiff_const.mul (ContDiff.sum (fun j _ => dp (smoothA σ hs i j) j)))
    refine detect smooth.continuous ?_ x
    intro f hf cf
    let g : E n → ℝ := fun y => f y * y i
    have co : Smooth (fun y : E n => y i) := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff
    have hg : Smooth g := hf.mul co
    have cg : HasCompactSupport g := cf.mul_right (f' := fun y => y i)
    have a := pair hg cg hf
    have d := pair hf cf hg
    have he : (fun y => f y * f y * drift b σ y i) =
        fun y => weak b σ g f y - weak b σ f g y :=
      funext fun y => (coordinate b σ f hf i y).symm
    rw [he, integral_sub a.right d.right, ← a.eq, ← d.eq, sym g f hg cg hf cf, sub_self]
  · intro h f g hf cf hg cg
    rw [(pair hf cf hg).eq, (pair hg cg hf).eq]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      rw [balanced h, balanced h, swap σ f g]
  · intro h f hf cf
    rw [(pair hf cf hf).eq]
    apply integral_nonpos
    intro x
    change weak b σ f f x ≤ 0
    rw [balanced h]
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (sign σ f x))
