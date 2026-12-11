import OMAStatements.S_mo_304040
import Mathlib

-- Problem: mo-304040
-- Upstream: https://mathoverflow.net/questions/304040
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_304040

open OMA.S_mo_304040
open Filter Finset MeasureTheory Set
open scoped Topology

lemma gammaProduct (n : ℕ) (z : ℂ) (h : ∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) :
    Complex.Gamma (z + 1) = fallingProduct n z * Complex.Gamma (z + 1 - (n : ℂ)) := by
  induction n with
  | zero => simp [fallingProduct]
  | succ n ih =>
    rw [ih (fun j hj => h j (by omega))]
    have he : z + 1 - (n : ℂ) = (z - (n : ℂ)) + 1 := by ring
    rw [he, Complex.Gamma_add_one _ (h n (by omega))]
    simp only [fallingProduct, Finset.prod_range_succ, Nat.cast_succ]
    ring_nf

lemma gammaQuot (n : ℕ) (z : ℂ) (hg : Complex.Gamma (z + 1 - (n : ℂ)) ≠ 0)
    (h : ∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) :
    Complex.Gamma (z + 1) / Complex.Gamma (z + 1 - (n : ℂ)) = fallingProduct n z :=
  (div_eq_iff hg).2 (gammaProduct n z h)

lemma prodNe (n : ℕ) (z : ℂ) (h : ∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) :
    fallingProduct n z ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun j hj => h j (mem_range.mp hj))

lemma prodDeriv (n : ℕ) (z : ℂ) (h : ∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) :
    HasDerivAt (fallingProduct n) (fallingProduct n z * ∑ j ∈ range n, (z - (j : ℂ))⁻¹) z := by
  induction n with
  | zero =>
    have he : fallingProduct 0 = fun _ : ℂ => 1 := by funext w; simp [fallingProduct]
    rw [he]
    simp only [sum_range_zero, mul_zero]
    exact hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    have hz := h n (by omega)
    have hd := (ih (fun j hj => h j (by omega))).mul ((hasDerivAt_id z).sub_const (n : ℂ))
    have he : fallingProduct (n+1) = fallingProduct n * (fun w : ℂ => id w - (n : ℂ)) := by
      funext w
      simp [fallingProduct, prod_range_succ]
    rw [he]
    have hv : (fallingProduct n * (fun w : ℂ => id w - (n : ℂ))) z *
        (∑ j ∈ range (n+1), (z - (j : ℂ))⁻¹) =
        (fallingProduct n z * ∑ j ∈ range n, (z - (j : ℂ))⁻¹) * (id z - (n : ℂ)) +
        fallingProduct n z * 1 := by
      simp only [Pi.mul_apply, id_eq, sum_range_succ]
      field_simp
    rw [hv]
    exact hd

lemma prodLog (n : ℕ) (z : ℂ) (h : ∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) :
    deriv (fallingProduct n) z / fallingProduct n z = ∑ j ∈ range n, (z - (j : ℂ))⁻¹ := by
  rw [(prodDeriv n z h).deriv, mul_comm, mul_div_cancel_right₀ _ (prodNe n z h)]

lemma residueSucc (x : ℝ) (n : ℕ) :
    residue x (n+1) = residue x n * Real.exp (tower x n) := by
  simp [residue, sum_range_succ, Real.exp_add]

lemma towerDeriv (x : ℝ) (n : ℕ) : HasDerivAt (fun y => tower y n) (residue x n) x := by
  induction n with
  | zero =>
    have he : residue x 0 = 1 := by simp [residue]
    rw [he]
    exact hasDerivAt_id x
  | succ n ih => simpa [tower, residueSucc, mul_comm] using ih.exp

lemma weightDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑ j ∈ range n, tower y j) (weight x n) x :=
  HasDerivAt.fun_sum (fun i _ => towerDeriv x i)

lemma resPos (x : ℝ) (n : ℕ) : 0 < residue x n := Real.exp_pos _

lemma weightSucc (x : ℝ) (n : ℕ) : weight x (n+1) = weight x n + residue x n :=
  sum_range_succ _ _

lemma weightMono (x : ℝ) : StrictMono (weight x) :=
  strictMono_nat_of_lt_succ (fun n => by rw [weightSucc]; linarith [resPos x n])

lemma weightPos (x : ℝ) (n : ℕ) : 0 < weight x (n+1) := by
  have := weightMono x (Nat.zero_lt_succ n)
  simpa [weight] using this

lemma interpolateExp (x : ℝ) (m : ℕ) : ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
    ∀ j : ℕ, j ≤ m → Complex.exp (E j) = (residue x j : ℂ) := by
  classical
  let v : ℕ → ℂ := fun j => j
  let r : ℕ → ℂ := fun j => ((∑ i ∈ range j, tower x i : ℝ) : ℂ)
  let P := Lagrange.interpolate (range (m+1)) v r
  refine ⟨fun z => P.eval z, P.differentiable, ?_⟩
  intro j hj
  have hv : Set.InjOn v (↑(range (m+1)) : Set ℕ) := fun a _ b _ hab => by
    change (a : ℂ) = (b : ℂ) at hab
    exact_mod_cast hab
  change Complex.exp (P.eval (v j)) = _
  rw [Lagrange.eval_interpolate_at_node r hv (mem_range.mpr (by omega))]
  simp [r, residue, Complex.ofReal_exp]

end OMA.Aux_mo_304040

namespace OMA.Aux_mo_304040

open OMA.S_mo_304040
open Filter Finset MeasureTheory Set
open scoped Topology

noncomputable def factor : ℂ := 2 * (Real.pi : ℂ) * Complex.I

lemma factorNe : factor ≠ 0 := by
  unfold factor
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

lemma termContinuous {F : ℂ → ℂ} (hF : Differentiable ℂ F) {s : Set ℂ} {j : ℕ}
    (hj : (j : ℂ) ∉ s) :
    ContinuousOn (fun z => F z * (z - (j : ℂ))⁻¹) s := by
  apply hF.continuous.continuousOn.mul
  apply (continuous_id.sub continuous_const).continuousOn.inv₀
  intro z hz
  apply sub_ne_zero.mpr
  intro he
  change z = (j : ℂ) at he
  exact hj (he ▸ hz)

lemma circleTermIntegrable {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) {j : ℕ} (hj : (j : ℂ) ∉ Metric.sphere c R) :
    CircleIntegrable (fun z => F z * (z - (j : ℂ))⁻¹) c R :=
  (termContinuous hF hj).circleIntegrable hR

lemma circleTerm {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (j : ℕ) (hj : (j : ℂ) ∉ Metric.sphere c R) :
    (∮ z in C(c,R), F z * (z - (j : ℂ))⁻¹) =
      if dist (j : ℂ) c < R then factor * F j else 0 := by
  by_cases hi : dist (j : ℂ) c < R
  · rw [if_pos hi]
    have hh := hF.differentiableOn.circleIntegral_sub_inv_smul (Metric.mem_ball.mpr hi)
    simpa [smul_eq_mul, mul_comm, factor] using hh
  · rw [if_neg hi]
    have hnot : (j : ℂ) ∉ Metric.closedBall c R := by
      intro hm
      rw [Metric.mem_closedBall] at hm
      apply hj
      rw [Metric.mem_sphere]
      exact le_antisymm hm (le_of_not_gt hi)
    have hd : DifferentiableOn ℂ (fun z => F z * (z - (j : ℂ))⁻¹) (Metric.closedBall c R) := by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      exact (hF z).mul ((differentiableAt_id.sub_const _).inv (sub_ne_zero.mpr (fun he => hnot (he ▸ hz))))
    exact (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR

lemma kernelSum {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hn : ∀ j : ℕ, (j : ℂ) ∉ Metric.sphere c R) (n : ℕ) :
    kernelIntegral F c R n =
      ∑ j ∈ range n, if dist (j : ℂ) c < R then factor * F j else 0 := by
  unfold kernelIntegral
  simp_rw [mul_sum]
  rw [circleIntegral.integral_fun_sum (fun j _ => circleTermIntegrable hF hR (hn j))]
  exact sum_congr rfl (fun j _ => circleTerm hF hR j (hn j))

lemma radiusPos (m : ℕ) : 0 < (m : ℝ) + 1/2 := by positivity

lemma noPole (m j : ℕ) : (j : ℂ) ∉ Metric.sphere 0 ((m : ℝ)+1/2) := by
  simp only [Metric.mem_sphere, dist_zero_right, Complex.norm_natCast]
  intro he
  have h : (j : ℤ) * 2 = (m : ℤ) * 2 + 1 := by exact_mod_cast (show (j : ℝ)*2 = (m : ℝ)*2+1 by linarith)
  omega

lemma poleInside (m j : ℕ) : (j : ℂ) ∈ Metric.ball 0 ((m : ℝ)+1/2) ↔ j ≤ m := by
  simp only [Metric.mem_ball, dist_zero_right, Complex.norm_natCast]
  constructor
  · intro h
    by_contra! hn
    have hh : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hn
    linarith
  · intro h
    have hh : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    linarith

lemma kernelValue (x : ℝ) (F : ℂ → ℂ) (m n : ℕ)
    (hF : Differentiable ℂ F) (hval : ∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ)) :
    kernelIntegral F 0 ((m : ℝ)+1/2) n = factor * (weight x (min n (m+1)) : ℂ) := by
  rw [kernelSum hF (radiusPos m).le (noPole m)]
  simp_rw [show ∀ j : ℕ, dist (j : ℂ) 0 < (m : ℝ)+1/2 ↔ j ≤ m from
    fun j => poleInside m j]
  rw [← sum_filter]
  have he : (range n).filter (fun j => j ≤ m) = range (min n (m+1)) := by
    ext j
    simp only [mem_filter, Finset.mem_range, lt_min_iff]
    omega
  rw [he, ← mul_sum]
  congr 1
  push_cast [weight]
  apply sum_congr rfl
  intro j hj
  exact hval j (by simp only [Finset.mem_range, lt_min_iff] at hj; omega)

lemma fixedResult (x : ℝ) (v : ℕ → ℂ) (N : ℕ) (hv : ∀ n ≥ N, v n = v N) :
    ∃ n ≥ N, v n ≠ factor * (weight x n : ℂ) := by
  by_cases h : v N = factor * (weight x N : ℂ)
  · refine ⟨N+1, by omega, ?_⟩
    rw [hv _ (by omega), h]
    intro he
    have hw := mul_left_cancel₀ factorNe he
    exact (ne_of_lt (weightMono x (Nat.lt_succ_self N))) (by exact_mod_cast hw)
  · exact ⟨N, le_rfl, h⟩

lemma fixedCircle (x : ℝ) (F : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hF : Differentiable ℂ F) (hn : ∀ j : ℕ, (j : ℂ) ∉ Metric.sphere c R) :
    ∃ N : ℕ, (∀ n ≥ N, kernelIntegral F c R n = kernelIntegral F c R N) ∧
      (∃ n ≥ N, kernelIntegral F c R n ≠ factor * (weight x n : ℂ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖c‖ + R)
  have hout : ∀ j ≥ N, (j : ℂ) ∉ Metric.ball c R := by
    intro j hj hm
    have hb : (N : ℝ) ≤ j := by exact_mod_cast hj
    rw [Metric.mem_ball, dist_eq_norm] at hm
    have ht := norm_add_le ((j : ℂ) - c) c
    rw [sub_add_cancel, Complex.norm_natCast] at ht
    linarith
  have hstep : ∀ n ≥ N, kernelIntegral F c R (n+1) = kernelIntegral F c R n := by
    intro n h
    rw [kernelSum hF hR.le hn, kernelSum hF hR.le hn, sum_range_succ, if_neg (show ¬ dist (n : ℂ) c < R from hout n h), add_zero]
  have he : ∀ n ≥ N, kernelIntegral F c R n = kernelIntegral F c R N := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hstep n hn, ih]
  exact ⟨N, he, fixedResult x _ N he⟩

end OMA.Aux_mo_304040

namespace OMA.Aux_mo_304040

open OMA.S_mo_304040
open Filter Finset MeasureTheory Set
open scoped Topology

lemma pathTermContinuous (F : ℂ → ℂ) (γ : ℝ → ℂ) (hF : Differentiable ℂ F)
    (hγ : ContDiff ℝ 1 γ) (havoid : ∀ t ∈ uIcc (0:ℝ) 1, ∀ j : ℕ, γ t ≠ (j : ℂ)) (j : ℕ) :
    ContinuousOn (fun t => deriv γ t * (F (γ t) * (γ t - (j : ℂ))⁻¹)) (uIcc (0:ℝ) 1) := by
  apply (hγ.continuous_deriv (by norm_num)).continuousOn.mul
  apply (hF.continuous.comp hγ.continuous).continuousOn.mul
  apply (hγ.continuous.sub continuous_const).continuousOn.inv₀
  exact fun t ht => sub_ne_zero.mpr (havoid t ht j)

lemma pathTermZero (F : ℂ → ℂ) (γ : ℝ → ℂ) (hF : Differentiable ℂ F)
    (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ 1)
    (havoid : ∀ t ∈ uIcc (0:ℝ) 1, ∀ j : ℕ, γ t ≠ (j : ℂ)) (B : ℝ)
    (hB : ∀ t ∈ uIcc (0:ℝ) 1, ‖γ t‖ < B) (j : ℕ) (hj : B ≤ (j : ℝ)) :
    (∫ t in (0:ℝ)..1, deriv γ t * (F (γ t) * (γ t - (j : ℂ))⁻¹)) = 0 := by
  have hh : DifferentiableOn ℂ (fun z => F z * (z - (j : ℂ))⁻¹) (Metric.ball 0 B) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply (hF z).mul
    apply (differentiableAt_id.sub_const _).inv
    apply sub_ne_zero.mpr
    intro he
    change z = (j : ℂ) at he
    rw [he, Metric.mem_ball, dist_zero_right, Complex.norm_natCast] at hz
    linarith
  obtain ⟨P,hP⟩ := hh.isExactOn_ball
  have hderiv : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun u => P (γ u)) (deriv γ t * (F (γ t) * (γ t - (j : ℂ))⁻¹)) t := by
    intro t ht
    have hp := hP (γ t) (by simpa [Metric.mem_ball, dist_zero_right] using hB t ht)
    have hg := (hγ.differentiable (by norm_num) t).hasDerivAt
    exact hp.scomp t hg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (pathTermContinuous F γ hF hγ havoid j).intervalIntegrable, hclosed, sub_self]

lemma pathStep (F : ℂ → ℂ) (γ : ℝ → ℂ) (hF : Differentiable ℂ F)
    (hγ : ContDiff ℝ 1 γ) (havoid : ∀ t ∈ uIcc (0:ℝ) 1, ∀ j : ℕ, γ t ≠ (j : ℂ)) (n : ℕ) :
    pathKernelIntegral F γ n =
      ∑ j ∈ range n, ∫ t in (0:ℝ)..1, deriv γ t * (F (γ t) * (γ t - (j : ℂ))⁻¹) := by
  unfold pathKernelIntegral
  simp_rw [mul_sum]
  exact intervalIntegral.integral_finsetSum (fun j _ =>
    (pathTermContinuous F γ hF hγ havoid j).intervalIntegrable)

lemma fixedPath (x : ℝ) (F : ℂ → ℂ) (γ : ℝ → ℂ) (hF : Differentiable ℂ F)
    (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ 1)
    (havoid : ∀ t ∈ uIcc (0:ℝ) 1, ∀ j : ℕ, γ t ≠ (j : ℂ)) :
    ∃ N : ℕ, (∀ n ≥ N, pathKernelIntegral F γ n = pathKernelIntegral F γ N) ∧
      (∃ n ≥ N, pathKernelIntegral F γ n ≠ factor * (weight x n : ℂ)) := by
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hγ.continuous.continuousOn : ContinuousOn γ (uIcc (0:ℝ) 1))
  obtain ⟨N,hN⟩ := exists_nat_gt (B+1)
  have hz : ∀ n ≥ N, (∫ t in (0:ℝ)..1, deriv γ t * (F (γ t) * (γ t - (n : ℂ))⁻¹)) = 0 := by
    intro n hn
    exact pathTermZero F γ hF hγ hclosed havoid (B+1) (fun t ht => by linarith [hB t ht]) n
      (le_trans hN.le (by exact_mod_cast hn))
  have he : ∀ n ≥ N, pathKernelIntegral F γ n = pathKernelIntegral F γ N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [pathStep F γ hF hγ havoid, sum_range_succ, hz n hn, add_zero, ← pathStep F γ hF hγ havoid, ih]
  exact ⟨N,he,fixedResult x _ N he⟩

lemma integrandContinuous (x : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) (m N : ℕ)
    (hF : Differentiable ℂ F) :
    ContinuousOn (integrand x a F N) (Metric.sphere 0 ((m : ℝ)+1/2)) := by
  unfold integrand
  apply hF.continuous.continuousOn.mul
  apply continuousOn_finsetSum
  intro n _
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro j _
  exact (continuous_id.sub continuous_const).continuousOn.inv₀ fun z hz => by
    apply sub_ne_zero.mpr
    intro he
    change z = (j : ℂ) at he
    exact noPole m j (he ▸ hz)

lemma integralValue (x : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) (m N : ℕ)
    (hF : Differentiable ℂ F) (hval : ∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ)) :
    (∮ z in C(0, (m : ℝ)+1/2), integrand x a F N z) =
      factor * ∑ n ∈ range N, (a n / (weight x (n+1) : ℂ)) * (weight x (min (n+1) (m+1)) : ℂ) := by
  have hh : ∀ n : ℕ, CircleIntegrable
      (fun z => (a n / (weight x (n+1) : ℂ)) * (F z * ∑ j ∈ range (n+1), (z - (j : ℂ))⁻¹))
      0 ((m : ℝ)+1/2) := by
    intro n
    apply ContinuousOn.circleIntegrable (radiusPos m).le
    apply continuousOn_const.mul
    simp_rw [mul_sum]
    exact continuousOn_finsetSum _ (fun j _ => termContinuous hF (noPole m j))
  have he : integrand x a F N =
      fun z : ℂ => ∑ n ∈ range N, (a n / (weight x (n+1) : ℂ)) *
        (F z * ∑ j ∈ range (n+1), (z - (j : ℂ))⁻¹) := by
    funext z
    unfold integrand
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  rw [he, circleIntegral.integral_fun_sum (fun n _ => hh n), mul_sum]
  apply sum_congr rfl
  intro n _
  rw [circleIntegral.integral_const_mul]
  change _ * kernelIntegral F 0 ((m:ℝ)+1/2) (n+1) = _
  rw [kernelValue x F m (n+1) hF hval]
  ring

lemma independent (x : ℝ) (a : ℕ → ℂ) (F G : ℂ → ℂ) (m k : ℕ) (hm : m ≤ k)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hvF : ∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ))
    (hvG : ∀ j : ℕ, j ≤ k → G j = (residue x j : ℂ)) (N : ℕ) :
    (∮ z in C(0, (m : ℝ)+1/2), integrand x a F N z) =
      (∮ z in C(0, (m : ℝ)+1/2), integrand x a G N z) := by
  rw [integralValue x a F m N hF hvF, integralValue x a G m N hG (fun j hj => hvG j (hj.trans hm))]

end OMA.Aux_mo_304040

namespace OMA.Aux_mo_304040

open OMA.S_mo_304040
open Filter Finset MeasureTheory Set
open scoped Topology

lemma towerLarge (x : ℝ) (n : ℕ) (hn : 2 ≤ n) : 1 ≤ tower x n := by
  induction n, hn using Nat.le_induction with
  | base =>
    change 1 ≤ Real.exp (Real.exp x)
    linarith [Real.add_one_le_exp (Real.exp x), Real.exp_pos x]
  | succ n hn ih =>
    change 1 ≤ Real.exp (tower x n)
    linarith [Real.add_one_le_exp (tower x n)]

lemma residueDouble (x : ℝ) (n : ℕ) (hn : 2 ≤ n) : 2 * residue x n ≤ residue x (n+1) := by
  rw [residueSucc]
  have he : 2 ≤ Real.exp (tower x n) :=
    le_trans (by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr (towerLarge x n hn))
  nlinarith [resPos x n]

lemma residueGeom (x : ℝ) (m i : ℕ) (hm : 2 ≤ m) :
    residue x m * 2^i ≤ residue x (i+m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hd := residueDouble x (i+m) (by omega)
    rw [pow_succ]
    have he : i+1+m = i+m+1 := by omega
    rw [he]
    linarith

lemma weightNonneg (x : ℝ) (n : ℕ) : 0 ≤ weight x n := by
  unfold weight
  exact sum_nonneg (fun j _ => (resPos x j).le)

lemma resLeWeight (x : ℝ) (n : ℕ) : residue x n ≤ weight x (n+1) := by
  rw [weightSucc]
  linarith [weightNonneg x n]

lemma ratioBound (x : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
    weight x m ≤ C * residue x m := by
  let C := weight x 2 / residue x 2 + 1
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [div_nonneg (weightNonneg x 2) (resPos x 2).le]
  refine ⟨C,hC,?_⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    dsimp [C]
    rw [add_mul, div_mul_cancel₀ _ (resPos x 2).ne']
    linarith [resPos x 2]
  | succ n hn ih =>
    rw [weightSucc]
    have hd := mul_le_mul_of_nonneg_left (residueDouble x n hn) (by linarith : 0 ≤ C)
    nlinarith [resPos x n]

noncomputable def coeff (x : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ := a n / (weight x (n+1) : ℂ)

lemma coeffNorm (x : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    ‖coeff x a n‖ = ‖a n‖ / weight x (n+1) := by
  rw [coeff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weightPos x n)]

lemma coeffBound (x : ℝ) (a : ℕ → ℂ) (m i : ℕ) (hm : 2 ≤ m)
    (K : ℝ) (hK : 0 ≤ K) (ha : ‖a (i+m)‖ ≤ K) :
    ‖coeff x a (i+m)‖ ≤ (K / residue x m) * (1/2 : ℝ)^i := by
  rw [coeffNorm]
  have hp : 0 < residue x m * (2:ℝ)^i := mul_pos (resPos x m) (by positivity)
  calc
    _ ≤ K / weight x (i+m+1) := div_le_div_of_nonneg_right ha (weightPos x _).le
    _ ≤ K / (residue x m * (2:ℝ)^i) :=
      div_le_div_of_nonneg_left hK hp ((residueGeom x m i hm).trans (resLeWeight x _))
    _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv (K / residue x m), ← inv_pow]; norm_num

lemma weightedSummable (x : ℝ) (a : ℕ → ℂ) (K : ℝ) (ha : ∀ n, ‖a n‖ ≤ K) :
    Summable (fun n : ℕ => ((n : ℝ)+1) * ‖coeff x a n‖) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (ha 0)
  apply (summable_nat_add_iff 2).mp
  have hs : Summable (fun n : ℕ => (K / residue x 2) * (((n : ℝ)+3) * (1/2 : ℝ)^n)) := by
    apply Summable.mul_left
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1/2) (by norm_num)
    have h2 := summable_geometric_two.mul_left (3:ℝ)
    apply (h1.add h2).congr
    intro n
    ring
  apply Summable.of_nonneg_of_le (g := fun n : ℕ => (((n+2 : ℕ) : ℝ)+1) * ‖coeff x a (n+2)‖)
    (fun _ => by positivity) _ hs
  intro n
  have hb := mul_le_mul_of_nonneg_left (coeffBound x a 2 n (by omega) K hK (ha (n+2)))
    (show 0 ≤ (((n+2 : ℕ) : ℝ)+1) by positivity)
  push_cast at hb ⊢
  linarith only [hb]

lemma coeffSummableNorm (x : ℝ) (a : ℕ → ℂ) (K : ℝ) (ha : ∀ n, ‖a n‖ ≤ K) :
    Summable (fun n => ‖coeff x a n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (weightedSummable x a K ha)
  intro n
  have hh : 0 ≤ (n : ℝ) * ‖coeff x a n‖ := by positivity
  linarith

lemma invBound (m j : ℕ) (z : ℂ) (hz : z ∈ Metric.sphere 0 ((m : ℝ)+1/2)) :
    ‖(z - (j : ℂ))⁻¹‖ ≤ 2 := by
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have hh := abs_norm_sub_norm_le z (j : ℂ)
  rw [hz, Complex.norm_natCast] at hh
  have hgap : (1:ℝ)/2 ≤ |(m : ℝ)+1/2-(j : ℝ)| := by
    by_cases h : j ≤ m
    · have hc : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hc : (m : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show m+1 ≤ j by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hn := hgap.trans hh
  rw [norm_inv, inv_eq_one_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖z - (j:ℂ)‖)).2
  linarith

lemma uniformResult (x : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) (m : ℕ)
    (hF : Differentiable ℂ F)
    (h : (∃ K : ℝ, ∀ n, ‖a n‖ ≤ K) ∨ Summable (fun n : ℕ => ((n : ℝ)+1) * ‖coeff x a n‖)) :
    TendstoUniformlyOn (integrand x a F)
      (fun z => ∑' n : ℕ, F z * (coeff x a n * ∑ j ∈ range (n+1), (z - (j : ℂ))⁻¹))
      atTop (Metric.sphere 0 ((m : ℝ)+1/2)) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ)+1) * ‖coeff x a n‖) := by
    rcases h with ⟨K,hK⟩ | h
    · exact weightedSummable x a K hK
    · exact h
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:ℂ) ((m:ℝ)+1/2)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hs' := hs.mul_left (2 * max B 0)
  have hu := tendstoUniformlyOn_tsum_nat (f := fun n z =>
    F z * (coeff x a n * ∑ j ∈ range (n+1), (z - (j : ℂ))⁻¹)) hs' (by
      intro n z hz
      rw [norm_mul, norm_mul]
      have hbound : ‖∑ j ∈ range (n+1), (z - (j : ℂ))⁻¹‖ ≤ 2 * ((n : ℝ)+1) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ j ∈ range (n+1), (2:ℝ) := sum_le_sum (fun j _ => invBound m j z hz)
          _ = _ := by simp; ring
      calc
        _ ≤ max B 0 * (‖coeff x a n‖ * (2 * ((n : ℝ)+1))) :=
          mul_le_mul ((hB z hz).trans (le_max_left _ _))
            (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)) (by positivity) (le_max_right _ _)
        _ = _ := by ring)
  have he : (fun N z => ∑ n ∈ range N, F z * (coeff x a n * ∑ j ∈ range (n+1), (z - (j : ℂ))⁻¹))
      = integrand x a F := by
    funext N z
    simp only [integrand, coeff, mul_sum]
  rw [he] at hu
  exact hu

end OMA.Aux_mo_304040

namespace OMA.Aux_mo_304040

open OMA.S_mo_304040
open Filter Finset MeasureTheory Set
open scoped Topology

lemma condIff (b : ℕ → ℂ) (L : ℂ) :
    HasSum b L (SummationFilter.conditional ℕ) ↔
      Tendsto (fun n => ∑ i ∈ range n, b i) atTop (𝓝 L) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  rfl

lemma condOfSummable {b : ℕ → ℂ} (hb : Summable b) :
    HasSum b (∑' i, b i) (SummationFilter.conditional ℕ) :=
  (condIff _ _).mpr hb.hasSum.tendsto_sum_nat

lemma tailLimit (x : ℝ) (a : ℕ → ℂ)
    (hb : Summable (coeff x a) (SummationFilter.conditional ℕ)) (m : ℕ) :
    Tendsto (fun n => ∑ i ∈ range n, coeff x a (i+m)) atTop (𝓝 (tail x a m)) := by
  have h := (condIff _ _).mp hb.hasSum
  have hh := (h.comp (tendsto_add_atTop_nat m)).sub
    (tendsto_const_nhds (x := ∑ i ∈ range m, coeff x a i))
  have he : (fun n => (∑ i ∈ range (n+m), coeff x a i) - ∑ i ∈ range m, coeff x a i) =
      fun n => ∑ i ∈ range n, coeff x a (i+m) := by
    funext n
    rw [add_comm n m, sum_range_add]
    simp [Nat.add_comm]
  change Tendsto (fun n => (∑ i ∈ range (n+m), coeff x a i) - ∑ i ∈ range m, coeff x a i)
    atTop (𝓝 _) at hh
  rw [he] at hh
  have hs := (condIff _ _).mpr hh
  have ht := hs.tsum_eq
  change tail x a m = _ at ht
  rw [ht]
  exact hh

lemma tailSucc (x : ℝ) (a : ℕ → ℂ)
    (hb : Summable (coeff x a) (SummationFilter.conditional ℕ)) (m : ℕ) :
    tail x a m = coeff x a m + tail x a (m+1) := by
  have h1 := (tailLimit x a hb m).comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_const_nhds (x := coeff x a m)).add (tailLimit x a hb (m+1))
  have he : (fun n => ∑ i ∈ range (n+1), coeff x a (i+m)) =
      fun n => coeff x a m + ∑ i ∈ range n, coeff x a (i+(m+1)) := by
    funext n
    rw [add_comm n 1, sum_range_add]
    simp [Nat.add_comm, Nat.add_left_comm]
  change Tendsto (fun n => ∑ i ∈ range (n+1), coeff x a (i+m)) atTop (𝓝 _) at h1
  rw [he] at h1
  exact tendsto_nhds_unique h1 h2

lemma tailAbs (x : ℝ) (a : ℕ → ℂ) (hb : Summable (coeff x a)) (m : ℕ) :
    tail x a m = ∑' i, coeff x a (i+m) := by
  exact tendsto_nhds_unique (tailLimit x a (condOfSummable hb).summable m)
    ((summable_nat_add_iff m).mpr hb).hasSum.tendsto_sum_nat

lemma weightCastSucc (x : ℝ) (n : ℕ) :
    (weight x (n+1) : ℂ) = (weight x n : ℂ) + (residue x n : ℂ) := by
  rw [weightSucc, Complex.ofReal_add]

lemma weightCastNe (x : ℝ) (n : ℕ) : (weight x (n+1) : ℂ) ≠ 0 := by
  exact_mod_cast (weightPos x n).ne'

lemma contourSucc (x : ℝ) (a : ℕ → ℂ) (m : ℕ) :
    contour x a (m+1) = contour x a m + (residue x m : ℂ) * tail x a m :=
  sum_range_succ _ _

lemma contourEq (x : ℝ) (a : ℕ → ℂ)
    (hb : Summable (coeff x a) (SummationFilter.conditional ℕ)) (m : ℕ) :
    contour x a m = (∑ j ∈ range m, a j) + (weight x m : ℂ) * tail x a m := by
  induction m with
  | zero => simp [contour, weight]
  | succ m ih =>
    rw [contourSucc, ih, sum_range_succ, weightCastSucc]
    have he : ((weight x (m+1) : ℂ)) * coeff x a m = a m := by
      unfold coeff
      field_simp [weightCastNe x m]
    calc
      _ = (∑ j ∈ range m, a j) + ((weight x m : ℂ) + (residue x m : ℂ)) * tail x a m := by ring
      _ = _ := by
        rw [tailSucc x a hb m, mul_add, ← weightCastSucc, he, weightCastSucc]
        ring

lemma tailSmallOfTendsto (x : ℝ) (a : ℕ → ℂ)
    (h : Tendsto a atTop (𝓝 0)) (hb : Summable (fun n => ‖coeff x a n‖)) :
    Tendsto (fun m => (weight x m : ℂ) * tail x a m) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := ratioBound x
  have hCpos : 0 < C := by linarith
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  let δ : ℝ := ε / (4*C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N,hN⟩ := h δ hδ
  refine ⟨max N 2, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hmn : N ≤ m := (le_max_left _ _).trans hm
  have hs : Summable (fun i => ‖coeff x a (i+m)‖) := (summable_nat_add_iff m).mpr hb
  have hgeom := summable_geometric_two.mul_left (δ / residue x m)
  have hnorm : ‖tail x a m‖ ≤ (δ / residue x m) * 2 := by
    rw [tailAbs x a hb.of_norm]
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    calc
      _ ≤ ∑' i : ℕ, (δ / residue x m) * (1/2 : ℝ)^i := hs.tsum_mono hgeom (fun i =>
        coeffBound x a m i hm2 δ hδ.le (by
          have hh := hN (i+m) (by omega)
          simpa [dist_zero_right] using hh.le))
      _ = _ := by rw [summable_geometric_two.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weightNonneg x m)]
  calc
    _ ≤ (C * residue x m) * ((δ / residue x m) * 2) :=
      mul_le_mul (hbound m hm2) hnorm (norm_nonneg _) (by have := resPos x m; positivity)
    _ = C * δ * 2 := by field_simp [ne_of_gt (resPos x m)]
    _ < ε := by
      dsimp [δ]
      rw [show C * (ε / (4*C)) * 2 = ε/2 by field_simp; ring]
      linarith

lemma tailSmallOfContour (x : ℝ) (a : ℕ → ℂ) (L : ℂ)
    (h : Tendsto (contour x a) atTop (𝓝 L)) :
    Tendsto (fun m => (weight x m : ℂ) * tail x a m) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := ratioBound x
  have ht := (h.comp (tendsto_add_atTop_nat 1)).sub h
  have hdiff : Tendsto (fun m => (residue x m : ℂ) * tail x a m) atTop (𝓝 0) := by
    simp only [sub_self] at ht
    change Tendsto (fun m => contour x a (m+1) - contour x a m) atTop (𝓝 0) at ht
    simpa only [contourSucc, add_sub_cancel_left] using ht
  rw [Metric.tendsto_atTop] at hdiff ⊢
  intro ε hε
  have hCpos : 0 < C := by linarith
  obtain ⟨N,hN⟩ := hdiff (ε/C) (div_pos hε hCpos)
  refine ⟨max N 2, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hmn : N ≤ m := (le_max_left _ _).trans hm
  have hn := hN m hmn
  simp only [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (resPos x m)] at hn
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weightNonneg x m)]
  calc
    _ ≤ (C * residue x m) * ‖tail x a m‖ := mul_le_mul_of_nonneg_right (hbound m hm2) (norm_nonneg _)
    _ = C * (residue x m * ‖tail x a m‖) := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hn hCpos
    _ = ε := by field_simp

lemma termTendsto (a : ℕ → ℂ) (L : ℂ) (h : Tendsto (fun m => ∑ j ∈ range m, a j) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 0) := by
  have ht := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simp only [sub_self] at ht
  change Tendsto (fun m => (∑ j ∈ range (m+1), a j) - ∑ j ∈ range m, a j) atTop (𝓝 0) at ht
  simpa only [sum_range_succ, add_sub_cancel_left] using ht

lemma convergence (x : ℝ) (a : ℕ → ℂ) (L : ℂ) :
    Tendsto (fun m => ∑ j ∈ range m, a j) atTop (𝓝 L) ↔
      Summable (coeff x a) (SummationFilter.conditional ℕ) ∧
        Tendsto (contour x a) atTop (𝓝 L) := by
  constructor
  · intro h
    have ha := termTendsto a L h
    obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto a ha).exists_norm_le
    have hb := coeffSummableNorm x a K (fun n => hK _ (Set.mem_range_self n))
    have hc := (condOfSummable hb.of_norm).summable
    refine ⟨hc,?_⟩
    have hv := h.add (tailSmallOfTendsto x a ha hb)
    simpa only [add_zero, ← contourEq x a hc] using hv
  · rintro ⟨hb,h⟩
    have hv := h.sub (tailSmallOfContour x a L h)
    simpa only [sub_zero, contourEq x a hb, add_sub_cancel_right] using hv

end OMA.Aux_mo_304040

namespace OMA.Aux_mo_304040

open OMA.S_mo_304040
open Filter Finset MeasureTheory Set
open scoped Topology

lemma finiteWeighted (x : ℝ) (a : ℕ → ℂ) (m k : ℕ) :
    (∑ n ∈ range (k+m), coeff x a n * (weight x (min (n+1) m) : ℂ)) =
      (∑ n ∈ range m, a n) + (weight x m : ℂ) * ∑ i ∈ range k, coeff x a (i+m) := by
  rw [add_comm k m, sum_range_add, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro n hn
    rw [min_eq_left (by have := Finset.mem_range.mp hn; omega)]
    unfold coeff
    exact div_mul_cancel₀ _ (weightCastNe x n)
  · apply sum_congr rfl
    intro i _
    rw [min_eq_right (by omega), Nat.add_comm m i, mul_comm]

lemma integralLimit (x : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) (m : ℕ)
    (hF : Differentiable ℂ F) (hval : ∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ))
    (hb : Summable (coeff x a) (SummationFilter.conditional ℕ)) :
    Tendsto (fun N => ∮ z in C(0, (m : ℝ)+1/2), integrand x a F N z)
      atTop (𝓝 (factor * contour x a (m+1))) := by
  apply (tendsto_add_atTop_iff_nat (m+1)).mp
  simp_rw [integralValue x a F m _ hF hval]
  change Tendsto (fun k => factor * ∑ n ∈ range (k+(m+1)),
    coeff x a n * (weight x (min (n+1) (m+1)) : ℂ)) atTop _
  simp_rw [finiteWeighted x a (m+1)]
  have ht := (tendsto_const_nhds (x := factor)).mul
    ((tendsto_const_nhds (x := ∑ n ∈ range (m+1), a n)).add
      ((tendsto_const_nhds (x := (weight x (m+1) : ℂ))).mul (tailLimit x a hb (m+1))))
  simpa only [contourEq x a hb] using ht

lemma factorCancel (z : ℂ) : factor⁻¹ * (factor * z) = z := by
  rw [← mul_assoc, inv_mul_cancel₀ factorNe, one_mul]

lemma integralUniform (x : ℝ) (a : ℕ → ℂ) (F G : ℂ → ℂ) (m : ℕ)
    (hF : Differentiable ℂ F) (hval : ∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ))
    (hb : Summable (coeff x a) (SummationFilter.conditional ℕ))
    (hu : TendstoUniformlyOn (integrand x a F) G atTop (Metric.sphere 0 ((m : ℝ)+1/2))) :
    factor⁻¹ * (∮ z in C(0, (m : ℝ)+1/2), G z) = contour x a (m+1) := by
  have h1 := hu.tendsto_circleIntegral_of_continuousOn (radiusPos m).le
    (Eventually.of_forall (fun N => integrandContinuous x a F m N hF))
  have h2 := integralLimit x a F m hF hval hb
  rw [tendsto_nhds_unique h1 h2, factorCancel]

lemma weightOne (x : ℝ) : weight x 1 = 1 := by
  simp [weight, residue]

lemma integralImpliesSummable (x : ℝ) (a : ℕ → ℂ) (F G : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hval : ∀ j : ℕ, j ≤ 0 → F j = (residue x j : ℂ))
    (ht : Tendsto (fun N => ∮ z in C(0, ((0 : ℕ) : ℝ)+1/2), integrand x a F N z) atTop
      (𝓝 (∮ z in C(0, ((0 : ℕ) : ℝ)+1/2), G z))) :
    Summable (coeff x a) (SummationFilter.conditional ℕ) := by
  have he : ∀ N : ℕ,
      (∮ z in C(0, ((0 : ℕ) : ℝ)+1/2), integrand x a F N z) = factor * ∑ n ∈ range N, coeff x a n := by
    intro N
    have hh := integralValue x a F 0 N hF hval
    change (∮ z in C(0, ((0 : ℕ) : ℝ)+1/2), integrand x a F N z) =
      factor * ∑ n ∈ range N, coeff x a n * (weight x (min (n+1) (0+1)) : ℂ) at hh
    have hmin : ∀ n : ℕ, min (n+1) 1 = 1 := fun n => min_eq_right (by omega)
    simpa only [zero_add, hmin, weightOne, Complex.ofReal_one, mul_one] using hh
  simp_rw [he] at ht
  have hh := (tendsto_const_nhds (x := factor⁻¹)).mul ht
  simp only [factorCancel] at hh
  exact ((condIff _ _).mpr hh).summable

lemma exhaust (x : ℝ) (a : ℕ → ℂ) (F G : ℕ → ℂ → ℂ) (L : ℂ)
    (hF : ∀ m, Differentiable ℂ (F m))
    (hval : ∀ m j : ℕ, j ≤ m → F m j = (residue x j : ℂ))
    (ht : ∀ m : ℕ, Tendsto (fun N => ∮ z in C(0, (m : ℝ)+1/2), integrand x a (F m) N z)
        atTop (𝓝 (∮ z in C(0, (m : ℝ)+1/2), G m z))) :
    (Tendsto (fun m : ℕ => factor⁻¹ *
      (∮ z in C(0, (m : ℝ)+1/2), G m z)) atTop (𝓝 L) ↔
      Tendsto (fun m => ∑ j ∈ range m, a j) atTop (𝓝 L)) := by
  have hb := integralImpliesSummable x a (F 0) (G 0) (hF 0) (hval 0) (ht 0)
  have he : ∀ m : ℕ, factor⁻¹ *
      (∮ z in C(0, (m : ℝ)+1/2), G m z) = contour x a (m+1) := by
    intro m
    rw [tendsto_nhds_unique (ht m) (integralLimit x a (F m) m (hF m) (hval m) hb), factorCancel]
  simp_rw [he]
  rw [tendsto_add_atTop_iff_nat 1, convergence x a L]
  simp [hb]

lemma geometricResult (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (-z)^n) (1+z)⁻¹ := by
  have hh : ‖-z‖ < 1 := by simpa only [norm_neg] using hz
  simpa only [sub_neg_eq_add] using hasSum_geometric_of_norm_lt_one hh

lemma analyticResult : AnalyticAt ℂ (fun z : ℂ => (1+z)⁻¹) 1 ∧ ((1+(1:ℂ))⁻¹=1/2) := by
  constructor
  · apply AnalyticAt.inv
    · fun_prop
    · norm_num
  · norm_num

lemma expResult (t : ℝ) : HasSum (fun n : ℕ => (-t)^n / n.factorial) (Real.exp (-t)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (-t)

lemma borelResult : (∫ t : ℝ in Ioi 0, Real.exp (-t) * Real.exp (-t)) = 1/2 := by
  simp_rw [← Real.exp_add, show ∀ t : ℝ, -t + -t = -2*t from fun t => by ring]
  rw [integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  norm_num

lemma alternatingResult (x : ℝ) :
    ¬ ∃ L : ℂ, Tendsto (contour x (fun n => (-1:ℂ)^n)) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  have hb := (condOfSummable (coeffSummableNorm x (fun n => (-1:ℂ)^n) 1 (by
    intro n
    simp [norm_pow])).of_norm).summable
  have hh := (convergence x _ L).mpr ⟨hb,hL⟩
  have ht := (termTendsto _ _ hh).norm
  have he : (fun n : ℕ => ‖(-1:ℂ)^n‖) = fun _ => (1:ℝ) := by
    funext n
    simp [norm_pow]
  rw [he, norm_zero] at ht
  have hn := tendsto_nhds_unique ht (tendsto_const_nhds (x := (1:ℝ)))
  norm_num at hn

end OMA.Aux_mo_304040

theorem OMA.solution : type_of% @OMA.S_mo_304040.main := by
  open OMA.Aux_mo_304040 in
  exact ⟨gammaQuot, prodLog, weightDeriv, weightMono, interpolateExp,
    kernelValue, fixedCircle, fixedPath, independent, uniformResult, convergence,
    integralUniform, exhaust, geometricResult, analyticResult, expResult, borelResult,
    alternatingResult⟩
