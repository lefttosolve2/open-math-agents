import OMAStatements.S_mo_375886
import Mathlib

/-!
# Extracting a single zeta zero by a ratio of finite differences

The grid sum of a simple pole has a closed factorial/product formula.
Cauchy's integral formula bounds the relative contribution of the analytic
remainder by a constant times 2^(-n), uniformly for both grids. All but two
factors cancel in the ratio of the pole terms. The resulting limit is the
first nontrivial zeta zero itself.

H1 asks for a critical-line zero between heights 14 and 14.2. H2 asks for
simplicity and uniqueness in the closed disk of radius 4 centered at
5/6 + 14i. These are the two finite-height inputs left to be formalized.
They follow from the rigorously isolated zeros reported in D. J. Platt,
Isolating some non-trivial zeros of zeta, Math. Comp. 86 (2017), 2449–2467,
https://doi.org/10.1090/mcom/3198 and the associated zero data.

Source: https://mathoverflow.net/questions/375886
-/

namespace OMA.R_mo_375886_R1

open Set Complex Metric Filter Topology OMA.S_mo_375886 Finset
open scoped Real

set_option maxHeartbeats 4000000 in
private theorem recover {p₀ : ℂ} (hp₀ : p₀.re = 1/2 ∧ 14 < p₀.im ∧ p₀.im < 14+1/5)
    (hz₀ : riemannZeta p₀ = 0)
    (count : ∀ p ∈ closedBall (s0+1/2) 4, riemannZeta p = 0 →
      deriv riemannZeta p ≠ 0 ∧ ∀ w ∈ closedBall (s0+1/2) 4, riemannZeta w = 0 → w = p) :
    Tendsto z atTop (𝓝 p₀) := by

  -- The binomial finite difference of a reciprocal.
  let diff (h : ℂ) (k : ℕ) (f : ℂ → ℂ) (a : ℂ) :=
    (-1:ℂ)^k * (fwdDiff h)^[k] f a

  have diff_zero (h : ℂ) (f : ℂ → ℂ) (a : ℂ) : diff h 0 f a = f a := by simp [diff]

  have diff_succ (h : ℂ) (k : ℕ) (f : ℂ → ℂ) (a : ℂ) :
      diff h (k+1) f a = diff h k f a - diff h k f (a+h) := by
    simp only [diff, Function.iterate_succ_apply', fwdDiff, pow_succ]
    ring

  have diff_sum (h : ℂ) (k : ℕ) (f : ℂ → ℂ) (a : ℂ) :
      diff h k f a = ∑ j ∈ range (k+1), (-1:ℂ)^j * (k.choose j:ℂ) * f (a+j*h) := by
    unfold diff
    rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hn : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hs : (-1:ℂ)^k * (-1:ℂ)^(k-j) = (-1:ℂ)^j := by
      rw [← pow_add, show k+(k-j)=2*(k-j)+j by omega, pow_add, pow_mul]
      norm_num
    simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    linear_combination ((k.choose j : ℂ)*f (a+j*h))*hs

  have diff_congr (h : ℂ) (k : ℕ) {f g : ℂ → ℂ} {a : ℂ}
      (eq : ∀ j ≤ k, f (a+j*h) = g (a+j*h)) : diff h k f a = diff h k g a := by
    rw [diff_sum,diff_sum]
    apply sum_congr rfl
    intro j hj
    rw [eq j (Nat.lt_succ_iff.mp (mem_range.mp hj))]

  have diff_add (h : ℂ) (k : ℕ) (f g : ℂ → ℂ) (a : ℂ) :
      diff h k (fun z => f z+g z) a = diff h k f a + diff h k g a := by
    simp only [diff_sum, mul_add, sum_add_distrib]

  have diff_mul (h : ℂ) (k : ℕ) (b : ℂ) (f : ℂ → ℂ) (a : ℂ) :
      diff h k (fun z => b*f z) a = b*diff h k f a := by
    simp only [diff_sum, Finset.mul_sum]
    apply sum_congr rfl
    intros; ring

  let nodeprod (h a p : ℂ) (k : ℕ) :=
    ∏ j ∈ range (k+1), (a+j*h-p)

  have nodeprod_last (h a p : ℂ) (k : ℕ) :
      nodeprod h a p (k+1) = nodeprod h a p k * (a+(k+1)*h-p) := by
    simp [nodeprod,prod_range_succ]

  have nodeprod_first (h a p : ℂ) (k : ℕ) :
      nodeprod h a p (k+1) = (a-p)*nodeprod h (a+h) p k := by
    unfold nodeprod
    rw [prod_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro j _; ring

  have nodeprod_ne {h a p : ℂ} {k : ℕ} (hn : ∀ j ≤ k, a+j*h≠p) : nodeprod h a p k ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (hn j (Nat.lt_succ_iff.mp (mem_range.mp hj)))

  have diff_reciprocal (h p : ℂ) (k : ℕ) (a : ℂ) (hn : ∀ j ≤ k, a+j*h≠p) :
      diff h k (fun z => (z-p)⁻¹) a = (k.factorial:ℂ)*h^k / nodeprod h a p k := by
    induction k generalizing a with
    | zero => simp [diff_zero,nodeprod]
    | succ k ih =>
      have hn₁ : ∀ j ≤ k, a+j*h≠p := fun j hj => hn j (by omega)
      have hn₂ : ∀ j ≤ k, (a+h)+j*h≠p := by
        intro j hj
        rw [show (a+h)+j*h=a+((j+1:ℕ):ℂ)*h by push_cast; ring]
        exact hn (j+1) (by omega)
      have ed := nodeprod_last h a p k
      have ef := nodeprod_first h a p k
      have n₁ := nodeprod_ne hn₁
      have n₂ := nodeprod_ne hn₂
      have n₃ := nodeprod_ne hn
      rw [diff_succ, ih _ hn₁, ih _ hn₂, eq_div_iff n₃, sub_mul]
      rw [ed]
      conv_lhs => rhs; rw [← ed, ef]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      field_simp
      <;> ring

  -- Cauchy's formula bounds the relative contribution of the analytic part.
  let tau : ℂ := 2*(Real.pi:ℂ)*I
  let scale (h : ℂ) (k : ℕ) : ℂ := (k.factorial:ℂ)*h^k
  let principal (h a p : ℂ) (k : ℕ) : ℂ := scale h k / nodeprod h a p k

  have tau_ne : tau ≠ 0 := by simp [tau, Real.pi_ne_zero]
  have scale_ne {h : ℂ} (hh : h ≠ 0) (k : ℕ) : scale h k ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) (pow_ne_zero _ hh)

  have circle_kernel {c w : ℂ} {H : ℂ → ℂ}
      (hd : DifferentiableOn ℂ H (closedBall c 4)) (hw : w ∈ ball c 4) :
      (∮ z in C(c, 4), H z * (w-z)⁻¹) = -tau * H w := by
    have he := hd.circleIntegral_sub_inv_smul hw
    calc _ = (-1:ℂ)*(∮ z in C(c,4), (z-w)⁻¹ • H z) := by
          rw [← circleIntegral.integral_const_mul]
          apply circleIntegral.integral_congr (by norm_num)
          intro z _
          dsimp only
          rw [show w-z= -(z-w) by ring, inv_neg, smul_eq_mul]
          ring
      _ = _ := by rw [he]; simp [tau, smul_eq_mul]

  have circle_diff {h a c : ℂ} {k : ℕ} {H : ℂ → ℂ}
      (hd : DifferentiableOn ℂ H (closedBall c 4)) (hn : ∀ j ≤ k, a+j*h ∈ ball c 4) :
      (∮ z in C(c,4), H z * principal h a z k) = -tau * diff h k H a := by
    let b (j : ℕ) := (-1:ℂ)^j * (k.choose j:ℂ)
    have ne (z : ℂ) (hz : z ∈ sphere c 4) (j : ℕ) (hj : j ≤ k) : a+j*h ≠ z := by
      rintro rfl
      exact (mem_sphere.mp hz).not_lt (mem_ball.mp (hn j hj))
    have hc (j : ℕ) (hj : j ∈ range (k+1)) :
        CircleIntegrable (fun z => b j * (H z * (a+j*h-z)⁻¹)) c 4 := by
      apply ContinuousOn.circleIntegrable (by norm_num)
      exact continuousOn_const.mul ((hd.continuousOn.mono sphere_subset_closedBall).mul
        ((continuousOn_const.sub continuousOn_id).inv₀ fun z hz =>
          sub_ne_zero.mpr (ne z hz j (by simpa using hj))))
    calc _ = ∮ z in C(c,4), ∑ j ∈ range (k+1), b j * (H z * (a+j*h-z)⁻¹) := by
          apply circleIntegral.integral_congr (by norm_num)
          intro z hz
          dsimp only
          unfold principal scale
          rw [← diff_reciprocal h z k a (ne _ hz), diff_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [b]; ring
      _ = _ := by
          rw [circleIntegral.integral_fun_sum hc,diff_sum,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [circleIntegral.integral_const_mul, circle_kernel hd (hn j (by simpa using hj))]
          dsimp [b]; ring

  have product_ratio_bound {h a p c z : ℂ} {k : ℕ} (hn : ∀ j ≤ k, dist (a+j*h) c ≤ 1)
      (hp : dist p c ≤ 1/2) (hz : z ∈ sphere c 4) :
      ‖nodeprod h a p k / nodeprod h a z k‖ ≤ (1/2:ℝ)^(k+1) := by
    unfold nodeprod
    rw [← Finset.prod_div_distrib, norm_prod]
    calc _ ≤ ∏ _j ∈ range (k+1), (1/2:ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro j hj
          have ha := hn j (by simpa using hj)
          have num : ‖a+j*h-p‖ ≤ 3/2 := by
            rw [← dist_eq_norm]
            linarith [dist_triangle_right (a+j*h) p c]
          have den : 3 ≤ ‖a+j*h-z‖ := by
            rw [← dist_eq_norm]
            have he := mem_sphere.mp hz
            linarith [dist_triangle z (a+j*h) c, dist_comm z (a+j*h)]
          rw [norm_div]
          apply (div_le_iff₀ (by linarith)).mpr
          linarith
      _ = _ := by simp

  have relative_bound {H : ℂ → ℂ} {c : ℂ} (hd : DifferentiableOn ℂ H (closedBall c 4)) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (h a p : ℂ) (k : ℕ), h≠0 →
        (∀ j ≤ k, dist (a+j*h) c ≤ 1) → dist p c ≤ 1/2 → (∀ j ≤ k, a+j*h≠p) →
        ‖diff h k H a / principal h a p k‖ ≤ K*(1/2:ℝ)^(k+1) := by
    obtain ⟨B,hB⟩ := (isCompact_sphere c 4).bddAbove_image
      ((hd.continuousOn.mono sphere_subset_closedBall).norm)
    let M := max B 0
    have hM : 0 ≤ M := le_max_right _ _
    have hN := norm_pos_iff.mpr tau_ne
    refine ⟨2*Real.pi*4*M/‖tau‖, by positivity, ?_⟩
    intro h a p k hh hn hp hnp
    have hs := scale_ne hh k
    have hP := nodeprod_ne hnp
    have he := circle_diff hd (fun j hj => mem_ball.mpr (lt_of_le_of_lt (hn j hj) (by norm_num)))
    have eq : (∮ z in C(c,4), H z * (nodeprod h a p k / nodeprod h a z k)) =
        -tau*(diff h k H a / principal h a p k) := by
      calc _ = (nodeprod h a p k / scale h k) * (∮ z in C(c,4), H z * principal h a z k) := by
            rw [← circleIntegral.integral_const_mul]
            apply circleIntegral.integral_congr (by norm_num)
            intro z hz
            dsimp only
            unfold principal
            field_simp <;> ring
        _ = _ := by rw [he]; dsimp [principal]; field_simp <;> ring
    have hb := circleIntegral.norm_integral_le_of_norm_le_const
      (f:=fun z => H z*(nodeprod h a p k / nodeprod h a z k)) (c:=c) (R:=4) (by norm_num)
      (C:=M*(1/2:ℝ)^(k+1)) (fun z hz => by
        rw [norm_mul]
        exact mul_le_mul ((hB (mem_image_of_mem _ hz)).trans (le_max_left _ _))
          (product_ratio_bound hn hp hz) (norm_nonneg _) hM)
    rw [eq,norm_mul,norm_neg] at hb
    calc _ ≤ 2*Real.pi*4*(M*(1/2:ℝ)^(k+1))/‖tau‖ :=
          (le_div_iff₀ hN).mpr (by rwa [mul_comm _ ‖tau‖])
      _ = _ := by ring

  -- Regularize a simple zero using two extended divided slopes.
  let center : ℂ := s0+1/2

  let FirstZero (p : ℂ) : Prop := p.re = 1/2 ∧ 14 < p.im ∧ p.im < 14+1/5

  have center_re : center.re = 5/6 := by norm_num [center,s0, Complex.div_re,Complex.mul_re]
  have center_im : center.im = 14 := by norm_num [center,s0, Complex.div_im,Complex.mul_im]

  have first_diameter {p : ℂ} (hp : FirstZero p) : dist p center ≤ 1/2 := by
    rw [dist_eq_norm]
    have e := Complex.sq_norm (p-center)
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,center_re,center_im,hp.1] at e
    have hi : 0 < p.im-14 := by linarith [hp.2.1]
    have hu : p.im-14 < 1/5 := by linarith [hp.2.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (show 0≤1/5+(p.im-14) by linarith),
      norm_nonneg (p-center)]

  have singular_part {p : ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (closedBall center 4))
      (hp : FirstZero p) (hz : g p=0) (hs : deriv g p ≠ 0)
      (ho : ∀ z ∈ closedBall center 4, z ≠ p → g z≠0) :
      ∃ (b : ℂ) (H : ℂ → ℂ), b≠0 ∧ DifferentiableOn ℂ H (closedBall center 4) ∧
        ∀ z ∈ closedBall center 4, z≠p → (g z)⁻¹ = b*(z-p)⁻¹ + H z := by
    let T := closedBall center 4
    have hpb : T ∈ 𝓝 p := closedBall_mem_nhds_of_mem (mem_ball.mpr
      (lt_of_le_of_lt (first_diameter hp) (by norm_num)))
    let q := dslope g p
    have hd : DifferentiableOn ℂ q T := (Complex.differentiableOn_dslope hpb).mpr hg
    have eq (z : ℂ) (hn : z ≠ p) : q z = g z / (z-p) := by
      simp [q,dslope_of_ne _ hn,slope_def_field,hz]
    have hnq : ∀ z ∈ T, q z ≠ 0 := by
      intro z hzo
      by_cases e : z=p
      · simpa only [q,e,dslope_same] using hs
      · rw [eq _ e]
        exact div_ne_zero (ho _ hzo e) (sub_ne_zero.mpr e)
    let Q : ℂ → ℂ := fun z => (q z)⁻¹
    have hQ : DifferentiableOn ℂ Q T := hd.inv hnq
    refine ⟨Q p,dslope Q p,inv_ne_zero (by simpa only [q,dslope_same] using hs),
      (Complex.differentiableOn_dslope hpb).mpr hQ, ?_⟩
    intro z hzo hzp
    have ng := ho _ hzo hzp
    have zd := sub_ne_zero.mpr hzp
    rw [dslope_of_ne _ hzp,slope_def_field]
    dsimp only [Q]
    rw [eq _ hzp]
    field_simp <;> ring

  have zeta_on_disk : DifferentiableOn ℂ riemannZeta (closedBall center 4) := by
    intro z hz
    apply (differentiableAt_riemannZeta _).differentiableWithinAt
    rintro rfl
    have h := mem_closedBall.mp hz
    rw [dist_eq_norm] at h
    have e := Complex.abs_im_le_norm (1-center)
    rw [Complex.sub_im, Complex.one_im, center_im] at e
    norm_num at e
    linarith

  -- Identify the two grids and bound their distance to the contour.
  let mesh (k : ℕ) : ℂ := (((k:ℝ)+1)⁻¹ : ℝ)
  let anchor (k : ℕ) (r : ℝ) : ℂ := s0+((r/((k:ℝ)+1):ℝ):ℂ)

  have mesh_ne (k : ℕ) : mesh k≠0 := by unfold mesh; exact ofReal_ne_zero.mpr (by positivity)
  have mesh_step (k : ℕ) : ((k:ℂ)+1)*mesh k=1 := by
    unfold mesh
    rw [ofReal_inv,ofReal_add,ofReal_one,ofReal_natCast]
    apply mul_inv_cancel₀
    exact_mod_cast (show (k:ℝ)+1 ≠ 0 by positivity)

  have anchor_one (k : ℕ) : anchor k 1 = s0+mesh k := by simp [anchor,mesh,one_div]
  have anchor_two (k : ℕ) : anchor k 2 = anchor k 1+mesh k := by
    dsimp [anchor,mesh]; push_cast; ring

  have mesh_cast (k : ℕ) : mesh k = ((k.succ : ℕ):ℂ)⁻¹ := by
    dsimp [mesh]; push_cast; rfl

  have on_mesh (k j : ℕ) (r : ℝ) :
      anchor k r + j*mesh k = s0 + (((r+j)/((k:ℝ)+1):ℝ):ℂ) := by
    dsimp [anchor,mesh]; push_cast; ring

  have node_bound {k j : ℕ} {r : ℝ} (hk : 1 ≤ k) (hj : j ≤ k) (hr : r ∈ Set.Icc (1:ℝ) 2) :
      dist (anchor k r + j*mesh k) center ≤ 1 := by
    unfold center
    rw [on_mesh,dist_eq_norm,show s0+(((r+j)/((k:ℝ)+1):ℝ):ℂ) -(s0+1/2)=
      ((((r+j)/((k:ℝ)+1))-1/2:ℝ):ℂ) by push_cast; ring, Complex.norm_real,Real.norm_eq_abs]
    have hh : (0:ℝ)<k+1 := by positivity
    have hkj : (j:ℝ)≤k := by exact_mod_cast hj
    have hkk : (1:ℝ)≤k := by exact_mod_cast hk
    obtain ⟨h1,h2⟩ := hr
    apply abs_le.mpr
    constructor
    · have h : 0≤(r+j)/((k:ℝ)+1) := by apply div_nonneg _ hh.le; positivity
      linarith
    · have h : (r+j)/((k:ℝ)+1) ≤ 3/2 := (div_le_iff₀ hh).mpr (by linarith)
      linarith

  have node_ne_first {p : ℂ} (hp : FirstZero p) (k j : ℕ) (r : ℝ) : anchor k r + j*mesh k≠p := by
    rw [on_mesh]
    intro h
    have e := congrArg Complex.im h
    simp only [Complex.add_im,ofReal_im,add_zero] at e
    have z : s0.im = 14 := by norm_num [s0,Complex.mul_im,Complex.div_im]
    linarith [hp.2.1]

  have mesh_limit : Tendsto mesh atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [mesh,Complex.ofReal_zero] using! continuous_ofReal.continuousAt.tendsto.comp h

  have alt_diff (k : ℕ) (s : ℂ) :
      altSum (k+1) s = diff (mesh k) k (fun z => (riemannZeta z)⁻¹) (s+mesh k) := by
    rw [altSum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,diff_sum]
    simp only [Nat.add_sub_cancel,Nat.add_one_sub_one, Nat.add_sub_cancel_left]
    apply Finset.sum_congr (by congr 1 <;> omega)
    intro j hj
    rw [mesh_cast]
    simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_succ]
    have e : ((1:ℂ)+j)/(k+1)+s = s+((k:ℂ)+1)⁻¹+(j:ℂ)*((k:ℂ)+1)⁻¹ := by ring
    rw [e,div_eq_mul_inv]

  -- Take the ratio and recover the location of the zero.
  let P (p : ℂ) (r : ℝ) (k : ℕ) := principal (mesh k) (anchor k r) p k

  have P_ne {p : ℂ} (hp : FirstZero p) (r : ℝ) (k : ℕ) : P p r k≠0 :=
    div_ne_zero (scale_ne (mesh_ne k) k) (nodeprod_ne (fun j _ => node_ne_first hp k j r))

  have P_ratio {p : ℂ} (hp : FirstZero p) (k : ℕ) :
      P p 1 k / P p 2 k = (anchor k 1+1-p)/(anchor k 1-p) := by
    let a := anchor k 1
    let h := mesh k
    have hs := scale_ne (mesh_ne k) k
    have n₁ := nodeprod_ne (fun j _ => node_ne_first hp k j 1)
      (k:=k)
    have n₂ := nodeprod_ne (fun j _ => node_ne_first hp k j 2)
      (k:=k)
    have n₀ : a-p ≠ 0 := sub_ne_zero.mpr (by simpa [a] using node_ne_first hp k 0 1)
    have he : nodeprod h a p k * (a+1-p) = (a-p)*nodeprod h (anchor k 2) p k := by
      have e := (nodeprod_last h a p k).symm.trans (nodeprod_first h a p k)
      simpa only [h, a, mesh_step, ← anchor_two] using e
    dsimp only [a,h] at he n₀
    unfold P principal
    rw [div_div_div_comm, div_self hs, one_div, inv_div]
    exact (div_eq_div_iff n₁ n₀).mpr (by linear_combination -he)

  have relative_tends_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (closedBall center 4))
      {p : ℂ} (hp : FirstZero p) {r : ℝ} (hr : r ∈ Set.Icc (1:ℝ) 2) :
      Tendsto (fun k => diff (mesh k) k H (anchor k r) / P p r k) atTop (𝓝 0) := by
    obtain ⟨M,_,hm⟩ := relative_bound hH
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (show (1/2:ℝ)<1 by norm_num)
    apply squeeze_zero_norm' (a:=fun k : ℕ => M*(1/2:ℝ)^(k+1))
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact hm _ _ _ _ (mesh_ne k) (fun j hj => node_bound hk hj hr) (first_diameter hp)
        (fun j _ => node_ne_first hp k j r)
    · simpa only [pow_succ,zero_mul,mul_zero] using! (decay.mul_const (1/2:ℝ)).const_mul M

  have normalized_sample {p b : ℂ} (hp : FirstZero p) {H : ℂ → ℂ}
      (hH : DifferentiableOn ℂ H (closedBall center 4))
      (he : ∀ w ∈ closedBall center 4, w≠p → (riemannZeta w)⁻¹ = b*(w-p)⁻¹ + H w)
      {r : ℝ} (hr : r ∈ Set.Icc (1:ℝ) 2) :
      Tendsto (fun k => diff (mesh k) k (fun w => (riemannZeta w)⁻¹) (anchor k r) / P p r k)
        atTop (𝓝 b) := by
    have ht := (relative_tends_zero hH hp hr).const_add b
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [diff_congr (f:=fun w => (riemannZeta w)⁻¹) (g:=fun w => b*(w-p)⁻¹+H w) (eq:=fun j hj => he _
      (mem_closedBall.mpr ((node_bound hk hj hr).trans (by norm_num))) (node_ne_first hp _ _ _))]
    rw [diff_add, diff_mul, diff_reciprocal _ _ _ _ (fun j _ => node_ne_first hp k j r)]
    change b+_ = (b*P p r k+_)/P p r k
    field_simp [P_ne hp r k]

  have limit_from_zero {p : ℂ} (hp : FirstZero p) (hz : riemannZeta p=0)
      (hs : deriv riemannZeta p ≠ 0)
      (ho : ∀ w ∈ closedBall center 4, w ≠ p → riemannZeta w ≠ 0) :
      Tendsto z atTop (𝓝 p) := by
    obtain ⟨b,H,hb,hH,he⟩ := singular_part zeta_on_disk hp hz hs ho
    have hr₁ : (1:ℝ) ∈ Set.Icc 1 2 := by constructor <;> norm_num
    have hr₂ : (2:ℝ) ∈ Set.Icc 1 2 := by constructor <;> norm_num
    let A (r : ℝ) (k : ℕ) := diff (mesh k) k (fun w => (riemannZeta w)⁻¹) (anchor k r)
    have h₁ := normalized_sample hp hH he hr₁
    have h₂ := normalized_sample hp hH he hr₂
    have hrat : Tendsto (fun k => (A 1 k/P p 1 k)/(A 2 k/P p 2 k)) atTop (𝓝 1) := by
      simpa only [div_self hb,Pi.div_def] using! h₁.div h₂ hb
    have aa : Tendsto (fun k => anchor k 1) atTop (𝓝 s0) := by
      simpa only [anchor_one,add_zero] using! mesh_limit.const_add s0
    have dn : s0-p ≠ 0 := by
      intro e
      have ee := congrArg Complex.im (sub_eq_zero.mp e)
      have zi : s0.im=14 := by norm_num [s0,Complex.mul_im,Complex.div_im]
      linarith [hp.2.1]
    let q := (s0+1-p)/(s0-p)
    have scalar : Tendsto (fun k => P p 1 k/P p 2 k) atTop (𝓝 q) := by
      simpa only [P_ratio hp, q, Pi.div_def] using! ((aa.add_const 1).sub_const p).div (aa.sub_const p) dn
    have rat : Tendsto (fun k => A 1 k/A 2 k) atTop (𝓝 q) := by
      rw [← mul_one q]
      apply (scalar.mul hrat).congr'
      apply Eventually.of_forall
      intro k
      simp only [Pi.mul_apply]
      field_simp [P_ne hp 1 k,P_ne hp 2 k]
    have qq : 1-q≠0 := by
      dsimp [q]
      field_simp
      ring_nf
      norm_num
    have el : (1-q)⁻¹ + 0 + s0 = p := by
      dsimp [q]
      field_simp
      <;> ring
    apply (tendsto_add_atTop_iff_nat 1).mp
    rw [← el]
    apply ((((rat.const_sub 1).inv₀ qq).add mesh_limit).add_const s0).congr'
    apply Eventually.of_forall
    intro k
    simp only [z,alt_diff, anchor_one,anchor_two,A,Pi.add_apply,Pi.inv_apply,Pi.sub_apply,
      Nat.cast_add,Nat.cast_one,one_div]
    rw [mesh_cast]
    simp only [Nat.cast_succ]

  have hfirst : FirstZero p₀ := hp₀
  have hin : p₀ ∈ closedBall center 4 := mem_closedBall.mpr
    ((first_diameter hfirst).trans (by norm_num))
  obtain ⟨hs, hu⟩ := count p₀ hin hz₀
  apply limit_from_zero hfirst hz₀ hs
  exact fun w hw hpw hzw => hpw (hu w hw hzw)

/-- A critical-line zero between heights 14 and 14.2. -/
def H1 : Prop := ∃ p : ℂ, (p.re = 1/2 ∧ 14 < p.im ∧ p.im < 14+1/5) ∧ riemannZeta p = 0

/-- All zeros in the specified disk are simple and at most one exists there. -/
def H2 : Prop := ∀ p ∈ closedBall (s0+1/2) 4, riemannZeta p = 0 →
  deriv riemannZeta p ≠ 0 ∧ ∀ w ∈ closedBall (s0+1/2) 4, riemannZeta w = 0 → w = p

theorem main : H1 → H2 → type_of% @OMA.S_mo_375886.main := by
  rintro ⟨p,hp,hz⟩ hcount
  exact ⟨p, recover hp hz hcount, hp.1⟩

end OMA.R_mo_375886_R1
