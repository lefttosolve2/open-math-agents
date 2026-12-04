import OMAStatements.S_arxiv_2306_14547
import Mathlib

/- The merged statement by @xdaybreakerx formalizes Conjecture 1.2 of Neal Bez,
Shinya Kinoshita and Shobu Shiraki. Its top differentiability parameter
is real analyticity. The following also checks the full conjecture with the
smoothness parameter of the paper. The smooth estimate fails on finite
families of separated Fourier packets at dimension two and exponents six.
See https://arxiv.org/abs/2306.14547. -/

namespace X1OrthoWave

open OMA.S_arxiv_2306_14547 MeasureTheory Set
open scoped ContDiff ENNReal BigOperators

def DataAt (smoothness : WithTop ℕ∞) {d N : ℕ} (s : ℝ)
    (f : Fin N → Space d → ℂ) : Prop :=
  (∀ j, ContDiff ℝ smoothness (f j) ∧ HasCompactSupport (f j) ∧ 0 ∉ tsupport (f j)) ∧
  ∀ i j, (∫ ξ, ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * (starRingEnd ℂ) (f i ξ) * f j ξ) =
    if i = j then (2 * (Real.pi : ℂ)) ^ d else 0

def EstimateAt (smoothness : WithTop ℕ∞) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q r β : ℝ, 2 < q → 2 ≤ r → 1 ≤ β →
    1 / q ≤ ((d : ℝ) - 1) / 2 * (1 / 2 - 1 / r) →
    (((d : ℝ) / r > ((d : ℝ) - 1) / q ∧
        β ≤ ((d : ℝ) / 2) / (1 / q + (d : ℝ) / r)) ∨
      ((d : ℝ) / r ≤ ((d : ℝ) - 1) / q ∧ β < q / 2)) →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (f : Fin N → Space d → ℂ),
      DataAt smoothness ((d : ℝ) / 2 - (d : ℝ) / r - 1 / q) f →
      ∀ c : Fin N → ℂ, mixedNorm q r f c ≤
        ENNReal.ofReal (C * (∑ j, ‖c j‖ ^ β) ^ (1 / β))

theorem analytic_endpoint : EstimateAt ⊤ := by
  intro d _ q r β hq hr hβ _ _
  refine ⟨1,zero_lt_one,?_⟩
  intro N f hf c
  have hempty : IsEmpty (Fin N) := ⟨by
    intro j
    have hz : f j = 0 := by
      apply (hf.1 j).1.analyticOnNhd.eq_of_eventuallyEq (g := (0 : Space d → ℂ)) analyticOnNhd_const
      filter_upwards [(isClosed_tsupport (f j)).isOpen_compl.mem_nhds (hf.1 j).2.2] with ξ hξ
      exact image_eq_zero_of_notMem_tsupport hξ
    have h := hf.2 j j
    simp [hz] at h
    exact (pow_ne_zero d (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) h.symm⟩
  have h₁ : 0 < r/2 := by linarith
  have h₂ : 0 < q/r := div_pos (by linarith) (by linarith)
  have h₃ : 0 < 2/q := div_pos (by norm_num) (by linarith)
  simp [mixedNorm,Real.zero_rpow h₁.ne',ENNReal.zero_rpow_of_pos h₂,ENNReal.zero_rpow_of_pos h₃]

end X1OrthoWave

namespace X1OrthoWave

open OMA.S_arxiv_2306_14547 MeasureTheory Set Metric
open scoped BigOperators Topology ENNReal ContDiff RealInnerProductSpace

abbrev V := Space 2

noncomputable def base : ContDiffBump (0 : V) := ⟨1/16,1/8,by norm_num,by norm_num⟩

noncomputable def bump (z ξ : V) : ℝ := base (ξ-z)

theorem bump_diff (z : V) : ContDiff ℝ ∞ (bump z) :=
  base.contDiff.comp (contDiff_id.sub contDiff_const)

theorem bump_compact (z : V) : HasCompactSupport (bump z) := by
  exact base.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z)

theorem bump_nonneg (z ξ : V) : 0 ≤ bump z ξ := base.nonneg

theorem bump_one (z : V) : bump z z = 1 := by
  change base (z-z) = 1
  rw [sub_self]
  apply base.one_of_mem_closedBall
  simp [base]

theorem bump_dist {z ξ : V} (h : bump z ξ ≠ 0) : ‖ξ-z‖ < 1/8 := by
  have hm : ξ-z ∈ Function.support base := h
  rw [base.support_eq] at hm
  simpa [Metric.mem_ball,dist_zero_right,base] using hm

theorem bump_tsupport {z ξ : V} (h : ξ ∈ tsupport (bump z)) : ‖ξ-z‖ ≤ 1/8 := by
  have hc : IsClosed {y : V | ‖y-z‖ ≤ 1/8} := isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  exact (closure_minimal (fun y hy => (bump_dist hy).le) hc) h

noncomputable def mass : ℝ := ∫ ξ : V, base ξ
noncomputable def energy (z : V) : ℝ := ∫ ξ, ‖ξ‖ * (bump z ξ)^2
noncomputable def fourierDenom : ℝ := (2 * Real.pi)^2

theorem denom_pos : 0 < fourierDenom := by unfold fourierDenom; positivity

theorem integral_bump (z : V) : (∫ ξ, bump z ξ) = mass := by
  exact integral_sub_right_eq_self _ _

theorem energy_int (z : V) : Integrable (fun ξ => ‖ξ‖ * (bump z ξ)^2) := by
  refine (continuous_norm.mul ((bump_diff z).continuous.pow 2)).integrable_of_hasCompactSupport ?_
  simp only [pow_two]
  exact (bump_compact z).mul_right.mul_left

theorem energy_pos {z : V} (hz : z ≠ 0) : 0 < energy z := by
  apply integral_pos_of_integrable_nonneg_nonzero
    (continuous_norm.mul ((bump_diff z).continuous.pow 2)) (energy_int z)
    (fun y => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (x := z)
  simp [bump_one,hz]

theorem mass_pos : 0 < mass := base.integral_pos

theorem energy_le (z : V) : energy z ≤ (‖z‖ + 1) * mass := by
  rw [←integral_bump z,← integral_const_mul]
  apply integral_mono (energy_int z) (((bump_diff z).continuous.integrable_of_hasCompactSupport
      (bump_compact z)).const_mul _)
  intro ξ
  by_cases h : bump z ξ = 0
  · simp [h]
  · have hh := bump_dist h
    have hn := norm_add_le (ξ-z) z
    rw [sub_add_cancel] at hn
    have hu : bump z ξ ≤ 1 := base.le_one
    have hp := bump_nonneg z ξ
    calc
      ‖ξ‖ * bump z ξ ^ 2 ≤ (‖z‖ + 1) * bump z ξ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hp (sub_nonneg.mpr hu)]) (by positivity)

end X1OrthoWave

namespace X1OrthoWave

open OMA.S_arxiv_2306_14547 MeasureTheory Set Metric
open scoped BigOperators Topology ENNReal ContDiff RealInnerProductSpace

noncomputable def osc (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)
noncomputable def phase (t : ℝ) (x ξ : V) := ⟪x,ξ⟫ + t * ‖ξ‖

theorem osc_norm (a : ℝ) : ‖osc a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem osc_add (a b : ℝ) : osc (a+b) = osc a * osc b := by
  simp [osc,add_mul,Complex.exp_add]

theorem phase_close {t : ℝ} {x z ξ : V} (ht : |t| ≤ 1) (hx : ‖x‖ ≤ 1)
    (hs : bump z ξ ≠ 0) : |phase t x ξ - phase t x z| ≤ 1/4 := by
  have hn := bump_dist hs
  have hh := abs_real_inner_le_norm x (ξ-z)
  have hd : |‖ξ‖ - ‖z‖| ≤ ‖ξ-z‖ := abs_norm_sub_norm_le _ _
  have he : phase t x ξ - phase t x z = ⟪x,ξ-z⟫ + t * (‖ξ‖ - ‖z‖) := by
    simp [phase,inner_sub_right]; ring
  rw [he]
  calc
    _ ≤ |⟪x,ξ-z⟫| + |t| * |‖ξ‖-‖z‖| := by simpa [abs_mul] using abs_add_le ⟪x,ξ-z⟫ (t*(‖ξ‖-‖z‖))
    _ ≤ 1 * ‖ξ-z‖ + 1 * ‖ξ-z‖ :=
      add_le_add (hh.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
        (mul_le_mul ht hd (abs_nonneg _) zero_le_one)
    _ ≤ _ := by linarith

theorem cos_lower {a : ℝ} (ha : |a| ≤ 1/4) : 1/2 ≤ (osc a).re := by
  rw [osc,Complex.exp_ofReal_mul_I_re,← Real.cos_abs,← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  linarith [Real.pi_gt_three]

theorem bump_ccompact (z : V) : HasCompactSupport (fun ξ => (bump z ξ : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (bump_compact z)
  intro ξ h
  apply subset_tsupport
  simpa [Function.mem_support] using h

noncomputable def den (t : ℝ) (x z ξ : V) := osc (phase t x ξ - phase t x z) * (bump z ξ : ℂ)

theorem den_int (t : ℝ) (x z : V) : Integrable (den t x z) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold den osc phase
    have hc := (bump_diff z).continuous
    fun_prop
  · exact (bump_ccompact z).mul_left

noncomputable def amplitude := mass / (2 * fourierDenom)

theorem amp_pos : 0 < amplitude := div_pos mass_pos (mul_pos (by norm_num) denom_pos)

theorem bump_wave {t : ℝ} {x : V} (ht : |t| ≤ 1) (hx : ‖x‖ ≤ 1) (z : V) :
    amplitude ≤ ‖wave (fun ξ => (bump z ξ : ℂ)) t x‖ := by
  have hbound : mass/2 ≤ (∫ ξ, den t x z ξ).re := by
    have hr : (∫ ξ, den t x z ξ).re = ∫ ξ, (den t x z ξ).re := (integral_re (den_int t x z)).symm
    rw [hr,← integral_bump z,div_eq_inv_mul,← integral_const_mul]
    apply integral_mono (((bump_diff z).continuous.integrable_of_hasCompactSupport (bump_compact z)).const_mul _)
      (den_int t x z).re
    intro ξ
    by_cases h : bump z ξ = 0
    · simp [den,h]
    · simpa [den,Complex.mul_re,one_div] using
        mul_le_mul_of_nonneg_right (cos_lower (phase_close ht hx h)) (bump_nonneg z ξ)
  have eqint : (∫ ξ, osc (phase t x ξ) * (bump z ξ : ℂ)) =
      osc (phase t x z) * ∫ ξ, den t x z ξ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [den,← mul_assoc,← osc_add]
    congr 2
    ring
  have hn := le_trans hbound (Complex.re_le_norm _)
  change amplitude ≤ ‖(∫ ξ, osc (phase t x ξ) * (bump z ξ : ℂ)) / _‖
  rw [eqint,norm_div,norm_mul,osc_norm,one_mul]
  have he : ‖(2 * (Real.pi : ℂ)) ^ 2‖ = fourierDenom := by
    simp [fourierDenom,norm_pow,Complex.norm_real,Real.norm_eq_abs,Real.pi_pos.le]
  rw [he,le_div_iff₀ denom_pos]
  unfold amplitude
  field_simp [ne_of_gt denom_pos]
  linarith

end X1OrthoWave

namespace X1OrthoWave

open OMA.S_arxiv_2306_14547 MeasureTheory Set Metric
open scoped BigOperators Topology ENNReal ContDiff RealInnerProductSpace

abbrev Grid (K : ℕ) := Σ s : Fin K, Fin (2 ^ s.val) × Fin (2 ^ s.val)

def pairNat {K : ℕ} (p : Grid K) : ℕ × ℕ :=
  (2 ^ p.1.val + p.2.1.val,p.2.2.val)

theorem disjoint_rows {a b u v : ℕ} (ha : a < b) (hu : u < 2^a) :
    2^a + u < 2^b + v := by
  have h : 2^(a+1) ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) ha
  rw [pow_succ] at h
  omega

theorem pairNat_inj {K : ℕ} : Function.Injective (@pairNat K) := by
  rintro ⟨s,⟨u,v⟩⟩ ⟨t,⟨w,x⟩⟩ he
  have h1 : 2^s.val + u.val = 2^t.val + w.val := congrArg Prod.fst he
  have h2 : v.val = x.val := congrArg Prod.snd he
  have hst : s = t := by
    apply Fin.ext
    rcases lt_trichotomy s.val t.val with h|h|h
    · have := disjoint_rows (v := w.val) h u.isLt
      omega
    · exact h
    · have := disjoint_rows (v := u.val) h w.isLt
      omega
  subst t
  obtain rfl : u = w := Fin.ext (Nat.add_left_cancel h1)
  obtain rfl : v = x := Fin.ext h2
  rfl

noncomputable def lattice (a b : ℕ) : V := WithLp.toLp 2 ![(a : ℝ),(b : ℝ)]
noncomputable def center {K : ℕ} (p : Grid K) := lattice (pairNat p).1 (pairNat p).2
noncomputable def size {K : ℕ} (p : Grid K) : ℝ := 2 ^ p.1.val

theorem size_one {K : ℕ} (p : Grid K) : 1 ≤ size p := one_le_pow₀ (by norm_num)

theorem nat_gap {a b : ℕ} (h : a ≠ b) : 1 ≤ |(a : ℝ) - b| := by
  obtain h | h := lt_or_gt_of_ne h
  · rw [abs_of_nonpos (by exact_mod_cast (show (a:ℤ) - b ≤ 0 by omega))]
    have hh : (a:ℝ) + 1 ≤ b := by exact_mod_cast h
    linarith
  · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ (a:ℤ) - b by omega))]
    have hh : (b:ℝ) + 1 ≤ a := by exact_mod_cast h
    linarith

theorem lattice_gap {a b c d : ℕ} (h : (a,b) ≠ (c,d)) :
    1 ≤ ‖lattice a b - lattice c d‖ := by
  by_cases hac : a=c
  · have hbd : b≠d := by rintro rfl; exact h (by rw [hac])
    exact (nat_gap hbd).trans (PiLp.norm_apply_le (lattice a b - lattice c d) 1)
  · exact (nat_gap hac).trans (PiLp.norm_apply_le (lattice a b - lattice c d) 0)

theorem center_gap {K : ℕ} {p q : Grid K} (h : p ≠ q) : 1 ≤ ‖center p - center q‖ :=
  lattice_gap (fun he => h (pairNat_inj he))

theorem center_one {K : ℕ} (p : Grid K) : 1 ≤ ‖center p‖ := by
  have h : 1 ≤ (pairNat p).1 := by
    change 1 ≤ 2^p.1.val + p.2.1.val
    have := Nat.two_pow_pos p.1.val
    omega
  have hn : 1 ≤ |((pairNat p).1 : ℝ)| := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h
  exact hn.trans (PiLp.norm_apply_le (center p) 0)

theorem center_bound {K : ℕ} (p : Grid K) : ‖center p‖ ≤ 3 * size p := by
  have hu : (p.2.1.val : ℝ) < size p := by unfold size; exact_mod_cast p.2.1.isLt
  have hv : (p.2.2.val : ℝ) < size p := by unfold size; exact_mod_cast p.2.2.isLt
  have hs := size_one p
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  change √(‖((2^p.1.val+p.2.1.val : ℕ) : ℝ)‖^2 + ‖(p.2.2.val : ℝ)‖^2) ≤ _
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Real.norm_eq_abs,sq_abs]
    change (size p + (p.2.1.val : ℝ))^2 + (p.2.2.val : ℝ)^2 ≤ _
    have h1 := sq_le_sq' (show -(2*size p) ≤ size p + (p.2.1.val : ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) p.2.1.val])
      (show size p + (p.2.1.val : ℝ) ≤ 2*size p by linarith)
    have h2 := sq_le_sq' (show -size p ≤ (p.2.2.val : ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) p.2.2.val]) hv.le
    nlinarith [sq_nonneg (size p)]

theorem grid_sum {K : ℕ} (B : ℝ) : (∑ p : Grid K, B / size p ^ 2) = K * B := by
  rw [Fintype.sum_sigma]
  have h (s : Fin K) : (∑ x : Fin (2^s.val) × Fin (2^s.val),
      B / size (K := K) ⟨s,x⟩ ^ 2) = B := by
    rw [Fintype.sum_prod_type]
    simp [size,nsmul_eq_mul]
    field_simp
  simp_rw [h]
  simp

end X1OrthoWave

namespace X1OrthoWave

open OMA.S_arxiv_2306_14547 MeasureTheory Set Metric
open scoped BigOperators Topology ENNReal ContDiff RealInnerProductSpace

noncomputable def scale (z : V) := 2*Real.pi / Real.sqrt (energy z)
noncomputable def datum (z ξ : V) : ℂ := (scale z : ℂ) * (bump z ξ : ℂ)
noncomputable def cost {K : ℕ} (p : Grid K) : ℝ := energy (center p) / fourierDenom / size p ^ 2
noncomputable def factor := 4 * mass / fourierDenom

theorem center_ne {K : ℕ} (p : Grid K) : center p ≠ 0 := by
  intro h
  have := center_one p
  rw [h,norm_zero] at this
  linarith

theorem scaled_energy {z : V} (hz : z ≠ 0) : scale z ^ 2 * energy z = fourierDenom := by
  have h := energy_pos hz
  rw [scale,div_pow,Real.sq_sqrt h.le,fourierDenom]
  field_simp

theorem cost_nonneg {K : ℕ} (p : Grid K) : 0 ≤ cost p :=
  div_nonneg (div_nonneg (energy_pos (center_ne p)).le denom_pos.le) (sq_nonneg _)

theorem factor_pos : 0 < factor := div_pos (mul_pos (by norm_num) mass_pos) denom_pos

theorem cost_bound {K : ℕ} (p : Grid K) : cost p ≤ factor / size p := by
  have hd : 0 < size p := lt_of_lt_of_le zero_lt_one (size_one p)
  have h := energy_le (center p)
  have h' := center_bound p
  have hh : energy (center p) ≤ 4 * size p * mass := le_trans h
    (mul_le_mul_of_nonneg_right (by linarith [size_one p]) mass_pos.le)
  unfold cost factor
  calc
    _ ≤ (4 * size p * mass) / fourierDenom / size p ^ 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh denom_pos.le) (sq_nonneg _)
    _ = _ := by field_simp

theorem disjoint_bumps {K : ℕ} {p q : Grid K} (hp : p≠q) (ξ : V) :
    bump (center p) ξ = 0 ∨ bump (center q) ξ = 0 := by
  by_contra! h
  have h1 := bump_dist h.1
  have h2 := bump_dist h.2
  have h3 := dist_triangle (center p) ξ (center q)
  simp only [dist_eq_norm] at h3
  rw [norm_sub_rev (center p) ξ] at h3
  linarith [center_gap hp]

theorem regular_datum {K : ℕ} (p : Grid K) :
    ContDiff ℝ ∞ (datum (center p)) ∧ HasCompactSupport (datum (center p)) ∧
      0 ∉ tsupport (datum (center p)) := by
  refine ⟨contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (bump_diff _)),(bump_ccompact _).mul_left,?_⟩
  intro h
  have inc : Function.support (datum (center p)) ⊆ Function.support (bump (center p)) := by
    intro x hx h'
    exact hx (by simp [datum,show bump (center p) x = 0 from h'])
  have hh := bump_tsupport (closure_mono inc h)
  simp only [zero_sub,norm_neg] at hh
  linarith [center_one p]

theorem gram_datum {K : ℕ} (p q : Grid K) :
    (∫ ξ, (‖ξ‖ : ℂ) * (starRingEnd ℂ) (datum (center p) ξ) * datum (center q) ξ) =
      if p=q then (2 * (Real.pi : ℂ))^2 else 0 := by
  classical
  by_cases h : p=q
  · subst q
    rw [if_pos rfl]
    calc
      _ = ∫ ξ, ((scale (center p)^2 * (‖ξ‖ * bump (center p) ξ ^ 2) : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards with ξ
        simp [datum]
        ring
      _ = ((scale (center p)^2 * energy (center p) : ℝ) : ℂ) := by
        calc
          _ = ((∫ ξ : V, scale (center p)^2 * (‖ξ‖ * bump (center p) ξ ^ 2) : ℝ) : ℂ) :=
            integral_ofReal (𝕜 := ℂ) (f := fun ξ : V => scale (center p)^2 * (‖ξ‖ * bump (center p) ξ ^ 2))
          _ = _ := by rw [integral_const_mul]; rfl
      _ = _ := by rw [scaled_energy (center_ne p)]; simp [fourierDenom]
  · rw [if_neg h]
    convert integral_zero V ℂ using 1
    apply integral_congr_ae
    filter_upwards with ξ
    obtain h0 | h0 := disjoint_bumps h ξ <;> simp [datum,h0]

theorem norm_wave_datum (z x : V) (t : ℝ) :
    ‖wave (datum z) t x‖ = |scale z| * ‖wave (fun ξ => (bump z ξ : ℂ)) t x‖ := by
  have he : wave (datum z) t x = (scale z : ℂ) * wave (fun ξ => (bump z ξ : ℂ)) t x := by
    unfold wave
    rw [← mul_div_assoc,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    unfold datum
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem density_packet {K : ℕ} (p : Grid K) {t : ℝ} {x : V} (ht : |t| ≤ 1) (hx : ‖x‖ ≤ 1) :
    amplitude^2 / size p^2 ≤ cost p * ‖wave (datum (center p)) t x‖^2 := by
  have h := bump_wave ht hx (center p)
  rw [norm_wave_datum,mul_pow,sq_abs,← mul_assoc]
  have hscale : cost p * scale (center p)^2 = 1/size p^2 := by
    unfold cost
    have h' := scaled_energy (center_ne p)
    have hd := denom_pos.ne'
    have hs : size p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (size_one p))
    field_simp
    nlinarith
  rw [hscale,div_eq_inv_mul,one_div]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ amp_pos.le h 2) (by positivity)

end X1OrthoWave

namespace X1OrthoWave

open OMA.S_arxiv_2306_14547 MeasureTheory Set Metric
open scoped BigOperators Topology ENNReal ContDiff RealInnerProductSpace

noncomputable def ballMass : ℝ := (volume (ball (0 : V) 1)).toReal

theorem ballMass_pos : 0 < ballMass := by
  apply ENNReal.toReal_pos (measure_ball_pos volume (0 : V) (by norm_num : (0:ℝ)<1)).ne'
  exact (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
    ((isCompact_closedBall (0 : V) 1).measure_lt_top (μ := volume))).ne

noncomputable def boxFactor : ℝ := min 1 ballMass

theorem boxFactor_pos : 0 < boxFactor := lt_min zero_lt_one ballMass_pos

theorem boxFactor_cube : boxFactor^3 ≤ ballMass := by
  have h1 : boxFactor ≤ 1 := min_le_left _ _
  have h2 : boxFactor ≤ ballMass := min_le_right _ _
  have hs : boxFactor ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ boxFactor_pos.le h1 2
  calc
    boxFactor^3 = boxFactor^2 * boxFactor := by ring
    _ ≤ 1^2 * boxFactor := mul_le_mul_of_nonneg_right hs boxFactor_pos.le
    _ ≤ _ := by simpa using h2

theorem estimate_on_box {N : ℕ} (f : Fin N → V → ℂ) (c : Fin N → ℂ) {L Y : ℝ}
    (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ ball (0:V) 1,
      L ≤ ‖∑ i, c i * ((‖wave (f i) t x‖^2 : ℝ) : ℂ)‖)
    (hub : mixedNorm 6 6 f c ≤ ENNReal.ofReal Y) :
    boxFactor * L ≤ Y := by
  let density (t : ℝ) (x : V) := ‖∑ i, c i * ((‖wave (f i) t x‖^2 : ℝ) : ℂ)‖
  let μ : ℝ≥0∞ := volume (ball (0:V) 1)
  have hinner (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ENNReal.ofReal (L^3) * μ ≤ ∫⁻ x : V, ENNReal.ofReal (density t x ^ 3) := by
    calc
      _ = ∫⁻ _x in ball (0:V) 1, ENNReal.ofReal (L^3) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in ball (0:V) 1, ENNReal.ofReal (density t x ^ 3) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hL (h t ht x hx) 3)
      _ ≤ _ := by simpa using (lintegral_mono_set (μ := volume) (f := fun x : V => ENNReal.ofReal (density t x ^ 3)) (subset_univ (ball (0:V) 1)))
  have hboth : ENNReal.ofReal (L^3) * μ ≤ ∫⁻ t : ℝ, ∫⁻ x : V, ENNReal.ofReal (density t x ^ 3) := by
    calc
      _ = ∫⁻ _t in Icc (0:ℝ) 1, ENNReal.ofReal (L^3) * μ := by rw [setLIntegral_const,Real.volume_Icc]; norm_num
      _ ≤ ∫⁻ t in Icc (0:ℝ) 1, ∫⁻ x : V, ENNReal.ofReal (density t x ^ 3) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hinner t ht
      _ ≤ _ := by simpa using (lintegral_mono_set (μ := volume) (f := fun t : ℝ => ∫⁻ x : V, ENNReal.ofReal (density t x ^ 3)) (subset_univ (Icc (0:ℝ) 1)))
  have hnorm : mixedNorm 6 6 f c = (∫⁻ t : ℝ, ∫⁻ x : V, ENNReal.ofReal (density t x ^ 3)) ^ (1/3 : ℝ) := by
    norm_num [mixedNorm,density]
  have hcube : (mixedNorm 6 6 f c)^3 = ∫⁻ t : ℝ, ∫⁻ x : V, ENNReal.ofReal (density t x ^ 3) := by
    rw [hnorm,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have hr : ENNReal.ofReal (L^3) * μ ≤ (ENNReal.ofReal Y)^3 :=
    hboth.trans (hcube ▸ pow_le_pow_left' hub 3)
  have hreal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hr
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_pow,ENNReal.toReal_ofReal hY] at hreal
  have hp : (boxFactor * L)^3 ≤ Y^3 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right boxFactor_cube (pow_nonneg hL 3)).trans (by simpa [ballMass,μ,mul_comm] using hreal)
  exact (pow_le_pow_iff_left₀ (mul_nonneg boxFactor_pos.le hL) hY (by decide : 3 ≠ 0)).mp hp

end X1OrthoWave

namespace X1OrthoWave

open OMA.S_arxiv_2306_14547 MeasureTheory Set Metric
open scoped BigOperators Topology ENNReal ContDiff RealInnerProductSpace

abbrev countPackets (K : ℕ) := Fintype.card (Grid K)
noncomputable def packetIndex (K : ℕ) : Fin (countPackets K) ≃ Grid K := (Fintype.equivFin (Grid K)).symm
noncomputable def packetFamily (K : ℕ) (i : Fin (countPackets K)) := datum (center (packetIndex K i))
noncomputable def packetCoeff (K : ℕ) (i : Fin (countPackets K)) : ℂ := (cost (packetIndex K i) : ℂ)

theorem packet_orthonormal (K : ℕ) : DataAt ∞ (1/2) (packetFamily K) := by
  constructor
  · intro i
    exact regular_datum _
  · intro i j
    simpa [packetFamily,show (2:ℝ)*(1/2)=1 by norm_num] using gram_datum (packetIndex K i) (packetIndex K j)

theorem packet_density (K : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : V} (hx : x ∈ ball (0:V) 1) :
    K * amplitude^2 ≤ ‖∑ i, packetCoeff K i * ((‖wave (packetFamily K i) t x‖^2 : ℝ) : ℂ)‖ := by
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hx' : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa [mem_ball] using hx).le
  let w (p : Grid K) := cost p * ‖wave (datum (center p)) t x‖^2
  have hw (p : Grid K) : 0 ≤ w p := mul_nonneg (cost_nonneg p) (sq_nonneg _)
  have hcast : (∑ i, packetCoeff K i * ((‖wave (packetFamily K i) t x‖^2 : ℝ) : ℂ)) =
      ((∑ i, w (packetIndex K i) : ℝ) : ℂ) := by
    simp [w,packetCoeff,packetFamily]
  rw [hcast,(packetIndex K).sum_comp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun i _ => hw i)),← grid_sum (K := K)]
  exact Finset.sum_le_sum (fun p _ => density_packet p ht' hx')

theorem packet_coeff_squares (K : ℕ) :
    (∑ i, ‖packetCoeff K i‖^2) ≤ K * factor^2 := by
  have hn (i : Fin (countPackets K)) : ‖packetCoeff K i‖ = cost (packetIndex K i) := by
    simp [packetCoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cost_nonneg _)]
  simp_rw [hn]
  rw [(packetIndex K).sum_comp (fun p => cost p ^ 2),← grid_sum (K := K)]
  apply Finset.sum_le_sum
  intro p _
  rw [← div_pow]
  exact pow_le_pow_left₀ (cost_nonneg p) (cost_bound p) 2

theorem smooth_counterexample : ¬ EstimateAt ∞ := by
  intro hall
  obtain ⟨C,hC,h⟩ := hall 2 (by norm_num) 6 6 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by left; norm_num)
  have hden : 0 < boxFactor * amplitude^2 := mul_pos boxFactor_pos (pow_pos amp_pos 2)
  obtain ⟨m,hm⟩ := exists_nat_gt (C * factor / (boxFactor * amplitude^2))
  have hlarge : C * factor < (m : ℝ) * (boxFactor * amplitude^2) := (div_lt_iff₀ hden).mp hm
  have hmpos : 0 < (m : ℝ) := lt_trans (div_pos (mul_pos hC factor_pos) hden) hm
  let K := m^2
  have hk : (K : ℝ) = (m : ℝ)^2 := by simp [K]
  have hdata : DataAt ∞ ((2:ℝ)/2 - 2/6 - 1/6) (packetFamily K) := by
    convert packet_orthonormal K using 1
    norm_num
  have hub := h (countPackets K) (packetFamily K) hdata (packetCoeff K)
  have hbound : (∑ i, ‖packetCoeff K i‖ ^ (2 : ℝ)) ^ (1 / (2:ℝ)) ≤ (m:ℝ)*factor := by
    rw [← Real.sqrt_eq_rpow]
    simp only [Real.rpow_ofNat]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg hmpos.le factor_pos.le,?_⟩
    simpa [hk,mul_pow] using packet_coeff_squares K
  have hup : mixedNorm 6 6 (packetFamily K) (packetCoeff K) ≤ ENNReal.ofReal (C * ((m:ℝ)*factor)) :=
    hub.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound hC.le))
  have hlow := estimate_on_box (packetFamily K) (packetCoeff K)
    (L := K*amplitude^2) (by positivity) (mul_nonneg hC.le (mul_nonneg hmpos.le factor_pos.le))
    (fun t ht x hx => packet_density K ht hx) hup
  rw [hk] at hlow
  have hstrict := mul_lt_mul_of_pos_left hlarge hmpos
  nlinarith

end X1OrthoWave

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14547.main := by
  exact X1OrthoWave.analytic_endpoint
