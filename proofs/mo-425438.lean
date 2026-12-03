import OMAStatements.S_mo_425438

namespace OMA.P_mo_425438

open OMA.S_mo_425438
open Set Filter Complex
open scoped Topology ComplexConjugate

private theorem logarithm_ratio : Irrational (Real.log 3 / Real.log 2) := by
  rw [Irrational]
  rintro ⟨q, hq⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq0 : 0 < q := by exact_mod_cast (hq.symm ▸ div_pos h3 h2 : (0 : ℝ) < (q : ℝ))
  have hnum : 0 < q.num := Rat.num_pos.mpr hq0
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hl : (q.den : ℝ) * Real.log 3 = (q.num.toNat : ℝ) * Real.log 2 := by
    have hA := (div_eq_iff h2.ne').mp hq.symm
    rw [Rat.cast_def] at hA
    have H := congrArg (fun x : ℝ => x * (q.den : ℝ)) hA
    field_simp [hd.ne'] at H
    have hnum' : (q.num.toNat : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [hnum']
    linarith only [H]
  have hpow : (3 : ℕ) ^ q.den = 2 ^ q.num.toNat := by
    exact_mod_cast (Real.strictMonoOn_log.injOn (by positivity : (0 : ℝ) < 3 ^ q.den)
      (by positivity : (0 : ℝ) < 2 ^ q.num.toNat)
      (by simpa only [Real.log_pow] using hl))
  have hodd : Odd ((3 : ℕ) ^ q.den) := (by decide : Odd (3 : ℕ)).pow
  have heven : Even ((2 : ℕ) ^ q.num.toNat) :=
    (by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)
  exact (Nat.not_even_iff_odd.mpr hodd) (hpow.symm ▸ heven)

private theorem dense_powers {x : ℝ} (hx : Irrational (x / (2 * Real.pi))) :
    DenseRange (fun n : ℕ => Circle.exp x ^ n) := by
  let e := AddCircle.homeomorphCircle
    (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  have h := AddCircle.denseRange_zsmul_coe_iff.mpr hx
  have hd := e.surjective.denseRange.comp h e.continuous
  apply denseRange_zpow_iff_pow.mp
  convert hd using 1
  funext n
  rw [Function.comp_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul,
    AddCircle.toCircle_apply_mk, div_self (by positivity : (2 : ℝ) * Real.pi ≠ 0), one_mul]

private theorem exp_nat_mul (x : ℝ) (n : ℕ) :
    Circle.exp ((n : ℝ) * x) = Circle.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, Circle.exp_add, ih, pow_succ]

private theorem phase_four (t : ℝ) : phase 4 t = phase 2 t ^ 2 := by
  have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    convert Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) using 1
    norm_num
  unfold phase
  rw [h4, mul_add, Circle.exp_add, pow_two]

private noncomputable def polynomial (a b c : ℝ) (z w : Circle) : ℂ :=
  1 - (a : ℂ) * (z : ℂ) + (b : ℂ) * (w : ℂ) - (c : ℂ) * (z : ℂ) ^ 2

private theorem orbit_polynomial (s β t : ℝ) :
    orbit s β t = polynomial (β ^ s) ((3 : ℝ)⁻¹ ^ s) ((4 : ℝ)⁻¹ ^ s) (phase 2 t) (phase 3 t) := by
  simp only [orbit, polynomial, phase_four, Circle.coe_pow]

/-- Holding the phase at 2 fixed leaves an irrational rotation of the phase at 3. -/
private theorem polynomial_mem_late (s β : ℝ) (z w : Circle) :
    polynomial (β ^ s) ((3 : ℝ)⁻¹ ^ s) ((4 : ℝ)⁻¹ ^ s) z w ∈ lateOrbit s β := by
  let P := 2 * Real.pi / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP : 0 < P := by dsimp [P]; positivity
  have hd : DenseRange (fun n : ℕ => Circle.exp (-P * Real.log 3) ^ n) := by
    apply dense_powers
    convert logarithm_ratio.neg using 1
    dsimp [P]
    field_simp [hl.ne', Real.pi_ne_zero]
  apply mem_iInter.mpr
  intro T
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
  let t₀ := -θ / Real.log 2
  obtain ⟨N, hN⟩ := exists_nat_gt ((T - t₀) / P)
  let base := t₀ + P * N
  have hBase : T < base := by
    have H := (div_lt_iff₀ hP).mp hN
    dsimp [base]
    nlinarith
  let g : ℕ → Circle := fun n => phase 3 base * Circle.exp (-P * Real.log 3) ^ n
  have hg : DenseRange g := (Homeomorph.mulLeft (phase 3 base)).surjective.denseRange.comp hd
    (Homeomorph.mulLeft (phase 3 base)).continuous
  have hG (n : ℕ) : phase 3 (base + P * n) = g n := by
    change Circle.exp (-(base + P * ↑n) * Real.log 3) =
      Circle.exp (-base * Real.log 3) * Circle.exp (-P * Real.log 3) ^ n
    rw [← exp_nat_mul, ← Circle.exp_add]
    congr 1
    ring
  have hZ (n : ℕ) : phase 2 (base + P * n) = z := by
    rw [← hθ, phase]
    refine Circle.exp_eq_exp.mpr ⟨-(N : ℤ) - (n : ℤ), ?_⟩
    dsimp [base, t₀, P]
    push_cast
    field_simp [hl.ne']
    ring
  let Q : Circle → ℂ := polynomial (β ^ s) ((3 : ℝ)⁻¹ ^ s) ((4 : ℝ)⁻¹ ^ s) z
  let K := closure (orbit s β '' Ici T)
  have hQ : Continuous Q := by unfold Q polynomial; fun_prop
  have hClosed : IsClosed (Q ⁻¹' K) := isClosed_closure.preimage hQ
  change w ∈ Q ⁻¹' K
  apply closure_minimal ?_ hClosed (hg w)
  rintro _ ⟨n, rfl⟩
  apply subset_closure
  refine ⟨base + P * n, ?_, ?_⟩
  · exact hBase.le.trans (le_add_of_nonneg_right (by positivity))
  · rw [orbit_polynomial, hZ, hG]

private theorem conj_mul_circle (z : Circle) :
    (z : ℂ) * conj (z : ℂ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

private theorem rotated_polynomial (a b c : ℝ) (z w : Circle) :
    (polynomial a b c z w - (1 - (c : ℂ))) * conj (z : ℂ) =
      (c : ℂ) * (conj (z : ℂ) - (z : ℂ)) - (a : ℂ) + (b : ℂ) * ((w : ℂ) * conj (z : ℂ)) := by
  have h := conj_mul_circle z
  unfold polynomial
  linear_combination (- (a : ℂ) - (c : ℂ) * (z : ℂ)) * h

private theorem polynomial_separation (a b c : ℝ) (hb : 0 ≤ b) (z w : Circle) :
    a - b ≤ ‖polynomial a b c z w - (1 - (c : ℂ))‖ := by
  let u := (w : ℂ) * conj (z : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, Circle.norm_coe]
  have hre : u.re ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm u).trans_eq hu)
  let v := (polynomial a b c z w - (1 - (c : ℂ))) * conj (z : ℂ)
  have hv : ‖v‖ = ‖polynomial a b c z w - (1 - (c : ℂ))‖ := by
    simp [v, Circle.norm_coe]
  have hvr : v.re = -a + b * u.re := by
    dsimp only [v, u]
    rw [rotated_polynomial]
    simp [Complex.mul_re, Complex.sub_re, Complex.conj_re]
  have hneg : a - b ≤ -v.re := by
    rw [hvr]
    nlinarith only [mul_le_mul_of_nonneg_left hre hb]
  exact hneg.trans ((neg_le_abs _).trans ((Complex.abs_re_le_norm v).trans_eq hv))

private theorem radial_curve (a b c : ℝ) (z : Circle) (w : Circle) (hw : (w : ℂ) = -(z : ℂ)) :
    polynomial a b c z w =
      1 + (c : ℂ) - (↑(a + b + 2 * c * (z : ℂ).re) : ℂ) * (z : ℂ) := by
  have hconj := conj_mul_circle z
  have hsum : (z : ℂ) + conj (z : ℂ) = (2 : ℂ) * ↑(z : ℂ).re := by
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
  have hsq : (z : ℂ) ^ 2 + 1 = (2 : ℂ) * ↑(z : ℂ).re * (z : ℂ) := by
    linear_combination (z : ℂ) * hsum - hconj
  unfold polynomial
  rw [hw]
  push_cast
  linear_combination -(c : ℂ) * hsq

private theorem norm_separation_all {s β : ℝ} {w : ℂ} (hw : w ∈ lateOrbit s β) :
    (β ^ s) - ((3 : ℝ)⁻¹ ^ s) ≤ ‖w - (1 - (↑((4 : ℝ)⁻¹ ^ s) : ℂ))‖ := by
  have h0 : w ∈ closure (orbit s β '' Ici (0 : ℝ)) := mem_iInter.mp hw 0
  apply closure_minimal ?_ (isClosed_le continuous_const (continuous_id.sub continuous_const).norm) h0
  rintro _ ⟨t, _, rfl⟩
  rw [mem_ofPred_eq, orbit_polynomial]
  exact polynomial_separation _ _ _ (by positivity) _ _

/-- The polynomial curve obtained by choosing the second free phase to be the
negative of the first is a radial graph about the point one plus c. -/
private theorem bounded_hole {s β : ℝ} (hs : 0 < s) (hβ : (3 : ℝ)⁻¹ < β) :
    HasHole (lateOrbit s β) := by
  let a := β ^ s
  let b := (3 : ℝ)⁻¹ ^ s
  let c := (4 : ℝ)⁻¹ ^ s
  let L := a + b
  let center : ℂ := 1 + (c : ℂ)
  let target : ℂ := ((1 - c : ℝ) : ℂ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hab : b < a := Real.rpow_lt_rpow (by norm_num) hβ hs
  have hbc : c < b := Real.rpow_lt_rpow (by norm_num) (by norm_num) hs
  have hL : 2 * c < L := by dsimp [L]; linarith
  have havoid : Disjoint (Metric.ball target (a - b)) (lateOrbit s β) := by
    rw [Set.disjoint_left]
    intro w hw hmem
    have H := norm_separation_all hmem
    have hv : ‖w - target‖ < a - b := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    push_cast [target] at hv
    exact (not_lt_of_ge H) hv
  refine ⟨1 - c, a - b, sub_pos.mpr hab, havoid, ?_⟩
  let ε := (L - 2 * c) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let f : ℂ → ℝ := fun w => ‖w - center‖ - L +
    2 * c * (w - center).re / max ‖w - center‖ ε
  have hf : Continuous f := by
    refine ((continuous_id.sub continuous_const).norm.sub continuous_const).add ?_
    apply (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const))).div
    · exact (continuous_id.sub continuous_const).norm.max continuous_const
    · intro w
      exact (hε.trans_le (le_max_right _ _)).ne'
  have hquot (w : ℂ) :
      -2 * c ≤ 2 * c * (w - center).re / max ‖w - center‖ ε ∧
      2 * c * (w - center).re / max ‖w - center‖ ε ≤ 2 * c := by
    let v := w - center
    let r := max ‖v‖ ε
    have hr : 0 < r := hε.trans_le (le_max_right _ _)
    have hv : |v.re| ≤ r := (Complex.abs_re_le_norm v).trans (le_max_left _ _)
    refine ⟨(le_div_iff₀ hr).mpr ?_, (div_le_iff₀ hr).mpr ?_⟩
    · have H := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 (show 0 ≤ 2 * c by positivity)
      change -2 * c * r ≤ 2 * c * v.re
      linarith only [H]
    · exact mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (by positivity)
  have hzero (w : ℂ) (hw : f w = 0) : w ∈ lateOrbit s β := by
    let v := w - center
    let r := ‖v‖
    have hr : ε < r := by
      by_contra! hr
      have H := (hquot w).2
      change r - L + _ = 0 at hw
      dsimp [ε] at hr
      linarith only [hw, hr, hL, H]
    have hrp : 0 < r := hε.trans hr
    have hnorm : ‖-(v / (r : ℂ))‖ = 1 := by
      simp only [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hrp.le]
      exact div_self hrp.ne'
    let z : Circle := ⟨-(v / (r : ℂ)), by
      change dist (-(v / (r : ℂ))) 0 = 1
      simpa only [dist_zero_right] using hnorm⟩
    have hzr : (z : ℂ).re = -v.re / r := by
      change (-(v / (r : ℂ))).re = _
      rw [Complex.neg_re, Complex.div_ofReal_re, neg_div]
    have hR : r = L + 2 * c * (z : ℂ).re := by
      change r - L + 2 * c * v.re / max r ε = 0 at hw
      rw [max_eq_left hr.le] at hw
      rw [hzr]
      rw [show 2 * c * (-v.re / r) = -(2 * c * v.re / r) by ring]
      linarith only [hw]
    have hPoly := polynomial_mem_late s β z (-z)
    change polynomial a b c z (-z) ∈ _ at hPoly
    have hradius : a + b + 2 * c * (z : ℂ).re = r := hR.symm
    rw [radial_curve a b c z (-z) (by simp), hradius] at hPoly
    convert hPoly using 1
    change w = center - (r : ℂ) * -(v / (r : ℂ))
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
    dsimp only [v]
    field_simp [hrc]
    ring
  have htarget : f target < 0 := by
    have hv : target - center = ((-(2 * c) : ℝ) : ℂ) := by
      dsimp only [target, center]
      push_cast
      ring
    have hn : ‖target - center‖ = 2 * c := by
      rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hnonpos : 2 * c * (target - center).re /
        max ‖target - center‖ ε ≤ 0 := by
      rw [hv, Complex.ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith)) ((le_of_lt hε).trans (le_max_right _ _))
    change ‖target - center‖ - L + _ < 0
    exact (add_lt_add_of_lt_of_le (by linarith only [hn, hL]) hnonpos).trans_eq (add_zero _)
  have htcomp : target ∈ (lateOrbit s β)ᶜ := by
    exact Set.disjoint_left.mp havoid (Metric.mem_ball_self (sub_pos.mpr hab))
  have hneg (w : ℂ) (hw : w ∈ connectedComponentIn (lateOrbit s β)ᶜ target) :
      f w < 0 := by
    by_contra! h
    have H : (f '' connectedComponentIn (lateOrbit s β)ᶜ target).OrdConnected :=
      isPreconnected_iff_ordConnected.mp
        (isPreconnected_connectedComponentIn.image f hf.continuousOn)
    have h1 : f target ∈ f '' connectedComponentIn (lateOrbit s β)ᶜ target :=
      mem_image_of_mem f (mem_connectedComponentIn htcomp)
    have h2 : f w ∈ f '' connectedComponentIn (lateOrbit s β)ᶜ target :=
      mem_image_of_mem f hw
    obtain ⟨u, hu, hfu⟩ := H.out h1 h2 (show (0 : ℝ) ∈ Icc (f target) (f w) from ⟨htarget.le, h⟩)
    exact connectedComponentIn_subset _ _ hu (hzero u hfu)
  refine Metric.isBounded_ball.subset (t := Metric.ball center (L + 2 * c)) ?_
  intro w hw
  have H := hneg w hw
  have H' := (hquot w).1
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖w - center‖ - L + 2 * c * (w - center).re / max ‖w - center‖ ε < 0 at H
  linarith only [H, H']

end OMA.P_mo_425438

theorem OMA.solution : type_of% @OMA.S_mo_425438.main := by
  intro β hβ
  apply OMA.P_mo_425438.bounded_hole (by norm_num)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
  rcases hβ with rfl | rfl <;> norm_num
