import OMAStatements.S_mo_247840

/-!
# Proof of the two-path wave-integral sweep estimate

Source: Tom Steiglitz, https://mathoverflow.net/questions/247840 (CC BY-SA 4.0).
Credit: @thomasharvey94.
-/
open MeasureTheory Set Filter OMA.S_mo_247840
open scoped Topology BigOperators
noncomputable section
namespace WaveProof
theorem delay_bound {d₁ d₂ : ℝ} (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (a b x y : ℝ) :
    |delay d₁ d₂ a b x y| ≤ separation d₁ d₂ a b := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x,y,Real.sqrt d₁]
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x-a,y-b,Real.sqrt d₂]
  have nv : ‖v‖ = path d₁ x y := by
    simp [EuclideanSpace.norm_eq, v, Fin.sum_univ_succ, path, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h₁]
    congr 1; ring
  have nw : ‖w‖ = path d₂ (x-a) (y-b) := by
    simp [EuclideanSpace.norm_eq, w, Fin.sum_univ_succ, path, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h₂]
    congr 1; ring
  have nd : ‖v-w‖ = separation d₁ d₂ a b := by
    simp [EuclideanSpace.norm_eq, v, w, Fin.sum_univ_succ, separation, Real.norm_eq_abs, sq_abs]
    congr 1; ring
  simpa only [delay, ← nv, ← nw, ← nd] using abs_norm_sub_norm_le v w

theorem amp_pos {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) (a b x y : ℝ) :
    0 < amplitude d₁ d₂ a b x y := by unfold amplitude attenuation; positivity

theorem atten_sq {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    (attenuation d x y)^2 ≤ envelope d * (1+x^2)⁻¹ := by
  let Q := d+x^2+y^2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hu : min d 1 ≤ d := min_le_left _ _
  have hv : min d 1 ≤ 1 := min_le_right _ _
  have hm : 0 < min d 1 := lt_min hd zero_lt_one
  have qlow : min d 1 * (1+x^2) ≤ Q := by
    have := mul_le_mul_of_nonneg_right hv (sq_nonneg x)
    dsimp [Q]; nlinarith [sq_nonneg y]
  have root : Real.sqrt d ≤ Real.sqrt Q := Real.sqrt_le_sqrt (by dsimp [Q]; nlinarith [sq_nonneg x,sq_nonneg y])
  have den : (min d 1 * Real.sqrt d)*(1+x^2) ≤ Q * Real.sqrt Q := by
    calc _ = (min d 1 * (1+x^2))*Real.sqrt d := by ring
         _ ≤ _ := mul_le_mul qlow root (Real.sqrt_nonneg _) hQ.le
  have e : (attenuation d x y)^2 = (Q*Real.sqrt Q)⁻¹ := by
    change (Q^(-(3:ℝ)/4))^2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le, Nat.cast_ofNat, show (-(3:ℝ)/4)*(2:ℝ) = -(1+1/2) by norm_num,
      Real.rpow_neg hQ.le, Real.rpow_add hQ, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [e, envelope, ← mul_inv]
  exact inv_anti₀ (by positivity) den

theorem amp_le {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) (a b x y : ℝ) :
    amplitude d₁ d₂ a b x y ≤ majorant d₁ d₂ a x := by
  unfold amplitude majorant
  nlinarith [atten_sq h₁ x y, atten_sq h₂ (x-a) (y-b),
    sq_nonneg (attenuation d₁ x y-attenuation d₂ (x-a) (y-b))]

theorem majorant_int (d₁ d₂ a : ℝ) : Integrable (majorant d₁ d₂ a) ∧
    (∫ x, majorant d₁ d₂ a x) = Real.pi*(envelope d₁+envelope d₂)/2 := by
  let g := fun x : ℝ => (1+x^2)⁻¹
  have ig : Integrable g := integrable_inv_one_add_sq
  have ish : Integrable (fun x => g (x-a)) := (measurePreserving_sub_right volume a).integrable_comp_emb
    (Homeomorph.addRight (-a)).measurableEmbedding |>.mpr ig
  refine ⟨((ig.const_mul _).add (ish.const_mul _)).div_const _, ?_⟩
  have hg : (∫ x : ℝ, g x) = Real.pi := integral_univ_inv_one_add_sq
  unfold majorant
  rw [integral_div, integral_add (ig.const_mul _) (ish.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub_right_eq_self g a, hg]
  ring

def polyPhase (n : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), ((u:ℂ)*Complex.I)^j/(j.factorial:ℂ)

theorem phase_taylor (n : ℕ) (u : ℝ) :
    ‖Complex.exp ((u:ℂ)*Complex.I) - polyPhase n u‖ ≤ |u|^(n+1)/((n+1).factorial:ℝ) := by
  let z := (u:ℂ)*Complex.I
  let F := fun t : ℝ => Complex.exp (z*(t:ℂ))
  have hc (j : ℕ) : ContDiff ℝ j F := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hd (t : ℝ) : HasDerivAt F (z * F t) t := by
    have h := (((Complex.hasDerivAt_exp (z*(t:ℂ))).comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).const_mul z))).comp_ofReal
    simpa [F, mul_comm] using h
  have it (j : ℕ) : iteratedDeriv j F = fun t => z^j*F t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      simpa only [pow_succ, mul_assoc] using ((hd t).const_mul (z^j)).deriv
  let S := Set.uIcc (0:ℝ) 1
  have iw (j : ℕ) (t : ℝ) (ht : t∈S) : iteratedDerivWithin j F S t = z^j*F t := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num : (0:ℝ) ≠ 1))
      (hc j).contDiffAt ht, it]
  have h0 : (0:ℝ) ∈ S := Set.left_mem_uIcc
  have tp (j : ℕ) : taylorWithinEval F j S 0 1 = polyPhase j u := by
    induction j with
    | zero => simp [F, polyPhase]
    | succ j ih =>
      rw [taylorWithinEval_succ, ih, iw _ 0 h0]
      simp only [polyPhase, Finset.sum_range_succ (n := j+1), F, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, mul_one, sub_zero, one_pow, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, z]
      ring
  have normF (t : ℝ) : ‖F t‖ = 1 := by simp [F, z, Complex.norm_exp]
  have nz : ‖z‖ = |u| := by simp [z, Real.norm_eq_abs]
  have rem := taylor_integral_remainder (f := F) (x₀ := 0) (x := 1) (n := n) (hc (n+1)).contDiffOn
  change F 1 - taylorWithinEval F n S 0 1 = _ at rem
  rw [tp] at rem
  have fone : F 1 = Complex.exp ((u:ℂ)*Complex.I) := by simp [F,z]
  rw [← fone]
  rw [rem]
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans
  have eq : (∫ t in (0:ℝ)..1, ‖((1-t)^n/(n.factorial:ℝ)) • iteratedDerivWithin (n+1) F S t‖) =
      ∫ t in (0:ℝ)..1, (1-t)^n * (|u|^(n+1)/(n.factorial:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    have ht' : t ≤ 1 := (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ ht).2
    rw [iw _ _ ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_pow, nz, normF]
    ring
  rw [eq, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n) 1, integral_pow]
  simp [Nat.factorial_succ, div_eq_mul_inv]
  ring_nf
  exact le_rfl

theorem strip_major (g : Geometry) (B : ℝ) (hB : 0 ≤ B) :
    Integrable (fun z : ℝ × ℝ => majorant g.d₁ g.d₂ g.x₀ z.2) (stripMeasure B) ∧
      (∫ z : ℝ × ℝ, majorant g.d₁ g.d₂ g.x₀ z.2 ∂stripMeasure B) = g.M B := by
  let T := Set.Icc (-B) B
  let G := majorant g.d₁ g.d₂ g.x₀
  obtain ⟨hi, he⟩ := majorant_int g.d₁ g.d₂ g.x₀
  have i1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) T :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hi' := i1.mul_prod hi
  constructor
  · simpa [stripMeasure, T] using hi'
  · have eq := integral_prod_mul (μ := volume.restrict T) (ν := volume) (fun _ : ℝ => (1:ℝ)) G
    simp only [one_mul, integral_const, smul_eq_mul, mul_one] at eq
    change (∫ z, G z.2 ∂(volume.restrict T).prod volume) = _
    rw [eq]
    have hm : (volume.restrict T).real Set.univ = B-(-B) := by
      simp only [Measure.real, Measure.restrict_apply_univ, T, Real.volume_Icc,
        ENNReal.toReal_ofReal (show 0 ≤ B-(-B) by linarith)]
    rw [hm]
    simp only [G, he, Geometry.M, massBound]
    ring

theorem common (g : Geometry) (hg : g.positive) (B : ℝ) (hB : 0 ≤ B) (q : ℝ → ℂ)
    (cq : Continuous q) (C : ℝ) (_hC : 0 ≤ C) (bound : ∀ t : ℝ, |t| ≤ g.D → ‖q t‖ ≤ C) :
    Integrable (lifted g q) (stripMeasure B) ∧ ‖weighted g B q‖ ≤ g.M B*C := by
  have camp : Continuous (fun z : ℝ × ℝ => g.amp z.2 z.1) := by
    unfold Geometry.amp amplitude attenuation
    apply Continuous.mul <;> apply Continuous.rpow_const (by fun_prop) <;> intro z <;> left
    · positivity [hg.1]
    · positivity [hg.2]
  have cdt : Continuous (fun z : ℝ × ℝ => g.dt z.2 z.1) := by
    unfold Geometry.dt delay path
    fun_prop
  obtain ⟨im, hm⟩ := strip_major g B hB
  have ic := im.mul_const C
  have nn (z : ℝ × ℝ) : 0 ≤ g.amp z.2 z.1 := (amp_pos hg.1 hg.2 _ _ _ _).le
  have dom (z : ℝ × ℝ) : ‖lifted g q z‖ ≤ majorant g.d₁ g.d₂ g.x₀ z.2 * C := by
    rw [lifted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nn z)]
    exact mul_le_mul (amp_le hg.1 hg.2 _ _ _ _) (bound _ (delay_bound hg.1.le hg.2.le _ _ _ _))
      (norm_nonneg _) ((nn z).trans (amp_le hg.1 hg.2 _ _ _ _))
  have ii : Integrable (lifted g q) (stripMeasure B) :=
    ic.mono' ((Complex.continuous_ofReal.comp camp).mul (cq.comp cdt)).aestronglyMeasurable
      (Eventually.of_forall dom)
  refine ⟨ii, (norm_integral_le_integral_norm _).trans ((integral_mono ii.norm ic dom).trans_eq ?_)⟩
  rw [integral_mul_const, hm]

theorem osc_cont (k : ℝ) : Continuous (oscill k) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

theorem osc_norm (k t : ℝ) : ‖oscill k t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem original (g : Geometry) (hg : g.positive) (B : ℝ) (hB : 0 ≤ B) (k : ℝ) :
    Integrable (lifted g (oscill k)) (stripMeasure B) ∧
    response g B k = ∫ y in Set.Icc (-B) B, ∫ x : ℝ, (g.amp x y : ℂ)*oscill k (g.dt x y) := by
  have ii := (common g hg B hB (oscill k) (osc_cont k) 1 zero_le_one
    (fun t _ => (osc_norm _ _).le)).1
  exact ⟨ii, integral_prod _ ii⟩

theorem sweep (g : Geometry) (hg : g.positive) (B : ℝ) (hB : 0 ≤ B) (k₀ k : ℝ) (n : ℕ) :
    ‖response g B k - approximation g B k₀ k n‖ ≤
      g.M B*((g.D*|k-k₀|)^(n+1)/((n+1).factorial:ℝ)) := by
  let δ := k-k₀
  let P := fun j (t : ℝ) => oscill k₀ t * (((t:ℂ)*Complex.I)^j/(j.factorial:ℂ))
  let S := fun t : ℝ => ∑ j ∈ Finset.range (n+1), (δ:ℂ)^j*P j t
  let E := fun t : ℝ => oscill k t - S t
  have cp (j : ℕ) : Continuous (P j) := (osc_cont k₀).mul
    (((Complex.continuous_ofReal.mul continuous_const).pow j).div_const _)
  have cs : Continuous S := continuous_finsetSum _ (fun j _ => continuous_const.mul (cp j))
  have hD : 0 ≤ g.D := Real.sqrt_nonneg _
  have pnorm (j : ℕ) (t : ℝ) : ‖P j t‖ = |t|^j/(j.factorial:ℝ) := by
    simp [P, norm_mul, osc_norm, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have ip (j : ℕ) : Integrable (lifted g (P j)) (stripMeasure B) := by
    apply (common g hg B hB _ (cp j) (g.D^j/(j.factorial:ℝ)) (by positivity) ?_).1
    intro t ht
    rw [pnorm]
    gcongr
  have phase (t : ℝ) : oscill k t = oscill k₀ t * oscill δ t := by
    unfold oscill
    rw [← Complex.exp_add]
    congr 1
    dsimp [δ]
    push_cast
    ring
  have scale (t : ℝ) : S t = oscill k₀ t * polyPhase n (δ*t) := by
    unfold S polyPhase
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [P]
    push_cast
    rw [mul_assoc (δ:ℂ), mul_pow]
    ring
  have point (t : ℝ) (ht : |t| ≤ g.D) : ‖E t‖ ≤ (g.D*|δ|)^(n+1)/((n+1).factorial:ℝ) := by
    unfold E
    rw [phase t, scale t, ← mul_sub, norm_mul, osc_norm, one_mul]
    apply (phase_taylor n (δ*t)).trans
    rw [abs_mul, mul_comm |δ|]
    gcongr
  have hb := (common g hg B hB E ((osc_cont k).sub cs)
    ((g.D*|δ|)^(n+1)/((n+1).factorial:ℝ)) (by positivity) point).2
  have il := (original g hg B hB k).1
  have equality : lifted g S = fun z => ∑ j ∈ Finset.range (n+1), (δ:ℂ)^j*lifted g (P j) z := by
    funext z
    unfold lifted S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have iiS : Integrable (lifted g S) (stripMeasure B) := by
    rw [equality]
    exact integrable_finsetSum _ (fun j _ => (ip j).const_mul _)
  have eq : weighted g B E = response g B k - approximation g B k₀ k n := by
    have diff : lifted g E = fun z => lifted g (oscill k) z - lifted g S z := by
      funext z
      exact mul_sub _ _ _
    rw [weighted, diff, integral_sub il iiS, equality, integral_finsetSum _ (fun j _ => (ip j).const_mul _)]
    simp only [integral_const_mul]
    rfl
  simpa only [eq] using hb

end WaveProof

open WaveProof in
theorem OMA.solution : type_of% @OMA.S_mo_247840.main := by
  intro g hg B hB
  obtain ⟨hi, he⟩ := strip_major g B hB
  refine ⟨fun x y => ⟨amp_pos hg.1 hg.2 _ _ _ _, amp_le hg.1 hg.2 _ _ _ _,
    delay_bound hg.1.le hg.2.le _ _ _ _⟩, hi, he, ?_,
    fun wavelength _ => original g hg B hB (2*Real.pi/wavelength), sweep g hg B hB⟩
  intro hpos
  have h₁ := hg.1
  have h₂ := hg.2
  unfold Geometry.M massBound envelope
  positivity
