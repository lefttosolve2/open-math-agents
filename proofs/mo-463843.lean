import OMAStatements.S_mo_463843

noncomputable section
open Set Filter MeasureTheory AddCircle
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace OMA.S_mo_463843

theorem anti (n : ℕ) : Antitone (magnitude n) := by
  apply antitone_nat_of_succ_le
  intro k
  unfold magnitude
  apply div_le_div₀ (by positivity)
  · rw [pow_succ]
    nlinarith [show 0 ≤ (1/2:ℝ)^n * (1/4:ℝ)^k by positivity]
  · positivity
  · apply mul_le_mul (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
      (by exact_mod_cast Nat.factorial_le (show k+n ≤ k+1+n by omega)) (by positivity) (by positivity)

theorem magsum (n : ℕ) : Summable (magnitude n) := by
  apply ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_left
    ((1/2:ℝ)^n)).of_nonneg_of_le (fun k => by dsimp [magnitude]; positivity)
  intro k
  unfold magnitude
  apply div_le_self (by positivity)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast k.factorial_pos)
    (by exact_mod_cast (k+n).factorial_pos)

theorem bessel_bounds (n : ℕ) :
    (3/4:ℝ) * ((1/2:ℝ)^n / n.factorial) ≤ besselOne n ∧
      besselOne n ≤ (1/2:ℝ)^n / n.factorial := by
  have h := (magsum n).tendsto_alternating_series_tsum
  have upper := (anti n).tendsto_le_alternating_series h 0
  have lower := (anti n).alternating_series_le_tendsto h 1
  have h0 : magnitude n 0 = (1/2:ℝ)^n / n.factorial := by simp [magnitude]
  have h1 : magnitude n 1 ≤ ((1/2:ℝ)^n / n.factorial) / 4 := by
    simp only [magnitude,pow_one,Nat.factorial_one,Nat.cast_one,one_mul]
    calc
      _ ≤ (1/2:ℝ)^n * (1/4) / n.factorial := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact_mod_cast Nat.factorial_le (show n ≤ 1+n by omega)
      _ = _ := by ring
  change _ ≤ besselOne n at lower
  change besselOne n ≤ _ at upper
  norm_num [Finset.sum_range_succ,h0] at lower upper
  exact ⟨by linarith,upper⟩

theorem bessel_pos (n : ℕ) : 0 < besselOne n := lt_of_lt_of_le (by positivity) (bessel_bounds n).1

theorem eigen_ne (n : ℤ) : eigen n ≠ 0 := by
  unfold eigen
  exact_mod_cast (show 2*Real.pi*(besselOne n.natAbs)^2 ≠ 0 by
    have := bessel_pos n.natAbs; positivity)

theorem coefficient_range (f : CircleL2) :
    (∃! g : CircleL2, ∀ n : ℤ, eigen n * fourierCoeff g n = fourierCoeff f n) ↔
      Summable (fun n : ℤ => ‖fourierCoeff f n / eigen n‖^2) := by
  let _ : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  let c := fun n : ℤ => fourierCoeff f n / eigen n
  constructor
  · rintro ⟨g,hg,-⟩
    have h (n : ℤ) : fourierCoeff f n / eigen n = fourierCoeff g n := by
      rw [← hg n]; field_simp [eigen_ne n]
    simp_rw [h]
    exact (hasSum_sq_fourierCoeff g).summable
  · intro h
    have hc : Memℓp c 2 := by
      apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
      simpa [c] using h
    let v : lp (fun _ : ℤ => ℂ) 2 := ⟨c,hc⟩
    let g : CircleL2 := fourierBasis.repr.symm v
    have hc' (n : ℤ) : fourierCoeff g n = c n := by
      rw [← fourierBasis_repr]; exact congrArg (fun v : lp (fun _ : ℤ => ℂ) 2 => v n)
        (fourierBasis.repr.apply_symm_apply v)
    refine ⟨g,fun n => ?_,fun w hw => ?_⟩
    · rw [hc']; dsimp [c]; field_simp [eigen_ne n]
    · apply fourierBasis.repr.injective
      ext n
      rw [fourierBasis_repr,fourierBasis_repr,hc']
      dsimp [c]
      exact (eq_div_iff (eigen_ne n)).mpr (by rw [mul_comm]; exact hw n)

def kernel (x y : Torus) : ℂ := ∑' n : ℤ,
  eigen n * fourier n x * fourier (-n) y

def transform (g : CircleL2) (x : Torus) : ℂ :=
  ∫ y, kernel x y * g y ∂haarAddCircle

theorem eigen_summable : Summable (fun n : ℤ => ‖eigen n‖) := by
  have hnat : Summable (fun n : ℕ => 2*Real.pi*(besselOne n)^2) := by
    refine ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left
      (2*Real.pi)).of_nonneg_of_le (fun n => by positivity) ?_
    intro n
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : besselOne n ≤ (1/2:ℝ)^n := (bessel_bounds n).2.trans
      (div_le_self (by positivity) (by exact_mod_cast n.factorial_pos))
    have h2 : besselOne n ≤ 1 := h1.trans (pow_le_one₀ (by norm_num) (by norm_num))
    nlinarith [bessel_pos n, mul_nonneg (bessel_pos n).le (sub_nonneg.mpr h2)]
  rw [summable_int_iff_summable_nat_and_neg]
  simpa [eigen,abs_of_pos Real.pi_pos] using And.intro hnat hnat

theorem transform_series (g : CircleL2) (x : Torus) :
    transform g x = ∑' n : ℤ, eigen n * fourier n x * fourierCoeff g n := by
  have hg : Integrable g haarAddCircle := (Lp.memLp g).integrable (by norm_num)
  let F := fun (n:ℤ) (y:Torus) => (eigen n * fourier n x) * (fourier (-n) y * g y)
  have hi (n : ℤ) : Integrable (F n) haarAddCircle := by
    exact (hg.fourier_smul (-n)).const_mul _
  have hd (n : ℤ) (y : Torus) : ‖F n y‖ = ‖eigen n‖ * ‖g y‖ := by
    simp [F,fourier_apply,Circle.norm_coe]
  have hp : Summable (fun n => ∫ y, ‖F n y‖ ∂haarAddCircle) := by
    simp_rw [hd,integral_const_mul]
    exact eigen_summable.mul_right _
  calc
    _ = ∫ y, ∑' n, F n y ∂haarAddCircle := by
      apply integral_congr_ae
      filter_upwards with y
      unfold kernel
      rw [← tsum_mul_right]
      exact tsum_congr fun n => by dsimp [F]; ring
    _ = ∑' n, ∫ y, F n y ∂haarAddCircle := (integral_tsum_of_summable_integral_norm hi hp).symm
    _ = _ := by simp [F,integral_const_mul,fourierCoeff,smul_eq_mul]

def symbol (g : CircleL2) (n : ℤ) : ℂ := eigen n * fourierCoeff g n

theorem symbol_summable (g : CircleL2) : Summable (fun n => ‖symbol g n‖) := by
  refine (eigen_summable.mul_right ‖g‖).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  rw [symbol,norm_mul,← fourierBasis_repr]
  have hb := lp.norm_apply_le_norm (show (2:ℝ≥0∞) ≠ 0 by norm_num) (fourierBasis.repr g) n
  exact mul_le_mul_of_nonneg_left (by simpa using hb) (norm_nonneg _)

def imageContinuous (g : CircleL2) : C(Torus,ℂ) := ∑' n : ℤ, symbol g n • fourier n

theorem modes_summable (g : CircleL2) :
    Summable (fun n : ℤ => symbol g n • (fourier n : C(Torus,ℂ))) := by
  apply Summable.of_norm
  simpa only [norm_smul,fourier_norm,mul_one] using symbol_summable g

theorem continuous_image (g : CircleL2) (x : Torus) : imageContinuous g x = transform g x := by
  have ev := (ContinuousMap.evalCLM ℂ x).hasSum (modes_summable g).hasSum
  change HasSum (fun n : ℤ => symbol g n * fourier n x) ((imageContinuous g) x) at ev
  rw [transform_series,← ev.tsum_eq]
  apply tsum_congr
  intro n
  change symbol g n * fourier n x = _
  rw [symbol]; ring

theorem image_coeff (g : CircleL2) (m : ℤ) : fourierCoeff (imageContinuous g) m = symbol g m := by
  let h := (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ).hasSum (modes_summable g).hasSum
  let h' := fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasSum h
  have ev := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 m).hasSum h'
  have co : ∀ n : ℤ, fourierBasis.repr
      (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (symbol g n • (fourier n : C(Torus,ℂ)))) m =
      if n=m then symbol g m else 0 := by
    intro n
    rw [map_smul,map_smul]
    change symbol g n * fourierBasis.repr
      (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (fourier n : C(Torus,ℂ))) m = _
    rw [fourierBasis_repr,fourierCoeff_toLp,fourierCoeff_fourier]
    by_cases hn : n=m
    · subst n; simp
    · simp [hn,Ne.symm hn,Pi.single_eq_of_ne]
  change HasSum (fun n : ℤ => fourierBasis.repr
      (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (symbol g n • (fourier n : C(Torus,ℂ)))) m)
      (fourierBasis.repr (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (imageContinuous g)) m) at ev
  rw [fourierBasis_repr,fourierCoeff_toLp] at ev
  simp_rw [co] at ev
  simpa using ev.tsum_eq.symm

theorem transform_eq_iff (g f : CircleL2) :
    (transform g =ᵐ[haarAddCircle] f) ↔
      ∀ n : ℤ, eigen n * fourierCoeff g n = fourierCoeff f n := by
  let obj : CircleL2 := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (imageContinuous g)
  have eqfun : (obj : Torus → ℂ) =ᵐ[haarAddCircle] transform g :=
    (ContinuousMap.coeFn_toLp haarAddCircle (imageContinuous g)).trans
      (Eventually.of_forall (continuous_image g))
  constructor
  · intro he n
    have h := congrFun (fourierCoeff_congr_ae (eqfun.trans he)) n
    rw [show fourierCoeff obj n = fourierCoeff (imageContinuous g) n from
      fourierCoeff_toLp _ _,image_coeff] at h
    exact h
  · intro h
    have ho : obj = f := by
      apply fourierBasis.repr.injective
      ext n
      rw [fourierBasis_repr, fourierBasis_repr,
        show fourierCoeff obj n = fourierCoeff (imageContinuous g) n from fourierCoeff_toLp _ _,
        image_coeff]; exact h n
    exact ho ▸ eqfun.symm

def term (a : ℂ) (j : ℕ) : ℂ := a^j / j.factorial

def exponentialMode (a : ℂ) (k : ℤ) : C(Torus,ℂ) :=
  ⟨fun t => Complex.exp (a * fourier k t), by fun_prop⟩

def modeTerm (a : ℂ) (k : ℤ) (j : ℕ) : C(Torus,ℂ) :=
  term a j • fourier ((j:ℤ)*k)

theorem mode_norm_sum (a : ℂ) (k : ℤ) : Summable (fun j => ‖modeTerm a k j‖) := by
  simpa [modeTerm,term,norm_smul,norm_div,norm_pow,fourier_norm] using Real.summable_pow_div_factorial ‖a‖

theorem fourier_nat (j : ℕ) (k : ℤ) (t : Torus) :
    fourier ((j:ℤ)*k) t = fourier k t ^ j := by
  induction j with
  | zero => simp [fourier_zero]
  | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,fourier_add,ih,pow_succ]

theorem exp_mode_sum (a : ℂ) (k : ℤ) :
    HasSum (modeTerm a k) (exponentialMode a k) := by
  have hs := (mode_norm_sum a k).of_norm.hasSum
  suffices h : (∑' j, modeTerm a k j) = exponentialMode a k by rwa [← h]
  ext t
  have ev := (ContinuousMap.evalCLM ℂ t).hasSum hs
  have h := (NormedSpace.expSeries_div_hasSum_exp (a * fourier k t))
  rw [← Complex.exp_eq_exp_ℂ] at h
  change HasSum (fun j => term a j * fourier ((j:ℤ)*k) t) _ at ev
  simp only [fourier_nat,term] at ev
  exact ev.unique (h.congr_fun fun j => by rw [mul_pow]; ring)

def wave (a b : ℂ) := exponentialMode a 1 * exponentialMode b (-1)

def extractCoeff (m : ℤ) : C(Torus,ℂ) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 m).comp
    (fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ))

theorem extract_eq (m : ℤ) (f : C(Torus,ℂ)) : extractCoeff m f = fourierCoeff f m := by
  change fourierBasis.repr (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f) m = _
  rw [fourierBasis_repr,fourierCoeff_toLp]

theorem coeff_mode_pair (a b : ℂ) (j k : ℕ) (m : ℤ) :
    extractCoeff m (modeTerm a 1 j * modeTerm b (-1) k) =
      if (j:ℤ)-(k:ℤ)=m then term a j * term b k else 0 := by
  have eq : modeTerm a 1 j * modeTerm b (-1) k =
      (term a j * term b k) • (fourier ((j:ℤ)-(k:ℤ)) : C(Torus,ℂ)) := by
    ext t
    change (term a j * fourier _ t) * (term b k * fourier _ t) = _ * fourier _ t
    rw [sub_eq_add_neg, fourier_add]
    simp only [mul_one,mul_neg_one]; ring
  rw [eq, map_smul, extract_eq, fourierCoeff_fourier]
  split_ifs with h
  · simp [h]
  · simp [Pi.single_eq_of_ne (Ne.symm h)]

theorem coeff_pos (a b : ℂ) (m : ℕ) : fourierCoeff (wave a b) (m:ℤ) =
    ∑' k : ℕ, term a (k+m) * term b k := by
  have hm := (exp_mode_sum b (-1)).mul (exp_mode_sum a 1)
    (summable_mul_of_summable_norm (mode_norm_sum b (-1)) (mode_norm_sum a 1))
  rw [mul_comm (exponentialMode b (-1)), ← wave] at hm
  have h := (extractCoeff (m:ℤ)).hasSum hm
  let F := fun p : ℕ × ℕ => if (p.2:ℤ)-(p.1:ℤ)=m then term a p.2 * term b p.1 else 0
  have hf : HasSum F (fourierCoeff (wave a b) m) := by
    rw [← extract_eq]
    apply h.congr_fun
    intro p
    rw [mul_comm (modeTerm b (-1) p.1),coeff_mode_pair]
  rw [← hf.tsum_eq,hf.summable.tsum_prod' hf.summable.prod_factor]
  apply tsum_congr; intro k
  rw [tsum_eq_single (k+m)]
  · simp [F]
  · intro j hj; dsimp [F]; rw [if_neg (by omega)]

theorem coeff_neg (a b : ℂ) (m : ℕ) : fourierCoeff (wave a b) (-(m:ℤ)) =
    ∑' j : ℕ, term a j * term b (j+m) := by
  have hm := (exp_mode_sum a 1).mul (exp_mode_sum b (-1))
    (summable_mul_of_summable_norm (mode_norm_sum a 1) (mode_norm_sum b (-1)))
  have h := (extractCoeff (-(m:ℤ))).hasSum hm
  let F := fun p : ℕ × ℕ => if (p.1:ℤ)-(p.2:ℤ) = -(m:ℤ) then term a p.1 * term b p.2 else 0
  have hf : HasSum F (fourierCoeff (wave a b) (-(m:ℤ))) := by
    rw [← extract_eq]
    apply h.congr_fun
    intro p
    exact (coeff_mode_pair a b p.1 p.2 _).symm
  rw [← hf.tsum_eq,hf.summable.tsum_prod' hf.summable.prod_factor]
  apply tsum_congr; intro j
  rw [tsum_eq_single (j+m)]
  · dsimp [F]; rw [if_pos (by omega)]
  · intro k hk; dsimp [F]; rw [if_neg (by omega)]

def plane (u : ℂ) := wave (u/2) (-conj u/2)

theorem radius_one (n : ℕ) : radial n 1 = (besselOne n:ℂ) := by
  simp [radial,besselOne,Complex.ofReal_tsum]

theorem terms_scaled (u v : ℂ) (k n : ℕ) :
    term (u/2) (k+n) * term (v/2) k =
      u^n * ((u*v)^k * (magnitude n k:ℂ)) := by
  simp only [term,magnitude,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show (1/4:ℂ)=(1/2)*(1/2) by norm_num,
    show u/2=u*(1/2) by ring, show v/2=v*(1/2) by ring]
  simp only [pow_add,mul_pow]
  ring

theorem plane_pos (u : ℂ) (n : ℕ) :
    fourierCoeff (plane u) (n:ℤ) = u^n * radial n ‖u‖ := by
  rw [plane,coeff_pos,radial,← tsum_mul_left]
  apply tsum_congr; intro k
  rw [terms_scaled,mul_neg,Complex.mul_conj']

theorem plane_neg (u : ℂ) (n : ℕ) :
    fourierCoeff (plane u) (-(n:ℤ)) = (-conj u)^n * radial n ‖u‖ := by
  rw [plane,coeff_neg,radial,← tsum_mul_left]
  apply tsum_congr; intro k
  rw [mul_comm (term (u/2) k),terms_scaled,neg_mul,Complex.conj_mul']

theorem unit_norm (x : Torus) : ‖unitPoint x‖ = 1 := Circle.norm_coe _

theorem plane_zero (u : ℂ) : fourierCoeff (plane u) 0 = besselZero ‖u‖ := by
  simpa [besselZero] using plane_pos u 0

theorem plane_exp (u : ℂ) (t : Torus) :
    plane u t = Complex.exp (u/2 * unitPoint t - conj u/2 * conj (unitPoint t)) := by
  change Complex.exp _ * Complex.exp _ = _
  rw [← Complex.exp_add,fourier_neg]
  congr 1; unfold unitPoint; ring

theorem plane_sub (u v : ℂ) (t : Torus) : plane (u-v) t = conj (plane v t) * plane u t := by
  simp only [plane_exp,← Complex.exp_conj,← Complex.exp_add,map_sub,map_mul,map_div₀,
    map_ofNat,Complex.conj_conj]
  congr 1
  ring

theorem wave_scalar_product (u v : ℂ) :
    besselZero ‖u-v‖ = ∑' n : ℤ,
      fourierCoeff (plane u) n * conj (fourierCoeff (plane v) n) := by
  let L := ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle 1 (by constructor; norm_num)) ℂ
  calc
    _ = ∫ t, plane u t * conj (plane v t) ∂haarAddCircle := by
      rw [← plane_zero,fourierCoeff]
      simp only [neg_zero,fourier_zero,one_smul,plane_sub,mul_comm (conj _)]
    _ = inner ℂ (L (plane v)) (L (plane u)) := (ContinuousMap.inner_toLp _ _ _).symm
    _ = inner ℂ (fourierBasis.repr (L (plane v))) (fourierBasis.repr (L (plane u))) :=
      (fourierBasis.repr.inner_map_map _ _).symm
    _ = _ := by
      rw [lp.inner_eq_tsum]
      apply tsum_congr; intro n
      dsimp only [L]
      rw [RCLike.inner_apply,fourierBasis_repr,fourierBasis_repr,fourierCoeff_toLp,fourierCoeff_toLp]

theorem unit_pow (x : Torus) (n : ℕ) : unitPoint x ^ n = fourier (n:ℤ) x := by
  simpa only [mul_one,unitPoint] using (fourier_nat n 1 x).symm

theorem plane_pair (x y : Torus) (n : ℤ) :
    fourierCoeff (plane (unitPoint x)) n * conj (fourierCoeff (plane (unitPoint y)) n) =
      (besselOne n.natAbs:ℂ)^2 * fourier n x * fourier (-n) y := by
  rcases n.eq_nat_or_neg with ⟨m,rfl | rfl⟩
  · simp only [plane_pos,unit_norm,radius_one,map_mul,Complex.conj_ofReal,unit_pow,fourier_neg,
      Int.natAbs_natCast]
    ring
  · simp only [plane_neg,unit_norm,radius_one,map_mul,map_pow,map_neg,Complex.conj_conj,
      Complex.conj_ofReal,Int.natAbs_neg,Int.natAbs_natCast,neg_neg,fourier_neg]
    rw [← unit_pow,← unit_pow,map_pow]
    calc
      _ = ((-conj (unitPoint x)) * (-unitPoint y))^m * (besselOne m:ℂ)^2 := by
        rw [mul_pow]; ring
      _ = _ := by rw [neg_mul_neg,mul_pow]; ring

theorem kernel_chord (x y : Torus) :
    kernel x y = (2*(Real.pi:ℂ)) * besselZero ‖unitPoint x - unitPoint y‖ := by
  rw [wave_scalar_product,← tsum_mul_left,kernel]
  apply tsum_congr; intro n
  rw [plane_pair,eigen]
  push_cast
  ring

theorem physical_eq (g : CircleL2) : physicalTransform g = transform g := by
  funext x
  simp only [physicalTransform,transform,kernel_chord,mul_assoc,integral_const_mul]

theorem example_plane : exampleData = (plane 1 : Torus → ℂ) := by
  funext t
  rw [exampleData,plane_exp]
  congr 1
  have h := Complex.sub_conj (unitPoint t)
  push_cast at h
  rw [map_one]
  linear_combination -(1/2:ℂ) * h

theorem angle_example (θ : ℝ) :
    exampleData ((θ/(2*Real.pi):ℝ) : Torus) = Complex.exp ((Real.sin θ:ℂ) * Complex.I) := by
  rw [exampleData,unitPoint,fourier_coe_apply]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hexp : 2 * (Real.pi:ℂ) * Complex.I * (1:ℤ) * ((θ/(2*Real.pi):ℝ):ℂ) / (1:ℝ) =
      (θ:ℂ) * Complex.I := by push_cast; field_simp
  rw [hexp,Complex.exp_ofReal_mul_I_im]

theorem example_coeff (n : ℕ) : fourierCoeff exampleData (n:ℤ) = (besselOne n:ℂ) := by
  rw [example_plane,plane_pos]
  simp [radius_one]

theorem factorial_obstruction (c : ℤ → ℂ)
    (hc : ∀ n : ℤ, eigen n * c n = fourierCoeff exampleData n) (n : ℕ) :
    (2:ℝ)^n * n.factorial ≤ (2*Real.pi) * ‖c (n:ℤ)‖ := by
  have h := congrArg norm (hc n)
  rw [example_coeff,norm_mul,eigen] at h
  have hn := (bessel_pos n)
  simp only [Complex.norm_real,Real.norm_eq_abs,Int.natAbs_natCast,
    abs_of_pos hn,abs_of_nonneg (show 0 ≤ 2*Real.pi * besselOne n ^ 2 by positivity)] at h
  have h1 : (2*Real.pi * ‖c (n:ℤ)‖) * besselOne n = 1 := by
    apply mul_right_cancel₀ hn.ne'
    calc
      _ = (2*Real.pi * besselOne n ^ 2) * ‖c (n:ℤ)‖ := by ring
      _ = _ := by simpa using h
  have h2 := mul_le_mul_of_nonneg_left (bessel_bounds n).2
    (show 0 ≤ 2*Real.pi * ‖c (n:ℤ)‖ by positivity)
  rw [h1,div_pow,one_pow] at h2
  have hp : (0:ℝ) < (2:ℝ)^n := by positivity
  have hf : (0:ℝ) < n.factorial := by positivity
  field_simp at h2
  nlinarith

theorem example_failure : ¬ ∃ c : ℤ → ℂ, polynomialGrowth c ∧
    ∀ n : ℤ, eigen n * c n = fourierCoeff exampleData n := by
  rintro ⟨c,⟨C,m,hC,hpoly⟩,hc⟩
  let D : ℝ := 2*Real.pi*C*2^m
  have hlim : Tendsto (fun n : ℕ => D * ((n:ℝ)^m / (2:ℝ)^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1:ℝ)<2)).const_mul D
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hbound := hpoly (n:ℤ)
  simp only [Int.natAbs_natCast] at hbound
  have hnfac : (1:ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have hlarge : (2:ℝ)^n ≤ D*(n:ℝ)^m := calc
    _ ≤ 2^n * (n.factorial:ℝ) := le_mul_of_one_le_right (by positivity) hnfac
    _ ≤ _ := factorial_obstruction c hc n
    _ ≤ (2*Real.pi) * (C*(2*(n:ℝ))^m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hbound.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
    _ = _ := by dsimp [D]; rw [mul_pow]; ring
  change D * ((n:ℝ)^m / (2:ℝ)^n) < 1 at hsmall
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℝ)<2^n),one_mul] at hsmall
  exact (not_lt_of_ge hlarge) hsmall

theorem full :
    (∀ f : CircleL2, (∃! g : CircleL2, physicalTransform g =ᵐ[haarAddCircle] f) ↔
      Summable (fun n : ℤ => ‖fourierCoeff f n / eigen n‖^2)) ∧
    (∃ f g : CircleL2, physicalTransform g =ᵐ[haarAddCircle] f ∧
      ∀ n : ℕ, fourierCoeff f (n:ℤ) ≠ 0) ∧
    (∀ θ : ℝ, exampleData ((θ/(2*Real.pi):ℝ) : Torus) =
      Complex.exp ((Real.sin θ:ℂ) * Complex.I)) ∧
    (∀ (c : ℤ → ℂ), (∀ n : ℤ, eigen n * c n = fourierCoeff exampleData n) →
      ∀ n : ℕ, (2:ℝ)^n * n.factorial ≤ (2*Real.pi) * ‖c (n:ℤ)‖) ∧
    (¬ ∃ c : ℤ → ℂ, polynomialGrowth c ∧
      ∀ n : ℤ, eigen n * c n = fourierCoeff exampleData n) := by
  refine ⟨?_,?_,angle_example,factorial_obstruction,example_failure⟩
  · intro f
    simp_rw [physical_eq,transform_eq_iff]
    exact coefficient_range f
  · let g : CircleL2 := ContinuousMap.toLp 2 haarAddCircle ℂ (plane 1)
    let f : CircleL2 := ContinuousMap.toLp 2 haarAddCircle ℂ (imageContinuous g)
    refine ⟨f,g,?_,?_⟩
    · rw [physical_eq,transform_eq_iff]
      intro n
      rw [show fourierCoeff f n = fourierCoeff (imageContinuous g) n from fourierCoeff_toLp _ _,
        image_coeff]
      rfl
    · intro n
      rw [show fourierCoeff f (n:ℤ) = fourierCoeff (imageContinuous g) (n:ℤ) from fourierCoeff_toLp _ _,
        image_coeff,symbol,show fourierCoeff g (n:ℤ) = fourierCoeff (plane 1) (n:ℤ) from fourierCoeff_toLp _ _,
        ← example_plane,example_coeff]
      exact mul_ne_zero (eigen_ne _) (by exact_mod_cast (bessel_pos n).ne')

end OMA.S_mo_463843

theorem OMA.solution : type_of% @OMA.S_mo_463843.main := by
  exact OMA.S_mo_463843.full
