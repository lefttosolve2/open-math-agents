import OMAStatements.S_mo_412411
noncomputable section
namespace OMA.S_mo_412411
open Real Set Filter Topology
private theorem cos_sum {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => 1/(n:ℝ)^2 * cos (2*π*n*t)) (π^2*(t^2-t+6⁻¹)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k:=1) one_ne_zero ht
  norm_num [Nat.factorial] at h
  simp only [one_div]
  convert! h using 1 <;> try rfl
  rw [show Polynomial.aeval t (Polynomial.bernoulli 2) = bernoulliFun 2 t by simp [bernoulliFun],bernoulliFun_two]; ring

theorem left_flux {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => amp n * sin (freq n*y)) y := by
  have ha : (1-y)/4 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hb : (1+y)/4 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h := ((cos_sum ha).sub (cos_sum hb)).mul_left (4/π^2)
  convert! h using 1 <;> try rfl
  · funext n
    dsimp [amp,freq]
    rw [show 2*π*(n:ℝ)*((1-y)/4) = π*n/2-π*n/2*y by ring,
        show 2*π*(n:ℝ)*((1+y)/4) = π*n/2+π*n/2*y by ring,
        Real.cos_sub,Real.cos_add]
    by_cases hn : n=0
    · simp [hn]
    · have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp [Real.pi_ne_zero,hne]; ring
  · field_simp [Real.pi_ne_zero]; ring

theorem freq_ge {n : ℕ} (hn : n ≠ 0) : 1 ≤ freq n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  dsimp [freq]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr Real.pi_gt_three.le),Real.pi_gt_three]

theorem ratio_bound {k x : ℝ} (hk : 1 ≤ k) (hx : x ∈ Icc (0:ℝ) 2) :
    cosh ((2-x)*k) ≤ 2 * sinh (2*k) := by
  have h₁ : 0 ≤ (2-x)*k := mul_nonneg (by linarith [hx.2]) (by linarith)
  have h₂ : 0 ≤ 2*k := by linarith
  have hc := Real.cosh_le_cosh.mpr (show |(2-x)*k| ≤ |2*k| by
    rw [abs_of_nonneg h₁,abs_of_nonneg h₂]; nlinarith [mul_nonneg hx.1 (by linarith : 0≤k)])
  have hs := Real.self_le_sinh_iff.mpr h₂
  have he := Real.exp_le_one_iff.mpr (show -(2*k) ≤ 0 by linarith)
  linarith [Real.cosh_sub_sinh (2*k)]

theorem interior_bound {k x : ℝ} (hk : 0 ≤ k) (hx : x ∈ Icc (0:ℝ) 2) :
    x*k*cosh ((2-x)*k) ≤ sinh (2*k) := by
  have h₁ := Real.self_le_sinh_iff.mpr (mul_nonneg hx.1 hk)
  rw [show 2*k = x*k+(2-x)*k by ring,Real.sinh_add]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (Real.cosh_pos ((2-x)*k)).le,
    mul_nonneg (Real.cosh_pos (x*k)).le (Real.sinh_nonneg_iff.mpr (mul_nonneg (show 0 ≤ 2-x by linarith [hx.2]) hk))]

def base (n : ℕ) (x : ℝ) : ℝ := |coeff n| * cosh ((2-x)*freq n)

theorem base_nonneg (n : ℕ) (x : ℝ) : 0 ≤ base n x := mul_nonneg (abs_nonneg _) (cosh_pos _).le

theorem base_first (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) :
    base n x * freq n ≤ 4/(freq n)^2 := by
  by_cases hn : n=0
  · simp [hn,base,coeff,amp,freq]
  have hk := freq_ge hn
  have hk0 : 0<freq n := by linarith
  have hs : 0<sinh (2*freq n) := sinh_pos_iff.mpr (by positivity)
  have hr := ratio_bound hk hx
  have hsin := Real.abs_sin_le_one (freq n)
  unfold base coeff amp
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hk0,abs_of_pos hs,abs_of_pos (sq_pos_of_pos hk0)]
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp
  rw [mul_comm (freq n) (2-x)]
  nlinarith only [hr,mul_le_mul_of_nonneg_right hsin (Real.cosh_pos ((2-x)*freq n)).le]

theorem sum_major : Summable (fun n => 4/(freq n)^2) := by
  convert! hasSum_zeta_two.summable.mul_left (16/π^2) using 1
  funext n; dsimp [freq]; ring_nf

theorem mode_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) (y : ℝ) (n : ℕ) :
    ‖mode n x y‖ ≤ 4/(freq n)^2 := by
  by_cases hn : n=0
  · simp [hn,mode,coeff,amp,freq]
  have hk := freq_ge hn
  calc
    ‖mode n x y‖ = base n x * |sin (freq n*y)| := by
      simp [Real.norm_eq_abs,mode,base,abs_mul,abs_of_pos (Real.cosh_pos _)]
    _ ≤ base n x * freq n := mul_le_mul_of_nonneg_left ((Real.abs_sin_le_one _).trans hk) (base_nonneg _ _)
    _ ≤ _ := base_first _ hx

theorem mode_summable {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) (y : ℝ) :
    Summable (fun n => mode n x y) := Summable.of_norm_bounded sum_major (mode_bound hx y)

theorem sin_freq_abs_sq (n : ℕ) : |sin (freq n)| = sin (freq n)^2 := by
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [show freq (m+m) = (m:ℝ)*π by dsimp [freq]; push_cast; ring,Real.sin_nat_mul_pi]; norm_num
  · rw [show freq (2*m+1) = π/2+(m:ℝ)*π by dsimp [freq]; push_cast; ring,Real.sin_add_nat_mul_pi,
      Real.sin_pi_div_two,mul_one,abs_pow,← pow_mul, Nat.mul_comm m 2,pow_mul]; norm_num

theorem corner_max (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 2) : value x y ≤ value 0 1 := by
  apply Summable.tsum_le_tsum _ (mode_summable hx y) (mode_summable ⟨le_rfl,by norm_num⟩ 1)
  intro n
  by_cases hn : n=0
  · simp [mode,coeff,amp,freq,hn]
  have hk : 0<freq n := lt_of_lt_of_le zero_lt_one (freq_ge hn)
  have hc : cosh ((2-x)*freq n) ≤ cosh (2*freq n) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg (by linarith [hx.2]) hk.le),abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hx.1 hk.le]
  have hsin : sin (freq n)*sin (freq n*y) ≤ sin (freq n)^2 := by
    calc
      _ ≤ |sin (freq n)*sin (freq n*y)| := le_abs_self _
      _ ≤ |sin (freq n)| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      _ = _ := sin_freq_abs_sq _
  have hprod := (mul_le_mul_of_nonneg_left hsin (Real.cosh_pos ((2-x)*freq n)).le).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have hs : 0<sinh (2*freq n) := sinh_pos_iff.mpr (by positivity)
  unfold mode coeff amp
  simp only [sub_zero,mul_one]
  field_simp
  rw [mul_comm (freq n) (2-x)]
  nlinarith only [hprod]

def mx (n : ℕ) (x y : ℝ) := -(coeff n * sinh ((2-x)*freq n) * sin (freq n*y) * freq n)
def my (n : ℕ) (x y : ℝ) := coeff n * cosh ((2-x)*freq n) * cos (freq n*y) * freq n
def mxx (n : ℕ) (x y : ℝ) := mode n x y * (freq n)^2
def ux (x y : ℝ) := ∑' n, mx n x y
def uy (x y : ℝ) := ∑' n, my n x y

private theorem dmx (n : ℕ) (x y : ℝ) : HasDerivAt (fun t => mode n t y) (mx n x y) x := by
  unfold mode mx
  convert! (((((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id x)).mul_const (freq n)).cosh.const_mul (coeff n)).mul_const (sin (freq n*y))) using 1 <;> simp only [id_eq, Pi.sub_apply] <;> ring

private theorem dmy (n : ℕ) (x y : ℝ) : HasDerivAt (mode n x) (my n x y) y := by
  unfold mode my
  convert! (((hasDerivAt_id y).const_mul (freq n)).sin.const_mul (coeff n*cosh ((2-x)*freq n))) using 1 <;> simp only [id_eq, Pi.sub_apply] <;> ring

private theorem dmxx (n : ℕ) (x y : ℝ) : HasDerivAt (fun t => mx n t y) (mxx n x y) x := by
  unfold mx mxx mode
  convert! (((((((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id x)).mul_const (freq n)).sinh.const_mul (coeff n)).mul_const (sin (freq n*y))).mul_const (freq n)).neg) using 1 <;> simp only [id_eq, Pi.sub_apply] <;> ring

private theorem dmyy (n : ℕ) (x y : ℝ) : HasDerivAt (my n x) (-mxx n x y) y := by
  unfold my mxx mode
  convert! ((((hasDerivAt_id y).const_mul (freq n)).cos.const_mul (coeff n*cosh ((2-x)*freq n))).mul_const (freq n)) using 1 <;> simp only [id_eq, Pi.sub_apply] <;> ring

private theorem mx_bound (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) (y : ℝ) :
    ‖mx n x y‖ ≤ 4/(freq n)^2 := by
  have hk : 0 ≤ freq n := by dsimp [freq]; positivity
  have hpos := Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr hx.2) hk)
  have hsc : sinh ((2-x)*freq n) ≤ cosh ((2-x)*freq n) := by
    linarith [Real.cosh_sub_sinh ((2-x)*freq n),Real.exp_pos (-((2-x)*freq n))]
  simp only [mx,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_nonneg hk,abs_of_nonneg hpos]
  apply le_trans _ (base_first n hx)
  change _ ≤ |coeff n| * cosh ((2-x)*freq n) * freq n
  apply mul_le_mul_of_nonneg_right _ hk
  calc
    _ ≤ |coeff n| * sinh ((2-x)*freq n) := mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hpos) (abs_sin_le_one _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsc (abs_nonneg _)

private theorem my_bound (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) (y : ℝ) :
    ‖my n x y‖ ≤ 4/(freq n)^2 := by
  have hk : 0 ≤ freq n := by dsimp [freq]; positivity
  simp only [my,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk,abs_of_pos (cosh_pos _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (base_nonneg n x) (abs_cos_le_one _)) hk).trans (base_first n hx)

theorem x_derivative {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) (y : ℝ) :
    HasDerivAt (fun t => value t y) (ux x y) x :=
  hasDerivAt_tsum_of_isPreconnected sum_major isOpen_Ioo isPreconnected_Ioo
    (fun n t _ => dmx n t y) (fun n t ht => mx_bound n (Ioo_subset_Icc_self ht) y)
    hx (mode_summable (Ioo_subset_Icc_self hx) y) hx

theorem y_derivative {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) (y : ℝ) :
    HasDerivAt (value x) (uy x y) y :=
  hasDerivAt_tsum sum_major (dmy · x ·) (my_bound · hx ·) (mode_summable hx y) y

theorem ux_cont (y : ℝ) : ContinuousOn (fun x => ux x y) (Icc 0 2) :=
  continuousOn_tsum (fun n => by unfold mx; fun_prop) sum_major (fun n _ hx => mx_bound n hx y)

theorem left_trace {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : ux 0 y = -y := by
  apply Eq.trans _ (congrArg Neg.neg (left_flux hy).tsum_eq)
  rw [ux,←tsum_neg]
  congr 1; ext n
  by_cases hn : n=0
  · simp [hn,mx,coeff,amp,freq]
  have hk : 0<freq n := lt_of_lt_of_le zero_lt_one (freq_ge hn)
  have hs : 0<sinh (2*freq n) := sinh_pos_iff.mpr (by positivity)
  simp only [mx,coeff,sub_zero]
  field_simp

theorem right_trace (y : ℝ) : ux 2 y = 0 := by simp [ux,mx]
theorem bottom (x : ℝ) : value x 0 = 0 := by simp [value,mode]
theorem top (x : ℝ) : uy x 1 = 0 := by
  unfold uy
  suffices h : ∀ n, my n x 1 = 0 by simp [h]
  intro n
  have hz : sin (freq n) * cos (freq n) = 0 := by
    have h := Real.sin_two_mul (freq n)
    rw [show 2*freq n=(n:ℝ)*π by unfold freq; ring,Real.sin_nat_mul_pi] at h
    linarith
  unfold my coeff amp; rw [mul_one]
  by_cases h : sin (freq n)=0
  · simp [h]
  · simp [(mul_eq_zero.mp hz).resolve_left h]

theorem mxx_bound {a x : ℝ} (ha : 0<a) (hax : a≤x) (hx : x ∈ Icc (0:ℝ) 2) (n : ℕ) (y : ℝ) :
    ‖mxx n x y‖ ≤ (2/a)/(freq n)^2 := by
  by_cases hn : n=0
  · simp [hn,mxx,mode,coeff,amp,freq]
  have hk : 0<freq n := lt_of_lt_of_le zero_lt_one (freq_ge hn)
  have hs : 0<sinh (2*freq n) := sinh_pos_iff.mpr (by positivity)
  have hc := interior_bound hk.le hx
  have hsc : a*freq n*cosh ((2-x)*freq n) ≤ sinh (2*freq n) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hax hk.le) (cosh_pos _).le).trans hc
  have hsin : |sin (freq n)| * |sin (freq n*y)| ≤ 1 := mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _)
  have hb := mul_le_mul_of_nonneg_left hsin (mul_nonneg (mul_nonneg ha.le hk.le) (cosh_pos ((2-x)*freq n)).le)
  unfold mxx mode coeff amp
  simp only [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hk,abs_of_pos hs,
    abs_of_pos (sq_pos_of_pos hk),abs_of_pos (cosh_pos _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp
  simp only [mul_comm (freq n) (2-x)] at *
  nlinarith only [hsc,hb]

theorem second_major {a : ℝ} : Summable (fun n => (2/a)/(freq n)^2) := by
  convert! sum_major.mul_left (1/(2*a)) using 1
  funext n; ring_nf

theorem xx {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) (y : ℝ) :
    HasDerivAt (fun t => ux t y) (∑' n, mxx n x y) x := by
  have ha : 0<x/2 := by linarith [hx.1]
  have hxin : x ∈ Ioo (x/2) 2 := ⟨by linarith [hx.1],hx.2⟩
  exact hasDerivAt_tsum_of_isPreconnected (second_major (a:=x/2)) isOpen_Ioo isPreconnected_Ioo
    (fun n t _ => dmxx n t y) (fun n t ht => mxx_bound ha ht.1.le ⟨by linarith [ht.1],ht.2.le⟩ n y)
    hxin (Summable.of_norm_bounded sum_major (fun n => mx_bound n (Ioo_subset_Icc_self hx) y)) hxin

theorem yy {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) (y : ℝ) :
    HasDerivAt (uy x) (-(∑' n, mxx n x y)) y := by
  rw [←tsum_neg]
  exact hasDerivAt_tsum (second_major (a:=x)) (dmyy · x ·)
    (fun n t => by rw [norm_neg]; exact mxx_bound hx.1 le_rfl (Ioo_subset_Icc_self hx) n t)
    (Summable.of_norm_bounded sum_major (fun n => my_bound n (Ioo_subset_Icc_self hx) y)) y

theorem value_cont (y : ℝ) : ContinuousOn (fun x => value x y) (Icc 0 2) :=
  continuousOn_tsum (fun n => by unfold mode; fun_prop) sum_major (fun n _ hx => mode_bound hx y n)

theorem left_derivative {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun x => value x y) (-y) (Ici 0) 0 := by
  have hs : Ioo (0:ℝ) 2 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo 0 2)
    (fun x hx => (x_derivative hx y).differentiableAt.differentiableWithinAt)
    (((value_cont y) 0 ⟨le_rfl,by norm_num⟩).mono Ioo_subset_Icc_self) hs
  rw [←left_trace hy]
  apply Tendsto.congr' _ (((ux_cont y) 0 ⟨le_rfl,by norm_num⟩).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT (by norm_num)))))
  filter_upwards [hs] with x hx using (x_derivative hx y).deriv.symm

theorem right_derivative (y : ℝ) : HasDerivWithinAt (fun x => value x y) 0 (Iic 2) 2 := by
  have hs : Ioo (0:ℝ) 2 ∈ 𝓝[<] 2 := Ioo_mem_nhdsLT (by norm_num)
  apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo 0 2)
    (fun x hx => (x_derivative hx y).differentiableAt.differentiableWithinAt)
    (((value_cont y) 2 ⟨by norm_num,le_rfl⟩).mono Ioo_subset_Icc_self) hs
  conv_rhs => rw [←right_trace y]
  apply Tendsto.congr' _ (((ux_cont y) 2 ⟨by norm_num,le_rfl⟩).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT (by norm_num)))))
  filter_upwards [hs] with x hx using (x_derivative hx y).deriv.symm

theorem laplace {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) (y : ℝ) :
    deriv (fun t => deriv (fun r => value r y) t) x + deriv (deriv (value x)) y = 0 := by
  have h : (fun t => deriv (fun r => value r y) t) =ᶠ[𝓝 x] (fun t => ux t y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using (x_derivative ht y).deriv
  rw [h.deriv_eq, (xx hx y).deriv,
      show deriv (value x) = uy x by funext t; exact (y_derivative (Ioo_subset_Icc_self hx) t).deriv,
      (yy hx y).deriv,add_neg_cancel]

theorem peak_formula : value 0 1 = ∑' n : ℕ, 2*(sin (freq n))^2*cosh (2*freq n) /
    ((freq n)^3*sinh (2*freq n)) := by
  unfold value
  congr 1; ext n
  unfold mode coeff amp
  simp only [sub_zero,mul_one]
  ring_nf

end OMA.S_mo_412411

open OMA.S_mo_412411 in
theorem OMA.solution : type_of% @OMA.S_mo_412411.main :=
  ⟨fun _ hx => mode_summable hx, fun _ hx y _ => laplace hx y,
    fun x hx => ⟨bottom x, top x ▸ y_derivative hx 1⟩,
    fun y hy => ⟨left_derivative hy,right_derivative y⟩,
    fun x hx y _ => corner_max x y hx,peak_formula⟩
