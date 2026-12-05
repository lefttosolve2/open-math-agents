import OMAStatements.S_mo_268118
open OMA.S_mo_268118
namespace OMAAux_S_mo_268118
open scoped Topology
theorem main_aux : ∀ (a b c d p q x : ℂ) (f : ℂ → ℂ),
    p ≠ 0 → q ≠ 0 → x ∈ Complex.slitPlane → ContDiffAt ℂ 2 f (x ^ q) →
    let α := (1 - a) / 2
    let y : ℂ → ℂ := fun t => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q)
    let z := x ^ q
    x ^ 2 * deriv (deriv y) x + x * (a + 2 * b * x ^ p) * deriv y x +
        (c + d * x ^ (2 * q) + b * (a + p - 1) * x ^ p + b ^ 2 * x ^ (2 * p)) * y x = 0 ↔
      z ^ 2 * deriv (deriv f) z + z * deriv f z + ((d * z ^ 2 + c - α ^ 2) / q ^ 2) * f z = 0  := by
  intro a b c d p q x f hp hq hx hf α y z
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by norm_num)
  obtain ⟨W, hWu, hWo, hzW⟩ := mem_nhds_iff.mp hu
  have hfW : ContDiffOn ℂ 2 f W := hfu.mono hWu
  have hf1 : ∀ s ∈ W, HasDerivAt f (deriv f s) s := fun s hs =>
    ((hfW.differentiableOn (by norm_num)).differentiableAt (hWo.mem_nhds hs)).hasDerivAt
  have hf2 : HasDerivAt (deriv f) (deriv (deriv f) (x ^ q)) (x ^ q) := by
    have h1 : ContDiffOn ℂ 1 (deriv f) W := hfW.deriv_of_isOpen hWo (by norm_num)
    exact ((h1.differentiableOn (by norm_num)).differentiableAt (hWo.mem_nhds hzW)).hasDerivAt
  have hpow : ∀ (e t : ℂ), t ∈ Complex.slitPlane → HasDerivAt (fun s : ℂ => s ^ e) (e * t ^ e / t) t := by
    intro e t ht
    have h := (hasDerivAt_id t).cpow_const (c := e) ht
    have ht0 := Complex.slitPlane_ne_zero ht
    refine h.congr_deriv ?_
    simp only [id_eq, mul_one]
    rw [Complex.cpow_sub _ _ ht0, Complex.cpow_one, mul_div_assoc]
  have hnear : ∀ᶠ t in 𝓝 x, t ∈ Complex.slitPlane ∧ t ^ q ∈ W := by
    refine Filter.Eventually.and (Complex.isOpen_slitPlane.mem_nhds hx) ?_
    exact (hpow q x hx).continuousAt.eventually (hWo.mem_nhds hzW)
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, ∀ t, w t = t ^ α * Complex.exp (-(b * t ^ p / p)) := ⟨_, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℂ, ∀ t, φ t = α / t - b * t ^ p / t := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ t, G t = deriv f (t ^ q) * (q * t ^ q / t) := ⟨_, fun _ => rfl⟩
  have hy : y = fun t => w t * f (t ^ q) := by
    funext t; rw [hw]
  have hwd : ∀ t ∈ Complex.slitPlane, HasDerivAt w (w t * φ t) t := by
    intro t ht
    have h1 := (((hpow p t ht).const_mul b).div_const p).fun_neg.cexp
    have h2 := (hpow α t ht).fun_mul h1
    have ht0 := Complex.slitPlane_ne_zero ht
    rw [hw, hφ, show w = fun t => t ^ α * Complex.exp (-(b * t ^ p / p)) from funext hw]
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hgd : ∀ t ∈ Complex.slitPlane, t ^ q ∈ W → HasDerivAt (fun s => f (s ^ q)) (G t) t := by
    intro t ht hW
    rw [hG]
    exact (hf1 _ hW).comp t (hpow q t ht)
  have hyd : ∀ t ∈ Complex.slitPlane, t ^ q ∈ W → HasDerivAt y (w t * (φ t * f (t ^ q) + G t)) t := by
    intro t ht hW
    rw [hy]
    refine ((hwd t ht).fun_mul (hgd t ht hW)).congr_deriv ?_
    ring
  have hdy : deriv y =ᶠ[𝓝 x] fun t => w t * (φ t * f (t ^ q) + G t) :=
    hnear.mono (fun t ht => (hyd t ht.1 ht.2).deriv)
  have hφd : HasDerivAt φ (-α / x^2 - b * (p - 1) * x ^ p / x^2) x := by
    rw [show φ = fun t => α / t - b * t ^ p / t from funext hφ]
    have h1 := ((hasDerivAt_const x α).fun_div (hasDerivAt_id x) hx0).fun_sub
      (((hpow p x hx).const_mul b).fun_div (hasDerivAt_id x) hx0)
    refine h1.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hGd : HasDerivAt G (deriv (deriv f) (x ^ q) * (q * x ^ q / x)^2
      + deriv f (x ^ q) * (q * (q - 1) * x ^ q / x^2)) x := by
    rw [show G = fun t => deriv f (t ^ q) * (q * t ^ q / t) from funext hG]
    have h1 := hf2.comp x (hpow q x hx)
    have h2 := ((hpow q x hx).const_mul q).fun_div (hasDerivAt_id x) hx0
    refine (h1.fun_mul h2).congr_deriv ?_
    simp only [Function.comp_apply, id_eq]
    field_simp
  have hdd := (hwd x hx).fun_mul ((hφd.fun_mul (hgd x hx hzW)).fun_add hGd)
  rw [hdy.deriv_eq, hdd.deriv, (hyd x hx hzW).deriv, congrFun hy x]
  have h2q : x ^ (2 * q) = (x ^ q) ^ 2 := by
    rw [show (2:ℂ) * q = ((2:ℕ):ℂ) * q by norm_num, Complex.cpow_nat_mul]
  have h2p : x ^ (2 * p) = (x ^ p) ^ 2 := by
    rw [show (2:ℂ) * p = ((2:ℕ):ℂ) * p by norm_num, Complex.cpow_nat_mul]
  have hw0 : w x ≠ 0 := by
    rw [hw]
    exact mul_ne_zero (by simp [Complex.cpow_eq_zero_iff, hx0]) (Complex.exp_ne_zero _)
  have hz : z = x ^ q := rfl
  have hα : a = 1 - 2 * α := by
    show a = 1 - 2 * ((1 - a) / 2)
    ring
  rw [h2q, h2p, hz, hφ, hG]
  obtain ⟨P, hP⟩ : ∃ P, P = x ^ p := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = x ^ q := ⟨_, rfl⟩
  rw [← hP, ← hZ]
  clear_value y z α
  subst hα
  refine Iff.trans (b := w x * q^2 * (Z ^ 2 * deriv (deriv f) Z + Z * deriv f Z
    + ((d * Z ^ 2 + c - α ^ 2) / q ^ 2) * f Z) = 0) (Eq.to_iff (congrArg (· = (0:ℂ)) ?_)) ?_
  · field_simp
    ring
  · rw [mul_eq_zero, or_iff_right (mul_ne_zero hw0 (pow_ne_zero 2 hq))]
end OMAAux_S_mo_268118

theorem OMA.solution : type_of% @OMA.S_mo_268118.main := by exact @OMAAux_S_mo_268118.main_aux
