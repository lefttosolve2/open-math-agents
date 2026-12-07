import OMAStatements.S_mo_404548
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace Mo404548

open MeasureTheory Real Filter Topology OMA.S_mo_404548

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private noncomputable def e4 (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private noncomputable def mk4 (x₀ x₁ x₂ x₃ : ℝ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x₀, x₁, x₂, x₃]

private theorem mk4_eq_sum (a b c d : ℝ) :
    mk4 a b c d = a • e4 0 + b • e4 1 + c • e4 2 + d • e4 3 := by
  ext i; fin_cases i <;> simp [mk4, e4]

private theorem contDiff_mk4 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {k : WithTop ℕ∞}
    {f₀ f₁ f₂ f₃ : α → ℝ} (h₀ : ContDiff ℝ k f₀) (h₁ : ContDiff ℝ k f₁)
    (h₂ : ContDiff ℝ k f₂) (h₃ : ContDiff ℝ k f₃) :
    ContDiff ℝ k (fun z => mk4 (f₀ z) (f₁ z) (f₂ z) (f₃ z)) := by
  simp_rw [mk4_eq_sum]
  exact (((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add
    (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)

private theorem norm_sq_mk4 (a b c d : ℝ) :
    ‖mk4 a b c d‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, mk4]

/-! ### Generic partial-derivative and 2D polar Laplacian helpers -/

private theorem iteratedDeriv_two_eq {f : ℝ → ℝ} (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem hasDerivAt_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private theorem deriv_fst_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} (hf : Differentiable ℝ f) (t : ℝ) (y : E) :
    deriv (fun s => f (s, y)) t = fderiv ℝ f (t, y) ((1 : ℝ), (0 : E)) :=
  ((hf (t, y)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pair (hasDerivAt_id t) (hasDerivAt_const t y))).deriv

private theorem continuous_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × E => deriv (fun s => f (s, p.2)) p.1) := by
  let L : (ℝ × E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))
  have heq : (fun p : ℝ × E => deriv (fun s => f (s, p.2)) p.1) = fun p => L (fderiv ℝ f p) :=
    funext fun ⟨t, y⟩ => deriv_fst_eq (hf.differentiable one_ne_zero) t y
  rw [heq]; exact L.continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem contDiff_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {f : ℝ × E → ℝ} (hf : ContDiff ℝ (↑n) f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ (↑m) (fun p : ℝ × E => deriv (fun s => f (s, p.2)) p.1) := by
  let L : (ℝ × E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))
  have hn : (↑n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have heq : (fun p : ℝ × E => deriv (fun s => f (s, p.2)) p.1) = L ∘ fderiv ℝ f :=
    funext fun ⟨t, y⟩ => deriv_fst_eq (hf.differentiable hn) t y
  rw [heq]; exact L.contDiff.comp (hf.fderiv_right (m := ↑m) (by exact_mod_cast hmn))

private theorem clm_prod_apply (A : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    A v = v.1 * A (1, 0) + v.2 * A (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Second-order 2D polar coordinate identity for `F ∈ C^2(ℝ × ℝ)`. -/
private theorem polar2_identity {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (r φ : ℝ) :
    r ^ 2 * deriv (fun s => deriv (fun t => F (t * cos φ, t * sin φ)) s) r +
      r * deriv (fun t => F (t * cos φ, t * sin φ)) r +
      deriv (fun ψ => deriv (fun θ => F (r * cos θ, r * sin θ)) ψ) φ =
    r ^ 2 * (deriv (fun s => deriv (fun t => F (r * cos φ + t, r * sin φ)) s) 0 +
      deriv (fun s => deriv (fun t => F (r * cos φ, r * sin φ + t)) s) 0) := by
  set p : ℝ × ℝ := (r * cos φ, r * sin φ)
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  let L₁ : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  let L₂ : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let d₁ : ℝ × ℝ → ℝ := L₁ ∘ fderiv ℝ F
  let d₂ : ℝ × ℝ → ℝ := L₂ ∘ fderiv ℝ F
  have hd₁ : Differentiable ℝ d₁ := (L₁.contDiff.comp hd).differentiable one_ne_zero
  have hd₂ : Differentiable ℝ d₂ := (L₂.contDiff.comp hd).differentiable one_ne_zero
  have hsym : fderiv ℝ d₁ p (0, 1) = fderiv ℝ d₂ p (1, 0) := by
    have hdd : DifferentiableAt ℝ (fderiv ℝ F) p := hd.differentiable one_ne_zero p
    have h1 : fderiv ℝ d₁ p (0, 1) = fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := by
      rw [fderiv_comp p L₁.differentiableAt hdd, L₁.fderiv]; rfl
    have h2 : fderiv ℝ d₂ p (1, 0) = fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) := by
      rw [fderiv_comp p L₂.differentiableAt hdd, L₂.fderiv]; rfl
    rw [h1, h2, (hF.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)]
  have hdr : ∀ s : ℝ, deriv (fun t => F (t * cos φ, t * sin φ)) s =
      cos φ * d₁ (s * cos φ, s * sin φ) + sin φ * d₂ (s * cos φ, s * sin φ) := fun s => by
    have hg : HasDerivAt (fun t : ℝ => (t * cos φ, t * sin φ)) (cos φ, sin φ) s :=
      hasDerivAt_pair (by simpa using (hasDerivAt_id s).mul_const (cos φ))
        (by simpa using (hasDerivAt_id s).mul_const (sin φ))
    exact ((hF1 _).hasFDerivAt.comp_hasDerivAt s hg).deriv.trans (clm_prod_apply _ _)
  have hdrr : deriv (fun s => deriv (fun t => F (t * cos φ, t * sin φ)) s) r =
      cos φ * (cos φ * fderiv ℝ d₁ p (1, 0) + sin φ * fderiv ℝ d₁ p (0, 1)) +
      sin φ * (cos φ * fderiv ℝ d₂ p (1, 0) + sin φ * fderiv ℝ d₂ p (0, 1)) := by
    simp_rw [hdr]
    have hg : HasDerivAt (fun s : ℝ => (s * cos φ, s * sin φ)) (cos φ, sin φ) r :=
      hasDerivAt_pair (by simpa using (hasDerivAt_id r).mul_const (cos φ))
        (by simpa using (hasDerivAt_id r).mul_const (sin φ))
    have h1 : HasDerivAt
        (fun s => cos φ * d₁ (s * cos φ, s * sin φ) + sin φ * d₂ (s * cos φ, s * sin φ)) _ r :=
      (((hd₁ p).hasFDerivAt.comp_hasDerivAt r hg).const_mul (cos φ)).add
        (((hd₂ p).hasFDerivAt.comp_hasDerivAt r hg).const_mul (sin φ))
    exact h1.deriv.trans
      (by rw [clm_prod_apply (fderiv ℝ d₁ p), clm_prod_apply (fderiv ℝ d₂ p)])
  have hdφ : ∀ ψ : ℝ, deriv (fun θ => F (r * cos θ, r * sin θ)) ψ =
      (-r * sin ψ) * d₁ (r * cos ψ, r * sin ψ) +
      (r * cos ψ) * d₂ (r * cos ψ, r * sin ψ) := fun ψ => by
    have hcr : HasDerivAt (fun θ => r * cos θ) (-r * sin ψ) ψ :=
      ((hasDerivAt_cos ψ).const_mul r).congr_deriv (by ring)
    have hg := hasDerivAt_pair hcr ((hasDerivAt_sin ψ).const_mul r)
    exact ((hF1 _).hasFDerivAt.comp_hasDerivAt ψ hg).deriv.trans (clm_prod_apply _ _)
  have hdφφ : deriv (fun ψ => deriv (fun θ => F (r * cos θ, r * sin θ)) ψ) φ =
      (-r * cos φ) * d₁ p + (-r * sin φ) *
        ((-r * sin φ) * fderiv ℝ d₁ p (1, 0) + (r * cos φ) * fderiv ℝ d₁ p (0, 1)) +
      ((-r * sin φ) * d₂ p + (r * cos φ) *
        ((-r * sin φ) * fderiv ℝ d₂ p (1, 0) + (r * cos φ) * fderiv ℝ d₂ p (0, 1))) := by
    simp_rw [hdφ]
    have ha1 : HasDerivAt (fun ψ => -r * sin ψ) (-r * cos φ) φ :=
      (hasDerivAt_sin φ).const_mul (-r)
    have ha2 : HasDerivAt (fun ψ => r * cos ψ) (-r * sin φ) φ :=
      ((hasDerivAt_cos φ).const_mul r).congr_deriv (by ring)
    have hg := hasDerivAt_pair ha2 ((hasDerivAt_sin φ).const_mul r)
    have h1 : HasDerivAt (fun ψ => (-r * sin ψ) * d₁ (r * cos ψ, r * sin ψ) +
        (r * cos ψ) * d₂ (r * cos ψ, r * sin ψ)) _ φ :=
      (ha1.mul ((hd₁ p).hasFDerivAt.comp_hasDerivAt φ hg)).add
        (ha2.mul ((hd₂ p).hasFDerivAt.comp_hasDerivAt φ hg))
    exact h1.deriv.trans
      (by rw [clm_prod_apply (fderiv ℝ d₁ p), clm_prod_apply (fderiv ℝ d₂ p)]; rfl)
  have hx1 : deriv (fun s => deriv (fun t => F (p.1 + t, p.2)) s) 0 = fderiv ℝ d₁ p (1, 0) := by
    have h : ∀ s : ℝ, deriv (fun t => F (p.1 + t, p.2)) s = d₁ (p.1 + s, p.2) := fun s => by
      have hg : HasDerivAt (fun t : ℝ => (p.1 + t, p.2)) (1, 0) s :=
        hasDerivAt_pair ((hasDerivAt_id s).const_add p.1) (hasDerivAt_const s p.2)
      exact ((hF1 _).hasFDerivAt.comp_hasDerivAt s hg).deriv.trans (by simp [d₁, L₁])
    simp_rw [h]
    have hg : HasDerivAt (fun s : ℝ => (p.1 + s, p.2)) (1, 0) 0 :=
      hasDerivAt_pair ((hasDerivAt_id (0 : ℝ)).const_add p.1) (hasDerivAt_const (0 : ℝ) p.2)
    have hdf : HasFDerivAt d₁ (fderiv ℝ d₁ p) (p.1 + 0, p.2) := by
      rw [add_zero]; exact (hd₁ p).hasFDerivAt
    exact (hdf.comp_hasDerivAt 0 hg).deriv
  have hx2 : deriv (fun s => deriv (fun t => F (p.1, p.2 + t)) s) 0 = fderiv ℝ d₂ p (0, 1) := by
    have h : ∀ s : ℝ, deriv (fun t => F (p.1, p.2 + t)) s = d₂ (p.1, p.2 + s) := fun s => by
      have hg : HasDerivAt (fun t : ℝ => (p.1, p.2 + t)) (0, 1) s :=
        hasDerivAt_pair (hasDerivAt_const s p.1) ((hasDerivAt_id s).const_add p.2)
      exact ((hF1 _).hasFDerivAt.comp_hasDerivAt s hg).deriv.trans (by simp [d₂, L₂])
    simp_rw [h]
    have hg : HasDerivAt (fun s : ℝ => (p.1, p.2 + s)) (0, 1) 0 :=
      hasDerivAt_pair (hasDerivAt_const (0 : ℝ) p.1) ((hasDerivAt_id (0 : ℝ)).const_add p.2)
    have hdf : HasFDerivAt d₂ (fderiv ℝ d₂ p) (p.1, p.2 + 0) := by
      rw [add_zero]; exact (hd₂ p).hasFDerivAt
    exact (hdf.comp_hasDerivAt 0 hg).deriv
  rw [hdrr, hdr r, hdφφ, hx1, hx2, hsym]
  linear_combination (r ^ 2 * (fderiv ℝ d₁ p (1, 0) + fderiv ℝ d₂ p (0, 1))) *
    cos_sq_add_sin_sq φ

/-! ### Hopf coordinates on `S^3` and the 4D spherical-mean ODE -/

private noncomputable def hopf (θ φ₁ φ₂ : ℝ) : E4 :=
  mk4 (cos θ * cos φ₁) (cos θ * sin φ₁) (sin θ * cos φ₂) (sin θ * sin φ₂)

private theorem norm_hopf (θ φ₁ φ₂ : ℝ) : ‖hopf θ φ₁ φ₂‖ = 1 := by
  have hsq : ‖hopf θ φ₁ φ₂‖ ^ 2 = 1 := by
    rw [hopf, norm_sq_mk4]
    linear_combination cos θ ^ 2 * cos_sq_add_sin_sq φ₁ +
      sin θ ^ 2 * cos_sq_add_sin_sq φ₂ + cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (hopf θ φ₁ φ₂)]

/-- Pointwise Hopf-coordinate identity for the 4D Laplacian of `g ∈ C^2(ℝ^4)`. -/
private theorem hopf_laplacian {g : E4 → ℝ} (hg : ContDiff ℝ 2 g)
    {r θ : ℝ} (hcos : cos θ ≠ 0) (hsin : sin θ ≠ 0) (φ₁ φ₂ : ℝ) :
    r ^ 3 * (cos θ * sin θ) * laplacian g (r • hopf θ φ₁ φ₂) =
      (cos θ * sin θ) *
        (r ^ 3 * deriv (fun s => deriv (fun t => g (t • hopf θ φ₁ φ₂)) s) r +
         3 * r ^ 2 * deriv (fun t => g (t • hopf θ φ₁ φ₂)) r) +
      r * deriv (fun α => cos α * sin α *
        deriv (fun β => g (r • hopf β φ₁ φ₂)) α) θ +
      (r * sin θ / cos θ) *
        deriv (fun ψ => deriv (fun α => g (r • hopf θ α φ₂)) ψ) φ₁ +
      (r * cos θ / sin θ) *
        deriv (fun ψ => deriv (fun α => g (r • hopf θ φ₁ α)) ψ) φ₂ := by
  let r₁ : ℝ := r * cos θ
  let r₂ : ℝ := r * sin θ
  let H : ℝ × ℝ → ℝ := fun q =>
    g (mk4 (q.1 * cos φ₁) (q.1 * sin φ₁) (q.2 * cos φ₂) (q.2 * sin φ₂))
  have hH : ContDiff ℝ 2 H := hg.comp (contDiff_mk4
    (contDiff_fst.mul contDiff_const) (contDiff_fst.mul contDiff_const)
    (contDiff_snd.mul contDiff_const) (contDiff_snd.mul contDiff_const))
  have hmk : ∀ (t β a b : ℝ), t • hopf β a b =
      mk4 ((t * cos β) * cos a) ((t * cos β) * sin a)
        ((t * sin β) * cos b) ((t * sin β) * sin b) := fun t β a b => by
    ext i; fin_cases i <;> simp [hopf, mk4, mul_assoc]
  let F₁ : ℝ × ℝ → ℝ := fun q => g (mk4 q.1 q.2 (r₂ * cos φ₂) (r₂ * sin φ₂))
  have hF₁ : ContDiff ℝ 2 F₁ := hg.comp (contDiff_mk4
    contDiff_fst contDiff_snd contDiff_const contDiff_const)
  have hp₁ := polar2_identity hF₁ r₁ φ₁
  let F₂ : ℝ × ℝ → ℝ := fun q => g (mk4 (r₁ * cos φ₁) (r₁ * sin φ₁) q.1 q.2)
  have hF₂ : ContDiff ℝ 2 F₂ := hg.comp (contDiff_mk4
    contDiff_const contDiff_const contDiff_fst contDiff_snd)
  have hp₂ := polar2_identity hF₂ r₂ φ₂
  have hpH := polar2_identity hH r θ
  have hlap : laplacian g (r • hopf θ φ₁ φ₂) =
      (deriv (fun s => deriv (fun t => F₁ (r₁ * cos φ₁ + t, r₁ * sin φ₁)) s) 0 +
       deriv (fun s => deriv (fun t => F₁ (r₁ * cos φ₁, r₁ * sin φ₁ + t)) s) 0) +
      (deriv (fun s => deriv (fun t => F₂ (r₂ * cos φ₂ + t, r₂ * sin φ₂)) s) 0 +
       deriv (fun s => deriv (fun t => F₂ (r₂ * cos φ₂, r₂ * sin φ₂ + t)) s) 0) := by
    unfold laplacian; change (∑ i : Fin 4,
      iteratedDeriv 2 (fun t : ℝ => g (r • hopf θ φ₁ φ₂ + t • e4 i)) 0) = _
    simp only [Fin.sum_univ_four, iteratedDeriv_two_eq]
    have hc0 : (fun t => g (r • hopf θ φ₁ φ₂ + t • e4 0)) =
        fun t => F₁ (r₁ * cos φ₁ + t, r₁ * sin φ₁) := by
      ext t; dsimp only [F₁]; congr 1; ext i; fin_cases i <;> simp [hmk, mk4, e4, r₁, r₂]
    have hc1 : (fun t => g (r • hopf θ φ₁ φ₂ + t • e4 1)) =
        fun t => F₁ (r₁ * cos φ₁, r₁ * sin φ₁ + t) := by
      ext t; dsimp only [F₁]; congr 1; ext i; fin_cases i <;> simp [hmk, mk4, e4, r₁, r₂]
    have hc2 : (fun t => g (r • hopf θ φ₁ φ₂ + t • e4 2)) =
        fun t => F₂ (r₂ * cos φ₂ + t, r₂ * sin φ₂) := by
      ext t; dsimp only [F₂]; congr 1; ext i; fin_cases i <;> simp [hmk, mk4, e4, r₁, r₂]
    have hc3 : (fun t => g (r • hopf θ φ₁ φ₂ + t • e4 3)) =
        fun t => F₂ (r₂ * cos φ₂, r₂ * sin φ₂ + t) := by
      ext t; dsimp only [F₂]; congr 1; ext i; fin_cases i <;> simp [hmk, mk4, e4, r₁, r₂]
    rw [hc0, hc1, hc2, hc3, add_assoc]
  let u₁ : ℝ → ℝ := fun t => F₁ (t * cos φ₁, t * sin φ₁)
  let u₂ : ℝ → ℝ := fun t => F₂ (t * cos φ₂, t * sin φ₂)
  have hsh1 : deriv (fun s => deriv (fun t => H (r₁ + t, r₂)) s) 0 = deriv (deriv u₁) r₁ := by
    have h1 : (fun s => deriv (fun t => H (r₁ + t, r₂)) s) = fun s => deriv u₁ (s + r₁) := by
      ext s; rw [← deriv_comp_add_const u₁ r₁ s]; congr 1; ext t; simp [H, F₁, u₁, add_comm]
    rw [h1, deriv_comp_add_const (deriv u₁) r₁ 0, zero_add]
  have hsh2 : deriv (fun s => deriv (fun t => H (r₁, r₂ + t)) s) 0 = deriv (deriv u₂) r₂ := by
    have h1 : (fun s => deriv (fun t => H (r₁, r₂ + t)) s) = fun s => deriv u₂ (s + r₂) := by
      ext s; rw [← deriv_comp_add_const u₂ r₂ s]; congr 1; ext t; simp [H, F₂, u₂, add_comm]
    rw [h1, deriv_comp_add_const (deriv u₂) r₂ 0, zero_add]
  have hH1 : Differentiable ℝ H := hH.differentiable (by norm_num)
  let dH₁ : ℝ := fderiv ℝ H (r₁, r₂) (1, 0)
  let dH₂ : ℝ := fderiv ℝ H (r₁, r₂) (0, 1)
  have hF₁_r : deriv u₁ r₁ = dH₁ := by
    have hd : HasDerivAt (H ∘ fun s : ℝ => (s, r₂)) (fderiv ℝ H (r₁, r₂) (1, 0)) r₁ :=
      (hH1 (r₁, r₂)).hasFDerivAt.comp_hasDerivAt r₁
        (hasDerivAt_pair (hasDerivAt_id r₁) (hasDerivAt_const r₁ r₂))
    exact hd.deriv
  have hF₂_r : deriv u₂ r₂ = dH₂ := by
    have hd : HasDerivAt (H ∘ fun s : ℝ => (r₁, s)) (fderiv ℝ H (r₁, r₂) (0, 1)) r₂ :=
      (hH1 (r₁, r₂)).hasFDerivAt.comp_hasDerivAt r₂
        (hasDerivAt_pair (hasDerivAt_const r₂ r₁) (hasDerivAt_id r₂))
    exact hd.deriv
  have hHr : deriv (fun t => g (t • hopf θ φ₁ φ₂)) r = cos θ * dH₁ + sin θ * dH₂ := by
    have heq : (fun t => g (t • hopf θ φ₁ φ₂)) = fun t => H (t * cos θ, t * sin θ) := by
      ext t; simp [H, hmk]
    rw [heq]
    have hg1 : HasDerivAt (fun t : ℝ => (t * cos θ, t * sin θ)) (cos θ, sin θ) r :=
      hasDerivAt_pair (by simpa using (hasDerivAt_id r).mul_const (cos θ))
        (by simpa using (hasDerivAt_id r).mul_const (sin θ))
    exact ((hH1 (r₁, r₂)).hasFDerivAt.comp_hasDerivAt r hg1).deriv.trans (clm_prod_apply _ _)
  have hHθ : deriv (fun β => g (r • hopf β φ₁ φ₂)) θ =
      (-r * sin θ) * dH₁ + (r * cos θ) * dH₂ := by
    have heq : (fun β => g (r • hopf β φ₁ φ₂)) = fun β => H (r * cos β, r * sin β) := by
      ext β; simp [H, hmk]
    rw [heq]
    have hcr : HasDerivAt (fun β => r * cos β) (-r * sin θ) θ :=
      ((hasDerivAt_cos θ).const_mul r).congr_deriv (by ring)
    have hg1 := hasDerivAt_pair hcr ((hasDerivAt_sin θ).const_mul r)
    exact ((hH1 (r₁, r₂)).hasFDerivAt.comp_hasDerivAt θ hg1).deriv.trans (clm_prod_apply _ _)
  have heq_r : (fun t => H (t * cos θ, t * sin θ)) = fun t => g (t • hopf θ φ₁ φ₂) := by
    ext t; simp [H, hmk]
  have heq_θ : (fun β => H (r * cos β, r * sin β)) = fun β => g (r • hopf β φ₁ φ₂) := by
    ext β; simp [H, hmk]
  have hd_csθ : deriv (fun α => cos α * sin α *
      deriv (fun β => g (r • hopf β φ₁ φ₂)) α) θ =
      (cos θ ^ 2 - sin θ ^ 2) * deriv (fun β => g (r • hopf β φ₁ φ₂)) θ +
      cos θ * sin θ * deriv (fun α => deriv (fun β => g (r • hopf β φ₁ φ₂)) α) θ := by
    have hcs : HasDerivAt (fun α => cos α * sin α) (cos θ ^ 2 - sin θ ^ 2) θ :=
      ((hasDerivAt_cos θ).mul (hasDerivAt_sin θ)).congr_deriv (by ring)
    have h2 : ContDiff ℝ 2 (fun β => g (r • hopf β φ₁ φ₂)) := by
      rw [← heq_θ]
      exact hH.comp ((contDiff_const.mul contDiff_cos).prodMk (contDiff_const.mul contDiff_sin))
    have h1 : ContDiff ℝ 1 (deriv fun β => g (r • hopf β φ₁ φ₂)) := h2.iterate_deriv' 1 1
    exact (hcs.mul (h1.differentiable one_ne_zero θ).hasDerivAt).deriv
  have heq_φ1 : (fun α => F₁ (r₁ * cos α, r₁ * sin α)) = fun α => g (r • hopf θ α φ₂) := by
    ext α; simp [F₁, hmk, r₁, r₂]
  have heq_φ2 : (fun α => F₂ (r₂ * cos α, r₂ * sin α)) = fun α => g (r • hopf θ φ₁ α) := by
    ext α; simp [F₂, hmk, r₁, r₂]
  change r₁ ^ 2 * deriv (deriv u₁) r₁ + r₁ * deriv u₁ r₁ + _ = _ at hp₁
  change r₂ ^ 2 * deriv (deriv u₂) r₂ + r₂ * deriv u₂ r₂ + _ = _ at hp₂
  rw [hsh1, hsh2, heq_r, heq_θ] at hpH
  rw [heq_φ1, hF₁_r] at hp₁
  rw [heq_φ2, hF₂_r] at hp₂
  rw [hlap, hd_csθ]
  dsimp only [r₁, r₂] at hp₁ hp₂ ⊢
  have hcs : cos θ ^ 2 + sin θ ^ 2 = 1 := cos_sq_add_sin_sq θ
  field_simp [hcos, hsin]
  linear_combination
    (-r * sin θ ^ 2) * hp₁ +
    (-r * cos θ ^ 2) * hp₂ +
    (-r * cos θ ^ 2 * sin θ ^ 2) * hpH +
    (-2 * r ^ 2 * cos θ ^ 2 * sin θ ^ 2) * hHr +
    (-r * cos θ * sin θ * (cos θ ^ 2 - sin θ ^ 2)) * hHθ +
    (-r ^ 2 * cos θ * sin θ * (cos θ * dH₂ + sin θ * dH₁)) * hcs

/-! ### Integration over `S^3` and the 4D Pizzetti formula for biharmonic functions -/

private noncomputable def torusInt (g : E4 → ℝ) (r θ : ℝ) : ℝ :=
  ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π), g (r • hopf θ φ₁ φ₂)

private noncomputable def sphereInt (g : E4 → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ * torusInt g r θ

private theorem continuous_double_torus {E : Type*} [TopologicalSpace E]
    {f : E × (ℝ × ℝ) → ℝ} (hf : Continuous f) :
    Continuous (fun e : E => ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
      f (e, (φ₁, φ₂))) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun e φ₁ => ∫ φ₂ in (0 : ℝ)..(2 * π), f (e, (φ₁, φ₂)))
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q : E × ℝ => fun φ₂ => f (q.1, (q.2, φ₂)))
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      0 (2 * π))
    0 (2 * π)

private theorem hasDerivAt_param_int {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b p₀ : ℝ) :
    HasDerivAt (fun p => ∫ x in a..b, f (p, x))
      (∫ x in a..b, deriv (fun p => f (p, x)) p₀) p₀ := by
  have hf'c : Continuous (fun q : ℝ × ℝ => deriv (fun p => f (p, q.2)) q.1) :=
    continuous_deriv_fst hf
  have hKc : IsCompact (Metric.closedBall p₀ 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall p₀ 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hf'c.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds p₀ zero_lt_one)
    (Eventually.of_forall fun p =>
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hf'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x hx p hp =>
      hM (p, x) ⟨Metric.ball_subset_closedBall hp, Set.uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ p _ =>
      ((hf.differentiable one_ne_zero (p, x)).hasFDerivAt.comp_hasDerivAt p
        (hasDerivAt_pair (hasDerivAt_id p) (hasDerivAt_const p x))).congr_deriv
        (deriv_fst_eq (hf.differentiable one_ne_zero) p x).symm)).2

private theorem hasDerivAt_torus_int {f : ℝ × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (p₀ : ℝ) :
    HasDerivAt
      (fun p => ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π), f (p, (φ₁, φ₂)))
      (∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
        deriv (fun p => f (p, (φ₁, φ₂))) p₀) p₀ := by
  have hf'c : Continuous (fun q : ℝ × (ℝ × ℝ) => deriv (fun p => f (p, q.2)) q.1) :=
    continuous_deriv_fst hf
  have hKc : IsCompact (Metric.closedBall p₀ 1 ×ˢ
      (Set.uIcc (0 : ℝ) (2 * π) ×ˢ Set.uIcc (0 : ℝ) (2 * π))) :=
    (isCompact_closedBall p₀ 1).prod (isCompact_uIcc.prod isCompact_uIcc)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hf'c.continuousOn
  have hc1 : ∀ p : ℝ, Continuous (fun φ₁ => ∫ φ₂ in (0 : ℝ)..(2 * π), f (p, (φ₁, φ₂))) :=
    fun p => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun φ₁ φ₂ => f (p, (φ₁, φ₂)))
      (hf.continuous.comp (continuous_const.prodMk continuous_id)) 0 (2 * π)
  have hc1' : Continuous (fun φ₁ => ∫ φ₂ in (0 : ℝ)..(2 * π),
      deriv (fun p => f (p, (φ₁, φ₂))) p₀) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun φ₁ φ₂ => deriv (fun p => f (p, (φ₁, φ₂))) p₀)
      (hf'c.comp (continuous_const.prodMk continuous_id)) 0 (2 * π)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds p₀ zero_lt_one)
    (Eventually.of_forall fun p => (hc1 p).aestronglyMeasurable)
    ((hc1 p₀).intervalIntegrable 0 (2 * π)) hc1'.aestronglyMeasurable
    (Eventually.of_forall fun φ₁ hφ₁ p hp =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun φ₂ hφ₂ =>
        hM (p, (φ₁, φ₂)) ⟨Metric.ball_subset_closedBall hp,
          ⟨Set.uIoc_subset_uIcc hφ₁, Set.uIoc_subset_uIcc hφ₂⟩⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun φ₁ _ p _ =>
      hasDerivAt_param_int
        (hf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) 0 (2 * π) p)).2

private theorem hasDerivAt_sphere_int {f : ℝ × (ℝ × (ℝ × ℝ)) → ℝ}
    (hf : ContDiff ℝ 1 f) (r₀ : ℝ) :
    HasDerivAt
      (fun r => ∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ *
        ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π), f (r, (θ, (φ₁, φ₂))))
      (∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ *
        ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
          deriv (fun r => f (r, (θ, (φ₁, φ₂)))) r₀) r₀ := by
  have hf'c : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => deriv (fun r => f (r, q.2)) q.1) :=
    continuous_deriv_fst hf
  have hKc : IsCompact (Metric.closedBall r₀ 1 ×ˢ (Set.uIcc (0 : ℝ) (π / 2) ×ˢ
      (Set.uIcc (0 : ℝ) (2 * π) ×ˢ Set.uIcc (0 : ℝ) (2 * π)))) :=
    (isCompact_closedBall r₀ 1).prod (isCompact_uIcc.prod (isCompact_uIcc.prod isCompact_uIcc))
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hf'c.continuousOn
  have hc2 : ∀ r : ℝ, Continuous (fun θ => cos θ * sin θ *
      ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π), f (r, (θ, (φ₁, φ₂)))) :=
    fun r => (continuous_cos.mul continuous_sin).mul
      (continuous_double_torus (hf.continuous.comp (continuous_const.prodMk continuous_id)))
  have hc2' : Continuous (fun θ => cos θ * sin θ *
      ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
        deriv (fun r => f (r, (θ, (φ₁, φ₂)))) r₀) :=
    (continuous_cos.mul continuous_sin).mul
      (continuous_double_torus (hf'c.comp (continuous_const.prodMk continuous_id)))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r₀ zero_lt_one)
    (Eventually.of_forall fun r => (hc2 r).aestronglyMeasurable)
    ((hc2 r₀).intervalIntegrable 0 (π / 2)) hc2'.aestronglyMeasurable
    (Eventually.of_forall fun θ hθ r hr => by
      rw [norm_mul]
      have hcs1 : ‖cos θ * sin θ‖ ≤ 1 := by
        rw [norm_mul]; exact mul_le_one₀ (abs_cos_le_one θ) (abs_nonneg _) (abs_sin_le_one θ)
      have hib : ‖∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
          deriv (fun s => f (s, (θ, (φ₁, φ₂)))) r‖ ≤ M * |2 * π - 0| * |2 * π - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun φ₁ hφ₁ =>
          intervalIntegral.norm_integral_le_of_norm_le_const fun φ₂ hφ₂ =>
            hM (r, (θ, (φ₁, φ₂))) ⟨Metric.ball_subset_closedBall hr,
              ⟨Set.uIoc_subset_uIcc hθ, ⟨Set.uIoc_subset_uIcc hφ₁, Set.uIoc_subset_uIcc hφ₂⟩⟩⟩
      exact (mul_le_mul hcs1 hib (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ r _ =>
      (hasDerivAt_torus_int
        (hf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) r).const_mul
        (cos θ * sin θ))).2

private theorem periodic_snd_deriv_integral_zero {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : ∀ t : ℝ, h (t + 2 * π) = h t) :
    (∫ t in (0 : ℝ)..(2 * π), deriv (deriv h) t) = 0 := by
  have hd1 : ContDiff ℝ 1 (deriv h) := hh.iterate_deriv' 1 1
  have hd2 : Continuous (deriv (deriv h)) := (hh.iterate_deriv' 0 2).continuous
  have hdper : deriv h (2 * π) = deriv h 0 := by
    have := deriv_comp_add_const h (2 * π) 0
    rw [show (fun x => h (x + 2 * π)) = h from funext hper, zero_add] at this
    exact this.symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hd1.differentiable one_ne_zero t).hasDerivAt)
    (hd2.intervalIntegrable 0 (2 * π)), hdper, sub_self]

private theorem contDiff_hopf_eval {g : E4 → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun p : ℝ × (ℝ × (ℝ × ℝ)) => g (p.1 • hopf p.2.1 p.2.2.1 p.2.2.2)) := by
  have hθ : ContDiff ℝ 2 (fun p : ℝ × (ℝ × (ℝ × ℝ)) => p.2.1) := contDiff_fst.comp contDiff_snd
  have h1 : ContDiff ℝ 2 (fun p : ℝ × (ℝ × (ℝ × ℝ)) => p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ 2 (fun p : ℝ × (ℝ × (ℝ × ℝ)) => p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact hg.comp (contDiff_fst.smul (contDiff_mk4
    ((contDiff_cos.comp hθ).mul (contDiff_cos.comp h1))
    ((contDiff_cos.comp hθ).mul (contDiff_sin.comp h1))
    ((contDiff_sin.comp hθ).mul (contDiff_cos.comp h2))
    ((contDiff_sin.comp hθ).mul (contDiff_sin.comp h2))))

private theorem contDiff_laplacian {k : ℕ} {u : E4 → ℝ} (hu : ContDiff ℝ (↑(k + 2)) u) :
    ContDiff ℝ (↑k) (laplacian u) := by
  unfold laplacian
  refine ContDiff.sum fun i _ => ?_
  have h2 : ContDiff ℝ (↑(k + 2)) (fun p : ℝ × E4 => u (p.2 + p.1 • e4 i)) :=
    hu.comp (contDiff_snd.add (contDiff_fst.smul contDiff_const))
  have h1 : ContDiff ℝ (↑(k + 1)) (fun p : ℝ × E4 => deriv (fun t => u (p.2 + t • e4 i)) p.1) :=
    contDiff_deriv_fst h2 (by omega)
  have h0 : ContDiff ℝ (↑k)
      (fun p : ℝ × E4 => deriv (fun s => deriv (fun t => u (p.2 + t • e4 i)) s) p.1) :=
    contDiff_deriv_fst h1 (by omega)
  simp_rw [iteratedDeriv_two_eq]
  exact h0.comp (contDiff_const.prodMk contDiff_id)

private theorem split_torus_int {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π), (u (φ₁, φ₂) + v (φ₁, φ₂))) =
      (∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π), u (φ₁, φ₂)) +
      (∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π), v (φ₁, φ₂)) := by
  have hi : ∀ (w : ℝ × ℝ → ℝ), Continuous w →
      (∀ φ₁, IntervalIntegrable (fun φ₂ => w (φ₁, φ₂)) volume 0 (2 * π)) ∧
      IntervalIntegrable (fun φ₁ => ∫ φ₂ in (0 : ℝ)..(2 * π), w (φ₁, φ₂)) volume 0 (2 * π) :=
    fun w hw => ⟨fun φ₁ => (hw.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _,
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun φ₁ φ₂ => w (φ₁, φ₂)) hw 0 (2 * π)).intervalIntegrable _ _⟩
  simp_rw [intervalIntegral.integral_add ((hi u hu).1 _) ((hi v hv).1 _)]
  exact intervalIntegral.integral_add (hi u hu).2 (hi v hv).2

private theorem continuous_deriv2_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (↑(2 : ℕ)) f) :
    Continuous (fun q : ℝ × ℝ => deriv (fun ψ => deriv (fun α => f (q.1, α)) ψ) q.2) :=
  (continuous_deriv_fst (contDiff_deriv_fst
    (hf.comp (contDiff_snd.prodMk contDiff_fst)) le_rfl)).comp continuous_swap

/-- The 4D spherical-mean ODE: `d/dr (r³ S_g'(r)) = r³ S_{Δg}(r)` for every `g ∈ C^2(ℝ^4)`. -/
private theorem hasDerivAt_r3_sphereInt_deriv {g : E4 → ℝ} (hg : ContDiff ℝ 2 g) :
    ∃ Sg' : ℝ → ℝ, (∀ r : ℝ, HasDerivAt (sphereInt g) (Sg' r) r) ∧
      ∀ r : ℝ, HasDerivAt (fun s => s ^ 3 * Sg' s) (r ^ 3 * sphereInt (laplacian g) r) r := by
  have hE : ContDiff ℝ (↑(2 : ℕ))
      (fun p : ℝ × (ℝ × (ℝ × ℝ)) => g (p.1 • hopf p.2.1 p.2.2.1 p.2.2.2)) :=
    contDiff_hopf_eval hg
  have hE' : ContDiff ℝ (↑(1 : ℕ)) (fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
      deriv (fun t => g (t • hopf p.2.1 p.2.2.1 p.2.2.2)) p.1) :=
    contDiff_deriv_fst hE le_rfl
  have hE''c : Continuous (fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
      deriv (fun s => deriv (fun t => g (t • hopf p.2.1 p.2.2.1 p.2.2.2)) s) p.1) :=
    continuous_deriv_fst hE'
  let Sg' : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ *
    ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
      deriv (fun t => g (t • hopf θ φ₁ φ₂)) r
  let Sg'' : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ *
    ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
      deriv (fun s => deriv (fun t => g (t • hopf θ φ₁ φ₂)) s) r
  refine ⟨Sg', hasDerivAt_sphere_int (hE.of_le one_le_two), fun r => ?_⟩
  have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  refine (hp3.mul (hasDerivAt_sphere_int hE' r)).congr_deriv ?_
  have hEθ : ContDiff ℝ (↑(2 : ℕ))
      (fun p : ℝ × (ℝ × ℝ) => g (r • hopf p.1 p.2.1 p.2.2)) :=
    hE.comp (contDiff_const.prodMk contDiff_id)
  have hKθ : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) =>
      cos p.1 * sin p.1 * deriv (fun β => g (r • hopf β p.2.1 p.2.2)) p.1) :=
    ((contDiff_cos.comp contDiff_fst).mul (contDiff_sin.comp contDiff_fst)).mul
      (contDiff_deriv_fst hEθ le_rfl)
  have hKθ'c : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      deriv (fun α => cos α * sin α * deriv (fun β => g (r • hopf β p.2.1 p.2.2)) α) p.1) :=
    continuous_deriv_fst hKθ
  let W' : ℝ → ℝ := fun θ => ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
    deriv (fun α => cos α * sin α * deriv (fun β => g (r • hopf β φ₁ φ₂)) α) θ
  have hW'c : Continuous W' := continuous_double_torus hKθ'c
  have hW_int : (∫ θ in (0 : ℝ)..(π / 2), r * W' θ) = 0 := by
    let W : ℝ → ℝ := fun θ => ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
      cos θ * sin θ * deriv (fun β => g (r • hopf β φ₁ φ₂)) θ
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W)
        (fun θ _ => hasDerivAt_torus_int hKθ θ) (hW'c.intervalIntegrable 0 (π / 2))]
    simp [W]
  let g1 : ℝ → ℝ := fun θ => cos θ * sin θ *
    ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
      deriv (fun t => g (t • hopf θ φ₁ φ₂)) r
  let g2 : ℝ → ℝ := fun θ => cos θ * sin θ *
    ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
      deriv (fun s => deriv (fun t => g (t • hopf θ φ₁ φ₂)) s) r
  have hθ_open : ∀ θ ∈ Set.Ioo (0 : ℝ) (π / 2),
      3 * r ^ 2 * g1 θ + r ^ 3 * g2 θ + r * W' θ =
        r ^ 3 * (cos θ * sin θ * torusInt (laplacian g) r θ) := by
    intro θ hθ
    have hcos : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2⟩).ne'
    have hsin : sin θ ≠ 0 := (sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [pi_pos, hθ.2]⟩).ne'
    have hφ1_zero : ∀ φ₂ : ℝ, (∫ φ₁ in (0 : ℝ)..(2 * π),
        deriv (fun ψ => deriv (fun α => g (r • hopf θ α φ₂)) ψ) φ₁) = 0 := fun φ₂ =>
      periodic_snd_deriv_integral_zero
        (hE.comp (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))))
        (fun t => by simp [hopf, cos_add_two_pi, sin_add_two_pi])
    have hφ2_zero : ∀ φ₁ : ℝ, (∫ φ₂ in (0 : ℝ)..(2 * π),
        deriv (fun ψ => deriv (fun α => g (r • hopf θ φ₁ α)) ψ) φ₂) = 0 := fun φ₁ =>
      periodic_snd_deriv_integral_zero
        (hE.comp (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))))
        (fun t => by simp [hopf, cos_add_two_pi, sin_add_two_pi])
    have hslice : ContDiff ℝ (↑(2 : ℕ)) (fun q : ℝ × ℝ => g (r • hopf θ q.1 q.2)) :=
      hE.comp ((contDiff_const (c := r)).prodMk ((contDiff_const (c := θ)).prodMk contDiff_id))
    have hc_C1 : Continuous (fun q : ℝ × ℝ =>
        deriv (fun ψ => deriv (fun α => g (r • hopf θ α q.2)) ψ) q.1) :=
      continuous_deriv_fst (contDiff_deriv_fst (m := 1) hslice le_rfl)
    have hc_C2 : Continuous (fun q : ℝ × ℝ =>
        deriv (fun ψ => deriv (fun α => g (r • hopf θ q.1 α)) ψ) q.2) :=
      continuous_deriv2_snd hslice
    have hc_r1 : Continuous (fun q : ℝ × ℝ =>
        3 * r ^ 2 * deriv (fun t => g (t • hopf θ q.1 q.2)) r) :=
      (hE'.continuous.comp (Continuous.prodMk_right r |>.comp
        (Continuous.prodMk_right θ))).const_mul (3 * r ^ 2)
    have hc_r2 : Continuous (fun q : ℝ × ℝ =>
        r ^ 3 * deriv (fun s => deriv (fun t => g (t • hopf θ q.1 q.2)) s) r) :=
      (hE''c.comp (Continuous.prodMk_right r |>.comp
        (Continuous.prodMk_right θ))).const_mul (r ^ 3)
    have hc_A : Continuous (fun q : ℝ × ℝ => (cos θ * sin θ) *
        (r ^ 3 * deriv (fun s => deriv (fun t => g (t • hopf θ q.1 q.2)) s) r +
         3 * r ^ 2 * deriv (fun t => g (t • hopf θ q.1 q.2)) r)) :=
      (hc_r2.add hc_r1).const_mul (cos θ * sin θ)
    have hc_B : Continuous (fun q : ℝ × ℝ => r * deriv (fun α => cos α * sin α *
        deriv (fun β => g (r • hopf β q.1 q.2)) α) θ) :=
      (hKθ'c.comp (Continuous.prodMk_right θ)).const_mul r
    have hc_D1 : Continuous (fun q : ℝ × ℝ => (r * sin θ / cos θ) *
        deriv (fun ψ => deriv (fun α => g (r • hopf θ α q.2)) ψ) q.1) :=
      hc_C1.const_mul (r * sin θ / cos θ)
    have hc_D2 : Continuous (fun q : ℝ × ℝ => (r * cos θ / sin θ) *
        deriv (fun ψ => deriv (fun α => g (r • hopf θ q.1 α)) ψ) q.2) :=
      hc_C2.const_mul (r * cos θ / sin θ)
    have hd1_zero : (∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
        (r * sin θ / cos θ) *
          deriv (fun ψ => deriv (fun α => g (r • hopf θ α φ₂)) ψ) φ₁) = 0 := by
      let k1 : ℝ → ℝ → ℝ := fun φ₁ φ₂ =>
        deriv (fun ψ => deriv (fun α => g (r • hopf θ α φ₂)) ψ) φ₁
      have hk1 : Continuous (Function.uncurry k1) := hc_C1
      have hswap : (∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π), k1 φ₁ φ₂) =
          ∫ φ₂ in (0 : ℝ)..(2 * π), ∫ φ₁ in (0 : ℝ)..(2 * π), k1 φ₁ φ₂ := by
        have hFub : MeasureTheory.Integrable (Function.uncurry k1)
            ((volume.restrict (Set.Ioc 0 (2 * π))).prod
              (volume.restrict (Set.Ioc 0 (2 * π)))) := by
          rw [MeasureTheory.Measure.prod_restrict]
          exact (hk1.continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * π by positivity)]
        exact MeasureTheory.integral_integral_swap hFub
      simp_rw [intervalIntegral.integral_const_mul]
      rw [show (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
            deriv (fun ψ => deriv (fun α => g (r • hopf θ α y)) ψ) x) =
          ∫ φ₂ in (0 : ℝ)..(2 * π), ∫ φ₁ in (0 : ℝ)..(2 * π), k1 φ₁ φ₂ from hswap]
      simp [k1, hφ1_zero]
    have hd2_zero : (∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
        (r * cos θ / sin θ) *
          deriv (fun ψ => deriv (fun α => g (r • hopf θ φ₁ α)) ψ) φ₂) = 0 := by
      simp [intervalIntegral.integral_const_mul, hφ2_zero]
    have hrhs : r ^ 3 * (cos θ * sin θ * torusInt (laplacian g) r θ) =
        ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π),
          r ^ 3 * (cos θ * sin θ) * laplacian g (r • hopf θ φ₁ φ₂) := by
      simp only [torusInt, ← mul_assoc, intervalIntegral.integral_const_mul]
    rw [hrhs]
    simp_rw [hopf_laplacian hg hcos hsin]
    have hsp1 := split_torus_int ((hc_A.add hc_B).add hc_D1) hc_D2
    have hsp2 := split_torus_int (hc_A.add hc_B) hc_D1
    have hsp3 := split_torus_int hc_A hc_B
    have hsp4 := split_torus_int hc_r2 hc_r1
    dsimp only [Pi.add_apply] at hsp1 hsp2 hsp3 hsp4
    rw [hsp1, hsp2, hsp3, hd1_zero, hd2_zero, add_zero, add_zero]
    simp only [g1, g2, W', intervalIntegral.integral_const_mul]
    rw [hsp4]
    simp only [intervalIntegral.integral_const_mul]; ring
  have hint_eq : (∫ θ in (0 : ℝ)..(π / 2), (3 * r ^ 2 * g1 θ + r ^ 3 * g2 θ + r * W' θ)) =
      ∫ θ in (0 : ℝ)..(π / 2), r ^ 3 * (cos θ * sin θ * torusInt (laplacian g) r θ) :=
    intervalIntegral.integral_congr_ae (by
      have h0 : ({(0 : ℝ), π / 2} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
        rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
      filter_upwards [h0] with θ hθ hθI
      rw [Set.uIoc_of_le (by positivity)] at hθI
      exact hθ_open θ ⟨lt_of_le_of_ne hθI.1.le fun h => hθ (Or.inl h.symm),
        lt_of_le_of_ne hθI.2 fun h => hθ (Or.inr h)⟩)
  have hg1c : Continuous g1 := (continuous_cos.mul continuous_sin).mul
    (continuous_double_torus (hE'.continuous.comp (continuous_const.prodMk continuous_id)))
  have hg2c : Continuous g2 := (continuous_cos.mul continuous_sin).mul
    (continuous_double_torus (hE''c.comp (continuous_const.prodMk continuous_id)))
  have hi1 : IntervalIntegrable (fun θ => 3 * r ^ 2 * g1 θ) volume 0 (π / 2) :=
    (hg1c.const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => r ^ 3 * g2 θ) volume 0 (π / 2) :=
    (hg2c.const_mul _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ => r * W' θ) volume 0 (π / 2) :=
    (hW'c.const_mul r).intervalIntegrable _ _
  have hi12 : IntervalIntegrable (fun θ => 3 * r ^ 2 * g1 θ + r ^ 3 * g2 θ) volume 0 (π / 2) :=
    hi1.add hi2
  rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
    hW_int, add_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_eq
  exact hint_eq

private theorem eq_of_hasDerivAt_zero_pos {f f' : ℝ → ℝ} (hd : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (h0 : ∀ t : ℝ, 0 < t → f' t = 0) {r : ℝ} (hr : 0 ≤ r) : f r = f 0 := by
  rcases eq_or_lt_of_le hr with rfl | hrp
  · rfl
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hrp
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => hd t)
    rw [h0 ξ hξ.1] at hslope
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hrp.ne'))

private theorem sphereInt_zero (g : E4 → ℝ) : sphereInt g 0 = 2 * π ^ 2 * g 0 := by
  have hcs : (∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ) = 1 / 2 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (π / 2),
        HasDerivAt (fun α => (1 / 2 : ℝ) * sin α ^ 2) (cos θ * sin θ) θ := fun θ _ =>
      (((hasDerivAt_sin θ).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_cos.mul continuous_sin).intervalIntegrable _ _)]
    simp
  simp only [sphereInt, torusInt, zero_smul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  simp_rw [← mul_assoc, intervalIntegral.integral_mul_const, hcs]; ring

private theorem sphereInt_of_harmonic {h : E4 → ℝ} (hh : ContDiff ℝ 2 h)
    (hlap : ∀ x : E4, laplacian h x = 0) {r : ℝ} (hr : 0 ≤ r) :
    sphereInt h r = 2 * π ^ 2 * h 0 := by
  obtain ⟨Sh', hSh1, hSh2⟩ := hasDerivAt_r3_sphereInt_deriv hh
  have hzero : ∀ s : ℝ, s ^ 3 * Sh' s = 0 := fun s => by
    have hc : ∀ t : ℝ, HasDerivAt (fun x => x ^ 3 * Sh' x) 0 t := fun t => by
      simpa [sphereInt, torusInt, hlap] using hSh2 t
    simpa using is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt)
      (fun t => (hc t).deriv) s 0
  rw [eq_of_hasDerivAt_zero_pos hSh1
    (fun s hs => (mul_eq_zero.mp (hzero s)).resolve_left (pow_ne_zero 3 hs.ne')) hr, sphereInt_zero]

/-- Exact 4D Pizzetti formula for biharmonic functions:
`S_u(r) = 2 π² (u(0) + (Δu(0) / 8) r²)` for all `r ≥ 0`. -/
private theorem sphereInt_of_biharmonic {u : E4 → ℝ} (hu : ContDiff ℝ 4 u)
    (hbi : ∀ x : E4, laplacian (laplacian u) x = 0) {r : ℝ} (hr : 0 ≤ r) :
    sphereInt u r = 2 * π ^ 2 * (u 0 + laplacian u 0 / 8 * r ^ 2) := by
  have hlap2 : ContDiff ℝ 2 (laplacian u) := contDiff_laplacian (k := 2) hu
  obtain ⟨Su', hSu1, hSu2⟩ := hasDerivAt_r3_sphereInt_deriv (hu.of_le (by norm_num))
  set c : ℝ := 2 * π ^ 2 * laplacian u 0
  have hdiff : ∀ s : ℝ, HasDerivAt (fun x => x ^ 3 * Su' x - c / 4 * x ^ 4) 0 s := fun s => by
    have h1 := hSu2 s
    have hsc : s ^ 3 * sphereInt (laplacian u) s = s ^ 3 * c := by
      rcases lt_or_ge s 0 with hsn | hsp
      · -- Note `sphereInt g (-s) = sphereInt g s` by `(φ₁, φ₂) ↦ (φ₁ + π, φ₂ + π)`!
        have heven : sphereInt (laplacian u) s = sphereInt (laplacian u) (-s) := by
          have hsh : ∀ (f : ℝ → ℝ), (∀ t, f (t + 2 * π) = f t) → Continuous f →
              (∫ t in (0 : ℝ)..(2 * π), f (t + π)) = ∫ t in (0 : ℝ)..(2 * π), f t := by
            intro f hfp hfc
            rw [intervalIntegral.integral_comp_add_right]
            have h1 := (intervalIntegral.integral_add_adjacent_intervals
              (hfc.intervalIntegrable (μ := volume) 0 π)
              (hfc.intervalIntegrable (μ := volume) π (2 * π))).symm
            have h2 := (intervalIntegral.integral_add_adjacent_intervals
              (hfc.intervalIntegrable (μ := volume) π (2 * π))
              (hfc.intervalIntegrable (μ := volume) (2 * π) (2 * π + π))).symm
            have h3 : (∫ t in (2 * π)..(2 * π + π), f t) = ∫ t in (0 : ℝ)..π, f t := by
              have := intervalIntegral.integral_comp_add_right f (2 * π) (a := 0) (b := π)
              simp only [zero_add, add_comm π (2 * π), hfp] at this
              exact this.symm
            simp only [zero_add] at h2 ⊢
            linarith
          unfold sphereInt torusInt
          refine intervalIntegral.integral_congr fun θ _ => ?_
          congr 1
          have hneg : ∀ a b : ℝ, (-s) • hopf θ (a + π) (b + π) = s • hopf θ a b := fun a b => by
            ext i; fin_cases i <;> simp [hopf, mk4, cos_add_pi, sin_add_pi]
          simp_rw [← hneg]
          have hc_hopf : Continuous (fun q : ℝ × ℝ =>
              laplacian u ((-s) • hopf θ q.1 q.2)) := by
            have hmkc : Continuous (fun q : ℝ × ℝ => hopf θ q.1 q.2) := by
              simp_rw [hopf, mk4_eq_sum]
              exact ((((continuous_const.mul (continuous_cos.comp continuous_fst)).smul
                continuous_const).add
                ((continuous_const.mul (continuous_sin.comp continuous_fst)).smul
                  continuous_const)).add
                ((continuous_const.mul (continuous_cos.comp continuous_snd)).smul
                  continuous_const)).add
                ((continuous_const.mul (continuous_sin.comp continuous_snd)).smul
                  continuous_const)
            exact hlap2.continuous.comp (hmkc.const_smul (-s))
          have hstep1 : ∀ φ₁, (∫ φ₂ in (0 : ℝ)..(2 * π),
              laplacian u ((-s) • hopf θ (φ₁ + π) (φ₂ + π))) =
              ∫ φ₂ in (0 : ℝ)..(2 * π), laplacian u ((-s) • hopf θ (φ₁ + π) φ₂) := fun φ₁ =>
            hsh _ (fun t => by simp [hopf, cos_add_two_pi, sin_add_two_pi])
              (hc_hopf.comp (continuous_const.prodMk continuous_id))
          simp_rw [hstep1]
          exact hsh (fun φ₁ => ∫ φ₂ in (0 : ℝ)..(2 * π), laplacian u ((-s) • hopf θ φ₁ φ₂))
            (fun t => by simp [hopf, cos_add_two_pi, sin_add_two_pi])
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun φ₁ φ₂ => laplacian u ((-s) • hopf θ φ₁ φ₂)) hc_hopf 0 (2 * π))
        rw [heven, sphereInt_of_harmonic hlap2 hbi (by linarith)]
      · rw [sphereInt_of_harmonic hlap2 hbi hsp]
    rw [hsc] at h1
    have h2 : HasDerivAt (fun x : ℝ => c / 4 * x ^ 4) (s ^ 3 * c) s :=
      ((hasDerivAt_pow 4 s).const_mul (c / 4)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hr3 : ∀ s : ℝ, 0 < s → Su' s = c / 4 * s := fun s hs => by
    have h0 := is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt)
      (fun t => (hdiff t).deriv) s 0
    have h1 : s ^ 3 * Su' s = c / 4 * s ^ 4 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
        sub_zero] at h0
      exact sub_eq_zero.mp h0
    exact mul_left_cancel₀ (pow_ne_zero 3 hs.ne') (by rw [h1]; ring)
  have hGd : ∀ s : ℝ, HasDerivAt (fun x => sphereInt u x - c / 8 * x ^ 2)
      (Su' s - c / 4 * s) s := fun s =>
    (hSu1 s).sub (((hasDerivAt_pow 2 s).const_mul (c / 8)).congr_deriv (by ring))
  have hGeq := eq_of_hasDerivAt_zero_pos hGd (fun s hs => sub_eq_zero.mpr (hr3 s hs)) hr
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    sphereInt_zero, c] at hGeq
  linarith

private theorem three_sphere_relation {u : E4 → ℝ} (hu : ContDiff ℝ 4 u)
    (hbi : ∀ x : E4, laplacian (laplacian u) x = 0) :
    (5 / 8 : ℝ) * sphereInt u 1 + (3 / 8 : ℝ) * sphereInt u 3 - sphereInt u 2 = 0 := by
  rw [sphereInt_of_biharmonic hu hbi (by norm_num),
    sphereInt_of_biharmonic hu hbi (by norm_num),
    sphereInt_of_biharmonic hu hbi (by norm_num)]
  ring

private theorem continuous_hopf_eval {u : E4 → ℝ} (hu : Continuous u) (r : ℝ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => u (r • hopf p.1 p.2.1 p.2.2)) := by
  have hmk : Continuous (fun p : ℝ × (ℝ × ℝ) => hopf p.1 p.2.1 p.2.2) :=
    (contDiff_mk4 (k := (0 : WithTop ℕ∞))
      ((contDiff_cos.comp contDiff_fst).mul (contDiff_cos.comp (contDiff_fst.comp contDiff_snd)))
      ((contDiff_cos.comp contDiff_fst).mul (contDiff_sin.comp (contDiff_fst.comp contDiff_snd)))
      ((contDiff_sin.comp contDiff_fst).mul (contDiff_cos.comp (contDiff_snd.comp contDiff_snd)))
      ((contDiff_sin.comp contDiff_fst).mul
        (contDiff_sin.comp (contDiff_snd.comp contDiff_snd)))).continuous
  exact hu.comp (hmk.const_smul r)

private theorem continuous_single_torus {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun φ₁ : ℝ => ∫ φ₂ in (0 : ℝ)..(2 * π), f (φ₁, φ₂)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun φ₁ φ₂ => f (φ₁, φ₂)) hf 0 (2 * π)

private theorem abs_sphereInt_sub_le {u : E4 → ℝ} (hu : Continuous u) {r c B : ℝ}
    (hr0 : 0 ≤ r) (hbd : ∀ x : E4, ‖x‖ = r → |u x - c| ≤ B) :
    |sphereInt u r - 2 * π ^ 2 * c| ≤ 2 * π ^ 2 * B := by
  have huc := continuous_hopf_eval hu r
  have hconst : 2 * π ^ 2 * c = sphereInt (fun _ => c) r := by
    have := (sphereInt_zero (fun _ : E4 => c)).symm
    simpa [sphereInt, torusInt] using this
  have hsub : sphereInt u r - 2 * π ^ 2 * c = sphereInt (fun x => u x - c) r := by
    rw [hconst]; simp only [sphereInt, torusInt]
    have hc1 : ∀ θ φ₁, IntervalIntegrable (fun φ₂ => u (r • hopf θ φ₁ φ₂)) volume 0 (2 * π) :=
      fun θ φ₁ => (huc.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hc2 : ∀ θ, IntervalIntegrable
        (fun φ₁ => ∫ φ₂ in (0 : ℝ)..(2 * π), u (r • hopf θ φ₁ φ₂)) volume 0 (2 * π) :=
      fun θ => (continuous_single_torus
        (huc.comp (Continuous.prodMk_right θ))).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun θ => cos θ * sin θ *
        ∫ φ₁ in (0 : ℝ)..(2 * π), ∫ φ₂ in (0 : ℝ)..(2 * π), u (r • hopf θ φ₁ φ₂))
        volume 0 (π / 2) :=
      ((continuous_cos.mul continuous_sin).mul (continuous_double_torus huc)).intervalIntegrable _ _
    symm
    simp_rw [intervalIntegral.integral_sub (hc1 _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (hc2 _) intervalIntegrable_const, mul_sub]
    exact intervalIntegral.integral_sub hc3
      (((continuous_cos.mul continuous_sin).mul continuous_const).intervalIntegrable _ _)
  rw [hsub]
  have hBconst : 2 * π ^ 2 * B = ∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ * ((2 * π) ^ 2 * B) := by
    have := sphereInt_zero (fun _ : E4 => B)
    simp only [sphereInt, torusInt, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this.symm.trans (intervalIntegral.integral_congr fun θ _ => by ring)
  rw [hBconst, sphereInt, ← Real.norm_eq_abs]
  have hsubc := continuous_hopf_eval (u := fun x => u x - c) (hu.sub continuous_const) r
  refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans
    (intervalIntegral.integral_mono_on (by positivity)
      (((continuous_cos.mul continuous_sin).mul
        (continuous_double_torus hsubc)).norm.intervalIntegrable _ _)
      (((continuous_cos.mul continuous_sin).mul continuous_const).intervalIntegrable _ _)
      fun θ hθ => ?_)
  have hcs0 : 0 ≤ cos θ * sin θ :=
    mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩)
      (sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [pi_pos, hθ.2]⟩)
  rw [norm_mul, Real.norm_of_nonneg hcs0]
  refine mul_le_mul_of_nonneg_left ?_ hcs0
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun φ₁ _ =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun φ₂ _ => by
      rw [Real.norm_eq_abs]
      exact hbd _ (by rw [norm_smul, norm_hopf, mul_one, Real.norm_of_nonneg hr0])).trans_eq ?_
  rw [sub_zero, abs_of_nonneg (by positivity)]; ring

/-! ### Explicit radial biharmonic counterexample on the smooth annulus `{1/2 < ‖x‖ < 4} ⊂ ℝ^4` -/

private theorem radialLap {Φ Φ' Φ'' : ℝ → ℝ}
    (h1 : ∀ s > 0, HasDerivAt Φ (Φ' s) s) (h2 : ∀ s > 0, HasDerivAt Φ' (Φ'' s) s)
    {x : E4} (hx : x ≠ 0) :
    laplacian (fun y : E4 => Φ (‖y‖ ^ 2)) x = 8 * Φ' (‖x‖ ^ 2) + 4 * ‖x‖ ^ 2 * Φ'' (‖x‖ ^ 2) := by
  unfold laplacian
  have hcoord : ∀ i : Fin 4,
      iteratedDeriv 2 (fun t : ℝ => Φ (‖x + t • e4 i‖ ^ 2)) 0 =
        2 * Φ' (‖x‖ ^ 2) + 4 * (x i) ^ 2 * Φ'' (‖x‖ ^ 2) := fun i => by
    rw [iteratedDeriv_two_eq]
    let q : ℝ → ℝ := fun t => ‖x‖ ^ 2 + 2 * x i * t + t ^ 2
    have hq_eq : ∀ t : ℝ, ‖x + t • e4 i‖ ^ 2 = q t := fun t => by
      rw [norm_add_sq_real, norm_smul, show ‖e4 i‖ = 1 by simp [e4], mul_one,
        Real.norm_eq_abs, sq_abs, inner_smul_right]
      have hin : @inner ℝ E4 _ x (e4 i) = x i := by simp [e4, PiLp.inner_apply]
      rw [hin]; dsimp only [q]; ring
    have hq0 : 0 < q 0 := by simp [q, hx]
    have hq_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q t :=
      (((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_pow 2)).continuousAt.eventually (lt_mem_nhds hq0))
    have hqd : ∀ t : ℝ, HasDerivAt q (2 * x i + 2 * t) t := fun t => by
      have ha := ((hasDerivAt_id t).const_mul (2 * x i)).const_add (‖x‖ ^ 2)
      exact (ha.add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hd1 : (fun t => deriv (fun s => Φ (‖x + s • e4 i‖ ^ 2)) t) =ᶠ[𝓝 0]
        fun t => Φ' (q t) * (2 * x i + 2 * t) := by
      filter_upwards [hq_pos] with t ht
      simp_rw [hq_eq]; exact ((h1 (q t) ht).comp t (hqd t)).deriv
    rw [hd1.deriv_eq]
    have hlin : HasDerivAt (fun t : ℝ => 2 * x i + 2 * t) 2 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x i)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t => Φ' (q t) * (2 * x i + 2 * t)) _ 0 :=
      ((h2 (q 0) hq0).comp 0 (hqd 0)).mul hlin
    rw [hd2.deriv]; dsimp only [Function.comp_apply, q]; ring
  change (∑ i : Fin 4, iteratedDeriv 2 (fun t => Φ (‖x + t • e4 i‖ ^ 2)) 0) = _
  simp only [hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, show (∑ i : Fin 4, (x i) ^ 2) = ‖x‖ ^ 2 by
    simp [EuclideanSpace.norm_sq_eq]]
  ring

private noncomputable def coeffA : ℝ := 135 * Real.log 3 - 320 * Real.log 2
private noncomputable def coeffB : ℝ := 32 * Real.log 2 - 27 * Real.log 3
private noncomputable def coeffC : ℝ := 36 * (8 * Real.log 2 - 3 * Real.log 3)

private noncomputable def profile (s : ℝ) : ℝ :=
  coeffA + coeffB * s + coeffC / s + 60 * Real.log s

private noncomputable def psi4 (x : E4) : ℝ := profile (‖x‖ ^ 2)

private theorem profile_roots : profile 1 = 0 ∧ profile 4 = 0 ∧ profile 9 = 0 := by
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hl9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; ring
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [profile, coeffA, coeffB, coeffC, Real.log_one, hl4, hl9] <;> ring

private theorem profile_half_pos : 0 < profile (1 / 2) := by
  have hlt : Real.log 3 < 2 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    norm_num at h; linarith
  have hval : profile (1 / 2) = 212 * Real.log 2 - 189 / 2 * Real.log 3 := by
    simp only [profile, coeffA, coeffB, coeffC, one_div, Real.log_inv]; ring
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private theorem psi4_laplacian {x : E4} (hx : x ≠ 0) :
    laplacian psi4 x = 8 * coeffB + 240 / ‖x‖ ^ 2 := by
  have h1 : ∀ s > 0, HasDerivAt profile (coeffB - coeffC / s ^ 2 + 60 / s) s := fun s hs => by
    unfold profile
    have ha := ((hasDerivAt_id s).const_mul coeffB).const_add coeffA
    have hb : HasDerivAt (fun t => coeffC / t) (-coeffC / s ^ 2) s := by
      simp_rw [div_eq_mul_inv]
      exact ((hasDerivAt_inv hs.ne').const_mul coeffC).congr_deriv (by field_simp [hs.ne'])
    have hc : HasDerivAt (fun t => 60 * Real.log t) (60 / s) s :=
      ((Real.hasDerivAt_log hs.ne').const_mul 60).congr_deriv (by ring)
    exact ((ha.add hb).add hc).congr_deriv (by ring)
  have h2 : ∀ s > 0, HasDerivAt (fun t => coeffB - coeffC / t ^ 2 + 60 / t)
      (2 * coeffC / s ^ 3 - 60 / s ^ 2) s := fun s hs => by
    have hb : HasDerivAt (fun t : ℝ => coeffC / t ^ 2) (-2 * coeffC / s ^ 3) s := by
      simp_rw [div_eq_mul_inv]
      exact (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs.ne')).const_mul coeffC).congr_deriv
        (by field_simp [hs.ne']; ring)
    have hc : HasDerivAt (fun t : ℝ => 60 / t) (-60 / s ^ 2) s := by
      simp_rw [div_eq_mul_inv]
      exact ((hasDerivAt_inv hs.ne').const_mul 60).congr_deriv (by field_simp [hs.ne'])
    exact (((hasDerivAt_const s coeffB).sub hb).add hc).congr_deriv (by ring)
  have hr := radialLap h1 h2 hx
  change laplacian psi4 x = _ at hr; rw [hr]
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  field_simp [hs]; ring

private theorem psi4_biharmonic {x : E4} (hx : x ≠ 0) :
    laplacian (laplacian psi4) x = 0 := by
  let ψ₁ : ℝ → ℝ := fun s => 8 * coeffB + 240 / s
  have hloc : laplacian psi4 =ᶠ[𝓝 x] fun y : E4 => ψ₁ (‖y‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy; exact psi4_laplacian hy
  have hlap_eq : laplacian (laplacian psi4) x = laplacian (fun y : E4 => ψ₁ (‖y‖ ^ 2)) x := by
    unfold laplacian
    refine Finset.sum_congr rfl fun i _ => Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
    have hca : ContinuousAt (fun t : ℝ => x + t • e4 i) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hx0 : x + (0 : ℝ) • e4 i = x := by simp
    exact hca.tendsto (hx0.symm ▸ hloc)
  rw [hlap_eq]
  have h1 : ∀ s > 0, HasDerivAt ψ₁ (-240 / s ^ 2) s := fun s hs => by
    have hb : HasDerivAt (fun t : ℝ => 240 / t) (-240 / s ^ 2) s := by
      simp_rw [div_eq_mul_inv]
      exact ((hasDerivAt_inv hs.ne').const_mul 240).congr_deriv (by field_simp [hs.ne'])
    exact ((hasDerivAt_const s (8 * coeffB)).add hb).congr_deriv (by ring)
  have h2 : ∀ s > 0, HasDerivAt (fun t : ℝ => -240 / t ^ 2) (480 / s ^ 3) s := fun s hs => by
    simp_rw [div_eq_mul_inv]
    exact (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs.ne')).const_mul (-240)).congr_deriv
      (by field_simp [hs.ne']; ring)
  rw [radialLap h1 h2 hx]
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  field_simp [hs]; ring

private theorem psi4_contDiffOn : ContDiffOn ℝ (↑(⊤ : ℕ∞)) psi4 {x : E4 | x ≠ 0} := by
  have hns : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : E4 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  exact (((contDiffOn_const.add (contDiffOn_const.mul hns.contDiffOn)).add
    (contDiffOn_const.div hns.contDiffOn fun x hx =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).add
    (contDiffOn_const.mul (hns.contDiffOn.log fun x hx =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))))

/-! ### The smooth bounded connected annulus `Ω = {x ∈ ℝ^4 | 1/2 < ‖x‖ ∧ ‖x‖ < 4}` -/

private noncomputable def rho4 (x : E4) : ℝ := (‖x‖ ^ 2 - 1 / 4) * (‖x‖ ^ 2 - 16)

private def annulus4 : Set E4 := {x : E4 | 1 / 2 < ‖x‖ ∧ ‖x‖ < 4}

private theorem closure_annulus4 : closure annulus4 = {x : E4 | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4} := by
  refine Set.Subset.antisymm (closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))) ?_
  rintro x ⟨h1, h2⟩
  have hx0 : 0 < ‖x‖ := by linarith
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  set δ : ℝ := min (1 / 2) (ε / (5 * ‖x‖))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  let t : ℝ := 1 - δ + δ * (2 / ‖x‖)
  have ht0 : 0 < t := add_pos (by linarith) (mul_pos hδ0 (div_pos (by norm_num) hx0))
  refine ⟨t • x, ?_, ?_⟩
  · have hnt : ‖t • x‖ = (1 - δ) * ‖x‖ + 2 * δ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]; dsimp only [t]; field_simp [hx0.ne']
    exact ⟨by rw [hnt]; nlinarith, by rw [hnt]; nlinarith⟩
  · have hsub : x - t • x = (δ * (1 - 2 / ‖x‖)) • x := by
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, t]; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ0, mul_assoc]
    have hbd : |1 - 2 / ‖x‖| * ‖x‖ = |‖x‖ - 2| := by
      have h1 : |1 - 2 / ‖x‖| * |‖x‖| = |(1 - 2 / ‖x‖) * ‖x‖| := (abs_mul _ _).symm
      rw [abs_of_pos hx0] at h1
      exact h1.trans (by congr 1; field_simp [hx0.ne'])
    rw [hbd]
    have hmul : δ * |‖x‖ - 2| ≤ (ε / (5 * ‖x‖)) * 2 :=
      mul_le_mul (min_le_right _ _) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) (by positivity)
    refine lt_of_le_of_lt hmul ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hε hx0]

private theorem annulus4_properties :
    IsOpen annulus4 ∧ IsConnected annulus4 ∧ Bornology.IsBounded annulus4 ∧
      HasSmoothBoundary annulus4 := by
  have hopen : IsOpen annulus4 :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hbdd : Bornology.IsBounded annulus4 :=
    (Metric.isBounded_ball (x := (0 : E4)) (r := 4)).subset fun y hy => by
      simpa [dist_eq_norm] using hy.2
  have hcirc : ∀ (a b : E4), ‖a‖ = 1 → ‖b‖ = 1 → @inner ℝ E4 _ a b = 0 →
      ∀ r : ℝ, 1 / 2 < r → r < 4 → JoinedIn annulus4 (r • a) (r • b) := by
    intro a b ha hb hab r hr1 hr2
    have hcf : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        r • (cos (π / 2 * t.1) • a + sin (π / 2 * t.1) • b)) := by
      have h1 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => cos (π / 2 * t.1)) :=
        continuous_cos.comp (continuous_const.mul continuous_subtype_val)
      have h2 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => sin (π / 2 * t.1)) :=
        continuous_sin.comp (continuous_const.mul continuous_subtype_val)
      exact ((h1.smul continuous_const).add (h2.smul continuous_const)).const_smul r
    refine ⟨{
      toFun := fun t : Set.Icc (0 : ℝ) 1 =>
        r • (cos (π / 2 * t.1) • a + sin (π / 2 * t.1) • b)
      continuous_toFun := hcf
      source' := by simp
      target' := by simp }, fun t => ?_⟩
    have hsq : ‖cos (π / 2 * t.1) • a + sin (π / 2 * t.1) • b‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hab, mul_zero, mul_zero, mul_zero, add_zero, ha, hb, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, cos_sq_add_sin_sq]
    have h1 : ‖cos (π / 2 * t.1) • a + sin (π / 2 * t.1) • b‖ = 1 := by
      nlinarith [norm_nonneg (cos (π / 2 * t.1) • a + sin (π / 2 * t.1) • b)]
    have hn : ‖r • (cos (π / 2 * t.1) • a + sin (π / 2 * t.1) • b)‖ = r := by
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (by linarith)]
    change 1 / 2 < ‖r • (cos (π / 2 * t.1) • a + sin (π / 2 * t.1) • b)‖ ∧
      ‖r • (cos (π / 2 * t.1) • a + sin (π / 2 * t.1) • b)‖ < 4
    rw [hn]; exact ⟨hr1, hr2⟩
  have hconn : IsConnected annulus4 := by
    have he0 : ‖e4 0‖ = 1 := by simp [e4]
    have he1 : ‖e4 1‖ = 1 := by simp [e4]
    have he0_mem : e4 0 ∈ annulus4 := ⟨by rw [he0]; norm_num, by rw [he0]; norm_num⟩
    refine IsPathConnected.isConnected ⟨e4 0, he0_mem, ?_⟩
    have hrad : ∀ x ∈ annulus4, JoinedIn annulus4 x (e4 0) := fun x hx => by
      have hx0 : 0 < ‖x‖ := by linarith [hx.1]
      have hj1 : JoinedIn annulus4 x (‖x‖ • e4 0) := by
        by_cases hcol : ‖x‖⁻¹ • x = -(e4 0)
        · have hx_eq : x = ‖x‖ • (-(e4 0)) := by rw [← hcol, smul_inv_smul₀ hx0.ne']
          have h01 : @inner ℝ E4 _ (-(e4 0)) (e4 1) = 0 := by simp [e4, PiLp.inner_apply]
          have h10 : @inner ℝ E4 _ (e4 1) (e4 0) = 0 := by simp [e4, PiLp.inner_apply]
          have hj := (hcirc (-(e4 0)) (e4 1) (by simp [he0]) he1 h01 ‖x‖ hx.1 hx.2).trans
            (hcirc (e4 1) (e4 0) he1 he0 h10 ‖x‖ hx.1 hx.2)
          rwa [← hx_eq] at hj
        · let u : E4 := ‖x‖⁻¹ • x
          have hu1 : ‖u‖ = 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
          have hnz : ∀ t : Set.Icc (0 : ℝ) 1, (1 - t.1) • u + t.1 • e4 0 ≠ 0 := by
            intro t ht
            have hsq : ‖(1 - t.1) • u + t.1 • e4 0‖ ^ 2 = 0 := by simp [ht]
            rw [norm_add_sq_real, norm_smul (1 - t.1) u, norm_smul t.1 (e4 0), hu1, he0,
              mul_one, mul_one, inner_smul_left, inner_smul_right,
              Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at hsq
            have hle : -1 ≤ @inner ℝ E4 _ u (e4 0) := by
              have := abs_real_inner_le_norm u (e4 0); rw [hu1, he0, mul_one] at this
              exact (abs_le.mp this).1
            have htp : 0 < t.1 * (1 - t.1) := by
              rcases eq_or_lt_of_le t.2.1 with h | h1
              · simp [← h] at hsq
              · rcases eq_or_lt_of_le t.2.2 with h | h2
                · simp [h] at hsq
                · exact mul_pos h1 (sub_pos.mpr h2)
            have hcs : @inner ℝ E4 _ u (e4 0) = -1 := by
              simp only [conj_trivial] at hsq
              have hge : (1 - t.1) ^ 2 - 2 * (t.1 * (1 - t.1)) + t.1 ^ 2 =
                  (1 - 2 * t.1) ^ 2 := by ring
              nlinarith [sq_nonneg (1 - 2 * t.1)]
            have hsq2 : ‖u + e4 0‖ ^ 2 = 0 := by rw [norm_add_sq_real, hu1, he0, hcs]; ring
            exact hcol (eq_neg_of_add_eq_zero_left
              (norm_eq_zero.mp (by nlinarith [norm_nonneg (u + e4 0)])))
          have hc : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (1 - t.1) • u + t.1 • e4 0) :=
            ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)
          refine ⟨{
            toFun := fun t => (‖x‖ * ‖(1 - t.1) • u + t.1 • e4 0‖⁻¹) •
              ((1 - t.1) • u + t.1 • e4 0)
            continuous_toFun :=
              (continuous_const.mul (hc.norm.inv₀ fun t =>
                norm_ne_zero_iff.mpr (hnz t))).smul hc
            source' := by simp [hu1, u, smul_inv_smul₀ hx0.ne']
            target' := by simp [he0] }, fun t => ?_⟩
          have hn : ‖(‖x‖ * ‖(1 - t.1) • u + t.1 • e4 0‖⁻¹) •
              ((1 - t.1) • u + t.1 • e4 0)‖ = ‖x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hx0.le
              (inv_nonneg.mpr (norm_nonneg _))), mul_assoc,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz t)), mul_one]
          change 1 / 2 < ‖(‖x‖ * ‖(1 - t.1) • u + t.1 • e4 0‖⁻¹) •
              ((1 - t.1) • u + t.1 • e4 0)‖ ∧
            ‖(‖x‖ * ‖(1 - t.1) • u + t.1 • e4 0‖⁻¹) • ((1 - t.1) • u + t.1 • e4 0)‖ < 4
          rw [hn]; exact hx
      have hj2 : JoinedIn annulus4 (‖x‖ • e4 0) (e4 0) := by
        have hx1 : 1 / 2 < ‖x‖ := hx.1
        have hx2 : ‖x‖ < 4 := hx.2
        refine ⟨{
          toFun := fun t : Set.Icc (0 : ℝ) 1 => ((1 - t.1) * ‖x‖ + t.1) • e4 0
          continuous_toFun := (((continuous_const.sub continuous_subtype_val).mul
            continuous_const).add continuous_subtype_val).smul continuous_const
          source' := by simp
          target' := by simp }, fun t => ?_⟩
        have ht0 : 0 ≤ t.1 := t.2.1
        have ht1 : t.1 ≤ 1 := t.2.2
        have hr1 : 1 / 2 < (1 - t.1) * ‖x‖ + t.1 := by nlinarith
        have hr2 : (1 - t.1) * ‖x‖ + t.1 < 4 := by nlinarith
        have hn : ‖((1 - t.1) * ‖x‖ + t.1) • e4 0‖ = (1 - t.1) * ‖x‖ + t.1 := by
          rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by linarith)]
        change 1 / 2 < ‖((1 - t.1) * ‖x‖ + t.1) • e4 0‖ ∧ ‖((1 - t.1) * ‖x‖ + t.1) • e4 0‖ < 4
        rw [hn]; exact ⟨hr1, hr2⟩
      exact hj1.trans hj2
    exact fun {y} hy => (hrad y hy).symm
  have hfr_eq : frontier annulus4 = {x : E4 | rho4 x = 0} := by
    rw [frontier, closure_annulus4, hopen.interior_eq]
    ext x; change ((1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4) ∧ ¬(1 / 2 < ‖x‖ ∧ ‖x‖ < 4)) ↔
      (‖x‖ ^ 2 - 1 / 4) * (‖x‖ ^ 2 - 16) = 0
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases eq_or_lt_of_le h1 with h | h
      · left; rw [← h]; norm_num
      · right; rw [eq_of_le_of_not_lt h2 fun h' => h3 ⟨h, h'⟩]; norm_num
    · rintro (h | h) <;>
        exact ⟨⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg x]⟩,
          fun ⟨g1, g2⟩ => by nlinarith [norm_nonneg x]⟩
  have hrho_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) rho4 :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).mul ((contDiff_norm_sq ℝ).sub contDiff_const)
  have hsmooth : HasSmoothBoundary annulus4 := by
    refine ⟨rho4, hrho_cd, ?_, hfr_eq, fun x hx hf0 => ?_⟩
    · ext x; change (1 / 2 < ‖x‖ ∧ ‖x‖ < 4) ↔ (‖x‖ ^ 2 - 1 / 4) * (‖x‖ ^ 2 - 16) < 0
      refine ⟨fun ⟨h1, h2⟩ => mul_neg_of_pos_of_neg
        (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg x]), fun h => ?_⟩
      have h1 : 1 / 4 < ‖x‖ ^ 2 := by
        by_contra hle; have : ‖x‖ ^ 2 - 1 / 4 ≤ 0 := by linarith
        have : ‖x‖ ^ 2 - 16 < 0 := by linarith
        nlinarith
      have h2 : ‖x‖ ^ 2 < 16 := by
        by_contra hge; have : 0 ≤ ‖x‖ ^ 2 - 16 := by linarith
        nlinarith
      exact ⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg x]⟩
    · rw [hfr_eq] at hx
      have hs : ‖x‖ ^ 2 = 1 / 4 ∨ ‖x‖ ^ 2 = 16 := by
        rcases mul_eq_zero.mp hx with h | h <;> [left; right] <;> linarith
      have hdir1 : HasDerivAt (fun t : ℝ => rho4 (t • x))
          (2 * ‖x‖ ^ 2 * (2 * ‖x‖ ^ 2 - 65 / 4)) 1 := by
        have heq : (fun t : ℝ => rho4 (t • x)) =
            fun t => (t ^ 2 * ‖x‖ ^ 2 - 1 / 4) * (t ^ 2 * ‖x‖ ^ 2 - 16) := by
          ext t; simp [rho4, norm_smul, mul_pow]
        rw [heq]
        have hp : HasDerivAt (fun t : ℝ => t ^ 2 * ‖x‖ ^ 2) (2 * ‖x‖ ^ 2) 1 :=
          ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖x‖ ^ 2)).congr_deriv (by ring)
        exact ((hp.sub_const (1 / 4)).mul (hp.sub_const 16)).congr_deriv (by ring)
      have hsm : HasDerivAt (fun t : ℝ => t • x) x 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
      have hdf : HasFDerivAt rho4 (fderiv ℝ rho4 x) ((1 : ℝ) • x) := by
        rw [one_smul]; exact (hrho_cd.differentiable (by simp) x).hasFDerivAt
      have hdir2 : HasDerivAt (rho4 ∘ fun t : ℝ => t • x) (fderiv ℝ rho4 x x) 1 :=
        hdf.comp_hasDerivAt (1 : ℝ) hsm
      have heq := hdir1.unique hdir2
      simp only [hf0, zero_apply] at heq
      rcases hs with h | h <;> rw [h] at heq <;> norm_num at heq
  exact ⟨hopen, hconn, hbdd, hsmooth⟩

/-- Refutation of MO 404548 at `m = 2` (`ℝ^4`). -/
theorem not_main : ¬ (
    ∀ (m : ℕ), 1 < m →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (2 * m)))),
        IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
        ∀ (ψ : EuclideanSpace ℝ (Fin (2 * m)) → ℝ),
          ContinuousOn ψ (closure Ω) → IsPolyharmonicOn m ψ Ω → (∃ x ∈ Ω, ψ x ≠ 0) →
          Dense {g : C(zeroSet Ω ψ, ℝ) |
            ∃ u : EuclideanSpace ℝ (Fin (2 * m)) → ℝ,
              IsPolyharmonic m u ∧ ∀ z : zeroSet Ω ψ, g z = u z.1}) := by
  intro H
  obtain ⟨hopen, hconn, hbdd, hsmooth⟩ := annulus4_properties
  have hcl_nz : ∀ x ∈ closure annulus4, x ≠ 0 := by
    rw [closure_annulus4]; rintro x ⟨h1, _⟩ rfl; norm_num at h1
  have hψ_cont : ContinuousOn psi4 (closure annulus4) :=
    psi4_contDiffOn.continuousOn.mono hcl_nz
  have hψ_poly : IsPolyharmonicOn 2 psi4 annulus4 :=
    ⟨(psi4_contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).mono
        fun x hx => hcl_nz x (subset_closure hx),
      fun x hx => psi4_biharmonic (hcl_nz x (subset_closure hx))⟩
  have hψ_nz : ∃ x ∈ annulus4, psi4 x ≠ 0 := by
    let x₀ : E4 := Real.sqrt (1 / 2) • e4 0
    have hsq : ‖x₀‖ ^ 2 = 1 / 2 := by
      rw [norm_smul, show ‖e4 0‖ = 1 by simp [e4], mul_one, Real.norm_of_nonneg (sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    refine ⟨x₀, ⟨by nlinarith [norm_nonneg x₀], by nlinarith [norm_nonneg x₀]⟩, ?_⟩
    rw [psi4, hsq]; exact profile_half_pos.ne'
  have hdense := H 2 (by norm_num) annulus4 hopen hconn hbdd hsmooth psi4 hψ_cont hψ_poly hψ_nz
  have hZcomp : IsCompact (zeroSet annulus4 psi4) := by
    refine (isCompact_closedBall (0 : E4) 4).of_isClosed_subset ?_ fun x hx => ?_
    · exact hψ_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
    · have hc := hx.1; rw [closure_annulus4] at hc
      simpa [dist_eq_norm] using hc.2
  have : CompactSpace (zeroSet annulus4 psi4) := isCompact_iff_compactSpace.mp hZcomp
  let f : C(zeroSet annulus4 psi4, ℝ) :=
    ⟨fun z => (‖z.1‖ ^ 2 - 1) * (9 - ‖z.1‖ ^ 2),
      (((continuous_norm.comp continuous_subtype_val).pow 2).sub continuous_const).mul
        (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2))⟩
  obtain ⟨g, hdist, ⟨u, ⟨hu_cd, hu_bi⟩, hgu⟩⟩ :=
    Metric.dense_iff.mp hdense f 1 zero_lt_one
  have hsup : ∀ z : zeroSet annulus4 psi4, |u z.1 - f z| ≤ 1 := fun z => by
    have hle : ‖g - f‖ ≤ 1 := by rw [Metric.mem_ball, dist_eq_norm] at hdist; exact hdist.le
    simpa [Real.norm_eq_abs, hgu z] using (ContinuousMap.norm_coe_le_norm (g - f) z).trans hle
  have hmemZ : ∀ (r : ℝ), r = 1 ∨ r = 2 ∨ r = 3 → ∀ x : E4, ‖x‖ = r →
      x ∈ zeroSet annulus4 psi4 := by
    intro r hr x hx
    refine ⟨?_, ?_⟩
    · rw [closure_annulus4]; change 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4
      rw [hx]; rcases hr with rfl | rfl | rfl <;> norm_num
    · rw [psi4, hx]
      rcases hr with rfl | rfl | rfl
      · norm_num; exact profile_roots.1
      · norm_num; exact profile_roots.2.1
      · norm_num; exact profile_roots.2.2
  have hu_cont : Continuous u := hu_cd.continuous
  have hS1 : |sphereInt u 1 - 2 * π ^ 2 * 0| ≤ 2 * π ^ 2 * 1 :=
    abs_sphereInt_sub_le hu_cont (by norm_num) fun x hx => by
      have hz := hsup ⟨x, hmemZ 1 (Or.inl rfl) x hx⟩
      have hf1 : f ⟨x, hmemZ 1 (Or.inl rfl) x hx⟩ = 0 := by
        change (‖x‖ ^ 2 - 1) * (9 - ‖x‖ ^ 2) = 0; rw [hx]; norm_num
      rwa [hf1] at hz
  have hS2 : |sphereInt u 2 - 2 * π ^ 2 * 15| ≤ 2 * π ^ 2 * 1 :=
    abs_sphereInt_sub_le hu_cont (by norm_num) fun x hx => by
      have hz := hsup ⟨x, hmemZ 2 (Or.inr (Or.inl rfl)) x hx⟩
      have hf2 : f ⟨x, hmemZ 2 (Or.inr (Or.inl rfl)) x hx⟩ = 15 := by
        change (‖x‖ ^ 2 - 1) * (9 - ‖x‖ ^ 2) = 15; rw [hx]; norm_num
      rwa [hf2] at hz
  have hS3 : |sphereInt u 3 - 2 * π ^ 2 * 0| ≤ 2 * π ^ 2 * 1 :=
    abs_sphereInt_sub_le hu_cont (by norm_num) fun x hx => by
      have hz := hsup ⟨x, hmemZ 3 (Or.inr (Or.inr rfl)) x hx⟩
      have hf3 : f ⟨x, hmemZ 3 (Or.inr (Or.inr rfl)) x hx⟩ = 0 := by
        change (‖x‖ ^ 2 - 1) * (9 - ‖x‖ ^ 2) = 0; rw [hx]; norm_num
      rwa [hf3] at hz
  have hrel : (5 / 8 : ℝ) * sphereInt u 1 + (3 / 8 : ℝ) * sphereInt u 3 - sphereInt u 2 = 0 :=
    three_sphere_relation (by simpa using hu_cd) hu_bi
  have hcomb : 2 * π ^ 2 * 15 ≤ 2 * π ^ 2 * 2 := by
    rw [mul_zero, sub_zero] at hS1 hS3
    linarith [(abs_le.mp hS1).1, (abs_le.mp hS1).2, (abs_le.mp hS2).1, (abs_le.mp hS2).2,
      (abs_le.mp hS3).1, (abs_le.mp hS3).2]
  nlinarith [sq_pos_of_pos pi_pos]

end Mo404548

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404548.main) := Mo404548.not_main
