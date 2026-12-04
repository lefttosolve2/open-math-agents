import OMAStatements.S_mo_427457

namespace OMA.X_mo_427457

open scoped ContDiff Manifold
open OMA.S_mo_427457

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev F := SmoothFun 2 E

private theorem smooth (f : F) : ContDiff ℝ ∞ (f : E → ℝ) :=
  f.contMDiff.contDiff

private theorem diff (f : F) : Differentiable ℝ (f : E → ℝ) :=
  (smooth f).differentiable (by simp)

private def e (i : Fin 2) : E := PiLp.single 2 i 1

private noncomputable def coordDeriv (i : Fin 2) : F →ₗ[ℝ] F where
  toFun f := ⟨fun x => fderiv ℝ (f : E → ℝ) x (e i),
    ((smooth f).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      contDiff_const |>.contMDiff⟩
  map_add' f g := by
    ext x
    change fderiv ℝ (fun y => f y + g y) x (e i) =
      fderiv ℝ (f : E → ℝ) x (e i) + fderiv ℝ (g : E → ℝ) x (e i)
    rw [fderiv_fun_add (diff f x) (diff g x)]
    rfl
  map_smul' r f := by
    ext x
    change fderiv ℝ (r • (f : E → ℝ)) x (e i) = r • fderiv ℝ (f : E → ℝ) x (e i)
    rw [fderiv_const_smul (diff f x) r]
    rfl

private theorem partial_eval (i : Fin 2) (f : F) (x : E) :
    coordDeriv i f x = fderiv ℝ (f : E → ℝ) x (e i) := rfl

private theorem partial_mul (i : Fin 2) (f g : F) :
    coordDeriv i (f*g) = f * coordDeriv i g + g * coordDeriv i f := by
  ext x
  change fderiv ℝ (fun y => f y * g y) x (e i) = _
  rw [fderiv_fun_mul (diff f x) (diff g x)]
  rfl

private theorem partial_comm (i j : Fin 2) (f : F) :
    coordDeriv i (coordDeriv j f) = coordDeriv j (coordDeriv i f) := by
  ext x
  simp only [partial_eval]
  have hd :
      DifferentiableAt ℝ (fun y => fderiv ℝ (f : E → ℝ) y) x :=
    ((smooth f).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).differentiable (by simp) x
  change fderiv ℝ (fun y => fderiv ℝ (f : E → ℝ) y (e j)) x (e i) =
    fderiv ℝ (fun y => fderiv ℝ (f : E → ℝ) y (e i)) x (e j)
  rw [fderiv_clm_apply hd (differentiableAt_const (e j)),
    fderiv_clm_apply hd (differentiableAt_const (e i))]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact ((smooth f).contDiffAt (x := x)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) (e i) (e j)

private noncomputable def PB : F →ₗ[ℝ] F →ₗ[ℝ] F where
  toFun f :=
    { toFun := fun g => coordDeriv 0 f * coordDeriv 1 g - coordDeriv 1 f * coordDeriv 0 g
      map_add' := by intro g h; simp only [map_add]; ring
      map_smul' := by
        intro r g
        simp only [map_smul, RingHom.id_apply, mul_smul_comm, smul_sub] }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    change coordDeriv 0 (f+g) * coordDeriv 1 h - coordDeriv 1 (f+g) * coordDeriv 0 h =
      (coordDeriv 0 f * coordDeriv 1 h - coordDeriv 1 f * coordDeriv 0 h) +
      (coordDeriv 0 g * coordDeriv 1 h - coordDeriv 1 g * coordDeriv 0 h)
    simp only [map_add]
    ring
  map_smul' r f := by
    apply LinearMap.ext
    intro h
    change coordDeriv 0 (r • f) * coordDeriv 1 h - coordDeriv 1 (r • f) * coordDeriv 0 h =
      r • (coordDeriv 0 f * coordDeriv 1 h - coordDeriv 1 f * coordDeriv 0 h)
    simp only [map_smul, smul_mul_assoc, smul_sub]

private theorem PB_apply (f g : F) :
    PB f g = coordDeriv 0 f * coordDeriv 1 g - coordDeriv 1 f * coordDeriv 0 g := rfl

private theorem poisson_PB : IsPoissonBracket 2 E PB := by
  constructor
  · intro f g
    simp only [PB_apply]
    ring
  · intro f g h
    simp only [PB_apply, partial_mul]
    ring
  · intro f g h
    simp only [PB_apply]
    simp only [map_sub, partial_mul, partial_comm 1 0]
    ring

private noncomputable def coordCLM (i : Fin 2) : E →L[ℝ] ℝ := PiLp.proj 2 _ i

private noncomputable def coord (i : Fin 2) : F :=
  ⟨coordCLM i, (coordCLM i).contDiff.contMDiff⟩

private theorem partial_coord (i j : Fin 2) : coordDeriv i (coord j) = if i = j then 1 else 0 := by
  ext x
  rw [partial_eval]
  change fderiv ℝ (coordCLM j : E → ℝ) x (e i) = _
  rw [ContinuousLinearMap.fderiv]
  change e i j = _
  by_cases h : i = j <;> simp [e, h, eq_comm]

private theorem PB_coord0 (f : F) : PB (coord 0) f = coordDeriv 1 f := by
  rw [PB_apply, partial_coord, partial_coord]
  simp

private theorem PB_coord1 (f : F) : PB (coord 1) f = -coordDeriv 0 f := by
  rw [PB_apply, partial_coord, partial_coord]
  simp

private def Htime (p : E × ℝ) : ℝ :=
  (1-p.2) * p.1 0 + p.2 * p.1 1

private theorem Hsmooth : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ Htime := by
  exact ((contMDiff_const.sub contMDiff_snd).mul ((coord 0).contMDiff.comp contMDiff_fst)).add
    (contMDiff_snd.mul ((coord 1).contMDiff.comp contMDiff_fst))

private theorem Hzero (x : E) : coord 0 x = Htime (x,0) := by
  change x 0 = _
  simp [Htime]

private theorem Hone (x : E) : coord 1 x = Htime (x,1) := by
  change x 1 = _
  simp [Htime]

private theorem bracket_self {B : F →ₗ[ℝ] F →ₗ[ℝ] F}
    (hB : IsPoissonBracket 2 E B) (f : F) : B f f = 0 := by
  ext x
  have h := DFunLike.congr_fun (hB.antisymm f f) x
  change B f f x = -B f f x at h
  change B f f x = 0
  linarith

private theorem bracket_one {B : F →ₗ[ℝ] F →ₗ[ℝ] F}
    (hB : IsPoissonBracket 2 E B) (f : F) : B 1 f = 0 := by
  have h := hB.leibniz f 1 1
  simp only [mul_one, one_mul] at h
  have hz : B f 1 = 0 := by
    ext x
    have he := DFunLike.congr_fun h x
    change B f 1 x = B f 1 x + B f 1 x at he
    change B f 1 x = 0
    linarith
  rw [hB.antisymm, hz, neg_zero]

private theorem both_partials_zero (f : F) (h0 : coordDeriv 0 f = 0) (h1 : coordDeriv 1 f = 0) :
    f = f 0 • (1 : F) := by
  have hf (x : E) : fderiv ℝ (f : E → ℝ) x = 0 := by
    ext z
    have hz : z = z 0 • e 0 + z 1 • e 1 := by
      ext i
      fin_cases i <;> simp [e]
    have he0 : fderiv ℝ (f : E → ℝ) x (e 0) = 0 := DFunLike.congr_fun h0 x
    have he1 : fderiv ℝ (f : E → ℝ) x (e 1) = 0 := DFunLike.congr_fun h1 x
    rw [hz, map_add, map_smul, map_smul, he0, he1]
    simp
  ext x
  change f x = f 0 * 1
  rw [mul_one]
  exact is_const_of_fderiv_eq_zero (diff f) hf x 0

private theorem impossible :
    ¬ ∃ (H₀ : F) (B : ℝ → F →ₗ[ℝ] F →ₗ[ℝ] F),
      (∀ t, IsPoissonBracket 2 E (B t)) ∧
      (∀ f g : F, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun p : E × ℝ => B p.2 f g p.1)) ∧
      (∀ (t : ℝ) (Ht : F), (∀ x, Ht x = Htime (x,t)) →
        ∀ f : F, PB Ht f = B t H₀ f) := by
  rintro ⟨f,B,hB,_,h⟩
  have h0 := h 0 (coord 0) Hzero f
  have h1 := h 1 (coord 1) Hone f
  rw [PB_coord0, bracket_self (hB 0)] at h0
  rw [PB_coord1, bracket_self (hB 1), neg_eq_zero] at h1
  have he := h 0 (coord 0) Hzero (coord 1)
  rw [PB_coord0, partial_coord, if_pos rfl] at he
  have hf := both_partials_zero f h1 h0
  rw [hf, map_smul, LinearMap.smul_apply, bracket_one (hB 0), smul_zero] at he
  have hz : (1 : ℝ) = 0 := DFunLike.congr_fun he (0 : E)
  exact one_ne_zero hz

end OMA.X_mo_427457

open OMA.X_mo_427457 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro h
  exact impossible (h 2 E PB poisson_PB Htime Hsmooth)
