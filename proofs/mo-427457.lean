import OMAStatements.S_mo_427457
/- Bedovlat, MathOverflow 427457 (including the two-dimensional addendum).
Lean statement by @max-otc. Counterexample formalization: my-other-github-account,
with Hermes. Apache-2.0. -/
open scoped ContDiff Manifold
noncomputable section
namespace Plane427457
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev A := ContMDiffMap (𝓡 2) 𝓘(ℝ) E ℝ ∞
private theorem smooth (f : A) : ContDiff ℝ ∞ (f : E → ℝ) := f.contMDiff.contDiff
private theorem diff (f : A) : Differentiable ℝ (f : E → ℝ) := (smooth f).differentiable (by simp)
private def dir (v : E) (f : A) : A := ⟨fun x => fderiv ℝ f x v, by
  apply ContDiff.contMDiff
  exact ((smooth f).contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)⟩
private theorem dir_add (v : E) (f g : A) : dir v (f+g) = dir v f + dir v g := by
  ext x; change fderiv ℝ (fun z => f z + g z) x v = _
  rw [fderiv_fun_add ((diff f) x) ((diff g) x)]; rfl
private theorem dir_mul (v : E) (f g : A) : dir v (f*g) = dir v f * g + f * dir v g := by
  ext x; change fderiv ℝ (fun z => f z * g z) x v = _
  rw [fderiv_fun_mul ((diff f) x) ((diff g) x)]
  change f x * _ + g x * _ = _ * g x + f x * _
  rw [mul_comm (g x), add_comm]; rfl
private theorem dir_smul (v : E) (a : ℝ) (f : A) : dir v (a • f) = a • dir v f := by
  ext x; change fderiv ℝ (fun z => a • f z) x v = _
  rw [fderiv_fun_const_smul ((diff f) x)]; rfl
private def D (v : E) : A →ₗ[ℝ] A where
  toFun := dir v
  map_add' := dir_add v
  map_smul' := dir_smul v
private theorem DD (u v : E) (f : A) : D u (D v f) = D v (D u f) := by
  ext x
  change fderiv ℝ (fun z => fderiv ℝ f z v) x u = fderiv ℝ (fun z => fderiv ℝ f z u) x v
  have h := ((smooth f).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (h x) (differentiableAt_const _), fderiv_clm_apply (h x) (differentiableAt_const _)]
  simpa using (smooth f).contDiffAt.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) u v
private theorem DM (v : E) (f g : A) : D v (f*g) = D v f*g + f*D v g := dir_mul ..
private abbrev e (i : Fin 2) : E := EuclideanSpace.single i 1
private abbrev X := D (e 0)
private abbrev Y := D (e 1)
private def b (f g : A) := X f * Y g - Y f * X g
private def bracket : A →ₗ[ℝ] A →ₗ[ℝ] A := LinearMap.mk₂ ℝ b
  (by intros; simp [b, add_mul]; ring)
  (by intros; simp [b, smul_sub])
  (by intros; simp [b, mul_add]; ring)
  (by intros; simp [b, smul_sub])
private theorem jac (f g h : A) : b f (b g h) = b (b f g) h + b g (b f h) := by
  simp only [b, map_sub, DM, X, Y, DD (e 1) (e 0)]; ring
private def L (i : Fin 2) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
private def q (i : Fin 2) : A := ⟨L i, (L i).contDiff.contMDiff⟩
private theorem Dq (i j : Fin 2) : D (e i) (q j) = if i=j then 1 else 0 := by
  ext z
  change fderiv ℝ (L j) z (e i) = _
  rw [(L j).hasFDerivAt.fderiv]; by_cases h : i = j <;> simp [h, Ne.symm, L, e]
private theorem const_of_D (f : A) (hx : X f = 0) (hy : Y f = 0) : ∀ z, f z = f 0 := by
  intro z
  apply is_const_of_fderiv_eq_zero (diff f) _ z 0
  intro x
  have hu (i : Fin 2) : fderiv ℝ f x (e i) = 0 := by
    fin_cases i
    · exact congrArg (fun g : A => g x) hx
    · exact congrArg (fun g : A => g x) hy
  ext v
  have hv : v = v 0 • e 0 + v 1 • e 1 := by
    ext i; fin_cases i <;> simp [e]
  rw [hv, map_add, map_smul, map_smul, hu, hu]; simp
open OMA.S_mo_427457
private theorem good : IsPoissonBracket 2 E bracket where
  antisymm f g := by change b f g = - b g f; unfold b; ring
  leibniz f g h := by change b f (g*h) = b f g * h + g * b f h; simp only [b, X, Y, DM]; ring
  jacobi := jac
private theorem kill_const (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (hb : IsPoissonBracket 2 E B) (f g : A)
    (hf : ∀ x, f x = f 0) : B f g = 0 := by
  have hone : B g 1 = 0 := by
    have h := hb.leibniz g 1 1
    simp only [one_mul, mul_one] at h
    exact add_left_cancel (a := B g 1) (by simpa using h.symm : B g 1 + B g 1 = B g 1 + 0)
  have h : f = f 0 • (1:A) := by ext x; simpa using hf x
  rw [hb.antisymm, h, map_smul, hone, smul_zero, neg_zero]
end Plane427457
open Plane427457
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro h
  let H : E × ℝ → ℝ := fun p => (1-p.2)*q 0 p.1 + p.2*q 1 p.1
  have hs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ H := by
    exact ((contMDiff_const.sub contMDiff_snd).mul ((q 0).contMDiff.comp contMDiff_fst)).add (contMDiff_snd.mul ((q 1).contMDiff.comp contMDiff_fst))
  obtain ⟨f,B,hb,_,he⟩ := h 2 E bracket good H hs
  have hz := he 0 (q 0) (by intro x; simp [H])
  have ho := he 1 (q 1) (by intro x; simp [H])
  have self (t : ℝ) : B t f f = 0 := by
    ext x
    have hh := congrArg (fun g : A => g x) ((hb t).antisymm f f)
    change B t f f x = - B t f f x at hh
    change B t f f x = 0; linarith
  have hy := (hz f).trans (self 0)
  have hx := (ho f).trans (self 1)
  change X (q 0) * Y f - Y (q 0) * X f = 0 at hy
  change X (q 1) * Y f - Y (q 1) * X f = 0 at hx
  simp only [X,Y,Dq] at hx hy
  norm_num at hx hy
  have contra := (hz (q 1)).trans (kill_const _ (hb 0) f _ (const_of_D f hx hy))
  change X (q 0) * Y (q 1) - Y (q 0) * X (q 1) = 0 at contra
  have heval := congrArg (fun g : A => g 0) contra
  norm_num [X,Y,Dq] at heval
end
