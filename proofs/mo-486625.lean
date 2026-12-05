import OMAStatements.S_mo_486625
import Mathlib

namespace OMA.X_mo_486625

open Matrix Complex

variable {l : ℕ}

def tens (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
  Matrix.of fun i j => ∏ k : Fin l, A k (i k) (j k)

def vt (t : Fin l → ℂ) (y : Fin l → Fin 2) : ℂ := ∏ k : Fin l, (if y k = 0 then 1 else t k)

theorem tens_mul (A B : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    tens A * tens B = tens (fun k => A k * B k) := by
  ext i j
  simp only [tens, mul_apply, of_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, ← Finset.prod_mul_distrib]

theorem tens_transpose (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (tens A)ᵀ = tens (fun k => (A k)ᵀ) := by
  ext i j
  simp [tens]

theorem tens_one : tens (fun _ : Fin l => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext i j
  simp only [tens, of_apply, one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    have : ∃ k, i k ≠ j k := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    obtain ⟨k, hk⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem eig (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k 0 0 = A k 1 1 ∧ A k 0 1 = - A k 1 0)
    (t : Fin l → ℂ) (ht : ∀ k, t k * t k = -1) :
    ((tens A).map (fun r : ℝ => (r : ℂ))) *ᵥ vt t =
      (∏ k, ((A k 0 0 : ℂ) - (A k 1 0 : ℂ) * t k)) • vt t := by
  funext x
  simp only [mulVec, dotProduct, map_apply, tens, of_apply, vt, Pi.smul_apply, smul_eq_mul]
  have : ∀ y : Fin l → Fin 2, (((∏ k, A k (x k) (y k) : ℝ) : ℂ) *
      ∏ k, (if y k = 0 then (1 : ℂ) else t k)) =
      ∏ k, ((A k (x k) (y k) : ℂ) * (if y k = 0 then (1 : ℂ) else t k)) := by
    intro y
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp only [this]
  have e := Finset.prod_univ_sum (fun _ : Fin l => (Finset.univ : Finset (Fin 2)))
    (fun (k : Fin l) (b : Fin 2) => (A k (x k) b : ℂ) * (if b = 0 then (1 : ℂ) else t k))
  simp only [Fintype.piFinset_univ] at e
  rw [← e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨h1, h2⟩ := hA k
  rw [Fin.sum_univ_two]
  have htk := ht k
  rcases Fin.exists_fin_two.mp ⟨x k, rfl⟩ with h | h <;> rw [h] <;> simp [h1, h2]
  · ring
  · linear_combination ((A k 1 0 : ℂ)) * htk


section Rot
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def PP (u w : ι → ℝ) : Matrix ι ι ℝ := vecMulVec u u + vecMulVec w w
def JJ (u w : ι → ℝ) : Matrix ι ι ℝ := vecMulVec w u - vecMulVec u w
noncomputable def Rot (u w : ι → ℝ) (φ : ℝ) : Matrix ι ι ℝ :=
  1 + (Real.cos φ - 1) • PP u w + Real.sin φ • JJ u w

variable {u w : ι → ℝ} (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) (huw : u ⬝ᵥ w = 0)
include hu hw huw

theorem PP_PP : PP u w * PP u w = PP u w := by
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
  simp only [PP, add_mul, mul_add, vecMulVec_mul_vecMulVec, hu, hw, huw, hwu, one_smul, zero_smul, vecMulVec_zero, zero_vecMulVec, vecMulVec_smul]
  module

theorem PP_JJ : PP u w * JJ u w = JJ u w := by
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
  simp only [PP, JJ, add_mul, mul_add, sub_mul, mul_sub, vecMulVec_mul_vecMulVec, hu, hw, huw, hwu,
    one_smul, zero_smul, vecMulVec_zero, zero_vecMulVec, vecMulVec_smul]
  module

theorem JJ_PP : JJ u w * PP u w = JJ u w := by
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
  simp only [PP, JJ, add_mul, mul_add, sub_mul, mul_sub, vecMulVec_mul_vecMulVec, hu, hw, huw, hwu,
    one_smul, zero_smul, vecMulVec_zero, zero_vecMulVec, vecMulVec_smul]
  module

theorem JJ_JJ : JJ u w * JJ u w = - PP u w := by
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
  simp only [PP, JJ, add_mul, mul_add, sub_mul, mul_sub, vecMulVec_mul_vecMulVec, hu, hw, huw, hwu,
    one_smul, zero_smul, vecMulVec_zero, zero_vecMulVec, vecMulVec_smul]
  module

theorem Rot_add (α β : ℝ) : Rot u w α * Rot u w β = Rot u w (α + β) := by
  have h1 := PP_PP hu hw huw
  have h2 := PP_JJ hu hw huw
  have h3 := JJ_PP hu hw huw
  have h4 := JJ_JJ hu hw huw
  simp only [Rot, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, h2, h3, h4,
    smul_smul, Real.cos_add, Real.sin_add, smul_neg]
  module

omit hu hw huw in
theorem Rot_transpose (φ : ℝ) : (Rot u w φ)ᵀ = Rot u w (-φ) := by
  simp only [Rot, PP, JJ, transpose_add, transpose_smul, transpose_one, transpose_sub,
    transpose_vecMulVec, Real.cos_neg, Real.sin_neg, neg_smul]
  module

omit hu hw huw in
theorem Rot_zero : Rot u w 0 = 1 := by simp [Rot]

theorem Rot_mem (φ : ℝ) : Rot u w φ ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  have horth : ∀ ψ, Rot u w ψ * (Rot u w ψ)ᵀ = 1 := by
    intro ψ
    rw [Rot_transpose, Rot_add hu hw huw, add_neg_cancel, Rot_zero]
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨horth φ, ?_⟩
  have hsq : Rot u w φ = Rot u w (φ / 2) * Rot u w (φ / 2) := by
    rw [Rot_add hu hw huw]; ring_nf
  have hd : (Rot u w (φ / 2)).det * (Rot u w (φ / 2)).det = 1 := by
    have := congrArg Matrix.det (horth (φ / 2))
    rwa [det_mul, det_transpose, det_one] at this
  rw [hsq, det_mul, hd]

end Rot

section Comm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem comm_of (M : Matrix ι ι ℝ) (u w : ι → ℝ) (a b : ℝ)
    (h1 : M *ᵥ u = a • u - b • w) (h2 : M *ᵥ w = b • u + a • w)
    (h3 : Mᵀ *ᵥ u = a • u + b • w) (h4 : Mᵀ *ᵥ w = -b • u + a • w) :
    M * PP u w = PP u w * M ∧ M * JJ u w = JJ u w * M := by
  have e1 : u ᵥ* M = a • u + b • w := by rw [← h3, mulVec_transpose]
  have e2 : w ᵥ* M = -b • u + a • w := by rw [← h4, mulVec_transpose]
  constructor
  · simp only [PP, mul_add, add_mul, mul_vecMulVec, vecMulVec_mul, h1, h2, e1, e2, add_vecMulVec,
      vecMulVec_add, sub_vecMulVec, smul_vecMulVec, vecMulVec_smul]
    module
  · simp only [JJ, mul_sub, sub_mul, mul_vecMulVec, vecMulVec_mul, h1, h2, e1, e2, add_vecMulVec,
      vecMulVec_add, sub_vecMulVec, vecMulVec_sub, smul_vecMulVec, vecMulVec_smul]
    module

theorem re_im_of (M : Matrix ι ι ℝ) (V : ι → ℂ) (lam : ℂ)
    (h : (M.map (fun r : ℝ => (r : ℂ))) *ᵥ V = lam • V) :
    M *ᵥ (fun x => (V x).re) = lam.re • (fun x => (V x).re) - lam.im • (fun x => (V x).im) ∧
    M *ᵥ (fun x => (V x).im) = lam.im • (fun x => (V x).re) + lam.re • (fun x => (V x).im) := by
  constructor
  · funext x
    have := congrArg Complex.re (congrFun h x)
    simp only [mulVec, dotProduct, map_apply, Complex.re_sum, Complex.re_ofReal_mul, Pi.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
    simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this]
  · funext x
    have := congrArg Complex.im (congrFun h x)
    simp only [mulVec, dotProduct, map_apply, Complex.im_sum, Complex.im_ofReal_mul, Pi.smul_apply,
      smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    ring

end Comm

theorem dotv (a b : Fin l → ℂ) :
    ∑ x : Fin l → Fin 2, vt a x * vt b x = ∏ k, (1 + a k * b k) := by
  have e := Finset.prod_univ_sum (fun _ : Fin l => (Finset.univ : Finset (Fin 2)))
    (fun (k : Fin l) (c : Fin 2) => (if c = 0 then (1 : ℂ) else a k) * (if c = 0 then (1 : ℂ) else b k))
  simp only [Fintype.piFinset_univ] at e
  simp only [vt, ← Finset.prod_mul_distrib]
  rw [← e]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Fin.sum_univ_two]

theorem conj_vt (t : Fin l → ℂ) (x : Fin l → Fin 2) :
    (starRingEnd ℂ) (vt t x) = vt (fun k => (starRingEnd ℂ) (t k)) x := by
  simp only [vt, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem tensT_hA (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k 0 0 = A k 1 1 ∧ A k 0 1 = - A k 1 0) :
    ∀ k, (A k)ᵀ 0 0 = (A k)ᵀ 1 1 ∧ (A k)ᵀ 0 1 = - (A k)ᵀ 1 0 := by
  intro k
  obtain ⟨h1, h2⟩ := hA k
  simp only [transpose_apply]
  exact ⟨h1, by rw [h2, neg_neg]⟩

/-- the eigenvalue of `tens A` on `V` -/
noncomputable def lamA (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∏ k, ((A k 0 0 : ℂ) - (A k 1 0 : ℂ) * Complex.I)

theorem lamA_T (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k 0 0 = A k 1 1 ∧ A k 0 1 = - A k 1 0) :
    lamA (fun k => (A k)ᵀ) = (starRingEnd ℂ) (lamA A) := by
  simp only [lamA, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨h1, h2⟩ := hA k
  simp only [transpose_apply, h2, map_sub, Complex.conj_ofReal, map_mul, Complex.conj_I]
  push_cast
  ring

noncomputable def V0 (l : ℕ) : (Fin l → Fin 2) → ℂ := vt (fun _ => Complex.I)

theorem tens_comm (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k 0 0 = A k 1 1 ∧ A k 0 1 = - A k 1 0) (s : ℝ) :
    tens A * PP (s • fun x => (V0 l x).re) (s • fun x => (V0 l x).im) =
      PP (s • fun x => (V0 l x).re) (s • fun x => (V0 l x).im) * tens A ∧
    tens A * JJ (s • fun x => (V0 l x).re) (s • fun x => (V0 l x).im) =
      JJ (s • fun x => (V0 l x).re) (s • fun x => (V0 l x).im) * tens A := by
  have hI : ∀ k : Fin l, (fun _ => Complex.I) k * (fun _ => Complex.I) k = -1 := fun _ => by simp
  have e := eig A hA _ hI
  have eT := eig (fun k => (A k)ᵀ) (tensT_hA A hA) _ hI
  rw [← tens_transpose] at eT
  change _ = lamA A • V0 l at e
  change _ = lamA (fun k => (A k)ᵀ) • V0 l at eT
  have r := re_im_of _ (V0 l) _ e
  have rT := re_im_of _ (V0 l) _ eT
  rw [lamA_T A hA] at rT
  simp only [Complex.conj_re, Complex.conj_im] at rT
  apply comm_of _ _ _ (lamA A).re (lamA A).im
  · rw [mulVec_smul, r.1]; module
  · rw [mulVec_smul, r.2]; module
  · rw [mulVec_smul, rT.1]; module
  · rw [mulVec_smul, rT.2]; module

theorem vt_zero (t : Fin l → ℂ) : vt t 0 = 1 := by simp [vt]

theorem sumVV (hl : 1 ≤ l) : ∑ x, V0 l x * V0 l x = 0 := by
  rw [V0, dotv]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hl⟩) (by simp)

noncomputable def u0 (l : ℕ) : (Fin l → Fin 2) → ℝ := fun x => (V0 l x).re
noncomputable def w0 (l : ℕ) : (Fin l → Fin 2) → ℝ := fun x => (V0 l x).im

theorem u0_w0 (hl : 1 ≤ l) : u0 l ⬝ᵥ u0 l = w0 l ⬝ᵥ w0 l ∧ u0 l ⬝ᵥ w0 l = 0 := by
  have h := sumVV hl
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.zero_re,
    Complex.zero_im] at hr hi
  simp only [u0, w0, dotProduct]
  constructor
  · rw [Finset.sum_sub_distrib] at hr; linarith
  · have : ∑ x, ((V0 l x).re * (V0 l x).im + (V0 l x).im * (V0 l x).re) =
        2 * ∑ x, (V0 l x).re * (V0 l x).im := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    linarith

theorem u0_pos : 0 < u0 l ⬝ᵥ u0 l := by
  have h0 : u0 l 0 = 1 := by simp [u0, V0, vt_zero]
  have : u0 l 0 * u0 l 0 ≤ u0 l ⬝ᵥ u0 l :=
    Finset.single_le_sum (f := fun x => u0 l x * u0 l x) (fun x _ => mul_self_nonneg _)
      (Finset.mem_univ 0)
  rw [h0] at this; linarith

noncomputable def sc (l : ℕ) : ℝ := (Real.sqrt (u0 l ⬝ᵥ u0 l))⁻¹
noncomputable def uh (l : ℕ) : (Fin l → Fin 2) → ℝ := sc l • u0 l
noncomputable def wh (l : ℕ) : (Fin l → Fin 2) → ℝ := sc l • w0 l

theorem sc_sq : sc l * sc l * (u0 l ⬝ᵥ u0 l) = 1 := by
  have hp := u0_pos (l := l)
  rw [sc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem sc_ne : sc l ≠ 0 := by
  have hp := u0_pos (l := l)
  rw [sc]; exact inv_ne_zero (Real.sqrt_pos.mpr hp).ne'

theorem uh_uh : uh l ⬝ᵥ uh l = 1 := by
  rw [uh, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sc_sq]

theorem wh_wh (hl : 1 ≤ l) : wh l ⬝ᵥ wh l = 1 := by
  rw [wh, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← (u0_w0 hl).1, sc_sq]

theorem uh_wh (hl : 1 ≤ l) : uh l ⬝ᵥ wh l = 0 := by
  rw [uh, wh, smul_dotProduct, dotProduct_smul, (u0_w0 hl).2]; simp

theorem PP_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → ℝ) (z : ι → ℂ) (x : ι) :
    (((PP u w).map (fun r : ℝ => (r : ℂ))) *ᵥ z) x =
      (u x : ℂ) * ∑ y, (u y : ℂ) * z y + (w x : ℂ) * ∑ y, (w y : ℂ) * z y := by
  simp only [PP, mulVec, dotProduct, map_apply, Matrix.add_apply, vecMulVec_apply, Complex.ofReal_add,
    Complex.ofReal_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem Rpi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → ℝ) (z : ι → ℂ) (x : ι) :
    (((Rot u w Real.pi).map (fun r : ℝ => (r : ℂ))) *ᵥ z) x =
      z x - 2 * (((PP u w).map (fun r : ℝ => (r : ℂ))) *ᵥ z) x := by
  have : Rot u w Real.pi = 1 + (-2 : ℝ) • PP u w := by
    simp only [Rot, Real.cos_pi, Real.sin_pi, zero_smul, add_zero]; norm_num
  rw [this]
  simp only [mulVec, dotProduct, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  push_cast
  ring_nf
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]

theorem sum_uh (t : Fin l → ℂ) :
    ∑ y, (uh l y : ℂ) * vt t y =
      (sc l : ℂ) / 2 * (∏ k, (1 + Complex.I * t k) + ∏ k, (1 - Complex.I * t k)) := by
  have e1 := dotv (fun _ => Complex.I) t
  have e2 := dotv (fun _ => -Complex.I) t
  simp only [neg_mul, ← sub_eq_add_neg] at e2
  rw [← e1, ← e2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [uh, u0, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.re_eq_add_conj, V0,
    conj_vt, Complex.conj_I]
  ring

theorem sum_wh (t : Fin l → ℂ) :
    ∑ y, (wh l y : ℂ) * vt t y =
      (sc l : ℂ) / (2 * Complex.I) * (∏ k, (1 + Complex.I * t k) - ∏ k, (1 - Complex.I * t k)) := by
  have e1 := dotv (fun _ => Complex.I) t
  have e2 := dotv (fun _ => -Complex.I) t
  simp only [neg_mul, ← sub_eq_add_neg] at e2
  rw [← e1, ← e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [wh, w0, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.im_eq_sub_conj, V0,
    conj_vt, Complex.conj_I]
  ring

noncomputable def lamt (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) (t : Fin l → ℂ) : ℂ :=
  ∏ k, ((A k 0 0 : ℂ) - (A k 1 0 : ℂ) * t k)

theorem eig_at0 (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k 0 0 = A k 1 1 ∧ A k 0 1 = - A k 1 0)
    (heq : tens A = Rot (uh l) (wh l) Real.pi) (t : Fin l → ℂ) (ht : ∀ k, t k * t k = -1) :
    lamt A t = 1 - 2 * ((sc l : ℂ) * ((sc l : ℂ) / 2 *
      (∏ k, (1 + Complex.I * t k) + ∏ k, (1 - Complex.I * t k)))) := by
  have e := congrFun (eig A hA t ht) 0
  rw [heq, Rpi_apply, PP_apply, sum_uh, sum_wh] at e
  have hu0 : uh l 0 = sc l := by simp [uh, u0, V0, vt_zero]
  have hw0 : wh l 0 = 0 := by simp [wh, w0, V0, vt_zero]
  rw [hu0, hw0, vt_zero, Pi.smul_apply, vt_zero, smul_eq_mul, mul_one] at e
  rw [lamt]
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at e
  linear_combination -e

theorem Rpi_not_tens (hl : 3 ≤ l) (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k 0 0 = A k 1 1 ∧ A k 0 1 = - A k 1 0) :
    tens A ≠ Rot (uh l) (wh l) Real.pi := by
  intro heq
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  let k0 : Fin l := ⟨0, by omega⟩
  let k1 : Fin l := ⟨1, by omega⟩
  let k2 : Fin l := ⟨2, by omega⟩
  let tp : Fin l → ℂ := fun _ => Complex.I
  let t1 : Fin l → ℂ := fun k => if k.val = 1 then -Complex.I else Complex.I
  let t2 : Fin l → ℂ := fun k => if k.val = 0 then -Complex.I else Complex.I
  let t3 : Fin l → ℂ := fun k => if k.val = 0 ∨ k.val = 1 then -Complex.I else Complex.I
  have hsq : ∀ t : Fin l → ℂ, (∀ k, t k = Complex.I ∨ t k = -Complex.I) → ∀ k, t k * t k = -1 := by
    intro t h k
    rcases h k with h | h <;> rw [h] <;> simp
  have mixed : ∀ t : Fin l → ℂ, (∀ k, t k = Complex.I ∨ t k = -Complex.I) →
      (∃ k, t k = Complex.I) → (∃ k, t k = -Complex.I) → lamt A t = 1 := by
    intro t h ⟨a, ha⟩ ⟨b, hb⟩
    rw [eig_at0 A hA heq t (hsq t h)]
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, hII]; ring),
      Finset.prod_eq_zero (Finset.mem_univ b) (by rw [hb, mul_neg, hII]; ring)]
    ring
  have h1 : lamt A t1 = 1 := mixed t1 (fun k => by simp only [t1]; split_ifs <;> simp)
    ⟨k0, by simp [t1, k0]⟩ ⟨k1, by simp [t1, k1]⟩
  have h2 : lamt A t2 = 1 := mixed t2 (fun k => by simp only [t2]; split_ifs <;> simp)
    ⟨k1, by simp [t2, k1]⟩ ⟨k0, by simp [t2, k0]⟩
  have h3 : lamt A t3 = 1 := mixed t3 (fun k => by simp only [t3]; split_ifs <;> simp)
    ⟨k2, by simp [t3, k2]⟩ ⟨k0, by simp [t3, k0]⟩
  have hid : lamt A tp * lamt A t3 = lamt A t1 * lamt A t2 := by
    simp only [lamt, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [tp, t1, t2, t3]
    by_cases a0 : k.val = 0
    · have a1 : k.val ≠ 1 := by omega
      simp [a0, a1] <;> try ring
    · by_cases a1 : k.val = 1
      · simp [a0, a1] <;> try ring
      · simp [a0, a1]
  rw [h1, h2, h3, mul_one, mul_one] at hid
  have hp := eig_at0 A hA heq tp (hsq tp (fun _ => Or.inl rfl))
  rw [hid, Finset.prod_eq_zero (Finset.mem_univ k0) (by simp only [tp]; rw [hII]; ring)] at hp
  have h2l : ∏ k : Fin l, (1 - Complex.I * tp k) = 2 ^ l := by
    simp only [tp, hII, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [h2l] at hp
  have hs : (sc l : ℂ) ≠ 0 := by exact_mod_cast sc_ne
  have : (sc l : ℂ) * (sc l : ℂ) * 2 ^ l = 0 := by linear_combination hp
  simp [hs] at this

def J2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
noncomputable def B45 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2); Real.sqrt 2 / 2, Real.sqrt 2 / 2]

def Am (l : ℕ) : Fin l → Matrix (Fin 2) (Fin 2) ℝ := fun k => if k.val = 0 then J2 else 1
noncomputable def Bm (l : ℕ) : Fin l → Matrix (Fin 2) (Fin 2) ℝ := fun k => if k.val = 0 then B45 else 1

theorem r2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination this / 4

theorem B45_sq : B45 * B45 = J2 := by
  have h := r2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B45, J2, mul_apply, Fin.sum_univ_two] <;> linarith

theorem B45_orth : B45 * B45ᵀ = 1 := by
  have h := r2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B45, mul_apply, Fin.sum_univ_two, one_apply] <;> linarith

theorem J2_orth : J2 * J2ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J2, mul_apply, Fin.sum_univ_two, one_apply]

theorem tensAm_mem : tens (Am l) ∈ Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have orth : ∀ C : Fin l → Matrix (Fin 2) (Fin 2) ℝ, (∀ k, C k * (C k)ᵀ = 1) →
      tens C * (tens C)ᵀ = 1 := by
    intro C hC
    rw [tens_transpose, tens_mul]
    simp only [hC]
    exact tens_one
  have hB : ∀ k, Bm l k * (Bm l k)ᵀ = 1 := by
    intro k; simp only [Bm]; split_ifs
    · exact B45_orth
    · simp
  have hA : ∀ k, Am l k * (Am l k)ᵀ = 1 := by
    intro k; simp only [Am]; split_ifs
    · exact J2_orth
    · simp
  refine ⟨orth _ hA, ?_⟩
  have hsq : tens (Am l) = tens (Bm l) * tens (Bm l) := by
    rw [tens_mul]
    congr 1
    funext k
    simp only [Am, Bm]; split_ifs
    · exact B45_sq.symm
    · simp
  have hd : (tens (Bm l)).det * (tens (Bm l)).det = 1 := by
    have := congrArg Matrix.det (orth _ hB)
    rwa [det_mul, det_transpose, det_one] at this
  rw [hsq, det_mul, hd]

theorem Am_hA : ∀ k, Am l k 0 0 = Am l k 1 1 ∧ Am l k 0 1 = - Am l k 1 0 := by
  intro k; simp only [Am]; split_ifs <;> simp [J2]

def qv (l : ℕ) : Fin l → Fin 2 := fun k => if k.val = 1 ∨ k.val = 2 then 1 else 0

theorem V0_q (n : ℕ) : V0 (n + 3) (qv (n + 3)) = -1 := by
  simp only [V0, vt, qv, Fin.prod_univ_succ]
  have : ∀ i : Fin n, ((((i.succ).succ).succ : Fin (n + 3)).val = 1 ∨
      (((i.succ).succ).succ : Fin (n + 3)).val = 2) = False := by
    intro i; simp only [Fin.val_succ, eq_iff_iff, iff_false]; omega
  simp [this]

theorem qv_ne (n : ℕ) : (0 : Fin (n + 3) → Fin 2) ≠ qv (n + 3) := by
  intro h
  have := congrFun h ⟨1, by omega⟩
  simp [qv] at this

noncomputable def gm (l : ℕ) : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
  Rot (Pi.single 0 1) (Pi.single (qv l) 1) (Real.pi / 2)

theorem single_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    (Pi.single a (1 : ℝ) : ι → ℝ) ⬝ᵥ Pi.single b 1 = if a = b then 1 else 0 := by
  rw [dotProduct_single, mul_one]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]

theorem gm_mem (n : ℕ) : gm (n + 3) ∈ Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ := by
  apply Rot_mem
  · rw [single_dot]; simp
  · rw [single_dot]; simp
  · rw [single_dot, if_neg (qv_ne n)]

theorem gmT_V0 (n : ℕ) : ((gm (n + 3))ᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ V0 (n + 3) =
    V0 (n + 3) - (2 : ℂ) • Pi.single 0 1 := by
  have hne := qv_ne n
  rw [gm, Rot_transpose]
  have hR : Rot (Pi.single 0 1) (Pi.single (qv (n + 3)) 1) (-(Real.pi / 2)) =
      1 + (-1 : ℝ) • PP (Pi.single 0 1) (Pi.single (qv (n + 3)) 1) +
        (-1 : ℝ) • JJ (Pi.single 0 1) (Pi.single (qv (n + 3)) 1) := by
    simp [Rot]
  rw [hR]
  funext x
  have hq := V0_q n
  have h0 : V0 (n + 3) 0 = 1 := vt_zero _
  simp only [PP, JJ, mulVec, dotProduct, map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
  simp only [Pi.single_apply, apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one,
    Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, mul_ite,
    one_mul, zero_mul, mul_one, mul_zero, neg_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_neg_distrib, Finset.sum_const_zero]
  by_cases hx0 : x = 0
  · subst hx0
    simp [hne, hq, h0]
    norm_num
  · by_cases hxq : x = qv (n + 3)
    · subst hxq
      simp [hne.symm, hq, h0]
    · simp [hx0, hxq]

theorem gm_orth (n : ℕ) : (gm (n + 3))ᵀ * gm (n + 3) = 1 := by
  have hne := qv_ne n
  rw [gm, Rot_transpose, Rot_add, neg_add_cancel, Rot_zero]
  · rw [single_dot]; simp
  · rw [single_dot]; simp
  · rw [single_dot, if_neg hne]

theorem lamA_Am_ne (l : ℕ) : lamA (Am l) ≠ 0 := by
  rw [lamA, Finset.prod_ne_zero_iff]
  intro k _
  simp only [Am]
  split_ifs <;> simp [J2]

theorem tensAm_col (n : ℕ) (x : Fin (n + 3) → Fin 2) (hx : x 0 = 0) : tens (Am (n + 3)) x 0 = 0 := by
  simp only [tens, of_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
  simp [Am, J2, hx]

theorem not_normal (n : ℕ) (A : Fin (n + 3) → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k 0 0 = A k 1 1 ∧ A k 0 1 = - A k 1 0) :
    tens A ≠ gm (n + 3) * tens (Am (n + 3)) * (gm (n + 3))ᵀ := by
  intro heq
  have hI : ∀ k : Fin (n + 3), (fun _ => Complex.I) k * (fun _ => Complex.I) k = -1 :=
    fun _ => by simp
  have e := eig A hA _ hI
  change _ = lamA A • V0 (n + 3) at e
  have em := eig (Am (n + 3)) Am_hA _ hI
  change _ *ᵥ V0 (n + 3) = lamA (Am (n + 3)) • V0 (n + 3) at em
  set f : ℝ →+* ℂ := Complex.ofRealHom
  have hmap : ∀ M : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ,
      M.map (fun r : ℝ => (r : ℂ)) = f.mapMatrix M := fun M => rfl
  rw [hmap] at e em
  rw [heq, map_mul, map_mul] at e
  have hgg : f.mapMatrix (gm (n + 3))ᵀ * f.mapMatrix (gm (n + 3)) = 1 := by
    rw [← map_mul, gm_orth, map_one]
  have e2 := congrArg (fun v => f.mapMatrix (gm (n + 3))ᵀ *ᵥ v) e
  simp only [mulVec_mulVec, mulVec_smul] at e2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hgg, Matrix.one_mul, ← mulVec_mulVec] at e2
  have hz := gmT_V0 n
  rw [hmap] at hz
  change _ *ᵥ (_ *ᵥ V0 (n + 3)) = _ at e2
  rw [hz, mulVec_sub, mulVec_smul, em] at e2
  have c0 := congrFun e2 0
  have cq := congrFun e2 (qv (n + 3))
  have hcol : ∀ x : Fin (n + 3) → Fin 2, x 0 = 0 →
      (f.mapMatrix (tens (Am (n + 3))) *ᵥ Pi.single 0 1) x = 0 := by
    intro x hx
    rw [mulVec_single_one]
    simp [RingHom.mapMatrix_apply, tensAm_col n x hx]
  have hq0 : qv (n + 3) 0 = 0 := by simp [qv]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol 0 rfl, hcol _ hq0, V0_q, vt_zero,
    Pi.single_apply, if_true, (qv_ne n).symm, if_false] at c0 cq
  have h0 : V0 (n + 3) 0 = 1 := vt_zero _
  rw [h0] at c0
  have : lamA (Am (n + 3)) = 0 := by linear_combination (c0 - cq) / 2
  exact lamA_Am_ne _ this

abbrev SOl (l : ℕ) := Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ

theorem cont_conj1 (m : SOl l) : Continuous (fun g : SOl l => g * m * g⁻¹) :=
  continuous_induced_rng.2 (by
    show Continuous fun g : SOl l => g.val * m.val * (g.val)ᵀ
    exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.matrix_transpose)

theorem cont_conj2 (m : SOl l) : Continuous (fun g : SOl l => g⁻¹ * m * g) :=
  continuous_induced_rng.2 (by
    show Continuous fun g : SOl l => (g.val)ᵀ * m.val * g.val
    exact (continuous_subtype_val.matrix_transpose.mul continuous_const).mul continuous_subtype_val)

theorem cont_conj3 (h : SOl l) : Continuous (fun g : SOl l => h * g * h⁻¹) :=
  continuous_induced_rng.2 (by
    show Continuous fun g : SOl l => h.val * g.val * (h⁻¹ : SOl l).val
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const)

theorem so2_hA (A : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    A.val 0 0 = A.val 1 1 ∧ A.val 0 1 = - A.val 1 0 := by
  have := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.2
  exact ⟨this.1, this.2.1⟩

theorem Am_mem (l : ℕ) (k : Fin l) : Am l k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  simp only [Am]; split_ifs <;> simp [J2]

end OMA.X_mo_486625

open OMA.X_mo_486625 in
theorem OMA.solution : type_of% @OMA.S_mo_486625.main := by
  intro l hl
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 3 := ⟨l - 3, by omega⟩
  rintro ⟨H, hHc, hHtop, hmax, hcc⟩
  set T := OMA.S_mo_486625.tensorSO2Set (n + 3) with hTdef
  have h1H : (1 : SOl (n + 3)) ∈ (H : Set (SOl (n + 3))) := H.one_mem
  have hTc : IsClosed T := by
    rw [← hcc]
    apply isClosed_of_closure_subset
    apply (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
    · exact subset_closure (mem_connectedComponentIn h1H)
    · exact closure_minimal (connectedComponentIn_subset _ _) hHc
  have conjT : ∀ h ∈ H, ∀ m ∈ T, h * m * h⁻¹ ∈ T := by
    intro h hh m hm
    rw [← hcc] at hm ⊢
    have hS := (isPreconnected_connectedComponentIn (x := (1 : SOl (n + 3)))
      (F := (H : Set (SOl (n + 3))))).image _ (cont_conj3 h).continuousOn
    refine hS.subset_connectedComponentIn ?_ ?_ ⟨m, hm, rfl⟩
    · exact ⟨1, mem_connectedComponentIn h1H, by simp⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact H.mul_mem (H.mul_mem hh (connectedComponentIn_subset _ _ hy)) (H.inv_mem hh)
  let K : Subgroup (SOl (n + 3)) :=
    { carrier := {g | ∀ m ∈ T, g * m * g⁻¹ ∈ T ∧ g⁻¹ * m * g ∈ T}
      mul_mem' := by
        intro a b ha hb m hm
        constructor
        · have := (ha _ (hb m hm).1).1
          simpa [mul_assoc] using this
        · have := (hb _ (ha m hm).2).2
          simpa [mul_assoc] using this
      one_mem' := by
        intro m hm
        simpa using hm
      inv_mem' := by
        intro a ha m hm
        simpa using And.symm (ha m hm) }
  have hKc : IsClosed (K : Set (SOl (n + 3))) := by
    have : (K : Set (SOl (n + 3))) = ⋂ m ∈ T, ((fun g => g * m * g⁻¹) ⁻¹' T ∩
        (fun g => g⁻¹ * m * g) ⁻¹' T) := by
      ext g
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      rfl
    rw [this]
    exact isClosed_biInter fun m _ => (hTc.preimage (cont_conj1 m)).inter
      (hTc.preimage (cont_conj2 m))
  have hHK : H ≤ K := fun h hh m hm =>
    ⟨conjT h hh m hm, by simpa using conjT h⁻¹ (H.inv_mem hh) m hm⟩
  have hKtop : K ≠ ⊤ := by
    intro hK
    let g : SOl (n + 3) := ⟨gm (n + 3), gm_mem n⟩
    have hg : g ∈ K := hK ▸ Subgroup.mem_top g
    let m : SOl (n + 3) := ⟨tens (Am (n + 3)), tensAm_mem⟩
    have hm : m ∈ T := ⟨fun k => ⟨Am (n + 3) k, Am_mem _ k⟩, rfl⟩
    obtain ⟨A, hA⟩ := (hg m hm).1
    exact not_normal n (fun k => (A k).val) (fun k => so2_hA (A k)) hA.symm
  have hKH : K = H := (hmax K hKc hHK).resolve_right hKtop
  have hu := uh_uh (l := n + 3)
  have hw := wh_wh (l := n + 3) (by omega)
  have huw := uh_wh (l := n + 3) (by omega)
  let R : ℝ → SOl (n + 3) := fun φ => ⟨Rot (uh (n + 3)) (wh (n + 3)) φ, Rot_mem hu hw huw φ⟩
  have hRK : ∀ φ, R φ ∈ K := by
    intro φ m hm
    obtain ⟨A, hA⟩ := hm
    have hcomm : R φ * m = m * R φ := by
      apply Subtype.ext
      show Rot (uh (n + 3)) (wh (n + 3)) φ * m.val = m.val * Rot (uh (n + 3)) (wh (n + 3)) φ
      rw [hA]
      obtain ⟨c1, c2⟩ := tens_comm (fun k => (A k).val) (fun k => so2_hA (A k)) (sc (n + 3))
      change Rot (uh (n + 3)) (wh (n + 3)) φ * tens (fun k => (A k).val) =
        tens (fun k => (A k).val) * Rot (uh (n + 3)) (wh (n + 3)) φ
      change _ * PP (uh (n + 3)) (wh (n + 3)) = PP (uh (n + 3)) (wh (n + 3)) * _ at c1
      change _ * JJ (uh (n + 3)) (wh (n + 3)) = JJ (uh (n + 3)) (wh (n + 3)) * _ at c2
      rw [Rot, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, smul_mul_assoc, smul_mul_assoc,
        Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, mul_smul_comm, mul_smul_comm, c1, c2]
    have hmT : m ∈ T := ⟨A, hA⟩
    constructor
    · rw [hcomm, mul_inv_cancel_right]; exact hmT
    · rw [mul_assoc, ← hcomm, inv_mul_cancel_left]; exact hmT
  have hRH : ∀ φ, R φ ∈ H := fun φ => hKH ▸ hRK φ
  have hRc : Continuous R := continuous_induced_rng.2 (by
    show Continuous fun φ : ℝ => Rot (uh (n + 3)) (wh (n + 3)) φ
    unfold Rot
    fun_prop)
  have hR0 : R 0 = 1 := Subtype.ext Rot_zero
  have hpi : R Real.pi ∈ T := by
    rw [← hcc]
    have hS := (isPreconnected_Icc (a := (0 : ℝ)) (b := Real.pi)).image R hRc.continuousOn
    refine hS.subset_connectedComponentIn ⟨0, ⟨le_refl _, Real.pi_pos.le⟩, hR0⟩ ?_
      ⟨Real.pi, ⟨Real.pi_pos.le, le_refl _⟩, rfl⟩
    rintro _ ⟨φ, _, rfl⟩
    exact hRH φ
  obtain ⟨A, hA⟩ := hpi
  exact Rpi_not_tens (by omega) (fun k => (A k).val) (fun k => so2_hA (A k)) hA.symm
