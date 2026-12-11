import OMAStatements.S_mo_235481
import Mathlib.Tactic

open OMA.S_mo_235481

namespace OMA.P_mo_235481

lemma cross_identity (a b c d e f g h i : ℝ)
    (h1 : a^2+b^2+c^2=1) (h2 : d^2+e^2+f^2=1) (h3 : g^2+h^2+i^2=1)
    (h23 : d*g+e*h+f*i=0)
    (hd : a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)=1) :
    a = e*i-f*h ∧ b = f*g-d*i ∧ c = d*h-e*g := by
  have hs : (a-(e*i-f*h))^2+(b-(f*g-d*i))^2+(c-(d*h-e*g))^2=0 := by
    linear_combination h1 + (g^2+h^2+i^2)*h2 + h3 - (d*g+e*h+f*i)*h23 - 2*hd
  have ha := sq_nonneg (a-(e*i-f*h))
  have hb := sq_nonneg (b-(f*g-d*i))
  have hc := sq_nonneg (c-(d*h-e*g))
  have ha' : (a-(e*i-f*h))^2=0 := by linarith
  have hb' : (b-(f*g-d*i))^2=0 := by linarith
  have hc' : (c-(d*h-e*g))^2=0 := by linarith
  exact ⟨sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp ha'), sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hb'),
    sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hc')⟩

lemma col (Y : Mat3) (ho : mat3Mul (mat3Transpose Y) Y = mat3One)
    (i j : Fin 3) :
    Y 0 i * Y 0 j + Y 1 i * Y 1 j + Y 2 i * Y 2 j =
      if i=j then 1 else 0 := by
  simpa [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three] using
    congrFun (congrFun ho i) j

lemma boundJ (Y : Mat3) (hY : isSO3 Y) : 0 ≤ objJ Y ∧ objJ Y ≤ 1 := by
  obtain ⟨ho, hd⟩ := hY
  have h0 : Y 0 0 ^ 2 + Y 1 0 ^ 2 + Y 2 0 ^ 2 = 1 := by
    simpa [pow_two] using col Y ho 0 0
  have h1 : Y 0 1 ^ 2 + Y 1 1 ^ 2 + Y 2 1 ^ 2 = 1 := by
    simpa [pow_two] using col Y ho 1 1
  have h2 : Y 0 2 ^ 2 + Y 1 2 ^ 2 + Y 2 2 ^ 2 = 1 := by
    simpa [pow_two] using col Y ho 2 2
  have h12 : Y 0 1 * Y 0 2 + Y 1 1 * Y 1 2 + Y 2 1 * Y 2 2 = 0 := by
    simpa using col Y ho 1 2
  have h20 : Y 0 2 * Y 0 0 + Y 1 2 * Y 1 0 + Y 2 2 * Y 2 0 = 0 := by
    simpa using col Y ho 2 0
  have h01 : Y 0 0 * Y 0 1 + Y 1 0 * Y 1 1 + Y 2 0 * Y 2 1 = 0 := by
    simpa using col Y ho 0 1
  unfold mat3Det at hd
  have k0 := cross_identity (Y 0 0) (Y 1 0) (Y 2 0) (Y 0 1) (Y 1 1) (Y 2 1)
    (Y 0 2) (Y 1 2) (Y 2 2) h0 h1 h2 h12 (by linear_combination hd)
  have k1 := cross_identity (Y 0 1) (Y 1 1) (Y 2 1) (Y 0 2) (Y 1 2) (Y 2 2)
    (Y 0 0) (Y 1 0) (Y 2 0) h1 h2 h0 h20 (by linear_combination hd)
  have k2 := cross_identity (Y 0 2) (Y 1 2) (Y 2 2) (Y 0 0) (Y 1 0) (Y 2 0)
    (Y 0 1) (Y 1 1) (Y 2 1) h2 h0 h1 h01 (by linear_combination hd)
  have ht : (1+Y 0 0+Y 1 1+Y 2 2)^2 + (Y 2 1-Y 1 2)^2 +
      (Y 0 2-Y 2 0)^2 + (Y 1 0-Y 0 1)^2 = 4*(1+Y 0 0+Y 1 1+Y 2 2) := by
    linear_combination h0 + h1 + h2 - 2*k0.1 - 2*k1.2.1 - 2*k2.2.2
  have ht' : 0 ≤ 1+Y 0 0+Y 1 1+Y 2 2 := by
    nlinarith only [ht, sq_nonneg (1+Y 0 0+Y 1 1+Y 2 2),
      sq_nonneg (Y 2 1-Y 1 2), sq_nonneg (Y 0 2-Y 2 0), sq_nonneg (Y 1 0-Y 0 1)]
  have ha : -1 ≤ Y 0 0 ∧ Y 0 0 ≤ 1 := by
    constructor <;> nlinarith only [h0, sq_nonneg (Y 1 0), sq_nonneg (Y 2 0)]
  have hb : -1 ≤ Y 1 1 ∧ Y 1 1 ≤ 1 := by
    constructor <;> nlinarith only [h1, sq_nonneg (Y 0 1), sq_nonneg (Y 2 1)]
  have hc : Y 2 2 ≤ 1 := by nlinarith only [h2, sq_nonneg (Y 0 2), sq_nonneg (Y 1 2)]
  unfold objJ
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma vec3two {α : Type*} (a : α) (b : Fin 2 → α) :
    Matrix.vecCons a b (2 : Fin 3) = b 1 := rfl

lemma rotX_explicit (t : ℝ) : rotX t =
    ![![1, 0, 0], ![0, Real.cos t, -Real.sin t], ![0, Real.sin t, Real.cos t]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma rotY_explicit (t : ℝ) : rotY t =
    ![![Real.cos t, 0, Real.sin t], ![0, 1, 0], ![-Real.sin t, 0, Real.cos t]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma hat_explicit (a b c : ℝ) : hat a b c =
    ![![0, -c, b], ![c, 0, -a], ![-b, a, 0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma bracket : mat3Comm (hat 1 0 0) (hat 0 1 0) = hat 0 0 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [mat3Comm, mat3Mul, hat_explicit, vec3two, Fin.sum_univ_three]

lemma preserve (y y' : Fin 3 → ℝ → ℝ) (w : ℝ → ℝ)
    (hy : ∀ i t, HasDerivAt (y i) (y' i t) t)
    (hw : ∀ i t, y' i t = mat3Vec
      (fun r c => hat 1 0 0 r c + w t * hat 0 1 0 r c) (fun j => y j t) i) :
    ∀ t : ℝ, ∑ i : Fin 3, (y i t)^2 = ∑ i : Fin 3, (y i 0)^2 := by
  have hD (t : ℝ) : HasDerivAt (fun x => (y 0 x)^2 + (y 1 x)^2 + (y 2 x)^2) 0 t := by
    have h := (((hy 0 t).pow 2).add ((hy 1 t).pow 2)).add ((hy 2 t).pow 2)
    apply h.congr_deriv
    rw [hw 0 t, hw 1 t, hw 2 t]
    norm_num [mat3Vec, hat_explicit, vec3two, Fin.sum_univ_three]
    ring
  intro t
  simpa [Fin.sum_univ_three] using
    is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt) (fun x => (hD x).deriv) t 0

lemma rotSO (t : ℝ) : isSO3 (rotX t) := by
  have h := Real.sin_sq_add_cos_sq t
  constructor
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mat3Mul, mat3Transpose, mat3One, rotX_explicit, vec3two, Fin.sum_univ_three] <;>
      nlinarith
  · norm_num [mat3Det, rotX_explicit, vec3two]
    nlinarith

lemma rotDeriv (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun τ => rotX τ i j) (mat3Mul (hat 1 0 0) (rotX t) i j) t := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rotX_explicit, mat3Mul, hat_explicit, vec3two, Fin.sum_univ_three] <;>
    first | exact hasDerivAt_const t _ | exact Real.hasDerivAt_cos t |
      exact Real.hasDerivAt_sin t | exact (Real.hasDerivAt_sin t).neg

lemma conjRot (t : ℝ) :
    mat3Mul (mat3Mul (rotX t) (hat 0 1 0)) (mat3Transpose (rotX t)) =
      hat 0 (Real.cos t) (Real.sin t) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mat3Mul, mat3Transpose, rotX_explicit, hat_explicit, vec3two, Fin.sum_univ_three]

end OMA.P_mo_235481

open OMA.P_mo_235481

theorem OMA.solution : type_of% @OMA.S_mo_235481.main := by
  refine ⟨⟨bracket, ?_, preserve⟩, ⟨rotSO, rotDeriv, conjRot, ?_⟩,
    ⟨boundJ, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b c i j
    rw [bracket]
    fin_cases i <;> fin_cases j <;> norm_num [hat_explicit, vec3two] <;> ring
  · intro T dw
    simp only [conjRot]
    simp [hat_explicit, vec3two]
  · norm_num [objJ, mat3One]
  · norm_num [objJ, mat3Mul, rotX_explicit, rotY_explicit, vec3two, Fin.sum_univ_three, Real.sin_pi, Real.cos_pi]
  · norm_num [objJ, rotX_explicit, vec3two, Real.cos_pi]
  · intro θ h
    simp [objJ, rotX_explicit, vec3two, Real.cos_add, Real.cos_pi, Real.sin_pi]
    linarith
  · intro θ h
    norm_num [objJ, mat3Mul, rotY_explicit, rotX_explicit, vec3two, Fin.sum_univ_three, Real.sin_pi, Real.cos_pi]
    linarith
  · intro c₂ c₃
    dsimp
    constructor
    · norm_num [objJ, mat3Mul, hat_explicit, rotX_explicit, vec3two, Fin.sum_univ_three, Real.sin_pi, Real.cos_pi]
      exact hasDerivAt_const (0 : ℝ) _
    · have h : (3 * mat3Mul (mat3Mul (hat 0 c₂ c₃) (hat 0 c₂ c₃)) (rotX Real.pi) 0 0 +
          2 * mat3Mul (mat3Mul (hat 0 c₂ c₃) (hat 0 c₂ c₃)) (rotX Real.pi) 1 1 +
          mat3Mul (mat3Mul (hat 0 c₂ c₃) (hat 0 c₂ c₃)) (rotX Real.pi) 2 2) / 10 =
          -(2*c₂^2+c₃^2)/10 := by
        norm_num [mat3Mul, hat_explicit, rotX_explicit, vec3two, Fin.sum_univ_three, Real.sin_pi, Real.cos_pi]
        ring
      refine ⟨h, ?_⟩
      rw [h]
      rintro (hn | hn)
      · nlinarith [sq_pos_of_ne_zero hn, sq_nonneg c₃]
      · nlinarith [sq_pos_of_ne_zero hn, sq_nonneg c₂]
