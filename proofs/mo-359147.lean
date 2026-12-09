import OMAStatements.S_mo_359147

open MvPolynomial Filter Topology

namespace MO359147

/-- The constant `K = (n + 3) (n + 1)`. -/
noncomputable def Kc (n : ℕ) : ℝ := ((n : ℝ) + 3) * ((n : ℝ) + 1)

lemma Kc_pos (n : ℕ) : 0 < Kc n := by unfold Kc; positivity

/-- First family: the curves `x + y ^ (n + 3) = c`. -/
def Fr (n : ℕ) (x y : ℝ) : ℝ := x + y ^ (n + 3)

/-- Second family, homogeneous coordinates `[A : B]` of the orthogonal trajectories
`K (x - c) y ^ (n + 1) + 1 = 0` together with the line `y = 0`. -/
noncomputable def Ar (n : ℕ) (x y : ℝ) : ℝ := Kc n * x * y ^ (n + 1) + 1

noncomputable def Br (n : ℕ) (y : ℝ) : ℝ := Kc n * y ^ (n + 1)

noncomputable def Pp (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ((X 0 + X 1 ^ (n + 3)) ^ 2 - X 2 + 1) *
    (-(1 + X 2) * ((C (Kc n) * X 0 * X 1 ^ (n + 1) + 1) ^ 2 + (C (Kc n) * X 1 ^ (n + 1)) ^ 2)
      - (C (Kc n) * X 1 ^ (n + 1)) ^ 2)

lemma eval_Pp (n : ℕ) (x y s : ℝ) :
    (Pp n).eval ![x, y, s] = (Fr n x y ^ 2 - s + 1) *
      (-(1 + s) * (Ar n x y ^ 2 + Br n y ^ 2) - Br n y ^ 2) := by
  simp [Pp, Fr, Ar, Br]

lemma S_pos (n : ℕ) (x y : ℝ) : 0 < Ar n x y ^ 2 + Br n y ^ 2 := by
  by_cases hy : y = 0
  · subst hy; simp [Ar, Br]
  · have hB : Br n y ≠ 0 := mul_ne_zero (Kc_pos n).ne' (pow_ne_zero _ hy)
    have := mul_self_pos.2 hB
    nlinarith [sq_nonneg (Ar n x y)]

lemma P2_neg (n : ℕ) (x y s : ℝ) (hs : 0 < s) :
    -(1 + s) * (Ar n x y ^ 2 + Br n y ^ 2) - Br n y ^ 2 < 0 := by
  have := S_pos n x y
  nlinarith [sq_nonneg (Br n y)]

lemma P1_pos (n : ℕ) (x y t : ℝ) (ht : t < 0) : 0 < Fr n x y ^ 2 - t + 1 := by
  nlinarith [sq_nonneg (Fr n x y)]

lemma eval_s_iff (n : ℕ) (x y s : ℝ) (hs : 0 < s) :
    (Pp n).eval ![x, y, s] = 0 ↔ Fr n x y ^ 2 = s - 1 := by
  rw [eval_Pp, mul_eq_zero, or_iff_left (P2_neg n x y s hs).ne]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

lemma eval_t_iff (n : ℕ) (x y t : ℝ) (ht : t < 0) :
    (Pp n).eval ![x, y, t] = 0 ↔
      (1 + t) * (Ar n x y ^ 2 + Br n y ^ 2) + Br n y ^ 2 = 0 := by
  rw [eval_Pp, mul_eq_zero, or_iff_right (P1_pos n x y t ht).ne']
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

lemma ev_sq {X : Type*} [TopologicalSpace X] (u : X → ℝ) (hu : Continuous u) (p : X) :
    ∀ᶠ q in 𝓝 p, (u q ^ 2 = u p ^ 2 ↔ u q = u p) := by
  by_cases h0 : u p = 0
  · refine Filter.Eventually.of_forall (fun q => ?_)
    rw [h0]
    simp
  · have hne : ∀ᶠ q in 𝓝 p, u q + u p ≠ 0 :=
      (hu.add continuous_const).continuousAt.eventually_ne (by
        intro h; apply h0; simp only [Pi.add_apply] at h; linarith)
    filter_upwards [hne] with q hq
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd (by linarith) hq
    · intro h; exact Or.inl h

lemma ev_sq2 {X : Type*} [TopologicalSpace X] (u v : X → ℝ) (hu : Continuous u)
    (hv : Continuous v) (p : X) (hp : u p + v p ≠ 0) :
    ∀ᶠ q in 𝓝 p, (u q ^ 2 = v q ^ 2 ↔ u q - v q = 0) := by
  have hne : ∀ᶠ q in 𝓝 p, u q + v q ≠ 0 := (hu.add hv).continuousAt.eventually_ne hp
  filter_upwards [hne] with q hq
  rw [sq_eq_sq_iff_eq_or_eq_neg, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd (by linarith) hq
  · intro h; exact Or.inl h

lemma key_iff (a b a' b' t : ℝ) (hS : 0 < a ^ 2 + b ^ 2)
    (h : (1 + t) * (a ^ 2 + b ^ 2) + b ^ 2 = 0) :
    (1 + t) * (a' ^ 2 + b' ^ 2) + b' ^ 2 = 0 ↔ (a' * b) ^ 2 = (a * b') ^ 2 := by
  constructor
  · intro h'
    linear_combination (-(a ^ 2 + b ^ 2)) * h' + (a' ^ 2 + b' ^ 2) * h
  · intro h'
    have : (a ^ 2 + b ^ 2) * ((1 + t) * (a' ^ 2 + b' ^ 2) + b' ^ 2) = 0 := by
      linear_combination (a' ^ 2 + b' ^ 2) * h - h'
    exact (mul_eq_zero.1 this).resolve_left hS.ne'

lemma hasFDerivAt_F (n : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => Fr n q.1 q.2)
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((n + 3 : ℝ) * p.2 ^ (n + 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow (n + 3))
  refine h.congr_fderiv ?_
  ext <;> simp

lemma hasFDerivAt_G (n : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => Ar n q.1 q.2 * Br n p.2 - Ar n p.1 p.2 * Br n q.2)
      ((Br n p.2 * (Kc n * p.2 ^ (n + 1))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Br n p.2 * (Kc n * p.1 * ((n + 1 : ℝ) * p.2 ^ n)) -
          Ar n p.1 p.2 * (Kc n * ((n + 1 : ℝ) * p.2 ^ n))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hA := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (Kc n)).mul
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow (n + 1))).add_const 1
  have hB := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow (n + 1)).const_mul (Kc n)
  have h := (hA.mul_const (Br n p.2)).sub (hB.const_mul (Ar n p.1 p.2))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]
  ring

end MO359147

open MO359147

theorem OMA.solution : type_of% @OMA.S_mo_359147.main := by
  intro n
  refine ⟨Pp n, ?_, ?_, ?_⟩
  · intro p
    constructor
    · refine ⟨1 + Fr n p.1 p.2 ^ 2, ⟨by positivity, ?_⟩, ?_⟩
      · rw [eval_s_iff n _ _ _ (by positivity)]
        ring
      · rintro s ⟨hs, h⟩
        rw [eval_s_iff n _ _ _ hs] at h
        linarith
    · have hS := S_pos n p.1 p.2
      have hq : 0 ≤ Br n p.2 ^ 2 / (Ar n p.1 p.2 ^ 2 + Br n p.2 ^ 2) := by positivity
      have ht0 : -1 - Br n p.2 ^ 2 / (Ar n p.1 p.2 ^ 2 + Br n p.2 ^ 2) < 0 := by linarith
      refine ⟨-1 - Br n p.2 ^ 2 / (Ar n p.1 p.2 ^ 2 + Br n p.2 ^ 2), ⟨ht0, ?_⟩, ?_⟩
      · rw [eval_t_iff n _ _ _ ht0]
        have hd : Br n p.2 ^ 2 / (Ar n p.1 p.2 ^ 2 + Br n p.2 ^ 2) *
            (Ar n p.1 p.2 ^ 2 + Br n p.2 ^ 2) = Br n p.2 ^ 2 := div_mul_cancel₀ _ hS.ne'
        linear_combination (-1 : ℝ) * hd
      · rintro t ⟨ht, h⟩
        rw [eval_t_iff n _ _ _ ht] at h
        have hd : Br n p.2 ^ 2 / (Ar n p.1 p.2 ^ 2 + Br n p.2 ^ 2) = -(1 + t) := by
          rw [div_eq_iff hS.ne']
          linear_combination h
        linarith
  · intro p s t hs ht hPs hPt
    rw [eval_s_iff n _ _ _ hs] at hPs
    rw [eval_t_iff n _ _ _ ht] at hPt
    have hS := S_pos n p.1 p.2
    have hevF := ev_sq (fun q : ℝ × ℝ => Fr n q.1 q.2) (by unfold Fr; fun_prop) p
    by_cases hy : p.2 = 0
    · have hA : Ar n p.1 p.2 = 1 := by simp [Ar, hy]
      have hB : Br n p.2 = 0 := by simp [Br, hy]
      have ht1 : t = -1 := by
        rw [hA, hB] at hPt
        linarith
      refine ⟨fun q => Fr n q.1 q.2, fun q => q.2, 1, (n + 3 : ℝ) * p.2 ^ (n + 2), 0, 1,
        ?_, ?_, ?_, hasFDerivAt_F n p, ?_, ?_, ?_, ?_⟩
      · unfold Fr; fun_prop
      · fun_prop
      · filter_upwards [hevF] with q hq
        constructor
        · rw [eval_s_iff n _ _ _ hs, ← hPs]
          exact hq
        · rw [eval_t_iff n _ _ _ ht, ht1]
          simp [Br, hy, (Kc_pos n).ne']
      · refine (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).congr_fderiv ?_
        ext <;> simp
      · positivity
      · norm_num
      · simp [hy]
    · have hBp : Br n p.2 ≠ 0 := mul_ne_zero (Kc_pos n).ne' (pow_ne_zero _ hy)
      have hD : Br n p.2 * (Kc n * p.1 * ((n + 1 : ℝ) * p.2 ^ n)) -
          Ar n p.1 p.2 * (Kc n * ((n + 1 : ℝ) * p.2 ^ n)) = -(Kc n * (n + 1 : ℝ) * p.2 ^ n) := by
        simp only [Ar, Br]; ring
      have hD0 : -(Kc n * (n + 1 : ℝ) * p.2 ^ n) ≠ 0 :=
        neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (Kc_pos n).ne' (by positivity))
          (pow_ne_zero _ hy))
      have hevG : ∀ᶠ q in 𝓝 p,
          ((Ar n q.1 q.2 * Br n p.2) ^ 2 = (Ar n p.1 p.2 * Br n q.2) ^ 2 ↔
            Ar n q.1 q.2 * Br n p.2 - Ar n p.1 p.2 * Br n q.2 = 0) := by
        by_cases hA0 : Ar n p.1 p.2 = 0
        · refine Filter.Eventually.of_forall (fun q => ?_)
          rw [hA0]
          simp
        · exact ev_sq2 (fun q : ℝ × ℝ => Ar n q.1 q.2 * Br n p.2)
            (fun q : ℝ × ℝ => Ar n p.1 p.2 * Br n q.2) (by unfold Ar; fun_prop)
            (by unfold Br; fun_prop) p (by
              intro h0
              have : 2 * (Ar n p.1 p.2 * Br n p.2) = 0 := by linarith
              rcases mul_eq_zero.1 this with h1 | h1
              · norm_num at h1
              · rcases mul_eq_zero.1 h1 with h2 | h2
                · exact hA0 h2
                · exact hBp h2)
      refine ⟨fun q => Fr n q.1 q.2,
        fun q => Ar n q.1 q.2 * Br n p.2 - Ar n p.1 p.2 * Br n q.2, 1,
        (n + 3 : ℝ) * p.2 ^ (n + 2), Br n p.2 * (Kc n * p.2 ^ (n + 1)),
        Br n p.2 * (Kc n * p.1 * ((n + 1 : ℝ) * p.2 ^ n)) -
          Ar n p.1 p.2 * (Kc n * ((n + 1 : ℝ) * p.2 ^ n)),
        ?_, ?_, ?_, hasFDerivAt_F n p, hasFDerivAt_G n p, ?_, ?_, ?_⟩
      · unfold Fr; fun_prop
      · unfold Ar Br; fun_prop
      · filter_upwards [hevF, hevG] with q hq hq2
        constructor
        · rw [eval_s_iff n _ _ _ hs, ← hPs]
          exact hq
        · rw [eval_t_iff n _ _ _ ht, key_iff _ _ _ _ t hS hPt, hq2, sub_self]
      · positivity
      · rw [hD]
        have := mul_self_pos.2 hD0
        nlinarith [sq_nonneg (Br n p.2 * (Kc n * p.2 ^ (n + 1)))]
      · rw [hD]
        simp only [Br, Kc]
        ring
  · intro y x
    rw [eval_s_iff n _ _ _ one_pos, sub_self, pow_eq_zero_iff two_ne_zero]
    unfold Fr
    constructor
    · intro h; linarith
    · intro h; rw [h]; ring
