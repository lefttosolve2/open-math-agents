import OMAStatements.S_mo_294004

namespace OMA.S_mo_294004
open Matrix Real
open scoped Matrix

lemma oma_outer {n : ℕ} (x y u v : V n) :
    vecMulVec x y * vecMulVec u v = (y ⬝ᵥ u) • vecMulVec x v := by
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  change x i * ((y ⬝ᵥ u) * v j) = (y ⬝ᵥ u) * (x i * v j)
  ring

lemma oma_trans {n : ℕ} (x y : V n) :
    (vecMulVec x y).transpose = vecMulVec y x := by
  ext i j
  exact mul_comm _ _

lemma oma_trace {n : ℕ} (x y : V n) : (vecMulVec x y).trace = x ⬝ᵥ y := by
  rfl

lemma oma_proj {n : ℕ} (x y : V n) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hxy : x ⬝ᵥ y = 0) :
    minors x y * (minors x y).transpose = vecMulVec x x + vecMulVec y y := by
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hxy
  simp only [minors, transpose_sub, oma_trans, sub_mul, mul_sub, oma_outer,
    hx, hy, hxy, hyx, one_smul, zero_smul]
  abel

lemma oma_column {n : ℕ} (θ : ℝ) (x u : V n) (i : Fin n) :
    HasDerivAt (fun t => column θ t x u i) (θ / sin θ * (u i - cos θ * x i)) 0 := by
  have h : HasDerivAt (fun t : ℝ => t * θ) θ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const θ
  simpa [column, Pi.add_def] using (h.cos.mul_const (x i)).add
    ((h.sin.div_const (sin θ)).mul_const (u i - cos θ * x i))

lemma oma_weight (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ < π / 2) :
    angleWeight (cos θ ^ 2) * cos θ = θ / sin θ := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [pi_pos])
  have he : 1 - cos θ ^ 2 = sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  rw [angleWeight, he, sqrt_sq hc.le, sqrt_sq hs, arccos_cos h₀ (by linarith [pi_pos])]
  calc
    θ / (cos θ * sin θ) * cos θ = (θ * cos θ) / (cos θ * sin θ) := by ring
    _ = θ / sin θ := by rw [mul_comm θ, mul_div_mul_left _ _ hc.ne']

lemma oma_discr (a b : ℝ) (h : b ≤ a) :
    sqrt (2 * (a^2 + b^2) - (a+b)^2) = a - b := by
  rw [show 2 * (a^2 + b^2) - (a+b)^2 = (a-b)^2 by ring, sqrt_sq (sub_nonneg.mpr h)]

lemma oma_blend {n : ℕ} (E G : M n) (a b : ℝ) :
    angleWeight a • (E - G) + ((angleWeight a - angleWeight b)/(a-b)) •
      (a • E - b • G - a • (E - G)) = angleWeight a • E - angleWeight b • G := by
  by_cases h : a = b
  · subst b
    simp [smul_sub]
  · let m := (angleWeight a - angleWeight b)/(a-b)
    have hm : m * (a-b) = angleWeight a - angleWeight b :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    change angleWeight a • (E-G) + m • (a • E - b • G - a • (E-G)) = _
    have hp : a • E - b • G - a • (E-G) = (a-b) • G := by module
    rw [hp, smul_smul, hm]
    module

lemma oma_velocity {n : ℕ} (F : PrincipalFrames n) (i j : Fin n) :
    endpointVelocity (minors F.x F.y) (minors F.u F.v) i j =
    (F.α / sin F.α * (F.u i - cos F.α * F.x i)) * F.y j +
      F.x i * (F.β / sin F.β * (F.v j - cos F.β * F.y j)) -
    ((F.β / sin F.β * (F.v i - cos F.β * F.y i)) * F.x j +
      F.y i * (F.α / sin F.α * (F.u j - cos F.α * F.x j))) := by
  let ca := cos F.α
  let cb := cos F.β
  let a := ca^2
  let b := cb^2
  let A := minors F.x F.y
  let B := minors F.u F.v
  let P := A * A.transpose
  let Q := B * B.transpose
  let T := P * Q
  let E := vecMulVec F.x F.y
  let G := vecMulVec F.y F.x
  have hP : P = vecMulVec F.x F.x + vecMulVec F.y F.y := oma_proj _ _ F.xx F.yy F.xy
  have hQ : Q = vecMulVec F.u F.u + vecMulVec F.v F.v := oma_proj _ _ F.uu F.vv F.uv
  have hux : F.u ⬝ᵥ F.x = ca := (dotProduct_comm _ _).trans F.xu
  have hvy : F.v ⬝ᵥ F.y = cb := (dotProduct_comm _ _).trans F.yv
  have hvx : F.v ⬝ᵥ F.x = 0 := (dotProduct_comm _ _).trans F.xv
  have huy : F.u ⬝ᵥ F.y = 0 := (dotProduct_comm _ _).trans F.yu
  have hT : T = ca • vecMulVec F.x F.u + cb • vecMulVec F.y F.v := by
    change P * Q = _
    simp only [hP, hQ, add_mul, mul_add, oma_outer, F.xu, F.yv, F.xv, F.yu,
      zero_smul, add_zero, zero_add, ca, cb]
  have hs : T.trace = a + b := by
    rw [hT, trace_add, trace_smul, trace_smul, oma_trace, oma_trace, F.xu, F.yv]
    change ca * ca + cb * cb = _
    simp only [a, b, pow_two]
  have ht : (T*T).trace = a^2 + b^2 := by
    rw [hT]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, oma_outer, hux, hvy,
      hvx, huy, zero_smul, smul_zero, add_zero, zero_add, trace_add, trace_smul,
      oma_trace, F.xu, F.yv, smul_eq_mul, ca, cb, a, b]
    ring
  have hTA : T * A = a • E - b • G := by
    change T * (E - G) = _
    simp only [hT, mul_sub, add_mul, smul_mul_assoc, E, G, oma_outer, hux, hvy,
      hvx, huy, zero_smul, smul_zero, add_zero, zero_add, smul_smul, a, b, pow_two]
  have hab : b ≤ a := by
    have hβ : 0 ≤ F.β := F.angle_zero.trans F.angle_order
    have hc : 0 ≤ cb := (cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos, hβ], F.angle_short⟩).le
    have hh : cb ≤ ca := cos_le_cos_of_nonneg_of_le_pi F.angle_zero
      (by linarith only [F.angle_short, pi_pos]) F.angle_order
    exact pow_le_pow_left₀ hc hh 2
  let d := sqrt (2 * (T*T).trace - T.trace^2)
  let z := (T.trace+d)/2
  let w := (T.trace-d)/2
  have hd : d = a-b := by
    dsimp only [d]
    rw [hs, ht, oma_discr a b hab]
  have hz : z = a := by dsimp only [z]; rw [hs, hd]; ring
  have hw : w = b := by dsimp only [w]; rw [hs, hd]; ring
  have hE : (Q-T) * E = ca • (vecMulVec F.u F.y - ca • E) := by
    simp only [hQ, hT, sub_mul, add_mul, smul_mul_assoc, E, oma_outer, hux, hvx,
      zero_smul, smul_zero, add_zero, smul_sub, smul_smul]
  have hG : (Q-T) * G = cb • (vecMulVec F.v F.x - cb • G) := by
    simp only [hQ, hT, sub_mul, add_mul, smul_mul_assoc, G, oma_outer, huy, hvy,
      zero_smul, smul_zero, zero_add, smul_sub, smul_smul]
  let K := (Q-T) * (angleWeight z • A + ((angleWeight z-angleWeight w)/(z-w)) • (T*A-z • A))
  have hk : K = (F.α / sin F.α) • (vecMulVec F.u F.y - ca • E) -
      (F.β / sin F.β) • (vecMulVec F.v F.x - cb • G) := by
    dsimp only [K]
    rw [hz, hw, hTA]
    change (Q-T) * (angleWeight a • (E-G) + ((angleWeight a-angleWeight b)/(a-b)) •
      (a • E - b • G - a • (E-G))) = _
    rw [oma_blend, mul_sub, mul_smul_comm, mul_smul_comm, hE, hG, smul_smul, smul_smul]
    change (angleWeight (cos F.α ^ 2) * cos F.α) • _ -
      (angleWeight (cos F.β ^ 2) * cos F.β) • _ = _
    rw [oma_weight _ F.angle_zero (F.angle_order.trans_lt F.angle_short),
      oma_weight _ (F.angle_zero.trans F.angle_order) F.angle_short]
  change (K - K.transpose) i j = _
  rw [hk]
  simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, E, G, ca, cb]
  ring

end OMA.S_mo_294004

open OMA.S_mo_294004 in
theorem OMA.solution : type_of% @OMA.S_mo_294004.main := by
  intro n F i j
  rw [oma_velocity]
  have h := ((oma_column F.α F.x F.u i).mul (oma_column F.β F.y F.v j)).sub
    ((oma_column F.β F.y F.v i).mul (oma_column F.α F.x F.u j))
  simpa only [minors, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.mul_def, Pi.sub_def,
    column, zero_mul, Real.cos_zero, one_mul, Real.sin_zero, zero_div, zero_add, add_zero] using h
