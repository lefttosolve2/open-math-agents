import OMAStatements.S_mo_294004

namespace OMA.P_mo_294004

open OMA.S_mo_294004 Matrix Real
open scoped Matrix

private lemma outer_mul {n : ℕ} (a b c d : V n) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

private lemma projector {n : ℕ} (a b : V n) (ha : a ⬝ᵥ a = 1)
    (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    minors a b * (minors a b).transpose = vecMulVec a a + vecMulVec b b := by
  have hba : b ⬝ᵥ a = 0 := (dotProduct_comm ..).trans hab
  simp [minors, sub_mul, mul_sub, outer_mul, ha, hb, hab, hba]

private lemma weight {θ : ℝ} (h₁ : 0 ≤ θ) (h₂ : θ < π/2) :
    angleWeight (cos θ ^ 2) * cos θ = θ / sin θ := by
  have hc := cos_pos_of_mem_Ioo (show θ ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], h₂⟩)
  have hθ : θ ≤ π := by linarith [pi_pos]
  have hs := sin_nonneg_of_nonneg_of_le_pi h₁ hθ
  have hid : 1-cos θ^2 = sin θ^2 := by linarith [sin_sq_add_cos_sq θ]
  rw [angleWeight, hid, sqrt_sq hc.le, sqrt_sq hs, arccos_cos h₁ hθ]
  field_simp [hc.ne']

private lemma column_deriv {n : ℕ} (θ : ℝ) (x u : V n) (i : Fin n) :
    HasDerivAt (fun t => column θ t x u i)
      (θ / sin θ * (u i - cos θ*x i)) 0 := by
  have h := (hasDerivAt_id (0:ℝ)).mul_const θ
  convert! (h.cos.mul_const (x i)).add
    ((h.sin.div_const (sin θ)).mul_const (u i - cos θ * x i)) using 1 <;>
    first | rfl | (simp [column] <;> ring) | ring

set_option maxHeartbeats 1400000 in
private lemma tangent {n : ℕ} (F : PrincipalFrames n) :
    endpointVelocity (minors F.x F.y) (minors F.u F.v) =
      let du := fun i => F.α / sin F.α * (F.u i - cos F.α * F.x i)
      let dv := fun i => F.β / sin F.β * (F.v i - cos F.β * F.y i)
      minors du F.y + minors F.x dv := by
  let A := minors F.x F.y
  let Q := vecMulVec F.u F.u + vecMulVec F.v F.v
  let P := vecMulVec F.x F.x + vecMulVec F.y F.y
  let T := P*Q
  let c := cos F.α
  let e := cos F.β
  have hxu : F.x ⬝ᵥ F.u = c := F.xu
  have hyv : F.y ⬝ᵥ F.v = e := F.yv
  have hux : F.u ⬝ᵥ F.x = c := (dotProduct_comm ..).trans hxu
  have hvy : F.v ⬝ᵥ F.y = e := (dotProduct_comm ..).trans hyv
  have hvx : F.v ⬝ᵥ F.x = 0 := (dotProduct_comm ..).trans F.xv
  have huy : F.u ⬝ᵥ F.y = 0 := (dotProduct_comm ..).trans F.yu
  have hT : T = c • vecMulVec F.x F.u + e • vecMulVec F.y F.v := by
    simp [T,P,Q,add_mul,mul_add,outer_mul,hxu,hyv,F.xv,F.yu]
  have hs : T.trace = c^2 + e^2 := by simp [hT,hxu,hyv]; ring
  have hss : (T*T).trace = c^4 + e^4 := by
    simp [hT,add_mul,mul_add,outer_mul,hux,hvy,hvx,huy,hxu,hyv]
    <;> ring
  have he : 0 < e := cos_pos_of_mem_Ioo ⟨by linarith [F.angle_zero,F.angle_order,pi_pos],F.angle_short⟩
  have hec : e ≤ c := cos_le_cos_of_nonneg_of_le_pi F.angle_zero
    (by linarith [F.angle_short,pi_pos]) F.angle_order
  have hd : sqrt (2*(T*T).trace - T.trace^2) = c^2-e^2 := by
    rw [hs,hss,show 2*(c^4+e^4)-(c^2+e^2)^2 = (c^2-e^2)^2 by ring]
    rw [sqrt_sq (by nlinarith [sq_nonneg (c-e),mul_nonneg he.le (sub_nonneg.mpr hec)])]
  have hz : (T.trace + sqrt (2*(T*T).trace - T.trace^2))/2 = c^2 := by rw [hd,hs]; ring
  have hw : (T.trace - sqrt (2*(T*T).trace - T.trace^2))/2 = e^2 := by rw [hd,hs]; ring
  let m := (angleWeight (c^2) - angleWeight (e^2))/(c^2-e^2)
  have hm : angleWeight (c^2) + m*(e^2-c^2) = angleWeight (e^2) := by
    by_cases hh : c^2=e^2
    · simp [hh]
    · dsimp [m]; field_simp [sub_ne_zero.mpr hh]; ring
  have hTA : T*A = c^2 • vecMulVec F.x F.y - e^2 • vecMulVec F.y F.x := by
    simp [hT,A,minors,add_mul,mul_sub,outer_mul,hux,hvy,hvx,huy,
      smul_smul,pow_two]
  have hpoly : angleWeight (c^2) • A + m • (T*A-c^2 • A) =
      angleWeight (c^2) • vecMulVec F.x F.y - angleWeight (e^2) • vecMulVec F.y F.x := by
    rw [hTA]
    dsimp [A,minors]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination -(vecMulVec F.y F.x i j)*hm
  have hvel : (Q-T) * (angleWeight (c^2) • vecMulVec F.x F.y -
      angleWeight (e^2) • vecMulVec F.y F.x) =
      angleWeight (c^2) • (c • vecMulVec F.u F.y - c^2 • vecMulVec F.x F.y) -
      angleWeight (e^2) • (e • vecMulVec F.v F.x - e^2 • vecMulVec F.y F.x) := by
    simp [Q,hT,sub_mul,add_mul,mul_sub,
      outer_mul,hux,hvy,hvx,huy,smul_smul,pow_two]
    <;> module
  have wc : angleWeight (c^2)*c = F.α/sin F.α :=
    weight F.angle_zero (F.angle_order.trans_lt F.angle_short)
  have we : angleWeight (e^2)*e = F.β/sin F.β :=
    weight (F.angle_zero.trans F.angle_order) F.angle_short
  let form (z w : ℝ) := (Q-T)*(angleWeight z • A +
    ((angleWeight z-angleWeight w)/(z-w)) • (T*A-z • A))
  let z := (T.trace + sqrt (2*(T*T).trace - T.trace^2))/2
  let w := (T.trace - sqrt (2*(T*T).trace - T.trace^2))/2
  have hvform : endpointVelocity A (minors F.u F.v) =
      form z w - (form z w).transpose := by
    unfold endpointVelocity A
    simp only [projector _ _ F.xx F.yy F.xy,projector _ _ F.uu F.vv F.uv]
    rfl
  change z = c^2 at hz
  change w = e^2 at hw
  rw [show endpointVelocity (minors F.x F.y) (minors F.u F.v) = _ from hvform,hz,hw]
  have hf : form (c^2) (e^2) =
      angleWeight (c^2) • (c • vecMulVec F.u F.y - c^2 • vecMulVec F.x F.y) -
      angleWeight (e^2) • (e • vecMulVec F.v F.x - e^2 • vecMulVec F.y F.x) := by
    change (Q-T)*(angleWeight (c^2) • A + m • (T*A-c^2 • A)) = _
    rw [hpoly,hvel]
  rw [hf]
  ext i j
  simp only [minors,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.transpose_apply,
    vecMulVec_apply,smul_eq_mul]
  rw [← wc,← we]
  dsimp only [c,e]
  ring

end OMA.P_mo_294004

open OMA.S_mo_294004 OMA.P_mo_294004 Matrix Real in
theorem OMA.solution : type_of% @OMA.S_mo_294004.main := by
  intro n F i j
  rw [tangent]
  have hx := column_deriv F.α F.x F.u
  have hy := column_deriv F.β F.y F.v
  convert! ((hx i).mul (hy j)).sub ((hy i).mul (hx j)) using 1 <;>
    first | rfl | (simp [minors,column,vecMulVec_apply] <;> ring) | ring

