import OMAStatements.S_mo_82502

open OMA.S_mo_82502

namespace OMA.P_mo_82502

lemma rad_ne (t : ℝ) : rad t ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.2 (by positivity : 0 < 1 + t ^ 2))

lemma rad_sq (t : ℝ) : rad t ^ 2 = 1 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma deriv_rad (t : ℝ) : HasDerivAt rad (t / rad t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_add 1).sqrt
    (ne_of_gt (by positivity : 0 < 1 + t ^ 2))
  convert h using 1 <;> try rfl
  change t / rad t = 2 * t ^ (2 - 1) * 1 / (2 * rad t)
  field_simp [rad_ne t]
  <;> ring

lemma deriv_ash (t : ℝ) : HasDerivAt ash (1 / rad t) t := by
  have hn : t + rad t ≠ 0 := by
    intro hz
    have he : rad t = -t := by linarith
    have hs := rad_sq t
    rw [he] at hs
    nlinarith
  convert ((hasDerivAt_id' t).add (deriv_rad t)).log hn using 1 <;> try rfl
  change 1 / rad t = (1 + t / rad t) / (t + rad t)
  field_simp [rad_ne t, hn]
  <;> ring

lemma deriv_f (t : ℝ) : HasDerivAt f (ash t) t := by
  convert (((hasDerivAt_id' t).mul (deriv_ash t)).sub (deriv_rad t)) using 1 <;> try rfl
  ring

lemma deriv_g (t : ℝ) : HasDerivAt g (rad t) t := by
  convert ((((hasDerivAt_id' t).mul (deriv_rad t)).add (deriv_ash t)).div_const 2) using 1 <;> try rfl
  field_simp [rad_ne t]
  nlinarith [rad_sq t]

lemma deriv_affine (b c t : ℝ) : HasDerivAt (fun u : ℝ => b + c * u) c t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul c).const_add b)

lemma deriv_vel (r s c b t : ℝ) (hc : c ≠ 0) :
    HasDerivAt (vel r s c b) (acc r s c b t) t := by
  have h := (((deriv_ash (b + c * t)).const_mul r).add
    ((deriv_rad (b + c * t)).const_mul s)).comp t (deriv_affine b c t)
  convert h.div_const c using 1 <;> try rfl
  unfold acc
  field_simp [hc, rad_ne (b + c * t)]
  <;> ring

lemma deriv_pos (r s c b t : ℝ) (hc : c ≠ 0) :
    HasDerivAt (pos r s c b) (vel r s c b t) t := by
  have h := (((deriv_f (b + c * t)).const_mul r).add
    ((deriv_g (b + c * t)).const_mul s)).comp t (deriv_affine b c t)
  convert h.div_const (c ^ 2) using 1 <;> try rfl
  unfold vel
  field_simp [hc]
  <;> ring

lemma eq_on_interval {T : ℝ} {p q d : ℝ → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, HasDerivAt p (d t) t)
    (hq : ∀ t ∈ Set.Icc 0 T, HasDerivAt q (d t) t)
    (h0 : p 0 = q 0) : ∀ t ∈ Set.Icc 0 T, p t = q t :=
  eq_of_has_deriv_right_eq
    (fun t ht => (hp t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (fun t ht => (hq t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (fun t ht => (hp t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hq t ht).continuousAt.continuousWithinAt) h0

end OMA.P_mo_82502

open OMA.P_mo_82502

theorem OMA.solution : type_of% @OMA.S_mo_82502.main := by
  intro r s c b T x₀ v₀ x₁ v₁ hc hT
  let k := v₀ - vel r s c b 0
  let V (t : ℝ) := k + vel r s c b t
  let X (t : ℝ) := x₀ + k * t + pos r s c b t - pos r s c b 0
  have hV (t : ℝ) : HasDerivAt V (acc r s c b t) t :=
    (deriv_vel r s c b t (ne_of_gt hc)).const_add k
  have hX (t : ℝ) : HasDerivAt X (V t) t := by
    have hk : HasDerivAt (fun u => x₀ + k * u) k t := deriv_affine x₀ k t
    exact (hk.add (deriv_pos r s c b t (ne_of_gt hc))).sub_const _
  have hV0 : V 0 = v₀ := by dsimp [V, k]; ring
  have hX0 : X 0 = x₀ := by dsimp [X]; ring
  have hVT : V T = v₀ + vel r s c b T - vel r s c b 0 := by
    dsimp [V, k]
    ring
  change Reach r s c b T x₀ v₀ x₁ v₁ ↔
    v₁ = v₀ + vel r s c b T - vel r s c b 0 ∧ x₁ = X T
  rw [← hVT]
  constructor
  · rintro ⟨x, v, hx0, hv0, hxT, hvT, hd⟩
    have hv := eq_on_interval (fun t ht => (hd t ht).2) (fun t _ => hV t)
      (hv0.trans hV0.symm)
    have hx := eq_on_interval
      (fun t ht => by simpa only [hv t ht] using (hd t ht).1)
      (fun t _ => hX t) (hx0.trans hX0.symm)
    have ht : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
    exact ⟨hvT.symm.trans (hv T ht), hxT.symm.trans (hx T ht)⟩
  · rintro ⟨hvT, hxT⟩
    exact ⟨X, V, hX0, hV0, hxT.symm, hvT.symm, fun t _ => ⟨hX t, hV t⟩⟩
