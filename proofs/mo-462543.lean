import OMAStatements.S_mo_462543

namespace OMA.X_mo_462543

open Quaternion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Straight-line interpolation between `x` and the collapsing vector field. -/
noncomputable def vv (e : E) (s : ℝ) (x : E) : E :=
  ((1 - s) * inner ℝ x e + s * (2 * inner ℝ x e - 1)) • e +
    ((1 - s) + s * max (inner ℝ x e) 0) • (x - inner ℝ x e • e)

theorem vv_ne (e : E) (he : ‖e‖ = 1) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : E)
    (hx : ‖x‖ = 1) : vv e s x ≠ 0 := by
  intro h
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hye : inner ℝ (x - inner ℝ x e • e) e = (0 : ℝ) := by
    rw [inner_sub_left, real_inner_smul_left, hee]; ring
  have ha : (1 - s) * inner ℝ x e + s * (2 * inner ℝ x e - 1) = 0 := by
    have := congrArg (fun v => inner ℝ v e) h
    simp only [vv, inner_add_left, real_inner_smul_left, hee, inner_zero_left] at this
    rw [hye, mul_zero, add_zero, mul_one] at this
    exact this
  set t := inner ℝ x e with ht
  have hb : ((1 - s) + s * max t 0) • (x - t • e) = 0 := by
    have h' := h
    simp only [vv] at h'
    rw [ha, zero_smul, zero_add] at h'
    exact h'
  rcases smul_eq_zero.1 hb with hb | hb
  · have hm := le_max_right t 0
    have h1 : 1 - s = 0 := by nlinarith
    have hs : s = 1 := by linarith
    subst hs
    have hm0 : max t 0 = 0 := by linarith
    have ht0 : t ≤ 0 := by have := le_max_left t 0; linarith
    linarith
  · have hx' : x = t • e := sub_eq_zero.1 hb
    have habs : |t| = 1 := by
      rw [hx', norm_smul, he, Real.norm_eq_abs] at hx; simpa using hx
    rcases (abs_eq zero_le_one).1 habs with h1 | h1 <;> rw [h1] at ha <;> nlinarith

theorem vv_zero (e : E) (x : E) : vv e 0 x = x := by
  simp [vv]

theorem vv_one (e : E) (x : E) (hx : inner ℝ x e ≤ (0 : ℝ)) :
    vv e 1 x = (2 * inner ℝ x e - 1) • e := by
  simp [vv, max_eq_right hx]

/-- The homotopy on the unit sphere, normalising `vv`. -/
noncomputable def HH (e : E) (he : ‖e‖ = 1) :
    C(unitInterval × Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1) where
  toFun p := ⟨‖vv e p.1 p.2‖⁻¹ • vv e p.1 p.2, by
    have hne := vv_ne e he p.1 p.1.2.1 p.1.2.2 p.2 (by simp)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous fun p : unitInterval × Metric.sphere (0 : E) 1 => vv e p.1 p.2 := by
      unfold vv
      have h1 : Continuous fun p : unitInterval × Metric.sphere (0 : E) 1 =>
          inner ℝ (p.2 : E) e := by fun_prop
      have h2 : Continuous fun p : unitInterval × Metric.sphere (0 : E) 1 => (p.1 : ℝ) := by
        fun_prop
      have h3 : Continuous fun p : unitInterval × Metric.sphere (0 : E) 1 => (p.2 : E) := by
        fun_prop
      exact (((continuous_const.sub h2).mul h1).add (h2.mul ((continuous_const.mul h1).sub
        continuous_const))).smul continuous_const |>.add
        (((continuous_const.sub h2).add (h2.mul (h1.max continuous_const))).smul
          (h3.sub (h1.smul continuous_const)))
    exact (hc.norm.inv₀ fun p => norm_ne_zero_iff.2
      (vv_ne e he p.1 p.1.2.1 p.1.2.2 p.2 (by simp))).smul hc

theorem collapse (e : E) (he : ‖e‖ = 1) :
    ∃ (φ : C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1)) (c : Metric.sphere (0 : E) 1),
      φ.Homotopic (ContinuousMap.id _) ∧
        ∀ x : Metric.sphere (0 : E) 1, inner ℝ (x : E) e ≤ (0 : ℝ) → φ x = c := by
  refine ⟨(HH e he).curry 1, ⟨-e, by simp [he]⟩, ?_, ?_⟩
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact { toContinuousMap := HH e he
            map_zero_left := fun x => by
              apply Subtype.ext
              show ‖vv e 0 x‖⁻¹ • vv e 0 x = (x : E)
              rw [vv_zero, show ‖(x : E)‖ = 1 by simpa using x.2, inv_one, one_smul]
            map_one_left := fun x => rfl }
  · intro x hx
    apply Subtype.ext
    show ‖vv e 1 x‖⁻¹ • vv e 1 x = -e
    rw [vv_one e x hx, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith),
      smul_smul]
    have : (-(2 * inner ℝ (x : E) e - 1))⁻¹ * (2 * inner ℝ (x : E) e - 1) = -1 := by
      have hne : (2 * inner ℝ (x : E) e - 1) ≠ 0 := by linarith
      field_simp
    rw [this, neg_one_smul]

theorem hmul {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {f f' g g' : C(X, G)} (hf : f.Homotopic f') (hg : g.Homotopic g') :
    (f * g).Homotopic (f' * g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨H⟩ := hg
  exact ⟨{ toFun := fun p => F p * H p
           continuous_toFun := F.continuous.mul H.continuous
           map_zero_left := fun x => by simp
           map_one_left := fun x => by simp }⟩

instance pc : PathConnectedSpace OMA.S_mo_462543.S3 := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  apply isPathConnected_sphere
  · rw [Quaternion.rank_eq_four]; norm_num
  · norm_num

open OMA.S_mo_462543 in
theorem key (n : ℕ) (f g : C(Sph n, S3)) : (f * g).Homotopic (g * f) := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
  have : Nonempty (Sph n) := ⟨⟨e, by simp [he]⟩⟩
  obtain ⟨φ, c, hφ, hc⟩ := collapse e he
  obtain ⟨ψ, d, hψ, hd⟩ := collapse (-e) he'
  have hconst : ∀ a : S3, (ContinuousMap.const (Sph n) a).Homotopic (ContinuousMap.const _ 1) :=
    fun a => by
      rw [ContinuousMap.homotopic_const_iff]
      exact PathConnectedSpace.joined a 1
  let f1 : C(Sph n, S3) := f.comp φ * ContinuousMap.const _ (f c)⁻¹
  let g1 : C(Sph n, S3) := g.comp ψ * ContinuousMap.const _ (g d)⁻¹
  have hf1 : f1.Homotopic f := by
    have := hmul ((ContinuousMap.Homotopic.refl f).comp hφ) (hconst (f c)⁻¹)
    convert this using 1
    exact ContinuousMap.ext fun x => by simp
  have hg1 : g1.Homotopic g := by
    have := hmul ((ContinuousMap.Homotopic.refl g).comp hψ) (hconst (g d)⁻¹)
    convert this using 1
    exact ContinuousMap.ext fun x => by simp
  have hcomm : f1 * g1 = g1 * f1 := by
    refine ContinuousMap.ext fun x => ?_
    by_cases hx : inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) e ≤ (0 : ℝ)
    · have h1 : f1 x = 1 := by simp [f1, hc x hx]
      simp [h1]
    · have h1 : g1 x = 1 := by
        have : inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (-e) ≤ (0 : ℝ) := by
          rw [inner_neg_right]; linarith
        simp [g1, hd x this]
      simp [h1]
  have h2 := hmul hg1 hf1
  rw [← hcomm] at h2
  exact (hmul hf1 hg1).symm.trans h2

end OMA.X_mo_462543

open OMA.X_mo_462543 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462543.main) := by
  rintro ⟨n, f, g, h⟩
  exact h (key n f g)
