import OMAStatements.S_mo_130149
open OMA.S_mo_130149
namespace OMAAux_S_mo_130149

theorem main_aux : ∀ {X : Type*} [AddCommGroup X] [Module ℝ X] (Y : Set X),
    Convex ℝ Y → Y.Nonempty → ∀ (q : Seminorm ℝ X) (r : ℝ),
    0 < r → (∀ y ∈ Y, r ≤ q y) →
    ∃ f : X →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ Y, 0 ≤ f y  := by
  intro X _ _ Y hY hne0 q r hr h
  obtain ⟨y0, hy0⟩ := hne0
  let S : X → Set ℝ := fun x => {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ Y, v = q (x + t • y) - t * r}
  have hne : ∀ x, (S x).Nonempty := fun x => ⟨_, 0, le_rfl, y0, hy0, rfl⟩
  have hsm : ∀ t : ℝ, 0 ≤ t → ∀ x, q (t • x) = t * q x := by
    intro t ht x
    rw [map_smul_eq_mul, Real.norm_of_nonneg ht]
  have hbd : ∀ x, ∀ v ∈ S x, - q x ≤ v := by
    rintro x v ⟨t, ht, y, hy, rfl⟩
    have h1 : q (t • y) ≤ q (x + t • y) + q x := by
      simpa using map_sub_le_add q (x + t • y) x
    have h3 := mul_le_mul_of_nonneg_left (h y hy) ht
    rw [hsm t ht] at h1
    linarith
  have hple : ∀ x (t : ℝ) y, 0 ≤ t → y ∈ Y → sInf (S x) ≤ q (x + t • y) - t * r :=
    fun x t y ht hy => csInf_le ⟨- q x, hbd x⟩ ⟨t, ht, y, hy, rfl⟩
  have hom_le : ∀ c : ℝ, 0 < c → ∀ x, sInf (S (c • x)) ≤ c * sInf (S x) := by
    intro c hc x
    rw [mul_comm, ← div_le_iff₀ hc]
    refine le_csInf (hne x) ?_
    rintro v ⟨t, ht, y, hy, rfl⟩
    rw [div_le_iff₀ hc]
    have := hple (c • x) (c * t) y (by positivity) hy
    rw [mul_smul, ← smul_add, hsm c hc.le] at this
    linarith
  have hom : ∀ c : ℝ, 0 < c → ∀ x, sInf (S (c • x)) = c * sInf (S x) := by
    intro c hc x
    refine le_antisymm (hom_le c hc x) ?_
    have h1 := hom_le c⁻¹ (inv_pos.mpr hc) (c • x)
    rw [inv_smul_smul₀ hc.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_inv_cancel_left₀ hc.ne'] at h2
  have sub : ∀ x1 x2, sInf (S (x1 + x2)) ≤ sInf (S x1) + sInf (S x2) := by
    intro x1 x2
    have key : ∀ v ∈ S x1, ∀ w ∈ S x2, sInf (S (x1 + x2)) ≤ v + w := by
      rintro v ⟨t, ht, y, hy, rfl⟩ w ⟨s, hs, z, hz, rfl⟩
      have : ∃ u ∈ Y, (t + s) • u = t • y + s • z := by
        rcases eq_or_lt_of_le (add_nonneg ht hs) with h0 | h0
        · have t0 : t = 0 := by linarith
          have s0 : s = 0 := by linarith
          exact ⟨y, hy, by simp [t0, s0]⟩
        · refine ⟨(t/(t+s)) • y + (s/(t+s)) • z,
            hY hy hz (div_nonneg ht h0.le) (div_nonneg hs h0.le) (by field_simp), ?_⟩
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
      obtain ⟨u, hu, e⟩ := this
      have h1 := hple (x1 + x2) (t + s) u (add_nonneg ht hs) hu
      have h2 : q (x1 + x2 + (t + s) • u) ≤ q (x1 + t • y) + q (x2 + s • z) := by
        rw [e, add_add_add_comm]
        exact map_add_le_add q _ _
      linarith
    have h4 : sInf (S (x1 + x2)) - sInf (S x2) ≤ sInf (S x1) := by
      refine le_csInf (hne x1) (fun v hv => ?_)
      have h5 : sInf (S (x1 + x2)) - v ≤ sInf (S x2) :=
        le_csInf (hne x2) (fun w hw => by linarith [key v hv w hw])
      linarith
    linarith
  have p0 : 0 ≤ sInf (S 0) := by
    refine le_csInf (hne 0) ?_
    rintro v ⟨t, ht, y, hy, rfl⟩
    have h3 := mul_le_mul_of_nonneg_left (h y hy) ht
    rw [zero_add, hsm t ht]
    linarith
  obtain ⟨g, _, hg⟩ := exists_extension_of_le_sublinear ⟨⊥, 0⟩ (fun x => sInf (S x)) hom sub (by
    rintro ⟨x, hx⟩
    have : x = 0 := by simpa using hx
    subst this
    simpa using p0)
  have big : ∀ y ∈ Y, r ≤ g y := by
    intro y hy
    have h1 := hg (-y)
    have h2 := hple (-y) 1 y zero_le_one hy
    simp at h2
    rw [map_neg] at h1
    linarith
  refine ⟨g, ?_, fun y hy => hr.le.trans (big y hy)⟩
  intro h0
  have := big y0 hy0
  rw [h0] at this
  simp at this
  linarith
end OMAAux_S_mo_130149

theorem OMA.solution : type_of% @OMA.S_mo_130149.main := by exact @OMAAux_S_mo_130149.main_aux
