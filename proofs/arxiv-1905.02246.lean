import OMAStatements.S_arxiv_1905_02246
import Mathlib

namespace OMA1905

theorem cen_inv {D : Type*} [DivisionRing D] {z : D} (hz : z ∈ Subring.center D) :
    z⁻¹ ∈ Subring.center D := by
  rw [Subring.mem_center_iff] at hz ⊢
  intro g
  by_cases h0 : z = 0
  · simp [h0]
  · have := hz g
    calc g * z⁻¹ = z⁻¹ * (z * g) * z⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
      _ = z⁻¹ * (g * z) * z⁻¹ := by rw [this]
      _ = z⁻¹ * g := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem key {D L : Type*} [DivisionRing D] [Field L] (ι : L →+* D) (σ : L ≃+* L)
    (hc : ∀ x : L, x ≠ 0 → ι (x⁻¹ * σ x) ∈ Subring.center D) (x y : L) (hy : y ≠ 0)
    (hxy : ¬ ∃ z ∈ Subring.center D, ι x = ι y * z) :
    ι (x⁻¹ * σ x) = ι (y⁻¹ * σ y) := by
  set C : L → D := fun u => ι (u⁻¹ * σ u) with hCdef
  have hC : ∀ u, ι (σ u) = ι u * C u := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · simp only [hCdef, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  have hCc : ∀ u, C u ∈ Subring.center D := by
    intro u
    by_cases hu : u = 0
    · simp [hCdef, hu]
    · exact hc u hu
  have hadd : ι x * (C (x + y) - C x) = ι y * (C y - C (x + y)) := by
    have h1 := hC (x + y)
    simp only [map_add] at h1
    rw [hC x, hC y] at h1
    have : ι x * C (x + y) + ι y * C (x + y) = ι x * C x + ι y * C y := by
      rw [← add_mul]; exact h1.symm
    rw [mul_sub, mul_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
  by_cases h1 : C (x + y) = C x
  · rw [h1, sub_self, mul_zero] at hadd
    rcases mul_eq_zero.mp hadd.symm with h | h
    · exact absurd ((map_eq_zero_iff ι ι.injective).mp h) hy
    · show C x = C y
      exact (sub_eq_zero.mp h).symm
  · exfalso
    apply hxy
    refine ⟨(C y - C (x + y)) * (C (x + y) - C x)⁻¹,
      Subring.mul_mem _ (Subring.sub_mem _ (hCc y) (hCc _))
        (cen_inv (Subring.sub_mem _ (hCc _) (hCc x))), ?_⟩
    have hne : C (x + y) - C x ≠ 0 := sub_ne_zero.mpr h1
    rw [← mul_assoc, ← hadd, mul_assoc, mul_inv_cancel₀ hne, mul_one]

theorem fin {D L : Type*} [DivisionRing D] [Field L] (ι : L →+* D)
    (hcent : ∀ d : D, (∀ x : L, Commute d (ι x)) → d ∈ Set.range ι)
    (σ : L ≃+* L) (hσ : ∃ x : L, σ x ≠ x)
    (hc : ∀ x : L, x ≠ 0 → ι (x⁻¹ * σ x) ∈ Subring.center D) (a b : D) : a * b = b * a := by
  by_contra hab
  have hex : ∃ y : L, ι y ∉ Subring.center D := by
    by_contra hno
    push Not at hno
    have hall : ∀ d : D, d ∈ Set.range ι := fun d => hcent d (fun x =>
      ((Subring.mem_center_iff.mp (hno x)) d))
    obtain ⟨u, rfl⟩ := hall a
    obtain ⟨v, rfl⟩ := hall b
    exact hab (by rw [← map_mul, ← map_mul, mul_comm])
  obtain ⟨y, hy⟩ := hex
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (by simp)
  have C1 : ι ((1:L)⁻¹ * σ 1) = 1 := by simp
  have Cy : ι (y⁻¹ * σ y) = 1 := by
    rw [key ι σ hc y 1 one_ne_zero ?_, C1]
    rintro ⟨z, hz, h⟩
    rw [map_one, one_mul] at h
    exact hy (h ▸ hz)
  obtain ⟨x, hx⟩ := hσ
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (by simp)
  have Cx : ι (x⁻¹ * σ x) = 1 := by
    by_cases hd : ∃ z ∈ Subring.center D, ι x = ι y * z
    · obtain ⟨z, hz, h⟩ := hd
      rw [key ι σ hc x 1 one_ne_zero ?_, C1]
      rintro ⟨w, hw, h2⟩
      rw [map_one, one_mul] at h2
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [mul_zero, map_eq_zero_iff ι ι.injective] at h
        exact hx0 h
      apply hy
      have : ι y = w * z⁻¹ := by
        rw [← h2, h, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      rw [this]
      exact Subring.mul_mem _ hw (cen_inv hz)
    · rw [key ι σ hc x y hy0 hd, Cy]
  apply hx
  apply ι.injective
  have : ι (σ x) = ι x * ι (x⁻¹ * σ x) := by
    rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  rw [this, Cx, mul_one]

end OMA1905

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246.main := by
  intro D L _ _ ι hcent σ hσ hc a b
  exact OMA1905.fin ι hcent σ hσ hc a b

