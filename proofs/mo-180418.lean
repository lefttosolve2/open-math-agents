import OMAStatements.S_mo_180418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180418.main := by
  intro G _ _ H hmax G₁ G₂ _ _ _ _ H₁ H₂ hE
  obtain ⟨φ, hφ⟩ := hE
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hNle : (H₁.prod H₂).normalCore ≤ H₁.prod H₂ := Subgroup.normalCore_le _
  let M : Subgroup (G₁ × G₂) := H₁.prod ⊤
  have hPM : H₁.prod H₂ ≤ M := Subgroup.prod_mono le_rfl le_top
  let π := QuotientGroup.mk' H.normalCore
  let ρ := QuotientGroup.mk' (H₁.prod H₂).normalCore
  let L : Subgroup G := ((M.map ρ).comap φ.toMonoidHom).comap π
  have hHL : H ≤ L := by
    intro x hx
    have hmem : φ (π x) ∈ (H.map π).map φ.toMonoidHom := ⟨π x, ⟨x, hx, rfl⟩, rfl⟩
    rw [hφ] at hmem
    obtain ⟨y, hy, hyeq⟩ := hmem
    exact ⟨y, hPM hy, hyeq⟩
  -- every element of G₁ × G₂ is hit through φ ∘ π
  have hsurj : ∀ z : G₁ × G₂, ∃ x : G, φ (π x) = ρ z := by
    intro z
    obtain ⟨q, hq⟩ := φ.surjective (ρ z)
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective H.normalCore q
    exact ⟨x, by rw [← hq, ← hx]⟩
  by_cases hLH : L = H
  · obtain ⟨g₂, hg₂⟩ : ∃ g₂ : G₂, g₂ ∉ H₂ := by
      by_contra h; push_neg at h; exact h2 (eq_top_iff.mpr (fun g _ => h g))
    obtain ⟨x, hx⟩ := hsurj (1, g₂)
    have hxL : x ∈ L := by
      show φ (π x) ∈ M.map ρ
      rw [hx]
      exact ⟨(1, g₂), ⟨H₁.one_mem, Subgroup.mem_top _⟩, rfl⟩
    rw [hLH] at hxL
    have hmem : φ (π x) ∈ (H.map π).map φ.toMonoidHom := ⟨π x, ⟨x, hxL, rfl⟩, rfl⟩
    rw [hφ, hx] at hmem
    obtain ⟨y, hy, hyeq⟩ := hmem
    have hq : y⁻¹ * (1, g₂) ∈ (H₁.prod H₂).normalCore := QuotientGroup.eq.mp hyeq
    have h3 : (1, g₂) ∈ H₁.prod H₂ := by
      have := (H₁.prod H₂).mul_mem hy (hNle hq)
      simpa using this
    exact hg₂ h3.2
  · have hlt : H < L := lt_of_le_of_ne hHL (Ne.symm hLH)
    have hLtop : L = ⊤ := hmax.2 L hlt
    obtain ⟨g₁, hg₁⟩ : ∃ g₁ : G₁, g₁ ∉ H₁ := by
      by_contra h; push_neg at h; exact h1 (eq_top_iff.mpr (fun g _ => h g))
    obtain ⟨x, hx⟩ := hsurj (g₁, 1)
    have hxL : x ∈ L := by rw [hLtop]; exact Subgroup.mem_top x
    have hmem : φ (π x) ∈ M.map ρ := hxL
    rw [hx] at hmem
    obtain ⟨y, hy, hyeq⟩ := hmem
    have hq : y⁻¹ * (g₁, 1) ∈ (H₁.prod H₂).normalCore := QuotientGroup.eq.mp hyeq
    have h3 : (g₁, (1 : G₂)) ∈ M := by
      have := M.mul_mem hy (hPM (hNle hq))
      simpa using this
    exact hg₁ h3.1
