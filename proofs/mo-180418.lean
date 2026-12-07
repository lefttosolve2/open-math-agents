import OMAStatements.S_mo_180418
import Mathlib

namespace OMA180418

theorem mem_map_mk {D : Type} [Group D] (X : Subgroup D) (d : D) (hN : X.normalCore ≤ X)
    {Y : Subgroup D} (hXY : X ≤ Y) (hd : (QuotientGroup.mk' X.normalCore d) ∈
      Y.map (QuotientGroup.mk' X.normalCore)) : d ∈ Y := by
  obtain ⟨c, hc, hce⟩ := hd
  have h1 : c⁻¹ * d ∈ X.normalCore := by
    rw [← QuotientGroup.eq]
    exact hce
  have h2 : c⁻¹ * d ∈ Y := hXY (hN h1)
  have : d = c * (c⁻¹ * d) := by group
  rw [this]
  exact Y.mul_mem hc h2

end OMA180418

open OMA.S_mo_180418 in
theorem OMA.solution : type_of% @OMA.S_mo_180418.main := by
  intro G _ _ H hH G₁ G₂ _ _ _ _ H₁ H₂ hE
  by_contra hcon
  push Not at hcon
  obtain ⟨hne1, hne2⟩ := hcon
  obtain ⟨φ, hφ⟩ := hE
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 ∉ H₁ := by
    by_contra h; push Not at h; exact hne1 (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 ∉ H₂ := by
    by_contra h; push Not at h; exact hne2 (eq_top_iff.mpr fun x _ => h x)
  set π := QuotientGroup.mk' (H₁.prod H₂).normalCore with hπ
  set ρ := QuotientGroup.mk' H.normalCore with hρ
  have hCK : (H₁.prod H₂) ≤ (H₁.prod ⊤) := Subgroup.prod_mono le_rfl le_top
  have hNC : (H₁.prod H₂).normalCore ≤ (H₁.prod H₂) := Subgroup.normalCore_le (H₁.prod H₂)
  set L : Subgroup G := ((((H₁.prod ⊤).map π).comap φ.toMonoidHom)).comap ρ with hL
  have hHL : H ≤ L := by
    intro h hh
    rw [hL, Subgroup.mem_comap, Subgroup.mem_comap]
    have h1 : φ.toMonoidHom (ρ h) ∈ (H.map ρ).map φ.toMonoidHom :=
      Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hh)
    rw [hφ] at h1
    exact Subgroup.map_mono hCK h1
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (φ.symm (π ((1 : G₁), g2)))
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (φ.symm (π (g1, (1 : G₂))))
  have hρg : φ.toMonoidHom (ρ g) = π ((1 : G₁), g2) := by
    show φ (QuotientGroup.mk g) = _
    rw [hg, MulEquiv.apply_symm_apply]
  have hρg' : φ.toMonoidHom (ρ g') = π (g1, (1 : G₂)) := by
    show φ (QuotientGroup.mk g') = _
    rw [hg', MulEquiv.apply_symm_apply]
  have hgL : g ∈ L := by
    rw [hL, Subgroup.mem_comap, Subgroup.mem_comap, hρg]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_prod.mpr ⟨H₁.one_mem, Subgroup.mem_top _⟩)
  have hgH : g ∉ H := by
    intro hgH
    have h1 : φ.toMonoidHom (ρ g) ∈ (H.map ρ).map φ.toMonoidHom :=
      Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hgH)
    rw [hφ, hρg] at h1
    have := OMA180418.mem_map_mk (H₁.prod H₂) _ hNC le_rfl h1
    exact hg2 (Subgroup.mem_prod.mp this).2
  have hg'L : g' ∉ L := by
    intro h
    rw [hL, Subgroup.mem_comap, Subgroup.mem_comap, hρg'] at h
    have := OMA180418.mem_map_mk (H₁.prod H₂) _ hNC hCK h
    exact hg1 (Subgroup.mem_prod.mp this).1
  have hlt : H < L := lt_of_le_of_ne hHL (fun h => hgH (h ▸ hgL))
  have := hH.2 L hlt
  exact hg'L (this ▸ Subgroup.mem_top g')
