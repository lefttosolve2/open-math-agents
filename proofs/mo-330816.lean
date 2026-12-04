import OMAStatements.S_mo_330816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330816.main := by
  intro X Y _ _
  refine ⟨fun f => ?_, fun φ hφ => ?_⟩
  · refine ⟨rfl, rfl, fun S T => rfl, fun S T => rfl, fun S => rfl, fun s => ?_, fun s => ?_⟩
    · ext; simp
    · ext; simp
  obtain ⟨h0, h1, hu, hi, hc, hU, hI⟩ := hφ
  have hmono : ∀ S T : Set Y, S ⊆ T → φ S ⊆ φ T := by
    intro S T h
    have := hi S T
    rw [Set.inter_eq_left.mpr h] at this
    rw [this]; exact Set.inter_subset_right
  have hex : ∀ x : X, ∃ y : Y, x ∈ φ {y} := by
    intro x
    have hx : x ∈ φ Set.univ := by rw [h1]; trivial
    have hY : Nonempty Y := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      rw [Set.univ_eq_empty_iff.mpr hne, h0] at hx
      exact hx
    obtain ⟨g, hg⟩ := exists_surjective_nat Y
    have : (Set.univ : Set Y) = ⋃ n, {g n} := by
      ext y; obtain ⟨n, rfl⟩ := hg y; simp
    rw [this, hU] at hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨g n, hn⟩
  choose f hf using hex
  have key : ∀ S : Set Y, φ S = f ⁻¹' S := by
    intro S
    ext x
    simp only [Set.mem_preimage]
    constructor
    · intro hx
      by_contra hfx
      have : S ⊆ {f x}ᶜ := by intro y hy h; simp at h; exact hfx (h ▸ hy)
      have h2 := hmono _ _ this hx
      rw [hc] at h2
      exact h2 (hf x)
    · intro hfx
      exact hmono {f x} S (by simpa using hfx) (hf x)
  refine ⟨f, key, fun f' hf' => ?_⟩
  funext x
  have h3 : x ∈ f' ⁻¹' {f x} := by rw [← hf' {f x}, key]; simp
  simpa using h3
