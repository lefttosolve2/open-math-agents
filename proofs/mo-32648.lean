import OMAStatements.S_mo_32648
import Mathlib

open OMA.S_mo_32648 in
lemma OMA.aux_ker {G : Type} [Group G] (p : ℕ) (hp : p.Prime)
    (χ : G →* Multiplicative (ZMod p)) (g : G) (hg : q G p g = 1) : χ g = 1 := by
  have h1 : Abelianization.of g ∈ Powers G p := by
    have h0 : (QuotientGroup.mk' (Powers G p)) (Abelianization.of g) = 1 := hg
    exact (QuotientGroup.eq_one_iff _).mp h0
  obtain ⟨a, ha⟩ := h1
  have h2 : χ g = Abelianization.lift χ (Abelianization.of g) := by
    simp
  have h3 : ∀ y : Multiplicative (ZMod p), y ^ p = 1 := by
    intro y
    apply Multiplicative.toAdd.injective
    simp
  rw [h2, ← ha]
  simp only [powMonoidHom_apply, map_pow]
  exact h3 _

open OMA.S_mo_32648 in
lemma OMA.aux_K {G : Type} [Group G] (p : ℕ) (hp : p.Prime)
    (χ : G →* Multiplicative (ZMod p)) (g : G) :
    q G p g ∈ χ.ker.map (q G p) ↔ g ∈ χ.ker := by
  constructor
  · rintro ⟨k, hk, hkg⟩
    have h : q G p (k⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hkg]
      simp
    have h2 := OMA.aux_ker p hp χ _ h
    have hk' : χ k = 1 := MonoidHom.mem_ker.mp hk
    rw [map_mul, map_inv, hk'] at h2
    apply MonoidHom.mem_ker.mpr
    simpa using h2
  · exact fun h => Subgroup.mem_map_of_mem _ h

open OMA.S_mo_32648 in
theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p hp χ _ f F hfF hmap g
  rw [← OMA.aux_K p hp χ (f g), ← OMA.aux_K p hp χ g, hfF]
  constructor
  · intro h
    rw [← hmap] at h
    obtain ⟨y, hy, hFy⟩ := h
    have hyg : y = q G p g := F.injective hFy
    rw [← hyg]
    exact hy
  · intro h
    rw [← hmap]
    exact ⟨_, h, rfl⟩
