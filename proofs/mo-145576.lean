import OMAStatements.S_mo_145576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145576.main := by
  intro G V _ _ _ ρ v
  have hmul : ∀ (g h : G) (w : V), ρ (g * h) w = ρ g (ρ h w) := by
    intro g h w
    rw [map_mul]
    rfl
  have hone : ∀ w : V, ρ 1 w = w := by
    intro w
    rw [map_one]
    rfl
  let H : Subgroup G :=
    { carrier := {g | ∃ c : ℂˣ, ρ g v = (c : ℂ) • v}
      mul_mem' := by
        rintro g h ⟨c, hc⟩ ⟨d, hd⟩
        refine ⟨c * d, ?_⟩
        rw [hmul, hd, map_smul, hc, smul_smul, Units.val_mul, mul_comm]
      one_mem' := ⟨1, by rw [hone]; simp⟩
      inv_mem' := by
        rintro g ⟨c, hc⟩
        refine ⟨c⁻¹, ?_⟩
        have h1 : v = (c : ℂ) • ρ g⁻¹ v := by
          have h2 := hmul g⁻¹ g v
          rw [inv_mul_cancel, hone, hc, map_smul] at h2
          exact h2
        rw [Units.val_inv_eq_inv_val, eq_inv_smul_iff₀ c.ne_zero]
        exact h1.symm }
  have hmem : ∀ g, g ∈ H ↔ ∃ c : ℂˣ, ρ g v = (c : ℂ) • v := fun g => Iff.rfl
  by_cases hv : v = 0
  · refine ⟨H, 1, hmem, ?_, ?_⟩
    · intro h
      rw [hv]
      simp
    · constructor
      · intro _
        exact Or.inl hv
      · rintro _ c w ⟨g, rfl⟩
        refine ⟨1, ?_⟩
        simp [hv]
  · have huniq : ∀ c d : ℂˣ, (c : ℂ) • v = (d : ℂ) • v → c = d := by
      intro c d h
      apply Units.ext
      exact smul_left_injective ℂ hv h
    classical
    choose f hf using fun h : H => (hmem h.1).1 h.2
    let χ : H →* ℂˣ := MonoidHom.mk' f (by
      intro a b
      apply huniq
      rw [← hf, Subgroup.coe_mul, hmul, hf b, map_smul, hf a, smul_smul, Units.val_mul,
        mul_comm])
    refine ⟨H, χ, hmem, hf, ?_⟩
    constructor
    · intro hyp
      right
      intro c
      obtain ⟨g, hg⟩ := hyp c v ⟨1, hone v⟩
      have hg' : ρ g v = (c : ℂ) • v := hg
      have hgH : g ∈ H := ⟨c, hg'⟩
      refine ⟨⟨g, hgH⟩, ?_⟩
      apply huniq
      rw [← hg']
      exact (hf ⟨g, hgH⟩).symm
    · rintro (h0 | hs) c w ⟨g, rfl⟩
      · exact absurd h0 hv
      · obtain ⟨h, rfl⟩ := hs c
        refine ⟨g * h.1, ?_⟩
        show ρ (g * h.1) v = (f h : ℂ) • ρ g v
        rw [hmul, hf h, map_smul]
