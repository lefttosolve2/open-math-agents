import OMAStatements.S_mo_145576
import Mathlib

/-!
The subgroup H is the stabilizer of the line through v. For v = 0 take the trivial character;
otherwise the scalar by which an element of H acts on v is unique, which gives a character.
Scaling invariance of the orbit is then equivalent to surjectivity of this character.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145576.main := by
  intro G V _ _ _ ρ v
  have hmul : ∀ a b : G, ρ (a * b) v = ρ a (ρ b v) := fun a b => by
    rw [map_mul, Module.End.mul_apply]
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, ∀ g, g ∈ H ↔ ∃ c : ℂˣ, ρ g v = (c : ℂ) • v :=
    ⟨{ carrier := {g | ∃ c : ℂˣ, ρ g v = (c : ℂ) • v}
       one_mem' := ⟨1, by simp⟩
       mul_mem' := by
         rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
         refine ⟨cb * ca, ?_⟩
         show ρ (a * b) v = _
         rw [hmul, hb, map_smul, ha, smul_smul, Units.val_mul]
       inv_mem' := by
         rintro a ⟨c, ha⟩
         refine ⟨c⁻¹, ?_⟩
         show ρ a⁻¹ v = _
         have h1 : ρ a⁻¹ (ρ a v) = v := by
           rw [← hmul, inv_mul_cancel, map_one, Module.End.one_apply]
         rw [ha, map_smul] at h1
         calc ρ a⁻¹ v = ((c⁻¹ : ℂˣ) : ℂ) • ((c : ℂ) • ρ a⁻¹ v) := by
               rw [smul_smul, Units.inv_mul, one_smul]
           _ = ((c⁻¹ : ℂˣ) : ℂ) • v := by rw [h1] }, fun _ => Iff.rfl⟩
  by_cases hv : v = 0
  · subst hv
    refine ⟨H, 1, hH, fun h => by simp, ⟨fun _ => Or.inl rfl, ?_⟩⟩
    rintro _ c w ⟨g, rfl⟩
    exact ⟨1, by simp⟩
  · have uniq : ∀ a b : ℂˣ, (a : ℂ) • v = (b : ℂ) • v → a = b :=
      fun a b h => Units.ext (smul_left_injective ℂ hv h)
    have spec : ∀ h : H, ∃ c : ℂˣ, ρ h.1 v = (c : ℂ) • v := fun h => (hH h.1).1 h.2
    choose f hf using spec
    refine ⟨H, MonoidHom.mk' f (fun a b => uniq _ _ ?_), hH, hf, ⟨?_, ?_⟩⟩
    · rw [← hf, Subgroup.coe_mul, hmul, hf b, map_smul, hf a, smul_smul, Units.val_mul, mul_comm]
    · intro hc
      right
      intro c
      obtain ⟨g, hg⟩ := hc c v ⟨1, by simp⟩
      have hgH : g ∈ H := (hH g).2 ⟨c, hg⟩
      exact ⟨⟨g, hgH⟩, uniq _ _ ((hf ⟨g, hgH⟩).symm.trans hg)⟩
    · rintro (h0 | hs) c w ⟨g, rfl⟩
      · exact absurd h0 hv
      · obtain ⟨h, hh⟩ := hs c
        have hfc : f h = c := hh
        refine ⟨g * h.1, ?_⟩
        show ρ (g * h.1) v = (c : ℂ) • ρ g v
        rw [hmul, hf h, hfc, map_smul]
