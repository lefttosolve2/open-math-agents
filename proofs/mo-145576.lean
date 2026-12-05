import OMAStatements.S_mo_145576
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_145576.main := by
  intro G V _ _ _ ρ v
  by_cases hv : v = 0
  · subst v
    refine ⟨⊤, 1, ?_, ?_, ?_⟩
    · intro g
      exact ⟨fun _ => ⟨1, by simp⟩, fun _ => trivial⟩
    · simp
    · simp
  · have mul_scalar (a b : G) (s t : ℂˣ) (ha : ρ a v = (s : ℂ) • v)
          (hb : ρ b v = (t : ℂ) • v) : ρ (a*b) v = ((s*t : ℂˣ) : ℂ) • v := by
      rw [map_mul, Module.End.mul_apply, hb, map_smul, ha]
      simp [smul_smul, mul_comm]
    let H : Subgroup G := {
      carrier := {g | ∃ c : ℂˣ, ρ g v = (c : ℂ) • v}
      one_mem' := by exact ⟨1, by simp⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨s, hs⟩ := ha
        obtain ⟨t, ht⟩ := hb
        exact ⟨s*t, mul_scalar a b s t hs ht⟩
      inv_mem' := by
        intro a ha
        obtain ⟨c, hc⟩ := ha
        refine ⟨c⁻¹, ?_⟩
        have he : ρ a⁻¹ ((c : ℂ) • v) = v := by
          rw [← hc, ← Module.End.mul_apply, ← map_mul]
          simp
        have he' : (c : ℂ) • ρ a⁻¹ v = v := by simpa using he
        have he'' := congrArg (fun x : V => (c⁻¹ : ℂ) • x) he'
        simpa [smul_smul] using he'' }
    let f (h : H) : ℂˣ := Classical.choose h.property
    have spec (h : H) : ρ h.val v = (f h : ℂ) • v := Classical.choose_spec h.property
    let χ : H →* ℂˣ := {
      toFun := f
      map_one' := by
        apply Units.ext
        apply smul_left_injective ℂ hv
        simpa using (spec 1).symm
      map_mul' := by
        intro a b
        apply Units.ext
        apply smul_left_injective ℂ hv
        exact (spec (a*b)).symm.trans (mul_scalar _ _ _ _ (spec a) (spec b)) }
    refine ⟨H, χ, fun _ => Iff.rfl, spec, ?_⟩
    constructor
    · intro hi
      right
      intro c
      obtain ⟨g, hg⟩ := hi c v (by exact ⟨1, by simp⟩)
      have hgv : g ∈ H := by exact ⟨c, hg⟩
      refine ⟨⟨g, hgv⟩, Units.ext ?_⟩
      apply smul_left_injective ℂ hv
      exact (spec ⟨g,hgv⟩).symm.trans hg
    · intro hs c w hw
      obtain ⟨g, rfl⟩ := hw
      obtain ⟨h, hh⟩ := hs.resolve_left hv c
      refine ⟨g * h.1, ?_⟩
      change ρ (g * h.1) v = (c : ℂ) • ρ g v
      rw [map_mul, Module.End.mul_apply, spec, map_smul]
      change (χ h : ℂ) • ρ g v = (c : ℂ) • ρ g v
      rw [hh]
