import OMAStatements.S_mo_489897
import Mathlib

theorem Y489897s {R : Type*} [CommRing R] [IsDomain R] (s : R) :
    OMA.S_mo_489897.Saturated (OMA.S_mo_489897.graph s) := by
  intro c hc v hv
  change (c • v).2 = s * (c • v).1 at hv
  change v.2 = s * v.1
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at hv
  have : c * (v.2 - s * v.1) = 0 := by linear_combination hv
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hc
  · linear_combination h

theorem Y489897b {R : Type*} [CommRing R] [IsDomain R] (s : R) (hs : s ≠ 0) :
    OMA.S_mo_489897.graph (0 : R) ⊓ OMA.S_mo_489897.graph s = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨h1, h2⟩
  change v.2 = 0 * v.1 at h1
  change v.2 = s * v.1 at h2
  rw [zero_mul] at h1
  rw [h1] at h2
  have h3 : v.1 = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd h hs
    · exact h
  rw [Submodule.mem_bot]
  ext
  · exact h3
  · exact h1

theorem OMA.solution : type_of% @OMA.S_mo_489897.main := by
  refine ⟨?_, ?_⟩
  · intro i
    have hs : OMA.S_mo_489897.sectionCoeff i ≠ 0 := by
      unfold OMA.S_mo_489897.sectionCoeff
      split_ifs
      · exact one_ne_zero
      · exact MvPolynomial.X_ne_zero _
    exact ⟨Y489897s _, Y489897s _, Y489897b _ hs⟩
  · intro hsat
    have hx : OMA.S_mo_489897.sectionCoeff 1 = MvPolynomial.X ⟨0, by decide⟩ := by
      unfold OMA.S_mo_489897.sectionCoeff
      rw [dif_neg (by decide)]
    have hmem : (MvPolynomial.X ⟨0, by decide⟩ : OMA.S_mo_489897.Chart 1) • ((0, 1) :
        OMA.S_mo_489897.Chart 1 × OMA.S_mo_489897.Chart 1) ∈
        OMA.S_mo_489897.graph (0 : OMA.S_mo_489897.Chart 1) ⊔
          OMA.S_mo_489897.graph (OMA.S_mo_489897.sectionCoeff 1) := by
      rw [Submodule.mem_sup]
      refine ⟨(-1, 0), ?_, (1, MvPolynomial.X ⟨0, by decide⟩), ?_, ?_⟩
      · change (0 : OMA.S_mo_489897.Chart 1) = 0 * -1
        simp
      · change (MvPolynomial.X ⟨0, by decide⟩ : OMA.S_mo_489897.Chart 1) =
          OMA.S_mo_489897.sectionCoeff 1 * 1
        rw [hx, mul_one]
      · ext <;> simp
    have := hsat _ (MvPolynomial.X_ne_zero _) _ hmem
    rw [Submodule.mem_sup] at this
    obtain ⟨y, hy, z, hz, hyz⟩ := this
    change y.2 = 0 * y.1 at hy
    change z.2 = OMA.S_mo_489897.sectionCoeff 1 * z.1 at hz
    rw [zero_mul] at hy
    have h2 := congrArg Prod.snd hyz
    simp only [Prod.snd_add, hy, zero_add, hz, hx] at h2
    have h3 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h2
    simp at h3
