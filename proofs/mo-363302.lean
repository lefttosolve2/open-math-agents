import OMAStatements.S_mo_363302
import Mathlib

/-!
Write g in K1 as k * e v with k in K. Then e v lies in K1, hence all its powers e (n • v) do.
The preimage of the compact set K1 in the closed set P is compact, so its image under e.symm is
bounded in V; it contains every n • v, so v = 0 by the Archimedean property, and g = k lies in K.
-/

theorem OMA.solution : type_of% @OMA.S_mo_363302.main := by
  intro G V _ _ _ _ _ K _ P hP e h0 hpow hdecomp K1 hK1 hKK1 g hg
  obtain ⟨⟨k, v⟩, rfl⟩ := hdecomp g
  have hk1 : (k : G) ∈ K1 := hKK1 k.2
  have hev : ((e v : P) : G) ∈ K1 := by
    have := K1.mul_mem (K1.inv_mem hk1) hg
    simpa using this
  have hT : IsCompact (e.symm '' (Subtype.val ⁻¹' (K1 : Set G) : Set P)) :=
    (hP.isClosedEmbedding_subtypeVal.isCompact_preimage hK1).image e.symm.continuous
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hT.isBounded
  have hmem : ∀ n : ℕ, n • v ∈ e.symm '' (Subtype.val ⁻¹' (K1 : Set G) : Set P) := by
    intro n
    refine ⟨e (n • v), ?_, e.symm_apply_apply _⟩
    show ((e (n • v) : P) : G) ∈ K1
    rw [hpow]
    exact K1.pow_mem hev n
  have hv : v = 0 := by
    by_contra hne
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hne
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖v‖)
    have h1 := hC _ (hmem n)
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h1
    rw [div_lt_iff₀ hpos] at hn
    linarith
  subst hv
  rw [h0, mul_one]
  exact k.2
