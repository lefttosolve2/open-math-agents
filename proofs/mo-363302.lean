import OMAStatements.S_mo_363302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363302.main := by
  intro G V _ _ _ _ _ K hK P hP e h0 hpow hdecomp K1 hK1 hKK1 g hg
  obtain ⟨⟨k, v⟩, hgv⟩ := hdecomp g
  simp only at hgv
  have hx : ((e v : P) : G) ∈ K1 := by
    have : ((e v : P) : G) = (k : G)⁻¹ * g := by rw [hgv]; group
    rw [this]
    exact K1.mul_mem (K1.inv_mem (hKK1 k.2)) hg
  have hC : IsCompact ((Subtype.val : P → G) ⁻¹' (K1 : Set G)) :=
    hP.isClosedEmbedding_subtypeVal.isCompact_preimage hK1
  have hS : IsCompact (e ⁻¹' ((Subtype.val : P → G) ⁻¹' (K1 : Set G))) :=
    e.isCompact_preimage.mpr hC
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS.isBounded
  have hmem : ∀ n : ℕ, n • v ∈ e ⁻¹' ((Subtype.val : P → G) ⁻¹' (K1 : Set G)) := by
    intro n
    show ((e (n • v) : P) : G) ∈ K1
    rw [hpow]
    exact K1.pow_mem hx n
  have hv : v = 0 := by
    by_contra hne
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖v‖)
    have h1 := hR _ (hmem n)
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h1
    rw [div_lt_iff₀ hpos] at hn
    linarith
  subst hv
  rw [hgv, h0, mul_one]
  exact k.2
