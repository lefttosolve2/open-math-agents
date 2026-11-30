import OMAStatements.S_mo_331509

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_331509.main := by
  intro Ω _ μ _ Y _ f g hg
  let _ : IsClosed (Y : Set (Lp ℝ 1 μ)) := Y.closed_of_finiteDimensional
  let Q : Lp ℝ 1 μ →L[ℝ] (Lp ℝ 1 μ ⧸ Y) :=
    Y.mkQ.mkContinuous 1 fun a => by simpa using Submodule.Quotient.norm_mk_le Y a
  have hQ (a : Lp ℝ 1 μ) : Q a = Submodule.Quotient.mk a := rfl
  have hker (a : Lp ℝ 1 μ) : Q a = 0 ↔ a ∈ Y := by
    rw [hQ, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hm
    have heq : ‖Q (f - g)‖ = ‖f - g‖ := by
      refine le_antisymm (Submodule.Quotient.norm_mk_le Y _) ?_
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨a, ha, hna⟩ := Submodule.Quotient.norm_mk_lt (Q (f - g)) hε
      have hz : f - a ∈ Y := by
        apply (hker _).mp
        rw [← hQ, map_sub, (hker g).mpr hg, sub_zero] at ha
        rw [map_sub, ha, sub_self]
      have hle := hm (f - a) hz
      rw [sub_sub_cancel] at hle
      exact hle.trans hna.le
    obtain ⟨u, hu, hnorm⟩ := exists_dual_vector'' ℝ (Q (f - g))
    have hQ1 : ‖Q‖ ≤ 1 :=
      LinearMap.mkContinuous_norm_le _ zero_le_one _
    refine ⟨u.comp Q, ?_, ?_, ?_⟩
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by
          calc
            _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hQ1 (norm_nonneg u)
            _ ≤ 1 := by simpa using hu)
    · intro a ha
      simp [(hker a).mpr ha]
    · exact hnorm.trans heq
  · rintro ⟨ℓ, hℓ, hz, hn⟩ h hh
    have e : ℓ (f - g) = ℓ (f - h) := by
      rw [map_sub, map_sub, hz _ hg, hz _ hh]
    calc
      ‖f - g‖ = ℓ (f - h) := hn.symm.trans e
      _ ≤ ‖ℓ (f - h)‖ := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖f - h‖ := ℓ.le_opNorm _
      _ ≤ ‖f - h‖ := by simpa using mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
