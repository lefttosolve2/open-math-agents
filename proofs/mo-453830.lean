import OMAStatements.S_mo_453830
import Mathlib

-- Problem: mo-453830
-- Upstream: https://mathoverflow.net/questions/453830
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux453830

open Cardinal

abbrev Q : Type := ℝ ⧸ (Rat.castHom ℝ).toAddMonoidHom.range

theorem card_le : Cardinal.continuum ≤ Cardinal.mk Q := by
  have h := Cardinal.mk_le_mk_mul_of_mk_preimage_le (c := ℵ₀)
    (QuotientAddGroup.mk : ℝ → Q) (by
      intro b
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
      rw [Cardinal.le_aleph0_iff_set_countable]
      refine (Set.countable_range (fun q : ℚ => x + (q : ℝ))).mono ?_
      intro z hz
      have hz' : (QuotientAddGroup.mk z : Q) = QuotientAddGroup.mk x := hz
      rw [eq_comm, QuotientAddGroup.eq] at hz'
      obtain ⟨q, hq⟩ := hz'
      refine ⟨q, ?_⟩
      have : (q : ℝ) = -x + z := by simpa using hq
      simp only
      rw [this]; ring)
  rw [Cardinal.mk_real] at h
  by_contra hlt
  rw [not_le] at hlt
  exact absurd h (not_le.mpr
    (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hlt Cardinal.aleph0_lt_continuum))

theorem exists_phi : ∃ φ : Q → ℝ, Function.Surjective φ := by
  have h := card_le
  rw [← Cardinal.mk_real, Cardinal.le_def] at h
  obtain ⟨e⟩ := h
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

noncomputable def F (φ : Q → ℝ) (x : ℝ) : ℝ :=
  if φ (QuotientAddGroup.mk x) = x then x + 1 else φ (QuotientAddGroup.mk x)

theorem F_ne (φ : Q → ℝ) (x : ℝ) : F φ x ≠ x := by
  unfold F
  split_ifs with h
  · linarith
  · exact h

theorem F_dense (φ : Q → ℝ) (hφ : Function.Surjective φ) (a b : ℝ) (hab : a < b) (y : ℝ) :
    ∃ z, a < z ∧ z < b ∧ F φ z = y := by
  obtain ⟨c, hc⟩ := hφ y
  obtain ⟨x0, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨q1, h1, h1'⟩ := exists_rat_btwn (show a - x0 < b - x0 by linarith)
  obtain ⟨q2, h2, h2'⟩ := exists_rat_btwn h1'
  have hmk : ∀ q : ℚ, (QuotientAddGroup.mk (x0 + (q : ℝ)) : Q) = QuotientAddGroup.mk x0 := by
    intro q
    rw [eq_comm, QuotientAddGroup.eq]
    exact ⟨q, by simp⟩
  by_cases hy : y = x0 + q1
  · refine ⟨x0 + q2, by linarith, by linarith, ?_⟩
    unfold F
    rw [hmk, hc, if_neg]
    rw [hy]
    intro h
    have : (q1 : ℝ) = q2 := by linarith
    linarith
  · refine ⟨x0 + q1, by linarith, by linarith, ?_⟩
    unfold F
    rw [hmk, hc, if_neg hy]

end OMA.Aux453830

theorem OMA.solution : type_of% @OMA.S_mo_453830.main := by
  refine ⟨?_, ?_⟩
  · intro g hg a b
    by_cases h : (max a (g a) = g a ∧ max (g b) b = b)
    · obtain ⟨h1, h2⟩ := h
      rw [max_eq_right_iff] at h1 h2
      have hc : Continuous (fun x => g x - x) := hg.sub continuous_id
      have h0 : (0 : ℝ) ∈ Set.uIcc (g a - a) (g b - b) := by
        rw [Set.mem_uIcc]
        right
        constructor <;> linarith
      obtain ⟨z, _, hz⟩ := intermediate_value_uIcc (a := a) (b := b) hc.continuousOn h0
      refine ⟨z, fun _ => ?_⟩
      simp only at hz
      linarith
    · exact ⟨0, fun h' => absurd h' h⟩
  · obtain ⟨φ, hφ⟩ := OMA.Aux453830.exists_phi
    refine ⟨OMA.Aux453830.F φ, ?_, ?_⟩
    · intro a b hab y hy
      rcases eq_or_lt_of_le hab with rfl | hlt
      · refine ⟨a, ⟨le_refl _, le_refl _⟩, ?_⟩
        rw [Set.uIcc_self] at hy
        exact hy.symm
      · obtain ⟨z, hz1, hz2, hz⟩ := OMA.Aux453830.F_dense φ hφ a b hlt y
        exact ⟨z, ⟨hz1.le, hz2.le⟩, hz⟩
    · intro hfp
      obtain ⟨a, ha0, ha1, ha⟩ := OMA.Aux453830.F_dense φ hφ 0 1 one_pos 5
      obtain ⟨b, hb0, hb1, hb⟩ := OMA.Aux453830.F_dense φ hφ 0 1 one_pos (-5)
      obtain ⟨z, hz⟩ := hfp a b
      refine OMA.Aux453830.F_ne φ z (hz ⟨?_, ?_⟩)
      · rw [max_eq_right_iff]; linarith
      · rw [max_eq_right_iff]; linarith
