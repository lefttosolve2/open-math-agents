import OMAStatements.S_mo_21598
import Mathlib

open OMA.S_mo_21598 in
theorem OMA.solution : type_of% @OMA.S_mo_21598.main := by
  have hre : ∀ z : UnitCircle, 0 ≤ 1 + z.1.re := fun z => by
    have h1 := Complex.abs_re_le_norm z.1
    rw [z.2] at h1
    have := abs_le.mp h1
    linarith
  have hsq : ∀ z : UnitCircle, z.1.re ^ 2 + z.1.im ^ 2 = 1 := fun z => by
    have h := Complex.sq_norm z.1
    rw [z.2, Complex.normSq_apply] at h
    nlinarith
  have hmem : ∀ p : UnitCircle × UnitCircle,
      (‖(((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im).1‖ - 1) ^ 2
        + (((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im).2 ^ 2 = 1 := fun p => by
    simp only [norm_mul, Complex.norm_of_nonneg (hre p.1), p.2.2, mul_one]
    have := hsq p.1
    nlinarith
  obtain ⟨F, hF⟩ : ∃ F : UnitCircle × UnitCircle → Horn,
      ∀ p, (F p).1 = (((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im) :=
    ⟨fun p => ⟨_, hmem p⟩, fun p => rfl⟩
  have hFc : Continuous F := by
    have : Continuous fun p => (F p).1 := by
      simp only [hF]
      fun_prop
    exact continuous_induced_rng.mpr this
  have hFr : ∀ a b : UnitCircle × UnitCircle, collapse.r a b → F a = F b := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1
    rcases h2 with h | h
    · apply Subtype.ext
      rw [hF, hF]
      simp [h]
    · rw [h]
  have hGc : Continuous (Quotient.lift F hFr) := hFc.quotient_lift hFr
  have hinj : Function.Injective (Quotient.lift F hFr) := by
    rintro ⟨⟨z, w⟩⟩ ⟨⟨z', w'⟩⟩ h
    have h' : (F (z, w)).1 = (F (z', w')).1 := congrArg Subtype.val h
    rw [hF, hF] at h'
    dsimp only at h'
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    dsimp only at h1 h2
    have h3 := congrArg norm h1
    simp only [norm_mul, Complex.norm_of_nonneg (hre _), w.2, w'.2, mul_one] at h3
    have hz : z = z' := Subtype.ext (Complex.ext (by linarith) h2)
    subst hz
    refine Quot.sound (show collapse.r (z, w) (z, w') from ⟨rfl, ?_⟩)
    by_cases hneg : z.1.re = -1
    · exact Or.inl hneg
    · refine Or.inr (Subtype.ext (mul_left_cancel₀ ?_ h1))
      intro h0
      apply hneg
      have := Complex.ofReal_eq_zero.mp h0
      linarith
  have hsurj : Function.Surjective (Quotient.lift F hFr) := by
    rintro ⟨⟨p1, t⟩, hp⟩
    dsimp only at hp
    have hz : ‖(⟨‖p1‖ - 1, t⟩ : ℂ)‖ = 1 := by
      have h := Complex.sq_norm (⟨‖p1‖ - 1, t⟩ : ℂ)
      rw [Complex.normSq_mk] at h
      have h1 : ‖(⟨‖p1‖ - 1, t⟩ : ℂ)‖ ^ 2 = 1 := by rw [h]; nlinarith
      have h2 := norm_nonneg (⟨‖p1‖ - 1, t⟩ : ℂ)
      nlinarith
    by_cases h0 : p1 = 0
    · refine ⟨Quotient.mk _ (⟨⟨‖p1‖ - 1, t⟩, hz⟩, ⟨1, by simp⟩), ?_⟩
      apply Subtype.ext
      show (F _).1 = _
      rw [hF]
      simp [h0]
    · refine ⟨Quotient.mk _ (⟨⟨‖p1‖ - 1, t⟩, hz⟩, ⟨p1 / (‖p1‖ : ℂ), by simp [h0]⟩), ?_⟩
      apply Subtype.ext
      show (F _).1 = _
      rw [hF]
      have hne : (‖p1‖ : ℂ) ≠ 0 := by simpa using h0
      simp only [add_sub_cancel, Prod.mk.injEq, and_true]
      field_simp
  have hS : {z : ℂ | ‖z‖ = 1} = Metric.sphere 0 1 := by
    ext z
    simp
  have hcomp : CompactSpace UnitCircle := by
    have h : IsCompact {z : ℂ | ‖z‖ = 1} := by
      rw [hS]
      exact isCompact_sphere (0 : ℂ) 1
    exact isCompact_iff_compactSpace.mp h
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hGc⟩
