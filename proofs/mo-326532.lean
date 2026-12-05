import OMAStatements.S_mo_326532

-- Problem: Computing several Fourier terms to machine precision
-- Upstream: formal-conjectures statements/mo-326532.lean:0 (declaration OMA.S_mo_326532.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Refutation. Suppose `A` reads only finitely many samples of each function. Apply this to
`f = 0`, giving a finite sample set `s`. Let `S` be the `2π`-periodic orbit of `s`, a countable
set, and let `g` be `0` on `S` and the constant `3 / (2π)` elsewhere. Then `g` is `2π`-periodic,
agrees with `0` on `s`, and equals the constant almost everywhere, so its zeroth cosine
coefficient is `3`. Hence `A g = A 0` must be within `1` of both `0` and `3`, which is impossible.
-/

open MeasureTheory Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326532.main) := by
  rintro ⟨A, hloc, happrox⟩
  have hp0 : Function.Periodic (fun _ : ℝ => (0 : ℝ)) (2 * π) := fun _ => rfl
  have hi0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (-π) π := intervalIntegrable_const
  obtain ⟨s, hs⟩ := hloc _ hp0 hi0
  set S : Set ℝ := (fun p : ℝ × ℤ => p.1 + p.2 * (2 * π)) '' ((s : Set ℝ) ×ˢ Set.univ) with hS
  have hSc : S.Countable := (s.countable_toSet.prod Set.countable_univ).image _
  set K : ℝ := 3 / (2 * π) with hK
  set g : ℝ → ℝ := Sᶜ.indicator (fun _ => K) with hg
  have memS : ∀ x, x ∈ S ↔ x + 2 * π ∈ S := by
    intro x
    constructor
    · rintro ⟨⟨y, k⟩, ⟨hy, -⟩, rfl⟩
      exact ⟨(y, k + 1), ⟨hy, trivial⟩, by push_cast; ring⟩
    · rintro ⟨⟨y, k⟩, ⟨hy, -⟩, hyk⟩
      refine ⟨(y, k - 1), ⟨hy, trivial⟩, ?_⟩
      simp only at hyk ⊢
      push_cast
      linarith
  have hpg : Function.Periodic g (2 * π) := by
    intro x
    by_cases hx : x ∈ S
    · have hx' : x + 2 * π ∈ S := (memS x).mp hx
      simp [hg, Set.indicator, hx, hx']
    · have hx' : x + 2 * π ∉ S := fun h => hx ((memS x).mpr h)
      simp [hg, Set.indicator, hx, hx']
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), g x = K := by
    have h0 : volume S = 0 := hSc.measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
    simp [hg, Set.indicator, hx]
  have hig : IntervalIntegrable g volume (-π) π :=
    intervalIntegrable_iff.mpr (Integrable.congr
      (intervalIntegrable_iff.mp (intervalIntegrable_const (c := K)))
      (ae_restrict_of_ae (hae.mono fun x hx => hx.symm)))
  have hgs : ∀ x ∈ s, g x = (fun _ : ℝ => (0 : ℝ)) x := by
    intro x hx
    have : x ∈ S := ⟨(x, 0), ⟨by simpa using hx, trivial⟩, by simp⟩
    simp [hg, Set.indicator, this]
  have hA : A g = A (fun _ => 0) := hs g hpg hig hgs
  have h1 := happrox _ hp0 hi0 0
  have h2 := happrox g hpg hig 0
  have int0 : (∫ t in (-π)..π, (fun _ : ℝ => (0 : ℝ)) t * cos (((0 : Fin 32).val : ℝ) * t)) = 0 := by
    simp
  have intg : (∫ t in (-π)..π, g t * cos (((0 : Fin 32).val : ℝ) * t)) = 3 := by
    have e : (∫ t in (-π)..π, g t * cos (((0 : Fin 32).val : ℝ) * t))
        = ∫ t in (-π)..π, K := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with x hx _
      simp [hx]
    rw [e, intervalIntegral.integral_const, smul_eq_mul, hK]
    have : π ≠ 0 := pi_ne_zero
    field_simp
    ring
  rw [int0] at h1
  rw [intg, hA] at h2
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]
