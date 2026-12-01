import OMAStatements.S_mo_257332
import Mathlib

-- A monotone map on the nonnegative quadrant need not be Borel: for every set S of reals the
-- indicator of the upper set {xy > 1} together with the points (e^r, e^-r), r in S, is monotone;
-- these 2^c sets are distinct, but a countably generated sigma-algebra has at most c members.

open Cardinal

theorem OMA.mo257332_key (S : Set ℝ) (x y : Fin 2 → NNReal) (hxy : x ≤ y)
    (hx : 1 < (x 0 : ℝ) * (x 1 : ℝ) ∨ ((x 0 : ℝ) * (x 1 : ℝ) = 1 ∧ Real.log (x 0) ∈ S)) :
    1 < (y 0 : ℝ) * (y 1 : ℝ) ∨ ((y 0 : ℝ) * (y 1 : ℝ) = 1 ∧ Real.log (y 0) ∈ S) := by
  have h0 : (x 0 : ℝ) ≤ y 0 := NNReal.coe_le_coe.mpr (hxy 0)
  have h1 : (x 1 : ℝ) ≤ y 1 := NNReal.coe_le_coe.mpr (hxy 1)
  have a0 : (0 : ℝ) ≤ x 0 := (x 0).2
  have b0 : (0 : ℝ) ≤ x 1 := (x 1).2
  have hp : (x 0 : ℝ) * x 1 ≤ (y 0 : ℝ) * y 1 := mul_le_mul h0 h1 b0 (a0.trans h0)
  rcases hx with hx | ⟨hx, hs⟩
  · exact Or.inl (lt_of_lt_of_le hx hp)
  · by_cases hlt : 1 < (y 0 : ℝ) * (y 1 : ℝ)
    · exact Or.inl hlt
    · right
      have he : (y 0 : ℝ) * y 1 = 1 := le_antisymm (not_lt.mp hlt) (hx ▸ hp)
      have hb : (0 : ℝ) < x 1 := by
        rcases b0.lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at hx; exact absurd hx (by norm_num)
      have hc : (x 0 : ℝ) = y 0 := by
        by_contra hne
        have hlt2 : (x 0 : ℝ) < y 0 := lt_of_le_of_ne h0 hne
        nlinarith [mul_lt_mul_of_pos_right hlt2 hb, mul_le_mul_of_nonneg_left h1 (a0.trans h0)]
      exact ⟨he, hc ▸ hs⟩

theorem OMA.solution : type_of% @OMA.S_mo_257332.main := by
  show ¬ ∀ (n : ℕ) (T : (Fin n → NNReal) → NNReal), Monotone T → Measurable T
  intro h
  classical
  let U : Set ℝ → Set (Fin 2 → NNReal) := fun S =>
    {x | 1 < (x 0 : ℝ) * (x 1 : ℝ) ∨ ((x 0 : ℝ) * (x 1 : ℝ) = 1 ∧ Real.log (x 0) ∈ S)}
  have hmono : ∀ S, Monotone (fun x => if x ∈ U S then (1 : NNReal) else 0) := by
    intro S x y hxy
    by_cases hx : x ∈ U S
    · have hy : y ∈ U S := OMA.mo257332_key S x y hxy hx
      simp only [hx, hy, if_true, le_refl]
    · simp only [hx, if_false, zero_le]
  have hmeas : ∀ S, MeasurableSet (U S) := by
    intro S
    have hm := h 2 _ (hmono S)
    have h1 : U S = (fun x => if x ∈ U S then (1 : NNReal) else 0) ⁻¹' {1} := by
      ext x; by_cases hx : x ∈ U S <;> simp [hx]
    rw [h1]; exact hm (measurableSet_singleton 1)
  have hinj : Function.Injective U := by
    intro S S' hSS; ext r
    let p : Fin 2 → NNReal := ![⟨Real.exp r, (Real.exp_pos r).le⟩, ⟨Real.exp (-r), (Real.exp_pos _).le⟩]
    have hp : (p 0 : ℝ) * (p 1 : ℝ) = 1 := by
      show Real.exp r * Real.exp (-r) = 1
      rw [← Real.exp_add]; simp
    have hl : Real.log (p 0) = r := Real.log_exp r
    have : p ∈ U S ↔ p ∈ U S' := by rw [hSS]
    simpa [U, hp, hl] using this
  obtain ⟨b, hbc, hb⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := Fin 2 → NNReal)
  have hle : #{t : Set (Fin 2 → NNReal) | MeasurableSet t} ≤ 𝔠 := by
    calc #{t : Set (Fin 2 → NNReal) | MeasurableSet t}
        = #{t : Set (Fin 2 → NNReal) | @MeasurableSet _ (MeasurableSpace.generateFrom b) t} := by
          rw [← hb]
      _ ≤ 𝔠 := MeasurableSpace.cardinal_measurableSet_le_continuum
          (hbc.le_aleph0.trans aleph0_le_continuum)
  have h2 : #(Set ℝ) ≤ #{t : Set (Fin 2 → NNReal) | MeasurableSet t} :=
    Cardinal.mk_le_of_injective (f := fun S => (⟨U S, hmeas S⟩ : {t : Set (Fin 2 → NNReal) | MeasurableSet t}))
      (by intro a a' haa; exact hinj (congrArg Subtype.val haa))
  rw [Cardinal.mk_set, Cardinal.mk_real] at h2
  exact absurd (h2.trans hle) (not_le.mpr (Cardinal.cantor _))

