import OMAStatements.S_mo_51393
import Mathlib

/-! One petal: the free group on one generator `g` is cyclic, so every substitution of powers of `g`
into a word `w` gives `g ^ (m * α + n * β)` for the two exponent sums `α`, `β` of `w`; the co-H
identities then give `g ^ α = g = g ^ β`, and `g⁻¹` is a two-sided inverse.
Two petals `x`, `y`: the comultiplication `x ↦ x₁ x₂`, `y ↦ y₁ [x₂ y₂, y₁] y₂` is co-H, and a left
or right inverse would give, in the dihedral group of order 6 (with `x ↦ r 1`, `y ↦ sr 0`), a
solution of an equation that has none. -/

open OMA.S_mo_51393 DihedralGroup in
theorem OMA.solution : type_of% @OMA.S_mo_51393.main := by
  have key : ∀ w : FreeGroup (Bool × Unit), ∃ α β : ℤ, ∀ m n : ℤ,
      sub (fun _ : Unit => (FreeGroup.of () : FreeGroup Unit) ^ m)
        (fun _ : Unit => (FreeGroup.of () : FreeGroup Unit) ^ n) w
        = (FreeGroup.of () : FreeGroup Unit) ^ (m * α + n * β) := by
    intro w
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · exact ⟨0, 0, fun m n => by simp⟩
    · rintro ⟨b, u⟩
      cases b
      · exact ⟨1, 0, fun m n => by simp [sub]⟩
      · exact ⟨0, 1, fun m n => by simp [sub]⟩
    · rintro p ⟨α, β, h⟩
      exact ⟨-α, -β, fun m n => by rw [map_inv, h, ← zpow_neg]; congr 1; ring⟩
    · rintro x y ⟨α, β, h⟩ ⟨α', β', h'⟩
      exact ⟨α + α', β + β', fun m n => by rw [map_mul, h, h', ← zpow_add]; congr 1; ring⟩
  have e1 : (fun _ : Unit => (FreeGroup.of () : FreeGroup Unit) ^ (1 : ℤ)) = FreeGroup.of := by
    funext u
    simp
  have e0 : (fun _ : Unit => (FreeGroup.of () : FreeGroup Unit) ^ (0 : ℤ)) = fun _ => 1 := by
    funext u
    simp
  have em : (fun _ : Unit => (FreeGroup.of () : FreeGroup Unit) ^ (-1 : ℤ))
      = fun _ => (FreeGroup.of ())⁻¹ := by
    funext u
    simp
  have D1 : ∀ g : DihedralGroup 3,
      g * r 1 * sr 0 * g * (sr 0)⁻¹ * (r 1)⁻¹ * g⁻¹ * sr 0 ≠ 1 := by decide
  have D2 : ∀ g : DihedralGroup 3,
      sr 0 * (r 1)⁻¹ * g * sr 0 * g⁻¹ * ((r 1)⁻¹)⁻¹ * (sr 0)⁻¹ * g ≠ 1 := by decide
  obtain ⟨φ, hA, hB⟩ : ∃ φ : FreeGroup Bool →* DihedralGroup 3,
      φ (FreeGroup.of false) = r 1 ∧ φ (FreeGroup.of true) = sr 0 :=
    ⟨FreeGroup.lift (fun i => if i then sr 0 else r 1), by simp, by simp⟩
  refine ⟨?_, fun i => if i then
      FreeGroup.of (false, true) * FreeGroup.of (true, false) * FreeGroup.of (true, true)
        * FreeGroup.of (false, true) * (FreeGroup.of (true, true))⁻¹
        * (FreeGroup.of (true, false))⁻¹ * (FreeGroup.of (false, true))⁻¹
        * FreeGroup.of (true, true)
    else FreeGroup.of (false, false) * FreeGroup.of (true, false), ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨α, β, h⟩ := key (c ())
    obtain ⟨h1, h2⟩ := hc ()
    have a1 := h 1 0
    rw [e1, e0, h1] at a1
    have a2 := h 0 1
    rw [e0, e1, h2] at a2
    have a3 := h (-1) 1
    rw [em, e1] at a3
    have a4 := h 1 (-1)
    rw [e1, em] at a4
    have e3 : (FreeGroup.of () : FreeGroup Unit) ^ (-1 * α + 1 * β)
        = (FreeGroup.of () ^ (1 * α + 0 * β))⁻¹ * FreeGroup.of () ^ (0 * α + 1 * β) := by
      rw [← zpow_neg, ← zpow_add]
      congr 1
      ring
    have e4 : (FreeGroup.of () : FreeGroup Unit) ^ (1 * α + -1 * β)
        = FreeGroup.of () ^ (1 * α + 0 * β) * (FreeGroup.of () ^ (0 * α + 1 * β))⁻¹ := by
      rw [← zpow_neg, ← zpow_add]
      congr 1
      ring
    refine ⟨⟨fun _ => (FreeGroup.of ())⁻¹, fun i => ?_⟩, ⟨fun _ => (FreeGroup.of ())⁻¹, fun i => ?_⟩⟩
    · show sub _ _ (c ()) = 1
      rw [a3, e3, ← a1, ← a2]
      simp
    · show sub _ _ (c ()) = 1
      rw [a4, e4, ← a1, ← a2]
      simp
  · intro i
    cases i <;> simp [sub]
  · rintro ⟨f, hf⟩
    have h := hf true
    have h' : f true * FreeGroup.of false * FreeGroup.of true * f true * (FreeGroup.of true)⁻¹
        * (FreeGroup.of false)⁻¹ * (f true)⁻¹ * FreeGroup.of true = 1 := by
      simpa [sub] using h
    have h2 := congrArg φ h'
    simp only [map_mul, map_inv, map_one, hA, hB] at h2
    exact D1 _ h2
  · rintro ⟨f, hf⟩
    have h0 := hf false
    have h0' : FreeGroup.of false * f false = 1 := by
      simpa [sub] using h0
    have hf0 : f false = (FreeGroup.of false)⁻¹ := (inv_eq_of_mul_eq_one_right h0').symm
    have h := hf true
    have h' : FreeGroup.of true * f false * f true * FreeGroup.of true * (f true)⁻¹
        * (f false)⁻¹ * (FreeGroup.of true)⁻¹ * f true = 1 := by
      simpa [sub] using h
    rw [hf0] at h'
    have h2 := congrArg φ h'
    simp only [map_mul, map_inv, map_one, hA, hB] at h2
    exact D2 _ h2
