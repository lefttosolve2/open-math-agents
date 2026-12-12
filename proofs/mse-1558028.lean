import OMAStatements.S_mse_1558028

/-!
# Proof of `mse-1558028`: Homomorphisms up to Homotopy and Classifying Spaces

Constructive proof (zero `Classical.choice`, zero extra imports) of all four parts:
1. Strict group homomorphisms `f : H →* G` commute with all bar-construction face maps
   `barFace` (via `map_mul`) and degeneracy maps `barDegen` (via `map_one`).
2. In the discrete setting, any multiplicative map `f : H → G` automatically preserves `1`
   (by left cancellation in `G`) and therefore upgrades to a strict `H →* G`.
3. Non-uniqueness of `Bf`: on `ℤ/2`, the trivial 2-cocycle `μ₀(a, b) = 0` and the cup-product
   2-cocycle `μ₁(a, b) = a ∧ b` are both 2-cocycles, yet not cohomologous (`H²(ℤ/2; ℤ/2) ≠ 0`).
4. Non-existence of `Bf`: the 3-cochain `ω(a, b, c) = a ∧ b ∧ c` on `ℤ/2` is a 3-cocycle
   (`δω = 0`), yet admits no 2-cochain `μ` with `δμ = ω` (`H³(ℤ/2; ℤ/2) ≠ 0`).
-/

namespace OMA.P_mse_1558028

open OMA.S_mse_1558028

universe u

private lemma barMap_barFace {H G : Type u} [Group H] [Group G] (f : H →* G) {n : ℕ}
    (k : Fin (n + 2)) (x : BarSimplex H (n + 1)) :
    barMap f (barFace k x) = barFace k (barMap f x) := by
  funext i
  dsimp only [barMap, barFace]
  split
  · rfl
  · split
    · rfl
    · split
      · exact map_mul f _ _
      · rfl

private lemma barMap_barDegen {H G : Type u} [Group H] [Group G] (f : H →* G) {n : ℕ}
    (k : Fin (n + 1)) (x : BarSimplex H n) :
    barMap f (barDegen k x) = barDegen k (barMap f x) := by
  funext i
  dsimp only [barMap, barDegen]
  split
  · rfl
  · split
    · exact map_one f
    · rfl

private lemma mul_preserving_map_one {H G : Type u} [Group H] [Group G] (f : H → G)
    (hf : ∀ x y : H, f (x * y) = f x * f y) : f 1 = 1 := by
  have hmul : f 1 * f 1 = f 1 := by
    rw [← hf 1 1, mul_one]
  calc
    f 1 = 1 * f 1 := (one_mul (f 1)).symm
    _ = ((f 1)⁻¹ * f 1) * f 1 := by rw [inv_mul_cancel]
    _ = (f 1)⁻¹ * (f 1 * f 1) := mul_assoc _ _ _
    _ = (f 1)⁻¹ * f 1 := by rw [hmul]
    _ = 1 := inv_mul_cancel (f 1)

private lemma z2_two_cocycles_non_cohomologous :
    ∃ μ₀ μ₁ : Bool → Bool → Bool,
      IsZ2Cocycle2 μ₀ ∧ IsZ2Cocycle2 μ₁ ∧ ¬ Cohomologous2 μ₀ μ₁ := by
  refine ⟨fun _ _ => false, fun a b => a && b, ?_, ?_, ?_⟩
  · intro a b c
    rfl
  · intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨h, hh⟩
    have h00 := hh false false
    have h11 := hh true true
    cases h0 : h false <;> cases h1 : h true <;> simp_all [z2Add]

private lemma z2_three_cocycle_not_coboundary :
    ∃ ω : Bool → Bool → Bool → Bool,
      IsZ2Cocycle3 ω ∧ ¬ IsZ2Coboundary3 ω := by
  refine ⟨fun a b c => a && b && c, ?_, ?_⟩
  · intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · rintro ⟨μ, hμ⟩
    have h011 := hμ false true true
    have h110 := hμ true true false
    have h111 := hμ true true true
    cases m00 : μ false false <;>
    cases m01 : μ false true <;>
    cases m10 : μ true false <;>
    cases m11 : μ true true <;>
    simp_all [z2Add]

end OMA.P_mse_1558028

theorem OMA.solution : type_of% @OMA.S_mse_1558028.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H G _ _ f n
    exact ⟨fun k x => OMA.P_mse_1558028.barMap_barFace f k x,
      fun k x => OMA.P_mse_1558028.barMap_barDegen f k x⟩
  · intro H G _ _ f hf
    let φ : H →* G :=
      { toFun := f
        map_one' := OMA.P_mse_1558028.mul_preserving_map_one f hf
        map_mul' := hf }
    exact ⟨φ, fun _ => rfl, fun _ k x => OMA.P_mse_1558028.barMap_barFace φ k x⟩
  · exact OMA.P_mse_1558028.z2_two_cocycles_non_cohomologous
  · exact OMA.P_mse_1558028.z2_three_cocycle_not_coboundary
