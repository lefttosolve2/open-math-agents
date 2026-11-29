import OMAStatements.S_mo_311755
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of mo-311755: Global convex upper approximation to a linear factor times an exponential

For fixed coefficients `α : Fin m → ℝ`, `β : Fin n → ℝ`, and a reference point
`z₀ : (Fin m → ℝ) × (Fin n → ℝ)`, write `u z = dotProduct α z.1`, `v z = -dotProduct β z.2`,
`u₀ = u z₀`, `v₀ = v z₀`, and `c = Real.exp v₀ > 0`.

We construct an explicit global convex majorizer `g` attaining equality at `z₀` by splitting on
the sign of `u₀`:
1. If `0 < u₀`, set `g z = (c / (2 * u₀)) * (u z)^2 + (u₀ / (2 * c)) * exp (2 * v z)`.
   Then `g z - u z * exp (v z) = (c * u z - u₀ * exp (v z))^2 / (2 * u₀ * c) ≥ 0`.
2. If `u₀ ≤ 0`, set
   `g z = u₀ * c * (1 + v z - v₀) + (u z - u₀) * c - c^2 * (v z - v₀) - (1 / 2) * c^2`
   `      + (1 / 2) * (u z - u₀)^2 + (1 / 2) * exp (2 * v z)`.
   Then `g z - u z * exp (v z) = (-u₀ + c) * (exp (v z) - c * (1 + v z - v₀))`
   `      + (1 / 2) * ((u z - u₀) - (exp (v z) - c))^2 ≥ 0`.
-/

namespace OMA.P_mo_311755

private lemma convexOn_of_affine {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → ℝ) (hf : ∀ x y : E, ∀ a b : ℝ, a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  rw [hf x y a b hab, smul_eq_mul, smul_eq_mul]

private lemma convexOn_sq_of_affine {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → ℝ) (hf : ∀ x y : E, ∀ a b : ℝ, a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    ConvexOn ℝ Set.univ (fun z => (f z) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [hf x y a b hab]
  nlinarith [sq_nonneg (f x - f y), mul_nonneg ha hb]

private lemma convexOn_exp_of_affine {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → ℝ) (hf : ∀ x y : E, ∀ a b : ℝ, a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    ConvexOn ℝ Set.univ (fun z => Real.exp (f z)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [hf x y a b hab]
  have h := convexOn_exp.2 (Set.mem_univ (f x)) (Set.mem_univ (f y)) ha hb hab
  simpa only [smul_eq_mul] using h

private lemma dotProduct_combo {k : ℕ} (w x y : Fin k → ℝ) (a b : ℝ) :
    dotProduct w (a • x + b • y) = a * dotProduct w x + b * dotProduct w y := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

end OMA.P_mo_311755

theorem OMA.solution : type_of% @OMA.S_mo_311755.main := by
  intro m n α β _ _ z₀
  let u : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun z => dotProduct α z.1
  let v : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun z => -dotProduct β z.2
  have hu : ∀ x y : (Fin m → ℝ) × (Fin n → ℝ), ∀ a b : ℝ, a + b = 1 →
      u (a • x + b • y) = a * u x + b * u y := by
    intro x y a b _
    exact OMA.P_mo_311755.dotProduct_combo α x.1 y.1 a b
  have hv : ∀ x y : (Fin m → ℝ) × (Fin n → ℝ), ∀ a b : ℝ, a + b = 1 →
      v (a • x + b • y) = a * v x + b * v y := by
    intro x y a b _
    change -dotProduct β (a • x.2 + b • y.2) = a * (-dotProduct β x.2) + b * (-dotProduct β y.2)
    rw [OMA.P_mo_311755.dotProduct_combo β x.2 y.2 a b]
    ring
  have h2v : ∀ x y : (Fin m → ℝ) × (Fin n → ℝ), ∀ a b : ℝ, a + b = 1 →
      2 * v (a • x + b • y) = a * (2 * v x) + b * (2 * v y) := by
    intro x y a b hab
    rw [hv x y a b hab]
    ring
  let u₀ : ℝ := u z₀
  let v₀ : ℝ := v z₀
  let c : ℝ := Real.exp v₀
  have hc : 0 < c := Real.exp_pos v₀
  have hexp2 : ∀ t : ℝ, Real.exp (2 * t) = (Real.exp t) ^ 2 := fun t => by
    rw [two_mul, Real.exp_add, sq]
  by_cases hu₀ : 0 < u₀
  · refine ⟨fun z => (c / (2 * u₀)) * (u z) ^ 2 + (u₀ / (2 * c)) * Real.exp (2 * v z),
      ?_, ?_, ?_⟩
    · have h1 : ConvexOn ℝ Set.univ (fun z => (c / (2 * u₀)) * (u z) ^ 2) :=
        (OMA.P_mo_311755.convexOn_sq_of_affine u hu).smul (by positivity)
      have h2 : ConvexOn ℝ Set.univ (fun z => (u₀ / (2 * c)) * Real.exp (2 * v z)) :=
        (OMA.P_mo_311755.convexOn_exp_of_affine (fun z => 2 * v z) h2v).smul (by positivity)
      exact h1.add h2
    · intro z
      change u z * Real.exp (v z) ≤
        (c / (2 * u₀)) * (u z) ^ 2 + (u₀ / (2 * c)) * Real.exp (2 * v z)
      rw [hexp2 (v z)]
      have hdiff :
          (c / (2 * u₀)) * (u z) ^ 2 + (u₀ / (2 * c)) * (Real.exp (v z)) ^ 2 -
            u z * Real.exp (v z) =
          (c * u z - u₀ * Real.exp (v z)) ^ 2 / (2 * u₀ * c) := by
        field_simp
        ring
      have hnn : 0 ≤ (c * u z - u₀ * Real.exp (v z)) ^ 2 / (2 * u₀ * c) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith
    · change (c / (2 * u₀)) * u₀ ^ 2 + (u₀ / (2 * c)) * Real.exp (2 * v₀) = u₀ * c
      rw [hexp2 v₀]
      change (c / (2 * u₀)) * u₀ ^ 2 + (u₀ / (2 * c)) * c ^ 2 = u₀ * c
      field_simp
      ring
  · have hu₀_le : u₀ ≤ 0 := le_of_not_gt hu₀
    let aPart : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun z =>
      u₀ * c * (1 + v z - v₀) + (u z - u₀) * c - c ^ 2 * (v z - v₀) - (1 / 2) * c ^ 2
    refine ⟨fun z => aPart z + (1 / 2) * (u z - u₀) ^ 2 + (1 / 2) * Real.exp (2 * v z),
      ?_, ?_, ?_⟩
    · have haPart : ∀ x y : (Fin m → ℝ) × (Fin n → ℝ), ∀ a b : ℝ, a + b = 1 →
          aPart (a • x + b • y) = a * aPart x + b * aPart y := by
        intro x y a b hab
        dsimp only [aPart]
        rw [hu x y a b hab, hv x y a b hab]
        have hb : b = 1 - a := by linarith
        rw [hb]
        ring
      have huShift : ∀ x y : (Fin m → ℝ) × (Fin n → ℝ), ∀ a b : ℝ, a + b = 1 →
          (u (a • x + b • y) - u₀) = a * (u x - u₀) + b * (u y - u₀) := by
        intro x y a b hab
        rw [hu x y a b hab]
        have hb : b = 1 - a := by linarith
        rw [hb]
        ring
      have h1 : ConvexOn ℝ Set.univ aPart :=
        OMA.P_mo_311755.convexOn_of_affine aPart haPart
      have h2 : ConvexOn ℝ Set.univ (fun z => (1 / 2 : ℝ) * (u z - u₀) ^ 2) :=
        (OMA.P_mo_311755.convexOn_sq_of_affine (fun z => u z - u₀) huShift).smul (by norm_num)
      have h3 : ConvexOn ℝ Set.univ (fun z => (1 / 2 : ℝ) * Real.exp (2 * v z)) :=
        (OMA.P_mo_311755.convexOn_exp_of_affine (fun z => 2 * v z) h2v).smul (by norm_num)
      exact (h1.add h2).add h3
    · intro z
      change u z * Real.exp (v z) ≤
        aPart z + (1 / 2) * (u z - u₀) ^ 2 + (1 / 2) * Real.exp (2 * v z)
      rw [hexp2 (v z)]
      have hexp_ge : c * (1 + v z - v₀) ≤ Real.exp (v z) := by
        have h1 : v z - v₀ + 1 ≤ Real.exp (v z - v₀) := Real.add_one_le_exp (v z - v₀)
        have h2 : c * (v z - v₀ + 1) ≤ c * Real.exp (v z - v₀) :=
          mul_le_mul_of_nonneg_left h1 hc.le
        have h3 : c * Real.exp (v z - v₀) = Real.exp (v z) := by
          change Real.exp v₀ * Real.exp (v z - v₀) = Real.exp (v z)
          rw [← Real.exp_add]
          ring_nf
        linarith
      have hdiff :
          aPart z + (1 / 2) * (u z - u₀) ^ 2 + (1 / 2) * (Real.exp (v z)) ^ 2 -
            u z * Real.exp (v z) =
          (-u₀ + c) * (Real.exp (v z) - c * (1 + v z - v₀)) +
            (1 / 2) * ((u z - u₀) - (Real.exp (v z) - c)) ^ 2 := by
        dsimp only [aPart]
        ring
      have hterm1 : 0 ≤ (-u₀ + c) * (Real.exp (v z) - c * (1 + v z - v₀)) :=
        mul_nonneg (by linarith) (by linarith)
      have hterm2 : 0 ≤ (1 / 2 : ℝ) * ((u z - u₀) - (Real.exp (v z) - c)) ^ 2 := by
        positivity
      linarith
    · change aPart z₀ + (1 / 2) * (u₀ - u₀) ^ 2 + (1 / 2) * Real.exp (2 * v₀) = u₀ * c
      rw [hexp2 v₀]
      change (u₀ * c * (1 + v₀ - v₀) + (u₀ - u₀) * c - c ^ 2 * (v₀ - v₀) - (1 / 2) * c ^ 2) +
        (1 / 2) * (u₀ - u₀) ^ 2 + (1 / 2) * c ^ 2 = u₀ * c
      ring
