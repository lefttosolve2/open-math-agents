import OMAStatements.S_mo_358978
import Mathlib.Tactic

/-!
# Proof that quasi-isometry (`OMA.S_mo_358978.Rel`) is an equivalence relation in ZFC (`mo-358978`)

Reflexivity uses `id` with `(A, B, C) = (1, 0, 0)`.
Symmetry uses `Classical.choose` on essential surjectivity of `φ : M₁ → M₂`, with
constants `(A, A * (B + 2 * C), A * (B + C))`.
Transitivity composes `φ₂ ∘ φ₁` with constants `(A₁ * A₂, A₂ * B₁ + B₂, A₂ * C₁ + B₂ + C₂)`.
-/

namespace OMA.P_mo_358978

private lemma rel_refl (M : Type) [MetricSpace M] : OMA.S_mo_358978.Rel M M := by
  refine ⟨id, 1, 0, 0, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  · intro x y
    simp
  · intro z
    exact ⟨z, by simp⟩

private lemma rel_symm (M₁ M₂ : Type) [MetricSpace M₁] [MetricSpace M₂]
    (h : OMA.S_mo_358978.Rel M₁ M₂) : OMA.S_mo_358978.Rel M₂ M₁ := by
  rcases h with ⟨φ, A, B, C, hA, hB, hC, hlip, hsurj⟩
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let ψ : M₂ → M₁ := fun z => Classical.choose (hsurj z)
  have hψ : ∀ z : M₂, dist z (φ (ψ z)) ≤ C := fun z => Classical.choose_spec (hsurj z)
  have hB' : 0 ≤ A * (B + 2 * C) := mul_nonneg hApos.le (by linarith)
  have hC' : 0 ≤ A * (B + C) := mul_nonneg hApos.le (by linarith)
  refine ⟨ψ, A, A * (B + 2 * C), A * (B + C), hA, hB', hC', ?_, ?_⟩
  · intro z₁ z₂
    obtain ⟨hl_lo, hl_hi⟩ := hlip (ψ z₁) (ψ z₂)
    have h1 := hψ z₁
    have h2 := hψ z₂
    have htri1 : dist (φ (ψ z₁)) (φ (ψ z₂)) ≤ dist z₁ z₂ + 2 * C := by
      have ht := dist_triangle4 (φ (ψ z₁)) z₁ z₂ (φ (ψ z₂))
      rw [dist_comm (φ (ψ z₁)) z₁] at ht
      linarith
    have htri2 : dist z₁ z₂ ≤ dist (φ (ψ z₁)) (φ (ψ z₂)) + 2 * C := by
      have ht := dist_triangle4 z₁ (φ (ψ z₁)) (φ (ψ z₂)) z₂
      rw [dist_comm (φ (ψ z₂)) z₂] at ht
      linarith
    constructor
    · have hle1 : dist z₁ z₂ - (B + 2 * C) ≤ A * dist (ψ z₁) (ψ z₂) := by linarith
      have hdiv : (dist z₁ z₂ - (B + 2 * C)) / A ≤ dist (ψ z₁) (ψ z₂) :=
        (div_le_iff₀' hApos).mpr hle1
      have hBC : (B + 2 * C) / A ≤ A * (B + 2 * C) := by
        have hmul : (B + 2 * C) / A ≤ B + 2 * C := div_le_self (by linarith) hA
        have hmul2 : B + 2 * C ≤ A * (B + 2 * C) := le_mul_of_one_le_left (by linarith) hA
        exact hmul.trans hmul2
      linarith [show (dist z₁ z₂ - (B + 2 * C)) / A = 1 / A * dist z₁ z₂ - (B + 2 * C) / A by ring]
    · have hle2 : 1 / A * dist (ψ z₁) (ψ z₂) ≤ dist z₁ z₂ + (B + 2 * C) := by linarith
      have hmul : dist (ψ z₁) (ψ z₂) ≤ A * (dist z₁ z₂ + (B + 2 * C)) := by
        have := mul_le_mul_of_nonneg_left hle2 hApos.le
        have hcancel : A * (1 / A * dist (ψ z₁) (ψ z₂)) = dist (ψ z₁) (ψ z₂) := by
          field_simp [hApos.ne']
        linarith
      linarith
  · intro x
    refine ⟨φ x, ?_⟩
    obtain ⟨hl_lo, _⟩ := hlip x (ψ (φ x))
    have hclose := hψ (φ x)
    have hle : 1 / A * dist x (ψ (φ x)) ≤ B + C := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle hApos.le
    have hcancel : A * (1 / A * dist x (ψ (φ x))) = dist x (ψ (φ x)) := by
      field_simp [hApos.ne']
    linarith

private lemma rel_trans (M₁ M₂ M₃ : Type) [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃]
    (h₁₂ : OMA.S_mo_358978.Rel M₁ M₂) (h₂₃ : OMA.S_mo_358978.Rel M₂ M₃) :
    OMA.S_mo_358978.Rel M₁ M₃ := by
  rcases h₁₂ with ⟨φ₁, A₁, B₁, C₁, hA₁, hB₁, hC₁, hlip₁, hsurj₁⟩
  rcases h₂₃ with ⟨φ₂, A₂, B₂, C₂, hA₂, hB₂, hC₂, hlip₂, hsurj₂⟩
  have hA₁pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one hA₁
  have hA₂pos : 0 < A₂ := lt_of_lt_of_le zero_lt_one hA₂
  have hA : 1 ≤ A₁ * A₂ := one_le_mul_of_one_le_of_one_le hA₁ hA₂
  have hB : 0 ≤ A₂ * B₁ + B₂ := by positivity
  have hC : 0 ≤ A₂ * C₁ + B₂ + C₂ := by positivity
  refine ⟨φ₂ ∘ φ₁, A₁ * A₂, A₂ * B₁ + B₂, A₂ * C₁ + B₂ + C₂, hA, hB, hC, ?_, ?_⟩
  · intro x y
    obtain ⟨h1_lo, h1_hi⟩ := hlip₁ x y
    obtain ⟨h2_lo, h2_hi⟩ := hlip₂ (φ₁ x) (φ₁ y)
    constructor
    · have hdiv1 : 1 / A₂ * (1 / A₁ * dist x y - B₁) - B₂ ≤
          1 / A₂ * dist (φ₁ x) (φ₁ y) - B₂ := by
        have := mul_le_mul_of_nonneg_left h1_lo (by positivity : 0 ≤ 1 / A₂)
        linarith
      have hdivB : B₁ / A₂ ≤ A₂ * B₁ := by
        exact (div_le_self hB₁ hA₂).trans (le_mul_of_one_le_left hB₁ hA₂)
      have hid : 1 / (A₁ * A₂) * dist x y - (B₁ / A₂ + B₂) =
          1 / A₂ * (1 / A₁ * dist x y - B₁) - B₂ := by
        field_simp [hA₁pos.ne', hA₂pos.ne']
        ring
      dsimp [Function.comp]
      linarith
    · have hmul : A₂ * dist (φ₁ x) (φ₁ y) + B₂ ≤ A₂ * (A₁ * dist x y + B₁) + B₂ := by
        have := mul_le_mul_of_nonneg_left h1_hi hA₂pos.le
        linarith
      dsimp [Function.comp]
      linarith
  · intro z
    obtain ⟨y, hy⟩ := hsurj₂ z
    obtain ⟨x, hx⟩ := hsurj₁ y
    refine ⟨x, ?_⟩
    obtain ⟨_, h2_hi⟩ := hlip₂ y (φ₁ x)
    have hmul : A₂ * dist y (φ₁ x) ≤ A₂ * C₁ := mul_le_mul_of_nonneg_left hx hA₂pos.le
    have htri := dist_triangle z (φ₂ y) (φ₂ (φ₁ x))
    dsimp [Function.comp]
    linarith

private lemma solve_main :
    (∀ (M : Type) [MetricSpace M], OMA.S_mo_358978.Rel M M) ∧
      (∀ (M₁ M₂ : Type) [MetricSpace M₁] [MetricSpace M₂],
        OMA.S_mo_358978.Rel M₁ M₂ → OMA.S_mo_358978.Rel M₂ M₁) ∧
      ∀ (M₁ M₂ M₃ : Type) [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃],
        OMA.S_mo_358978.Rel M₁ M₂ → OMA.S_mo_358978.Rel M₂ M₃ → OMA.S_mo_358978.Rel M₁ M₃ :=
  ⟨rel_refl, rel_symm, rel_trans⟩

end OMA.P_mo_358978

theorem OMA.solution : type_of% @OMA.S_mo_358978.main :=
  OMA.P_mo_358978.solve_main
