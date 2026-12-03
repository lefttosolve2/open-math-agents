import OMAStatements.S_arxiv_1910_05932
import Mathlib

/-!
Assume the first three alternatives fail. Then `U` and its complement are closed under doubling,
and every negative `γ` moves some element of `U` out of `U`. A positive `γ` outside `U` leads to
a contradiction by comparing the witness `x` for `-γ` with `γ + γ`, and a negative `γ` inside `U`
leads to a contradiction by comparing `x + γ` with `γ + γ` and `x + x`. So `U` contains every
positive element and no negative one, and it is `Ici 0` or `Ioi 0` according to whether `0 ∈ U`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  by_cases hA' : ∃ γ : Γ, γ < 0 ∧ ∀ x ∈ U, x + γ ∈ U
  · exact Or.inl hA'
  by_cases hB' : ∃ γ : Γ, γ ∉ U ∧ γ + γ ∈ U
  · exact Or.inr (Or.inl hB')
  by_cases hC' : ∃ γ : Γ, γ + γ ∉ U ∧ γ ∈ U
  · exact Or.inr (Or.inr (Or.inl hC'))
  have hA : ∀ γ : Γ, γ < 0 → ∃ x ∈ U, x + γ ∉ U := by
    intro γ hγ
    by_contra hcon
    exact hA' ⟨γ, hγ, fun x hx => by
      by_contra hx'
      exact hcon ⟨x, hx, hx'⟩⟩
  have hB : ∀ γ : Γ, γ ∉ U → γ + γ ∉ U := fun γ h1 h2 => hB' ⟨γ, h1, h2⟩
  have hC : ∀ γ : Γ, γ ∈ U → γ + γ ∈ U := fun γ h1 => by
    by_contra h2
    exact hC' ⟨γ, h2, h1⟩
  have hP : ∀ γ : Γ, 0 < γ → γ ∈ U := by
    intro γ hγ
    by_contra hγU
    obtain ⟨x, hxU, hx⟩ := hA (-γ) (neg_lt_zero.mpr hγ)
    by_cases h : γ + γ ≤ x
    · have h2 : (0 : Γ) ≤ x - (γ + γ) := sub_nonneg.mpr h
      have h3 : x + 0 ≤ x + (x - (γ + γ)) := add_le_add (le_refl x) h2
      have e : x + (x - (γ + γ)) = (x + -γ) + (x + -γ) := by abel
      rw [add_zero, e] at h3
      exact hB (x + -γ) hx (hU h3 hxU)
    · exact hB γ hγU (hU (not_le.mp h).le hxU)
  have hN : ∀ γ : Γ, γ < 0 → γ ∉ U := by
    intro γ hγ hγU
    obtain ⟨x, hxU, hx⟩ := hA γ hγ
    have h1 : ¬ (γ + γ ≤ x + γ) := fun h => hx (hU h (hC γ hγU))
    have h2 : ¬ (x + x ≤ x + γ) := fun h => hx (hU h (hC x hxU))
    have h3 : x < γ := lt_of_add_lt_add_right (not_le.mp h1)
    have h4 : γ < x := lt_of_add_lt_add_left (not_le.mp h2)
    exact lt_asymm h3 h4
  by_cases h0 : (0 : Γ) ∈ U
  · right
    right
    right
    right
    ext x
    constructor
    · intro hx
      show 0 ≤ x
      by_contra hneg
      exact hN x (not_le.mp hneg) hx
    · intro hx
      exact hU hx h0
  · right
    right
    right
    left
    ext x
    constructor
    · intro hx
      show 0 < x
      have h1 : 0 ≤ x := by
        by_contra hneg
        exact hN x (not_le.mp hneg) hx
      refine lt_of_le_of_ne h1 (fun h => h0 ?_)
      rw [h]
      exact hx
    · intro hx
      exact hP x hx
