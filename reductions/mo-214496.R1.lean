import OMAStatements.S_mo_214496

-- Reduction mo-214496.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_214496_R1

open OMA.S_mo_214496

def H1 : Prop := (∀ (i j k : Fin 3) (t₀ t s : ℝ),
      first (vertex i) (vertex j) (vertex k) t₀ = 0 →
      t₀ ∈ Icc (-1 : ℝ) 1 →
      first (vertex i) (vertex j) (vertex k) t =
        second (vertex i) (vertex j) (vertex k) s →
      first (vertex i) (vertex j) (vertex k) t = 0)

def H2 : Prop := (first (vertex 0) (vertex 1) (vertex 2) 0 = 0 ∧
      second (vertex 0) (vertex 1) (vertex 2) 0 = 0)

def H3 : Prop := (let a : Point := (1 / 2, 0)
     let b : Point := (-1 / 2, 0)
     let c : Point := (0, 0)
     a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
     inTriangle a ∧ inTriangle b ∧ inTriangle c ∧
     first a b c 0 = 0 ∧ second a b c 0 = 0 ∧
     (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧
     first a b c (1 / 2) = second a b c 1 ∧ 0 < (first a b c (1 / 2)).1)

def H4 : Prop := (∀ {α β : Type} (T : α → β) (P Q : Set α) (x : β),
      x ∈ T '' P ∩ T '' Q ↔
        ∃ p ∈ P, ∃ q ∈ Q, T p = T q ∧ T p = x) ∧ (∀ {α β : Type} (T : α → β), Function.Injective T → ∀ P Q : Set α,
      T '' (P ∩ Q) = T '' P ∩ T '' Q) ∧ (∀ {V W : Type} [AddCommMonoid V] [Module ℝ V]
      [AddCommMonoid W] [Module ℝ W] (T : V →ₗ[ℝ] W)
      (P : Set V) (y : W →ₗ[ℝ] ℝ),
      (∀ w ∈ T '' P, y w ≤ 1) ↔ (∀ p ∈ P, (y.comp T) p ≤ 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_214496.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_214496_R1
