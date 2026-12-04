import OMAStatements.S_arxiv_1905_12025
import Mathlib

/-!
By induction on a prefix `l` of the list of factors (adding elements on the right):
`θ (l.reverse.prod) = π l.prod`. If `l ++ [g]` is a prefix then
`θ (g * l.reverse.prod) = (π l.prod * π g * (π l.prod)⁻¹) * π l.prod = π (l.prod * g)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12025.main := by
  intro G H _ _ factors π θ h
  have key : ∀ (l r : List G), factors = l ++ r → θ l.reverse.prod = π l.prod := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro r _
      simp
    | append_singleton l g ih =>
      intro r hr
      have hr' : factors = l ++ g :: r := by
        rw [hr]
        simp
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.prod_cons,
        List.prod_append, List.prod_singleton, map_mul, map_mul, h l r g hr',
        ih (g :: r) hr', inv_mul_cancel_right]
  exact key factors [] (by simp)
