import OMAStatements.S_arxiv_1905_12025
import Mathlib

private theorem aux {G H : Type} [Group G] [Group H] (π θ : G →* H) :
    ∀ factors : List G,
    (∀ (left right : List G) (g : G), factors = left ++ g :: right →
      θ g = π left.prod * π g * (π left.prod)⁻¹) →
    θ factors.reverse.prod = π factors.prod := by
  intro factors
  induction factors using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton l g ih =>
    intro h
    have ih' := ih (fun left right x hx => h left (right ++ [g]) x (by rw [hx]; simp))
    have hg := h l [] g rfl
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.prod_cons,
      map_mul, ih', hg, List.prod_append, List.prod_singleton, map_mul]
    group

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12025.main := by
  intro G H _ _ factors π θ h
  exact aux π θ factors h
