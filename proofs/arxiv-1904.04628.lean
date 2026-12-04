import OMAStatements.S_arxiv_1904_04628
import Mathlib

open OMA.S_arxiv_1904_04628

theorem OMA.cone_prod {G : Type*} [Group G] (P : G → Prop)
    (hmul : ∀ x y, P x → P y → P (x * y)) :
    ∀ l : List G, l ≠ [] → (∀ x ∈ l, P x) → P l.prod := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _ hall
    rcases t with _ | ⟨b, t'⟩
    · simpa using hall a (by simp)
    · rw [List.prod_cons]
      exact hmul _ _ (hall a (by simp))
        (ih (by simp) (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

theorem OMA.cone_tree {S G : Type*} [Group G] (eval : FreeGroup S →* G) (P : G → Prop)
    (hmul : ∀ x y, P x → P y → P (x * y)) (h1 : ¬ P 1)
    (htot : ∀ x, x ≠ 1 → P x ∨ P x⁻¹) :
    ∀ path, NonorderingSubtree eval path → (∀ w ∈ path, P (eval w)) → False := by
  intro path t
  induction t with
  | leaf word nonempty onPath relation =>
    intro hp
    apply h1
    rw [← relation, MonoidHom.map_list_prod]
    apply OMA.cone_prod P hmul
    · simpa using nonempty
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      exact hp w (onPath w hw)
  | branch w nontrivial left right ihl ihr =>
    intro hp
    rcases htot _ nontrivial with h | h
    · apply ihl
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h
      · exact hp v hv
    · apply ihr
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simpa using h
      · exact hp v hv

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G _ eval ⟨w, hw, ht⟩ ⟨ord, hord⟩
  letI := ord
  have mul_lt : ∀ a b : G, a < b → ∀ c : G, c * a < c * b := fun a b h c => hord c h
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · -- eval w < 1, cone P := (· < 1)
    refine OMA.cone_tree eval (fun x => x < 1) ?_ ?_ ?_ [w] ht ?_
    · intro x y hx hy
      have := mul_lt _ _ hy x
      rw [mul_one] at this
      exact lt_trans this hx
    · exact lt_irrefl 1
    · intro x hx
      rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inl h
      · right
        have := mul_lt _ _ h x⁻¹
        simpa using this
    · intro v hv
      rw [List.mem_singleton] at hv
      subst hv; exact hlt
  · refine OMA.cone_tree eval (fun x => 1 < x) ?_ ?_ ?_ [w] ht ?_
    · intro x y hx hy
      have := mul_lt _ _ hy x
      rw [mul_one] at this
      exact lt_trans hx this
    · exact lt_irrefl 1
    · intro x hx
      rcases lt_or_gt_of_ne hx with h | h
      · right
        have := mul_lt _ _ h x⁻¹
        simpa using this
      · exact Or.inl h
    · intro v hv
      rw [List.mem_singleton] at hv
      subst hv; exact hgt
