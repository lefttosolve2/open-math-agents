import OMAStatements.S_arxiv_1904_04628
import Mathlib

namespace OMA.S_arxiv_1904_04628

lemma prod_pos {G : Type*} [Group G] (Pos : G → Prop)
    (h1 : ∀ x y, Pos x → Pos y → Pos (x * y)) :
    ∀ l : List G, l ≠ [] → (∀ x ∈ l, Pos x) → Pos l.prod
  | [], h, _ => absurd rfl h
  | [x], _, hl => by simpa using hl x (by simp)
  | x :: y :: t, _, hl => by
    rw [List.prod_cons]
    exact h1 _ _ (hl x (by simp)) (prod_pos Pos h1 (y :: t) (by simp)
      (fun z hz => hl z (List.mem_cons_of_mem _ hz)))

lemma tree_contra {S G : Type*} [Group G] (eval : FreeGroup S →* G) (Pos : G → Prop)
    (h1 : ∀ x y, Pos x → Pos y → Pos (x * y)) (h2 : ∀ x, x ≠ 1 → Pos x ∨ Pos x⁻¹)
    (h3 : ¬ Pos 1) (path : List (FreeGroup S)) (T : NonorderingSubtree eval path) :
    ¬ ∀ v ∈ path, Pos (eval v) := by
  induction T with
  | leaf word hne hon hrel =>
    intro hall
    have := prod_pos Pos h1 (word.map eval) (by simpa using hne)
      (fun x hx => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        exact hall w (hon w hw))
    rw [← map_list_prod, hrel] at this
    exact h3 this
  | branch w hw _ _ ihl ihr =>
    intro hall
    rcases h2 (eval w) hw with hp | hp
    · exact ihl fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hp
        · exact hall v hv
    · exact ihr fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · rw [map_inv]; exact hp
        · exact hall v hv

end OMA.S_arxiv_1904_04628

open OMA.S_arxiv_1904_04628 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G _ eval ⟨w, hw, T⟩ ⟨order, hord⟩
  letI := order
  let Pos : G → Prop := fun x => 1 < x
  have h1 : ∀ x y, Pos x → Pos y → Pos (x * y) := by
    intro x y hx hy
    have := hord x hy
    rw [mul_one] at this
    exact lt_trans hx this
  have h2 : ∀ x, x ≠ 1 → Pos x ∨ Pos x⁻¹ := by
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · right
      have := hord x⁻¹ h
      rwa [inv_mul_cancel, mul_one] at this
    · left; exact h
  have h3 : ¬ Pos 1 := lt_irrefl 1
  rcases h2 (eval w) hw with hp | hp
  · exact tree_contra eval Pos h1 h2 h3 [w] T (by simpa using hp)
  · refine tree_contra eval (fun x => Pos x⁻¹) (fun x y hx hy => ?_) (fun x hx => ?_) (by simpa using h3)
      [w] T (by simpa using hp)
    · rw [mul_inv_rev]; exact h1 _ _ hy hx
    · rcases h2 x hx with h | h
      · right; simpa using h
      · left; exact h
