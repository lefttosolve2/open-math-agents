import OMAStatements.S_arxiv_1904_04628

namespace OMA.X_arxiv_1904_04628
open OMA.S_arxiv_1904_04628

lemma prod_pos {G : Type*} [Group G] (P : G → Prop) (hmul : ∀ a b, P a → P b → P (a * b)) :
    ∀ l : List G, l ≠ [] → (∀ x ∈ l, P x) → P l.prod
  | [], h, _ => (h rfl).elim
  | [a], _, h => by simpa using h a (by simp)
  | a :: b :: l, _, h => by
    rw [List.prod_cons]
    exact hmul _ _ (h a (by simp))
      (prod_pos P hmul (b :: l) (by simp) (fun x hx => h x (List.mem_cons_of_mem a hx)))

lemma no_tree {S G : Type*} [Group G] (eval : FreeGroup S →* G) (P : G → Prop)
    (hmul : ∀ a b, P a → P b → P (a * b)) (h1 : ¬ P 1)
    (htri : ∀ g : G, g ≠ 1 → P g ∨ P g⁻¹) {path : List (FreeGroup S)}
    (t : NonorderingSubtree eval path) : (∀ x ∈ path, P (eval x)) → False := by
  induction t with
  | leaf word hne hon hrel =>
    intro hp
    apply h1
    rw [← hrel, map_list_prod]
    apply prod_pos P hmul
    · simpa using hne
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hp y (hon y hy)
  | branch w hw _ _ ihl ihr =>
    intro hp
    rcases htri _ hw with h | h
    · apply ihl
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact hp x hx
    · apply ihr
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using h
      · exact hp x hx

end OMA.X_arxiv_1904_04628

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G _ eval ⟨w, hw, t⟩ ⟨lo, hlo⟩
  letI := lo
  have hmul : ∀ a b : G, 1 < a → 1 < b → 1 < a * b := fun a b ha hb => by
    have := hlo a hb
    rw [mul_one] at this
    exact ha.trans this
  have htri : ∀ g : G, g ≠ 1 → 1 < g ∨ 1 < g⁻¹ := fun g hg => by
    rcases lt_or_gt_of_ne hg with h | h
    · right
      have := hlo g⁻¹ h
      rwa [inv_mul_cancel, mul_one] at this
    · left; exact h
  rcases htri _ hw with h | h
  · exact OMA.X_arxiv_1904_04628.no_tree eval (fun g => 1 < g) hmul (lt_irrefl 1) htri t
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact h)
  · refine OMA.X_arxiv_1904_04628.no_tree eval (fun g => 1 < g⁻¹)
      (fun a b ha hb => by rw [mul_inv_rev]; exact hmul _ _ hb ha) (by simp)
      (fun g hg => by rw [inv_inv]; exact (htri g hg).symm) t
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact h)
