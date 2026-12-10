import Research.ChronologicalContacts

/-!
# Chronological contact comparison on a complete bipartite graph with two hubs

For any number d ≥ 3 of leaves, start at one hub of K₂,ᵈ and choose any leaf
as target. At every positive time the probability of reaching that leaf is
strictly less than in the clique on the source and all d leaves. Both models
use the same contact alphabet, including inactive labels.
-/

namespace TwoHubComparison

open OMA.S_mo_264127 ChronologicalContacts
variable {L : Type}

abbrev Vertex (L : Type) := Bool ⊕ L
abbrev root : Vertex L := Sum.inl false
abbrev hub : Vertex L := Sum.inl true
abbrev leaf (l : L) : Vertex L := Sum.inr l

def core (A : Set L) : Vertex L → Vertex L → Prop
  | .inl _, .inr v | .inr v, .inl _ => v ∈ A
  | _, _ => False

private def fold (a : L) : Vertex L → Vertex L
  | .inl false => root
  | .inl true => leaf a
  | .inr v => leaf v

/-- Source contacts keep their labels. On every other contact swap the
second hub with the selected leaf at both ends. -/
private def shuffle [DecidableEq L] (a : L) : Vertex L × Vertex L ≃ Vertex L × Vertex L := by
  let s := Equiv.swap hub (leaf a)
  let go (e : Vertex L × Vertex L) :=
    if e.1 = root ∨ e.2 = root then e else (s e.1, s e.2)
  have sroot : s root = root := Equiv.swap_apply_of_ne_of_ne (by simp [root,hub]) (by simp [root,leaf])
  have keep (x : Vertex L) : s x = root ↔ x = root := by rw [← sroot]; exact s.injective.eq_iff
  have inv : Function.Involutive go := by
    rintro ⟨x,y⟩
    by_cases h : x = root ∨ y = root
    · simp [go,h]
    · simp [go,h,keep,s]
  exact ⟨go,go,inv,inv⟩

private theorem folding [DecidableEq L] {A : Set L} {a : L} (ha : a ∈ A) :
    Folds (core A) (clique (core A) root) (fold a) (shuffle a) := by
  intro x y edge
  rcases x with (i|u) <;> rcases y with (j|v) <;> simp only [core] at edge
  · cases i <;> by_cases hv : v = a <;> simp_all [fold, shuffle, clique, core, Equiv.swap_apply_def, root, hub, leaf]
    exact em _
  · cases j <;> by_cases hu : u = a <;> simp_all [fold, shuffle, clique, core, Equiv.swap_apply_def, root, hub, leaf]

theorem successes_le_clique [Fintype L] [DecidableEq L] {A : Set L} {j : L} (hj : j ∈ A) (k : ℕ) :
    successes (core A) root (leaf j) k ≤ successes (clique (core A) root) root (leaf j) k :=
  count_le (folding hj) root (leaf j) k

private theorem gap_two [Fintype L] [DecidableEq L] {A : Set L} {a b j : L}
    (ha : a ∈ A) (hb : b ∈ A) (hj : j ∈ A) (haj : a ≠ j) (hbj : b ≠ j) (hba : b ≠ a) :
    successes (core A) root (leaf j) 2 < successes (clique (core A) root) root (leaf j) 2 := by
  let w : Fin 2 → Vertex L × Vertex L := ![(root,leaf b),(leaf b,leaf j)]
  apply count_lt (folding ha) w
  · simp [w,hit,Fin.tail,shuffle,fold,clique,core,Equiv.swap_apply_def,root,hub,leaf,
      haj.symm,hbj,hba,hb,hj]
  · simp [w,hit,Fin.tail,core,root,leaf,hbj]

/-- Extra edges in attached parts can be discarded when their endpoints project to the
same anchor. Noncollapsed edges must be the original core contacts, with the same
ordered labels. This gives the comparison on the entire decorated graph. -/
theorem attached_strict [Fintype L] [DecidableEq L] (A : Finset L) {j : L} (hj : j ∈ A)
    (hd : 3 ≤ A.card) (R : Vertex L → Vertex L → Prop) (π : Vertex L → Vertex L)
    (hr : π root = root) (hjfix : π (leaf j) = leaf j)
    (hedges : Folds R (core (A : Set L)) π (Equiv.refl _))
    (hsource : ∀ v, core (A : Set L) root v → R root v)
    {t : ℝ} (ht : 0 < t) :
    prob R root (leaf j) t < prob (clique R root) root (leaf j) t := by
  let C := core (A : Set L)
  have hleft (k : ℕ) : successes R root (leaf j) k ≤ successes C root (leaf j) k := by
    simpa [hr,hjfix,C] using count_le hedges root (leaf j) k
  have hright : Folds (clique C root) (clique R root) id (Equiv.refl _) := by
    intro x y h
    refine Or.inr ⟨rfl, h.1, ?_, ?_⟩
    · exact h.2.1.imp_right (hsource x)
    · exact h.2.2.imp_right (hsource y)
  have hlift (k : ℕ) := count_le hright root (leaf j) k
  have hcard : 1 < (A.erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨haj,ha'⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbj,hb'⟩ := Finset.mem_erase.mp hb
  apply prob_lt (fun k => (hleft k).trans ((successes_le_clique (A := (A : Set L)) hj k).trans (hlift k))) (m := 2) _ ht
  exact ((hleft 2).trans_lt (gap_two (A := (A : Set L)) ha' hb' hj haj hbj hab.symm)).trans_le (hlift 2)

/-- Every leaf of K₂,ᵈ has strictly smaller arrival probability than in K_{d+1}. -/
theorem strict_comparison [Fintype L] [DecidableEq L] (hd : 3 ≤ Fintype.card L) (j : L)
    {t : ℝ} (ht : 0 < t) :
    prob (core Set.univ) root (leaf j) t < prob (clique (core Set.univ) root) root (leaf j) t := by
  apply attached_strict Finset.univ (Finset.mem_univ j) (by simpa using hd)
      (core Set.univ) id rfl rfl
  · intro x y h
    exact Or.inr ⟨rfl, by simpa using h⟩
  · intro v h
    simpa using h
  · exact ht

#print axioms attached_strict
#print axioms strict_comparison

end TwoHubComparison
