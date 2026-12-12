import OMAStatements.S_mo_476344

/-!
# The square-grid Tutte transfer
The invariant remembers connectivity only at vertices that can still occur.
First establish the update rule by testing cuts. Then split the subgraph
sum according to the first edge. The argument works for every edge list.
-/

open OMA.S_mo_476344

namespace GridTransfer

variable {p es : List Edge} {q : State} {e : Edge} {a b : ℕ}

lemma linked_refl (p : List Edge) (a : ℕ) : Linked p a a :=
  fun _ _ => Iff.rfl

lemma linked_symm (h : Linked p a b) : Linked p b a :=
  fun C hc => (h C hc).symm

lemma class_cut (p : List Edge) (a : ℕ) :
    ∀ f ∈ p, Linked p a f.1 ↔ Linked p a f.2 := by
  intro f hf
  exact ⟨fun h C hc => (h C hc).trans (hc f hf),
    fun h C hc => (h C hc).trans (hc f hf).symm⟩

def touches (p : List Edge) (e : Edge) (i : ℕ) : Prop :=
  Linked p i e.1 ∨ Linked p i e.2

lemma touches_cut (p : List Edge) (e : Edge) :
    ∀ f ∈ e :: p, touches p e f.1 ↔ touches p e f.2 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨fun _ => Or.inr (linked_refl _ _), fun _ => Or.inl (linked_refl _ _)⟩
  · have step (i : ℕ) : Linked p f.1 i ↔ Linked p f.2 i :=
      ⟨fun h => linked_symm ((class_cut p i f hf).mp (linked_symm h)),
       fun h => linked_symm ((class_cut p i f hf).mpr (linked_symm h))⟩
    exact or_congr (step _) (step _)

lemma linked_cons : Linked (e :: p) a b ↔
    Linked p a b ∨ (touches p e a ∧ touches p e b) := by
  constructor
  · intro hab
    by_cases ha : touches p e a
    · exact Or.inr ⟨ha, (hab _ (touches_cut p e)).mp ha⟩
    · left
      have hc : ∀ f ∈ e :: p, Linked p a f.1 ↔ Linked p a f.2 := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact iff_of_false (fun h => ha (.inl h)) (fun h => ha (.inr h))
        · exact class_cut p a f hf
      exact (hab _ hc).mp (linked_refl _ _)
  · intro h C hc
    have hp : ∀ f ∈ p, C f.1 ↔ C f.2 := fun f hf => hc f (List.mem_cons_of_mem _ hf)
    have side (i : ℕ) (hi : touches p e i) : C i ↔ C e.1 :=
      hi.elim (fun h' => h' C hp)
        (fun h' => (h' C hp).trans (hc e List.mem_cons_self).symm)
    exact h.elim (fun h' => h' C hp)
      (fun h' => (side a h'.1).trans (side b h'.2).symm)

/-- The two descriptions need agree only on future endpoints. -/
def represents (p es : List Edge) (q : State) : Prop :=
  ∀ i ∈ live es, ∀ j ∈ live es, (i = j ∨ (i, j) ∈ q) ↔ Linked p i j

lemma extend_live {i : ℕ} (hi : i ∈ live es) : i ∈ live (e :: es) := by
  simp only [live, Finset.mem_insert]
  exact Or.inr (Or.inr hi)

lemma represents_drop (h : represents p (e :: es) q) :
    represents p es (dropPast q (live es)) := by
  intro i hi j hj
  simpa only [dropPast, Finset.mem_filter, hi, hj, and_true] using
    h i (extend_live hi) j (extend_live hj)

lemma represents_fuse (h : represents p (e :: es) q) :
    represents (e :: p) es (fuse q e (live es)) := by
  intro i hi j hj
  have tag (u : ℕ) (hu : u ∈ live es) :
      (u = e.1 ∨ (u, e.1) ∈ q ∨ u = e.2 ∨ (u, e.2) ∈ q) ↔ touches p e u := by
    rw [← or_assoc]
    exact or_congr (h u (extend_live hu) e.1 (by simp [live]))
      (h u (extend_live hu) e.2 (by simp [live]))
  rw [linked_cons, ← h i (extend_live hi) j (extend_live hj), ← tag i hi, ← tag j hj]
  simp only [fuse, dropPast, Finset.mem_union, Finset.mem_filter,
    Finset.mem_product, hi, hj, true_and, and_true]
  by_cases hij : i = j
  · simp only [hij, true_or]
  · simp only [hij, ne_eq, not_false_eq_true, and_true, false_or]

lemma represents_empty (es : List Edge) : represents [] es ∅ := by
  intro i _ j _
  constructor
  · intro h
    rcases h with rfl | h
    · exact linked_refl _ _
    · simp at h
  · intro h
    exact Or.inl ((h (fun u => i = u) (by simp)).mp rfl)

lemma gain_le (p a : List Edge) : gain p a ≤ a.length := by
  induction a generalizing p with
  | nil => simp [gain]
  | cons e a ih =>
    rw [gain, List.length_cons]
    split
    · exact Nat.le.step (ih p)
    · exact Nat.succ_le_succ (ih _)

variable {R : Type} [CommRing R]

noncomputable def weight (x y : R) (p : List Edge) (k : ℕ) (a : List Edge) : R :=
  (x - 1) ^ (k - gain p a) * (y - 1) ^ (a.length - gain p a)

lemma weight_cycle (x y : R) (k : ℕ) (a : List Edge) (h : Linked p e.1 e.2) :
    weight x y p k (e :: a) = (y - 1) * weight x y p k a := by
  unfold weight
  rw [gain, if_pos h, List.length_cons]
  have le := gain_le p a
  rw [show a.length + 1 - gain p a = a.length - gain p a + 1 by omega,
    pow_succ', mul_left_comm]

lemma weight_join (x y : R) (k : ℕ) (a : List Edge) (h : ¬Linked p e.1 e.2) :
    weight x y p k (e :: a) = weight x y (e :: p) (k - 1) a := by
  unfold weight
  rw [gain, if_neg h, List.length_cons, Nat.add_sub_add_right,
    Nat.sub_add_eq, Nat.sub_right_comm]

/-- The rank budget is an index, not a division by x-1. In particular the
same formula works at x = 1. -/
lemma expand (x y : R) (es : List Edge) (p : List Edge) (q : State) (k : ℕ)
    (h : represents p es q) :
    (es.sublists'.map (weight x y p k)).sum = transfer x y es q k := by
  induction es generalizing p q k with
  | nil => simp [transfer, weight, gain]
  | cons e es ih =>
    have test : (e.1 = e.2 ∨ e ∈ q) ↔ Linked p e.1 e.2 :=
      h _ (by simp [live]) _ (by simp [live])
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map, transfer]
    simp only [Function.comp_def]
    by_cases he : Linked p e.1 e.2
    · simp only [if_pos (test.mpr he), weight_cycle x y k _ he]
      rw [List.sum_map_mul_left, ih p _ k (represents_drop h), sub_mul, one_mul]
      exact add_sub_cancel _ _
    · simp only [if_neg (mt test.mp he), weight_join x y k _ he]
      rw [ih p _ k (represents_drop h), ih _ _ _ (represents_fuse h)]

end GridTransfer

theorem OMA.solution : type_of% @OMA.S_mo_476344.main := by
  intro n _ _ R inst x y
  exact GridTransfer.expand x y (grid n) [] ∅ (n*n - 1)
    (GridTransfer.represents_empty _)
