import OMAStatements.S_mo_232945

open OMA.S_mo_232945

private def tails (t : V) : ℕ → V → Finset V → Finset (List V)
  | 0, v, _ => if v = t then {[]} else ∅
  | k+1, v, S => (S.filter (fun w => adj v w = true)).biUnion
      (fun w => (tails t k w (S.erase w)).image (List.cons w))

private theorem mem_tails (t : V) (k : ℕ) (v : V) (S : Finset V) (l : List V) :
    l ∈ tails t k v S ↔
      l.length = k ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ route t v l := by
  induction k generalizing v S l with
  | zero =>
    cases l <;> by_cases h : v = t <;> simp [tails, h, route]
  | succ k ih =>
    cases l with
    | nil => simp [tails]
    | cons w ws =>
      simp [tails, ih, route, Finset.mem_erase, -Prod.forall, -Prod.exists]
      grind

private theorem card_tails (t : V) (k : ℕ) (v : V) (S : Finset V) :
    (tails t k v S).card = count t k v S := by
  induction k generalizing v S with
  | zero => by_cases h : v = t <;> simp [tails, count, h]
  | succ k ih =>
    rw [tails, Finset.card_biUnion]
    · simp [count, Finset.card_image_of_injective _ List.cons_injective, ih]
    · intro w _ u _ h
      apply Finset.disjoint_left.mpr
      intro l h1 h2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, he⟩ := Finset.mem_image.mp h2
      exact h (List.cons.inj he).1.symm

theorem OMA.solution : type_of% @OMA.S_mo_232945.main := by
  intro s t
  rw [← card_tails]
  convert Set.ncard_coe_finset (tails t 49 s (Finset.univ.erase s)) using 2
  ext l
  simp [mem_tails, -Prod.forall]
  grind
