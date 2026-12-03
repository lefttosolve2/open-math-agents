import OMAStatements.S_mo_103124

open OMA.S_mo_103124

private def graph (edges : List (Fin 10 × Fin 10)) : SimpleGraph (Fin 10) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ edges ∨ (b, a) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (edges : List (Fin 10 × Fin 10)) : DecidableRel (graph edges).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ edges ∨ (b, a) ∈ edges)))

private def matching : SimpleGraph (Fin 10) := graph [(1, 2), (3, 4), (5, 6), (7, 8)]

private def exampleEdges : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 6),
    (9, 3), (4, 7), (8, 1)]

private def exampleGraph : SimpleGraph (Fin 10) := graph exampleEdges

private instance : DecidableRel matching.Adj :=
  inferInstanceAs (DecidableRel (graph [(1, 2), (3, 4), (5, 6), (7, 8)]).Adj)

private instance : DecidableRel exampleGraph.Adj :=
  inferInstanceAs (DecidableRel (graph exampleEdges).Adj)

private theorem maximal : IsMaximalMatching exampleGraph matching := by
  unfold IsMaximalMatching Exposed
  decide

private theorem flower : IsFlower exampleGraph matching [0, 1, 2, 3, 4, 5] 6 [7, 8] := by
  simp only [IsFlower, List.cons_append, List.nil_append, StartsIn, Alternates, EdgeOfKind,
    Exposed]
  decide

private theorem path :
    IsAlternatingPath (EdgeOfKind exampleGraph matching) (Exposed matching)
      [9, 3, 4, 7, 8, 1, 2] := by
  simp only [IsAlternatingPath, StartsIn, Alternates, EdgeOfKind, Exposed]
  decide

private theorem flowerNeighbors : ∀ a : Fin 10,
    FlowerEdge [0, 1, 2, 3, 4, 5, 6, 7, 8, 6] a 3 → a = 2 ∨ a = 4 := by
  unfold FlowerEdge
  decide

private theorem destutterSuffixAux {α : Type*} [DecidableEq α]
    (earlier : List α) (a x : α) (tail : List α) :
    tail.destutter' (· ≠ ·) x <:+ (earlier ++ x :: tail).destutter' (· ≠ ·) a := by
  induction earlier generalizing a with
  | nil =>
      rw [List.nil_append, List.destutter'_cons]
      split
      · exact ⟨[a], rfl⟩
      · obtain rfl : a = x := Classical.not_not.mp ‹¬ a ≠ x›
        exact ⟨[], rfl⟩
  | cons b earlier ih =>
      rw [List.cons_append, List.destutter'_cons]
      split
      · obtain ⟨initial, h⟩ := ih b
        exact ⟨a :: initial, by rw [List.cons_append, h]⟩
      · exact ih a

private theorem destutterSuffix {α : Type*} [DecidableEq α]
    (earlier : List α) (x : α) (tail : List α) :
    (x :: tail).destutter (· ≠ ·) <:+ (earlier ++ x :: tail).destutter (· ≠ ·) := by
  cases earlier with
  | nil => exact ⟨[], rfl⟩
  | cons a earlier => exact destutterSuffixAux earlier a x tail

/--
The flower has stem 0–1–2–3–4–5–6 and blossom 6–7–8–6. The given path is
9–3–4–7–8–1–2. Its first flower vertex is 3. In the flower, the only
neighbors of 3 are 2 and 4, both of which occur in the retained suffix
even after contraction. Vertex 3 itself is matched.

The matching has maximum size. A perfect matching would have to pair 0
with 1 and 9 with 3, leaving vertex 2 with neither of its two neighbors.
-/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103124.main) := by
  intro claim
  obtain ⟨replacement, hchain, hstart, hcontracted, _, _⟩ :=
    claim exampleGraph matching maximal [0, 1, 2, 3, 4, 5] 6 [7, 8] flower
      [9] 3 [4, 7, 8, 1, 2] 2
      path rfl (by decide) ⟨7, by decide, by decide⟩ (by decide) (by decide)
  rcases replacement.eq_nil_or_concat' with rfl | ⟨earlier, previous, rfl⟩
  · exact hstart 4 (by decide : matching.Adj 3 4)
  · change (earlier ++ [previous] ++ [3]).IsChain
      (FlowerEdge [0, 1, 2, 3, 4, 5, 6, 7, 8, 6]) at hchain
    rw [List.append_assoc] at hchain
    have hprevious := flowerNeighbors previous (List.isChain_append_cons_cons.mp hchain).2.1
    let relabel : Fin 10 → Fin 10 := shrink 6 [7, 8]
    have failedSuffix (a : Fin 10) (ha : a = 2 ∨ a = 4) :
        ¬ ((a :: [3, 4, 6, 6, 1, 2]).destutter (· ≠ ·)).Nodup := by
      rcases ha with rfl | rfl <;> decide
    have hnodup := hcontracted.1
    change (((earlier ++ [previous] ++ [3, 4, 7, 8, 1, 2]).map relabel).destutter
      (· ≠ ·)).Nodup at hnodup
    have htail : ([3, 4, 7, 8, 1, 2] : List (Fin 10)).map relabel = [3, 4, 6, 6, 1, 2] := rfl
    have hmap : relabel previous = previous := by
      rcases hprevious with rfl | rfl <;> rfl
    have hsuffix := destutterSuffix (earlier.map relabel) previous [3, 4, 6, 6, 1, 2]
    apply failedSuffix previous hprevious
    apply List.Nodup.sublist hsuffix.sublist
    simpa only [List.map_append, List.map_cons, List.map_nil, hmap, htail, List.append_assoc,
      List.singleton_append] using hnodup
