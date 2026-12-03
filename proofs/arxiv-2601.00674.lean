import OMAStatements.S_arxiv_2601_00674

/- Theorem: Kei Yuen Chan, Lemma 8.3. Statement: @unbowedgod (LTS #141820). -/
open OMA.S_arxiv_2601_00674

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main := by
  -- Kei Yuen Chan, arXiv:2601.00674, Lemma 8.3.
  intro a b c d e f hab hae hec hbf hfd
  obtain ⟨hac, hcb, hbd⟩ := hab
  have swap (x y u v : ℤ) (r : Multisegment) (hx : x ≤ u) (hy : y ≤ v)
      (hu : u ≤ y + 1) : Below (seg x v + seg u y + r) (seg x y + seg u v + r) := by
    rcases hx.lt_or_eq with hx | rfl
    · rcases hy.lt_or_eq with hy | rfl
      · exact Relation.ReflTransGen.single (Step.merge _ _ _ _ _ ⟨hx, hu, hy⟩)
      · exact Relation.ReflTransGen.refl
    · rw [add_comm (seg x v) (seg x y)]
      exact Relation.ReflTransGen.refl
  have finish := swap e b c f (seg a d) hec hbf hcb
  constructor
  · intro h
    constructor
    · have first := swap a f c d (seg e b) hac.le hfd (by omega)
      apply Relation.ReflTransGen.trans (b := seg e b + seg c f + seg a d)
      · simpa only [merged, add_assoc, add_comm, add_left_comm, Below] using first
      · simpa only [merged, add_assoc, add_comm, add_left_comm, Below] using finish
    · simpa only [add_assoc, add_comm, add_left_comm, Below] using
        Relation.ReflTransGen.single (Step.merge _ _ _ _ (seg c d) h)
  · intro h
    constructor
    · have first := swap a b e d (seg c f) hae hbd.le (by omega)
      apply Relation.ReflTransGen.trans (b := seg e b + seg c f + seg a d)
      · simpa only [merged, add_assoc, add_comm, add_left_comm, Below] using first
      · simpa only [merged, add_assoc, add_comm, add_left_comm, Below] using finish
    · simpa only [add_assoc, add_comm, add_left_comm, Below] using
        Relation.ReflTransGen.single (Step.merge _ _ _ _ (seg a b) h)
