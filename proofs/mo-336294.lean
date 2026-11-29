import OMAStatements.S_mo_336294

-- Problem: Martingales and intersection of random walks
-- Upstream: formal-conjectures statements/mo-336294.lean:0 (declaration OMA.S_mo_336294.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mo_336294

private lemma moves_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (moves G u).Nonempty := by
  classical
  unfold moves
  by_cases h : (Finset.univ.filter (G.Adj u)).Nonempty
  · simp [h]
  · simp [h]

private lemma successors_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (h : History n) : (successors G v h).Nonempty := by
  unfold successors
  exact (moves_nonempty G _).product (moves_nonempty G _)

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℚ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private lemma intersections_cons {n : ℕ} (v : Fin n) (h : History n) (z : Fin n × Fin n) :
    intersections v (z :: h) = intersections v h + additionalHits v h z := by
  unfold intersections additionalHits visits
  simp only [List.cons_append, List.map_cons, List.sum_cons]
  rw [list_sum_map_add]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_336294.main := by
  intro n G v
  refine ⟨fun h => intersections v h - compensator G v h, fun h _ => ?_⟩
  refine ⟨by ring, ?_⟩
  have hcard_pos : (0 : ℕ) < (successors G v h).card :=
    (successors_nonempty G v h).card_pos
  have hcard_ne : ((successors G v h).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hstep : ∀ z, intersections v (z :: h) - compensator G v (z :: h) =
      (intersections v h - compensator G v h) +
      additionalHits v h z -
      (∑ w ∈ successors G v h, additionalHits v h w) / (successors G v h).card := by
    intro z
    rw [intersections_cons, compensator]
    ring
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  field_simp [hcard_ne]
  ring
