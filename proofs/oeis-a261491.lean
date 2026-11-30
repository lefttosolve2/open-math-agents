import OMAStatements.S_oeis_a261491

open OMA.S_oeis_a261491

lemma a261491_adjacent_symm {x y : Cell} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at h ⊢
  omega

lemma a261491_adjacent_irrefl (x : Cell) : ¬ Adjacent x x := by
  intro h
  unfold Adjacent at h
  omega

lemma a261491_ceil_three :
    Nat.ceil (2 + Real.sqrt (8 * ((3 : Nat) : Real) - 4)) = 7 := by
  have hsq : (8 * ((3 : Nat) : Real) - 4) = 20 := by norm_num
  rw [hsq, Nat.ceil_eq_iff (by norm_num : 7 ≠ 0)]
  constructor
  · have hs : (4 : Real) < Real.sqrt 20 := by
      rw [Real.lt_sqrt (by norm_num : (0 : Real) ≤ 4)]
      norm_num
    calc ((7 - 1 : Nat) : Real)
        _ = 2 + 4 := by norm_num
        _ < 2 + Real.sqrt 20 := add_lt_add_right hs 2
  · have hs : Real.sqrt 20 ≤ (5 : Real) := by
      rw [Real.sqrt_le_left (by norm_num : (0 : Real) ≤ 5)]
      norm_num
    calc 2 + Real.sqrt 20
        _ ≤ 2 + 5 := add_le_add_right hs 2
        _ = 7 := by norm_num

lemma a261491_subtype_product_filter_card {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → α → Prop) [DecidableRel p] :
    (Finset.univ.filter (fun xy : ({x // x ∈ s} × {x // x ∈ s}) => p xy.1.1 xy.2.1)).card =
      ((s.product s).filter (fun e : α × α => p e.1 e.2)).card := by
  classical
  refine Finset.card_bij'
    (fun xy _ => (xy.1.1, xy.2.1))
    (fun e he =>
      ⟨⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1⟩,
       ⟨e.2, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2⟩⟩)
    ?_ ?_ ?_ ?_
  · intro xy hxy
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨xy.1.2, xy.2.2⟩, (Finset.mem_filter.mp hxy).2⟩
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  · intro xy hxy
    rfl
  · intro e he
    rfl

def a261491_induced_cell_graph (S : Finset Cell) : SimpleGraph {x // x ∈ S} where
  Adj x y := Adjacent x.1 y.1
  symm.symm _ _ h := a261491_adjacent_symm h
  loopless.irrefl _ h := a261491_adjacent_irrefl _ h

lemma a261491_ordered_adjacent_count_even (S : Finset Cell)
    [DecidablePred (fun e : Cell × Cell => Adjacent e.1 e.2)] :
    Even (((S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2)).card) := by
  classical
  let G := a261491_induced_cell_graph S
  have h2 := G.two_mul_card_edgeFinset
  have ht : (Finset.univ.filter (fun xy : ({x // x ∈ S} × {x // x ∈ S}) =>
        G.Adj xy.1 xy.2)).card =
      (((S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2)).card) := by
    change (Finset.univ.filter (fun xy : ({x // x ∈ S} × {x // x ∈ S}) =>
        Adjacent xy.1.1 xy.2.1)).card = _
    convert a261491_subtype_product_filter_card S Adjacent
  rw [ht] at h2
  exact even_iff_two_dvd.mpr ⟨G.edgeFinset.card, h2.symm⟩

lemma a261491_perimeter_even (S : Finset Cell) : Even (perimeter S) := by
  classical
  unfold perimeter
  have h4 : Even (4 * S.card) := by
    rw [show 4 * S.card = 2 * (2 * S.card) by ring]
    exact even_two_mul _
  exact h4.tsub (a261491_ordered_adjacent_count_even S)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261491.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  unfold IsMinimumPerimeter at h3
  rcases h3 with ⟨S, hpoly, hcard, hp, hmin⟩
  rw [a261491_ceil_three] at hp
  have hEven := a261491_perimeter_even S
  rw [hp] at hEven
  have hnot : ¬ Even (7 : Nat) := by norm_num
  exact hnot hEven

