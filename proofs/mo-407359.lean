import OMAStatements.S_mo_407359

open Finset in
lemma count_aux (n d k : ℕ) :
    (((univ.filter (fun A : Fin k → Finset (Fin n) =>
        (∀ i, (A i).card = d) ∧ ∀ j, ∃ i, j ∈ A i)).card : ℕ) : ℤ)
      = ∑ r ∈ range (n + 1), (-1 : ℤ) ^ r * (n.choose r : ℤ) * (((n - r).choose d : ℤ) ^ k) := by
  classical
  set T : Finset (Fin k → Finset (Fin n)) := univ.filter (fun A => ∀ i, (A i).card = d) with hT
  have h1 : ((univ.filter (fun A : Fin k → Finset (Fin n) =>
        (∀ i, (A i).card = d) ∧ ∀ j, ∃ i, j ∈ A i)).card : ℤ)
      = ∑ A ∈ T, ∑ S ∈ (univ.filter (fun j => ∀ i, j ∉ A i)).powerset, (-1 : ℤ) ^ S.card := by
    have : ∀ A ∈ T, ∑ S ∈ (univ.filter (fun j => ∀ i, j ∉ A i)).powerset, (-1 : ℤ) ^ S.card
        = if (∀ j, ∃ i, j ∈ A i) then 1 else 0 := by
      intro A _
      rw [sum_powerset_neg_one_pow_card]
      have : (univ.filter (fun j => ∀ i, j ∉ A i)) = ∅ ↔ ∀ j, ∃ i, j ∈ A i := by
        rw [filter_eq_empty_iff]
        constructor
        · intro h j; have := h (mem_univ j); push_neg at this; exact this
        · intro h j _; push_neg; exact h j
      simp only [this]
    rw [sum_congr rfl this, hT, sum_filter, card_filter]
    push_cast
    apply sum_congr rfl
    intro x _
    by_cases a : (∀ i, (x i).card = d) <;> by_cases b : (∀ j, ∃ i, j ∈ x i) <;> simp [a, b]
  have h2 : ∀ A : Fin k → Finset (Fin n),
      ∑ S ∈ (univ.filter (fun j => ∀ i, j ∉ A i)).powerset, (-1 : ℤ) ^ S.card
      = ∑ S : Finset (Fin n), if (∀ i, Disjoint S (A i)) then (-1 : ℤ) ^ S.card else 0 := by
    intro A
    rw [← sum_filter]
    apply sum_congr
    · ext S
      simp only [mem_powerset, subset_iff, mem_filter, mem_univ, true_and, mem_univ, Finset.mem_univ]
      constructor
      · intro h i
        rw [Finset.disjoint_left]
        intro x hx hxA
        exact h hx i hxA
      · intro h x hx i hxA
        exact Finset.disjoint_left.mp (h i) hx hxA
    · intros; rfl
  rw [h1, sum_congr rfl (fun A _ => h2 A), sum_comm]
  have h3 : ∀ S : Finset (Fin n),
      ∑ A ∈ T, (if (∀ i, Disjoint S (A i)) then (-1 : ℤ) ^ S.card else 0)
      = (-1 : ℤ) ^ S.card * (((n - S.card).choose d : ℕ) : ℤ) ^ k := by
    intro S
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (T.filter (fun A => ∀ i, Disjoint S (A i)))
        = Fintype.piFinset (fun _ : Fin k => powersetCard d Sᶜ) := by
      ext A
      simp only [hT, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_powersetCard]
      have e : ∀ i, Disjoint S (A i) ↔ A i ⊆ Sᶜ := by
        intro i
        rw [Finset.disjoint_left, Finset.subset_iff]
        constructor
        · intro h x hx; simpa using fun hs => h hs hx
        · intro h x hx hxA; have := h hxA; simp at this; exact this hx
      simp only [e]
      constructor
      · rintro ⟨h, h'⟩ i
        exact ⟨h' i, h i⟩
      · intro h
        exact ⟨fun i => (h i).2, fun i => (h i).1⟩
    rw [this, Fintype.card_piFinset]
    simp [card_powersetCard, card_compl, mul_comm]
  rw [sum_congr rfl (fun S _ => h3 S)]
  have := sum_powerset_apply_card (x := (univ : Finset (Fin n)))
    (fun r => (-1 : ℤ) ^ r * (((n - r).choose d : ℕ) : ℤ) ^ k)
  rw [powerset_univ] at this
  rw [this]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact sum_congr rfl (fun x _ => by ring)

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_407359.main := by
  intro n d k
  have h := count_aux n d k
  have h' : ((univ.filter (fun A : Fin k → Finset (Fin n) =>
        (∀ i, (A i).card = d) ∧ ∀ j, ∃ i, j ∈ A i)).card : ℚ)
      = ∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * (((n - r).choose d : ℚ) ^ k) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) h
  rw [h', Finset.sum_div]
