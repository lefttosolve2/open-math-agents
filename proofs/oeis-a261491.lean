import OMAStatements.S_oeis_a261491
import Mathlib

open OMA.S_oeis_a261491

open Classical in
/-- The ordered adjacent pairs come in swapped couples, so their number is even. -/
theorem OMA.a261491_even (S : Finset Cell) :
    Even ((S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2)).card := by
  classical
  set F := (S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2)
  have hsplit := Finset.card_filter_add_card_filter_not (s := F)
    (fun e : Cell × Cell => e.1.1 + e.1.2 < e.2.1 + e.2.2)
  have hk : ∀ e ∈ F, e.1.1 + e.1.2 ≠ e.2.1 + e.2.2 := by
    intro e he
    simp only [F, Finset.mem_filter] at he
    rcases he.2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
  have hbij : (F.filter (fun e : Cell × Cell => e.1.1 + e.1.2 < e.2.1 + e.2.2)).card =
      (F.filter (fun e : Cell × Cell => ¬ e.1.1 + e.1.2 < e.2.1 + e.2.2)).card := by
    apply Finset.card_nbij' (fun e => (e.2, e.1)) (fun e => (e.2, e.1))
    · intro e he
      simp only [F, Finset.coe_filter, Finset.product_eq_sprod, Finset.mem_product, Set.mem_setOf_eq,
        Finset.mem_filter] at he ⊢
      refine ⟨⟨⟨he.1.1.2, he.1.1.1⟩, ?_⟩, by omega⟩
      rcases he.1.2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h1.symm, Or.inr h2⟩
      · exact Or.inl ⟨h1.symm, Or.inl h2⟩
      · exact Or.inr ⟨h1.symm, Or.inr h2⟩
      · exact Or.inr ⟨h1.symm, Or.inl h2⟩
    · intro e he
      have hne := hk e (Finset.mem_of_mem_filter _ he)
      simp only [F, Finset.coe_filter, Finset.product_eq_sprod, Finset.mem_product, Set.mem_setOf_eq,
        Finset.mem_filter] at he ⊢
      refine ⟨⟨⟨he.1.1.2, he.1.1.1⟩, ?_⟩, by omega⟩
      rcases he.1.2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h1.symm, Or.inr h2⟩
      · exact Or.inl ⟨h1.symm, Or.inl h2⟩
      · exact Or.inr ⟨h1.symm, Or.inr h2⟩
      · exact Or.inr ⟨h1.symm, Or.inl h2⟩
    · intro e _
      rfl
    · intro e _
      rfl
  exact ⟨_, by rw [← hsplit, hbij]⟩

theorem OMA.a261491_ceil : Nat.ceil (2 + Real.sqrt (8 * ((3 : ℕ) : ℝ) - 4)) = 7 := by
  have e : (8 * ((3 : ℕ) : ℝ) - 4) = 20 := by norm_num
  rw [e, Nat.ceil_eq_iff (by norm_num)]
  have h1 : (4 : ℝ) < Real.sqrt 20 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 20 ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  constructor
  · push_cast
    linarith
  · push_cast
    linarith

/-- The statement fails at `n = 3`: every perimeter `4 n - (ordered adjacent pairs)` is even,
while `⌈2 + √20⌉ = 7` is odd. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261491.main) := by
  intro h
  obtain ⟨S, _, hc, hp, _⟩ := h 3 (by norm_num)
  rw [OMA.a261491_ceil] at hp
  obtain ⟨c, hcE⟩ := OMA.a261491_even S
  unfold perimeter at hp
  rw [hc] at hp
  classical
  have : ((S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2)).card = c + c := by
    convert hcE
  omega
