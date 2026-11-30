import OMAStatements.S_oeis_a261491

namespace A261491
open OMA.S_oeis_a261491

lemma not_adj_self (x : Cell) : ¬ Adjacent x x := by
  unfold Adjacent
  omega

lemma adj_symm {x y : Cell} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at *
  omega

/-- The ordered adjacent pairs inside `S` come in swapped pairs, so their number is even. -/
lemma even_adj (S : Finset Cell) (inst : DecidablePred fun e : Cell × Cell => Adjacent e.1 e.2) :
    Even (@Finset.filter (Cell × Cell) (fun e => Adjacent e.1 e.2) inst (S.product S)).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution (fun e _ => Prod.swap e) ?_ ?_ ?_ ?_
  · intro e _
    decide
  · intro e he _ hfix
    have hadj : Adjacent e.1 e.2 := (Finset.mem_filter.mp he).2
    have h12 : e.2 = e.1 := congrArg Prod.fst hfix
    rw [h12] at hadj
    exact not_adj_self _ hadj
  · intro e he
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp he
    have hmem' : e.1 ∈ S ∧ e.2 ∈ S := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem'.2, hmem'.1⟩, adj_symm hadj⟩
  · intro e _
    exact Prod.swap_swap e

lemma ceil_three : Nat.ceil (2 + Real.sqrt (8 * ((3 : ℕ) : ℝ) - 4)) = 7 := by
  have h20 : (8 * ((3 : ℕ) : ℝ) - 4) = 20 := by norm_num
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 20 by norm_num)
  have hn := Real.sqrt_nonneg (20 : ℝ)
  have h4 : (4 : ℝ) < Real.sqrt 20 := by nlinarith
  have h5 : Real.sqrt 20 ≤ 5 := by nlinarith
  rw [Nat.ceil_eq_iff (by norm_num), h20]
  constructor
  · norm_num; linarith
  · norm_num; linarith

lemma key (c : ℕ) (h : 4 * 3 - c = 7) (hc : Even c) : False := by
  obtain ⟨d, hd⟩ := hc
  omega

end A261491

-- Refutes the formal statement as written: at n = 3 the claimed value is 7, but the
-- formal perimeter 4 * card - (ordered adjacent pairs) of a 3-cell set is always even.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261491.main) := by
  intro h
  obtain ⟨S, -, hcard, hper, -⟩ := h 3 (by norm_num)
  rw [A261491.ceil_three] at hper
  unfold OMA.S_oeis_a261491.perimeter at hper
  rw [hcard] at hper
  exact A261491.key _ hper (A261491.even_adj S _)
