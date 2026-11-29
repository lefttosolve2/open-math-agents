import OMAStatements.S_mo_402230

/-!
# Counting positive representations by the sum of six pairwise products

We prove that for any positive integer `n`:
1. Every positive integer solution `(a, b, c, d)` to `form a b c d = n` satisfies `a ≤ n` and `b ≤ n`.
2. For each `(a, b)`, positive pairs `(c, d)` with `form a b c d = n` are in bijection with
   divisors `e` of `shifted n a b = n + a^2 + a*b + b^2` satisfying `a + b < e` and
   `a + b < shifted n a b / e`, via `(c, d) ↦ a + b + c`.
-/

namespace OMA.S_mo_402230

private lemma form_eq_iff (n a b c d : ℕ) :
    form a b c d = n ↔ (a + b + c) * (a + b + d) = shifted n a b := by
  have h : (a + b + c) * (a + b + d) = form a b c d + a * a + a * b + b * b := by
    unfold form
    ring
  rw [h, shifted]
  omega

private def repEquiv (n a b : ℕ) (hn : 0 < n) :
    {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ form a b p.1 p.2 = n} ≃
      {e : ℕ // e ∈ factors n a b} where
  toFun p :=
    ⟨a + b + p.1.1, by
      rcases p with ⟨⟨c, d⟩, hc, hd, hform⟩
      have hmul : (a + b + c) * (a + b + d) = shifted n a b :=
        (form_eq_iff n a b c d).mp hform
      have hpos : 0 < shifted n a b := by unfold shifted; omega
      have hdiv : shifted n a b / (a + b + c) = a + b + d := by
        rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
      simp only [factors, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨a + b + d, hmul.symm⟩, hpos.ne'⟩, by omega, by omega⟩⟩
  invFun e :=
    ⟨(e.1 - (a + b), shifted n a b / e.1 - (a + b)), by
      have he := e.2
      simp only [factors, Finset.mem_filter, Nat.mem_divisors] at he
      rcases he with ⟨⟨hdvd, _⟩, h1, h2⟩
      refine ⟨by omega, by omega, (form_eq_iff n a b _ _).mpr ?_⟩
      have hsub1 : a + b + (e.1 - (a + b)) = e.1 := by omega
      have hsub2 : a + b + (shifted n a b / e.1 - (a + b)) = shifted n a b / e.1 := by omega
      rw [hsub1, hsub2, Nat.mul_div_cancel' hdvd]⟩
  left_inv := fun ⟨(c, d), hc, hd, hform⟩ => by
    have hmul : (a + b + c) * (a + b + d) = shifted n a b :=
      (form_eq_iff n a b c d).mp hform
    have hdiv : shifted n a b / (a + b + c) = a + b + d := by
      rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
    ext
    · dsimp; omega
    · dsimp; rw [hdiv]; omega
  right_inv := fun ⟨e, he⟩ => by
    simp only [factors, Finset.mem_filter] at he
    ext
    dsimp
    omega

private lemma card_rep_eq (n a b : ℕ) (hn : 0 < n) :
    Nat.card {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ form a b p.1 p.2 = n} =
      (factors n a b).card := by
  rw [Nat.card_congr (repEquiv n a b hn), Nat.card_eq_fintype_card]
  exact Fintype.card_coe (factors n a b)

end OMA.S_mo_402230

theorem OMA.solution : type_of% @OMA.S_mo_402230.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro a b c d ha hb hc hd hform
    unfold OMA.S_mo_402230.form at hform
    constructor <;> nlinarith
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact OMA.S_mo_402230.card_rep_eq n a b hn
