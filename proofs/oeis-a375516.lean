import OMAStatements.S_oeis_a375516

/-!
# Disproof of A375516 conjecture

The conjecture asserts that for every `n >= 5`, the denominator `a(n)` of
`S(n) = Sum_{k = 1..n} 1 / (k * A374663(k))` satisfies `a(n) % 10000 = 1200`.

We compute `next n (S n)` and `S (n + 1)` exactly for `n = 0, ..., 9`, obtaining
`S 10 = (d - 1) / d` where
`d = 23554197523775043569951631809272942045755944094320810352530343995293765200`.
Since `d - 1` and `d` are coprime, `a 10 = (S 10).den = d`, whose remainder modulo
`10000` is `5200`, contradicting the conjecture at `n = 10`.
-/

open OMA.S_oeis_a375516

private lemma next_eq (n : ℕ) (s : ℚ) (c : ℕ) (hc : 0 < c)
    (hlt : s + 1 / (((n : ℚ) + 1) * (c : ℚ)) < 1)
    (hge : c = 1 ∨ 1 ≤ s + 1 / (((n : ℚ) + 1) * ((c - 1 : ℕ) : ℚ))) :
    next n s = c := by
  unfold next
  rw [dif_pos ⟨c, hc, hlt⟩, Nat.find_eq_iff]
  refine ⟨⟨hc, hlt⟩, ?_⟩
  intro m hm ⟨hm0, hmlt⟩
  rcases hge with rfl | hge
  · omega
  · have hle : (m : ℚ) ≤ ((c - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : m ≤ c - 1)
    have hm_pos : (0 : ℚ) < ((n : ℚ) + 1) * (m : ℚ) := by positivity
    have hmul : ((n : ℚ) + 1) * (m : ℚ) ≤ ((n : ℚ) + 1) * ((c - 1 : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hdiv : 1 / (((n : ℚ) + 1) * ((c - 1 : ℕ) : ℚ)) ≤ 1 / (((n : ℚ) + 1) * (m : ℚ)) :=
      one_div_le_one_div_of_le hm_pos hmul
    linarith

private lemma step_S (n : ℕ) (s s' : ℚ) (c : ℕ)
    (hS : S n = s) (hc : 0 < c)
    (hlt : s + 1 / (((n : ℚ) + 1) * (c : ℚ)) < 1)
    (hge : c = 1 ∨ 1 ≤ s + 1 / (((n : ℚ) + 1) * ((c - 1 : ℕ) : ℚ)))
    (heq : s + 1 / (((n : ℚ) + 1) * (c : ℚ)) = s') :
    S (n + 1) = s' := by
  rw [S, hS, next_eq n s c hc hlt hge, heq]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375516.main) := by
  intro h
  have h0 : S 0 = 0 := rfl
  have h1 : S 1 = 1 / 2 :=
    step_S 0 _ _ 2 h0 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h2 : S 2 = 3 / 4 :=
    step_S 1 _ _ 2 h1 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h3 : S 3 = 11 / 12 :=
    step_S 2 _ _ 2 h2 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h4 : S 4 = 47 / 48 :=
    step_S 3 _ _ 4 h3 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h5 : S 5 = 1199 / 1200 :=
    step_S 4 _ _ 10 h4 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h6 : S 6 = 241199 / 241200 :=
    step_S 5 _ _ 201 h5 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h7 : S 7 = 9696481199 / 9696481200 :=
    step_S 6 _ _ 34458 h6 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h8 : S 8 = 11752718467440661199 / 11752718467440661200 :=
    step_S 7 _ _ 1212060151 h7 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h9 : S 9 = 15347376819435640471203267700016821199 / 15347376819435640471203267700016821200 :=
    step_S 8 _ _ 1305857607493406801 h8 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h10 : S 10 =
      23554197523775043569951631809272942045755944094320810352530343995293765199 /
      23554197523775043569951631809272942045755944094320810352530343995293765200 :=
    step_S 9 _ _ 1534737681943564047120326770001682121 h9 (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) (by norm_num)
  have h10_mod : a 10 % 10000 = 1200 := h 10 (by omega)
  have ha10 : a 10 = 23554197523775043569951631809272942045755944094320810352530343995293765200 := by
    rw [a, h10]
    norm_num
  omega
