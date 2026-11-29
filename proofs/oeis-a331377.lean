import OMAStatements.S_oeis_a331377

open OMA.S_oeis_a331377

private lemma walk_parity (t : ℕ) :
    ((walk t).1 + (walk t).2) % 2 = (t : ℤ) % 2 := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    have hr : (runState t).1 % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [walk]
    simp only [Prod.fst_add, Prod.snd_add]
    unfold direction
    generalize (runState t).1 % 4 = r at hr ⊢
    interval_cases r <;> simp_all <;> omega

private lemma odd_prime_coords (i : ℕ) (hi : 2 ≤ i) :
    ((spiral (prime i)).1 + (spiral (prime i)).2) % 2 = 0 := by
  have hp : (prime i).Prime := Nat.prime_nth_prime _
  have hb : 3 ≤ prime i := by
    have h := Nat.add_two_le_nth_prime (i - 1)
    change 3 ≤ Nat.nth Nat.Prime (i - 1)
    omega
  have ho : Odd (prime i) := hp.odd_of_ne_two (by omega)
  have hm : prime i % 2 = 1 := Nat.odd_iff.mp ho
  unfold spiral
  rw [walk_parity]
  have hc : (((prime i - 1 : ℕ) : ℤ) % 2) = 0 := by
    exact_mod_cast (show (prime i - 1) % 2 = 0 by omega)
  exact hc

private lemma determinant_even (a b c d : ℤ) (h1 : (a+b)%2=0) (h2 : (c+d)%2=0) :
    Even (a*d-c*b) := by
  have ha : Even (a - b) := by rw [Int.even_iff]; omega
  have hb : Even (d - c) := by rw [Int.even_iff]; omega
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u * d + b * v, ?_⟩
  linear_combination d * hu + b * hv

theorem OMA.solution : type_of% @OMA.S_oeis_a331377.main := by
  intro hleg n hn
  by_cases h : n = 1
  · subst n
    refine ⟨1, ?_⟩
    norm_num [a, prime, spiral, walk, runState, direction, triangleArea,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  · have hn2 : 2 ≤ n := by omega
    have h0 := odd_prime_coords n hn2
    have h1 := odd_prime_coords (n+1) (by omega)
    have h2 := odd_prime_coords (n+2) (by omega)
    let v := spiral (prime n) - spiral (prime (n+1))
    let w := spiral (prime (n+2)) - spiral (prime (n+1))
    have hv : (v.1 + v.2) % 2 = 0 := by dsimp [v]; omega
    have hw : (w.1 + w.2) % 2 = 0 := by dsimp [w]; omega
    obtain ⟨z, hz⟩ := determinant_even v.1 v.2 w.1 w.2 hv hw
    refine ⟨|z|, ?_⟩
    simp only [a, triangleArea]
    change (↑(|v.1 * w.2 - v.2 * w.1|) : ℚ) / 2 = (↑(|z|) : ℚ)
    rw [mul_comm w.1 v.2] at hz
    rw [hz, show z + z = 2 * z by ring, abs_mul]
    norm_num