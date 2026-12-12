import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

-- Credit: @HrBDev
-- Count the odd steps and all halvings, including the last single halving.
open CollatzConjecture

private lemma count_steps (bs : List ℕ) :
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).1 = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, List.foldr_cons]
    exact congrArg Nat.succ ih

private lemma offset_pos (bs : List ℕ) :
    0 < (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [List.cons_append, List.foldr_cons]
    exact add_pos (by positivity) (mul_pos (by positivity) ih)

private lemma rotate {k m : ℕ} (hk : 0 < k) (hm : 0 < m ∧ collatzStep^[k] m = m ∧
    m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4) :
    0 < collatzStep m ∧ collatzStep^[k] (collatzStep m) = collatzStep m ∧
      collatzStep m ≠ 1 ∧ collatzStep m ≠ 2 ∧ collatzStep m ≠ 4 := by
  obtain ⟨hp, hc, h1, h2, h4⟩ := hm
  have cyc : collatzStep^[k] (collatzStep m) = collatzStep m := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hc]
  refine ⟨by simp only [collatzStep, Nat.even_iff]; split <;> omega, cyc, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Function.iterate_succ_apply] at hc
  have stays : ∀ i, collatzStep m = 1 ∨ collatzStep m = 2 ∨ collatzStep m = 4 →
      collatzStep^[i] (collatzStep m) = 1 ∨ collatzStep^[i] (collatzStep m) = 2 ∨
      collatzStep^[i] (collatzStep m) = 4 := by
    intro i h
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h] <;> decide
  specialize stays j
  rw [hc] at stays
  omega

-- d counts initial halvings. Each odd step absorbs the next run of halvings.
private lemma encode (m t : ℕ) (hm : ¬ Even m) (ht : 2 * t = 3 * m + 1)
    (j x : ℕ) (h : collatzStep^[j] x = m) :
    ∃ (d : ℕ) (bs : List ℕ), (d = 0 ↔ ¬ Even x) ∧ d + bs.sum + bs.length = j ∧ (∀ b ∈ bs, 1 ≤ b) ∧
      (2 : ℤ)^d * (2^(bs.sum+1) * t) =
        3^(bs.length+1) * (x : ℤ) + 2^d * (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 := by
  induction j generalizing x with
  | zero =>
    change x = m at h
    subst x
    refine ⟨0, [], by simp [hm], by simp, by simp, ?_⟩
    norm_num
    omega
  | succ j ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨d, bs, hd, len, hp, he⟩ := ih (collatzStep x) h
    by_cases hx : Even x
    · have hx' : (x : ℤ) = 2 * (collatzStep x : ℤ) := by
        rw [collatzStep, if_pos hx]
        rw [Nat.even_iff] at hx
        omega
      refine ⟨d+1, bs, by simp [hx], by omega, hp, ?_⟩
      rw [hx', pow_succ (2 : ℤ) d]
      linear_combination 2 * he
    · have hev : Even (collatzStep x) := by
        rw [collatzStep, if_neg hx, Nat.even_iff]
        rw [Nat.even_iff] at hx
        omega
      have hdpos := Nat.pos_of_ne_zero (fun h0 => hd.mp h0 hev)
      refine ⟨0, d :: bs, by simp [hx], by rw [List.sum_cons, List.length_cons]; omega, ?_, ?_⟩
      · rw [List.forall_mem_cons]
        exact ⟨by omega, hp⟩
      rw [List.sum_cons, Nat.add_assoc, pow_add, List.length_cons, pow_succ (3 : ℤ) (bs.length+1),
        List.cons_append, List.foldr_cons]
      dsimp only
      rw [count_steps]
      rw [collatzStep, if_neg hx] at he
      push_cast at he
      linear_combination he

private theorem sizedWord : ∀ n k : ℕ, 0 < n → 0 < k → collatzStep^[k] n = n → n ≠ 1 → n ≠ 2 → n ≠ 4 →
    ∃ bs : List ℕ,
      let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
      let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
      bs.length + 1 + (bs.sum + 1) = k ∧ bs ≠ [] ∧ (∀ d ∈ bs, 1 ≤ d) ∧ 0 < D ∧ D ∣ C := by
  classical
  intro n k hn hk hc h1 h2 h4
  have witness : ∃ m, 0 < m ∧ collatzStep^[k] m = m ∧ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4 :=
    ⟨n, hn, hc, h1, h2, h4⟩
  let m := Nat.find witness
  have hm : 0 < m ∧ collatzStep^[k] m = m ∧ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4 :=
    Nat.find_spec witness
  have low : ∀ i, m ≤ collatzStep^[i] m := by
    intro i
    apply Nat.find_min' witness
    induction i with
    | zero => exact hm
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact rotate hk ih
  have mo : ¬ Even m := by
    intro h
    have := low 1
    rw [Function.iterate_one, collatzStep, if_pos h] at this
    omega
  let t := collatzStep^[2] m
  have ht : 2 * t = 3 * m + 1 := by
    have ev : Even (3 * m + 1) := by
      rw [Nat.even_iff] at mo ⊢
      omega
    change 2 * collatzStep (collatzStep m) = _
    rw [show collatzStep m = 3 * m + 1 by rw [collatzStep, if_neg mo], collatzStep, if_pos ev]
    rw [Nat.even_iff] at ev
    omega
  have odd : ¬ Even t := by
    intro h
    have hmin : m ≤ collatzStep t := low 3
    rw [collatzStep, if_pos h] at hmin
    omega
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hfix := hm.2.1
    rw [show k = 1 by omega, Function.iterate_one, collatzStep, if_neg mo] at hfix
    omega
  have back : collatzStep^[k - 2] t = m := by
    unfold t
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk2, hm.2.1]
  obtain ⟨d, bs, hd, len, hp, he⟩ := encode m t mo ht _ _ back
  have := hd.mpr odd
  subst d
  simp only [pow_zero, one_mul] at he
  have ne : bs ≠ [] := by
    rintro rfl
    norm_num at he
    omega
  have eq : (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 =
      ((2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * t := by
    linear_combination -he
  have pos := offset_pos bs
  rw [eq] at pos
  exact ⟨bs, by omega, ne, hp, pos_of_mul_pos_left pos (by positivity), t, eq⟩

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H1 := by
  intro n k hn hk hc h1 h2 h4
  obtain ⟨bs, _, rest⟩ := sizedWord n k hn hk hc h1 h2 h4
  exact ⟨bs, rest⟩
