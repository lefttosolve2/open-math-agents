import OMAReductions.R_oeis_a085574_R1

open OMA.S_oeis_a085574

-- The palindromes with a 1 at each end and zeros between them are unbounded.
private lemma palindrome_above (m : ℕ) : ∃ p, m ≤ p ∧ IsPalindrome p := by
  let k := (Nat.digits 10 m).length
  let ds : List ℕ := 1 :: List.replicate k 0 ++ [1]
  have hd : Nat.digits 10 (Nat.ofDigits 10 ds) = ds := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      simp [ds, List.mem_replicate] at hd
      rcases hd with rfl | ⟨_, rfl⟩ | rfl <;> decide
    · intro h
      simp [ds]
  refine ⟨Nat.ofDigits 10 ds, ?_, ?_⟩
  · have hm : m < 10 ^ k := Nat.lt_base_pow_length_digits (by decide)
    have hp : Nat.ofDigits 10 ds = 1 + 10 ^ (k + 1) := by
      simp [ds, Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, pow_succ]
      ring
    rw [hp, pow_succ]
    omega
  · unfold IsPalindrome
    rw [hd]
    simp [ds, List.reverse_append]

private def failsPalindrome (n : ℕ) : Bool :=
  let m := n * (n + 1) * (n + 2)
  let ds := Nat.digits 10 m
  let dsNext := Nat.digits 10 (m + 1)
  !(decide (ds.reverse = ds)) && !(decide (dsNext.reverse = dsNext))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 16000000 in
private theorem checkedRange : (List.range' 109 4892).all failsPalindrome = true := by
  decide +kernel

-- Credit: @leo-cheung-itlger
theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := by
  intro n hlo hhi
  let m := n * (n + 1) * (n + 2)
  have hn : n ∈ List.range' 109 4892 := by
    rw [List.mem_range']
    exact ⟨n - 109, by omega, by omega⟩
  have hchecked := (List.all_eq_true.mp checkedRange) n hn
  have hpair : ¬ IsPalindrome m ∧ ¬ IsPalindrome (m + 1) := by
    simpa [failsPalindrome, IsPalindrome, m] using hchecked
  obtain ⟨p, hp, hpal⟩ := palindrome_above m
  have hne : {k : ℕ | IsPalindrome (m + k)}.Nonempty := by
    refine ⟨p - m, ?_⟩
    change IsPalindrome (m + (p - m))
    rwa [Nat.add_sub_of_le hp]
  have hmin : IsPalindrome (m + a n) := Nat.sInf_mem hne
  by_contra! h
  have : a n = 0 ∨ a n = 1 := by omega
  rcases this with hz | ho
  · exact hpair.1 (by simpa [hz] using hmin)
  · exact hpair.2 (by simpa [ho] using hmin)
