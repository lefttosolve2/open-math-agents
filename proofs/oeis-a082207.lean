import OMAStatements.S_oeis_a082207

open OMA.S_oeis_a082207 List in
theorem OMA.solution : type_of% @OMA.S_oeis_a082207.main := by
  have d (k : ℕ) : Nat.digits 10 (Nat.ofDigits 10 (7 :: (replicate k 1 ++ 7 :: (replicate k 1 ++ [7])))) =
      7 :: (replicate k 1 ++ 7 :: (replicate k 1 ++ [7])) :=
    Nat.digits_ofDigits _ (by norm_num) _ (by simp; omega) (by simp)
  refine Set.infinite_of_injective_forall_mem
    (f := fun k => Nat.ofDigits 10 (7 :: (replicate k 1 ++ 7 :: (replicate k 1 ++ [7])))) (fun a b h => ?_) fun k => ?_
  · have := congrArg (length ∘ Nat.digits 10) h
    simp [d] at this
    omega
  · norm_num [isPalindrome, digitProd, d, prod_replicate]
