import OMAStatements.S_mo_484868

namespace XorCount
open OMA.S_mo_484868

private theorem lookup (f : Bool → Bool → Bool → ℕ) (i j k : Bool) :
    get (tab f) i j k = f i j k := by
  cases i <;> cases j <;> cases k <;> rfl

private theorem next_bound (A v : ℕ) (k b : Bool) :
    A+k.toNat ≤ 2*v+b.toNat ↔ A/2+(borrow A k b).toNat ≤ v := by
  have h : A % 2 = 0 ∨ A % 2 = 1 := by omega
  rcases h with h|h <;> cases k <;> cases b <;> simp [borrow,h] <;> omega

private theorem table_correct (n A B C : ℕ) (i j k : Bool) :
    count n (A+i.toNat) (B+j.toNat) (C+k.toNat) = get (digits n A B C) i j k := by
  induction n generalizing A B C i j k with
  | zero =>
    rw [digits, lookup]
    change (∑ _ : Unit, ∑ _ : Unit, if A+i.toNat ≤ 0 ∧ B+j.toNat ≤ 0 ∧ C+k.toNat ≤ 0
      then 1 else 0) = _
    simp
  | succ n ih =>
    rw [digits, lookup]
    calc
      _ = ∑ b : Bool, ∑ d : Bool,
        count n (A/2+(borrow A i b).toNat) (B/2+(borrow B j d).toNat)
          (C/2+(borrow C k (xor b d)).toNat) := by
            unfold count
            change (∑ x : Bool × Word n, ∑ y : Bool × Word n,
              if A+i.toNat ≤ 2*value n x.2+x.1.toNat ∧ B+j.toNat ≤ 2*value n y.2+y.1.toNat ∧
                C+k.toNat ≤ 2*sumValue n x.2 y.2 + (xor x.1 y.1).toNat then 1 else 0) = _
            simp_rw [Fintype.sum_prod_type, next_bound]
            apply Finset.sum_congr rfl
            intro b _
            exact Finset.sum_comm
      _ = _ := by simp_rw [ih]

end XorCount

theorem OMA.solution : type_of% @OMA.S_mo_484868.main := by
  intro n s t _ _ _ _
  simpa using XorCount.table_correct n (2^n-s) (2^n-s) (2^n-t) false false false

