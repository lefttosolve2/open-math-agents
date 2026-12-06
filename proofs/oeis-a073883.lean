import OMAStatements.S_oeis_a073883

/-!
The first four terms are 1, 3, 2, 6. From then on the partial sum exceeds
twice its length: 1 and 2 have already been used, so each subsequent term
adds at least 3. The prime average is therefore odd. Consecutive partial
sums alternate in parity, so every term from the fifth onward is odd.
-/

namespace PrimeAverages

open OMA.S_oeis_a073883 Finset

private noncomputable def total (n : ℕ) := ∑ i : Fin n, a (i.val+1)

private theorem total_succ (n : ℕ) : total (n+1) = total n + a (n+1) := by
  unfold total
  rw [Fin.sum_univ_castSucc]
  rfl

private def allowed (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i : Fin (n+1), a (i.val+1) ≠ m) ∧
    ∃ p : ℕ, p.Prime ∧ total (n+1) + m = (n+2)*p

private theorem chosen (n : ℕ) : allowed n (a (n+2)) := by
  rw [a]
  apply Nat.sInf_mem (s := {m | allowed n m})
  let s := total (n+1)
  obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes (s+1)
  have prod : 2*p ≤ (n+2)*p := Nat.mul_le_mul_right p (by omega)
  refine ⟨(n+2)*p-s, by omega, ?_, p, prime, ?_⟩
  · intro i
    have h : a (i.val+1) ≤ s :=
      single_le_sum (f := fun i : Fin (n+1) => a (i.val+1)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · change s + ((n+2)*p-s) = (n+2)*p
    omega

private theorem least {n m : ℕ} (hm : allowed n m) : a (n+2) ≤ m := by
  rw [a]
  exact Nat.sInf_le hm

private theorem first : a 1 = 1 := by rw [a]
private theorem sum1 : total 1 = 1 := by simp [total, first]

private theorem second : a 2 = 3 := by
  have hi : a 2 ≤ 3 := least ⟨by decide, fun i => by fin_cases i; norm_num [first], 2, Nat.prime_two,
    by norm_num [sum1]⟩
  obtain ⟨pos, fresh, p, _, eq⟩ := chosen 0
  have ne : 1 ≠ a 2 := first ▸ fresh 0
  have : 1 + a 2 = 2*p := sum1 ▸ eq
  omega

private theorem sum2 : total 2 = 4 := by rw [total_succ 1, sum1, second]

private theorem third : a 3 = 2 := by
  have hi : a 3 ≤ 2 := least ⟨by decide, fun i => by fin_cases i <;> norm_num [first, second], 2,
    Nat.prime_two, by norm_num [sum2]⟩
  obtain ⟨pos, fresh, _⟩ : allowed 1 (a 3) := chosen 1
  have ne : 1 ≠ a 3 := first ▸ fresh 0
  omega

private theorem sum3 : total 3 = 6 := by rw [total_succ 2, sum2, third]

private theorem fourth : a 4 = 6 := by
  have hi : a 4 ≤ 6 := least ⟨by decide, fun i => by fin_cases i <;> norm_num [first, second, third], 3,
    by decide, by norm_num [sum3]⟩
  obtain ⟨pos, fresh, p, _, eq⟩ := chosen 2
  have ne : 2 ≠ a 4 := third ▸ fresh 2
  have : 6 + a 4 = 4*p := sum3 ▸ eq
  omega

private theorem large_term (j : ℕ) : 3 ≤ a (j+5) := by
  obtain ⟨pos, fresh, _⟩ : allowed (j+3) (a (j+5)) := chosen (j+3)
  have h₁ : 1 ≠ a (j+5) := first ▸ fresh ⟨0, by omega⟩
  have h₂ : 2 ≠ a (j+5) := third ▸ fresh ⟨2, by omega⟩
  omega

private theorem above_two (j : ℕ) : 2*(j+4) < total (j+4) := by
  induction j with
  | zero => norm_num [total_succ 3, sum3, fourth]
  | succ j ih =>
    rw [show j+1+4 = (j+4)+1 by omega, total_succ]
    have h := large_term j
    change 2*(j+4+1) < total (j+4) + a (j+5)
    omega

private theorem sum_parity (j : ℕ) : total (j+4) % 2 = (j+4) % 2 := by
  obtain ⟨_, _, p, hp, eq⟩ := chosen (j+2)
  have h : total (j+4) = (j+4)*p := (total_succ (j+3)).trans eq
  have p_ne : p ≠ 2 := by
    intro e
    have huge := above_two j
    rw [h, e] at huge
    omega
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two p_ne)
  rw [h, Nat.mul_mod, odd, mul_one, Nat.mod_mod]

theorem odd_from_five (j : ℕ) : a (j+5) % 2 = 1 := by
  have h := sum_parity j
  have h' := sum_parity (j+1)
  rw [show j+1+4=(j+4)+1 by omega, total_succ] at h'
  change (total (j+4) + a (j+5)) % 2 = (j+5) % 2 at h'
  omega

theorem four_is_missing (n : ℕ) (hn : 0 < n) : a n ≠ 4 := by
  by_cases h : n < 5
  · interval_cases n <;> norm_num [first, second, third, fourth]
  · have := odd_from_five (n-5)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega

end PrimeAverages

theorem OMA.solution : type_of% @OMA.S_oeis_a073883.main :=
  ⟨4, by decide, PrimeAverages.four_is_missing⟩
