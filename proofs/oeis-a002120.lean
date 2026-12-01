import OMAStatements.S_oeis_a002120

namespace OMA.A002120P

def f (n : ℕ) : ℤ :=
  if n ≤ 1 then 0 else if n = 2 then -2 else
    -(f (n - 2)) +
      (∑ q ∈ ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)).attach, f (n - q.1)) +
      (if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0)
termination_by n
decreasing_by
  · omega
  · have := (Finset.mem_filter.1 q.2).2.2
    omega

theorem f_rec (n : ℕ) (hn : 2 < n) :
    f n = -(f (n - 2)) +
      (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), f (n - q)) +
      (if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0) := by
  rw [f, if_neg (by omega), if_neg (by omega),
    Finset.sum_attach ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)) (fun q => f (n - q))]

end OMA.A002120P

open OMA.S_oeis_a002120 OMA.A002120P in
theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main := by
  refine ⟨f, ⟨by rw [f]; simp, by rw [f]; simp, by rw [f]; simp, fun n hn => ?_⟩, ?_⟩
  · rw [f_rec n hn]
    ring
  · intro b ⟨h0, h1, h2, hb⟩
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge 2 n with hn | hn
      · have e := hb n hn
        rw [f_rec n hn, ← ih (n - 2) (by omega)]
        rw [Finset.sum_congr rfl (g := fun q => b (n - q)) (fun q hq => by
          have := (Finset.mem_filter.1 hq).2.2
          exact (ih (n - q) (by omega)).symm)]
        linarith
      · interval_cases n
        · rw [h0, f]; simp
        · rw [h1, f]; simp
        · rw [h2, f]; simp
