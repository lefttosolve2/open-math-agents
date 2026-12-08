import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1

/-!
Step Erdos386.erdos_386.variants.two.R1.H2.R1.H2. Take `p = count Prime a` and
`q = count Prime (b + 1)`. A prime `n` with `a ≤ n ≤ b` equals `nth Prime (count Prime n)`, and
its index lies in `[p, q)` because `count` is monotone and strictly increases at primes.
Conversely, for `p ≤ i < q` the Galois connection between `count` and `nth` (there are
infinitely many primes) gives `a ≤ nth Prime i < b + 1`, and `nth Prime i` is prime.
-/

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1.H2 := by
  intro a b
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine ⟨Nat.count Nat.Prime a, Nat.count Nat.Prime (b + 1), ?_⟩
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨han, hnb⟩, hn⟩
    refine ⟨Nat.count Nat.Prime n, ⟨Nat.count_monotone _ han, ?_⟩, Nat.nth_count hn⟩
    exact Nat.count_strict_mono hn (by omega)
  · rintro ⟨i, ⟨hai, hib⟩, rfl⟩
    refine ⟨⟨(Nat.count_le_iff_le_nth hinf).mp hai, ?_⟩, Nat.nth_mem_of_infinite hinf i⟩
    have hlt := (Nat.lt_nth_iff_count_lt hinf).mp hib
    omega
