import OMAReductions.R_oeis_a103513_R1

-- Source of the finite range and initial witnesses: reductions/oeis-a103513.R1.lean
-- (@perturbedmuffin, Apache-2.0).

private theorem binPow_eq_pow {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem lucasCertificate (p : ℕ) (a : ZMod p) (factors : List ℕ)
    (hf : factors.prod = p - 1) (hp : ∀ q ∈ factors, Nat.Prime q)
    (hfull : npowBinRec (p - 1) a = 1)
    (hparts : ∀ q ∈ factors, npowBinRec ((p - 1) / q) a ≠ 1) : Nat.Prime p := by
  apply lucas_primality p a ((binPow_eq_pow a _).symm.trans hfull)
  intro q hq hd
  have hmem := mem_list_primes_of_dvd_prod hq.prime (fun r hr ↦ (hp r hr).prime) (hf.symm ▸ hd)
  simpa only [binPow_eq_pow] using hparts q hmem

private theorem primeAtWitness {k : ℕ} (p n value : ℕ)
    (hp : p.Prime) (hc : Nat.count Nat.Prime p = k - 1)
    (hv : primorial p / 2 - 2 ^ n = value) (hprime : value.Prime) :
    ∃ e : ℕ, (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ e).Prime := by
  exact ⟨n, by rwa [← hc, Nat.nth_count hp, hv]⟩

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a103513_R1.H1 := by
  intro k hklo hkhi
  interval_cases k
  · apply primeAtWitness 3 0 2 <;> decide
  · apply primeAtWitness 5 1 13 <;> decide
  · apply primeAtWitness 7 1 103 <;> decide
  · apply primeAtWitness 11 1 1153 (by decide) (by decide) (by decide)
    norm_num
  · apply primeAtWitness 13 1 15013 (by decide) (by decide) (by decide)
    norm_num
  · apply primeAtWitness 17 1 255253 (by decide) (by decide) (by decide)
    norm_num
  · apply primeAtWitness 19 1 4849843 (by decide) (by decide) (by decide)
    norm_num
  · apply primeAtWitness 23 16 111480899 (by decide) (by decide) (by decide)
    apply lucasCertificate _ 2 [2, 31, 47, 67, 571] (by decide)
      (by norm_num [List.forall_mem_cons]) (by decide) (by decide)
  · apply primeAtWitness 29 9 3234846103 (by decide) (by decide) (by decide)
    apply lucasCertificate _ 5 [2, 3, 19, 3109, 9127] (by decide)
      (by norm_num [List.forall_mem_cons]) (by decide) (by decide)
  · apply primeAtWitness 31 16 100280179529 (by decide) (by decide) (by decide)
    apply lucasCertificate _ 3 [2, 2, 2, 103, 5701, 21347] (by decide)
      (by norm_num [List.forall_mem_cons]) (by decide) (by decide)
