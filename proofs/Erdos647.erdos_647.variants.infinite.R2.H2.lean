import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R2

-- Step Erdos647.erdos_647.variants.infinite.R2.H2: hypothesis H2 of reduction Erdos647.erdos_647.variants.infinite.R2
-- Credit: @Whiteoak789
-- H2 := ∀ q c : ℕ, q % 4 = 3 → 6 ≤ c → c ≤ 7 →     ((5 * q).divisors.card ≤ c ↔ q.Prime ∨ ∃ p : ℕ, p.Prime ∧ q = 5 * p)  private lemma mul_prime_bound (d : ℕ) {p : ℕ} (hp : p.Prime) :     (d * p).divisors.card ≤ d.divisors.card * 2 := by   rw [Nat.divisors_mul]   have h := Finset.card_mul_le (s := d.divisors) (t := p.divisors)   simpa [hp.divisors, hp.ne_one.symm] using h

-- Method: the reduction file itself already proves this hypothesis as `cofactor_classification`
-- (strip the factors of five; the cofactor is 3 mod 4 with at most three divisors, hence prime).

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R2.H2 :=
  OMA.R_Erdos647_erdos_647_variants_infinite_R2.cofactor_classification

