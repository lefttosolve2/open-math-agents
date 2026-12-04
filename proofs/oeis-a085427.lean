import OMAStatements.S_oeis_a085427

-- T. D. Noe's counterexample n = 624. The modular exponentiation and its
-- correctness proof are adapted from the first project proof by JamesSlash.
-- Each multiplier is tested directly; no table of divisors is needed.
namespace A085427

/-- b^e mod m by repeated squaring, with fuel f (enough when e < 2^f). -/
def pmf (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then (pmf m b f (e / 2) * pmf m b f (e / 2) % m) * b % m
    else pmf m b f (e / 2) * pmf m b f (e / 2) % m

lemma pmf_spec (m b : ℕ) : ∀ f e, e < 2 ^ f → pmf m b f e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst he; simp [pmf]
  | succ f ih =>
    intro e he
    rw [pow_succ] at he
    have h2 : e / 2 < 2 ^ f := by omega
    simp only [pmf]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ h2]
      conv_rhs => rw [show e = e / 2 + e / 2 + 1 by omega, pow_succ, pow_add]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
    · rw [ih _ h2]
      conv_rhs => rw [show e = e / 2 + e / 2 by omega, pow_add]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

lemma fermat3 (v : ℕ) (hv : v.Prime) (h3 : v % 3 ≠ 0) : 3 ^ (v - 1) % v = 1 := by
  have hc : Nat.Coprime 3 v := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2
    (fun h => h3 (Nat.mod_eq_zero_of_dvd h))
  have := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hv] at this
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hv.one_lt]

def sieve : Nat := 614889782588491410

def passes (k : Nat) : Bool :=
  let v := k * 2 ^ 624 - 1
  let d := v.gcd sieve
  (decide (1 < d) && decide (d < v)) ||
    ((v % 3 != 0) && decide (v - 1 < 2 ^ 640) && (pmf v 3 640 (v - 1) != 1))

lemma fails_prime {k : Nat} (h : passes k = true) : ¬ (k * 2 ^ 624 - 1).Prime := by
  let v := k * 2 ^ 624 - 1
  change ¬ v.Prime
  change ((decide (1 < v.gcd sieve) && decide (v.gcd sieve < v)) ||
    ((v % 3 != 0) && decide (v - 1 < 2 ^ 640) && (pmf v 3 640 (v - 1) != 1))) = true at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hlo, hhi⟩ | ⟨⟨h3, hexp⟩, hpow⟩
  · exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left _ _) hlo hhi
  · intro hp
    exact hpow ((pmf_spec _ _ _ _ hexp).trans (fermat3 _ hp h3))

/-- Thirty blocks of 64 cover every admissible positive multiplier. -/
def block (b : Nat) : Bool :=
  (List.range 64).all fun j => passes (64 * b + j + 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma blocks (b : Fin 30) : block b.val = true := by
  fin_cases b <;> decide +kernel

end A085427

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085427.main) := by
  intro h
  obtain ⟨k, hk, hbound, hp⟩ := h 624 (by decide)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hb := A085427.blocks ⟨i / 64, by omega⟩
  have hj := List.all_eq_true.mp hb (i % 64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  exact A085427.fails_prime (by simpa [Nat.div_add_mod] using hj) hp
