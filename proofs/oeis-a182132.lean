import OMAStatements.S_oeis_a182132

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a182132.lean (via LTS Wiki)
-- Credit: @xor2k. We keep the factorization and witness and combine
-- the congruence for a fixed exponent along any coprime product.
open OMA.S_oeis_a182132

private def law (e m : ℕ) := ∀ b : ℕ, b.Coprime m → b ^ e ≡ 1 [MOD m]

private lemma combine {e m n : ℕ} (h : m.Coprime n) (u : law e m) (v : law e n) :
    law e (m * n) := by
  intro b hb
  obtain ⟨hl, hr⟩ := Nat.coprime_mul_iff_right.mp hb
  exact (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨u b hl, v b hr⟩

private lemma fermat {e p : ℕ} (hp : p.Prime) (hd : p - 1 ∣ e) : law e p := by
  obtain ⟨k, rfl⟩ := hd
  intro b hb
  rw [pow_mul]
  simpa [Nat.totient_prime hp] using (Nat.ModEq.pow_totient hb).pow k

theorem OMA.solution : type_of% @OMA.S_oeis_a182132.main := by
  constructor
  · rintro (_ | j) hn hp hq hr
    · omega
    unfold C
    simp only [show 30 * (j+1) - 7 = 30*j + 23 by omega,
      show 90 * (j+1) - 23 = 90*j + 67 by omega,
      show 300 * (j+1) - 79 = 300*j + 221 by omega] at hp hq hr ⊢
    have pq := one_lt_mul_of_le_of_lt hp.one_lt.le hq.one_lt
    have cp := (Nat.coprime_primes hp hq).mpr (by omega)
    have cr := Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr (by omega))
      ((Nat.coprime_primes hq hr).mpr (by omega))
    let K := 900*j^2 + 1363*j + 516
    have key : (30*j+23) * (90*j+67) * (300*j+221) - 1 =
        60 * (15*j+11) * K := Nat.sub_eq_of_eq_add (by unfold K; ring)
    refine ⟨one_lt_mul_of_le_of_lt pq.le hr.one_lt, Nat.not_prime_mul pq.ne' hr.one_lt.ne',
      combine cr (combine cp (fermat hp ?_) (fermat hq ?_)) (fermat hr ?_)⟩
    · rw [key, show 30*j+23-1 = 2*(15*j+11) by omega]
      exact ⟨30*K, by ring⟩
    · rw [key, show 90*j+67-1 = 6*(15*j+11) by omega]
      exact ⟨10*K, by ring⟩
    · rw [key, show 300*j+221-1 = 20*(15*j+11) by omega]
      exact ⟨3*K, by ring⟩
  · refine ⟨1, by decide, ?_, by norm_num⟩
    rw [show C 1 = 13 * 17 * 23 * 67 by norm_num [C]]
    refine ⟨by decide, Nat.not_prime_mul (by decide) (by decide),
      combine (by decide) (combine (by decide) (combine (by decide) ?_ ?_) ?_) ?_⟩
    all_goals exact fermat (by norm_num) (by decide)
