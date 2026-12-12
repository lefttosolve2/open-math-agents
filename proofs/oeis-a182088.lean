import OMAStatements.S_oeis_a182088

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a182088.lean (via LTS Wiki)
-- Credit: @agchua. We keep the factorization and witness and combine
-- the congruence for a fixed exponent along any coprime product.
open OMA.S_oeis_a182088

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

theorem OMA.solution : type_of% @OMA.S_oeis_a182088.main := by
  constructor
  · rintro (_ | j) hn hall
    · omega
    obtain ⟨hp, hq, hr, hs⟩ := hall
    unfold C
    simp only [show 30 * (j+1) - 29 = 30*j + 1 by omega,
      show 60 * (j+1) - 59 = 60*j + 1 by omega,
      show 90 * (j+1) - 89 = 90*j + 1 by omega,
      show 180 * (j+1) - 179 = 180*j + 1 by omega] at hp hq hr hs ⊢
    have := hp.one_lt
    have pq := one_lt_mul_of_le_of_lt hp.one_lt.le hq.one_lt
    have pqr := one_lt_mul_of_le_of_lt pq.le hr.one_lt
    have cp := (Nat.coprime_primes hp hq).mpr (by omega)
    have cr := Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr (by omega))
      ((Nat.coprime_primes hq hr).mpr (by omega))
    have cs := Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((Nat.coprime_primes hp hs).mpr (by omega)) ((Nat.coprime_primes hq hs).mpr (by omega)))
      ((Nat.coprime_primes hr hs).mpr (by omega))
    let K := 6*(30*j)^3 + 12*(30*j)^2 + 235*j + 2
    have key : (30*j+1) * (60*j+1) * (90*j+1) * (180*j+1) - 1 =
        180*j*K := Nat.sub_eq_of_eq_add (by unfold K; ring)
    refine ⟨one_lt_mul_of_le_of_lt pqr.le hs.one_lt, Nat.not_prime_mul pqr.ne' hs.one_lt.ne',
      combine cs (combine cr (combine cp (fermat hp ?_) (fermat hq ?_)) (fermat hr ?_))
        (fermat hs ?_)⟩
    all_goals rw [key, Nat.add_sub_cancel]
    exacts [⟨6*K, by ring⟩, ⟨3*K, by ring⟩, ⟨2*K, by ring⟩, ⟨K, rfl⟩]
  · refine ⟨2, by decide, ?_, by norm_num [AllPrime]⟩
    -- Keep the original factor order, splitting only 91 = 7 * 13.
    change IsCarmichael (31 * 61 * (7 * 13) * 181)
    refine ⟨by decide, Nat.not_prime_mul (by decide) (by decide),
      combine (by decide) (combine (by decide) (combine (by decide) ?_ ?_)
        (combine (by decide) ?_ ?_)) ?_⟩
    all_goals exact fermat (by norm_num) (by decide)
