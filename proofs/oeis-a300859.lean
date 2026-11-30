import OMAStatements.S_oeis_a300859

-- Problem: A300859: Where records occur in A045763.
-- Upstream: formal-conjectures statements/oeis-a300859.lean:0 (declaration OMA.S_oeis_a300859.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Idea. For k = p^e (e ≥ 1) we have φ(k) = p^(e-1)(p-1) and τ(k) = e+1, so f(k) = p^(e-1) - e.
Some smaller j has f(j) ≥ f(k), so k is not a strict record:
* e = 1, or p = 2 with e ≤ 3: f(k) ≤ 1 = f(0), take j = 0;
* p odd, e = c+2: j = 2 p^(c+1), with f(j) - f(k) = p^c - c - 1 ≥ 0;
* p = 2, e = 4: f(15) = f(16) = 4;
* p = 2, e = c+5: j = 15 * 2^(c+1), with φ(j) = 8 * 2^c and τ(j) = 4 (c+2).
-/

namespace OMA.P_oeis_a300859

open OMA.S_oeis_a300859

theorem card_divisors_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem succ_le_pow {p : ℕ} (hp : 2 ≤ p) : ∀ c : ℕ, c + 1 ≤ p ^ c
  | 0 => by simp
  | c + 1 => by
    have ih := succ_le_pow hp c
    rw [pow_succ]
    nlinarith

theorem f_zero : f 0 = 1 := by
  simp [f]

theorem f_fifteen : f 15 = 4 := by
  decide

theorem f_sixteen : f 16 = 4 := by
  decide

/-- A strict record at `k > 0` has `f k ≥ 2`, because `f 0 = 1`. -/
theorem two_le_of_rec {k : ℕ} (hk : 0 < k) (h : rec_ k) : 2 ≤ f k := by
  have := h 0 hk
  rw [f_zero] at this
  omega

theorem f_eq (n : ℕ) : f n = 1 + n - n.totient - n.divisors.card := rfl

theorem main_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ rec_ (p ^ (c + 2)) := by
  intro hrec
  have h2 : 2 ≤ p := hp.two_le
  have h3 : 3 ≤ p := by omega
  have hcop : Nat.Coprime 2 (p ^ (c + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  have hφj : (2 * p ^ (c + 1)).totient = p ^ c * (p - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp, Nat.totient_two, one_mul]
  have hτj : (2 * p ^ (c + 1)).divisors.card = 2 * (c + 2) := by
    have h2d : (Nat.divisors 2).card = 2 := by decide
    rw [Nat.Coprime.card_divisors_mul hcop, card_divisors_pp hp, h2d]
  have hφk : (p ^ (c + 2)).totient = p ^ (c + 1) * (p - 1) := Nat.totient_prime_pow_succ hp _
  have hτk : (p ^ (c + 2)).divisors.card = c + 3 := card_divisors_pp hp _
  have hQ : c + 1 ≤ p ^ c := succ_le_pow h2 c
  have e1 : p ^ c * (p - 1) + p ^ c = p ^ (c + 1) := by
    rw [pow_succ, ← Nat.mul_succ]
    congr 1
    omega
  have e2 : p ^ (c + 1) * (p - 1) + p ^ (c + 1) = p ^ (c + 2) := by
    rw [pow_succ p (c + 1), ← Nat.mul_succ]
    congr 1
    omega
  have e3 : 3 * p ^ (c + 1) ≤ p ^ (c + 2) := by
    rw [pow_succ p (c + 1)]
    nlinarith
  have hpos : 0 < p ^ (c + 1) := pow_pos (by omega) _
  have hlt : 2 * p ^ (c + 1) < p ^ (c + 2) := by omega
  have hj := hrec _ hlt
  rw [f_eq, f_eq, hφj, hτj, hφk, hτk] at hj
  generalize p ^ c * (p - 1) = X at *
  generalize p ^ (c + 1) * (p - 1) = Y at *
  generalize p ^ c = Q at *
  generalize p ^ (c + 1) = P at *
  generalize p ^ (c + 2) = R at *
  omega

theorem main_two {c : ℕ} : ¬ rec_ (2 ^ (c + 5)) := by
  intro hrec
  have hcop : Nat.Coprime 15 (2 ^ (c + 1)) := Nat.Coprime.pow_right _ (by decide)
  have h15φ : (15 : ℕ).totient = 8 := by decide
  have h15τ : (15 : ℕ).divisors.card = 4 := by decide
  have hφj : (15 * 2 ^ (c + 1)).totient = 8 * 2 ^ c := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two, h15φ]
    simp
  have hτj : (15 * 2 ^ (c + 1)).divisors.card = 4 * (c + 2) := by
    rw [Nat.Coprime.card_divisors_mul hcop, card_divisors_pp Nat.prime_two, h15τ]
  have hφk : (2 ^ (c + 5)).totient = 16 * 2 ^ c := by
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    rw [show c + 4 = c + 4 from rfl, pow_add]
    norm_num
    ring
  have hτk : (2 ^ (c + 5)).divisors.card = c + 6 := card_divisors_pp Nat.prime_two _
  have hB : c + 1 ≤ 2 ^ c := succ_le_pow (le_refl 2) c
  have ej : 15 * 2 ^ (c + 1) = 30 * 2 ^ c := by ring
  have ek : 2 ^ (c + 5) = 32 * 2 ^ c := by ring
  have hlt : 15 * 2 ^ (c + 1) < 2 ^ (c + 5) := by
    rw [ej, ek]
    have : 0 < 2 ^ c := pow_pos (by norm_num) _
    omega
  have hj := hrec _ hlt
  rw [f_eq, f_eq, hφj, hτj, hφk, hτk, ej, ek] at hj
  generalize 2 ^ c = B at *
  omega

end OMA.P_oeis_a300859

open OMA.S_oeis_a300859 OMA.P_oeis_a300859 in
theorem OMA.solution : type_of% @OMA.S_oeis_a300859.main := by
  intro k ⟨p, e, hp, he, hk⟩ hrec
  subst hk
  have h2 : 2 ≤ p := hp.two_le
  have hkpos : 0 < p ^ e := pow_pos (by omega) _
  have hrec2 := two_le_of_rec hkpos hrec
  obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
  -- f (p^(a+1)) = 1 + p^(a+1) - p^a (p-1) - (a+2)
  have hφ : (p ^ (a + 1)).totient = p ^ a * (p - 1) := Nat.totient_prime_pow_succ hp a
  have hτ : (p ^ (a + 1)).divisors.card = a + 2 := card_divisors_pp hp _
  have hf : f (p ^ (a + 1)) = 1 + p ^ (a + 1) - p ^ a * (p - 1) - (a + 2) := by
    rw [f_eq, hφ, hτ]
  have e1 : p ^ a * (p - 1) + p ^ a = p ^ (a + 1) := by
    rw [pow_succ, ← Nat.mul_succ]
    congr 1
    omega
  rcases a with _ | a
  · -- e = 1: f p = 0
    rw [hf] at hrec2
    simp at e1 hrec2
    omega
  · by_cases hp2 : p = 2
    · subst hp2
      rcases a with _ | _ | _ | c
      · -- k = 4: f 4 = 0
        rw [hf] at hrec2
        norm_num at hrec2
      · -- k = 8: f 8 = 1
        rw [hf] at hrec2
        norm_num at hrec2
      · -- k = 16
        have h := hrec 15 (by norm_num)
        norm_num [f_fifteen, f_sixteen] at h
      · exact main_two hrec
    · exact main_odd hp hp2 hrec
