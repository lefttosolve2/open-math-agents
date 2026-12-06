import OMAStatements.S_mo_364413
import Mathlib

/-!
# Proof of MO 364413: Multiplicative orders modulo primorials

Certifies primality and next-prime gaps via verified `fastPrime`, computes exact `primorial q`
for the 9 listed primes `q ≤ 23`, and checks `r ^ k % m` iteratively for `1 ≤ k ≤ k₀` to prove
`IsLeast {k | 0 < k ∧ r ^ k ≡ 1 [MOD primorial q]} k₀`.
-/

private def fastPrimeAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, n =>
    if d * d > n then true
    else if d ∣ n then false
    else fastPrimeAux fuel (d + 1) n

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false else fastPrimeAux (n + 1) 2 n

private lemma fastPrimeAux_eq_prime {fuel d n : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hno : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) (hfuel : n + 1 ≤ fuel + d) :
    fastPrimeAux fuel d n = true ↔ n.Prime := by
  induction fuel generalizing d with
  | zero =>
    simp only [fastPrimeAux, true_iff]
    rw [Nat.prime_def_lt']
    exact ⟨hn, fun k hk2 hklt => hno k hk2 (by omega)⟩
  | succ fuel ih =>
    simp only [fastPrimeAux]
    split_ifs with h1 h2
    · constructor
      · intro _
        rw [Nat.prime_def_lt']
        refine ⟨hn, fun k hk2 hklt => ?_⟩
        by_cases hkd : k < d
        · exact hno k hk2 hkd
        · intro hdvd
          obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by
            by_contra hqlt
            have hq1 : q = 0 ∨ q = 1 := by omega
            rcases hq1 with rfl | rfl <;> omega
          have hqlt : q < d := by nlinarith
          exact hno q hq2 hqlt ⟨k, by linarith⟩
      · intro _; rfl
    · constructor
      · intro h; simp at h
      · intro hp
        exfalso
        have hdt : d = 1 ∨ d = n := hp.eq_one_or_self_of_dvd d h2
        rcases hdt with rfl | rfl
        · omega
        · nlinarith
    · refine ih (by omega) (fun k hk2 hklt => ?_) (by omega)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hklt) with hlt | rfl
      · exact hno k hk2 hlt
      · exact h2

private lemma fastPrime_eq_decide {n : ℕ} : fastPrime n = decide n.Prime := by
  simp only [fastPrime]
  split_ifs with hn
  · have : ¬ n.Prime := fun hp => by have := hp.two_le; omega
    simp [this]
  · refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_iff]
    exact fastPrimeAux_eq_prime (by omega) (by omega) (fun _ _ _ => by omega) (by omega)

private lemma fastPrime_sound {n : ℕ} (h : fastPrime n = true) : n.Prime := by
  rw [fastPrime_eq_decide, decide_eq_true_iff] at h
  exact h

private def fastPrimorial (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter fastPrime).prod

private lemma fastPrimorial_eq (n : ℕ) : fastPrimorial n = primorial n := by
  have hnd : ((List.range (n + 1)).filter fastPrime).Nodup :=
    List.nodup_range.filter _
  have hmap : ((List.range (n + 1)).filter fastPrime).prod =
      (((List.range (n + 1)).filter fastPrime).map id).prod := by simp
  rw [fastPrimorial, hmap, ← List.prod_toFinset _ hnd]
  simp only [primorial]
  congr 1
  ext p
  simp [List.mem_toFinset, List.mem_range, Finset.mem_filter,
    Finset.mem_range, fastPrime_eq_decide]

private def checkOrdAux (r m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, cur => cur == 1
  | rem + 1, k, cur =>
    if cur == 1 then false
    else checkOrdAux r m rem (k + 1) ((cur * r) % m)

private lemma checkOrdAux_sound (r m : ℕ) (hm : 1 < m) :
    ∀ rem k cur : ℕ, cur = r ^ k % m →
      checkOrdAux r m rem k cur = true →
      (r ^ (k + rem) % m = 1 ∧ ∀ j, k ≤ j → j < k + rem → r ^ j % m ≠ 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k cur hcur hchk
    simp only [checkOrdAux, beq_iff_eq] at hchk
    refine ⟨?_, fun j hj1 hj2 => by omega⟩
    simpa [← hcur] using hchk
  | succ rem ih =>
    intro k cur hcur hchk
    simp only [checkOrdAux] at hchk
    by_cases h1 : (cur == 1) = true
    · simp [h1] at hchk
    · simp only [h1] at hchk
      have hnext : (cur * r) % m = r ^ (k + 1) % m := by
        rw [hcur, Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_refl m), ← Nat.mul_mod, pow_succ]
      obtain ⟨hend, hlt⟩ := ih (k + 1) ((cur * r) % m) hnext hchk
      refine ⟨by simpa [show k + (rem + 1) = (k + 1) + rem by omega] using hend, fun j hj1 hj2 => ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hjlt
      · rw [← hcur]
        exact fun h => h1 (beq_iff_eq.mpr h)
      · exact hlt j hjlt (by omega)

private def primVal : ℕ → ℕ
  | 2 => 2
  | 3 => 6
  | 5 => 30
  | 7 => 210
  | 11 => 2310
  | 13 => 30030
  | 17 => 510510
  | 19 => 9699690
  | 23 => 223092870
  | _ => 1

private lemma checkPrimVals :
    ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ).all (fun q => fastPrimorial q == primVal q) = true := by
  decide +kernel

private lemma checkOrd_isLeast (q r k0 m : ℕ) (hm : 1 < m) (hprim : primorial q = m)
    (hk0 : 0 < k0) (hchk : checkOrdAux r m (k0 - 1) 1 (r % m) = true) :
    IsLeast {k : ℕ | 0 < k ∧ r ^ k ≡ 1 [MOD primorial q]} k0 := by
  rw [hprim]
  have hmod : r % m = r ^ 1 % m := by simp
  obtain ⟨hend, hlt⟩ := checkOrdAux_sound r m hm (k0 - 1) 1 (r % m) hmod hchk
  have heq1 : 1 + (k0 - 1) = k0 := by omega
  rw [heq1] at hend hlt
  refine ⟨⟨hk0, ?_⟩, fun j ⟨hj0, hjmod⟩ => ?_⟩
  · change r ^ k0 % m = 1 % m
    rw [hend, Nat.mod_eq_of_lt hm]
  · by_contra hjlt
    push Not at hjlt
    have hj1 : r ^ j % m = 1 := by
      change r ^ j % m = 1 % m at hjmod
      rwa [Nat.mod_eq_of_lt hm] at hjmod
    exact hlt j hj0 hjlt hj1

theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  have hpv : ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), primorial q = primVal q := by
    intro q hq
    rw [← fastPrimorial_eq]
    exact beq_iff_eq.mp (List.all_eq_true.mp checkPrimVals q hq)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨fastPrime_sound (by decide +kernel), fastPrime_sound (by decide +kernel), ?_, ?_⟩
    · intro p hp1 hp2
      dsimp at hp1 hp2
      have hp : fastPrime p = false := by interval_cases p <;> decide +kernel
      rw [fastPrime_eq_decide, decide_eq_false_iff_not] at hp
      exact hp
    · exact checkOrd_isLeast _ _ _ (primVal _) (by decide +kernel) (hpv _ (by simp))
        (by decide +kernel) (by decide +kernel)
