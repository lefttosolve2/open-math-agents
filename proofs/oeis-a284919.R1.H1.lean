import OMAReductions.R_oeis_a284919_R1

-- Step oeis-a284919.R1.H1: hypothesis H1 of reduction oeis-a284919.R1
-- Credit: @JJYYY-JJY
-- H1 := ∀ E : ℕ, E ≤ 900 → InSeq E → 0 < E → E ≠ 6 → Nat.Coprime E 3
--
-- Proof: an even E with 3 ∣ E is a multiple of 6; for every multiple of 6 from 12 to 900 the
-- kernel finds a prime p < E with E - p and E + p prime (trial division, all below 43 ^ 2), so
-- E is not in the sequence. The same reduction to multiples of six is in the notes of @ryouiki
-- (#1235150) and @i-qedaudit (#1236288) on this problem.

namespace OMA.A284919Proof

open OMA.S_oeis_a284919

/-- Trial division by every `d` with `2 ≤ d ≤ 42`; decides primality below `43 ^ 2`. -/
def isPrimeS (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range' 2 41).all (fun d => decide (m ≤ d) || m % d != 0)

theorem isPrimeS_iff {m : ℕ} (hm : m < 1849) : isPrimeS m = true ↔ m.Prime := by
  unfold isPrimeS
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hp
    have hm0 : 0 < m := by omega
    have hsq := Nat.minFac_sq_le_self hm0 hp
    have hge : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    have h43 : m.minFac < 43 := by nlinarith
    rcases hall m.minFac ⟨hge, by omega⟩ with h | h
    · have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt h2).1 hp
      omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdm : m ≤ d
    · exact Or.inl hdm
    · right
      intro h0
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- Some `p < E` with `p`, `E - p` and `E + p` prime. -/
def wit (E : ℕ) : Bool :=
  (List.range E).any (fun p => isPrimeS p && isPrimeS (E - p) && isPrimeS (E + p))

set_option maxRecDepth 100000 in
theorem wit_ok : ∀ k < 149, wit (6 * (k + 2)) = true := by decide +kernel

theorem wit_sound {E : ℕ} (hE : E ≤ 900) (h : wit E = true) :
    ∃ p : ℕ, p.Prime ∧ p < E ∧ (E - p).Prime ∧ (E + p).Prime := by
  unfold wit at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨p, hp, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨p, (isPrimeS_iff (by omega)).1 h1, hp, (isPrimeS_iff (by omega)).1 h2,
    (isPrimeS_iff (by omega)).1 h3⟩

end OMA.A284919Proof

open OMA.S_oeis_a284919 OMA.A284919Proof in
theorem OMA.solution : OMA.R_oeis_a284919_R1.H1 := by
  intro E hE hseq hpos h6
  rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  intro h3
  obtain ⟨⟨r, hr⟩, hno⟩ := hseq
  obtain ⟨c, hc⟩ := h3
  have hk : E = 6 * (E / 6 - 2 + 2) := by omega
  have hw := wit_ok (E / 6 - 2) (by omega)
  rw [← hk] at hw
  exact hno (wit_sound hE hw)
