import OMAReductions.R_oeis_a247893_R1
import Mathlib.Tactic.FinCases
import Mathlib.NumberTheory.PrimeCounting

namespace A247893

/-- Prime, rank, and square root for each input `i+1`. -/
private def witness (i : Fin 16) : ℕ × ℕ × ℕ :=
  (#[⟨2, 1, 1⟩, ⟨2, 1, 0⟩, ⟨37, 12, 1⟩, ⟨149, 35, 3⟩,
     ⟨379, 75, 2⟩, ⟨1087, 181, 1⟩, ⟨3511, 490, 9⟩, ⟨8513, 1061, 5⟩,
     ⟨24379, 2707, 4⟩, ⟨64591, 6459, 1⟩, ⟨175277, 15932, 5⟩,
     ⟨481549, 40127, 5⟩, ⟨1304707, 100362, 1⟩, ⟨3523963, 251711, 3⟩,
     ⟨9558541, 637236, 1⟩, ⟨25874921, 1617181, 5⟩] : Array (ℕ × ℕ × ℕ))[i.val]'(by simp)

theorem nthPrime_of_primeCounting {p k : ℕ} (hp : p.Prime)
    (hk : Nat.primeCounting p = k) : OMA.S_oeis_a247893.nthPrime k = p := by
  have hc : Nat.count Nat.Prime p + 1 = k := by
    simpa [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp] using hk
  unfold OMA.S_oeis_a247893.nthPrime
  rw [show k - 1 = Nat.count Nat.Prime p by omega]
  exact Nat.nth_count hp

/-- A balanced trial-division check on the interval of length `2^depth`. -/
private def noProperDivisor (p lo : ℕ) : ℕ → Bool
  | 0 => decide (p ≤ lo ∨ p % lo ≠ 0)
  | depth + 1 => noProperDivisor p lo depth &&
      noProperDivisor p (lo + 2 ^ depth) depth

private theorem noProperDivisor_sound {p q : ℕ} (depth : ℕ) {lo : ℕ}
    (h : noProperDivisor p lo depth = true) (hlo : lo ≤ q)
    (hhi : q < lo + 2 ^ depth) : p ≤ q ∨ p % q ≠ 0 := by
  induction depth generalizing lo with
  | zero =>
    have hq : q = lo := by simp at hhi; omega
    subst q
    exact of_decide_eq_true h
  | succ depth ih =>
    have hs := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at hhi
    by_cases hq : q < lo + 2 ^ depth
    · exact ih hs.1 hlo hq
    · exact ih hs.2 (by omega) (by omega)

private theorem prime_of_trial {p depth : ℕ} (h2 : 2 ≤ p)
    (hs : p < (2 + 2 ^ depth) ^ 2) (hf : noProperDivisor p 2 depth = true) :
    p.Prime := by
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hlt : p.minFac < 2 + 2 ^ depth := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hf' := noProperDivisor_sound depth hf (Nat.minFac_prime (by omega)).two_le hlt
  exact hf'.elim
    (fun h => (not_le_of_gt ((Nat.not_prime_iff_minFac_lt h2).mp hn)) h)
    (fun h => h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)))

private def depth (p : ℕ) := p.sqrt.log2 + 1

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
private theorem witness_check : ∀ i : Fin 16,
    let p := (witness i).1
    2 ≤ p ∧ p < (2 + 2 ^ depth p) ^ 2 ∧ noProperDivisor p 2 (depth p) = true ∧
      1 ≤ (witness i).2.1 ∧ p = (witness i).2.1 * (i.val + 1) + (witness i).2.2 ^ 2 :=
  by decide +kernel

private theorem witness_arithmetic (i : Fin 16) :
    (witness i).1.Prime ∧ 1 ≤ (witness i).2.1 ∧
      (witness i).1 = (witness i).2.1 * (i.val + 1) + (witness i).2.2 ^ 2 := by
  obtain ⟨hl, hs, hf, hr, he⟩ := witness_check i
  exact ⟨prime_of_trial hl hs hf, hr, he⟩

/-- A rank certificate for each prime witness suffices for the official finite leaf. -/
theorem finite_leaf
    (ranks : ∀ i : Fin 16, Nat.primeCounting (witness i).1 = (witness i).2.1) :
    OMA.R_oeis_a247893_R1.H1 := by
  intro n hn hmax
  let i : Fin 16 := ⟨n - 1, by omega⟩
  have he : i.val + 1 = n := by dsimp [i]; omega
  obtain ⟨hprime, hpos, harith⟩ := witness_arithmetic i
  exact ⟨(witness i).2.1, (witness i).2.2, hpos,
    (nthPrime_of_primeCounting hprime (ranks i)).trans (he ▸ harith)⟩

end A247893

namespace OMA.R_oeis_a247893_R1_H1_R1

/-- Prime ranks needed for the first fifteen inputs. -/
def H1 : Prop :=
  Nat.primeCounting 2 = 1 ∧
  Nat.primeCounting 37 = 12 ∧
  Nat.primeCounting 149 = 35 ∧
  Nat.primeCounting 379 = 75 ∧
  Nat.primeCounting 1087 = 181 ∧
  Nat.primeCounting 3511 = 490 ∧
  Nat.primeCounting 8513 = 1061 ∧
  Nat.primeCounting 24379 = 2707 ∧
  Nat.primeCounting 64591 = 6459 ∧
  Nat.primeCounting 175277 = 15932 ∧
  Nat.primeCounting 481549 = 40127 ∧
  Nat.primeCounting 1304707 = 100362 ∧
  Nat.primeCounting 3523963 = 251711 ∧
  Nat.primeCounting 9558541 = 637236

/-- The remaining rank, for the input sixteen. -/
def H2 : Prop := Nat.primeCounting 25874921 = 1617181

theorem main : H1 → H2 → OMA.R_oeis_a247893_R1.H1 := by
  intro small last
  rcases small with ⟨rank_2, rank_37, rank_149, rank_379, rank_1087, rank_3511, rank_8513, rank_24379, rank_64591, rank_175277, rank_481549, rank_1304707, rank_3523963, rank_9558541⟩
  apply A247893.finite_leaf
  intro i
  fin_cases i
  · exact rank_2
  · exact rank_2
  · exact rank_37
  · exact rank_149
  · exact rank_379
  · exact rank_1087
  · exact rank_3511
  · exact rank_8513
  · exact rank_24379
  · exact rank_64591
  · exact rank_175277
  · exact rank_481549
  · exact rank_1304707
  · exact rank_3523963
  · exact rank_9558541
  · exact last

end OMA.R_oeis_a247893_R1_H1_R1
