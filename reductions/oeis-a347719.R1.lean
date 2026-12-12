import OMAStatements.S_oeis_a347719

/-!
A short witness for the divisor peak suffices. In the exceptional case
p = 7 the known witness exceeds p^5. Below 8 * 7^4 the only 7-rough
integer with at least five prime factors is 7^5, which is not a peak.
The witness values for small thresholds come from desk note #807990.
-/

namespace OMA.R_oeis_a347719_R1

open OMA.S_oeis_a347719

/-- Finite witness certificates, including the exceptional threshold seven. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 19 → ∃ k : ℕ, 2 ≤ k ∧
    (∀ q : ℕ, q.Prime → q ∣ k → p ≤ q) ∧
    (k-1).divisors.card < k.divisors.card ∧ (k+1).divisors.card < k.divisors.card ∧
    (k < p^5 ∨ (p = 7 ∧ k < 19208))

/-- For larger primes we only need one short peak whenever any peak exists. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 19 < Nat.nth Nat.Prime (n-1) →
    (∃ k : ℕ, Good n k) → ∃ k : ℕ, Good n k ∧ k < (Nat.nth Nat.Prime (n-1))^5

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos387.erdos_387.R1.H2.R2.H2.lean#L524-L525 (via LTS Wiki)
lemma rough_lower {p m : ℕ} (hm : m ≠ 0) (rough : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) :
    p ^ ArithmeticFunction.cardFactors m ≤ m := by
  rw [ArithmeticFunction.cardFactors_apply]
  calc
    _ ≤ m.primeFactorsList.prod := List.pow_card_le_prod _ _ fun q mem =>
      rough q (Nat.prime_of_mem_primeFactorsList mem) (Nat.dvd_of_mem_primeFactorsList mem)
    _ = _ := Nat.prod_primeFactorsList hm

lemma seven_gap {l : List ℕ} (rough : ∀ q ∈ l, 7 ≤ q)
    (many : 5 ≤ l.length) (small : l.prod < 19208) : l.prod = 7^5 := by
  have five : l.length = 5 := by
    by_contra h
    have big : 7^6 ≤ l.prod :=
      (Nat.pow_le_pow_right (by decide : 0 < 7) (show 6 ≤ l.length by omega)).trans
        (List.pow_card_le_prod l 7 rough)
    omega
  have equal : ∀ q ∈ l, q = 7 := by
    intro q hq
    by_contra ne
    have q8 : 8 ≤ q := by have := rough q hq; omega
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hq
    have len : (s ++ t).length = 4 := by simp only [List.length_append, List.length_cons] at five ⊢; omega
    have rest : 7^4 ≤ (s ++ t).prod := by
      rw [← len]
      apply List.pow_card_le_prod
      intro r hr
      apply rough
      simp only [List.mem_append, List.mem_cons] at hr ⊢
      tauto
    have bound := Nat.mul_le_mul q8 rest
    rw [List.prod_append] at bound
    rw [List.prod_append, List.prod_cons, ← mul_assoc, mul_comm s.prod q, mul_assoc] at small
    omega
  rw [List.prod_eq_pow_card l 7 equal, five]

lemma seven_not_peak : ¬ (7^5-1 : ℕ).divisors.card < (7^5 : ℕ).divisors.card := by
  have sub : ({1,2,3,6,2801,16806} : Finset ℕ) ⊆ (7^5-1 : ℕ).divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have lower := Finset.card_le_card sub
  have six : ({1,2,3,6,2801,16806} : Finset ℕ).card = 6 := by decide
  rw [six] at lower
  rw [Nat.divisors_prime_pow (by decide : Nat.Prime 7), Finset.card_map, Finset.card_range]
  exact Nat.not_lt_of_ge lower

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347719.main := by
  intro small large n hn
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  by_cases existsPeak : ∃ k : ℕ, Good n k
  · have witness : ∃ k : ℕ, Good n k ∧ (k < p^5 ∨ (p = 7 ∧ k < 19208)) := by
      by_cases hp19 : p ≤ 19
      · obtain ⟨k, k2, rough, left, right, bound⟩ := small p hp hp19
        exact ⟨k, ⟨k2, rough, left, right⟩, bound⟩
      · obtain ⟨k, good, bound⟩ := large n hn (lt_of_not_ge hp19) existsPeak
        exact ⟨k, good, Or.inl bound⟩
    obtain ⟨k, gk, bound⟩ := witness
    have good : Good n (a n) := Nat.sInf_mem (s := {k : ℕ | Good n k}) existsPeak
    have least : a n ≤ k := Nat.sInf_le (s := {k : ℕ | Good n k}) gk
    have nz : a n ≠ 0 := by have := good.1; omega
    by_contra! h
    rcases bound with short | ⟨p7, short⟩
    · have low : p^5 ≤ a n :=
        (Nat.pow_le_pow_right hp.pos (show 5 ≤ ArithmeticFunction.cardFactors (a n) by omega)).trans
          (rough_lower nz good.2.1)
      exact (not_lt_of_ge (low.trans least)) short
    · have rough : ∀ q ∈ (a n).primeFactorsList, 7 ≤ q := by
        intro q hq
        rw [← p7]
        exact good.2.1 q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
      rw [ArithmeticFunction.cardFactors_apply] at h
      have prod := Nat.prod_primeFactorsList nz
      have key := seven_gap rough h (by rw [prod]; omega)
      rw [prod] at key
      have left := good.2.2.1
      rw [key] at left
      exact seven_not_peak left
  · have empty : {k : ℕ | Good n k} = ∅ := by
      ext k
      simp only [Set.mem_setOf_eq, Set.notMem_empty, iff_false]
      exact fun hk => existsPeak ⟨k, hk⟩
    simp [a, empty]

end OMA.R_oeis_a347719_R1
