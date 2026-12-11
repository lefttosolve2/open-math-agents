import FormalConjectures.ErdosProblems.«10»
import Mathlib

/-! A finite two-power certificate and the reduction to the remaining odd inputs. -/

namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R3

-- Credit: @bigdegenenergy.

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Check the empty list and the singleton exponent lists, plus two extra
candidates: `[1, 4]` covers 905 and `[1, 2]` covers 959. -/
private theorem bounded_certificate :
    (List.range 499).all (fun i =>
      ([] :: ((List.range 10).map (fun e => [e]) ++ [[1, 4], [1, 2]])).any
        (fun es => decide (Nat.Prime ((2 * i + 3) - (es.map (fun e => 2 ^ e)).sum)))) = true := by
  decide

/-- The bounded odd range admits the stronger bound of two powers of two. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → n ≤ 999 → n ∈ Erdos10.sumPrimeAndTwoPows 2

/-- The remaining odd inputs, with the conjectured allowance of three powers. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1001 ≤ n → n ∈ Erdos10.sumPrimeAndTwoPows 3

/-- The certificate supplies exponents whose subtraction leaves a prime.
Primality rules out truncated subtraction, so the witnesses add back to `n`. -/
theorem bounded_odd : H1 := by
  intro n hodd hlo hhi
  obtain ⟨j, hj⟩ := hodd
  let i := j - 1
  have hi : i ∈ List.range 499 := List.mem_range.mpr (by dsimp [i]; omega)
  have hn : n = 2 * i + 3 := by dsimp [i]; omega
  obtain ⟨es, hes, htest⟩ := List.any_eq_true.mp (List.all_eq_true.mp bounded_certificate i hi)
  have hcard : es.length ≤ 2 := by
    rcases List.mem_cons.mp hes with he | he
    · subst es
      simp
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp he
        simp
      · simp at he
        rcases he with rfl | rfl <;> decide
  rw [← hn] at htest
  have hp : Nat.Prime (n - (es.map (fun e => 2 ^ e)).sum) := of_decide_eq_true htest
  have hle := hp.two_le
  have hsum : n - (es.map (fun e => 2 ^ e)).sum + (es.map (fun e => 2 ^ e)).sum = n := by
    omega
  exact ⟨_, (es : Multiset ℕ), hp, by simpa using hcard, by simpa using hsum⟩

theorem main : H1 → H2 → type_of% @Erdos10.erdos_10.variants.granville_soundararajan_odd := by
  intro hsmall hlarge
  have odd_cover : {n : ℕ | Odd n ∧ 1 < n} ⊆ Erdos10.sumPrimeAndTwoPows 3 := by
    intro n hn
    change Odd n ∧ 1 < n at hn
    rcases le_or_gt n 999 with hlo | hhi
    · have hodd := Nat.odd_iff.mp hn.1
      obtain ⟨p, es, hp, hes, heq⟩ := hsmall n hn.1 (by omega) hlo
      exact ⟨p, es, hp, by omega, heq⟩
    · have hodd := Nat.odd_iff.mp hn.1
      exact hlarge n hn.1 (by omega)
  refine ⟨odd_cover, ?_⟩
  intro n hn
  change Even n ∧ n ≠ 0 at hn
  by_cases htwo : n = 2
  · subst n
    exact ⟨2, 0, Nat.prime_two, by simp, by simp⟩
  · have heven := Nat.even_iff.mp hn.1
    have hpred : n - 1 ∈ {m : ℕ | Odd m ∧ 1 < m} := by
      change Odd (n - 1) ∧ 1 < n - 1
      exact ⟨Nat.odd_iff.mpr (by omega), by omega⟩
    obtain ⟨p, es, hp, hes, heq⟩ := odd_cover hpred
    refine ⟨p, 0 ::ₘ es, hp, ?_, ?_⟩
    · simp only [Multiset.card_cons]
      omega
    · calc
        p + ((0 ::ₘ es).map (fun e => 2 ^ e)).sum =
            (p + (es.map (fun e => 2 ^ e)).sum) + 1 := by
              simp [Nat.add_left_comm, Nat.add_comm]
        _ = n := by omega

end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R3
