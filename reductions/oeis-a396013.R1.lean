import OMAStatements.S_oeis_a396013
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Common

/-!
For the shared-factor square spiral, coverage is equivalent to recurrence
of neighborhoods with a common prime divisor. The observation that a
prime label requires such a neighborhood is from desk note #1467215.
Using all powers of that prime gives recurrence arbitrarily far out.
-/

namespace OMA.R_oeis_a396013_R1

open OMA.S_oeis_a396013

/-- The infinite greedy process is well defined. -/
def H1 : Prop :=
  ∃! a : ℕ → ℕ, a 0 = 2 ∧
    ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)

/-- For each prime, arbitrarily late cells have all earlier neighbors
divisible by that prime. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n > N,
      ∀ j < n, Adjacent (position j) (position n) → p ∣ a j

lemma greedy_injective (a : ℕ → ℕ)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((greedy j (Nat.zero_le i |>.trans_lt hij)).1.2.1 i hij h)
  · exact hij
  · exact False.elim ((greedy i (Nat.zero_le j |>.trans_lt hij)).1.2.1 j hij h.symm)

/-- Only finitely many distinct positive labels can be at most a fixed bound. -/
lemma eventually_above (a : ℕ → ℕ) (inj : Function.Injective a)
    (pos : ∀ n : ℕ, 0 < n → 0 < a n) (v : ℕ) : ∃ N : ℕ, ∀ n > N, v < a n := by
  induction v with
  | zero => exact ⟨0, pos⟩
  | succ v ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases used : ∃ i, a i = v + 1
    · obtain ⟨i, hi⟩ := used
      refine ⟨max N i, ?_⟩
      intro n hn
      have above := hN n ((le_max_left N i).trans_lt hn)
      have past := (le_max_right N i).trans_lt hn
      have ne : a n ≠ v + 1 := fun e => (ne_of_gt past) (inj (e.trans hi.symm))
      omega
    · refine ⟨N, ?_⟩
      intro n hn
      have above := hN n hn
      have ne : a n ≠ v + 1 := fun e => used ⟨n, e⟩
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a190272.lean#L13-L15 (via LTS Wiki)
private theorem gcd_gt_one_of_common_prime {p a n : ℕ} (hp : p.Prime)
    (ha : p ∣ a) (hn : p ∣ n) (hapos : 0 < a) : 1 < a.gcd n :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hapos) (Nat.dvd_gcd ha hn))

/-- A large power of p must occur beyond any prescribed prefix. Every
earlier neighbor of its position must then have p as a factor. -/
theorem recurrent_of_cover (a : ℕ → ℕ)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (cover : ∀ v : ℕ, 1 < v → ∃ n : ℕ, a n = v) :
    ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n > N,
      ∀ j < n, Adjacent (position j) (position n) → p ∣ a j := by
  intro p hp N
  let B := (Finset.range (N + 1)).sup a
  have large : B + 1 < p ^ (B + 1) := Nat.lt_pow_self hp.one_lt
  obtain ⟨n, hn⟩ := cover (p ^ (B + 1)) ((Nat.succ_le_succ (Nat.zero_le B)).trans_lt large)
  have past : N < n := by
    apply lt_of_not_ge
    intro le
    have h : a n ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
    rw [hn] at h
    exact (not_lt_of_ge h) ((Nat.lt_succ_self B).trans large)
  refine ⟨n, past, ?_⟩
  intro j hj adj
  have hg : 1 < Nat.gcd (a n) (a j) :=
    (greedy n ((Nat.zero_le N).trans_lt past)).1.2.2 j hj adj
  rw [hn] at hg
  exact Classical.byContradiction fun h =>
    (ne_of_gt hg) (hp.coprime_pow_of_not_dvd (m := B + 1) h).symm

theorem coverage_iff (a : ℕ → ℕ)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    (∀ v : ℕ, 1 < v → ∃ n : ℕ, a n = v) ↔
      ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n > N,
        ∀ j < n, Adjacent (position j) (position n) → p ∣ a j := by
  refine ⟨recurrent_of_cover a greedy, ?_⟩
  intro recurrent v hv
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hv)
  obtain ⟨N, hN⟩ := eventually_above a (greedy_injective a greedy)
    (fun n hn => (greedy n hn).1.1) v
  obtain ⟨n, hn, neighbors⟩ := recurrent p hp N
  by_contra missing
  have candidate : Eligible a n v := by
    refine ⟨by omega, fun j _ eq => missing ⟨j, eq⟩, ?_⟩
    intro j hj adjacent
    exact gcd_gt_one_of_common_prime hp hd (neighbors j hj adjacent) (by omega)
  exact (not_le_of_gt (hN n hn)) ((greedy n (by omega)).2 candidate)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396013.main := by
  rintro ⟨a, ⟨start, greedy⟩, _⟩ recurrent
  exact ⟨a, start, greedy, (coverage_iff a greedy).2 (recurrent a start greedy)⟩

end OMA.R_oeis_a396013_R1
