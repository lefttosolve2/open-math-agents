import Mathlib

/-! Consequences of the prime-shift covering conjecture in OEIS A066818. -/

namespace A066818

/-- The indexing convention of the Left to Solve statement starts at zero. -/
noncomputable def sg (i : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ (2 * p + 1).Prime) i

noncomputable def partialSum (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, sg i

private theorem partialSum_mono : Monotone partialSum := by
  apply monotone_nat_of_le_succ
  intro k
  simp [partialSum, Finset.sum_range_succ]

/-- Arbitrarily far out, arbitrarily long consecutive blocks require more than
`K` summands throughout, if they have any prime witness at all. -/
theorem blocks_defeat_cutoff (K L B : ℕ) : ∃ N > B, ∀ t ≤ L, ∀ k ≤ K,
    ¬ (N + t + partialSum k).Prime := by
  let M := (2 + L + partialSum K).factorial
  have hM : 0 < M := Nat.factorial_pos _
  refine ⟨(B + 1) * M + 2, ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_left (B + 1) (show 1 ≤ M by omega)]
  intro t ht k hk
  let d := 2 + t + partialSum k
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hsub : partialSum k ≤ partialSum K := partialSum_mono hk
  have hdiv : d ∣ M := Nat.dvd_factorial (by omega) (by dsimp [d]; omega)
  have hrep : (B + 1) * M + 2 + t + partialSum k = (B + 1) * M + d := by dsimp [d]; omega
  rw [hrep]
  apply Nat.not_prime_of_dvd_of_lt (dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_refl d)) hd
  have : 0 < (B + 1) * M := Nat.mul_pos (by omega) hM
  omega

/-- If the indexing predicate is finite, the sum stabilizes at its cardinality. -/
private theorem partialSum_stabilizes
    (h : (Set.ofPred (fun p : ℕ => p.Prime ∧ (2 * p + 1).Prime)).Finite) :
    ∀ k ≥ h.toFinset.card, partialSum k = partialSum h.toFinset.card := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hz : sg k = 0 := Nat.nth_of_card_le h hk
    simpa [partialSum, Finset.sum_range_succ, hz] using ih

/-- If there were finitely many Sophie Germain primes, arbitrarily long blocks
would fail the conjecture at every starting point in the block and for every k. -/
theorem blocks_without_witness_of_finite
    (h : (Set.ofPred (fun p : ℕ => p.Prime ∧ (2 * p + 1).Prime)).Finite)
    (L B : ℕ) : ∃ N > B, ∀ t ≤ L, ∀ k : ℕ, ¬ (N + t + partialSum k).Prime := by
  obtain ⟨N, hN, hfail⟩ := blocks_defeat_cutoff h.toFinset.card L B
  refine ⟨N, hN, fun t ht k => ?_⟩
  rcases le_total k h.toFinset.card with hk | hk
  · exact hfail t ht k hk
  · rw [partialSum_stabilizes h k hk]
    exact hfail t ht _ le_rfl

/-- Even covering all sufficiently large integers would imply the infinitude of
Sophie Germain primes. The finite-range computation is unnecessary here. -/
theorem infinite_sophie_germain_of_tail {B : ℕ}
    (cover : ∀ n > B, ∃ k : ℕ, 0 < k ∧ (n + partialSum k).Prime) :
    {p : ℕ | p.Prime ∧ (2 * p + 1).Prime}.Infinite := by
  intro h
  obtain ⟨N, hN, hfail⟩ := blocks_without_witness_of_finite h 0 B
  obtain ⟨k, _, hk⟩ := cover N hN
  exact hfail 0 le_rfl k (by simpa using hk)

/-- The first positive index making the shift prime. -/
def FirstWitness (n k : ℕ) : Prop :=
  0 < k ∧ (n + partialSum k).Prime ∧
    ∀ j, 0 < j → j < k → ¬ (n + partialSum j).Prime

private theorem sg_ge_three {k : ℕ} (hk : 0 < k) (h : sg k ≠ 0) : 3 ≤ sg k := by
  let P := fun p : ℕ => p.Prime ∧ (2 * p + 1).Prime
  have hc : Nat.count P 2 = 0 := by decide
  have he : Nat.count P (sg k) = k :=
    Nat.count_nth (p := P) (n := k) (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero h hf)
  have hp : 2 ≤ sg k := (Nat.nth_mem_of_ne_zero (p := P) h).1.two_le
  by_contra! ht
  have htwo : sg k = 2 := by omega
  rw [htwo, hc] at he
  omega

/-- With a genuine last term ≥ 3, a prime ≡ 1 modulo the factorial of the
last sum produces a first witness at that sum. Each earlier translate has
the proper divisor given by the gap between the two sums minus one. -/
private theorem firstWitness_of_large_step {k : ℕ} (hs : 3 ≤ sg k) (B : ℕ) :
    ∃ n > B, FirstWitness n (k + 1) := by
  let S := partialSum (k + 1)
  have hS : S = partialSum k + sg k := by simp [S, partialSum, Finset.sum_range_succ]
  obtain ⟨p, hp, hbig, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (k := S.factorial) (B + 3 * S + 2) (Nat.factorial_ne_zero _)
  refine ⟨p - S, by omega, by omega, ?_, ?_⟩
  · change (p - S + S).Prime
    simpa [Nat.sub_add_cancel (show S ≤ p by omega)] using hp
  intro j _ hj
  have hjS : partialSum j ≤ partialSum k := partialSum_mono (by omega)
  let d := S - partialSum j - 1
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdS : d ≤ S := by dsimp [d]; omega
  have hdvd : d ∣ p - 1 :=
    (Nat.dvd_factorial (by omega) hdS).trans ((Nat.modEq_iff_dvd' (by omega)).mp hmod.symm)
  have hrep : p - S + partialSum j = p - 1 - d := by dsimp [d]; omega
  exact Nat.not_prime_of_dvd_of_lt (hrep ▸ Nat.dvd_sub hdvd (dvd_refl d)) hd (by omega)

/-- Index k+1 is the first witness for arbitrarily large starts precisely when
it is the first index or its last summand is nonzero. -/
theorem firstWitness_spectrum (k : ℕ) :
    (∀ B : ℕ, ∃ n > B, FirstWitness n (k + 1)) ↔ k = 0 ∨ sg k ≠ 0 := by
  constructor
  · intro h
    by_cases hk : k = 0
    · exact Or.inl hk
    right
    intro hz
    obtain ⟨n, _, _, hprime, hprev⟩ := h 0
    apply hprev k (by omega) (by omega)
    simpa [partialSum, Finset.sum_range_succ, hz] using hprime
  · intro h B
    by_cases hk : k = 0
    · subst k
      obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (B + partialSum 1 + 1)
      refine ⟨p - partialSum 1, by omega, by decide, ?_, ?_⟩
      · simpa [Nat.sub_add_cancel (show partialSum 1 ≤ p by omega)] using hp
      · intro j hj hj'
        omega
    · exact firstWitness_of_large_step (sg_ge_three (by omega) (h.resolve_left hk)) B

/-- Every positive index occurs infinitely often as a first witness if and
only if there are infinitely many Sophie Germain primes. -/
theorem all_indices_recur_iff :
    (∀ k B : ℕ, ∃ n > B, FirstWitness n (k + 1)) ↔
      {p : ℕ | p.Prime ∧ (2 * p + 1).Prime}.Infinite := by
  constructor
  · intro h hf
    let k := hf.toFinset.card + 1
    have hz : sg k = 0 := Nat.nth_of_card_le hf (by dsimp [k]; omega)
    rcases (firstWitness_spectrum k).mp (h k) with hk | hk
    · dsimp [k] at hk
      omega
    · exact hk hz
  · intro h k
    apply (firstWitness_spectrum k).mpr
    exact Or.inr (Nat.nth_mem_of_infinite h k).1.ne_zero

#print axioms all_indices_recur_iff
#print axioms firstWitness_spectrum

#print axioms blocks_defeat_cutoff
#print axioms blocks_without_witness_of_finite
#print axioms infinite_sophie_germain_of_tail

open Filter

/-- Starting values below N that have a positive witness index at most K. -/
noncomputable def boundedHits (K N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).biUnion fun k => (Finset.range N).filter fun n => (n + partialSum k).Prime

theorem mem_boundedHits {n K N : ℕ} :
    n ∈ boundedHits K N ↔ n < N ∧ ∃ k, 0 < k ∧ k ≤ K ∧ (n + partialSum k).Prime := by
  simp [boundedHits]
  constructor
  · rintro ⟨k, ⟨hpos,hk⟩, hn,hp⟩
    exact ⟨hn,k,hpos,hk,hp⟩
  · rintro ⟨hn,k,hpos,hk,hp⟩
    exact ⟨k,⟨hpos,hk⟩,hn,hp⟩

theorem boundedHits_card_le (K N : ℕ) :
    (boundedHits K N).card ≤ K * (N + partialSum K).primeCounting := by
  let A := fun k => (Finset.range N).filter fun n => (n + partialSum k).Prime
  have hA (k : ℕ) (hk : k ∈ Finset.Icc 1 K) : (A k).card ≤ (N + partialSum K).primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun n => n + partialSum k)
    · intro n hn
      obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hn
      exact Nat.mem_primesLE.mpr ⟨Nat.add_le_add (Finset.mem_range.mp hn).le (partialSum_mono (Finset.mem_Icc.mp hk).2), hp⟩
    · intro n _ m _ hnm
      exact Nat.add_right_cancel hnm
  simpa [boundedHits, A] using Finset.card_biUnion_le_card_mul (Finset.Icc 1 K) A _ hA

/-- For every fixed cutoff K, the starts with a witness at most K have natural
density zero. This formulation bounds their proportion by 1 / D for each D. -/
theorem boundedHits_density_zero (K D : ℕ) :
    ∀ᶠ N : ℕ in atTop, D * (boundedHits K N).card < N := by
  let x := fun N : ℕ => ((N + partialSum K : ℕ) : ℝ)
  have hx : Tendsto x atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨m, hm⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop m] with n hn
    apply hm.trans
    dsimp [x]
    exact_mod_cast (show m ≤ n + partialSum K by omega)
  let C : ℝ := (D : ℝ) * K * (Real.log 4 + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg := hx.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  have hl := (Real.tendsto_log_atTop.comp hx).eventually (eventually_gt_atTop (2 * C + 1))
  filter_upwards [hg, hl, eventually_gt_atTop (partialSum K)] with N hprime hlog hN
  change _ ≤ (Real.log 4 + 1) * x N / Real.log (x N) at hprime
  have hcount : ((N + partialSum K).primeCounting : ℝ) ≤ (Real.log 4 + 1) * x N / Real.log (x N) := by
    simpa only [x, Nat.floor_natCast] using hprime
  have hhi : x N ≤ 2 * (N : ℝ) := by dsimp [x]; push_cast; exact_mod_cast (show N + partialSum K ≤ 2 * N by omega)
  change 2 * C + 1 < Real.log (x N) at hlog
  have hlogpos : 0 < Real.log (x N) := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsmall : C * x N / Real.log (x N) < N := by
    apply (div_lt_iff₀ hlogpos).mpr
    calc
      C * x N ≤ C * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hhi hC
      _ < N * Real.log (x N) := by nlinarith [mul_lt_mul_of_pos_left hlog hNpos]
  have hNatural := boundedHits_card_le K N
  have hcast : ((boundedHits K N).card : ℝ) ≤ (K : ℝ) * (N + partialSum K).primeCounting := by exact_mod_cast hNatural
  have hden : (D : ℝ) * (boundedHits K N).card < N := calc
    _ ≤ (D : ℝ) * ((K : ℝ) * (N + partialSum K).primeCounting) := by gcongr
    _ ≤ (D : ℝ) * ((K : ℝ) * ((Real.log 4 + 1) * x N / Real.log (x N))) := by gcongr
    _ = C * x N / Real.log (x N) := by dsimp [C]; ring
    _ < _ := hsmall
  exact_mod_cast hden

#print axioms boundedHits_density_zero
end A066818
