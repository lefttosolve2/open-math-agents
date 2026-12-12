import OMAReductions.R_oeis_a071681_R1

-- Step oeis-a071681.R1.H1: hypothesis H1 of reduction oeis-a071681.R1
-- Credit: @ehsanmok

namespace OMA.A071681H1

/-- Trial division by every `d` with `2 ≤ d < min 34 n`; correct for `n < 1156`. -/
def primeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 34).all fun d => d < 2 || n ≤ d || n % d != 0

theorem primeB_iff (n : ℕ) (hn : n < 1156) : primeB n = true ↔ n.Prime := by
  unfold primeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hmp := Nat.minFac_prime hn1
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hm2 := hmp.two_le
    have hlt : n.minFac < 34 := by
      by_contra hc
      push_neg at hc
      have : 34 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hc 2
      omega
    have hne : n.minFac ≠ n := fun h => hnp (h ▸ hmp)
    have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
    rcases hall _ hlt with (h | h) | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl (Or.inl hd2)
    by_cases hdn : n ≤ d
    · exact Or.inl (Or.inr hdn)
    right
    intro hmod
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

/-- Bool certificate: every `5 ≤ p ≤ 541` has a prime `q < p` with `2p - q` prime. -/
def certB : Bool :=
  (List.range 542).all fun p =>
    p < 5 || (List.range p).any fun q => primeB q && primeB (2 * p - q)

theorem certB_true : certB = true := by decide +kernel

theorem finite (p : ℕ) (h5 : 5 ≤ p) (h541 : p ≤ 541) :
    ∃ q, q < p ∧ q.Prime ∧ (2 * p - q).Prime := by
  have hc := certB_true
  unfold certB at hc
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true] at hc
  rcases hc p (by omega) with h | ⟨q, hq, hq1, hq2⟩
  · omega
  · exact ⟨q, hq, (primeB_iff q (by omega)).mp hq1, (primeB_iff _ (by omega)).mp hq2⟩

/-- `541` is the `99`-th prime (0-indexed), via the certified decider. -/
theorem count_541 : Nat.count Nat.Prime 541 = 99 := by
  have h : ∀ k, k < 541 → (Nat.Prime k ↔ primeB k = true) :=
    fun k hk => (primeB_iff k (by omega)).symm
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range 541).filter Nat.Prime = (Finset.range 541).filter (fun k => primeB k = true) :=
    Finset.filter_congr fun k hk => h k (Finset.mem_range.mp hk)
  rw [this]
  decide +kernel

theorem count_5 : Nat.count Nat.Prime 5 = 2 := by
  have h : ∀ k, k < 5 → (Nat.Prime k ↔ primeB k = true) :=
    fun k hk => (primeB_iff k (by omega)).symm
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range 5).filter Nat.Prime = (Finset.range 5).filter (fun k => primeB k = true) :=
    Finset.filter_congr fun k hk => h k (Finset.mem_range.mp hk)
  rw [this]
  decide +kernel

end OMA.A071681H1

open OMA.A071681H1 in
theorem OMA.solution : OMA.R_oeis_a071681_R1.H1 := by
  intro n h2 h100
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hmono := Nat.nth_strictMono hinf
  have hp541 : Nat.nth Nat.Prime 99 = 541 := by
    have := Nat.nth_count (p := Nat.Prime) (n := 541) (by norm_num)
    rwa [count_541] at this
  have hp5 : Nat.nth Nat.Prime 2 = 5 := by
    have := Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num)
    rwa [count_5] at this
  have hlo : 5 ≤ Nat.nth Nat.Prime (n - 1) := by
    rw [← hp5]; exact hmono.monotone (by omega)
  have hhi : Nat.nth Nat.Prime (n - 1) ≤ 541 := by
    rw [← hp541]; exact hmono.monotone (by omega)
  obtain ⟨q, hq, hq1, hq2⟩ := finite _ hlo hhi
  unfold OMA.S_oeis_a071681.a OMA.S_oeis_a071681.prime
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hq1, hq2⟩⟩
