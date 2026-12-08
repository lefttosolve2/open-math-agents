import OMAReductions.R_oeis_a394258_R1

/-! Certify the four double fibers by checking just the integers in each prime gap. -/

open OMA.S_oeis_a394258

private def completeCheck (m : ℕ) : Bool :=
  m.primeFactorsList.all fun p =>
    (List.range (p + 1)).all fun q => decide (q.Prime → q ∣ m)

private theorem check_iff {m : ℕ} (hm : 1 < m) :
    completeCheck m = true ↔ PrimeComplete m := by
  simp only [completeCheck, List.all_eq_true, Nat.mem_primeFactorsList (by omega : m ≠ 0),
    List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq, PrimeComplete]
  exact ⟨fun h => ⟨hm, fun p q hp hq hle hd => h p ⟨hp, hd⟩ q hle hq⟩,
    fun h p hp q hle hq => h.2 p q hp.1 hq hle hp.2⟩

private theorem doubles (q r a b : ℕ) (hq : q.Prime) (hr : r.Prime)
    (gap : ∀ p ∈ Finset.Ioo q r, ¬p.Prime)
    (bounds : q < a ∧ a < b ∧ b ≤ r)
    (cert : ∀ m ∈ Finset.Ioc q r, completeCheck m = true ↔ m = a ∨ m = b) :
    (fiber q).ncard = 2 := by
  have eq : fiber q = {a, b} := by
    ext m
    have upper : BddAbove {p : ℕ | p.Prime ∧ p < m} :=
      ⟨m, fun _ hp => hp.2.le⟩
    have small (h : 2 < m) : prevPrime m ≤ m - 1 := by
      apply csSup_le (s := {p : ℕ | p.Prime ∧ p < m}) ⟨2, Nat.prime_two, h⟩
      intro p hp
      exact Nat.le_sub_one_of_lt hp.2
    change (2 < m ∧ PrimeComplete m ∧ prevPrime m = q) ↔ m = a ∨ m = b
    constructor
    · rintro ⟨hm,hc,hp⟩
      have lo := small hm
      have hi : m ≤ r := by
        by_contra! h
        have : r ≤ prevPrime m := le_csSup upper ⟨hr,h⟩
        omega
      exact (cert m (Finset.mem_Ioc.mpr ⟨by omega, hi⟩)).mp
        ((check_iff (by omega)).mpr hc)
    · intro h
      have hq2 := hq.two_le
      have hm : q < m ∧ m ≤ r := by omega
      refine ⟨by omega, (check_iff (by omega)).mp
        ((cert m (Finset.mem_Ioc.mpr hm)).mpr h), ?_⟩
      apply le_antisymm
      · apply csSup_le (s := {p : ℕ | p.Prime ∧ p < m}) ⟨q,hq,hm.1⟩
        intro p hp
        by_contra! hlt
        exact gap p (Finset.mem_Ioo.mpr ⟨hlt, lt_of_lt_of_le hp.2 hm.2⟩) hp.1
      · exact le_csSup upper ⟨hq,hm.1⟩
  rw [eq]
  exact Set.ncard_pair bounds.2.1.ne

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_oeis_a394258_R1.H2 := by
  intro q h
  rcases h with rfl | rfl | rfl | rfl
  · apply doubles 31 37 32 36 <;> decide +kernel
  · apply doubles 89 97 90 96 <;> decide +kernel
  · apply doubles 479 487 480 486 <;> decide +kernel
  · apply doubles 4603 4621 4608 4620 <;> decide +kernel
