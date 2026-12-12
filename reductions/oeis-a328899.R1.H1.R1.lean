import OMAReductions.R_oeis_a328899_R1

/-!
# Lower and upper certificates for the four next repunit records

The candidate repunits have enough distinct prime divisors. Proving that
the four positions are the next records additionally requires upper bounds
for earlier repunits and the index of the last earlier record.
-/

namespace OMA.R_oeis_a328899_R1_H1_R1

open OMA.S_oeis_a328899

/-- Lower bounds at the current record and the four candidate records. -/
def H1 : Prop :=
  63 ≤ (repunit 660).primeFactors.card ∧
  73 ≤ (repunit 840).primeFactors.card ∧
  94 ≤ (repunit 1260).primeFactors.card ∧
  99 ≤ (repunit 1680).primeFactors.card ∧
  106 ≤ (repunit 1980).primeFactors.card

/-- The earlier record index and the upper bounds before each candidate. -/
def H2 : Prop :=
  a 23 = 660 ∧
  (∀ k : ℕ, 1 ≤ k → k < 840 → (repunit k).primeFactors.card ≤ 63) ∧
  (∀ k : ℕ, 1 ≤ k → k < 1260 → (repunit k).primeFactors.card ≤ 73) ∧
  (∀ k : ℕ, 1 ≤ k → k < 1680 → (repunit k).primeFactors.card ≤ 94) ∧
  (∀ k : ℕ, 1 ≤ k → k < 1980 → (repunit k).primeFactors.card ≤ 99)

theorem next_record {j r s b t : ℕ} (hj : 1 ≤ j) (hr : 1 ≤ r) (hrs : r < s)
    (previous : a j = r)
    (hlower : b ≤ (repunit r).primeFactors.card)
    (hnew : t ≤ (repunit s).primeFactors.card) (hbt : b < t)
    (upper : ∀ k : ℕ, 1 ≤ k → k < s → (repunit k).primeFactors.card ≤ b) :
    a (j + 1) = s := by
  classical
  have nthr : Nat.nth IsRecord (j - 1) = r := previous
  have hnth : Nat.nth IsRecord (j - 1) ≠ 0 := by rw [nthr]; omega
  have recR : IsRecord r := nthr ▸ Nat.nth_mem_of_ne_zero hnth
  have countR : Nat.count IsRecord r = j - 1 := by
    rw [← nthr]
    exact Nat.count_nth (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hnth hf)
  have recS : IsRecord s := by
    refine ⟨by omega, fun k hk ks => ?_⟩
    exact ((upper k hk ks).trans_lt hbt).trans_le hnew
  have nonrecord : ∀ k : ℕ, r < k → k < s → ¬ IsRecord k := by
    intro k hrk hks hk
    exact (not_lt_of_ge ((upper k (by omega) hks).trans hlower)) (hk.2 r hr hrk)
  have eq :
      (Finset.range s).filter IsRecord = insert r ((Finset.range r).filter IsRecord) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hks, recK⟩
      rcases lt_trichotomy k r with h | rfl | h
      · exact Or.inr ⟨h, recK⟩
      · exact Or.inl rfl
      · exact (nonrecord k h hks recK).elim
    · rintro (rfl | ⟨hkr, recK⟩)
      · exact ⟨hrs, recR⟩
      · exact ⟨hkr.trans hrs, recK⟩
  have countS : Nat.count IsRecord s = j := by
    have hnot : r ∉ (Finset.range r).filter IsRecord := by simp
    rw [Nat.count_eq_card_filter_range, eq, Finset.card_insert_of_notMem hnot,
      ← Nat.count_eq_card_filter_range, countR]
    omega
  change Nat.nth IsRecord (j + 1 - 1) = s
  rw [Nat.add_sub_cancel, ← countS]
  exact Nat.nth_count recS

theorem main : H1 → H2 → OMA.R_oeis_a328899_R1.H1 := by
  rintro ⟨h660, h840, h1260, h1680, h1980⟩ ⟨prev, u840, u1260, u1680, u1980⟩
  have a24 := next_record (j := 23) (by decide) (by decide) (by decide) prev
    h660 h840 (by decide) u840
  have a25 := next_record (j := 24) (by decide) (by decide) (by decide) a24
    h840 h1260 (by decide) u1260
  have a26 := next_record (j := 25) (by decide) (by decide) (by decide) a25
    h1260 h1680 (by decide) u1680
  have a27 := next_record (j := 26) (by decide) (by decide) (by decide) a26
    h1680 h1980 (by decide) u1980
  exact ⟨a24, a25, a26, a27⟩

end OMA.R_oeis_a328899_R1_H1_R1
