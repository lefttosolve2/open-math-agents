import OMAStatements.S_oeis_a210184

-- Reduction oeis-a210184.R1 of A210184: Number of distinct residues of all factorials mod prime(n).
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a210184_R1

/-- A lower bound on the number of even first occurrences of nonzero factorial residues. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 71 < p → p / 4 ≤
  ((Finset.Ico 1 p).filter fun i =>
    (∀ j : Fin i, 0 < j.val → Nat.factorial j.val % p ≠ Nat.factorial i % p) ∧ i % 2 = 0).card

/-- The corresponding bound for odd first occurrences. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 71 < p → (p + 1) / 4 ≤
  ((Finset.Ico 1 p).filter fun i =>
    (∀ j : Fin i, 0 < j.val → Nat.factorial j.val % p ≠ Nat.factorial i % p) ∧ i % 2 = 1).card

open OMA.S_oeis_a210184 (numFactorialResidues)

/-- Each nonzero factorial residue is represented by its first positive index.
The single extra residue is zero, attained at `p!`. -/
private theorem count_first {p : ℕ} (hp : p.Prime) : numFactorialResidues p =
    ((Finset.Ico 1 p).filter fun i =>
      ∀ j : Fin i, 0 < j.val → Nat.factorial j.val % p ≠ Nat.factorial i % p).card + 1 := by
  let f (i : ℕ) := i.factorial % p
  let first := (Finset.Ico 1 p).filter fun i => ∀ j : Fin i, 0 < j.val → f j.val ≠ f i
  have memFirst {i : ℕ} : i ∈ first ↔ 1 ≤ i ∧ i < p ∧
      ∀ j : Fin i, 0 < j.val → f j.val ≠ f i := by
    simp only [first, Finset.mem_filter, Finset.mem_Ico, and_assoc]
  have zero_iff (i : ℕ) : f i = 0 ↔ p ≤ i := by
    exact Nat.dvd_iff_mod_eq_zero.symm.trans hp.dvd_factorial
  have hnz : 0 ∉ first.image f := by
    intro hz
    obtain ⟨i, hi, hzero⟩ := Finset.mem_image.mp hz
    exact (not_le_of_gt (memFirst.mp hi).2.1) ((zero_iff i).mp hzero)
  have hinj : Set.InjOn f (↑first : Set ℕ) := by
    intro i hi j hj heq
    obtain ⟨hi1, _, hiN⟩ := memFirst.mp hi
    obtain ⟨hj1, _, hjN⟩ := memFirst.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (hjN ⟨i, h⟩ hi1 heq).elim
    · exact h
    · exact (hiN ⟨j, h⟩ hj1 heq.symm).elim
  have hrange : Set.range f = (↑(insert 0 (first.image f)) : Set ℕ) := by
    ext r
    change (∃ i : ℕ, f i = r) ↔ r ∈ insert 0 (first.image f)
    constructor
    · rintro ⟨m, hm⟩
      by_cases hr : r = 0
      · exact Finset.mem_insert.mpr (Or.inl hr)
      have bounded : ∃ i : ℕ, 1 ≤ i ∧ i < p ∧ f i = r := by
        by_cases hm0 : m = 0
        · subst m
          exact ⟨1, le_rfl, hp.one_lt, by simpa only [f, Nat.factorial_one, Nat.factorial_zero] using hm⟩
        · have hmLt : m < p := lt_of_not_ge fun h => hr (hm.symm.trans ((zero_iff m).mpr h))
          exact ⟨m, Nat.one_le_iff_ne_zero.mpr hm0, hmLt, hm⟩
      obtain ⟨i, hi, hip, hir⟩ := bounded
      have hex : ∃ j : ℕ, 1 ≤ j ∧ f j = r := ⟨i, hi, hir⟩
      obtain ⟨hj1, hjr⟩ := Nat.find_spec hex
      have hjp : Nat.find hex < p := (Nat.find_min' hex ⟨hi, hir⟩).trans_lt hip
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨Nat.find hex, memFirst.mpr ⟨hj1, hjp, ?_⟩, hjr⟩))
      intro j hj heq
      exact Nat.find_min hex j.isLt ⟨hj, heq.trans hjr⟩
    · intro h
      rcases Finset.mem_insert.mp h with hr | hr
      · exact ⟨p, ((zero_iff p).mpr le_rfl).trans hr.symm⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
        exact ⟨i, hi⟩
  change (Set.range f).ncard = first.card + 1
  rw [hrange, Set.ncard_coe_finset, Finset.card_insert_of_notMem hnz,
    Finset.card_image_of_injOn hinj]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_bound (p : Fin 72) : p.val.Prime →
    p.val < 2 * (((Finset.Ico 1 p.val).filter fun i =>
      ∀ j : Fin i, 0 < j.val → Nat.factorial j.val % p.val ≠ Nat.factorial i % p.val).card + 1) := by
  revert p
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210184.main := by
  intro h₁ h₂ p hp
  rw [count_first hp]
  by_cases hsmall : p < 72
  · exact small_bound ⟨p, hsmall⟩ hp
  · let first := (Finset.Ico 1 p).filter fun i =>
      ∀ j : Fin i, 0 < j.val → Nat.factorial j.val % p ≠ Nat.factorial i % p
    have he := h₁ p hp (by omega)
    have ho := h₂ p hp (by omega)
    rw [← Finset.filter_filter] at he ho
    change p / 4 ≤ (first.filter fun i => i % 2 = 0).card at he
    change (p + 1) / 4 ≤ (first.filter fun i => i % 2 = 1).card at ho
    have hparity (i : ℕ) : (¬ i % 2 = 0) ↔ i % 2 = 1 := by omega
    have hcount := Finset.card_filter_add_card_filter_not (s := first) (fun i => i % 2 = 0)
    simp only [hparity] at hcount
    have hpOdd := hp.eq_two_or_odd.resolve_left (by omega)
    change p < 2 * (first.card + 1)
    omega

end OMA.R_oeis_a210184_R1
