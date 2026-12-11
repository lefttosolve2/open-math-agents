import OMAReductions.R_oeis_a212294_R1

/-!
# An interval criterion for sums of distinct twin primes

The seven twin primes below 20 have total 75. Their subset sums cover the
interval from 10 through 65. If the primes below `p` have total `S`, adding
`p` preserves this coverage up through the new total minus 10 whenever
`p + 19 ≤ S`: the old interval and its translate by `p` overlap or touch.
The remaining hypotheses are infinitude and this bound on each new prime.
-/

namespace OMA.R_oeis_a212294_R1_H2_R1

open OMA.S_oeis_a212294

private instance (p : ℕ) : Decidable (isTwinPrime p) := by
  unfold isTwinPrime
  infer_instance

/-- The twin primes strictly below the given bound. -/
private def below (b : ℕ) : Finset ℕ := (Finset.range b).filter isTwinPrime

/-- The total of the twin primes strictly below the given bound. -/
private def total (b : ℕ) : ℕ := ∑ p ∈ below b, p

/-- There are arbitrarily large twin primes. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ p : ℕ, b < p ∧ isTwinPrime p

/-- Each new twin prime leaves no gap between the two subset-sum intervals. -/
def H2 : Prop :=
  ∀ p : ℕ, 20 ≤ p → isTwinPrime p → p + 19 ≤ ∑ q ∈ (Finset.range p).filter isTwinPrime, q

section

private def subsetSums (s : Finset ℕ) : Finset ℕ :=
  s.powerset.image fun t => ∑ q ∈ t, q

private lemma seed_total : total 20 = 75 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private lemma seed_sums :
    ∀ m : Fin 66, 10 ≤ m.val → m.val ∈ subsetSums (below 20) := by decide +kernel

private lemma below_succ (p : ℕ) :
    below (p + 1) = if isTwinPrime p then insert p (below p) else below p := by
  ext q
  unfold below
  by_cases hp : isTwinPrime p
  · rw [if_pos hp]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    by_cases hq : q = p
    · subst q
      simp [hp]
    · simp only [hq, false_or]
      have heq : q < p + 1 ↔ q < p := by omega
      rw [heq]
  · rw [if_neg hp]
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hq : q = p
    · subst q
      simp [hp]
    · have heq : q < p + 1 ↔ q < p := by omega
      rw [heq]

private lemma subsetSums_insert {s : Finset ℕ} {p m : ℕ} (hp : p ∉ s)
    (hm : m ∈ subsetSums s) : m + p ∈ subsetSums (insert p s) := by
  obtain ⟨t, ht, hsum⟩ := Finset.mem_image.mp hm
  have hts := Finset.mem_powerset.mp ht
  refine Finset.mem_image.mpr ⟨insert p t, Finset.mem_powerset.mpr ?_, ?_⟩
  · exact Finset.insert_subset_insert _ hts
  · rw [Finset.sum_insert (fun h => hp (hts h)), hsum, Nat.add_comm]

private lemma subsetSums_mono {s t : Finset ℕ} (hst : s ⊆ t) :
    subsetSums s ⊆ subsetSums t := by
  intro m hm
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
  exact Finset.mem_image.mpr ⟨u, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hu).trans hst), rfl⟩

private lemma coverage (h : H2) {b : ℕ} (hb : 20 ≤ b) :
    ∀ m : ℕ, 10 ≤ m → m + 10 ≤ total b → m ∈ subsetSums (below b) := by
  induction b, hb using Nat.le_induction with
  | base =>
    intro m hm ht
    rw [seed_total] at ht
    exact seed_sums ⟨m, by omega⟩ hm
  | succ p hp ih =>
    intro m hm ht
    by_cases hprime : isTwinPrime p
    · have hgap : p + 19 ≤ total p := h p hp hprime
      have hnew : below (p + 1) = insert p (below p) := by rw [below_succ, if_pos hprime]
      have hfresh : p ∉ below p := by simp [below]
      have htotal : total (p + 1) = p + total p := by
        unfold total
        rw [hnew, Finset.sum_insert hfresh]
      rw [htotal] at ht
      rw [hnew]
      by_cases hold : m + 10 ≤ total p
      · exact subsetSums_mono (Finset.subset_insert _ _) (ih m hm hold)
      · have hshift := subsetSums_insert hfresh (ih (m - p) (by omega) (by omega))
        rwa [show m - p + p = m by omega] at hshift
    · have hsame : below (p + 1) = below p := by rw [below_succ, if_neg hprime]
      have htotal : total (p + 1) = total p := by unfold total; rw [hsame]
      rw [htotal] at ht
      rw [hsame]
      exact ih m hm ht

/-- Full coverage forces the total of twin primes below any cutoff over 66
to reach at least one below that cutoff. -/
lemma necessary_bound (h : OMA.R_oeis_a212294_R1.H2) {p : ℕ} (hp : 66 < p) :
    p - 1 ≤ ∑ q ∈ (Finset.range p).filter isTwinPrime, q := by
  change p - 1 ≤ total p
  obtain ⟨s, hs, hsum⟩ := h (p - 1) (by omega)
  rw [← hsum]
  apply Finset.sum_le_sum_of_subset
  intro q hq
  have hle : q ≤ ∑ r ∈ s, r := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hq
  have hlt : q < p := by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hs q hq⟩

theorem main : H1 → H2 → OMA.R_oeis_a212294_R1.H2 := by
  intro hinfinite hgap n hn
  obtain ⟨p, hp, htwin⟩ := hinfinite (n + 10)
  have hbound : p + 19 ≤ total p := hgap p (by omega) htwin
  obtain ⟨s, hs, hsum⟩ := Finset.mem_image.mp
    (coverage hgap (b := p) (by omega) n (by omega) (by omega))
  refine ⟨s, ?_, hsum⟩
  intro q hq
  exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hq)).2

end
end OMA.R_oeis_a212294_R1_H2_R1
