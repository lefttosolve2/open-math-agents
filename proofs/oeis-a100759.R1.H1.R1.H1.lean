import OMAReductions.R_oeis_a100759_R1_H1_R1

namespace PrimeCat

open OMA.S_oeis_a100759

private theorem seqList_mem_of_le {q k m : ℕ} (hkm : k ≤ m) (hq : q ∈ seqList k) :
    q ∈ seqList m := by
  induction hkm with
  | refl => exact hq
  | step _ ih => exact List.mem_append.mpr (Or.inl ih)

/-- A missing prime that meets the least-factor condition bounds the selected prime strictly. -/
theorem selected_prime_lt_of_missing {p N k : ℕ} (hp : p.Prime)
    (hmissing : p ∉ seqList N) (hk : k < N)
    (hfac : Nat.minFac (cat (seqList k ++ [p])) = Nat.nth Nat.Prime (seqList k).length) :
    (next (seqList k)).Prime ∧ next (seqList k) ∉ seqList k ∧ next (seqList k) < p := by
  let candidates : Set ℕ := {q | q.Prime ∧ q ∉ seqList k ∧
    Nat.minFac (cat (seqList k ++ [q])) = Nat.nth Nat.Prime (seqList k).length}
  have hcandidate : p ∈ candidates :=
    ⟨hp, fun hmem => hmissing (seqList_mem_of_le hk.le hmem), hfac⟩
  have hselected : next (seqList k) ∈ candidates := csInf_mem ⟨p, hcandidate⟩
  have hle : next (seqList k) ≤ p := csInf_le' hcandidate
  refine ⟨hselected.1, hselected.2.1, lt_of_le_of_ne hle ?_⟩
  intro heq
  apply hmissing
  apply seqList_mem_of_le (Nat.succ_le_of_lt hk)
  change p ∈ seqList k ++ [next (seqList k)]
  exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr heq.symm))

/-- Distinct eligible stages select distinct primes. -/
theorem selected_injOn_of_missing {p N : ℕ} (hp : p.Prime) (hmissing : p ∉ seqList N)
    (I : Finset ℕ) (hI : ∀ k ∈ I, k < N ∧
      Nat.minFac (cat (seqList k ++ [p])) = Nat.nth Nat.Prime (seqList k).length) :
    Set.InjOn (fun k => next (seqList k)) (I : Set ℕ) := by
  have hne {i j : ℕ} (hj : j ∈ I) (hij : i < j) : next (seqList i) ≠ next (seqList j) := by
    have hi : next (seqList i) ∈ seqList (i + 1) :=
      List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
    have hused := seqList_mem_of_le (Nat.succ_le_of_lt hij) hi
    obtain ⟨hjN, hjfac⟩ := hI j hj
    have hunused := (selected_prime_lt_of_missing hp hmissing hjN hjfac).2.1
    intro heq
    exact hunused (heq ▸ hused)
  intro i hi j hj heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hne hj hij heq).elim
  · exact hij
  · exact (hne hi hji heq.symm).elim

/-- Starting at stage `L`, only primes below `p` still unused at `L` can be selected. -/
theorem card_eligible_stages_le_remaining_primes {p N L : ℕ} (hp : p.Prime)
    (hmissing : p ∉ seqList N) (I : Finset ℕ)
    (hI : ∀ k ∈ I, k < N ∧
      Nat.minFac (cat (seqList k ++ [p])) = Nat.nth Nat.Prime (seqList k).length)
    (hL : ∀ k ∈ I, L ≤ k) :
    I.card ≤ ((Finset.range p).filter Nat.Prime).card -
      ((seqList L).toFinset ∩ (Finset.range p).filter Nat.Prime).card := by
  rw [← Finset.card_sdiff]
  apply Finset.card_le_card_of_injOn (fun k => next (seqList k)) _
    (selected_injOn_of_missing hp hmissing I hI)
  intro k hk
  obtain ⟨hkN, hkfac⟩ := hI k hk
  obtain ⟨hprime, hunused, hlt⟩ := selected_prime_lt_of_missing hp hmissing hkN hkfac
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hprime⟩, ?_⟩
  rw [List.mem_toFinset]
  exact fun hmem => hunused (seqList_mem_of_le (hL k hk) hmem)

/-- The number of eligible stages is at most the number of primes below `p`. -/
theorem card_eligible_stages_le_primes_lt {p N : ℕ} (hp : p.Prime)
    (hmissing : p ∉ seqList N) (I : Finset ℕ)
    (hI : ∀ k ∈ I, k < N ∧
      Nat.minFac (cat (seqList k ++ [p])) = Nat.nth Nat.Prime (seqList k).length) :
    I.card ≤ ((Finset.range p).filter Nat.Prime).card :=
  (card_eligible_stages_le_remaining_primes hp hmissing I hI (fun k _ => Nat.zero_le k)).trans
    (Nat.sub_le _ _)

end PrimeCat
namespace PrimeCat
open OMA.S_oeis_a100759

theorem finite_budget : OMA.R_oeis_a100759_R1_H1_R1.H1 := by
  intro p N L hp absent I hI
  exact card_eligible_stages_le_remaining_primes hp absent I (fun k hk => (hI k hk).2) (fun k hk => (hI k hk).1)

end PrimeCat
theorem OMA.solution : OMA.R_oeis_a100759_R1_H1_R1.H1 := PrimeCat.finite_budget
