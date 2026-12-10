import OMAStatements.S_mo_38411

open OMA.S_mo_38411

namespace OMA.P_mo_38411

open Classical in
theorem key (k n : ℕ) (hn : 0 < n) :
    n.divisors.filter (fun d => ∃ s : Finset ℕ, s.card = k ∧ (∀ p ∈ s, p.Prime) ∧ ∏ p ∈ s, p = d)
      = (n.primeFactors.powersetCard k).image (fun s => ∏ p ∈ s, p) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hn0⟩, s, hs, hp, rfl⟩
    refine ⟨s, ⟨?_, hs⟩, rfl⟩
    intro p hps
    rw [Nat.mem_primeFactors]
    exact ⟨hp p hps, (Finset.dvd_prod_of_mem _ hps).trans hd, hn0⟩
  · rintro ⟨s, ⟨hsub, hs⟩, rfl⟩
    have hp : ∀ p ∈ s, p.Prime := fun p hps => (Nat.mem_primeFactors.mp (hsub hps)).1
    refine ⟨⟨?_, hn.ne'⟩, s, hs, hp, rfl⟩
    exact (Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd n)

end OMA.P_mo_38411

theorem OMA.solution : type_of% @OMA.S_mo_38411.main := by
  classical
  intro k n hn
  have h1 : ∑ d ∈ n.divisors, lam k d
      = ∑ d ∈ n.divisors, (if ∃ s : Finset ℕ, s.card = k ∧ (∀ p ∈ s, p.Prime) ∧ ∏ p ∈ s, p = d
          then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro d _
    unfold lam
    congr 1
  rw [h1, Finset.sum_boole, OMA.P_mo_38411.key k n hn, Finset.card_image_of_injOn,
    Finset.card_powersetCard]
  · simp
  · intro s hs t ht hst
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs ht
    have hps : ∀ p ∈ s, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hs.1 hp)).1
    have hpt : ∀ p ∈ t, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (ht.1 hp)).1
    rw [← Nat.primeFactors_prod hps, ← Nat.primeFactors_prod hpt]
    exact congrArg Nat.primeFactors hst
