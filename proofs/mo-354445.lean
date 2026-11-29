import OMAStatements.S_mo_354445
import Mathlib

namespace OMA.P_mo_354445

private lemma pf (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n) :
    (∏ x ∈ A, x).primeFactors =
      ((Finset.range (n + 1)).filter Nat.Prime).filter (fun p => ∃ x ∈ A, p ∣ x) := by
  have hne : (∏ x ∈ A, x) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x hx
    have := Finset.mem_Icc.mp (hA hx)
    omega
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hd, -⟩
    have hd' : ∃ x ∈ A, p ∣ x := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    obtain ⟨x, hx, hpx⟩ := hd'
    have hx' := Finset.mem_Icc.mp (hA hx)
    have := Nat.le_of_dvd (by omega) hpx
    exact ⟨⟨by omega, hp⟩, x, hx, hpx⟩
  · rintro ⟨⟨-, hp⟩, hd⟩
    exact ⟨hp, (Prime.dvd_finsetProd_iff hp.prime _).mpr hd, hne⟩

private lemma key (n p : ℕ) (hp : p.Prime) (hpn : p < n + 1) :
    ∑ A ∈ (Finset.Icc 1 n).powerset,
      (-1 : ℤ) ^ A.card * (if ∃ x ∈ A, p ∣ x then 1 else 0) = 0 := by
  classical
  have hp2 := hp.two_le
  set T := Finset.Icc 1 n with hT
  set S := T.filter (fun x => ¬ p ∣ x) with hS
  have h1 : ∀ A ∈ T.powerset, (-1 : ℤ) ^ A.card * (if ∃ x ∈ A, p ∣ x then 1 else 0)
      = (-1 : ℤ) ^ A.card - (if A ⊆ S then (-1 : ℤ) ^ A.card else 0) := by
    intro A hA
    have hAT : A ⊆ T := Finset.mem_powerset.mp hA
    have : (∃ x ∈ A, p ∣ x) ↔ ¬ A ⊆ S := by
      constructor
      · rintro ⟨x, hx, hpx⟩ hsub
        have := Finset.mem_filter.mp (hsub hx)
        exact this.2 hpx
      · intro h
        by_contra hc
        apply h
        intro x hx
        exact Finset.mem_filter.mpr ⟨hAT hx, fun hpx => hc ⟨x, hx, hpx⟩⟩
    by_cases hsub : A ⊆ S
    · have : ¬ ∃ x ∈ A, p ∣ x := fun h => (this.mp h) hsub
      simp [hsub, this]
    · have := this.mpr hsub
      simp [hsub, this]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have hTne : T.Nonempty := ⟨1, by rw [hT, Finset.mem_Icc]; omega⟩
  have hSne : S.Nonempty := ⟨1, by
    rw [hS, Finset.mem_filter, hT, Finset.mem_Icc]
    refine ⟨⟨le_refl _, by omega⟩, ?_⟩
    intro h
    have := Nat.le_of_dvd one_pos h
    omega⟩
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hfilter : T.powerset.filter (fun A => A ⊆ S) = S.powerset := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hST, h⟩⟩
  have e2 : ∑ A ∈ T.powerset, (if A ⊆ S then (-1 : ℤ) ^ A.card else 0) = 0 := by
    rw [← Finset.sum_filter, hfilter]
    exact Finset.sum_powerset_neg_one_pow_card_of_nonempty hSne
  rw [e2, Finset.sum_powerset_neg_one_pow_card_of_nonempty hTne]
  simp

end OMA.P_mo_354445

theorem OMA.solution : type_of% @OMA.S_mo_354445.main := by
  intro n
  classical
  have h1 : ∀ A ∈ (Finset.Icc 1 n).powerset,
      (-1 : ℤ) ^ A.card * ((∏ x ∈ A, x).primeFactors.card : ℤ) =
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        (-1 : ℤ) ^ A.card * (if ∃ x ∈ A, p ∣ x then 1 else 0) := by
    intro A hA
    rw [OMA.P_mo_354445.pf n A (Finset.mem_powerset.mp hA), Finset.card_filter,
      ← Finset.mul_sum]
    push_cast
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  have := Finset.mem_filter.mp hp
  exact OMA.P_mo_354445.key n p this.2 (Finset.mem_range.mp this.1)
