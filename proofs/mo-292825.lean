import OMAStatements.S_mo_292825
import Mathlib

namespace OMA.P292825

lemma bu_sub (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n) :
    S.biUnion Nat.divisors ⊆ Finset.Icc 1 n := by
  intro d hd
  rw [Finset.mem_biUnion] at hd
  obtain ⟨s, hs, hds⟩ := hd
  have hs' := Finset.mem_Icc.mp (hS hs)
  have h1 := Nat.divisor_le hds
  have h2 := Nat.pos_of_mem_divisors hds
  exact Finset.mem_Icc.mpr ⟨h2, by omega⟩

lemma cover (n m : ℕ) (hm : m ∈ Finset.Icc 1 n) :
    m ∈ (Finset.Ioc (n / 2) n).biUnion Nat.divisors := by
  have hm' := Finset.mem_Icc.mp hm
  rw [Finset.mem_biUnion]
  by_cases h : n / 2 < m
  · exact ⟨m, Finset.mem_Ioc.mpr ⟨h, hm'.2⟩, Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩⟩
  · have hq1 : m * (n / m) ≤ n := Nat.mul_div_le n m
    have hq2 : n < m * (n / m) + m := by
      have := Nat.mod_lt n (show 0 < m by omega)
      have := Nat.div_add_mod n m
      omega
    refine ⟨m * (n / m), Finset.mem_Ioc.mpr ⟨by omega, hq1⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, by omega⟩⟩

end OMA.P292825

open OMA.P292825 in
theorem OMA.solution : type_of% @OMA.S_mo_292825.main := by
  intro n k hn
  constructor
  · intro h
    obtain ⟨S, hS, hSe⟩ := Finset.exists_mem_eq_sup
      ((Finset.Icc 1 n).powerset.filter (fun S => S.card ≤ k)) ⟨∅, by simp⟩
      (fun S => (S.biUnion Nat.divisors).card)
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hS1, hS2⟩ := hS
    rw [h] at hSe
    have hsub := bu_sub n S hS1
    have heq : S.biUnion Nat.divisors = Finset.Icc 1 n :=
      Finset.eq_of_subset_of_card_le hsub (by rw [← hSe]; simp)
    have hI : Finset.Ioc (n / 2) n ⊆ S := by
      intro m hm
      have hm1 := Finset.mem_Ioc.mp hm
      have : m ∈ S.biUnion Nat.divisors := by
        rw [heq]; exact Finset.mem_Icc.mpr ⟨by omega, hm1.2⟩
      rw [Finset.mem_biUnion] at this
      obtain ⟨s, hs, hms⟩ := this
      obtain ⟨c, hc⟩ := Nat.mem_divisors.mp hms |>.1
      have hs' := Finset.mem_Icc.mp (hS1 hs)
      have hc1 : c = 1 := by
        rcases c with _ | _ | c
        · simp at hc; omega
        · rfl
        · have h3 : m * 2 ≤ m * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      subst hc1
      simpa [hc] using hs
    have := Finset.card_le_card hI
    simp at this
    omega
  · intro hk
    apply le_antisymm
    · apply Finset.sup_le
      intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have := Finset.card_le_card (bu_sub n S hS.1)
      simpa using this
    · have hmem : Finset.Ioc (n / 2) n ∈
          (Finset.Icc 1 n).powerset.filter (fun S => S.card ≤ k) := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_⟩
        · intro m hm
          have := Finset.mem_Ioc.mp hm
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        · simp; omega
      refine le_trans ?_ (Finset.le_sup (f := fun S => (S.biUnion Nat.divisors).card) hmem)
      have : Finset.Icc 1 n ⊆ (Finset.Ioc (n / 2) n).biUnion Nat.divisors :=
        fun m hm => cover n m hm
      have := Finset.card_le_card this
      simpa using this
