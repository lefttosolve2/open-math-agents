import OMAStatements.S_mo_410630
import Mathlib

/-!
All three alternatives fail, so the disjunction is false.

On the integers, take multiplication by 2 in grade 0, multiplication by -1 in grade 1 and zero
above. Axiom A6 holds (the only fixed point of the grade-0 map is 0), yet 1 = 0 + 1 is a second
decomposition of 1 into grade parts, so uniqueness fails.

On the integers again, take the identity in grade 1 and zero in every other grade. Axiom A6 and
uniqueness hold, but 1 is not of grade 0, and 1 is a nonzero element of grade 1 that satisfies
the scalar identities.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  intro h
  obtain ⟨g1, g1_zero, g1_one, g1_ge⟩ : ∃ g1 : ℕ → ℤ →+ ℤ, (∀ A : ℤ, g1 0 A = 2 * A) ∧
      (∀ A : ℤ, g1 1 A = -A) ∧ (∀ r : ℕ, 2 ≤ r → ∀ A : ℤ, g1 r A = 0) :=
    ⟨fun r => AddMonoidHom.mulLeft (if r = 0 then 2 else if r = 1 then -1 else 0),
      fun A => by simp, fun A => by simp, fun r hr A => by
        have h0 : r ≠ 0 := by omega
        have h1 : r ≠ 1 := by omega
        simp [h0, h1]⟩
  obtain ⟨g2, g2_one, g2_ne⟩ : ∃ g2 : ℕ → ℤ →+ ℤ, (∀ A : ℤ, g2 1 A = A) ∧
      (∀ r : ℕ, r ≠ 1 → ∀ A : ℤ, g2 r A = 0) :=
    ⟨fun r => if r = 1 then AddMonoidHom.id ℤ else 0, fun A => by simp,
      fun r hr A => by simp [hr]⟩
  have hA1 : OMA.S_mo_410630.A6 ℤ g1 := by
    refine ⟨fun A => ⟨2, fun r hr => g1_ge r hr A⟩, ?_, ?_⟩
    · intro A N hN
      by_cases h2 : 2 ≤ N
      · have hsum : ∑ r ∈ Finset.range N, g1 r A = ∑ r ∈ Finset.range 2, g1 r A :=
          (Finset.sum_subset (Finset.range_mono h2)
            (fun r _ hr => g1_ge r (by have h3 := Finset.mem_range.not.mp hr; omega) A)).symm
        rw [hsum]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g1_zero, g1_one]
        omega
      · have hA : A = 0 := by
          have h1 := hN 1 (by omega)
          rw [g1_one] at h1
          omega
        subst hA
        simp
    · intro lam hlam A r
      have h0 : lam = 0 := by
        rw [g1_zero] at hlam
        omega
      subst h0
      simp
  have hnU : ¬ OMA.S_mo_410630.Unique ℤ g1 := by
    intro hU
    have hB : ∀ r : ℕ, (if r = 1 then (1 : ℤ) else 0) ∈ OMA.S_mo_410630.Grade ℤ g1 r := by
      intro r
      by_cases hr : r = 1
      · subst hr
        exact ⟨-1, by simp [g1_one]⟩
      · rw [if_neg hr]
        exact ⟨0, map_zero _⟩
    have h0 := hU 1 2 (fun r => if r = 1 then 1 else 0) hB
      (by simp) 0 (by norm_num)
    simp [g1_zero] at h0
  have hA2 : OMA.S_mo_410630.A6 ℤ g2 := by
    refine ⟨fun A => ⟨2, fun r hr => g2_ne r (by omega) A⟩, ?_, ?_⟩
    · intro A N hN
      by_cases h1 : 1 < N
      · have hsum : ∑ r ∈ Finset.range N, g2 r A = g2 1 A :=
          Finset.sum_eq_single 1 (fun r _ hr => g2_ne r hr A)
            (fun hn => absurd (Finset.mem_range.mpr h1) hn)
        rw [hsum, g2_one]
      · have hA : A = 0 := by
          have h2 := hN 1 (by omega)
          rwa [g2_one] at h2
        subst hA
        simp
    · intro lam hlam A r
      have h0 : lam = 0 := by
        rw [g2_ne 0 (by norm_num)] at hlam
        exact hlam.symm
      subst h0
      simp
  have hU2 : OMA.S_mo_410630.Unique ℤ g2 := by
    intro A N B hB hA r hr
    have hB0 : ∀ s : ℕ, s ≠ 1 → B s = 0 := by
      intro s hs
      obtain ⟨x, hx⟩ := hB s
      rw [← hx, g2_ne s hs]
    by_cases h1 : r = 1
    · subst h1
      have hsum : ∑ s ∈ Finset.range N, B s = B 1 :=
        Finset.sum_eq_single 1 (fun s _ hs => hB0 s hs)
          (fun hn => absurd (Finset.mem_range.mpr hr) hn)
      rw [g2_one, hA, hsum]
    · rw [hB0 r h1, g2_ne r h1]
  rcases h with h1 | h2 | h3
  · exact hnU (h1 ℤ g1 hA1)
  · obtain ⟨x, hx⟩ := h2 ℤ g2 hA2 hU2
    rw [g2_ne 0 (by norm_num)] at hx
    exact zero_ne_one hx
  · have h4 := h3 ℤ g2 hA2 hU2 1 one_ne_zero 1 ⟨1, g2_one 1⟩ (fun A s => by simp)
    exact one_ne_zero h4
