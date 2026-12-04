import OMAStatements.S_mo_313576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  refine ⟨?_, ?_⟩
  · have h : (fun x : ℂ => 0 * x ^ d + x) = id := by
      funext x
      simp
    rw [h]
    exact Function.bijective_id
  · intro z hz
    have hdeg : ∀ y : ℂ,
        (Polynomial.C z * Polynomial.X ^ d + Polynomial.X - Polynomial.C y :
          Polynomial ℂ).natDegree = d := by
      intro y
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_C_mul_X_pow d z hz
      · rw [Polynomial.natDegree_C_mul_X_pow d z hz, Polynomial.natDegree_X]
        omega
    have hne : ∀ y : ℂ,
        (Polynomial.C z * Polynomial.X ^ d + Polynomial.X - Polynomial.C y :
          Polynomial ℂ) ≠ 0 := by
      intro y h
      have h2 := hdeg y
      rw [h, Polynomial.natDegree_zero] at h2
      omega
    have hset : ∀ y : ℂ, {x : ℂ | z * x ^ d + x = y} =
        ((Polynomial.C z * Polynomial.X ^ d + Polynomial.X - Polynomial.C y :
          Polynomial ℂ).roots.toFinset : Set ℂ) := by
      intro y
      ext x
      simp [Polynomial.mem_roots (hne y), sub_eq_zero]
    refine ⟨?_, ?_⟩
    · intro y
      rw [hset y, Set.ncard_coe_finset]
      calc (Polynomial.C z * Polynomial.X ^ d + Polynomial.X - Polynomial.C y :
              Polynomial ℂ).roots.toFinset.card
          ≤ Multiset.card (Polynomial.C z * Polynomial.X ^ d + Polynomial.X - Polynomial.C y :
              Polynomial ℂ).roots := Multiset.toFinset_card_le _
        _ ≤ (Polynomial.C z * Polynomial.X ^ d + Polynomial.X - Polynomial.C y :
              Polynomial ℂ).natDegree := Polynomial.card_roots' _
        _ = d := hdeg y
    · rw [hset 0, Set.ncard_coe_finset]
      have hnodup : (Polynomial.C z * Polynomial.X ^ d + Polynomial.X - Polynomial.C 0 :
          Polynomial ℂ).roots.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro x
        rw [Polynomial.count_roots]
        by_contra hcon
        have hlt : 1 < Polynomial.rootMultiplicity x
            (Polynomial.C z * Polynomial.X ^ d + Polynomial.X - Polynomial.C 0 :
              Polynomial ℂ) := by omega
        rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot (hne 0)] at hlt
        obtain ⟨h1, h2⟩ := hlt
        obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
        simp [Polynomial.IsRoot] at h1 h2
        have h3 : x * (z * x ^ (e + 1) + 1) = 0 := by
          rw [← h1]
          ring
        rcases mul_eq_zero.mp h3 with hx | hx
        · rw [hx] at h2
          simp at h2
        · have h4 : z * x ^ (e + 1) = -1 := by linear_combination hx
          have h5 : (e : ℂ) + 1 = 0 := by linear_combination (-1 : ℂ) * h2 + ((e : ℂ) + 2) * h4
          have h6 : ((e + 1 : ℕ) : ℂ) = 0 := by
            push_cast
            exact h5
          rw [Nat.cast_eq_zero] at h6
          omega
      rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree]
      exact hdeg 0
