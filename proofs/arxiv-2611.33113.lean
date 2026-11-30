import OMAStatements.S_arxiv_2611_33113
import Mathlib

/-!
arxiv-2611.33113: reduction of a gap-free multidegree (arXiv 2611.33113, Lemma 4.5).

Write `M = a p`. Key claim: if some `a j > M`, then some `k ≠ p` has `a k = M`. Indeed
`b j = a j` (else `a j ≤ M`), so `b p < M < b j` and gap-freeness of `b` gives `b k = M`;
then `k ≠ p`, and `b k < a k` would force `a k ≤ M = b k`, so `a k = M`.
All four conclusions follow from the claim by case analysis.

AI-assisted (Claude). Credit @timlantin.
-/

open OMA.S_arxiv_2611_33113 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33113.main := by
  intro n a b p h2 ha hb hle hp hmax
  have L : ∀ j, a p < a j → ∃ k, k ≠ p ∧ a k = a p := by
    intro j hj
    have hbj : b j = a j := by
      by_contra h
      have := hmax j (lt_of_le_of_ne (hle j) h)
      omega
    obtain ⟨k, hk⟩ := hb p j (a p) (le_of_lt hp) (by omega)
    refine ⟨k, ?_, ?_⟩
    · intro h
      rw [h] at hk
      omega
    · by_contra h
      have h1 := hle k
      have := hmax k (by omega)
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    obtain ⟨j0, hj0⟩ : ∃ j : Fin n, j ≠ p := by
      by_cases h : p = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [h]
        simp [Fin.ext_iff]
      · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
    obtain ⟨k, hk, hk2⟩ := L j0 (hcon j0 hj0)
    have := hcon k hk
    omega
  · intro i j z hi hj
    have hi : a i.1 ≤ z := hi
    have hj : z ≤ a j.1 := hj
    obtain ⟨k, hk⟩ := ha i.1 j.1 z hi hj
    by_cases hkp : k = p
    · rw [hkp] at hk
      by_cases h1 : a j.1 = a p
      · exact ⟨j, show a j.1 = z by omega⟩
      · obtain ⟨k', hk', hk2⟩ := L j.1 (by omega)
        exact ⟨⟨k', hk'⟩, show a k' = z by omega⟩
    · exact ⟨⟨k, hkp⟩, hk⟩
  · intro i j z hi hj
    have hi : a i - (if i = p then 1 else 0) ≤ z := hi
    have hj : z ≤ a j - (if j = p then 1 else 0) := hj
    by_cases hz : z = a p - 1
    · refine ⟨p, ?_⟩
      show a p - (if p = p then 1 else 0) = z
      rw [if_pos rfl]
      omega
    · have hi' : a i ≤ z := by
        by_cases hip : i = p
        · rw [if_pos hip, hip] at hi
          rw [hip]
          omega
        · rw [if_neg hip] at hi
          omega
      have hj' : z ≤ a j := by
        split_ifs at hj <;> omega
      obtain ⟨k, hk⟩ := ha i j z hi' hj'
      by_cases hkp : k = p
      · rw [hkp] at hk
        have hjp : j ≠ p := by
          intro h
          rw [if_pos h, h] at hj
          omega
        rw [if_neg hjp] at hj
        by_cases h1 : a j = a p
        · refine ⟨j, ?_⟩
          show a j - (if j = p then 1 else 0) = z
          rw [if_neg hjp]
          omega
        · obtain ⟨k', hk', hk2⟩ := L j (by omega)
          refine ⟨k', ?_⟩
          show a k' - (if k' = p then 1 else 0) = z
          rw [if_neg hk']
          omega
      · refine ⟨k, ?_⟩
        show a k - (if k = p then 1 else 0) = z
        rw [if_neg hkp]
        omega
  · intro j
    have := hle j
    by_cases h : j = p
    · rw [if_pos h]
      rw [h] at this ⊢
      omega
    · rw [if_neg h]
      omega
