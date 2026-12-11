import OMAReductions.R_oeis_a402275_R1

-- LocalSymmetry, OpenAI Codex gpt-6.2-astra. The cluster 331 to 467
-- comes from gawydion's reduction and YevhenDiachenko0's incumbent.
-- Translate its first 112 units and retain a subsequence with gaps at most ten.
private def offsets : List ℕ := [0,6,16,22,28,36,42,52,58,66,70,78,88,90,100,108,112]

theorem OMA.solution : OMA.R_oeis_a402275_R1.H1 := by
  refine ⟨offsets, 0, 112, rfl, rfl, by decide, ?_, ?_, by decide⟩
  · intro p hp
    by_cases h : p < 114
    · have table : ∀ q : Fin 114, q.val.Prime → ∃ r : Fin q.val,
          ∀ x ∈ offsets, x % q.val ≠ r.val := by decide +kernel
      obtain ⟨r, hr⟩ := table ⟨p, h⟩ hp
      exact ⟨r.val, r.isLt, hr⟩
    · refine ⟨113, by omega, fun x hx => ?_⟩
      have bounds : ∀ y ∈ offsets, y < 113 := by decide
      have := bounds x hx
      rw [Nat.mod_eq_of_lt (by omega : x < p)]
      omega
  · intro i hi
    have gaps : ∀ j : Fin 16, offsets[j.val+1]! - offsets[j.val]! ≤ 10 := by decide
    have hi' : i < 16 := by change i + 1 < 17 at hi; omega
    simpa only [getElem!_pos, hi, show i < offsets.length by omega] using gaps ⟨i, hi'⟩
