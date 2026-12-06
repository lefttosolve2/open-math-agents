import OMAReductions.R_Green21_green_21_R1_H2_R1
import Mathlib

open Green21 in
theorem OMA.solution : OMA.R_Green21_green_21_R1_H2_R1.H1 := by
  rintro ⟨B, hB⟩
  refine ⟨fun k => max (B k) 1, fun k a hk hR => ?_⟩
  simp only [RadoCondition, not_exists, not_and] at hR
  have hne : ∀ i, a i ≠ 0 := fun i h => hR {i} (Finset.singleton_nonempty i) (by simp [h])
  have hnon : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  by_cases hp : ∃ i, 0 < a i
  · by_cases hn : ∃ j, a j < 0
    · obtain ⟨col, hcol⟩ := hB k a hk (fun I hI => hR I hI) hp hn
      have h1 : minColours a ≤ B k := by
        apply Nat.sInf_le
        exact ⟨col, hcol⟩
      exact h1.trans (le_max_left _ _)
    · push_neg at hn
      have h1 : minColours a ≤ 1 := by
        apply Nat.sInf_le
        refine ⟨fun _ => 0, fun x hx _ => ?_⟩
        have : 0 < ∑ i, a i * (x i : ℤ) := Finset.sum_pos
          (fun i _ => mul_pos (lt_of_le_of_ne (hn i) (Ne.symm (hne i))) (by exact_mod_cast hx i))
          hnon
        exact this.ne'
      exact h1.trans (le_max_right _ _)
  · push_neg at hp
    have h1 : minColours a ≤ 1 := by
      apply Nat.sInf_le
      refine ⟨fun _ => 0, fun x hx _ => ?_⟩
      have : ∑ i, a i * (x i : ℤ) < 0 := Finset.sum_neg
        (fun i _ => mul_neg_of_neg_of_pos (lt_of_le_of_ne (hp i) (hne i)) (by exact_mod_cast hx i))
        hnon
      exact this.ne
    exact h1.trans (le_max_right _ _)
