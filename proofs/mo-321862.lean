-- Credit: @longvvy
import OMAStatements.S_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨h1, h2⟩ := hn
    interval_cases n <;> norm_num
  · intro a ha b hb h
    simp only [Set.mem_Icc] at ha hb
    have h1 : a ≤ a ^ 2 := by nlinarith
    have h2 : b ≤ b ^ 2 := by nlinarith
    simp only at h
    zify [h1, h2] at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith
    · nlinarith
