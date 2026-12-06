import OMAReductions.R_oeis_a177801_R1
import Mathlib.Tactic

namespace A177801H1

private lemma hevil_0 : OMA.S_oeis_a177801.Evil (Nat.nth Nat.Prime (67 + 0)) := by
  have hnth : Nat.nth Nat.Prime 67 = 337 := by
    rw [← show Nat.count Nat.Prime 337 = 67 from by decide +kernel]
    exact Nat.nth_count (by norm_num)
  change Even (Nat.digits 2 (Nat.nth Nat.Prime 67)).sum
  rw [hnth]
  exact ⟨2, by decide +kernel⟩

private lemma hevil_1 : OMA.S_oeis_a177801.Evil (Nat.nth Nat.Prime (67 + 1)) := by
  have hnth : Nat.nth Nat.Prime 68 = 347 := by
    rw [← show Nat.count Nat.Prime 347 = 68 from by decide +kernel]
    exact Nat.nth_count (by norm_num)
  change Even (Nat.digits 2 (Nat.nth Nat.Prime 68)).sum
  rw [hnth]
  exact ⟨3, by decide +kernel⟩

private lemma hevil_2 : OMA.S_oeis_a177801.Evil (Nat.nth Nat.Prime (67 + 2)) := by
  have hnth : Nat.nth Nat.Prime 69 = 349 := by
    rw [← show Nat.count Nat.Prime 349 = 69 from by decide +kernel]
    exact Nat.nth_count (by norm_num)
  change Even (Nat.digits 2 (Nat.nth Nat.Prime 69)).sum
  rw [hnth]
  exact ⟨3, by decide +kernel⟩

private lemma hevil_3 : OMA.S_oeis_a177801.Evil (Nat.nth Nat.Prime (67 + 3)) := by
  have hnth : Nat.nth Nat.Prime 70 = 353 := by
    rw [← show Nat.count Nat.Prime 353 = 70 from by decide +kernel]
    exact Nat.nth_count (by norm_num)
  change Even (Nat.digits 2 (Nat.nth Nat.Prime 70)).sum
  rw [hnth]
  exact ⟨2, by decide +kernel⟩

private lemma hevil_4 : OMA.S_oeis_a177801.Evil (Nat.nth Nat.Prime (67 + 4)) := by
  have hnth : Nat.nth Nat.Prime 71 = 359 := by
    rw [← show Nat.count Nat.Prime 359 = 71 from by decide +kernel]
    exact Nat.nth_count (by norm_num)
  change Even (Nat.digits 2 (Nat.nth Nat.Prime 71)).sum
  rw [hnth]
  exact ⟨3, by decide +kernel⟩

end A177801H1

theorem OMA.solution : OMA.R_oeis_a177801_R1.H1 := by
  intro L hL
  refine ⟨67, ?_⟩
  intro i hi
  have hi5 : i < 5 := by omega
  interval_cases i
  · exact A177801H1.hevil_0
  · exact A177801H1.hevil_1
  · exact A177801H1.hevil_2
  · exact A177801H1.hevil_3
  · exact A177801H1.hevil_4
