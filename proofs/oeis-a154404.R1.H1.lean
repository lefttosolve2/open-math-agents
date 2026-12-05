import OMAReductions.R_oeis_a154404_R1
import Mathlib

namespace OeisA154404R1H1

private def pArr : Array ℕ := #[0, 0, 0, 0, 0, 3, 3, 5, 5, 7, 7, 5, 5, 11, 11, 13, 13, 11, 3, 17, 17, 19, 19, 17, 17, 23, 23, 23, 13, 23, 23, 29, 29, 31, 31, 29, 29, 31, 23, 37, 37, 37, 37, 41, 41, 43, 43, 41, 5, 47, 47, 47, 37, 47, 11, 53, 53, 53, 43, 53, 17, 59, 59, 61, 61, 59, 23, 61, 53, 67, 67, 67, 29, 71, 71, 73, 73, 71, 71, 73, 37, 79, 79, 79, 41, 83, 83, 83, 73, 83, 47, 89, 89, 89, 79, 89, 53, 53, 83, 97, 97, 97, 59, 101, 101, 103, 103, 101, 101, 107, 107, 109, 109, 107, 71, 113, 113, 113, 103, 113, 113, 113, 107, 107, 109, 109, 83, 83, 113, 127, 127, 127, 89, 131, 131, 131, 3, 131, 5, 137, 137, 139, 139, 137, 101, 139, 131, 131, 131, 139, 107, 149, 149, 151, 151, 149, 113, 151, 151, 157, 157, 157, 29, 157, 149, 163, 163, 163, 163, 167, 167, 167, 157, 167, 131, 173, 173, 173, 163, 173, 137, 179, 179, 181, 181, 179, 53, 181, 173, 173, 173, 181, 149, 191, 191, 193, 193, 191, 191, 197, 197]
private def sArr : Array ℕ := #[0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 4, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 4, 2, 3, 2, 3, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 5, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 2, 2, 2, 2, 2, 3, 4, 2, 2, 3, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 5, 2, 2, 2, 2, 2, 2, 3, 2, 2]
private def tArr : Array ℕ := #[0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2, 3, 3, 1, 2, 1, 2, 3, 4, 1, 2, 1, 2, 3, 3, 1, 2, 2, 4, 3, 3, 1, 2, 1, 2, 3, 3, 3, 4, 1, 2, 2, 2, 1, 2, 1, 2, 3, 5, 1, 2, 2, 4, 3, 5, 1, 2, 2, 4, 3, 5, 1, 2, 1, 2, 3, 5, 3, 4, 1, 2, 2, 5, 1, 2, 1, 2, 3, 3, 3, 5, 1, 2, 2, 5, 1, 2, 2, 4, 3, 5, 1, 2, 2, 4, 3, 5, 5, 4, 1, 2, 2, 5, 1, 2, 1, 2, 3, 3, 1, 2, 1, 2, 3, 5, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4, 4, 5, 5, 4, 1, 2, 2, 5, 1, 2, 2, 6, 3, 6, 1, 2, 1, 2, 3, 5, 3, 4, 4, 4, 3, 5, 1, 2, 1, 2, 3, 5, 3, 3, 1, 2, 2, 6, 3, 4, 1, 2, 2, 2, 1, 2, 2, 4, 3, 5, 1, 2, 2, 4, 3, 5, 1, 2, 1, 2, 3, 6, 3, 4, 4, 4, 3, 5, 1, 2, 1, 2, 3, 3, 1, 2]

private def fibList : List ℕ := [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233]
private def catList : List ℕ := [1, 1, 2, 5, 14, 42, 132]

private lemma fibList_eq (s : ℕ) (hs : s < 14) : fibList.getD s 0 = Nat.fib s := by
  interval_cases s <;> decide

private lemma catList_eq (t : ℕ) (ht : t < 7) : catList.getD t 0 = catalan t := by
  interval_cases t <;> (rw [catalan_eq_centralBinom_div, Nat.centralBinom]; decide)

private lemma okAll : (List.range 201).all (fun n =>
    if n ≤ 4 then true
    else
      let p := pArr[n]!
      let s := sArr[n]!
      let t := tArr[n]!
      decide (p.Prime) && (p % 2 == 1) && decide (2 ≤ s) && decide (s < 14) &&
      decide (1 ≤ t) && decide (t < 7) &&
      decide (p + fibList.getD s 0 + catList.getD t 0 = n)) = true := by
  decide +kernel

end OeisA154404R1H1

theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  intro n hle hgt
  have h := List.all_eq_true.mp OeisA154404R1H1.okAll n (List.mem_range.mpr (by omega))
  have hc : ¬ (n ≤ 4) := by omega
  simp only [hc, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hp, hodd⟩, hs2⟩, hs14⟩, ht1⟩, ht7⟩, heq⟩
  set p := OeisA154404R1H1.pArr[n]!
  set s := OeisA154404R1H1.sArr[n]!
  set t := OeisA154404R1H1.tArr[n]!
  rw [OeisA154404R1H1.fibList_eq s hs14, OeisA154404R1H1.catList_eq t ht7] at heq
  unfold OMA.S_oeis_a154404.a
  refine Finset.card_pos.mpr ⟨(p, s, t), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  have hsle : s ≤ n + 1 := by
    have : s ≤ Nat.fib s + 2 := by interval_cases s <;> decide
    omega
  have htle : t ≤ n := by
    have : t ≤ catalan t := by
      rw [← OeisA154404R1H1.catList_eq t ht7]
      interval_cases t <;> decide
    omega
  exact ⟨⟨by omega, ⟨hs2, hsle⟩, ⟨ht1, htle⟩⟩, hp, Nat.odd_iff.mpr hodd, heq⟩
