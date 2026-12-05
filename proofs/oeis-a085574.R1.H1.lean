import OMAReductions.R_oeis_a085574_R1
import Mathlib

namespace OeisA085574R1H1

private def notPal (m : ℕ) : Bool :=
  let ds := Nat.digits 10 m
  ds.reverse != ds

private def okOne (n : ℕ) : Bool :=
  let m := n * (n + 1) * (n + 2)
  notPal m && notPal (m + 1)

private lemma c0 : (List.range 1000).all (fun j => okOne (109 + j)) = true := by decide +kernel
private lemma c1 : (List.range 1000).all (fun j => okOne (1109 + j)) = true := by decide +kernel
private lemma c2 : (List.range 1000).all (fun j => okOne (2109 + j)) = true := by decide +kernel
private lemma c3 : (List.range 1000).all (fun j => okOne (3109 + j)) = true := by decide +kernel
private lemma c4 : (List.range 892).all (fun j => okOne (4109 + j)) = true := by decide +kernel

private lemma okAll (n : ℕ) (h1 : 108 < n) (h2 : n ≤ 5000) : okOne n = true := by
  by_cases h0 : n < 1109
  · have := List.all_eq_true.mp c0 (n - 109) (List.mem_range.mpr (by omega))
    rwa [show 109 + (n - 109) = n by omega] at this
  · by_cases h1 : n < 2109
    · have := List.all_eq_true.mp c1 (n - 1109) (List.mem_range.mpr (by omega))
      rwa [show 1109 + (n - 1109) = n by omega] at this
    · by_cases h2 : n < 3109
      · have := List.all_eq_true.mp c2 (n - 2109) (List.mem_range.mpr (by omega))
        rwa [show 2109 + (n - 2109) = n by omega] at this
      · by_cases h3 : n < 4109
        · have := List.all_eq_true.mp c3 (n - 3109) (List.mem_range.mpr (by omega))
          rwa [show 3109 + (n - 3109) = n by omega] at this
        · have := List.all_eq_true.mp c4 (n - 4109) (List.mem_range.mpr (by omega))
          rwa [show 4109 + (n - 4109) = n by omega] at this


private lemma pal_big : OMA.S_oeis_a085574.IsPalindrome 1000000000001 := by
  unfold OMA.S_oeis_a085574.IsPalindrome
  decide +kernel

end OeisA085574R1H1

theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := by
  intro n h1 h2
  have h := OeisA085574R1H1.okAll n h1 h2
  simp only [OeisA085574R1H1.okOne, OeisA085574R1H1.notPal, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨h0, h1p⟩
  set m := n * (n + 1) * (n + 2)
  have hm_lt : m ≤ 1000000000001 := by
    have h12 : n * (n + 1) ≤ 5000 * 5001 := Nat.mul_le_mul h2 (by omega)
    have h123 : n * (n + 1) * (n + 2) ≤ 5000 * 5001 * 5002 := Nat.mul_le_mul h12 (by omega)
    omega
  set S := {k : ℕ | OMA.S_oeis_a085574.IsPalindrome (m + k)}
  have hne : S.Nonempty := by
    refine ⟨1000000000001 - m, ?_⟩
    simp only [S, Set.mem_ofPred_eq, show m + (1000000000001 - m) = 1000000000001 by omega]
    exact OeisA085574R1H1.pal_big
  have hmem : OMA.S_oeis_a085574.a n ∈ S := Nat.sInf_mem hne
  simp only [S, Set.mem_ofPred_eq, OMA.S_oeis_a085574.IsPalindrome] at hmem
  have hne0 : OMA.S_oeis_a085574.a n ≠ 0 := by
    intro hz; rw [hz, add_zero] at hmem; exact h0 hmem
  have hne1 : OMA.S_oeis_a085574.a n ≠ 1 := by
    intro ho; rw [ho] at hmem; exact h1p hmem
  omega
