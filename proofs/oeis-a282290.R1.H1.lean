import OMAReductions.R_oeis_a282290_R1
import Mathlib

/-!
# Step H1 of reduction oeis-a282290.R1

For every `n` with `8 < n ≤ 200`, some proper prime power `u ∈ {4, 8, 9, 16, 25}` with `u ≤ n`
leaves a squarefree remainder `n - u > 1`. The squarefreeness check is a structurally recursive
trial-division scan, proved sound once and then evaluated by the kernel.
-/

namespace OMA.R_oeis_a282290_R1_Proof

open OMA.S_oeis_a282290

/-- Trial scan: returns `false` as soon as some `d` with `d * d ≤ m` satisfies `P d`. -/
private def scan (P : ℕ → Bool) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if m < d * d then true else if P d then false else scan P m fuel (d + 1)

private lemma scan_false (P : ℕ → Bool) (m q : ℕ) (hq : q * q ≤ m) (hPq : P q = true) :
    ∀ fuel d, d ≤ q → q < d + fuel → scan P m fuel d = false := by
  intro fuel
  induction fuel with
  | zero => intro d hd hlt; omega
  | succ fuel ih =>
    intro d hd hlt
    have hdd : d * d ≤ q * q := Nat.mul_le_mul hd hd
    have hnot : ¬ m < d * d := by omega
    simp only [scan, hnot, ↓reduceIte]
    by_cases hP : P d = true
    · simp [hP]
    · have hne : d ≠ q := fun h => hP (h ▸ hPq)
      simp only [hP, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega) (by omega)

/-- Squarefreeness test for numbers greater than one. -/
private def isSqfB (v : ℕ) : Bool :=
  decide (1 < v) && scan (fun d => v % (d * d) == 0) v v 2

private lemma isSqfB_sound {v : ℕ} (h : isSqfB v = true) : IsSquarefreeGtOne v := by
  simp only [isSqfB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hscan⟩ := h
  refine ⟨hv, Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdvd => ?_⟩
  have hp2 := hp.two_le
  have hle : p * p ≤ v := Nat.le_of_dvd (by omega) hdvd
  have hP : (fun d => v % (d * d) == 0) p = true := by
    simp [Nat.mod_eq_zero_of_dvd hdvd]
  have hpv : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
  have := scan_false (fun d => v % (d * d) == 0) v p hle hP v 2 hp2 (by omega)
  rw [hscan] at this
  exact absurd this (by decide)

private lemma proper_4 : IsProperPrimePow 4 :=
  ⟨⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩, by norm_num⟩

private lemma proper_8 : IsProperPrimePow 8 :=
  ⟨⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩, by norm_num⟩

private lemma proper_9 : IsProperPrimePow 9 :=
  ⟨⟨3, 2, Nat.prime_three.prime, by norm_num, by norm_num⟩, by norm_num⟩

private lemma proper_16 : IsProperPrimePow 16 :=
  ⟨⟨2, 4, Nat.prime_two.prime, by norm_num, by norm_num⟩, by norm_num⟩

private lemma proper_25 : IsProperPrimePow 25 :=
  ⟨⟨5, 2, Nat.prime_five.prime, by norm_num, by norm_num⟩, by norm_num⟩

private def hasW (n : ℕ) : Bool :=
  [4, 8, 9, 16, 25].any fun u => decide (u ≤ n) && isSqfB (n - u)

private lemma checkAll : (List.range 192).all (fun i => hasW (i + 9)) = true := by
  decide +kernel

private lemma hasW_sound {n : ℕ} (h : hasW n = true) : 0 < a n := by
  simp only [hasW, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u, hu, hle, hsq⟩ := h
  have hprop : IsProperPrimePow u := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    exacts [proper_4, proper_8, proper_9, proper_16, proper_25]
  unfold a
  rw [Finset.card_pos]
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprop, isSqfB_sound hsq⟩⟩

end OMA.R_oeis_a282290_R1_Proof

open OMA.R_oeis_a282290_R1_Proof

theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := by
  intro n hle hgt
  have hmem : n - 9 ∈ List.range 192 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checkAll (n - 9) hmem
  rw [Nat.sub_add_cancel (by omega : 9 ≤ n)] at h
  exact hasW_sound h
