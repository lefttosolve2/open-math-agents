import OMAStatements.S_oeis_a324863
import Mathlib.Tactic.NormNum.Prime

namespace DisproofA324863
open OMA.S_oeis_a324863

private lemma le_foldl_max (l : List Nat) (acc : Nat) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private lemma mem_le_foldl_max (l : List Nat) (acc x : Nat) (hx : x ∈ l) : x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) (le_foldl_max _ _)
    · exact ih _ hx

private lemma pf_eq (n : Nat) (l : List Nat) (hp : l.prod = n) (hpr : ∀ p ∈ l, p.Prime)
    (hs : l.Pairwise (· ≤ ·)) : n.primeFactorsList = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (Nat.primeFactorsList_sorted n).pairwise hs (Nat.primeFactorsList_unique hp hpr).symm

private lemma pf_13 : (13 : Nat).primeFactorsList = [13] := pf_eq 13 [13] rfl (by simp; norm_num) (by simp)
private lemma pf_169 : (169 : Nat).primeFactorsList = [13, 13] := pf_eq 169 [13, 13] rfl (by simp; norm_num) (by simp)
private lemma pf_2197 : (2197 : Nat).primeFactorsList = [13, 13, 13] := pf_eq 2197 [13, 13, 13] rfl (by simp; norm_num) (by simp)
private lemma pf_28561 : (28561 : Nat).primeFactorsList = [13, 13, 13, 13] := pf_eq 28561 [13, 13, 13, 13] rfl (by simp; norm_num) (by simp)
private lemma pf_57122 : (57122 : Nat).primeFactorsList = [2, 13, 13, 13, 13] :=
  pf_eq 57122 [2, 13, 13, 13, 13] rfl (by simp; exact ⟨by norm_num, by norm_num⟩) (by simp)

private lemma pi2 : primeIndex 2 = 0 := by decide
private lemma pi13 : primeIndex 13 = 5 := by decide

private lemma mask_57122 : mask 57122 = 993 := by
  unfold mask; rw [pf_57122]; simp only [encodeFactors, pi2, pi13]
  have h961 : 2 ^ 0 + 2 * (2 ^ 5 + 2 * (2 ^ 5 + 2 * (2 ^ 5 + 2 * (2 ^ 5 + 2 * 0)))) = 961 := rfl
  rw [h961]
  have h1 : List.range 961 = List.range 640 ++ (List.range 321).map (640 + ·) :=
    (congrArg List.range (show 961 = 640 + 321 from rfl)).trans List.range_add
  have h2 : List.range 640 = List.range 320 ++ (List.range 320).map (320 + ·) :=
    (congrArg List.range (show 640 = 320 + 320 from rfl)).trans List.range_add
  rw [h1, h2, List.filter_append, List.filter_append, List.sum_append, List.sum_append]; decide

private lemma mask_2197 : mask 2197 = 504 := by
  unfold mask; rw [pf_2197]; simp only [encodeFactors, pi13]; decide

private lemma mask_28561 : mask 28561 = 1512 := by
  unfold mask; rw [pf_28561]; simp only [encodeFactors, pi13]; decide

private lemma transform_28561 : transform 28561 = mask 2197 ^^^ mask 28561 := by
  unfold transform divisorList
  rw [pf_28561, show (factorProducts [13, 13, 13, 13]).eraseDups = [1, 13, 169, 2197, 28561] from rfl]
  simp [show (28561 / 1 : Nat) = 28561 from rfl, show (28561 / 13 : Nat) = 2197 from rfl,
    show (28561 / 169 : Nat) = 169 from rfl, show (28561 / 2197 : Nat) = 13 from rfl,
    show (28561 / 28561 : Nat) = 1 from rfl,
    pf_28561, pf_2197, pf_169, pf_13, Nat.primeFactorsList_one]

private lemma mem_div : 28561 ∈ divisorList 57122 := by
  unfold divisorList; rw [pf_57122, List.mem_eraseDups]; simp [factorProducts]

end DisproofA324863

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a324863.main) := by
  intro h
  have h5 := h 57122 (by decide)
  have hle := DisproofA324863.mem_le_foldl_max _ 0 _
    (List.mem_map_of_mem (f := fun d => OMA.S_oeis_a324863.bitLength (OMA.S_oeis_a324863.transform d))
      DisproofA324863.mem_div)
  rw [DisproofA324863.mask_57122] at h5
  rw [DisproofA324863.transform_28561, DisproofA324863.mask_2197, DisproofA324863.mask_28561] at hle
  have h1 : OMA.S_oeis_a324863.bitLength 993 = 10 := by decide
  have h2 : OMA.S_oeis_a324863.bitLength (504 ^^^ 1512) = 11 := by decide
  omega
