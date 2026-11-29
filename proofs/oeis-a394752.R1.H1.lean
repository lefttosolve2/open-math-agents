import OMAReductions.R_oeis_a394752_R1
import Mathlib

namespace A394752Grundy

open OMA.S_oeis_a394752

private def tblL : List ℕ :=
  [
    0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 1, 1, 5, 6, 3, 3, 2, 2, 1, 1, 0, 8, 7, 7, 2,
    5, 5, 4, 0, 1, 1, 2, 2, 8, 8, 4, 5, 5, 6, 6, 7, 7, 2, 8, 1, 1, 11, 10, 7, 6,
    6, 5, 5, 4, 4, 11, 11, 2, 2, 8, 8, 4, 5, 5, 2, 6, 7, 7, 8, 5, 1, 1, 2, 10, 7,
    6, 8, 1, 1, 4, 14, 11, 11, 6, 1, 1, 0, 4, 11, 11, 2, 6, 12, 12, 16, 1, 11, 10, 2, 18,
    16, 8, 12, 5, 5, 15, 14, 19, 20, 8, 1, 1, 16, 16, 11, 2, 18, 20, 12, 4, 24, 1, 11, 2, 26,
    19, 8, 8, 1, 17, 16, 6, 7, 7, 12, 8, 8, 16, 10, 11, 11, 15, 18, 5, 5, 4, 23, 15, 11, 25,
    30, 9, 8, 8, 5, 11, 2, 30, 23, 20, 8, 8, 25, 29, 2, 10, 11, 32, 8, 1, 29, 20, 20, 6, 11,
    26, 1, 1, 8, 8, 11, 11, 15, 26, 23, 12, 8, 8, 15, 10, 2, 11, 23, 8, 8, 12, 20, 25, 7, 11,
    22, 12, 1, 25, 16, 24, 2, 11, 32, 23, 4, 12, 12, 34, 15, 6, 23, 23, 19, 8, 8, 20, 6, 6, 14,
    15, 32, 5, 5, 20, 20, 19, 11, 11, 26, 5, 13, 13, 20, 7, 6, 11, 23, 9, 16, 8, 2, 11, 34, 20,
    23, 4, 5, 5, 34, 16, 10, 11, 11, 32, 33, 8, 12, 20, 7, 6, 6, 19, 5, 9, 8, 8, 16, 3, 26,
    26, 23, 20, 5, 5, 29, 2, 26, 11, 11, 5, 0]

private def tbl (n : ℕ) : ℕ := tblL.getD n 0

private def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (([1, 3] : List ℕ).product (List.range n)).filter (fun p => decide (1 ≤ p.2 ∧ p.1 + p.2 < n))

private def val (n : ℕ) (p : ℕ × ℕ) : ℕ := tbl p.2 ^^^ tbl (n - p.1 - p.2)

private def check (n : ℕ) : Bool :=
  (List.range (tbl n)).all (fun m => (pairs n).any (fun p => val n p == m)) &&
    (pairs n).all (fun p => val n p != tbl n)

private theorem mex_eq (s : Finset ℕ) (v : ℕ) (hv : v ∉ s) (hlt : ∀ m < v, m ∈ s) : mex s = v := by
  unfold mex
  rw [Nat.find_eq_iff]
  exact ⟨hv, fun m hm => not_not.2 (hlt m hm)⟩

private theorem mem_pairs (n : ℕ) (p : ℕ × ℕ) : p ∈ pairs n ↔
    p ∈ ((({1, 3} : Finset ℕ) ×ˢ Finset.range n).filter (fun p => 1 ≤ p.2 ∧ p.1 + p.2 < n)) := by
  rcases p with ⟨a, b⟩
  simp [pairs]

private theorem step (n : ℕ) (hc : check n = true) (ih : ∀ a < n, G a = tbl a) : G n = tbl n := by
  have himg : ((({1, 3} : Finset ℕ) ×ˢ Finset.range n).filter
      (fun p => 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
      (fun p => (fun a => if a < n then G a else 0) p.2 ^^^
        (fun a => if a < n then G a else 0) (n - p.1 - p.2)) =
      ((({1, 3} : Finset ℕ) ×ˢ Finset.range n).filter
      (fun p => 1 ≤ p.2 ∧ p.1 + p.2 < n)).image (val n) := by
    apply Finset.image_congr
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    have h1 : p.2 < n := by omega
    have h2 : n - p.1 - p.2 < n := by omega
    simp only [h1, h2, if_true]
    rw [ih _ h1, ih _ h2]
    rfl
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne,
    List.mem_range] at hc
  obtain ⟨hlt, hne⟩ := hc
  rw [G]
  refine (congrArg mex himg).trans (mex_eq _ _ ?_ ?_)
  · rw [Finset.mem_image]
    rintro ⟨p, hp, hpv⟩
    exact hne p ((mem_pairs n p).2 hp) hpv
  · intro m hm
    obtain ⟨p, hp, hpv⟩ := hlt m hm
    exact Finset.mem_image.2 ⟨p, (mem_pairs n p).1 hp, hpv⟩

private theorem all_checks : ∀ n < 287, check n = true := by decide +kernel

private theorem G_eq : ∀ n, n < 287 → G n = tbl n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    exact step n (all_checks n hn) (fun a ha => ih a ha (by omega))

end A394752Grundy

open A394752Grundy in
theorem OMA.solution : OMA.R_oeis_a394752_R1.H1 := by
  unfold OMA.R_oeis_a394752_R1.H1
  rw [G_eq 286 (by norm_num)]
  decide +kernel
