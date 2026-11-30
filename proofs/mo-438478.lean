import OMAStatements.S_mo_438478
import Mathlib

namespace OMA.P438478

/-- All partitions of `n` with parts at most `m` (fuel `f`). -/
def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m => if n = 0 then [[]] else
      (List.range m).flatMap (fun k => if k + 1 ≤ n then
        (gen f (n - (k + 1)) (k + 1)).map ((k + 1) :: ·) else [])

theorem complete : ∀ f n m (l : List ℕ), n ≤ f → l.Pairwise (· ≥ ·) → (∀ x ∈ l, 0 < x) →
    l.sum = n → (∀ x ∈ l, x ≤ m) → l ∈ gen f n m := by
  intro f
  induction f with
  | zero =>
    intro n m l hf hp hpos hs hm
    have hn : n = 0 := by omega
    subst hn
    cases l with
    | nil => simp [gen]
    | cons a t =>
      have := hpos a (by simp)
      simp at hs
      omega
  | succ f ih =>
    intro n m l hf hp hpos hs hm
    cases l with
    | nil =>
      simp at hs
      subst hs
      simp [gen]
    | cons a t =>
      have ha := hpos a (by simp)
      have ham := hm a (by simp)
      simp only [List.sum_cons] at hs
      rw [List.pairwise_cons] at hp
      have hn : n ≠ 0 := by omega
      simp only [gen, hn, if_false, List.mem_flatMap, List.mem_range]
      refine ⟨a - 1, by omega, ?_⟩
      have e : a - 1 + 1 = a := by omega
      rw [e, if_pos (by omega), List.mem_map]
      exact ⟨t, ih (n - a) a t (by omega) hp.2 (fun x hx => hpos x (by simp [hx])) (by omega)
        (fun x hx => hp.1 x hx), rfl⟩

theorem key (n : ℕ) (l : List ℕ) (h : OMA.S_mo_438478.IsPartition n l) : l ∈ gen n n n :=
  complete n n n l le_rfl h.1 h.2.1 h.2.2 (fun x hx => h.2.2 ▸ List.le_sum_of_mem hx)

end OMA.P438478

open OMA.S_mo_438478 in
theorem OMA.solution : type_of% @OMA.S_mo_438478.main := by
  refine ⟨fun l h => ?_, fun l h => ?_, fun l h => ?_⟩
  · have c : ∀ l ∈ OMA.P438478.gen 12 12 12,
        ((hookDim l = 3696 ↔ l = [6, 3, 1, 1, 1] ∨ l = [5, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 7392) := by
      decide +kernel
    exact c l (OMA.P438478.key 12 l h)
  · have c : ∀ l ∈ OMA.P438478.gen 13 13 13,
        ((hookDim l = 6864 ↔ l = [7, 4, 1, 1] ∨ l = [4, 2, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 13728) := by
      decide +kernel
    exact c l (OMA.P438478.key 13 l h)
  · have c : ∀ l ∈ OMA.P438478.gen 15 15 15,
        ((hookDim l = 32032 ↔ l = [8, 5, 2] ∨ l = [3, 3, 2, 2, 2, 1, 1, 1]) ∧
          hookDim l ≠ 64064) := by
      decide +kernel
    exact c l (OMA.P438478.key 15 l h)
