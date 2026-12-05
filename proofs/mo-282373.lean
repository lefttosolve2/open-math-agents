import OMAStatements.S_mo_282373
import Mathlib

namespace MO282373

open Ordinal ZFSet OMA.S_mo_282373

lemma tower_trans (a : Ordinal) (n : ℕ) : (tower a n).IsTransitive := by
  induction n with
  | zero => exact (isOrdinal_toZFSet a).isTransitive
  | succ n ih => exact ih.powerset

lemma tower_succ (a : Ordinal) (n : ℕ) : tower a n ⊆ tower a (n + 1) := by
  intro y hy
  exact ZFSet.mem_powerset.2 ((tower_trans a n).subset_of_mem hy)

lemma tower_mono_n (a : Ordinal) {n m : ℕ} (h : n ≤ m) : tower a n ⊆ tower a m := by
  induction h with
  | refl => exact fun _ hz => hz
  | step _ ih => exact fun z hz => tower_succ a _ (ih hz)

lemma tower_mono_a {a b : Ordinal} (h : a ≤ b) (n : ℕ) : tower a n ⊆ tower b n := by
  induction n with
  | zero => exact toZFSet_subset_toZFSet_iff.2 h
  | succ n ih =>
    intro y hy
    exact ZFSet.mem_powerset.2 (fun z hz => ih (ZFSet.mem_powerset.1 hy hz))

lemma G_tower (a : Ordinal) (n : ℕ) : G (tower a n) := by
  induction n with
  | zero => exact G.ord a
  | succ n ih => exact G.power ih

end MO282373

open MO282373 Ordinal ZFSet OMA.S_mo_282373 in
theorem OMA.solution : type_of% @OMA.S_mo_282373.main := by
  intro x
  constructor
  · intro hx
    induction hx with
    | ord a => exact ⟨a, 0, fun _ hz => hz⟩
    | @pair x y _ _ ihx ihy =>
      obtain ⟨a, n, hx⟩ := ihx
      obtain ⟨b, m, hy⟩ := ihy
      have hx' : x ⊆ tower (max a b) (max n m) := fun z hz =>
        tower_mono_a (le_max_left a b) _ (tower_mono_n a (le_max_left n m) (hx hz))
      have hy' : y ⊆ tower (max a b) (max n m) := fun z hz =>
        tower_mono_a (le_max_right a b) _ (tower_mono_n b (le_max_right n m) (hy hz))
      refine ⟨max a b, max n m + 1, fun z hz => ?_⟩
      rcases ZFSet.mem_pair.1 hz with rfl | rfl
      · exact ZFSet.mem_powerset.2 hx'
      · exact ZFSet.mem_powerset.2 hy'
    | @union x _ ih =>
      obtain ⟨a, n, hx⟩ := ih
      refine ⟨a, n, fun z hz => ?_⟩
      obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.1 hz
      exact (tower_trans a n).subset_of_mem (hx hy) hzy
    | @sub x y _ hyx ih =>
      obtain ⟨a, n, hx⟩ := ih
      exact ⟨a, n, fun z hz => hx (hyx hz)⟩
    | @power x _ ih =>
      obtain ⟨a, n, hx⟩ := ih
      refine ⟨a, n + 1, fun z hz => ?_⟩
      exact ZFSet.mem_powerset.2 (fun w hw => hx (ZFSet.mem_powerset.1 hz hw))
  · rintro ⟨a, n, hx⟩
    exact G.sub (G_tower a n) hx
