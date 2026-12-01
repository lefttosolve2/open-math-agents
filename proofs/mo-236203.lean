import OMAStatements.S_mo_236203
import Mathlib

/-!
Write `cnt_F(n, v) = #{x ≤ n : F x = v}` and `g = Pos f`, so `g n = cnt_f(n, f n)` is the
occurrence index of `f n`. On the occurrences of a value `v` up to `n`, `Pos F` is strictly
increasing with image exactly `[1, cnt_F(n, v)]`. Hence `x ↦ F x` is a bijection from
`{x ≤ n : Pos F x = j}` onto the values occurring at least `j` times, so
`#{x ≤ n : Pos F x = j} = N_F(n, j) := #{v : cnt_F(n, v) ≥ j}` for `j ≥ 1`.
Applying this to `f` and to `g`: `Pos g n = N_f(n, g n)` and
`Pos (Pos g) n = #{j ∈ g([1, n]) : N_f(n, j) ≥ N_f(n, g n)} = #[1, g n] = g n`, since `N_f(n, ·)`
is antitone and drops strictly after `g n` (the value `f n` occurs exactly `g n` times).
-/

open OMA.S_mo_236203
open Finset

namespace PF12_mo_236203

def cnt (F : ℕ → ℕ) (n v : ℕ) : ℕ := ((Icc 1 n).filter (fun x => F x = v)).card

theorem pos_eq (F : ℕ → ℕ) (x : ℕ) : Pos F x = cnt F x (F x) := rfl

theorem pos_ge_one (F : ℕ → ℕ) {x : ℕ} (hx : 1 ≤ x) : 1 ≤ Pos F x :=
  Finset.card_pos.2 ⟨x, by simp [hx]⟩

theorem pos_le_cnt (F : ℕ → ℕ) {x n : ℕ} (hxn : x ≤ n) : Pos F x ≤ cnt F n (F x) := by
  refine Finset.card_le_card fun y hy => ?_
  simp only [mem_filter, mem_Icc] at hy ⊢
  exact ⟨⟨hy.1.1, hy.1.2.trans hxn⟩, hy.2⟩

theorem pos_strict (F : ℕ → ℕ) {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hv : F x = F y) :
    Pos F x < Pos F y := by
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_Icc] at hz ⊢
    exact ⟨⟨hz.1.1, hz.1.2.trans hxy.le⟩, hz.2.trans hv⟩
  · have := h (show y ∈ (Icc 1 y).filter (fun z => F z = F y) by simp; omega)
    simp at this
    omega

theorem pos_inj (F : ℕ → ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hv : F x = F y)
    (hp : Pos F x = Pos F y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hp (pos_strict F hx h hv).ne
  · exact h
  · exact absurd hp (pos_strict F hy h hv.symm).ne'

/-- The occurrence indices of `v` up to `n` are exactly `1, …, cnt`. -/
theorem image_occ (F : ℕ → ℕ) (n v : ℕ) :
    ((Icc 1 n).filter (fun x => F x = v)).image (Pos F) = Icc 1 (cnt F n v) := by
  refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    simp only [mem_filter, mem_Icc] at hx
    rw [mem_Icc]
    refine ⟨pos_ge_one F hx.1.1, ?_⟩
    rw [← hx.2]
    exact pos_le_cnt F hx.1.2
  · rw [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_image_of_injOn]
    · rfl
    · intro x hx y hy hp
      simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at hx hy
      exact pos_inj F hx.1.1 hy.1.1 (hx.2.trans hy.2.symm) hp

/-- `#{x ≤ n : Pos F x = j} = #{v : cnt_F(n, v) ≥ j}`. -/
theorem count_pos (F : ℕ → ℕ) (n j : ℕ) (hj : 1 ≤ j) :
    ((Icc 1 n).filter (fun x => Pos F x = j)).card =
      (((Icc 1 n).image F).filter (fun v => j ≤ cnt F n v)).card := by
  refine Finset.card_nbij F (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun v hv => ?_)
  · simp only [coe_filter, Set.mem_setOf_eq, mem_Icc, mem_filter, mem_image] at hx ⊢
    refine ⟨⟨x, ⟨hx.1, rfl⟩⟩, ?_⟩
    rw [← hx.2]
    exact pos_le_cnt F hx.1.2
  · simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at hx hy
    exact pos_inj F hx.1.1 hy.1.1 hxy (hx.2.trans hy.2.symm)
  · simp only [coe_filter, Set.mem_setOf_eq, mem_image, mem_Icc] at hv
    have : j ∈ Icc 1 (cnt F n v) := mem_Icc.2 ⟨hj, hv.2⟩
    rw [← image_occ] at this
    obtain ⟨x, hx, hxj⟩ := mem_image.1 this
    simp only [mem_filter, mem_Icc] at hx
    refine ⟨x, ?_, hx.2⟩
    simp only [coe_filter, Set.mem_setOf_eq, mem_Icc]
    exact ⟨hx.1, hxj⟩

end PF12_mo_236203

open PF12_mo_236203

theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  set g := Pos f with hg
  let N : ℕ → ℕ := fun j => (((Icc 1 n).image f).filter (fun v => j ≤ cnt f n v)).card
  have hcntg : ∀ j, 1 ≤ j → cnt g n j = N j := fun j hj => count_pos f n j hj
  have hgn : 1 ≤ g n := pos_ge_one f hn
  have hh : Pos g n = N (g n) := hcntg _ hgn
  have hh1 : 1 ≤ Pos g n := pos_ge_one g hn
  have step : Pos (Pos g) n =
      (((Icc 1 n).image g).filter (fun j => Pos g n ≤ cnt g n j)).card :=
    count_pos g n _ hh1
  rw [step]
  have hset : ((Icc 1 n).image g).filter (fun j => Pos g n ≤ cnt g n j) = Icc 1 (g n) := by
    ext j
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hj, hle⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
      have hx1 : 1 ≤ g x := pos_ge_one f (mem_Icc.1 hx).1
      refine ⟨hx1, ?_⟩
      by_contra hlt
      push_neg at hlt
      rw [hcntg _ hx1, hh] at hle
      have hsub : ((Icc 1 n).image f).filter (fun v => g x ≤ cnt f n v) ⊂
          ((Icc 1 n).image f).filter (fun v => g n ≤ cnt f n v) := by
        refine ⟨fun v hv => ?_, fun h => ?_⟩
        · simp only [mem_filter] at hv ⊢
          exact ⟨hv.1, hlt.le.trans hv.2⟩
        · have hmem : f n ∈ ((Icc 1 n).image f).filter (fun v => g n ≤ cnt f n v) := by
            simp only [mem_filter, mem_image, mem_Icc]
            exact ⟨⟨n, ⟨hn, le_refl n⟩, rfl⟩, le_refl _⟩
          have := h hmem
          simp only [mem_filter] at this
          have h2 : cnt f n (f n) = g n := rfl
          omega
      exact absurd hle (not_le.2 (Finset.card_lt_card hsub))
    · rintro ⟨hj1, hjn⟩
      refine ⟨?_, ?_⟩
      · have : j ∈ Icc 1 (cnt f n (f n)) := mem_Icc.2 ⟨hj1, hjn⟩
        rw [← image_occ] at this
        obtain ⟨x, hx, hxj⟩ := mem_image.1 this
        exact mem_image.2 ⟨x, (mem_filter.1 hx).1, hxj⟩
      · rw [hcntg _ hj1, hh]
        refine Finset.card_le_card fun v hv => ?_
        simp only [mem_filter] at hv ⊢
        exact ⟨hv.1, hjn.trans hv.2⟩
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]
