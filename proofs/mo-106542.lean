import OMAStatements.S_mo_106542
import Mathlib

open Finset OMA.S_mo_106542
open scoped Finset

private abbrev Ground (k : ℕ) := (Fin k × Fin k) ⊕ Fin (2 ^ k)
private abbrev Label (k : ℕ) := Fin k × Fin (2 ^ k)

private def positions {k : ℕ} (b : Bool) (i j : Fin k) : Fin k × Fin k :=
  if b then (j, i) else (i, j)

private def line {k : ℕ} (b : Bool) (p : Label k) : Finset (Ground k) :=
  insert (.inr p.2) (univ.map
    ⟨fun j => .inl (positions b p.1 j), by cases b <;> simp [positions, Function.Injective]⟩)

private theorem mem_grid {k : ℕ} (b : Bool) (p : Label k) (i j : Fin k) :
    Sum.inl (i, j) ∈ line b p ↔ (if b then j else i) = p.1 := by
  cases b <;> simp [line, positions, and_comm, eq_comm]

private theorem mem_extra {k : ℕ} (b : Bool) (p : Label k) (z : Fin (2 ^ k)) :
    Sum.inr z ∈ line b p ↔ z = p.2 := by
  simp [line]

private theorem card_line {k : ℕ} (b : Bool) (p : Label k) :
    (line b p).card = k + 1 := by
  unfold line
  rw [card_insert_of_notMem (by simp)]
  simp

private theorem antichain {k : ℕ} (b : Bool) (p q : Label k)
    (h : line b p ⊆ line b q) : p = q := by
  apply Prod.ext
  · cases b
    · exact (mem_grid false q p.1 p.1).mp (h ((mem_grid false p p.1 p.1).mpr rfl))
    · exact (mem_grid true q p.1 p.1).mp (h ((mem_grid true p p.1 p.1).mpr rfl))
  · exact (mem_extra b q p.2).mp (h ((mem_extra b p p.2).mpr rfl))

private def instanceAt (k : ℕ) (hk : 0 < k) : CrossInstance (Ground k) (Label k) (Label k) (k+1) where
  rows := line false
  cols := line true
  rowAntichain := antichain false
  colAntichain := antichain true
  rowWidth := fun i => (card_line false i).le
  colWidth := fun i => (card_line true i).le
  rowCover := fun x => by
    have z : Fin (2 ^ k) := ⟨0, by positivity⟩
    rcases x with ⟨i, j⟩ | a
    · exact ⟨(i, z), (mem_grid false _ i j).mpr rfl⟩
    · exact ⟨(⟨0, hk⟩, a), (mem_extra false _ a).mpr rfl⟩
  colCover := fun x => by
    have z : Fin (2 ^ k) := ⟨0, by positivity⟩
    rcases x with ⟨i, j⟩ | a
    · exact ⟨(j, z), (mem_grid true _ i j).mpr rfl⟩
    · exact ⟨(⟨0, hk⟩, a), (mem_extra true _ a).mpr rfl⟩
  cross := fun ⟨i, _⟩ ⟨j, _⟩ =>
    ⟨.inl (i, j), (mem_grid false _ i j).mpr rfl, (mem_grid true _ i j).mpr rfl⟩

private theorem count_line {k : ℕ} (b : Bool) (x : Ground k) :
    count (line b) x ≤ 2 ^ k := by
  unfold count
  rw [← Finset.univ_product_univ]
  rcases x with ⟨i,j⟩ | a
  · simp_rw [mem_grid]
    rw [filter_product_left, card_product]
    have he : (univ.filter fun a : Fin k => (if b then j else i) = a) =
        {if b then j else i} := by ext a; simp [eq_comm]
    simp [he]
  · simp_rw [mem_extra]
    rw [filter_product_right, card_product]
    have he : (univ.filter fun x : Fin (2 ^ k) => a = x) = {a} := by
      ext x; simp [eq_comm]
    simpa [he] using (Nat.lt_two_pow_self (n := k)).le

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106542.main) := by
  intro h
  obtain ⟨T, h⟩ := h 2 2 2
  let k := max T 2
  let L := 2 ^ k
  have hk : 2 ≤ k := le_max_right _ _
  have hL : 2 ≤ L := by
    dsimp [L]
    exact (show 2 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
  have hsize : Fintype.card (Ground k) = k * k + L := by simp [Ground, L]
  have hfamilies : Fintype.card (Label k) = k * L := by simp [Label, L]
  have hlog : 2 ^ (k + 1) ≤ Fintype.card (Ground k) ^ 2 := by
    rw [pow_succ, hsize, pow_two]
    change L * 2 ≤ (k * k + L) * (k * k + L)
    exact (Nat.mul_le_mul_left L hL).trans (Nat.mul_le_mul (by omega) (by omega))
  have hpoly : Fintype.card (Label k) + Fintype.card (Label k) ≤ Fintype.card (Ground k) ^ 2 := by
    rw [hfamilies, hsize, pow_two, ← two_mul (k * L), ← mul_assoc]
    have hk' : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨x, hx⟩ := h (k+1) (by dsimp [k]; omega) (Ground k) (Label k) (Label k)
    hlog hpoly (instanceAt k (by omega))
  have hc (b : Bool) : (k+1) * count (line b) x ≤ 2 * Fintype.card (Label k) := by
    rw [hfamilies, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (count_line b x)
  exact hx.elim (fun h => (not_lt_of_ge (hc false)) h) (fun h => (not_lt_of_ge (hc true)) h)
