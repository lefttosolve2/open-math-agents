import OMAStatements.S_mo_455840
import Mathlib

open OMA.S_mo_455840

private theorem sub_injective_at (position : Fin 2) :
    Function.Injective (fun letter => sub letter position) := by
  fin_cases position <;> decide

private def digit (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

private theorem read_letter (u : ℕ → Fin 4)
    (even : ∀ n, u (2 * n) = sub (u n) 0)
    (odd : ∀ n, u (2 * n + 1) = sub (u n) 1) (n : ℕ) :
    u n = sub (u (n / 2)) (digit n) := by
  by_cases h : n % 2 = 0
  · calc
      u n = u (2 * (n / 2)) := congrArg u (by omega)
      _ = sub (u (n / 2)) (digit n) := by simpa [digit, h] using even (n / 2)
  · have h' : n % 2 = 1 := by omega
    calc
      u n = u (2 * (n / 2) + 1) := congrArg u (by omega)
      _ = sub (u (n / 2)) (digit n) := by simpa [digit, h'] using odd (n / 2)

/-- Read an offset in the concatenation of the third iterates of `a` and `b`.
The low three bits of the offset select the letter inside either length-eight block. -/
private def blockLetter (a b : Fin 4) (offset : ℕ) : Fin 4 :=
  let parent := if offset < 8 then a else b
  sub (sub (sub parent (digit (offset / 4))) (digit (offset / 2))) (digit offset)

private theorem blockLetter_eq (u : ℕ → Fin 4)
    (step : ∀ n, u n = sub (u (n / 2)) (digit n))
    (base offset : ℕ) (h : offset < 16) :
    u (8 * base + offset) = blockLetter (u base) (u (base + 1)) offset := by
  let n := 8 * base + offset
  change u n = _
  have h₀ : digit n = digit offset := Fin.ext (by dsimp [digit, n]; omega)
  have h₁ : digit (n / 2) = digit (offset / 2) := Fin.ext (by dsimp [digit, n]; omega)
  have h₂ : digit (n / 2 / 2) = digit (offset / 4) := Fin.ext (by dsimp [digit, n]; omega)
  rw [step n, step (n / 2), step (n / 2 / 2), h₀, h₁, h₂]
  by_cases hfirst : offset < 8
  · have hbase : n / 2 / 2 / 2 = base := by dsimp [n]; omega
    simp only [blockLetter, hfirst, if_true, hbase]
  · have hbase : n / 2 / 2 / 2 = base + 1 := by dsimp [n]; omega
    simp only [blockLetter, hfirst, if_false, hbase]

private def window (a b : Fin 4) (start : ℕ) : List (Fin 4) :=
  (List.finRange 8).map fun m => blockLetter a b (start + m.val)

private def phaseWindows (phase : ℕ) : Finset (List (Fin 4)) :=
  (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).image fun (a, b, s) =>
    window a b (2 * s.val + phase)

/-- The candidate windows use just two third-level ancestors and an offset. -/
private theorem phases_disjoint : Disjoint (phaseWindows 0) (phaseWindows 1) := by
  decide

private theorem window_mem_phase (u : ℕ → Fin 4)
    (step : ∀ n, u n = sub (u (n / 2)) (digit n)) (i : ℕ) :
    ((List.finRange 8).map fun m => u (i + m.val)) ∈ phaseWindows (i % 2) := by
  let s : Fin 4 := ⟨(i % 8) / 2, by omega⟩
  let base := i / 8
  apply Finset.mem_image.mpr
  refine ⟨(u base, u (base + 1), s), Finset.mem_univ _, ?_⟩
  change window (u base) (u (base + 1)) (2 * s.val + i % 2) = _
  unfold window
  apply List.map_congr_left
  intro m _
  have hindex : i + m.val = 8 * base + (2 * s.val + i % 2 + m.val) := by
    dsimp [base, s]
    omega
  rw [hindex, blockLetter_eq u step base _ (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_455840.main := by
  intro u even odd i j same
  have step := read_letter u even odd
  have equalWindows : ((List.finRange 8).map fun m => u (i + m.val)) =
      ((List.finRange 8).map fun m => u (j + m.val)) := by
    apply List.map_congr_left
    intro m _
    exact same m.val m.isLt
  have hparity : i % 2 = j % 2 := by
    by_contra hne
    have hi := window_mem_phase u step i
    have hj := window_mem_phase u step j
    rw [← equalWindows] at hj
    by_cases h : i % 2 = 0
    · have h' : j % 2 = 1 := by omega
      rw [h] at hi
      rw [h'] at hj
      exact Finset.disjoint_left.mp phases_disjoint hi hj
    · have h' : j % 2 = 0 := by omega
      have h'' : i % 2 = 1 := by omega
      rw [h''] at hi
      rw [h'] at hj
      exact Finset.disjoint_left.mp phases_disjoint hj hi
  refine ⟨hparity, sub_injective_at (digit i) ?_⟩
  change sub (u (i / 2)) (digit i) = sub (u (j / 2)) (digit i)
  have hdigit : digit j = digit i := Fin.ext hparity.symm
  rw [← step i, ← hdigit, ← step j]
  simpa only [Nat.add_zero] using same 0 (by decide)
