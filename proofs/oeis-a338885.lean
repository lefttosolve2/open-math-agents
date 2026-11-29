import OMAStatements.S_oeis_a338885

/-!
Disproof of the conjunction: the smallest-number conjecture fails at n = 655.

The lattice rectangle with vertices (0,42), (4,0), (655,62), (651,104) (edge vectors (4,-42) and
(651,62), which are perpendicular since 4*651 = 42*62 = 2604) touches all four sides of the
655 x 104 rectangle, so 104 is in row 655. But every x + y*z with x*y + z = 655 in positive
integers exceeds 104 (the minimum is 115 = 6 + 109*1), so A228286(655) > 104.
The largest-number part of the statement is not affected (it is a theorem of the entry).
-/

open OMA.S_oeis_a338885 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338885.main) := by
  intro h
  obtain ⟨hmin, -⟩ := h 655 (by norm_num)
  have h104 : (104 : ℕ) ∈ row 655 := by
    refine ⟨(0, 42), (4, -42), (651, 62), ?_⟩
    simp [verts]
  have hle : b 655 ≤ 104 := hmin.2 h104
  have hne : (sums 655).Nonempty :=
    ⟨1 + 1 * 654, 1, 1, 654, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨x, y, z, hx, hy, hz, hxyz, hs⟩ := Nat.sInf_mem hne
  have hs' : x + y * z ≤ 104 := by
    have : b 655 = x + y * z := hs
    omega
  have hyz : y ≤ y * z := Nat.le_mul_of_pos_right y hz
  have key : ∀ x < 104, ∀ y < 104, 0 < x → 0 < y → x * y < 655 →
      104 < x + y * (655 - x * y) := by decide +kernel
  have hz' : z = 655 - x * y := by omega
  have hlt : x * y < 655 := by omega
  have := key x (by omega) y (by omega) hx hy hlt
  rw [← hz'] at this
  omega
