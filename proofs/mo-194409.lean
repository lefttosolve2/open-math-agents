import OMAStatements.S_mo_194409

open Finset

private theorem conjugate_power {w : ℂ} {k j : ℕ} (h : w ^ k = 1) (hk : k ≠ 0) (hj : j ≤ k) :
    (starRingEnd ℂ) (w ^ j) = w ^ (k - j) := by
  have nw : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hk
  have nonzero : w ≠ 0 := by
    intro he
    simp [he] at nw
  apply mul_left_cancel₀ (pow_ne_zero _ nonzero)
  calc
    w ^ j * (starRingEnd ℂ) (w ^ j) = (↑(‖w ^ j‖ ^ 2) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = 1 := by rw [norm_pow, nw, one_pow, one_pow, Complex.ofReal_one]
    _ = w ^ j * w ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hj, h]

private theorem geometric_zero {w : ℂ} {k : ℕ} (h : w ^ k = 1) (hw : w ≠ 1) :
    ∑ j ∈ range k, w ^ j = 0 := by
  have product := geom_sum_mul w k
  rw [h, sub_self] at product
  exact (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr hw)

private theorem norm_cast (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = z * (starRingEnd ℂ) z := by
  simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj z).symm

/-- Each nonzero residue occurs once as an ordered difference of the chosen exponents.
The two polynomial identities certify that fact, while the geometric sum vanishes
at every nonidentity root. -/
theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  constructor
  · intro w hw
    by_cases h1 : w = 1
    · subst w
      refine ⟨9, ?_⟩
      norm_num
    · refine ⟨2, Complex.ofReal_injective ?_⟩
      rw [norm_cast, map_add, map_add, map_one,
        conjugate_power hw (by decide) (by decide : 3 ≤ 7)]
      have hc : (starRingEnd ℂ) w = w ^ 6 := by
        simpa using conjugate_power hw (by decide) (by decide : 1 ≤ 7)
      rw [hc]
      have cert :
          (w ^ 3 + w + 1) * (w ^ 4 + w ^ 6 + 1) =
            (2 : ℂ) + (w ^ 7 - 1) * (2 + w ^ 2) + ∑ j ∈ range 7, w ^ j := by
        norm_num [sum_range_succ]
        ring
      rw [cert, hw, sub_self, zero_mul, add_zero, geometric_zero hw h1, add_zero]
      norm_num
  · intro w hw
    by_cases h1 : w = 1
    · subst w
      refine ⟨16, ?_⟩
      norm_num
    · refine ⟨3, Complex.ofReal_injective ?_⟩
      rw [norm_cast, map_add, map_add, map_add, map_one,
        conjugate_power hw (by decide) (by decide : 6 ≤ 13),
        conjugate_power hw (by decide) (by decide : 5 ≤ 13),
        conjugate_power hw (by decide) (by decide : 2 ≤ 13)]
      have cert :
          (w ^ 6 + w ^ 5 + w ^ 2 + 1) * (w ^ 7 + w ^ 8 + w ^ 11 + 1) =
            (3 : ℂ) + (w ^ 13 - 1) * (3 + w + w ^ 3 + w ^ 4) + ∑ j ∈ range 13, w ^ j := by
        norm_num [sum_range_succ]
        ring
      rw [cert, hw, sub_self, zero_mul, add_zero, geometric_zero hw h1, add_zero]
      norm_num
