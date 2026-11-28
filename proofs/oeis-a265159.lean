import OMAStatements.S_oeis_a265159

open PowerSeries

namespace A265159Aux

open OMA.S_oeis_a265159

theorem p0 : 2 ∉ Nat.digits 3 0 := by simp

theorem p1 : 2 ∉ Nat.digits 3 1 := by
  rw [Nat.digits_of_lt 3 1 (by norm_num) (by norm_num)]
  simp

theorem p2 : ¬ (2 ∉ Nat.digits 3 2) := by
  rw [Nat.digits_of_lt 3 2 (by norm_num) (by norm_num)]
  simp

theorem n0 : Nat.nth (fun m => 2 ∉ Nat.digits 3 m) 0 = 0 := by
  have h := Nat.nth_count (p := fun m => 2 ∉ Nat.digits 3 m) p0
  rwa [Nat.count_zero] at h

theorem n1 : Nat.nth (fun m => 2 ∉ Nat.digits 3 m) 1 = 1 := by
  have h := Nat.nth_count (p := fun m => 2 ∉ Nat.digits 3 m) p1
  rwa [Nat.count_succ, Nat.count_zero, if_pos p0] at h

theorem n2 : Nat.nth (fun m => 2 ∉ Nat.digits 3 m) 2 = 3 := by
  have h3 : 2 ∉ Nat.digits 3 3 := by
    rw [Nat.digits_def' (by norm_num) (by norm_num)]
    norm_num
  have h := Nat.nth_count (p := fun m => 2 ∉ Nat.digits 3 m) h3
  rwa [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero, if_pos p0, if_pos p1,
    if_neg p2] at h

theorem a1 : A005836 1 = 0 := by
  unfold A005836
  exact n0

theorem a2 : A005836 2 = 1 := by
  unfold A005836
  exact n1

theorem a3 : A005836 3 = 3 := by
  unfold A005836
  exact n2

end A265159Aux

open OMA.S_oeis_a265159 A265159Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a265159.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h11 := h 1 le_rfl 1 le_rfl
    have e : A 1 1 = 5 := by
      unfold A
      norm_num [a1]
    rw [e, A055246, a1] at h11
    norm_num at h11
  · have h2 := congrArg (coeff 1) (h 2 (by norm_num))
    have e : A 2 1 = 32 := by
      unfold A
      norm_num [a3]
    have e' : A265100 2 = 14 := by
      unfold A265100
      norm_num [a2]
    set F := PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (A 2 k : ℤ)) with hF
    have hl : (1 - X) * (1 - 3 * X) * F =
        F - C (4 : ℤ) * (X ^ 1 * F) + C (3 : ℤ) * (X ^ 2 * F) := by
      rw [map_ofNat (C : ℤ →+* ℤ⟦X⟧) 4, map_ofNat (C : ℤ →+* ℤ⟦X⟧) 3]
      ring
    have hr : (X : ℤ⟦X⟧) * (((A265100 2 : ℤ) : ℤ⟦X⟧) - (((A265100 2 : ℤ) : ℤ⟦X⟧) + 1) * X) =
        C (14 : ℤ) * X ^ 1 - C (15 : ℤ) * X ^ 2 := by
      rw [e', map_ofNat (C : ℤ →+* ℤ⟦X⟧) 14, map_ofNat (C : ℤ →+* ℤ⟦X⟧) 15]
      push_cast
      ring
    rw [hl, hr] at h2
    have c1 : coeff 1 F = 32 := by
      rw [hF, coeff_mk]
      simp [e]
    have c0 : coeff 0 F = 0 := by
      rw [hF, coeff_mk]
      simp
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, c0, c1] at h2
    norm_num at h2
