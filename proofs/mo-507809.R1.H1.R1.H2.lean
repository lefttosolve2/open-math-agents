import OMAReductions.R_mo_507809_R1_H1_R1

-- Step mo-507809.R1.H1.R1.H2: hypothesis H2 of reduction mo-507809.R1.H1.R1
-- Credit: @ehsanmok
-- Each vertex of the period-5 cycle is reached from 1 by an explicit forward path
-- (the paths recorded in the reduction file); every edge is checked by stripping 2^k.

namespace OMA.P_mo_507809_R1_H1_R1_H2

open OMA.S_mo_507809

theorem strip2 {z k y : ℕ} (he : z = 2 ^ k * y) (hy : y % 2 = 1) :
    z.divMaxPow 2 = y := by
  have nd : ¬2 ∣ y := by omega
  rw [he, Nat.divMaxPow_base_pow_mul (by decide : 2 ≠ 0)]
  exact congrArg Prod.snd (Nat.maxPowDvdDiv_of_not_dvd nd)

theorem e1 {x y k : ℕ} (hx : ∃ j, x ∈ layer j) (h : 3 * x + 1 = 2 ^ k * y ∧ y % 2 = 1) :
    ∃ j, y ∈ layer j := by
  obtain ⟨j, hj⟩ := hx
  exact ⟨j + 1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hj, strip2 h.1 h.2⟩)⟩

theorem e3 {x y k : ℕ} (hx : ∃ j, x ∈ layer j) (h : 3 * x + 3 = 2 ^ k * y ∧ y % 2 = 1) :
    ∃ j, y ∈ layer j := by
  obtain ⟨j, hj⟩ := hx
  exact ⟨j + 1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hj, strip2 h.1 h.2⟩)⟩

end OMA.P_mo_507809_R1_H1_R1_H2

open OMA.S_mo_507809 OMA.P_mo_507809_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_507809_R1_H1_R1.H2 := by
  have r1 : ∃ j, 1 ∈ layer j := ⟨0, Finset.mem_singleton_self 1⟩
  have r3 : ∃ j, 3 ∈ layer j := e3 (k := 1) r1 (by norm_num)
  have r5 : ∃ j, 5 ∈ layer j := e1 (k := 1) r3 (by norm_num)
  have r9 : ∃ j, 9 ∈ layer j := e3 (k := 1) r5 (by norm_num)
  have r7 : ∃ j, 7 ∈ layer j := e1 (k := 2) r9 (by norm_num)
  have r11 : ∃ j, 11 ∈ layer j := e1 (k := 1) r7 (by norm_num)
  have r17 : ∃ j, 17 ∈ layer j := e1 (k := 1) r11 (by norm_num)
  have r13 : ∃ j, 13 ∈ layer j := e1 (k := 2) r17 (by norm_num)
  have r21 : ∃ j, 21 ∈ layer j := e3 (k := 1) r13 (by norm_num)
  have r33 : ∃ j, 33 ∈ layer j := e3 (k := 1) r21 (by norm_num)
  have r25 : ∃ j, 25 ∈ layer j := e1 (k := 2) r33 (by norm_num)
  have r39 : ∃ j, 39 ∈ layer j := e3 (k := 1) r25 (by norm_num)
  have r59 : ∃ j, 59 ∈ layer j := e1 (k := 1) r39 (by norm_num)
  have r89 : ∃ j, 89 ∈ layer j := e1 (k := 1) r59 (by norm_num)
  have r67 : ∃ j, 67 ∈ layer j := e1 (k := 2) r89 (by norm_num)
  have r101 : ∃ j, 101 ∈ layer j := e1 (k := 1) r67 (by norm_num)
  have r153 : ∃ j, 153 ∈ layer j := e3 (k := 1) r101 (by norm_num)
  have r115 : ∃ j, 115 ∈ layer j := e1 (k := 2) r153 (by norm_num)
  have r173 : ∃ j, 173 ∈ layer j := e1 (k := 1) r115 (by norm_num)
  have r65 : ∃ j, 65 ∈ layer j := e1 (k := 3) r173 (by norm_num)
  have r49 : ∃ j, 49 ∈ layer j := e1 (k := 2) r65 (by norm_num)
  have r37 : ∃ j, 37 ∈ layer j := e1 (k := 2) r49 (by norm_num)
  have r135 : ∃ j, 135 ∈ layer j := e3 (k := 1) r89 (by norm_num)
  have r203 : ∃ j, 203 ∈ layer j := e1 (k := 1) r135 (by norm_num)
  have r305 : ∃ j, 305 ∈ layer j := e1 (k := 1) r203 (by norm_num)
  have r229 : ∃ j, 229 ∈ layer j := e1 (k := 2) r305 (by norm_num)
  have r43 : ∃ j, 43 ∈ layer j := e1 (k := 4) r229 (by norm_num)
  have r51 : ∃ j, 51 ∈ layer j := e3 (k := 1) r33 (by norm_num)
  have r77 : ∃ j, 77 ∈ layer j := e1 (k := 1) r51 (by norm_num)
  have r117 : ∃ j, 117 ∈ layer j := e3 (k := 1) r77 (by norm_num)
  have r177 : ∃ j, 177 ∈ layer j := e3 (k := 1) r117 (by norm_num)
  have r133 : ∃ j, 133 ∈ layer j := e1 (k := 2) r177 (by norm_num)
  have r201 : ∃ j, 201 ∈ layer j := e3 (k := 1) r133 (by norm_num)
  have r151 : ∃ j, 151 ∈ layer j := e1 (k := 2) r201 (by norm_num)
  have r57 : ∃ j, 57 ∈ layer j := e3 (k := 3) r151 (by norm_num)
  exact ⟨r37, r43, r49, r57, r65⟩
