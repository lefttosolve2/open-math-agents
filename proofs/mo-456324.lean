import OMAStatements.S_mo_456324
noncomputable section
open OMA.S_mo_456324
private abbrev V : Fin 3 → P := ![(-15/8,0),(15/8,0),(0,450/161)]
private abbrev N : Fin 3 → P := ![(-240/289,-161/289),(240/289,-161/289),(0,1)]
private abbrev H : Fin 3 → ℝ := ![450/289,450/289,0]
private abbrev C : Fin 3 → P := ![(0,1),(-6/5,9/25),(6/5,9/25)]
private abbrev R : Fin 3 → ℝ := ![1,9/25,9/25]
private abbrev Q : Fin 3 → P := ![(-3/4,29/50),(3/4,29/50),(0,17/10)]
private abbrev T : Fin 3 → ℝ := fun _ => 29/50
set_option maxHeartbeats 2000000 in
private theorem bound2 (x y s : ℝ) (h : s ≤ y) (a : 240*x+161*y+289*s ≤ 450) (b : -240*x+161*y+289*s ≤ 450) (e : (1+s)^2 ≤ (0-x)^2+(1-y)^2) : s ≤ 9/25 := by
  have hs : 0 ≤ 1-s := by linarith
  have hu : 0 ≤ 450-161*y-289*s := by linarith
  have hx := mul_nonneg (show 0 ≤ 450-161*y-289*s-240*x by linarith) (show 0 ≤ 450-161*y-289*s+240*x by linarith)
  have hy := mul_nonneg (sub_nonneg.mpr h) hu
  have hz := mul_nonneg (sub_nonneg.mpr h) hs
  have hb : (0-x)^2+(1-y)^2 ≤ (17/8*(1-s))^2 := by nlinarith only [hx, hy, hz]
  by_contra! hh
  nlinarith only [e,hb,mul_pos (show 0 < (1+s)-17/8*(1-s) by linarith) (show 0 < (1+s)+17/8*(1-s) by linarith)]
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := by
  intro bad
  have tri : triangle V N H := by
    intro i
    fin_cases i <;> refine ⟨?_,?_,?_⟩ <;> try norm_num [dot,V,N,H]
    all_goals intro j hj; fin_cases j <;> norm_num [dot,V,N,H] at *
  have pc : packing N H C R := by
    intro i
    fin_cases i <;> refine ⟨by norm_num [R],?_,?_⟩
    all_goals intro j; fin_cases j <;> norm_num [dot,dsq, Fin.lt_def,N,H,C,R]
  have pq : packing N H Q T := by
    intro i
    fin_cases i <;> refine ⟨by norm_num [T],?_,?_⟩
    all_goals intro j; fin_cases j <;> norm_num [dot,dsq, Fin.lt_def,T,N,H,Q]
  have gr : ∀ i z s, fits N H C R i z s → s ≤ R i := by
    intro i ⟨x,y⟩ s hf
    obtain ⟨_,h,g⟩ := hf
    have a := h 0
    have b := h 1
    have c := h 2
    have a' : s ≤ -240/289*x + (-161/289)*y + 450/289 := by simpa [dot,N,H] using a
    have b' : s ≤ 240/289*x + (-161/289)*y + 450/289 := by simpa [dot,N,H] using b
    have c' : s ≤ y := by simpa [dot,N,H] using c
    fin_cases i
    · change s ≤ 1
      linarith
    all_goals apply bound2 x y s c' (by linarith [a']) (by linarith [b']); exact g 0 (by decide)
  have hh := bad V N H tri 3 C R pc gr Q T pq
  simp [Fin.sum_univ_three,T,R] at hh
  linarith [Real.pi_pos]
