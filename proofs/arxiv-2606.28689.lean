import OMAStatements.S_arxiv_2606_28689

open Finset OMA.S_arxiv_2606_28689

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  classical
  intro n _ T hs hnull
  let e (i : Fin (n+1)) : Fin (n+1) → ℝ := Pi.single i 1
  let c := -T (e 0) (e 0)
  have h00 : e 0 0 = 1 := by simp [e]
  have h0s (i : Fin n) : e 0 i.succ = 0 := by simp [e]
  have hs0 (i : Fin n) : e i.succ 0 = 0 := by simp [e]
  have hss (i j : Fin n) : e i.succ j.succ = if j = i then 1 else 0 := by
    simp [e,Pi.single_apply]
  have hdiag (i : Fin n) : T (e i.succ) (e i.succ) = c ∧ T (e 0) (e i.succ) = 0 := by
    let p := e 0 + e i.succ
    let m := e 0 - e i.succ
    have hp0 : 0 < p 0 := by simp [p,h00,hs0]
    have hm0 : 0 < m 0 := by simp [m,h00,hs0]
    have hp : mink n p p = 0 := by
      simp [mink,p,h00,hs0,h0s,hss,ite_mul, mul_ite]
    have hm : mink n m m = 0 := by
      simp [mink,m,h00,hs0,h0s,hss,ite_mul,mul_ite]
    have hP := hnull p hp0 hp
    have hM := hnull m hm0 hm
    simp only [p,map_add,LinearMap.add_apply] at hP
    simp only [m,map_sub,LinearMap.sub_apply] at hM
    constructor
    · change T (e i.succ) (e i.succ) = -T (e 0) (e 0)
      linarith [hs (e 0) (e i.succ)]
    · linarith [hs (e 0) (e i.succ)]
  have hcross (i j : Fin n) (hij : i ≠ j) : T (e i.succ) (e j.succ) = 0 := by
    let q := Real.sqrt 2
    have hq : 0 < q := Real.sqrt_pos_of_pos (by norm_num)
    have hq2 : q^2 = 2 := Real.sq_sqrt (by norm_num)
    let l := q • e 0 + (e i.succ + e j.succ)
    have hl0 : l 0 = q := by simp [l,h00,hs0]
    have hlp (k : Fin n) : l k.succ*l k.succ =
        (if k=i then (1:ℝ) else 0) + (if k=j then 1 else 0) := by
      by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [l,h0s,hss]
    have hl : mink n l l = 0 := by
      unfold mink
      rw [hl0]
      simp_rw [hlp, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      nlinarith only [hq2]
    have hh := hnull l (hl0 ▸ hq) hl
    have hco (u : Fin n) : T (e u.succ) (e 0) = 0 := (hs _ _).trans (hdiag u).2
    simp only [l,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      (hdiag i).1,(hdiag j).1,(hdiag i).2,(hdiag j).2,hco,mul_zero,add_zero,zero_add] at hh
    have hT := hs (e i.succ) (e j.succ)
    dsimp [c] at hh
    nlinarith only [hh, hT, congrArg (fun t : ℝ => t * T (e 0) (e 0)) hq2]
  have hb (i j : Fin (n+1)) :
      T (e i) (e j) = if i=j then (if i=0 then -c else c) else 0 := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [c]
      | succ j => simp [Ne.symm (Fin.succ_ne_zero j),(hdiag j).2]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [hs (e i.succ) (e 0), (hdiag i).2]
      | succ j =>
        by_cases h : i=j
        · subst j
          simp [(hdiag i).1]
        · simp [h,hcross i j h]
  have he (x : Fin (n+1) → ℝ) : x = ∑ i, x i • e i := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite,Finset.sum_ite_eq']
  refine ⟨c,fun x y => ?_⟩
  calc
    T x y = T (∑ i, x i • e i) (∑ j, y j • e j) := congrArg₂ (fun x y => T x y) (he x) (he y)
    _ = ∑ i, x i * (y i * (if i=0 then -c else c)) := by
      simp [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hb,mul_ite,
        sum_ite_eq',mul_assoc]
      apply sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by
      rw [Fin.sum_univ_succ]
      simp only [mink,if_pos rfl,Fin.succ_ne_zero,if_false]
      have heq (i : Fin n) : x i.succ * (y i.succ*c) = c*(x i.succ * y i.succ) := by ring
      simp_rw [heq, ← mul_sum]
      simp
      ring
