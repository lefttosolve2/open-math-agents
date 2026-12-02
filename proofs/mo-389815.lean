import OMAStatements.S_mo_389815
import Mathlib
open OMA.S_mo_389815

theorem OMA.solution : type_of% @OMA.S_mo_389815.main := by
  intro d f g h
  constructor
  · intro hg hh
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨rfl,rfl⟩
      have hp : 0 < h := by linarith
      refine ⟨Real.sqrt h,f,ne_of_gt (Real.sqrt_pos.2 hp),?_⟩
      intro n
      simp [Real.sq_sqrt hp.le, mul_comm]
    · rintro ⟨rfl,hd⟩
      let a := h/d^2
      have ha : 0 < a := div_pos (by linarith) (sq_pos_of_ne_zero hd)
      refine ⟨a,ha,d,f-d*a,hd,?_⟩
      intro n
      dsimp [a]
      constructor <;> field_simp <;> ring
    · rintro ⟨hne,he⟩
      have hp := lt_of_le_of_ne hg (Ne.symm hne)
      have hd : d ≠ 0 := by rintro rfl; norm_num at he; linarith
      refine ⟨h/g,(lt_div_iff₀ hp).2 (by linarith),d/2,f-d/2*(h/g+1),div_ne_zero hd (by norm_num),?_⟩
      intro n
      constructor
      · ring
      · field_simp
        linear_combination (-(n*(g*n+h))) * he
    · rintro ⟨hne,hdisc⟩
      have hp := lt_of_le_of_ne hg (Ne.symm hne)
      let r := Real.sqrt (1-4*g/d^2)
      have hd : d ≠ 0 := by rintro rfl; norm_num at hdisc; linarith
      have hd2 := sq_pos_of_ne_zero hd
      have hr : 0 < r := Real.sqrt_pos.2 (by have := (div_lt_one hd2).2 hdisc; linarith)
      have he : r^2 = 1-4*g/d^2 := Real.sq_sqrt (by have := (div_lt_one hd2).2 hdisc; linarith)
      have hr1 : r < 1 := by have := div_pos (show 0 < 4*g by positivity) hd2; nlinarith
      let c := (1-r)/(1+r)
      let β := 1+h/g
      have hc : 0 < c := div_pos (by linarith) (by linarith)
      have hc1 : c < 1 := (div_lt_one (by linarith : 0 < 1+r)).2 (by linarith)
      have hb : 0 < β := by dsimp [β]; have := (lt_div_iff₀ hp).2 (show (-1)*g < h by linarith); linarith
      have hcEq : c*(1+r)=1-r := div_mul_cancel₀ _ (by linarith)
      have H : d^2*(1-r^2)=4*g := by field_simp at he; nlinarith
      refine ⟨β,c,hb,hc,hc1,d*r,f-d*r*(c*β)/(1-c),mul_ne_zero hd hr.ne',?_⟩
      intro n
      have hz : 1-c ≠ 0 := by linarith
      constructor
      · field_simp
        linear_combination -d*n*hcEq
      · have E : (d*r)^2*c = g*(1-c)^2 := by
          dsimp [c]; field_simp; linear_combination (r^2)*H
        dsimp [β]; field_simp
        linear_combination -(n*(g*n+h))*E
    · intro hd
      let s := Real.sqrt (4*g-d^2)
      have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
      have he : s^2 = 4*g-d^2 := Real.sq_sqrt (by linarith)
      have hp : 0 < g := by nlinarith [sq_nonneg d]
      let L := (g+h)/(2*g)
      have hl : 0 < L := div_pos hh (by positivity)
      refine ⟨L,d/s,hl,s,f-d*L,hs.ne',?_⟩
      intro n
      constructor
      · field_simp; ring
      · dsimp [L]; field_simp; linear_combination -(n*(g*n+h))*he
  · intro N hN hg he
    let s := Real.sqrt (d^2-4*g)
    have hs : 0 < s := Real.sqrt_pos.2 (by nlinarith [sq_nonneg d])
    have H : s^2 = d^2-4*g := Real.sq_sqrt (by nlinarith [sq_nonneg d])
    have h1 : d < s := by by_contra! hn; nlinarith [mul_nonneg (show 0 ≤ d-s by linarith) (show 0 ≤ d+s by linarith)]
    have h2 : -s < d := by by_contra! hn; nlinarith [mul_nonneg (show 0 ≤ -d-s by linarith) (show 0 ≤ -d+s by linarith)]
    let p := (s-d)/(2*s)
    refine ⟨p,div_pos (by linarith) (by positivity),(div_lt_one (by positivity : 0 < 2*s)).2 (by linarith),s,f-s*(N*p),hs.ne',?_⟩
    intro n
    dsimp [p]
    constructor
    · field_simp; ring
    · field_simp; linear_combination (n*(n-(N:ℝ)-1))*H + 4*n*he
