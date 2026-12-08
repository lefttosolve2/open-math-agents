import OMAStatements.S_mo_291370
import Mathlib
open OMA.S_mo_291370

theorem OMA.solution : type_of% @OMA.S_mo_291370.main := by
 classical
 constructor
 · intro X _ e C f g a _ _ _ _ h hex
   letI := Fintype.ofFinite X
   let s := Finset.univ.filter (Other f g a)
   obtain ⟨b,hb⟩ := h
   have hs : s.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
   let q := fun i => (f i-f a)/(g a-g i)
   have eqn (i) (hi : Other f g a i) (t) (ht : Meet f g a i t) : q i = t := by
     unfold Meet at ht
     have hn : g a ≠ g i := by
       rcases hi with hf | hg
       · grind
       · grind
     grind
   obtain ⟨i,hi,hm⟩ := s.exists_min_image (fun i => |C-q i|) hs
   have hh : Other f g a i := (Finset.mem_filter.mp hi).2
   refine ⟨i, hh, ?_, ?_⟩
   · grind
   · grind
 · intro e C he
   let k := e+1+(e+1)/|C|
   have hk : e < k := by dsimp [k]; linarith [div_nonneg (show 0 ≤ e+1 by linarith) (abs_nonneg C)]
   have hk0 : 0 ≤ k := by linarith
   have hd (hc : C ≠ 0) : e < |C*k| := by
     rw [abs_mul,abs_of_nonneg hk0]
     have hq := div_mul_cancel₀ (e+1) (abs_ne_zero.mpr hc)
     nlinarith [mul_nonneg (abs_nonneg C) (show 0 ≤ e+1 by linarith)]
   let f : Bool → ℝ := fun b => if b then |C*k|+C*k else |C*k|
   let g : Bool → ℝ := fun b => if b then 0 else k
   refine ⟨f,g,?_,?_,?_,Or.inr ?_,?_⟩
   · grind
   · have hne : k ≠ 0 := by linarith
     intro i j; cases i <;> cases j <;> simp [f,hne] <;> intro h <;> have hc : C ≠ 0 := by intro hc; simp [hc] at h
     all_goals simpa using hd hc
   · intro i j; cases i <;> cases j <;> simp [g,abs_of_nonneg hk0,hk,abs_neg]
   · grind
   · simp [Meet,f,g,mul_comm]
