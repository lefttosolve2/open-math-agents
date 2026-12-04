import OMAStatements.S_mo_358978

import Mathlib
open OMA.S_mo_358978

theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_,?_,?_⟩
  · intro M _
    refine ⟨id,1,0,0,le_rfl,le_rfl,le_rfl,?_,?_⟩
    · simp
    · exact fun z => ⟨z,by simp⟩
  · intro X Y _ _ ⟨f,A,B,C,hA,hB,hC,hf,hCovers⟩
    choose g hg using hCovers
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    have hInv : 0 ≤ 1/A := by positivity
    let E := B+2*C
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have close (x y : Y) : dist x y ≤ dist (f (g x)) (f (g y)) + 2*C := by
      have h₁ := dist_triangle x (f (g x)) y
      have h₂ := dist_triangle (f (g x)) (f (g y)) y
      rw [dist_comm (f (g y)) y] at h₂
      linarith [hg x,hg y]
    have close' (x y : Y) : dist (f (g x)) (f (g y)) ≤ dist x y + 2*C := by
      have h₁ := dist_triangle (f (g x)) x (f (g y))
      have h₂ := dist_triangle x y (f (g y))
      rw [dist_comm (f (g x)) x] at h₁
      linarith [hg x,hg y]
    have upper (x y : X) (d : ℝ) (hd : dist (f x) (f y) ≤ d) :
        dist x y ≤ A*(d+B) := by
      rw [mul_comm A]
      apply (div_le_iff₀ hA0).mp
      have h := (hf x y).1
      rw [one_div,mul_comm] at h
      rw [div_eq_mul_inv]
      nlinarith
    refine ⟨g,A,A*E+E/A,A*(B+C),hA,by positivity,by positivity,?_,?_⟩
    · intro x y
      have hl : dist x y-E ≤ A*dist (g x) (g y) := by
        have h := close x y
        dsimp [E]
        linarith [(hf (g x) (g y)).2]
      have hl' : (dist x y-E)/A ≤ dist (g x) (g y) :=
        (div_le_iff₀ hA0).mpr (by rw [mul_comm]; exact hl)
      have hU := upper (g x) (g y) _ (close' x y)
      constructor
      · rw [sub_div,div_eq_mul_inv, mul_comm (dist x y),← one_div] at hl'
        linarith [mul_nonneg hA0.le hE]
      · dsimp [E] at hU ⊢
        linarith [div_nonneg hE hA0.le]
    · intro x
      exact ⟨f x,by simpa [add_comm] using upper x (g (f x)) C (hg (f x))⟩
  · intro X Y Z _ _ _ ⟨f,A,B,C,hA,hB,hC,hf,hCovers⟩ ⟨g,D,E,F,hD,hE,hF,hg,hFC⟩
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    have hD0 : 0 < D := zero_lt_one.trans_le hD
    let K := D*B+E+B/D
    refine ⟨g ∘ f,D*A,K,D*C+E+F,one_le_mul_of_one_le_of_one_le hD hA,
      by dsimp [K]; positivity,by positivity,?_,?_⟩
    · intro x y
      have hl := mul_le_mul_of_nonneg_left (hf x y).1 (by positivity : 0 ≤ 1/D)
      have hu := mul_le_mul_of_nonneg_left (hf x y).2 hD0.le
      have hB' : 0 ≤ B/D := by positivity
      have hDB : 0 ≤ D*B := by positivity
      have eq : 1/(D*A) = (1/D)*(1/A) := by field_simp
      change 1/(D*A)*dist x y-K ≤ dist (g (f x)) (g (f y)) ∧
        dist (g (f x)) (g (f y)) ≤ D*A*dist x y+K
      rw [eq]
      dsimp [K]
      constructor
      · have hBdiv : (1/D)*B = B/D := by ring
        nlinarith [(hg (f x) (f y)).1,hBdiv]
      · nlinarith [(hg (f x) (f y)).2]
    · intro z
      obtain ⟨y,hy⟩ := hFC z
      obtain ⟨x,hx⟩ := hCovers y
      refine ⟨x,?_⟩
      have h := dist_triangle z (g y) (g (f x))
      have hu := mul_le_mul_of_nonneg_left hx hD0.le
      change dist z (g (f x)) ≤ _
      linarith [(hg y (f x)).2]
