import OMAStatements.S_mo_334904
import Mathlib
open OMA.S_mo_334904
private def shear (k : ℤ) : Γ :=
  ⟨!![1,k;0,1], !![1,-k;0,1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private def swap : Γ := ⟨!![0,1;1,0], !![0,1;1,0], by decide, by decide⟩
private def x (g : Γ) : ℤ := g.val 0 0
private def y (g : Γ) : ℤ := g.val 1 0
private lemma sx (k : ℤ) (g : Γ) : x (shear k * g) = x g + k * y g := by simp [x,y,shear,Matrix.mul_apply,Fin.sum_univ_two]
private lemma sy (k : ℤ) (g : Γ) : y (shear k * g) = y g := by simp [y,shear,Matrix.mul_apply,Fin.sum_univ_two]
private lemma wx (g : Γ) : x (swap * g) = y g := by simp [x,y,swap,Matrix.mul_apply,Fin.sum_univ_two]
private lemma wy (g : Γ) : y (swap * g) = x g := by simp [x,y,swap,Matrix.mul_apply,Fin.sum_univ_two]
private lemma nz (g : Γ) : x g ≠ 0 ∨ y g ≠ 0 := by
  by_contra! h
  have e := congrArg (fun a : Matrix (Fin 2) (Fin 2) ℤ => a 0 0) g.inv_val
  simp [Matrix.mul_apply,Fin.sum_univ_two, ← show g.val 0 0 = x g from rfl, x,y] at *
  grind
private def B : Set Γ := {g | |x g| ≤ |y g|}
private lemma small {g : Γ} (h : g ∈ B) : y g ≠ 0 := by
  change |x g| ≤ |y g| at h
  intro e
  simp [e] at h
  exact (nz g).elim (· h) (· e)
private lemma into (k : ℤ) (hk : 3 ≤ k) {g : Γ} (h : g ∈ B) : shear k * g ∉ B := by
  change ¬ |x (shear k * g)| ≤ |y (shear k * g)|
  rw [sx,sy]
  have hn := small h
  change |x g| ≤ |y g| at h
  rcases lt_or_gt_of_ne hn with H|H
  · have := mul_le_mul_of_nonpos_right hk H.le
    grind [abs_le,abs_of_nonpos]
  · have := mul_le_mul_of_nonneg_right hk H.le
    grind [abs_le,abs_of_nonneg]
private lemma apart : Disjoint ((shear 3 * ·) '' B) ((shear 7 * ·) '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨g,h,rfl⟩ ⟨f,hf,e⟩
  have ex := congrArg x e
  have ey := congrArg y e
  simp only [sx,sy] at ex ey
  have hn := small h
  change |x g| ≤ |y g| at h
  change |x f| ≤ |y f| at hf
  grind [abs_le,abs_of_nonpos,abs_of_nonneg]
theorem OMA.solution : type_of% @OMA.S_mo_334904.main := by
  rintro ⟨m,full,pos,add,inv⟩
  have mono {S T : Set Γ} (h : S ⊆ T) : m S ≤ m T := by
    have H := add S (T \ S) Set.disjoint_sdiff_right
    rw [Set.union_diff_cancel h] at H
    linarith [pos (T \ S)]
  have h1 := mono (S := ((shear 3 * ·) '' B) ∪ ((shear 7 * ·) '' B)) (T := Bᶜ) (by
    rintro _ (⟨g,h,rfl⟩|⟨g,h,rfl⟩) <;> apply into _ (by decide) h)
  rw [add _ _ apart, inv, inv] at h1
  have h2 := mono (S := (swap * ·) '' Bᶜ) (T := B) (by
    rintro _ ⟨g,h,rfl⟩
    change ¬ |x g| ≤ |y g| at h
    change |x (swap * g)| ≤ |y (swap * g)|
    rw [wx,wy]; omega)
  rw [inv] at h2
  have H := add B Bᶜ disjoint_compl_right
  rw [Set.union_compl_self, full] at H
  linarith
