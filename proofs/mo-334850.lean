import OMAStatements.S_mo_334850
import Mathlib

namespace OMA.P334850

def go (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: t => (k * t.headD 0 + a) :: go (k + 1) t

def row : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => 0 :: go 1 (row n)

def altSum : List ℕ → ℤ
  | [] => 0
  | a :: t => (a : ℤ) - altSum t

theorem go_length (k : ℕ) (r : List ℕ) : (go k r).length = r.length := by
  induction r generalizing k with
  | nil => rfl
  | cons a t ih => simp [go, ih]

theorem row_length (n : ℕ) : (row n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row, go_length, ih]

theorem go_getD (r : List ℕ) (k i : ℕ) :
    (go k r).getD i 0 = (k + i) * r.getD (i + 1) 0 + r.getD i 0 := by
  induction r generalizing k i with
  | nil => simp [go]
  | cons a t ih =>
    cases i with
    | zero =>
      cases t <;> simp [go]
    | succ i =>
      simp only [go, List.getD_cons_succ]
      rw [ih]
      ring_nf

theorem row_getD (n k : ℕ) : (row n).getD k 0 = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [row, Nat.stirlingSecond]
  | succ n ih =>
    cases k with
    | zero => simp [row, Nat.stirlingSecond]
    | succ k =>
      simp only [row, List.getD_cons_succ]
      rw [go_getD, ih, ih, Nat.stirlingSecond_succ_succ]
      ring

theorem altSum_eq (l : List ℕ) :
    ∑ k ∈ Finset.range l.length, (-1 : ℤ) ^ k * (l.getD k 0 : ℤ) = altSum l := by
  induction l with
  | nil => simp [altSum]
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', altSum, ← ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ, pow_zero, one_mul]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring

theorem Bpm_eq (n : ℕ) : OMA.S_mo_334850.Bpm n = altSum (row n) := by
  rw [← altSum_eq, row_length]
  unfold OMA.S_mo_334850.Bpm
  apply Finset.sum_congr rfl
  intro k _
  rw [row_getD]

theorem v_of (x : ℤ) (k : ℕ) (h1 : (2:ℤ) ^ k ∣ x) (h2 : ¬ (2:ℤ) ^ (k + 1) ∣ x) :
    padicValInt 2 x = k := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h2 (dvd_zero _)
  have a1 := (padicValInt_dvd_iff (p := 2) k x).1 (by exact_mod_cast h1)
  have a2 : ¬ (x = 0 ∨ k + 1 ≤ padicValInt 2 x) := fun h =>
    h2 (by exact_mod_cast (padicValInt_dvd_iff (p := 2) (k + 1) x).2 h)
  omega

theorem r38 : altSum (row 38) % 512 = 384 := by decide +kernel
theorem r62 : altSum (row 62) % 512 = 288 := by decide +kernel
theorem r86 : altSum (row 86) % 512 = 320 := by decide +kernel
theorem r110 : altSum (row 110) % 512 = 480 := by decide +kernel
theorem r134 : altSum (row 134) % 512 = 256 := by decide +kernel
theorem r158 : altSum (row 158) % 512 = 160 := by decide +kernel
theorem r182 : altSum (row 182) % 512 = 192 := by decide +kernel
theorem r326 : altSum (row 326) % 512 = 0 := by decide +kernel


theorem v38 : padicValInt 2 (OMA.S_mo_334850.Bpm 38) = 7 := by
  rw [Bpm_eq]
  have h := r38
  generalize altSum (row 38) = x at h ⊢
  apply v_of
  · norm_num
    omega
  · norm_num
    omega

theorem v62 : padicValInt 2 (OMA.S_mo_334850.Bpm 62) = 5 := by
  rw [Bpm_eq]
  have h := r62
  generalize altSum (row 62) = x at h ⊢
  apply v_of
  · norm_num
    omega
  · norm_num
    omega

theorem v86 : padicValInt 2 (OMA.S_mo_334850.Bpm 86) = 6 := by
  rw [Bpm_eq]
  have h := r86
  generalize altSum (row 86) = x at h ⊢
  apply v_of
  · norm_num
    omega
  · norm_num
    omega

theorem v110 : padicValInt 2 (OMA.S_mo_334850.Bpm 110) = 5 := by
  rw [Bpm_eq]
  have h := r110
  generalize altSum (row 110) = x at h ⊢
  apply v_of
  · norm_num
    omega
  · norm_num
    omega

theorem v134 : padicValInt 2 (OMA.S_mo_334850.Bpm 134) = 8 := by
  rw [Bpm_eq]
  have h := r134
  generalize altSum (row 134) = x at h ⊢
  apply v_of
  · norm_num
    omega
  · norm_num
    omega

theorem v158 : padicValInt 2 (OMA.S_mo_334850.Bpm 158) = 5 := by
  rw [Bpm_eq]
  have h := r158
  generalize altSum (row 158) = x at h ⊢
  apply v_of
  · norm_num
    omega
  · norm_num
    omega

theorem v182 : padicValInt 2 (OMA.S_mo_334850.Bpm 182) = 6 := by
  rw [Bpm_eq]
  have h := r182
  generalize altSum (row 182) = x at h ⊢
  apply v_of
  · norm_num
    omega
  · norm_num
    omega

end OMA.P334850

open OMA.P334850 in
theorem OMA.solution : type_of% @OMA.S_mo_334850.main := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨1, by decide, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      omega
    · norm_num
      rw [Int.ModEq, Bpm_eq, Bpm_eq]
      have h1 := r38
      have h2 := r86
      generalize altSum (row 38) = x at h1 ⊢
      generalize altSum (row 86) = y at h2 ⊢
      omega
  · refine ⟨1, by decide, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      norm_num at hi
      obtain ⟨h1, h2⟩ := hi
      interval_cases i
      · exact absurd rfl hne
      · norm_num [v38, v62]
      · norm_num [v38, v86]
    · norm_num
      rw [Int.ModEq, Bpm_eq, Bpm_eq]
      have h1 := r38
      have h2 := r134
      generalize altSum (row 38) = x at h1 ⊢
      generalize altSum (row 134) = y at h2 ⊢
      omega
  · refine ⟨5, by decide, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      norm_num at hi
      obtain ⟨h1, h2⟩ := hi
      interval_cases i
      · norm_num [v38, v134]
      · norm_num [v62, v134]
      · norm_num [v86, v134]
      · norm_num [v110, v134]
      · exact absurd rfl hne
      · norm_num [v158, v134]
      · norm_num [v182, v134]
    · norm_num
      rw [Int.ModEq, Bpm_eq, Bpm_eq]
      have h1 := r134
      have h2 := r326
      generalize altSum (row 134) = x at h1 ⊢
      generalize altSum (row 326) = y at h2 ⊢
      omega
