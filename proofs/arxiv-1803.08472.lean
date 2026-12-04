import OMAStatements.S_arxiv_1803_08472

open OMA.S_arxiv_1803_08472 Set

namespace OMA.X_arxiv_1803_08472

private theorem bounds (q : ℝ × ℝ) (hq : q ∈ triangle) :
    0 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2-q.1 ≤ 3 ∧ 6 ≤ 3*q.1+2*q.2 ∧ 4*q.1+q.2 ≤ 8 := by
  let C := {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2-q.1 ≤ 3 ∧
    6 ≤ 3*q.1+2*q.2 ∧ 4*q.1+q.2 ≤ 8}
  have hv : vertices ⊆ C := by
    intro x hx
    simp only [vertices,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> norm_num [C]
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    have hx' := hx
    have hy' := hy
    change 0 ≤ x.1 ∧ x.1 ≤ 2 ∧ x.2-x.1 ≤ 3 ∧ 6 ≤ 3*x.1+2*x.2 ∧ 4*x.1+x.2 ≤ 8 at hx'
    change 0 ≤ y.1 ∧ y.1 ≤ 2 ∧ y.2-y.1 ≤ 3 ∧ 6 ≤ 3*y.1+2*y.2 ∧ 4*y.1+y.2 ≤ 8 at hy'
    obtain ⟨hx1,hx2,hx3,hx4,hx5⟩ := hx'
    obtain ⟨hy1,hy2,hy3,hy4,hy5⟩ := hy'
    change 0 ≤ a*x.1+b*y.1 ∧ a*x.1+b*y.1 ≤ 2 ∧
      (a*x.2+b*y.2)-(a*x.1+b*y.1) ≤ 3 ∧
      6 ≤ 3*(a*x.1+b*y.1)+2*(a*x.2+b*y.2) ∧
      4*(a*x.1+b*y.1)+(a*x.2+b*y.2) ≤ 8
    refine ⟨by positivity, ?_,?_,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hx2 ha,mul_le_mul_of_nonneg_left hy2 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx3 ha,mul_le_mul_of_nonneg_left hy3 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx4 ha,mul_le_mul_of_nonneg_left hy4 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx5 ha,mul_le_mul_of_nonneg_left hy5 hb]
  exact convexHull_min hv hC hq

private theorem A_mem : ((0,3):ℝ×ℝ) ∈ triangle := subset_convexHull ℝ vertices (by simp [vertices])
private theorem B_mem : ((1,4):ℝ×ℝ) ∈ triangle := subset_convexHull ℝ vertices (by simp [vertices])
private theorem C_mem : ((2,0):ℝ×ℝ) ∈ triangle := subset_convexHull ℝ vertices (by simp [vertices])

private theorem mid_mem : ((1,3/2):ℝ×ℝ) ∈ triangle := by
  have h := convex_convexHull ℝ vertices A_mem C_mem
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  change ((1,3/2):ℝ×ℝ) ∈ convexHull ℝ vertices
  convert h using 1
  apply Prod.ext <;> norm_num [Prod.smul_mk, Prod.mk_add_mk]

private theorem vertical (y : ℝ) (hy₁ : 3/2 ≤ y) (hy₂ : y ≤ 4) :
    ((1,y):ℝ×ℝ) ∈ triangle := by
  let b := (y-3/2)/(5/2)
  have hb₁ : 0 ≤ b := by dsimp [b]; positivity
  have hb₂ : b ≤ 1 := by dsimp [b]; linarith
  have hh := convex_convexHull ℝ vertices mid_mem B_mem
    (show 0 ≤ 1-b by linarith) hb₁ (show 1-b+b=1 by ring)
  change ((1,y):ℝ×ℝ) ∈ convexHull ℝ vertices
  convert hh using 1
  apply Prod.ext <;> dsimp [b] <;> ring

end OMA.X_arxiv_1803_08472

open OMA.X_arxiv_1803_08472 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  constructor
  · ext d
    constructor
    · rintro ⟨q,hq,he⟩
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := bounds q hq
      exact ⟨by exact_mod_cast (show (-2:ℝ) ≤ d by linarith),by exact_mod_cast (show (d:ℝ) ≤ 3 by linarith)⟩
    · rintro ⟨hd₁,hd₂⟩
      have hd₁' : (-2:ℝ) ≤ d := by exact_mod_cast hd₁
      have hd₂' : (d:ℝ) ≤ 3 := by exact_mod_cast hd₂
      let a := ((d:ℝ)+2)/5
      have ha : 0 ≤ a := by dsimp [a]; exact div_nonneg (by linarith) (by norm_num)
      have hb : 0 ≤ 1-a := by dsimp [a]; linarith
      refine ⟨a • ((0,3):ℝ×ℝ) + (1-a) • ((2,0):ℝ×ℝ),?_,?_⟩
      · exact convex_convexHull ℝ vertices A_mem C_mem ha hb (by ring)
      · dsimp [a]
        ring
  · ext d
    constructor
    · rintro ⟨x,y,hxy,rfl⟩
      obtain ⟨hx₁,hx₂,hd₃,hd₄,hd₅⟩ := bounds _ hxy
      dsimp only at hx₁ hx₂ hd₃ hd₄ hd₅
      have hx₁' : 0 ≤ x := by exact_mod_cast hx₁
      have hx₂' : x ≤ 2 := by exact_mod_cast hx₂
      have h₃ : y-x ≤ 3 := by exact_mod_cast hd₃
      have h₄ : 6 ≤ 3*x+2*y := by exact_mod_cast hd₄
      have h₅ : 4*x+y ≤ 8 := by exact_mod_cast hd₅
      simp only [mem_insert_iff,mem_singleton_iff]
      omega
    · intro h
      simp only [mem_insert_iff,mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact ⟨2,0,by simpa using C_mem,by decide⟩
      · exact ⟨1,2,by simpa using vertical 2 (by norm_num) (by norm_num),by decide⟩
      · exact ⟨1,3,by simpa using vertical 3 (by norm_num) (by norm_num),by decide⟩
      · exact ⟨0,3,by simpa using A_mem,by decide⟩
