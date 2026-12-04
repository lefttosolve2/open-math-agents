import OMAStatements.S_arxiv_2403_01531

namespace OMA.X_arxiv_2403_01531
open OMA.S_arxiv_2403_01531
lemma bound (k : ℤ) (x y z h : ℝ) (hx : (x,y,z,h) ∈ starSphere k) :
    -1 ≤ x+2*k ∧ x+2*k ≤ 1 := by
  rcases hx with ⟨hh,he⟩
  change ((x+2*(k:ℝ))^2+y^2+h)^2 + (z-4*(k:ℝ)*y)^2 = 1 at he
  have hle : (x+2*(k:ℝ))^2+y^2+h ≤ 1 := by
    nlinarith [sq_nonneg (z-4*(k:ℝ)*y), sq_nonneg ((x+2*(k:ℝ))^2+y^2+h-1)]
  constructor <;> nlinarith [sq_nonneg y, sq_nonneg (x+2*(k:ℝ)+1), sq_nonneg (x+2*(k:ℝ)-1)]
end OMA.X_arxiv_2403_01531
open OMA.S_arxiv_2403_01531 OMA.X_arxiv_2403_01531 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  constructor
  · intro k hk
    apply Set.disjoint_left.mpr
    rintro ⟨x,y,z,h⟩ hx hK
    have h₀ := bound 0 x y z h hx
    norm_num at h₀
    have h₁ := bound k x y z h hK
    have h' : (2:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast hk
    rcases le_or_gt 0 (k:ℝ) with ha|ha
    · rw [abs_of_nonneg ha] at h'; linarith
    · rw [abs_of_neg ha] at h'; linarith
  · ext ⟨x,y,z,h⟩
    constructor
    · rintro ⟨hx,hy⟩
      have h₀ := bound 0 x y z h hx
      have h₁ := bound 1 x y z h hy
      norm_num at h₀ h₁
      have he : x = -1 := by linarith
      subst x
      rcases hx with ⟨hh,hs⟩
      change (((-1:ℝ)+2*((0:ℤ):ℝ))^2+y^2+h)^2+(z-4*((0:ℤ):ℝ)*y)^2=1 at hs
      norm_num at hs
      have ht : y^2+h=0 := by nlinarith [sq_nonneg (y^2+h),sq_nonneg z,sq_nonneg y]
      have hyz : y=0 := by nlinarith [sq_nonneg y]
      have hhz : h=0 := by nlinarith
      subst h; subst y
      norm_num at hs
      have : z=0 := by nlinarith
      subst z; rfl
    · intro hp
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl,rfl,rfl,rfl⟩
      norm_num [starSphere]
