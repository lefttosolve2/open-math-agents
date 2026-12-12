import OMAReductions.R_oeis_a048820_R1

/-! A pointwise lower bound on slopes of the question-mark function at each crossing suffices. At depth nine all crossings lie between 24/55 and 7/16. On this interval the fractional linear curve has slope less than one third. Credit: @Oceanswave, using the crossing formulation of @julianibarz. -/
namespace OMA.R_oeis_a048820_R1_H3_R6
open Set OMA.S_oeis_a048820

def H1 : Prop :=
  ∀ f : ℝ→ℝ, IsMinkowskiQuestionMark f → ∀ z∈Icc (24/55:ℝ) (7/16),
    f z=(4+z)/(12-5*z) → ∃ δ>0,∀ t∈Icc (24/55:ℝ) (7/16),0 < |t-z| → |t-z| < δ →
      (1/3:ℝ)*(t-z)^2 < (f t-f z)*(t-z)

def H2 : Prop :=
  ∀ f : ℝ→ℝ, IsMinkowskiQuestionMark f → ∀ x∈Ioo (0:ℝ) 1, f x=(4+x)/(12-5*x) →
    ∀ y∈Ioo (0:ℝ) 1, f y=(4+y)/(12-5*y) → x<y →
    ∃ z∈Icc (24/55:ℝ) (7/16),f z=(4+z)/(12-5*z) ∧
      ∀ δ>0,∃ t∈Icc (24/55:ℝ) (7/16),0 < |t-z| ∧ |t-z| < δ ∧
        (f t-f z)*(t-z) ≤ (1/3:ℝ)*(t-z)^2

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro steep slow f hf x hx fx y hy fy
  have contradicts (a b : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
      (ca : f a=(4+a)/(12-5*a)) (cb : f b=(4+b)/(12-5*b)) (ab : a<b) : False := by
    obtain ⟨z,hz,cz,gaps⟩:=slow f hf a ha ca b hb cb ab
    obtain ⟨δ,pos,fast⟩:=steep f hf z hz cz
    obtain ⟨t,ht,ne,near,small⟩:=gaps δ pos
    exact (not_lt_of_ge small) (fast t ht ne near)
  rcases lt_trichotomy x y with lt|eq|gt
  · exact False.elim (contradicts x y hx hy fx fy lt)
  · exact eq
  · exact False.elim (contradicts y x hy hx fy fx gt)
end OMA.R_oeis_a048820_R1_H3_R6
