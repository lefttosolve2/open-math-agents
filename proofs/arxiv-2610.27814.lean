import OMAStatements.S_arxiv_2610_27814

open OMA.S_arxiv_2610_27814

namespace OMA.X_arxiv_2610_27814

private theorem expand_companion (z k r m s t : ℝ) :
    companion z k r m s t = z*r - r^2 + (z*m-2*k*r-r*m/2)*t +
      (z*s/2-k*m/2-m^2/4+r*s/2)*t^2 := by
  unfold companion cubic
  ring

end OMA.X_arxiv_2610_27814

open OMA.X_arxiv_2610_27814

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := by
  intro a b rL r rR z l k _ _ h₁ h₂ t
  let mL := (2*rL+4*r)/a
  let mR := -(4*r+2*rR)/b
  let sL := 6*((rL+r)/a^2)
  let sR := 6*((r+rR)/b^2)
  have hm : mR = mL - 4*(k-l) := by
    dsimp [mR,mL]
    linear_combination -2 * h₁
  have hs : sR = sL + 6*(k-l)*(1/b-1/a) := by
    dsimp [sR,sL]
    linear_combination 6 * h₂
  change companion z k r mR sR t - companion z l r mL sL t -
    (k-l)*((3*z*(1/b-1/a)+k+l)*t^2-4*z*t) = _
  rw [expand_companion, expand_companion,hm,hs]
  dsimp [mL,sL]
  linear_combination (3/2)*(k-l)*t^2 * h₁
