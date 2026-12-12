import OMAStatements.S_mo_503625
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_503625

theorem vec3_ext' (a b : Vec3) (h1 : a.vx = b.vx) (h2 : a.vy = b.vy) (h3 : a.vz = b.vz) :
    a = b := by
  cases a; cases b; simp_all

theorem solution' : type_of% @OMA.S_mo_503625.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro x c
    apply vec3_ext' <;> simp [stdToFrame, frameToStd, add3, smul3, X1, X2, X3] <;> ring
  · intro x v
    apply vec3_ext' <;> simp [stdToFrame, frameToStd, add3, smul3, X1, X2, X3] <;> ring
  · intro x
    simp [alphaForm, X1, X2, X3]
  · intro x f g df2 dg1
    simp [alphaForm, heisBracket, add3, smul3, X1, X2, X3]
    ring
  · intro x f g df2 dg1 hf hg h
    have h2 := congrArg Vec3.vy h
    have h3 := congrArg Vec3.vz h
    simp [heisBracket, add3, smul3, X1, X2, X3] at h2 h3
    rcases h2 with h2 | h2
    · exact hf h2
    · subst h2
      simp at h3
      rcases h3 with h3 | h3
      · exact hf h3
      · exact hg h3
  · intro x y z
    simp [prodChart, prodChartInv]
  · intro u v w
    simp [prodChart, prodChartInv]
  · intro u v w
    refine ⟨rfl, rfl, rfl⟩

end OMA.S_mo_503625

theorem OMA.solution : type_of% @OMA.S_mo_503625.main := OMA.S_mo_503625.solution'
