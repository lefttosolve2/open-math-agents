import OMAStatements.S_mo_232651

open OMA.S_mo_232651

def ratDg : Two ℚ ℚ where
  d := LinearMap.id
  b := 0
  r := LinearMap.mul ℚ ℚ
  alt := by simp
  jac := by simp
  rep := by
    intro x y u
    change x * (y * u) = 0 * u + y * (x * u)
    ring
  der := by
    intro x y
    change 0 = x * y - y * x
    ring

def zeroStrictRat : Strict ratDg ratDg where
  f := 0
  g := 0
  chain := by simp
  br := by simp
  act := by simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232651.main) := by
  intro h
  have hqi : QI ratDg.d ratDg.d zeroStrictRat.f zeroStrictRat.g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx _
      exact hx
    · intro z hz
      exact ⟨0, rfl, hz.symm⟩
    · intro u _
      exact ⟨u, rfl⟩
    · intro v
      refine ⟨0, v, ?_⟩
      change v = 0 + v
      simp
  have ht := h ℚ ℚ ℚ ℚ ratDg ratDg zeroStrictRat (1 : ℚ) hqi
  have hk : tw ratDg 1 1 = 0 := by
    change (1 : ℚ) - 1 * 1 = 0
    norm_num
  exact one_ne_zero (ht.1 1 hk rfl)
