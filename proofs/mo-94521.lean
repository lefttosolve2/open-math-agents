import OMAStatements.S_mo_94521

open OMA.S_mo_94521

private def mo94521P : Submodule ℝ V where
  carrier := {x | x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' := by
    rintro x y ⟨hx₂, hxJ, hxK⟩ ⟨hy₂, hyJ, hyK⟩
    change (x.2 + y.2 = 0) ∧ (x.1 + y.1).imJ = 0 ∧ (x.1 + y.1).imK = 0
    simp [hx₂, hy₂, hxJ, hyJ, hxK, hyK]
  smul_mem' := by
    rintro r x ⟨hx₂, hxJ, hxK⟩
    change (r • x.2 = 0) ∧ (r • x.1).imJ = 0 ∧ (r • x.1).imK = 0
    simp [hx₂, hxJ, hxK]

private def mo94521L : Submodule ℝ V where
  carrier := {x | x.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2 = 0 at hx
    change y.2 = 0 at hy
    change x.2 + y.2 = 0
    simp [hx, hy]
  smul_mem' := by
    intro r x hx
    change x.2 = 0 at hx
    change r • x.2 = 0
    simp [hx]

private lemma mo94521Stable : stable I mo94521P := by
  intro x hx
  change x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0 at hx
  rcases hx with ⟨hx₂, hxJ, hxK⟩
  change I * x.2 = 0 ∧ (I * x.1).imJ = 0 ∧ (I * x.1).imK = 0
  refine ⟨by rw [hx₂, mul_zero], ?_, ?_⟩
  · rw [Quaternion.imJ_mul]
    simp [I, hxK]
  · rw [Quaternion.imK_mul]
    simp [I, hxJ]

private lemma mo94521DotZero (q : H) : dot 0 q = 0 := by
  change 0 * q.re + 0 * q.imI + 0 * q.imJ + 0 * q.imK = 0
  simp

theorem OMA.solution : type_of% @OMA.S_mo_94521.main := by
  refine ⟨mo94521P, mo94521L, fun _ => Iff.rfl, fun _ => Iff.rfl, mo94521Stable, ?_, ?_, ?_⟩
  · refine ⟨I, by norm_num [unitImag, dot, I], mo94521Stable, ?_⟩
    intro b hbre hperp x hx y hy
    change x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0 at hx
    change y.2 = 0 ∧ y.1.imJ = 0 ∧ y.1.imK = 0 at hy
    rcases hx with ⟨hx₂, hxJ, hxK⟩
    rcases hy with ⟨hy₂, hyJ, hyK⟩
    have hbI : b.imI = 0 := by simpa [dot, I] using hperp
    simp only [metric, act, hx₂, mul_zero, mo94521DotZero, add_zero]
    simp [dot, hxJ, hxK, hyJ, hyK, hbre, hbI]
  · intro x hx
    change x.2 = 0 at hx
    change I * x.2 = 0
    simp [hx]
  · rintro ⟨a, _, _, hnormal⟩
    have hzero (b : H) (hbre : b.re = 0) (hperp : dot a b = 0) :
        b.imI = 0 ∧ b.imJ = 0 := by
      have h := hnormal b hbre hperp (1, 0) (by change (0 : H) = 0; rfl)
        (b, 0) (by change (0 : H) = 0; rfl)
      have hd : dot b b = 0 := by
        simpa [metric, act, mo94521DotZero] using h
      unfold dot at hd
      constructor <;> nlinarith [sq_nonneg b.re, sq_nonneg b.imI,
        sq_nonneg b.imJ, sq_nonneg b.imK]
    by_cases haI : a.imI = 0
    · have h := hzero I rfl (by simp [dot, I, haI])
      norm_num [I] at h
    · let b : H := ⟨0, -a.imJ, a.imI, 0⟩
      have hperp : dot a b = 0 := by
        change a.re * 0 + a.imI * (-a.imJ) + a.imJ * a.imI + a.imK * 0 = 0
        ring
      exact haI (hzero b rfl hperp).2
