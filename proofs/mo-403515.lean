import OMAStatements.S_mo_403515

open OMA.S_mo_403515

lemma zpow_exp_aux (ω : ℝ) (hω : 0 < ω) (n : ℤ) (x : ℝ) (hx : 0 < x) :
    Real.exp (Real.log x + n * Real.log ω) = ω ^ n * x := by
  rw [Real.exp_add, Real.exp_log hx, mul_comm (n : ℝ), Real.exp_mul, Real.exp_log hω, Real.rpow_intCast, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_403515.main := by
  refine ⟨?_, ?_⟩
  · intro G A _ a
    have key : ∀ (f : {f : G → A // ∀ (n : ℤ) (x : G), f (a ^ n * x) = f x}) (x y : G),
        (QuotientGroup.rightRel (Subgroup.zpowers a)) x y → f.1 x = f.1 y := by
      intro f x y h
      rw [QuotientGroup.rightRel_apply] at h
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
      have : y = a ^ n * x := by
        rw [hn]; group
      rw [this, f.2]
    refine ⟨⟨fun F => ⟨fun x => F (Quotient.mk _ x), ?_⟩,
      fun f => Quotient.lift f.1 (key f), ?_, ?_⟩, ?_⟩
    · intro n x
      refine congrArg F (Quotient.sound ?_)
      show (QuotientGroup.rightRel (Subgroup.zpowers a)) _ _
      rw [QuotientGroup.rightRel_apply]
      exact ⟨-n, by simp⟩
    · intro F
      funext q
      induction q using Quotient.ind
      rfl
    · intro f
      apply Subtype.ext
      rfl
    · intro F x
      rfl
  · intro ω hω f
    constructor
    · intro h t
      have := h 1 ⟨Real.exp t, Real.exp_pos t⟩
      simp only [zpow_one] at this
      show f ⟨Real.exp (t + Real.log ω), _⟩ = f ⟨Real.exp t, _⟩
      rw [← this]
      congr 1
      apply Subtype.ext
      simp only
      rw [Real.exp_add, Real.exp_log hω, mul_comm]
    · intro h n x
      have hp := (h.int_mul n) (Real.log x.1)
      have e := zpow_exp_aux ω hω n x.1 x.2
      have h1 : (⟨ω ^ n * x.1, mul_pos (zpow_pos hω n) x.2⟩ : {x : ℝ // 0 < x}) =
          ⟨Real.exp (Real.log x.1 + n * Real.log ω), Real.exp_pos _⟩ :=
        Subtype.ext e.symm
      have h3 : (⟨Real.exp (Real.log x.1), Real.exp_pos _⟩ : {x : ℝ // 0 < x}) = x :=
        Subtype.ext (Real.exp_log x.2)
      rw [h1]
      refine hp.trans ?_
      simp only [h3]
