import OMAStatements.S_mo_333425

/- Credit: @MattGaiser. Independent integer-period/irrationality proof.
Statement: @Genbox #90698. The registered explicit torus example is a
known construction; no general lifting theorem is claimed. -/

/-!
# A periodic base flow with no periodic lifted orbit

Source: https://mathoverflow.net/questions/333425
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This gives the product-torus example behind the observation about
lifting closed orbits. The base circle has period one. On the
invariant product torus, the two angular velocities are one and
sqrt(2), so no point returns at any positive time.
-/

namespace OMA.S_mo_333425

lemma whole :
    (∀ p : AngleCircle × AngleCircle, (flow 1 p).1 = p.1) ∧
    (∀ (p : AngleCircle × AngleCircle) (t : ℝ), 0 < t → flow t p ≠ p) := by
  constructor
  · intro p
    change p.1 + ((1 : ℝ) : AngleCircle) = p.1
    rw [AddCircle.coe_period, add_zero]
  · intro p t ht he
    have h1 : (t : AngleCircle) = 0 := by
      have hh := congrArg Prod.fst he
      change p.1 + (t : AngleCircle) = p.1 at hh
      exact add_left_cancel (hh.trans (add_zero p.1).symm)
    have h2 : ((Real.sqrt 2 * t : ℝ) : AngleCircle) = 0 := by
      have hh := congrArg Prod.snd he
      change p.2 + ((Real.sqrt 2*t:ℝ):AngleCircle) = p.2 at hh
      exact add_left_cancel (hh.trans (add_zero p.2).symm)
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h2
    simp only [zsmul_eq_mul, mul_one] at hm hn
    apply irrational_sqrt_two.ne_rational n m
    apply (eq_div_iff (show (m : ℝ) ≠ 0 by rw [hm]; exact ne_of_gt ht)).2
    rw [hm]
    exact hn.symm

end OMA.S_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := OMA.S_mo_333425.whole
