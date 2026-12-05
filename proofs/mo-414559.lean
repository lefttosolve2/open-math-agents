import OMAStatements.S_mo_414559
import Mathlib

/-!
The first two claims are computations with the exponential (`exp (n * 2πi) = 1` for integers `n`).
For the third, suppose such an `f` exists. The plane `ℂ × ℂ` is simply connected, so `f = exp ∘ g`
with `g` continuous. The functional equation says that `g (x + P, y) - g (x, y) - y` and
`g (x, y + P) - g (x, y)` are integer multiples of `P = 2πi`; by continuity and connectedness the
integers `n₁`, `n₂` do not depend on the point. Going from `(0, 0)` to `(P, P)` along the two
sides of the square then gives `n₁ P + n₂ P = n₂ P + P + n₁ P`, that is `P = 0`, which is absurd.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414559.main := by
  have hP0 : OMA.S_mo_414559.P ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨fun a => ⟨?_, fun z => Complex.exp_ne_zero _⟩, ?_, ?_⟩
  · show Differentiable ℂ (fun z : ℂ × ℂ => Complex.exp ((a.1 : ℂ) * z.2))
    exact (differentiable_snd.const_mul _).cexp
  · intro a b z
    simp only [OMA.S_mo_414559.factor, OMA.S_mo_414559.shift]
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(a.1 * b.2), ?_⟩
    simp only [OMA.S_mo_414559.P, Prod.fst_add]
    push_cast
    ring
  · rintro ⟨f, hfc, hf0, hfeq⟩
    have hsc : IsSimplyConnected (Set.univ : Set (ℂ × ℂ)) :=
      (Homeomorph.Set.univ (ℂ × ℂ)).toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨g, hgc, hg⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
      hfc.continuousOn (by
        rintro ⟨z, -, hz⟩
        exact hf0 z hz)
    have hgc' : Continuous g := continuousOn_univ.mp hgc
    have hg' : ∀ z, Complex.exp (g z) = f z := fun z => hg (Set.mem_univ z)
    have hconst : ∀ k : ℂ × ℂ → ℂ, Continuous k →
        (∀ z, ∃ n : ℤ, k z = n * OMA.S_mo_414559.P) →
        ∃ n : ℤ, ∀ z, k z = n * OMA.S_mo_414559.P := by
      intro k hk hint
      choose n hn using hint
      have hnc : Continuous n := by
        refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr ?_
        show Continuous fun z => ((n z : ℤ) : ℝ)
        have e : (fun z => ((n z : ℤ) : ℝ)) = fun z => (k z / OMA.S_mo_414559.P).re := by
          funext z
          rw [hn z, mul_div_cancel_right₀ _ hP0]
          simp
        rw [e]
        exact Complex.continuous_re.comp (hk.div_const _)
      exact ⟨n (0, 0), fun z => by
        rw [hn z, (PreconnectedSpace.constant inferInstance hnc : n z = n (0, 0))]⟩
    obtain ⟨n1, h1⟩ := hconst (fun z => g (z.1 + OMA.S_mo_414559.P, z.2) - g z - z.2)
      (by fun_prop) (fun z => by
        have hs : OMA.S_mo_414559.shift (1, 0) z = (z.1 + OMA.S_mo_414559.P, z.2) := by
          simp [OMA.S_mo_414559.shift]
        have hfac : OMA.S_mo_414559.factor (1, 0) z = Complex.exp z.2 := by
          simp [OMA.S_mo_414559.factor]
        have e := hfeq (1, 0) z
        rw [hs, hfac, ← hg', ← hg' z] at e
        have h0 := Complex.exp_ne_zero (g z)
        have h2 := Complex.exp_ne_zero z.2
        have e1 : Complex.exp (g (z.1 + OMA.S_mo_414559.P, z.2) - g z - z.2) = 1 := by
          rw [Complex.exp_sub, Complex.exp_sub, e]
          field_simp
        exact Complex.exp_eq_one_iff.mp e1)
    obtain ⟨n2, h2⟩ := hconst (fun z => g (z.1, z.2 + OMA.S_mo_414559.P) - g z)
      (by fun_prop) (fun z => by
        have hs : OMA.S_mo_414559.shift (0, 1) z = (z.1, z.2 + OMA.S_mo_414559.P) := by
          simp [OMA.S_mo_414559.shift]
        have hfac : OMA.S_mo_414559.factor (0, 1) z = 1 := by
          simp [OMA.S_mo_414559.factor]
        have e := hfeq (0, 1) z
        rw [hs, hfac, one_mul, ← hg', ← hg' z] at e
        have e1 : Complex.exp (g (z.1, z.2 + OMA.S_mo_414559.P) - g z) = 1 := by
          rw [Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]
        exact Complex.exp_eq_one_iff.mp e1)
    have E1 : g (0 + OMA.S_mo_414559.P, 0) - g (0, 0) - 0 = n1 * OMA.S_mo_414559.P := h1 (0, 0)
    have E3 : g (0 + OMA.S_mo_414559.P, OMA.S_mo_414559.P) - g (0, OMA.S_mo_414559.P)
        - OMA.S_mo_414559.P = n1 * OMA.S_mo_414559.P := h1 (0, OMA.S_mo_414559.P)
    have E2 : g (0, 0 + OMA.S_mo_414559.P) - g (0, 0) = n2 * OMA.S_mo_414559.P := h2 (0, 0)
    have E4 : g (OMA.S_mo_414559.P, 0 + OMA.S_mo_414559.P) - g (OMA.S_mo_414559.P, 0)
        = n2 * OMA.S_mo_414559.P := h2 (OMA.S_mo_414559.P, 0)
    rw [zero_add] at E1 E2 E3 E4
    exact hP0 (by linear_combination E1 + E4 - E2 - E3)
