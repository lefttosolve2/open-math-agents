import OMAStatements.S_mo_334927

/-!
A finite set is bounded. Conversely let `V = Z(I) ⊆ ℂⁿ` be bounded, `‖x‖ ≤ R` on `V`. We show that
each coordinate takes only finitely many values on `V`, so `V` is finite.

Fix `i`. For real `t`, the point `c t = R + 1 + exp t` is not the `i`-th coordinate of a point of
`V`, so `x_i - c t` has no zero on `V`; by the Nullstellensatz there is a polynomial `q t` with
`q t * (x_i - c t) = 1` on `V`. The polynomial ring has countable dimension over `ℂ` and there are
uncountably many `t`, so the `q t` are linearly dependent: `∑ g t • q t = 0` over a finite set
`s`, not all `g t` zero. Multiplying by `∏ (x_i - c u)` shows that the nonzero one-variable
polynomial `P = ∑ g t ∏_{u ≠ t} (T - c u)` vanishes at `x_i` for every `x ∈ V`.
-/

open MvPolynomial Cardinal

namespace MO334927

variable {n : ℕ}

theorem exists_inverse (I : Ideal (MvPolynomial (Fin n) ℂ)) (i : Fin n) (c : ℂ)
    (hc : ∀ x : Fin n → ℂ, x ∈ zeroLocus ℂ I → x i ≠ c) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ x : Fin n → ℂ, x ∈ zeroLocus ℂ I →
      eval x q * (x i - c) = 1 := by
  have hz : zeroLocus ℂ (I ⊔ Ideal.span {X i - C c}) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    refine hc x (fun p hp => ?_) ?_
    · exact hx p (Ideal.mem_sup_left hp)
    · have h := hx (X i - C c) (Ideal.mem_sup_right (Ideal.subset_span rfl))
      rw [map_sub, aeval_X, aeval_C] at h
      exact sub_eq_zero.mp h
  have htop : I ⊔ Ideal.span {X i - C c} = ⊤ := by
    rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz,
      vanishingIdeal_empty]
  have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ I ⊔ Ideal.span {X i - C c} := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  refine ⟨q, fun x hx => ?_⟩
  have ha0 : eval x a = 0 := hx a ha
  have h2 := congrArg (eval x) hab
  rw [map_add, ha0, zero_add, map_mul, map_sub, eval_X, eval_C, map_one] at h2
  exact h2

theorem coord_finite (I : Ideal (MvPolynomial (Fin n) ℂ)) (R : ℝ)
    (hR : ∀ x : Fin n → ℂ, x ∈ zeroLocus ℂ I → ‖x‖ ≤ R) (i : Fin n) :
    ((fun x : Fin n → ℂ => x i) '' zeroLocus ℂ I).Finite := by
  classical
  have hc : ∀ (t : ℝ) (x : Fin n → ℂ), x ∈ zeroLocus ℂ I →
      x i ≠ ((R + 1 + Real.exp t : ℝ) : ℂ) := by
    intro t x hx h
    have h1 := (norm_le_pi_norm x i).trans (hR x hx)
    rw [h, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := le_abs_self (R + 1 + Real.exp t)
    have h3 := Real.exp_pos t
    linarith
  choose q hq using fun t : ℝ => exists_inverse I i ((R + 1 + Real.exp t : ℝ) : ℂ) (hc t)
  have hnli : ¬ LinearIndependent ℂ q := fun hli => by
    have h1 := hli.cardinal_le_rank
    rw [← (basisMonomials (Fin n) ℂ).mk_eq_rank'', Cardinal.mk_real] at h1
    exact absurd (h1.trans Cardinal.mk_le_aleph0) (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨s, g, hsum, t₀, ht₀, hg₀⟩ := not_linearIndependent_iff.mp hnli
  let c : ℝ → ℂ := fun t => ((R + 1 + Real.exp t : ℝ) : ℂ)
  have hcinj : Function.Injective c := fun t u h => by
    have h1 : R + 1 + Real.exp t = R + 1 + Real.exp u := Complex.ofReal_injective h
    exact Real.exp_injective (by linarith)
  let P : Polynomial ℂ :=
    ∑ t ∈ s, Polynomial.C (g t) * ∏ u ∈ s.erase t, (Polynomial.X - Polynomial.C (c u))
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 : P.eval (c t₀) = g t₀ * ∏ u ∈ s.erase t₀, (c t₀ - c u) := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      refine Finset.sum_eq_single t₀ (fun t _ hne => ?_) (fun h => absurd ht₀ h)
      rw [Finset.prod_eq_zero (f := fun u => c t₀ - c u)
        (Finset.mem_erase.mpr ⟨Ne.symm hne, ht₀⟩) (sub_self _), mul_zero]
    rw [h0, Polynomial.eval_zero] at h1
    refine mul_ne_zero hg₀ (Finset.prod_ne_zero_iff.mpr fun u hu => ?_) h1.symm
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hu).1 (hcinj h).symm
  refine (P.roots.toFinset.finite_toSet).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
  have hinv : ∀ t, eval x (q t) * (x i - c t) = 1 := fun t => hq t x hx
  have hsum' : ∑ t ∈ s, g t * eval x (q t) = 0 := by
    have h1 := congrArg (eval x) hsum
    simpa [map_sum, smul_eval] using h1
  have hterm : ∀ t ∈ s, g t * ∏ u ∈ s.erase t, (x i - c u)
      = (g t * eval x (q t)) * ∏ u ∈ s, (x i - c u) := by
    intro t ht
    rw [← Finset.mul_prod_erase s (fun u => x i - c u) ht]
    calc g t * ∏ u ∈ s.erase t, (x i - c u)
        = g t * ((eval x (q t) * (x i - c t)) * ∏ u ∈ s.erase t, (x i - c u)) := by
          rw [hinv t, one_mul]
      _ = g t * eval x (q t) * ((x i - c t) * ∏ u ∈ s.erase t, (x i - c u)) := by ring
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum', zero_mul]

end MO334927

theorem OMA.solution : type_of% @OMA.S_mo_334927.main := by
  intro n I
  constructor
  · intro hb
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    refine Set.Finite.subset
      (Set.Finite.pi fun i => MO334927.coord_finite I R (fun x hx => hR x hx) i) fun x hx => ?_
    exact fun i _ => ⟨x, hx, rfl⟩
  · intro hfin
    exact hfin.isBounded
