import OMAStatements.S_mo_278501
import Mathlib

/-!
Part 1: the cohomology projection kills exact forms, so the class c(t) of alpha(t)
satisfies c' = lam c; then exp(-lam t) c(t) has zero derivative, hence is constant.
Exactness of a closed form is the vanishing of its class, which gives both criteria.
Part 2: take C1 = R x R x R with d0 the first inclusion, d1 = 0, dStar = 0 and the
class map the projection on the last two coordinates; the flows are exp(lam t) times
a fixed exact, resp. non-exact, vector.
-/

open OMA.S_mo_278501 in
theorem OMA.solution : type_of% @OMA.S_mo_278501.main := by
  refine ⟨?_, ?_⟩
  · intro C0 C1 C2 H1 _ _ _ _ _ _ _ _ D lam α hM
    obtain ⟨hcl, hder⟩ := hM
    have hex : ∀ f, D.cohom (D.d0 f) = 0 :=
      fun f => (D.cohom_eq_zero_iff _ (D.d1_comp_d0 f)).mpr ⟨f, rfl⟩
    have hd : ∀ t : ℝ, HasDerivAt (fun s => D.cohom (α s)) (lam • D.cohom (α t)) t := by
      intro t
      have h := D.cohom.hasFDerivAt.comp_hasDerivAt t (hder t)
      have e : D.cohom (-(D.d0 (D.dStar (α t))) + lam • α t) = lam • D.cohom (α t) := by
        rw [map_add, map_neg, hex, neg_zero, zero_add, map_smul]
      rw [e] at h
      exact h
    have hg : ∀ t : ℝ,
        HasDerivAt (fun s => Real.exp (-(lam * s)) • D.cohom (α s)) 0 t := by
      intro t
      have h0 : HasDerivAt (fun s : ℝ => -(lam * s)) (-(lam * 1)) t :=
        ((hasDerivAt_id' t).const_mul lam).neg
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(lam * s)))
          (Real.exp (-(lam * t)) * (-(lam * 1))) t := h0.exp
      have h2 : HasDerivAt (fun s => Real.exp (-(lam * s)) • D.cohom (α s))
          (Real.exp (-(lam * t)) • (lam • D.cohom (α t)) +
            (Real.exp (-(lam * t)) * (-(lam * 1))) • D.cohom (α t)) t := h1.smul (hd t)
      have e : Real.exp (-(lam * t)) • (lam • D.cohom (α t)) +
          (Real.exp (-(lam * t)) * (-(lam * 1))) • D.cohom (α t) = 0 := by
        have e' : Real.exp (-(lam * t)) * lam + Real.exp (-(lam * t)) * (-(lam * 1)) = 0 := by
          ring
        rw [smul_smul, ← add_smul, e', zero_smul]
      rw [e] at h2
      exact h2
    have hsol : ∀ t : ℝ, D.cohom (α t) = Real.exp (lam * t) • D.cohom (α 0) := by
      intro t
      have hc : Real.exp (-(lam * t)) • D.cohom (α t) =
          Real.exp (-(lam * 0)) • D.cohom (α 0) :=
        is_const_of_deriv_eq_zero (f := fun s => Real.exp (-(lam * s)) • D.cohom (α s))
          (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
      rw [mul_zero, neg_zero, Real.exp_zero, one_smul] at hc
      rw [← hc, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have iff1 : IsHamiltonianFlow D α ↔ D.cohom (α 0) = 0 := by
      constructor
      · intro h
        exact (D.cohom_eq_zero_iff _ (hcl 0)).mpr (h 0)
      · intro h t
        apply (D.cohom_eq_zero_iff _ (hcl t)).mp
        rw [hsol t, h, smul_zero]
    exact ⟨hd, hsol, iff1, iff1.trans (D.cohom_eq_zero_iff _ (hcl 0))⟩
  · refine ⟨⟨ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ), 0, 0, fun _ => rfl,
      ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ), ?_⟩, ?_⟩
    · intro a _
      constructor
      · intro h
        exact ⟨a.1, Prod.ext rfl h⟩
      · rintro ⟨f, hf⟩
        rw [hf]
        rfl
    · intro lam
      have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (lam * s))
          (Real.exp (lam * t) * (lam * 1)) t :=
        fun t => ((hasDerivAt_id' t).const_mul lam).exp
      constructor
      · refine ⟨fun s => (Real.exp (lam * s), 0, 0), ⟨fun _ => rfl, ?_⟩,
          fun t => ⟨Real.exp (lam * t), rfl⟩, ?_⟩
        · intro t
          have h : HasDerivAt (fun s : ℝ => (Real.exp (lam * s), (0 : ℝ), (0 : ℝ)))
              (Real.exp (lam * t) * (lam * 1), (0 : ℝ), (0 : ℝ)) t :=
            (he t).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ)))
          have e : -((ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))
                ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) (Real.exp (lam * t), (0 : ℝ), (0 : ℝ)))) +
              lam • ((Real.exp (lam * t), (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) =
              (Real.exp (lam * t) * (lam * 1), (0 : ℝ), (0 : ℝ)) := by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · change -(0 : ℝ) + lam * Real.exp (lam * t) = Real.exp (lam * t) * (lam * 1)
              ring
            · change -(0 : ℝ) + lam * 0 = 0
              ring
            · change -(0 : ℝ) + lam * 0 = 0
              ring
          rw [← e] at h
          exact h
        · intro h
          have h1 : Real.exp (lam * 0) = 0 := congrArg Prod.fst h
          exact absurd h1 (Real.exp_pos _).ne'
      · refine ⟨fun s => (0, Real.exp (lam * s), 0), ⟨fun _ => rfl, ?_⟩, ?_, ?_⟩
        · intro t
          have h : HasDerivAt (fun s : ℝ => ((0 : ℝ), Real.exp (lam * s), (0 : ℝ)))
              ((0 : ℝ), Real.exp (lam * t) * (lam * 1), (0 : ℝ)) t :=
            (hasDerivAt_const t (0 : ℝ)).prodMk ((he t).prodMk (hasDerivAt_const t (0 : ℝ)))
          have e : -((ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))
                ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) ((0 : ℝ), Real.exp (lam * t), (0 : ℝ)))) +
              lam • (((0 : ℝ), Real.exp (lam * t), (0 : ℝ)) : ℝ × ℝ × ℝ) =
              ((0 : ℝ), Real.exp (lam * t) * (lam * 1), (0 : ℝ)) := by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · change -(0 : ℝ) + lam * 0 = 0
              ring
            · change -(0 : ℝ) + lam * Real.exp (lam * t) = Real.exp (lam * t) * (lam * 1)
              ring
            · change -(0 : ℝ) + lam * 0 = 0
              ring
          rw [← e] at h
          exact h
        · intro h
          have h1 : Real.exp (lam * 0) = 0 := congrArg Prod.fst h
          exact absurd h1 (Real.exp_pos _).ne'
        · rintro t ⟨f, hf⟩
          have h1 : Real.exp (lam * t) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hf
          exact absurd h1 (Real.exp_pos _).ne'
