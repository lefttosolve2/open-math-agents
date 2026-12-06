import OMAStatements.S_mo_235793

-- Problem: Total transform of an effective Cartier divisor in blow-up
-- Disproof via the cuspidal cubic R = Q[X^2, X^3] inside S = Q[X],
-- maximal ideal m = ker(eval 0), a = X^2, f = X^3, d = 1.

open Polynomial OMA.S_mo_235793

namespace Mo235793Disproof

private noncomputable def cuspAlg : Subalgebra ℚ (Polynomial ℚ) :=
  Algebra.adjoin ℚ ({(X : Polynomial ℚ) ^ 2, (X : Polynomial ℚ) ^ 3} : Set (Polynomial ℚ))

private lemma cusp_coeff_one (p : Polynomial ℚ) (hp : p ∈ cuspAlg) : p.coeff 1 = 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · intro y hy
    rcases hy with rfl | rfl
    · simp
    · simp
  · intro r
    simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro x y _ _ hx hy
    rw [Polynomial.coeff_mul]
    simp [Finset.Nat.sum_antidiagonal_succ, hx, hy]

private lemma cusp_noetherian : IsNoetherianRing cuspAlg := by
  let a : cuspAlg := ⟨X ^ 2, Algebra.subset_adjoin (Or.inl rfl)⟩
  let f : cuspAlg := ⟨X ^ 3, Algebra.subset_adjoin (Or.inr rfl)⟩
  let φ : MvPolynomial (Fin 2) ℚ →+* cuspAlg :=
    (MvPolynomial.aeval (R := ℚ) (S₁ := cuspAlg) ![a, f]).toRingHom
  have hsurj : Function.Surjective φ := by
    rintro ⟨p, hp⟩
    have hmem : ∀ q (hq : q ∈ cuspAlg), ∃ u : MvPolynomial (Fin 2) ℚ, φ u = ⟨q, hq⟩ := by
      intro q hq
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hq
      · intro y hy
        rcases hy with rfl | rfl
        · refine ⟨MvPolynomial.X 0, Subtype.ext ?_⟩
          simp [φ, a]
        · refine ⟨MvPolynomial.X 1, Subtype.ext ?_⟩
          simp [φ, f]
      · intro r
        refine ⟨MvPolynomial.C r, Subtype.ext ?_⟩
        simp [φ]
      · intro x y hx hy ihx ihy
        rcases ihx with ⟨u, hu⟩
        rcases ihy with ⟨v, hv⟩
        refine ⟨u + v, Subtype.ext ?_⟩
        rw [map_add, Subalgebra.coe_add, hu, hv]
      · intro x y hx hy ihx ihy
        rcases ihx with ⟨u, hu⟩
        rcases ihy with ⟨v, hv⟩
        refine ⟨u * v, Subtype.ext ?_⟩
        rw [map_mul, Subalgebra.coe_mul, hu, hv]
    exact hmem p hp
  exact isNoetherianRing_of_surjective (MvPolynomial (Fin 2) ℚ) cuspAlg φ hsurj

end Mo235793Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235793.main) := by
  intro hmain
  have : IsNoetherianRing Mo235793Disproof.cuspAlg := Mo235793Disproof.cusp_noetherian
  let i : Mo235793Disproof.cuspAlg →+* Polynomial ℚ := Mo235793Disproof.cuspAlg.val.toRingHom
  have hi : Function.Injective i := Subtype.val_injective
  let ev0 : Mo235793Disproof.cuspAlg →+* ℚ := (Polynomial.evalRingHom (0 : ℚ)).comp i
  have hev0_surj : Function.Surjective ev0 := by
    intro q
    refine ⟨algebraMap ℚ Mo235793Disproof.cuspAlg q, ?_⟩
    simp [ev0, i]
  let m : Ideal Mo235793Disproof.cuspAlg := RingHom.ker ev0
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev0 hev0_surj
  let a : Mo235793Disproof.cuspAlg := ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩
  let f : Mo235793Disproof.cuspAlg := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩
  have ha_mem : a ∈ m := by
    change ev0 a = 0
    simp [ev0, i, a]
  have ha_ne : a ≠ 0 := by
    intro h0
    have hval : (X : Polynomial ℚ) ^ 2 = 0 := congrArg Subtype.val h0
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff 2) hval
    simp at hc
  have hf_mem : f ∈ m := by
    change ev0 f = 0
    simp [ev0, i, f]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hval : (X : Polynomial ℚ) ^ 3 = 0 := congrArg Subtype.val h0
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff 3) hval
    simp at hc
  have hdvd : ∀ x ∈ m, ∃ b : Polynomial ℚ, i a * b = i x := by
    intro x hx
    have h0 : x.val.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact hx
    have h1 : x.val.coeff 1 = 0 := Mo235793Disproof.cusp_coeff_one x.val x.2
    have hX2 : (X : Polynomial ℚ) ^ 2 ∣ x.val := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      interval_cases k
      · exact h0
      · exact h1
    rcases hX2 with ⟨b, hb⟩
    exact ⟨b, hb.symm⟩
  have hf_pow1 : f ∈ m ^ 1 := by
    simpa [pow_one] using hf_mem
  have hf_not_pow2 : f ∉ m ^ 2 := by
    intro hf2
    let K : Ideal Mo235793Disproof.cuspAlg := Ideal.comap i (Ideal.span {(X : Polynomial ℚ) ^ 4})
    have hm2_le : m ^ 2 ≤ K := by
      rw [pow_two]
      refine Ideal.mul_le.mpr fun x hx y hy => ?_
      rcases hdvd x hx with ⟨bx, hbx⟩
      rcases hdvd y hy with ⟨by_, hby⟩
      change i (x * y) ∈ Ideal.span {(X : Polynomial ℚ) ^ 4}
      rw [Ideal.mem_span_singleton]
      refine ⟨bx * by_, ?_⟩
      rw [map_mul, ← hbx, ← hby]
      change ((X : Polynomial ℚ) ^ 2 * bx) * ((X : Polynomial ℚ) ^ 2 * by_) =
        (X : Polynomial ℚ) ^ 4 * (bx * by_)
      ring
    have hfK : f ∈ K := hm2_le hf2
    change (X : Polynomial ℚ) ^ 3 ∈ Ideal.span {(X : Polynomial ℚ) ^ 4} at hfK
    rw [Ideal.mem_span_singleton] at hfK
    have hc := Polynomial.X_pow_dvd_iff.mp hfK 3 (by decide)
    simp at hc
  have heq := hmain Mo235793Disproof.cuspAlg (Polynomial ℚ) i hi m hm_max
    a f ha_mem ha_ne hf_mem hf_ne hdvd 1 hf_pow1 hf_not_pow2
  let B := chart i m a
  let a' : B := ⟨i a, Subring.subset_closure (Or.inl ⟨a, rfl⟩)⟩
  let f' : B := ⟨i f, Subring.subset_closure (Or.inl ⟨f, rfl⟩)⟩
  have hX_mem : (X : Polynomial ℚ) ∈ B := by
    refine Subring.subset_closure (Or.inr ⟨f, hf_mem, ?_⟩)
    change (X : Polynomial ℚ) ^ 2 * X = X ^ 3
    ring
  let t' : B := ⟨X, hX_mem⟩
  have h1_sat : (1 : B) ∈ saturation (Ideal.span {f'}) a' := by
    refine ⟨2, Ideal.mem_span_singleton.mpr ⟨t', ?_⟩⟩
    apply Subtype.ext
    change ((X : Polynomial ℚ) ^ 2) ^ 2 * 1 = X ^ 3 * X
    ring
  have ha'_rhs : a' ∈ saturation (Ideal.span {f'}) a' * (Ideal.span {a'}) ^ 1 := by
    rw [pow_one]
    have hmul := Ideal.mul_mem_mul h1_sat (Ideal.subset_span (Set.mem_singleton a'))
    simpa using hmul
  have ha'_lhs : a' ∈ Ideal.span {f'} := heq.symm ▸ ha'_rhs
  rcases Ideal.mem_span_singleton.mp ha'_lhs with ⟨q, hq⟩
  have h3dvd2 : (X : Polynomial ℚ) ^ 3 ∣ (X : Polynomial ℚ) ^ 2 := ⟨q.val, congrArg Subtype.val hq⟩
  have hc := Polynomial.X_pow_dvd_iff.mp h3dvd2 2 (by decide)
  simp at hc
