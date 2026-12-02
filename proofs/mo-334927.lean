import OMAStatements.S_mo_334927
import Mathlib

namespace OMA.S_mo_334927

private lemma aeval_norm_le {n : ℕ} (p : MvPolynomial (Fin n) ℂ) {M : ℝ}
    {x : Fin n → ℂ} (hx : ∀ i, ‖x i‖ ≤ M) :
    ‖MvPolynomial.aeval x p‖ ≤
      ∑ e ∈ p.support, ‖MvPolynomial.coeff e p‖ * M ^ (e.sum fun _ k => k) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  · rw [Algebra.algebraMap_self, RingHom.id_apply]
  · calc ∏ i ∈ e.support, ‖x i ^ e i‖
        = ∏ i ∈ e.support, ‖x i‖ ^ e i := by simp [norm_pow]
      _ ≤ ∏ i ∈ e.support, M ^ e i :=
          Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) _)
      _ = M ^ (e.sum fun _ k => k) := by
          rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]

private theorem p_main : ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)),
    Bornology.IsBounded (MvPolynomial.zeroLocus ℂ I) ↔
      (MvPolynomial.zeroLocus ℂ I).Finite := by
  intro n I
  refine ⟨fun hbdd => ?_, fun hfin => hfin.isBounded⟩
  by_cases hItop : I = ⊤
  · rw [hItop, MvPolynomial.zeroLocus_top]
    exact Set.finite_empty
  obtain ⟨s, _, g, hinj, hint⟩ :=
    _root_.exists_integral_inj_algHom_of_quotient I hItop
  cases s with
  | zero =>
    let e : MvPolynomial (Fin 0) ℂ ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    have hg_eq : ∀ r : MvPolynomial (Fin 0) ℂ,
        g r = Ideal.Quotient.mk I (MvPolynomial.C (e r)) := by
      intro r
      have hr : r = MvPolynomial.C (e r) := by
        simpa [e] using (e.symm_apply_apply r).symm
      conv_lhs => rw [hr]
      change g (algebraMap ℂ (MvPolynomial (Fin 0) ℂ) (e r)) =
        algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I) (e r)
      exact g.commutes (e r)
    have hpoly : ∀ i : Fin n, ∃ P : Polynomial ℂ, P ≠ 0 ∧
        ∀ x ∈ MvPolynomial.zeroLocus ℂ I, Polynomial.eval (x i) P = 0 := by
      intro i
      obtain ⟨Q, hQmon, hQeval⟩ := hint (Ideal.Quotient.mk I (MvPolynomial.X i))
      let P : Polynomial ℂ := Q.map e.toRingHom
      refine ⟨P, (hQmon.map e.toRingHom).ne_zero, fun x hx => ?_⟩
      have hmem : Polynomial.aeval (MvPolynomial.X i) P ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change Ideal.Quotient.mk I (Polynomial.eval₂ (algebraMap ℂ (MvPolynomial (Fin n) ℂ))
          (MvPolynomial.X i) (Q.map e.toRingHom)) = 0
        rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
        have hring : (Ideal.Quotient.mk I).comp ((algebraMap ℂ (MvPolynomial (Fin n) ℂ)).comp e.toRingHom) =
            g.toRingHom := by
          refine RingHom.ext fun r => ?_
          change Ideal.Quotient.mk I (MvPolynomial.C (e r)) = g r
          exact (hg_eq r).symm
        rw [hring]
        exact hQeval
      have hzero := hx _ hmem
      have haeval : MvPolynomial.aeval x (Polynomial.aeval (MvPolynomial.X (R := ℂ) i) P) =
          Polynomial.eval (x i) P := by
        change (MvPolynomial.aeval x).toRingHom
          (Polynomial.eval₂ (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) (MvPolynomial.X i) P) = _
        rw [Polynomial.hom_eval₂]
        have hcomp : (MvPolynomial.aeval x).toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) =
            RingHom.id ℂ := by
          ext c; simp
        rw [hcomp, Polynomial.eval₂_id]
        simp
      rwa [haeval] at hzero
    choose P hPne hPeval using hpoly
    have hsub : MvPolynomial.zeroLocus ℂ I ⊆
        Set.pi Set.univ (fun i => ((P i).roots.toFinset : Set ℂ)) := by
      intro x hx i _
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hPne i),
        Polynomial.IsRoot.def]
      exact hPeval i x hx
    exact (Set.Finite.pi fun i => Finset.finite_toSet _).subset hsub
  | succ d =>
    exfalso
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := I) (g (MvPolynomial.X (0 : Fin (d + 1))))
    have hsurj : ∀ c : ℂ, ∃ x ∈ MvPolynomial.zeroLocus ℂ I, MvPolynomial.aeval x p = c := by
      intro c
      let R := MvPolynomial (Fin n) ℂ ⧸ I
      let : Algebra (MvPolynomial (Fin (d + 1)) ℂ) R := g.toRingHom.toAlgebra
      have : Algebra.IsIntegral (MvPolynomial (Fin (d + 1)) ℂ) R :=
        Algebra.isIntegral_def.mpr hint
      let mc : Ideal (MvPolynomial (Fin (d + 1)) ℂ) :=
        MvPolynomial.vanishingIdeal ℂ {fun _ : Fin (d + 1) => c}
      have hker : RingHom.ker (algebraMap (MvPolynomial (Fin (d + 1)) ℂ) R) ≤ mc := by
        intro r hr
        rw [RingHom.mem_ker] at hr
        have hgr : g r = 0 := hr
        have hr0 : r = 0 := hinj (by rw [map_zero]; exact hgr)
        rw [hr0]
        exact mc.zero_mem
      obtain ⟨Q, hQmax, hQcomap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral mc hker
      let N : Ideal (MvPolynomial (Fin n) ℂ) := Q.comap (Ideal.Quotient.mk I)
      have hNmax : N.IsMaximal :=
        Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      obtain ⟨x, hxN⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hNmax
      refine ⟨x, ?_, ?_⟩
      · intro q hq
        have hqN : q ∈ N := by
          change Ideal.Quotient.mk I q ∈ Q
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hq]
          exact Q.zero_mem
        rw [hxN, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hqN
        exact hqN
      · have hXmc : MvPolynomial.X (0 : Fin (d + 1)) - MvPolynomial.C c ∈ mc := by
          rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
          simp
        have hgQ : g (MvPolynomial.X (0 : Fin (d + 1)) - MvPolynomial.C c) ∈ Q := by
          rw [← hQcomap] at hXmc
          exact hXmc
        have hpN : p - MvPolynomial.C c ∈ N := by
          change Ideal.Quotient.mk I (p - MvPolynomial.C c) ∈ Q
          rw [map_sub, hp]
          have hgc : g (MvPolynomial.C c) = Ideal.Quotient.mk I (MvPolynomial.C c) := by
            change g (algebraMap ℂ (MvPolynomial (Fin (d + 1)) ℂ) c) =
              algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I) c
            exact g.commutes c
          rw [← hgc, ← map_sub]
          exact hgQ
        rw [hxN, MvPolynomial.mem_vanishingIdeal_singleton_iff, map_sub, MvPolynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hpN
        exact hpN
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℂ)).mp hbdd
    let M : ℝ := max B 1
    have hM1 : 1 ≤ M := le_max_right B 1
    let K : ℝ := ∑ e ∈ p.support, ‖MvPolynomial.coeff e p‖ * M ^ (e.sum fun _ k => k)
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun e _ => by positivity
    obtain ⟨x, hxmem, hxeval⟩ := hsurj ((K + 1 : ℝ) : ℂ)
    have hxM : ∀ i : Fin n, ‖x i‖ ≤ M := by
      intro i
      have hxb : x ∈ Metric.closedBall (0 : Fin n → ℂ) B := hB hxmem
      rw [Metric.mem_closedBall, dist_zero_right] at hxb
      exact (norm_le_pi_norm x i).trans (hxb.trans (le_max_left B 1))
    have hle := aeval_norm_le p hxM
    rw [hxeval, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
    linarith

end OMA.S_mo_334927

theorem OMA.solution : type_of% @OMA.S_mo_334927.main := OMA.S_mo_334927.p_main
