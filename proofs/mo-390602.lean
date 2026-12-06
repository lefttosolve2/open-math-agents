import OMAStatements.S_mo_390602

-- Problem: Calculating the polynomials which are invariant under the action of a simple finite group
-- Upstream: formal-conjectures statements/mo-390602.lean:0 (declaration OMA.S_mo_390602.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open MvPolynomial
open scoped BigOperators Classical

namespace Mo390602Proof

open OMA.S_mo_390602

private lemma eval_substitute {d : ℕ} (M : Mat d) (v : Fin d → ℂ) (p : Poly d) :
    eval v (substitute M p) = eval (M.mulVec v) p := by
  have h : (eval v).comp (substitute M).toRingHom = eval (M.mulVec v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [substitute]
    · intro i
      simp [substitute, Matrix.mulVec, dotProduct]
  exact RingHom.congr_fun h p

private lemma substitute_comp {d : ℕ} (M N : Mat d) (p : Poly d) :
    substitute M (substitute N p) = substitute (N * M) p := by
  apply MvPolynomial.funext
  intro v
  rw [eval_substitute, eval_substitute, eval_substitute, Matrix.mulVec_mulVec]

private lemma reynolds_apply {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) :
    reynolds ρ p = ((Fintype.card G : ℂ)⁻¹) • ∑ h : G, substitute (ρ h) p := by
  unfold reynolds
  rw [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
  rfl

private lemma substitute_reynolds {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (g : G) (p : Poly d) :
    substitute (ρ g) (reynolds ρ p) = reynolds ρ p := by
  rw [reynolds_apply, map_smul, map_sum]
  have hsum : (∑ h : G, substitute (ρ g) (substitute (ρ h) p)) =
      ∑ h : G, substitute (ρ h) p := by
    have hstep : ∀ h : G, substitute (ρ g) (substitute (ρ h) p) = substitute (ρ (h * g)) p := by
      intro h
      rw [substitute_comp, map_mul]
    simp_rw [hstep]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
  rw [hsum]

private lemma reynolds_eq_self {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) (hinv : ∀ g : G, substitute (ρ g) p = p) :
    reynolds ρ p = p := by
  rw [reynolds_apply]
  simp_rw [hinv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card G) p, smul_smul]
  have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [inv_mul_cancel₀ hne, one_smul]

private lemma totalDegree_linear_form {d : ℕ} (M : Mat d) (i : Fin d) :
    (∑ j : Fin d, C (M i j) * (X j : Poly d)).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  calc (C (M i j) * (X j : Poly d)).totalDegree
      ≤ (C (M i j)).totalDegree + (X j : Poly d).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + 1 := Nat.add_le_add (by simp) (by simp)
    _ = 1 := zero_add 1

private lemma totalDegree_substitute_monomial {d : ℕ} (M : Mat d) (e : Fin d →₀ ℕ) (c : ℂ) :
    (substitute M (monomial e c)).totalDegree ≤ e.sum fun _ k => k := by
  have h1 : substitute M (monomial e c) =
      C c * ∏ i ∈ e.support, (∑ j : Fin d, C (M i j) * (X j : Poly d)) ^ (e i) := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    congr 1
    · simp [substitute]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow]
      simp [substitute]
  rw [h1]
  calc (C c * ∏ i ∈ e.support, (∑ j : Fin d, C (M i j) * (X j : Poly d)) ^ (e i)).totalDegree
      ≤ (C c).totalDegree +
          (∏ i ∈ e.support, (∑ j : Fin d, C (M i j) * (X j : Poly d)) ^ (e i)).totalDegree :=
        totalDegree_mul _ _
    _ = (∏ i ∈ e.support, (∑ j : Fin d, C (M i j) * (X j : Poly d)) ^ (e i)).totalDegree := by
        simp
    _ ≤ ∑ i ∈ e.support, ((∑ j : Fin d, C (M i j) * (X j : Poly d)) ^ (e i)).totalDegree :=
        totalDegree_finsetProd e.support fun i => (∑ j : Fin d, C (M i j) * (X j : Poly d)) ^ (e i)
    _ ≤ ∑ i ∈ e.support, e i * (∑ j : Fin d, C (M i j) * (X j : Poly d)).totalDegree :=
        Finset.sum_le_sum (f := fun i => ((∑ j : Fin d, C (M i j) * (X j : Poly d)) ^ (e i)).totalDegree)
          fun i _ => totalDegree_pow _ _
    _ ≤ ∑ i ∈ e.support, e i * 1 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (totalDegree_linear_form M i)
    _ = e.sum fun _ k => k := by simp [Finsupp.sum]

private lemma totalDegree_substitute_le {d : ℕ} (M : Mat d) (p : Poly d) :
    (substitute M p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun e he => ?_
  exact (totalDegree_substitute_monomial M e (p.coeff e)).trans (le_totalDegree he)

private lemma totalDegree_reynolds_le {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) :
    (reynolds ρ p).totalDegree ≤ p.totalDegree := by
  rw [reynolds_apply]
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun g _ => totalDegree_substitute_le (ρ g) p

private lemma finite_exponents (d n : ℕ) : Finite (Exponents d n) := by
  let f : Exponents d n → (Fin d → Fin (n + 1)) := fun e i =>
    ⟨e.val i, by
      have hle : e.val i ≤ e.val.sum fun _ k => k := by
        by_cases hi : i ∈ e.val.support
        · exact Finset.single_le_sum (f := fun j => e.val j) (fun _ _ => Nat.zero_le _) hi
        · have h0 : e.val i = 0 := Finsupp.notMem_support_iff.mp hi
          omega
      have := e.property
      omega⟩
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    apply Subtype.ext
    ext i
    have hi := congrArg Fin.val (congrFun heq i)
    exact hi
  exact Finite.of_injective f hfinj

private def invSubmodule {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (n : ℕ) : Submodule ℂ (Poly d) where
  carrier := {p | p.totalDegree ≤ n ∧ ∀ (g : G) (v : Fin d → ℂ), eval ((ρ g).mulVec v) p = eval v p}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    refine ⟨(totalDegree_add p q).trans (max_le hp.1 hq.1), fun g v => ?_⟩
    simp [hp.2 g v, hq.2 g v]
  smul_mem' := by
    intro c p hp
    refine ⟨(totalDegree_smul_le c p).trans hp.1, fun g v => ?_⟩
    simp [hp.2 g v]

private lemma span_averaged_eq_invSubmodule {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (n : ℕ) :
    Submodule.span ℂ (Set.range (averagedMonomial (n := n) ρ)) = invSubmodule ρ n := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    refine ⟨?_, fun g v => ?_⟩
    · calc (averagedMonomial ρ e).totalDegree
          ≤ (monomial e.val (1 : ℂ)).totalDegree := totalDegree_reynolds_le ρ _
        _ ≤ e.val.sum fun _ k => k := by
            rw [totalDegree_monomial _ (one_ne_zero)]
        _ ≤ n := e.property
    · rw [← eval_substitute, averagedMonomial, substitute_reynolds]
  · intro p hp
    have hinv_sub : ∀ g : G, substitute (ρ g) p = p := by
      intro g
      apply MvPolynomial.funext
      intro v
      rw [eval_substitute]
      exact hp.2 g v
    have hfix : reynolds ρ p = p := reynolds_eq_self ρ p hinv_sub
    have hexpand : p = ∑ e ∈ p.support, (p.coeff e) • reynolds ρ (monomial e (1 : ℂ)) := by
      conv_lhs => rw [← hfix, p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hsmul : monomial e (p.coeff e) = (p.coeff e) • (monomial e (1 : ℂ)) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hsmul, map_smul]
    rw [hexpand]
    refine Submodule.sum_mem _ fun e he => ?_
    have hdeg : (e.sum fun _ k => k) ≤ n := (le_totalDegree he).trans hp.1
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, hdeg⟩, rfl⟩)

end Mo390602Proof

theorem OMA.solution : type_of% @OMA.S_mo_390602.main := by
  intro G _ _ d n ρ
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ :=
    exists_linearIndependent ℂ (Set.range (OMA.S_mo_390602.averagedMonomial (n := n) ρ))
  have hchoose : ∀ b : s, ∃ a : OMA.S_mo_390602.Exponents d n,
      OMA.S_mo_390602.averagedMonomial ρ a = b.val := fun b => hs_sub b.property
  let e : s → OMA.S_mo_390602.Exponents d n := fun b => Classical.choose (hchoose b)
  have he_spec : ∀ b : s, OMA.S_mo_390602.averagedMonomial ρ (e b) = b.val :=
    fun b => Classical.choose_spec (hchoose b)
  have he_inj : Function.Injective e := by
    intro b₁ b₂ h
    apply Subtype.ext
    rw [← he_spec b₁, ← he_spec b₂, h]
  have hfin_exp : Finite (OMA.S_mo_390602.Exponents d n) := Mo390602Proof.finite_exponents d n
  have hfin_s : Finite s := Finite.of_injective e he_inj
  refine ⟨s, hfin_s, e, he_inj, ?_, ?_⟩
  · have hfun : (fun b : s => OMA.S_mo_390602.averagedMonomial ρ (e b)) = Subtype.val :=
      funext he_spec
    rw [hfun]
    exact hs_ind
  · intro p
    have hrange : Set.range (fun b : s => OMA.S_mo_390602.averagedMonomial ρ (e b)) = s := by
      ext q
      simp only [Set.mem_range]
      constructor
      · rintro ⟨b, rfl⟩; rw [he_spec b]; exact b.property
      · intro hq; exact ⟨⟨q, hq⟩, he_spec ⟨q, hq⟩⟩
    rw [hrange, hs_span, Mo390602Proof.span_averaged_eq_invSubmodule]
    rfl
