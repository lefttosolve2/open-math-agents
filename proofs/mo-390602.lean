import OMAStatements.S_mo_390602

open MvPolynomial OMA.S_mo_390602

private lemma eval_substitute {d : ℕ} (M : Mat d) (v : Fin d → ℂ) (p : Poly d) :
    eval v (substitute M p) = eval (M.mulVec v) p := by
  change aeval v (aeval (fun i => ∑ j, C (M i j) * X j) p) = aeval (M.mulVec v) p
  rw [comp_aeval_apply]
  simp
  rfl

private lemma substitute_degree {d : ℕ} (M : Mat d) (e : Fin d →₀ ℕ) :
    (substitute M (monomial e 1)).totalDegree ≤ e.sum (fun _ k => k) := by
  have h (i : Fin d) : (∑ j, C (M i j) * X j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  rw [substitute, aeval_monomial, map_one, one_mul]
  apply (totalDegree_finsetProd _ _).trans
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e i) (h i))

theorem OMA.solution : type_of% @OMA.S_mo_390602.main := by
  classical
  intro G _ _ d n ρ
  let v : Exponents d n → Poly d := averagedMonomial ρ
  have hfin : Finite (Exponents d n) := by
    have coord (e : Exponents d n) (i : Fin d) : e.val i ≤ e.val.sum (fun _ k => k) := by
      by_cases hi : i ∈ e.val.support
      · exact Finset.single_le_sum (f := fun j => e.val j) (fun _ _ => Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    let code (e : Exponents d n) (i : Fin d) : Fin (n+1) :=
      ⟨e.val i, Nat.lt_succ_of_le ((coord e i).trans e.property)⟩
    apply Finite.of_injective code
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  obtain ⟨B, e, he, spanEq, indep⟩ := exists_linearIndependent' ℂ v
  have hB : Finite B := Finite.of_injective e he
  refine ⟨B, hB, e, he, indep, ?_⟩
  intro p
  change p ∈ Submodule.span ℂ (Set.range (v ∘ e)) ↔ _
  rw [spanEq]
  have count : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hR (q : Poly d) :
      reynolds ρ q = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, substitute (ρ g) q := by
    simp [reynolds]
  have fixed (q : Poly d) (g : G) : substitute (ρ g) (reynolds ρ q) = reynolds ρ q := by
    apply MvPolynomial.funext
    intro x
    rw [eval_substitute, hR]
    change aeval ((ρ g).mulVec x) (((Fintype.card G : ℂ)⁻¹) • ∑ h : G, substitute (ρ h) q) =
      aeval x (((Fintype.card G : ℂ)⁻¹) • ∑ h : G, substitute (ρ h) q)
    simp only [map_smul, map_sum, aeval_eq_eval, eval_substitute]
    simp_rw [Matrix.mulVec_mulVec, ← map_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight g) (fun h : G => eval ((ρ h).mulVec x) q)
  let D := restrictTotalDegree (Fin d) ℂ n
  let U := D ⊓ ⨅ g : G, LinearMap.ker ((substitute (ρ g)).toLinearMap - LinearMap.id)
  have memU (q : Poly d) : q ∈ U ↔ q.totalDegree ≤ n ∧
      ∀ (g : G) (x : Fin d → ℂ), eval ((ρ g).mulVec x) q = eval x q := by
    simp only [U, D, Submodule.mem_inf, mem_restrictTotalDegree, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      sub_eq_zero]
    constructor
    · rintro ⟨h, f⟩
      exact ⟨h, fun g x => (eval_substitute (ρ g) x q).symm.trans (congrArg (eval x) (f g))⟩
    · rintro ⟨h, f⟩
      exact ⟨h, fun g => MvPolynomial.funext fun x => (eval_substitute (ρ g) x q).trans (f g x)⟩
  rw [← memU]
  constructor
  · apply (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    apply (memU _).mpr
    change (reynolds ρ (monomial a.val 1)).totalDegree ≤ n ∧ _
    refine ⟨?_, fun g x => (eval_substitute (ρ g) x _).symm.trans (congrArg (eval x) (fixed _ g))⟩
    rw [hR]
    exact (totalDegree_smul_le _ _).trans
      (totalDegree_finsetSum_le fun g _ => (substitute_degree (ρ g) a.val).trans a.property)
  · intro hp
    have hp' := (memU p).mp hp
    have hfix : reynolds ρ p = p := by
      rw [hR]
      have h (g : G) : substitute (ρ g) p = p :=
        MvPolynomial.funext fun x => (eval_substitute (ρ g) x p).trans (hp'.2 g x)
      simp_rw [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, inv_mul_cancel₀ count, one_smul]
    have himage : D.map (reynolds ρ) = Submodule.span ℂ (Set.range v) := by
      dsimp only [D, restrictTotalDegree]
      rw [restrictSupport_eq_span, Submodule.map_span]
      congr 1
      rw [Set.image_image]
      ext q
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a.val, a.property, rfl⟩
    rw [← himage]
    exact ⟨p, (mem_restrictTotalDegree _ _ _).mpr hp'.1, hfix⟩
