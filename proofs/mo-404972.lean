import OMAStatements.S_mo_404972

open OMA.S_mo_404972

noncomputable section

namespace OMA.P_mo_404972

open Polynomial IsLocalRing TensorProduct

/-- Separably closed fields are infinite: over a finite field with `q` elements the separable
polynomial `X ^ q - X - 1` has no root. -/
lemma sepClosed_infinite (k : Type) [Field k] [IsSepClosed k] : Infinite k := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite k
  have hq : ((Fintype.card k : ℕ) : k) = 0 := FiniteField.cast_card_eq_zero k
  have hq1 : 1 < Fintype.card k := Fintype.one_lt_card
  have hder : derivative (X ^ Fintype.card k - (X + 1) : k[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_add, derivative_X, derivative_one, hq]
    simp
  have hsep : (X ^ Fintype.card k - (X + 1) : k[X]).Separable := by
    rw [Polynomial.Separable, hder]
    exact isCoprime_one_right.neg_right
  have hdeg : (X ^ Fintype.card k - (X + 1) : k[X]).degree ≠ 0 := by
    have h1 : (X + 1 : k[X]).degree < (X ^ Fintype.card k : k[X]).degree := by
      rw [degree_X_pow, show (X + 1 : k[X]) = X + C 1 by simp, degree_X_add_C]
      exact_mod_cast hq1
    rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
    exact_mod_cast (by omega : Fintype.card k ≠ 0)
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root _ hdeg hsep
  have hpow : x ^ Fintype.card k = x := FiniteField.pow_card x
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_X, eval_one, hpow] at hx
  simp at hx

/-- A monic polynomial of degree at most `#S` vanishing at `#S` distinct points has a simple root
at each of them. -/
lemma simple_root_of_distinct {K S : Type} [Field K] [Fintype S] (p : K[X]) (hp : p.Monic)
    (hdeg : p.natDegree ≤ Fintype.card S) (c : S → K) (hc : Function.Injective c)
    (hroot : ∀ s, p.eval (c s) = 0) (s₁ : S) : (derivative p).eval (c s₁) ≠ 0 := by
  classical
  have hr : p.IsRoot (c s₁) := hroot s₁
  obtain ⟨q, hq⟩ : (X - C (c s₁)) ∣ p := dvd_iff_isRoot.mpr hr
  have hder : (derivative p).eval (c s₁) = q.eval (c s₁) := by
    rw [hq, derivative_mul]
    simp
  rw [hder]
  intro hq0
  have hp0 : p ≠ 0 := hp.ne_zero
  have hqne : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp0 hq
  have hqdeg : q.natDegree + 1 = p.natDegree := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero _) hqne, natDegree_X_sub_C]
    ring
  have hall : ∀ s, q.eval (c s) = 0 := by
    intro s
    by_cases hs : s = s₁
    · rw [hs]
      exact hq0
    · have h1 := hroot s
      rw [hq, eval_mul] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exfalso
        apply hs
        apply hc
        rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
        exact h
      · exact h
  have hsub : (Finset.univ.image c).val ⊆ q.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨s, -, rfl⟩ := hx
    exact (mem_roots hqne).mpr (hall s)
  have := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ hc, Finset.card_univ] at this
  omega

/-- A separable algebra (one with a separability idempotent) is formally unramified:
the separability idempotent kills every Kähler differential. -/
lemma unramified_of_separable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (e : B ⊗[A] B) (he1 : Algebra.TensorProduct.lmul' (S := B) A e = 1)
    (he2 : ∀ b : B, (b ⊗ₜ[A] (1 : B)) * e = ((1 : B) ⊗ₜ[A] b) * e) :
    Algebra.FormallyUnramified A B := by
  let ψ : B ⊗[A] B →ₗ[A] Ω[B⁄A] := TensorProduct.lift
    (LinearMap.mk₂ A (fun x y => x • KaehlerDifferential.D A B y)
      (fun x₁ x₂ y => add_smul _ _ _)
      (fun c x y => by rw [smul_assoc])
      (fun x y₁ y₂ => by rw [map_add, smul_add])
      (fun c x y => by rw [(KaehlerDifferential.D A B).map_smul, smul_comm]))
  have hψ : ∀ x y : B, ψ (x ⊗ₜ y) = x • KaehlerDifferential.D A B y := fun x y => rfl
  have key : ∀ (b : B) (t : B ⊗[A] B), ψ ((b ⊗ₜ[A] (1 : B)) * t) - ψ (((1 : B) ⊗ₜ[A] b) * t) =
      -(Algebra.TensorProduct.lmul' (S := B) A t • KaehlerDifferential.D A B b) := by
    intro b t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        one_mul, hψ, hψ, Derivation.leibniz, Algebra.TensorProduct.lmul'_apply_tmul, smul_add,
        smul_smul, smul_smul, mul_comm x b]
      abel
    | add t₁ t₂ h₁ h₂ =>
      rw [mul_add, mul_add, map_add, map_add, map_add, add_smul, neg_add, ← h₁, ← h₂]
      abel
  have hD : ∀ b : B, KaehlerDifferential.D A B b = 0 := by
    intro b
    have h := key b e
    rw [he2, sub_self, he1, one_smul] at h
    exact neg_eq_zero.mp h.symm
  have hbot : (⊤ : Submodule B Ω[B⁄A]) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation A B, Submodule.span_eq_bot]
    rintro _ ⟨b, rfl⟩
    exact hD b
  constructor
  refine subsingleton_of_forall_eq 0 (fun ω => ?_)
  have hω : ω ∈ (⊤ : Submodule B Ω[B⁄A]) := Submodule.mem_top
  rw [hbot] at hω
  exact (Submodule.mem_bot B).mp hω

/-- The fibre of `B` over the closed point of `Spec A`. -/
abbrev Fib (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B] : Type :=
  ResidueField A ⊗[A] B

theorem key (A B : Type) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [CommRing B] [Algebra A B] [Module.Finite A B]
    [Algebra.FormallyUnramified A B]
    (hinj : Function.Injective (algebraMap A B))
    (hidem : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Function.Bijective (algebraMap A B) := by
  classical
  have hFE : Algebra.FormallyEtale (ResidueField A) (Fib A B) :=
    Algebra.FormallyEtale.of_formallyUnramified_of_field _ _
  let e₀ := Algebra.FormallyEtale.equivPiOfIsSepClosed (ResidueField A) (Fib A B)
  have : IsArtinianRing (Fib A B) := isArtinian_of_tower (ResidueField A) inferInstance
  have : Fintype (PrimeSpectrum (Fib A B)) := Fintype.ofFinite _
  have hdim : Module.finrank (ResidueField A) (Fib A B) =
      Fintype.card (PrimeSpectrum (Fib A B)) := by
    rw [e₀.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  -- a spanning family of `B` with `n` members
  obtain ⟨v, hv⟩ := (TensorProduct.mk_surjective A B (ResidueField A)
    Ideal.Quotient.mk_surjective).comp_left
    (Module.finBasisOfFinrankEq (ResidueField A) (Fib A B) hdim)
  have hspan : Submodule.span A (Set.range v) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis v _ (fun i => congrFun hv i)
  have hsf : (⊤ : Submodule A B).spanFinrank ≤ Fintype.card (PrimeSpectrum (Fib A B)) := by
    rw [← hspan]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range v)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- Cayley–Hamilton with this number of generators
  have hCH : ∀ b : B, ∃ p : A[X], p.Monic ∧
      p.natDegree ≤ Fintype.card (PrimeSpectrum (Fib A B)) ∧ aeval b p = 0 := by
    intro b
    obtain ⟨p, hpm, hpd, hpa⟩ :=
      LinearMap.exists_monic_and_natDegree_eq_and_aeval_eq_zero A (Algebra.lmul A B b)
    refine ⟨p, hpm, hpd ▸ hsf, ?_⟩
    rw [Polynomial.aeval_algHom_apply] at hpa
    have := LinearMap.congr_fun hpa 1
    simpa using this
  -- the points of the fibre
  let φ : PrimeSpectrum (Fib A B) → (B →ₐ[A] ResidueField A) := fun s =>
    (((Pi.evalAlgHom (ResidueField A) (fun _ => ResidueField A) s).comp
      e₀.toAlgHom).restrictScalars A).comp Algebra.TensorProduct.includeRight
  have hφ : ∀ s x, φ s x = e₀ ((1 : ResidueField A) ⊗ₜ[A] x) s := fun _ _ => rfl
  have hres : algebraMap A (ResidueField A) = residue A := ResidueField.algebraMap_eq A
  obtain h0 | h1 | h2 : Fintype.card (PrimeSpectrum (Fib A B)) = 0 ∨
      Fintype.card (PrimeSpectrum (Fib A B)) = 1 ∨
      2 ≤ Fintype.card (PrimeSpectrum (Fib A B)) := by omega
  · -- empty fibre: impossible
    exfalso
    have hS : IsEmpty (PrimeSpectrum (Fib A B)) := Fintype.card_eq_zero_iff.mp h0
    have hsub : Subsingleton (Fib A B) := e₀.toEquiv.subsingleton
    have : Subsingleton B := (IsLocalRing.subsingleton_tensorProduct (R := A) (M := B)).mp hsub
    exact one_ne_zero (hinj (Subsingleton.elim (algebraMap A B 1) (algebraMap A B 0)))
  · -- one point: `B` is generated by `1`
    have hne : Nonempty (PrimeSpectrum (Fib A B)) := Fintype.card_pos_iff.mp (by omega)
    have hnt : Nontrivial (Fib A B) := e₀.toEquiv.nontrivial
    have hd1 : Module.finrank (ResidueField A) (Fib A B) = 1 := hdim.trans h1
    let bs := FiniteDimensional.basisSingleton (Fin 1) hd1 (1 : Fib A B) one_ne_zero
    have hspan1 : Submodule.span A (Set.range (fun _ : Fin 1 => (1 : B))) = ⊤ :=
      IsLocalRing.span_eq_top_of_tmul_eq_basis _ bs (fun i => by
        simp [bs, Algebra.TensorProduct.one_def])
    refine ⟨hinj, fun b => ?_⟩
    have hb : b ∈ Submodule.span A (Set.range (fun _ : Fin 1 => (1 : B))) := by
      rw [hspan1]
      exact Submodule.mem_top
    rw [Set.range_const, Submodule.mem_span_singleton] at hb
    obtain ⟨a, ha⟩ := hb
    exact ⟨a, by rw [Algebra.algebraMap_eq_smul_one, ha]⟩
  · -- at least two points: a nontrivial idempotent lifts, contradiction
    exfalso
    have hinf := sepClosed_infinite (ResidueField A)
    let c : PrimeSpectrum (Fib A B) → ResidueField A := fun s =>
      Infinite.natEmbedding (ResidueField A) (Fintype.equivFin _ s)
    have hc : Function.Injective c := fun s t hst =>
      (Fintype.equivFin _).injective (Fin.ext ((Infinite.natEmbedding (ResidueField A)).injective hst))
    obtain ⟨b, hb⟩ := TensorProduct.mk_surjective A B (ResidueField A)
      Ideal.Quotient.mk_surjective (e₀.symm c)
    have hφb : ∀ s, φ s b = c s := by
      intro s
      rw [hφ]
      have hb' : (1 : ResidueField A) ⊗ₜ[A] b = e₀.symm c := hb
      rw [hb', AlgEquiv.apply_symm_apply]
    obtain ⟨s₁, s₂, hs12⟩ := Fintype.exists_pair_of_one_lt_card (α := PrimeSpectrum (Fib A B)) (by omega)
    obtain ⟨χ, hχm, hχd, hχb⟩ := hCH b
    have hval : ∀ (p : A[X]) s, φ s (aeval b p) = aeval (c s) p := by
      intro p s
      rw [← hφb s, Polynomial.aeval_algHom_apply]
    have hroots : ∀ s, (χ.map (algebraMap A (ResidueField A))).eval (c s) = 0 := by
      intro s
      rw [eval_map, ← aeval_def, ← hval, hχb, map_zero]
    have hsimple := simple_root_of_distinct _ (hχm.map _)
      (by rw [hχm.natDegree_map]; exact hχd) c hc hroots s₁
    have ha1 : aeval (c s₁) χ = 0 := by
      rw [aeval_def, ← eval_map]
      exact hroots s₁
    have ha2 : aeval (c s₁) (derivative χ) ≠ 0 := by
      rw [aeval_def, ← eval_map, ← derivative_map]
      exact hsimple
    have hres_eval : ∀ (p : A[X]) (x : A), residue A (p.eval x) = aeval (residue A x) p := by
      intro p x
      rw [← hres, aeval_algebraMap_apply, coe_aeval_eq_eval]
    obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective (c s₁)
    obtain ⟨a₁, ha₁root, ha₁m⟩ := HenselianLocalRing.is_henselian χ hχm a₀
      ((residue_eq_zero_iff _).mp (by rw [hres_eval, ha₀]; exact ha1))
      ((residue_ne_zero_iff_isUnit _).mp (by rw [hres_eval, ha₀]; exact ha2))
    have ha₁res : residue A a₁ = c s₁ := by
      have h3 := (residue_eq_zero_iff _).mpr ha₁m
      rw [map_sub, sub_eq_zero] at h3
      rw [h3, ha₀]
    have hfac : (X - C a₁) * (χ /ₘ (X - C a₁)) = χ := mul_divByMonic_eq_iff_isRoot.mpr ha₁root
    set q := χ /ₘ (X - C a₁) with hqdef
    have hqa : IsUnit (q.eval a₁) := by
      have hd : (derivative χ).eval a₁ = q.eval a₁ := by
        conv_lhs => rw [← hfac]
        rw [derivative_mul]
        simp
      rw [← hd, ← residue_ne_zero_iff_isUnit]
      have : residue A ((derivative χ).eval a₁) = aeval (c s₁) (derivative χ) := by
        rw [← ha₁res, ← hres, aeval_algebraMap_apply, coe_aeval_eq_eval]
      rw [this]
      exact ha2
    obtain ⟨u, hu⟩ := hqa.exists_left_inv
    have hr : (X - C a₁) * ((q - C (q.eval a₁)) /ₘ (X - C a₁)) = q - C (q.eval a₁) :=
      mul_divByMonic_eq_iff_isRoot.mpr (by simp)
    set r := (q - C (q.eval a₁)) /ₘ (X - C a₁) with hrdef
    set e : B := algebraMap A B u * aeval b q with hedef
    have hχ' : (b - algebraMap A B a₁) * aeval b q = 0 := by
      rw [← hχb, ← hfac]
      simp
    have hr' : aeval b q - algebraMap A B (q.eval a₁) = (b - algebraMap A B a₁) * aeval b r := by
      have := congrArg (aeval b) hr
      simp only [map_mul, map_sub, aeval_X, aeval_C] at this
      exact this.symm
    have hu' : algebraMap A B u * algebraMap A B (q.eval a₁) = 1 := by
      rw [← map_mul, hu, map_one]
    have he : IsIdempotentElem e := by
      have hcalc : e * e - e =
          (algebraMap A B u) ^ 2 * ((b - algebraMap A B a₁) * aeval b q) * aeval b r := by
        calc e * e - e = algebraMap A B u * aeval b q *
              (algebraMap A B u * aeval b q - algebraMap A B u * algebraMap A B (q.eval a₁)) := by
                rw [hu', hedef]
                ring
          _ = algebraMap A B u * aeval b q *
              (algebraMap A B u * (aeval b q - algebraMap A B (q.eval a₁))) := by ring
          _ = _ := by
                rw [hr']
                ring
      rw [hχ', mul_zero, zero_mul] at hcalc
      exact sub_eq_zero.mp hcalc
    have hφe : ∀ s, φ s e = algebraMap A (ResidueField A) u * aeval (c s) q := by
      intro s
      rw [hedef, map_mul, AlgHom.commutes, hval]
    have hs₁ : φ s₁ e = 1 := by
      rw [hφe, ← ha₁res, ← hres, aeval_algebraMap_apply, coe_aeval_eq_eval, ← map_mul, hu,
        map_one]
    have hs₂ : φ s₂ e = 0 := by
      rw [hφe]
      have h0 : aeval (c s₂) χ = 0 := by rw [← hval, hχb, map_zero]
      rw [← hfac, map_mul] at h0
      simp only [map_sub, aeval_X, aeval_C] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exfalso
        apply hs12
        apply hc
        rw [sub_eq_zero] at h
        rw [h, hres]
        exact ha₁res.symm
      · rw [h, mul_zero]
    rcases hidem e he with h | h
    · rw [h, map_zero] at hs₁
      exact zero_ne_one hs₁
    · rw [h, map_one] at hs₂
      exact one_ne_zero hs₂

end OMA.P_mo_404972

end

theorem OMA.solution : type_of% @OMA.S_mo_404972.main := by
  intro A B _ _ _ _ _ _ hsep hinj hidem
  obtain ⟨e, he1, he2⟩ := hsep
  have := OMA.P_mo_404972.unramified_of_separable e he1 he2
  exact OMA.P_mo_404972.key A B hinj hidem
