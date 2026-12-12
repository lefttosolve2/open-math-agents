import OMAStatements.S_mo_484130

namespace Mo484130

open scoped Classical
open OMA.S_mo_484130 MvPolynomial

abbrev Poly (n : ℕ) : Type := MvPolynomial (Fin n) ℂ
abbrev Exp (n : ℕ) : Type := Fin n →₀ ℕ

/-! ### Bounded monomial coordinates -/

noncomputable def toExp {n D : ℕ} (α : BoundedMonom n D) : Exp n :=
  Finsupp.equivFunOnFinite.symm fun i => (α.1 i).val

lemma toExp_apply {n D : ℕ} (α : BoundedMonom n D) (i : Fin n) :
    toExp α i = (α.1 i).val := rfl

lemma toExp_injective {n D : ℕ} : Function.Injective (@toExp n D) := by
  intro α β h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact DFunLike.congr_fun h i

def expDeg {n : ℕ} (α : Exp n) : ℕ :=
  α.sum fun _ k => k

lemma expDeg_eq_sum {n : ℕ} (α : Exp n) : expDeg α = ∑ i : Fin n, α i := by
  unfold expDeg Finsupp.sum
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  exact Finsupp.notMem_support_iff.mp hi

lemma single_le_expDeg {n : ℕ} (α : Exp n) (i : Fin n) : α i ≤ expDeg α := by
  rw [expDeg_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def ofExp {n D : ℕ} (α : Exp n) (h : expDeg α ≤ D) : BoundedMonom n D :=
  ⟨fun i => ⟨α i, Nat.lt_succ_of_le ((single_le_expDeg α i).trans h)⟩, by
    simpa [expDeg_eq_sum] using h⟩

@[simp]
lemma toExp_ofExp {n D : ℕ} (α : Exp n) (h : expDeg α ≤ D) :
    toExp (ofExp α h) = α := by
  ext i; rfl

lemma boundedPolyEval_apply {n D : ℕ} (v : BoundedMonom n D → ℂ) :
    boundedPolyEval n D v = ∑ α : BoundedMonom n D, monomial (toExp α) (v α) := by
  simp [boundedPolyEval, toExp, smul_monomial]

lemma coeff_boundedPolyEval_ofExp {n D : ℕ} (v : BoundedMonom n D → ℂ)
    (β : Exp n) (h : expDeg β ≤ D) :
    coeff β (boundedPolyEval n D v) = v (ofExp β h) := by
  rw [boundedPolyEval_apply, coeff_sum]
  rw [Finset.sum_eq_single (ofExp β h)]
  · simp [coeff_monomial]
  · intro α _ hne
    have hne' : toExp α ≠ β := fun heq => hne (toExp_injective (by simpa using heq))
    simp [coeff_monomial, hne']
  · intro habs; exact absurd (Finset.mem_univ _) habs

lemma coeff_boundedPolyEval_toExp {n D : ℕ} (v : BoundedMonom n D → ℂ)
    (α : BoundedMonom n D) :
    coeff (toExp α) (boundedPolyEval n D v) = v α := by
  rw [boundedPolyEval_apply, coeff_sum, Finset.sum_eq_single α]
  · simp [coeff_monomial]
  · intro γ _ hne
    simp [coeff_monomial, toExp_injective.ne hne]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-! ### Section 1: Connectedness via algebraic `𝔸¹_ℂ`-curves -/

def Joined {X : Type*} [TopologicalSpace X] (x y : X) : Prop :=
  ∃ S : Set X, IsPreconnected S ∧ x ∈ S ∧ y ∈ S

lemma Joined.refl {X : Type*} [TopologicalSpace X] (x : X) : Joined x x :=
  ⟨{x}, isPreconnected_singleton, rfl, rfl⟩

lemma Joined.symm {X : Type*} [TopologicalSpace X] {x y : X} (h : Joined x y) : Joined y x := by
  rcases h with ⟨S, hS, hx, hy⟩
  exact ⟨S, hS, hy, hx⟩

lemma Joined.trans {X : Type*} [TopologicalSpace X] {x y z : X}
    (h₁ : Joined x y) (h₂ : Joined y z) : Joined x z := by
  rcases h₁ with ⟨S₁, hS₁, hx, hy₁⟩
  rcases h₂ with ⟨S₂, hS₂, hy₂, hz⟩
  exact ⟨S₁ ∪ S₂, hS₁.union y hy₁ hy₂ hS₂, Or.inl hx, Or.inr hz⟩

lemma connectedSpace_of_joined {X : Type*} [TopologicalSpace X] [Nonempty X]
    (h : ∀ x y : X, Joined x y) : ConnectedSpace X where
  toNonempty := inferInstance
  isPreconnected_univ := by
    intro U V hU hV huniv ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
    obtain ⟨S, hS, hxS, hyS⟩ := h x y
    obtain ⟨z, _, hzUV⟩ :=
      hS U V hU hV (fun z _ => huniv (Set.mem_univ z)) ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩
    exact ⟨z, Set.mem_univ z, hzUV⟩

lemma pluckerCoords_eq_smul {n D d : ℕ}
    {π π' : (BoundedMonom n D → ℂ) →ₗ[ℂ] (Fin d → ℂ)}
    (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (hker : LinearMap.ker π = LinearMap.ker π') :
    ∃ c : ℂ, c ≠ 0 ∧ pluckerCoords π' = c • pluckerCoords π := by
  let e₁ := π.quotKerEquivOfSurjective hπ
  let e₂ := π'.quotKerEquivOfSurjective hπ'
  let g : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    e₁.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans e₂)
  have hcomp : ∀ v, π' v = g (π v) := by
    intro v
    have hv : e₁.symm (π v) = Submodule.Quotient.mk v :=
      e₁.symm_apply_eq.mpr rfl
    simp [g, hv, e₂]
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun b j => g (Pi.single j 1) b
  let N : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun b j => g.symm (Pi.single j 1) b
  have hg_apply : ∀ (w : Fin d → ℂ) (b : Fin d), g w b = ∑ j : Fin d, w j * M b j := by
    intro w b
    conv_lhs => rw [show w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) by
      ext i; simp [Pi.single_apply]]
    simp [map_sum, map_smul, M, smul_eq_mul]
  have hMN : M * N = 1 := by
    ext b k
    rw [Matrix.mul_apply]
    calc ∑ j : Fin d, M b j * N j k
        = ∑ j : Fin d, g.symm (Pi.single k 1) j * M b j := by
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = g (g.symm (Pi.single k 1)) b := (hg_apply _ b).symm
      _ = (1 : Matrix (Fin d) (Fin d) ℂ) b k := by
          simp [Pi.single_apply, Matrix.one_apply]
  have hdet : M.det ≠ 0 := by
    intro h0
    have : (M * N).det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
    rw [hMN, Matrix.det_one] at this
    exact one_ne_zero this
  refine ⟨M.det, hdet, ?_⟩
  funext s
  simp only [pluckerCoords, Pi.smul_apply, smul_eq_mul]
  let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a j => π (Pi.single (s a) 1) j
  have hmat : Matrix.of (fun a b : Fin d => π' (Pi.single (s a) 1) b) = A * M.transpose := by
    ext a b
    rw [Matrix.of_apply, Matrix.mul_apply, hcomp, hg_apply]
    rfl
  change (Matrix.of fun a b : Fin d => π' (Pi.single (s a) 1) b).det =
    M.det * A.det
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]

lemma eval_smul_of_isHomogeneous {σ : Type*} {k : ℕ} {F : MvPolynomial σ ℂ}
    (hF : F.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (c • x) F = c ^ k * MvPolynomial.eval x F := by
  classical
  rw [F.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (m.sum fun _ e => e) = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hF (mem_support_iff.mp hm)
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul]
  rw [← hdeg]
  have hprod : (m.prod fun i e => (c * x i) ^ e) =
      c ^ (m.sum fun _ e => e) * (m.prod fun i e => x i ^ e) := by
    unfold Finsupp.prod Finsupp.sum
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  ring

lemma mem_pluckerBasicOpen_iff {n : ℕ} {ζ : ℂ} {V : Type}
    [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    {k : ℕ} {F : MvPolynomial (Fin (Module.finrank ℂ V) →
      BoundedMonom n (Module.finrank ℂ V + 1)) ℂ}
    (hF : F.IsHomogeneous k) (x : EquivHilb n ζ ρ)
    (π : (BoundedMonom n (Module.finrank ℂ V + 1) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ))
    (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = truncIdealSubspace n (Module.finrank ℂ V + 1) x.1) :
    x ∈ pluckerBasicOpen n ζ ρ F ↔ MvPolynomial.eval (pluckerCoords π) F ≠ 0 := by
  constructor
  · rintro ⟨π', hπ', hker', hne⟩
    obtain ⟨c, hc, hpl⟩ := pluckerCoords_eq_smul hπ hπ' (hker.trans hker'.symm)
    rw [hpl, eval_smul_of_isHomogeneous hF] at hne
    exact right_ne_zero_of_mul hne
  · intro hne
    exact ⟨π, hπ, hker, hne⟩

lemma joined_of_polyFamily {n : ℕ} {ζ : ℂ} {V : Type}
    [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    (γ : ℂ → EquivHilb n ζ ρ)
    (b : Fin (Module.finrank ℂ V) → BoundedMonom n (Module.finrank ℂ V + 1))
    (P : BoundedMonom n (Module.finrank ℂ V + 1) →
      Fin (Module.finrank ℂ V) → Polynomial ℂ)
    (hb : ∀ (t : ℂ) (l j : Fin (Module.finrank ℂ V)),
      (P (b l) j).eval t = if l = j then 1 else 0)
    (hker : ∀ (t : ℂ) (v : BoundedMonom n (Module.finrank ℂ V + 1) → ℂ),
      v ∈ truncIdealSubspace n (Module.finrank ℂ V + 1) (γ t).1 ↔
        ∀ j, ∑ α, v α * (P α j).eval t = 0) :
    Joined (γ 0) (γ 1) := by
  let d := Module.finrank ℂ V
  let π : ℂ → (BoundedMonom n (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ) := fun t =>
    { toFun := fun v j => ∑ α, v α * (P α j).eval t
      map_add' := fun u w => by
        funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        funext j; simp [mul_assoc, Finset.mul_sum] }
  have hπ_surj : ∀ t, Function.Surjective (π t) := by
    intro t w
    refine ⟨∑ l : Fin d, w l • Pi.single (b l) (1 : ℂ), ?_⟩
    funext j
    change ∑ α, (∑ l : Fin d, w l • Pi.single (b l) (1 : ℂ)) α * (P α j).eval t = w j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Pi.single_apply, hb t]
  have hπ_ker : ∀ t, LinearMap.ker (π t) = truncIdealSubspace n (d + 1) (γ t).1 := by
    intro t
    ext v
    rw [LinearMap.mem_ker, hker t v]
    exact _root_.funext_iff
  have hcont : Continuous γ := by
    rw [equivHilbZariskiTopology, continuous_generateFrom_iff]
    rintro _ ⟨k, F, hF, rfl⟩
    let Q : Polynomial ℂ :=
      MvPolynomial.aeval (fun s : Fin d → BoundedMonom n (d + 1) =>
        Matrix.det (Matrix.of fun a j : Fin d => P (s a) j)) F
    have heval : ∀ t : ℂ, MvPolynomial.eval (pluckerCoords (π t)) F = Q.eval t := by
      intro t
      have hpl : ∀ s : Fin d → BoundedMonom n (d + 1),
          pluckerCoords (π t) s =
            (Polynomial.evalRingHom t) (Matrix.det (Matrix.of fun a j : Fin d => P (s a) j)) := by
        intro s
        rw [RingHom.map_det]
        change (Matrix.of fun a j : Fin d => π t (Pi.single (s a) 1) j).det = _
        congr 1
        ext a j
        simp [π, Pi.single_apply]
      have hcomp : (Polynomial.aeval t).comp
          (MvPolynomial.aeval (fun s : Fin d → BoundedMonom n (d + 1) =>
            Matrix.det (Matrix.of fun a j : Fin d => P (s a) j))) =
          MvPolynomial.aeval (pluckerCoords (π t)) := by
        apply MvPolynomial.algHom_ext
        intro s
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X,
          Polynomial.coe_aeval_eq_eval, hpl s, Polynomial.coe_evalRingHom]
      have hF' := AlgHom.congr_fun hcomp F
      simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at hF'
      exact hF'.symm
    have hpre : γ ⁻¹' pluckerBasicOpen n ζ ρ F = {t : ℂ | Q.eval t ≠ 0} := by
      ext t
      change γ t ∈ pluckerBasicOpen n ζ ρ F ↔ Q.eval t ≠ 0
      rw [mem_pluckerBasicOpen_iff hF (γ t) (π t) (hπ_surj t) (hπ_ker t), heval t]
    rw [hpre]
    exact isOpen_ne_fun Q.continuous continuous_const
  exact ⟨Set.range γ, isPreconnected_range hcont, ⟨0, rfl⟩, ⟨1, rfl⟩⟩

/-! ### Section 2: `Aₙ` weights, quotient representations, and monomial ideals -/

def monomWt {n : ℕ} (hn : 3 ≤ n) (α : Exp n) : ZMod (n + 1) :=
  (α ⟨0, by omega⟩ : ZMod (n + 1)) - (α ⟨1, by omega⟩ : ZMod (n + 1))

lemma root_pow_zmod_add {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (a b : ZMod m) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  have h1 : ζ ^ ((a.val + b.val) % m) * (ζ ^ m) ^ ((a.val + b.val) / m) =
      ζ ^ (a.val + b.val) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  simpa [hζ.pow_eq_one] using h1

lemma root_pow_zmod_neg {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (a : ZMod m) : ζ ^ (-a).val = (ζ ^ a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← root_pow_zmod_add hζ, neg_add_cancel, ZMod.val_zero, pow_zero]

lemma root_pow_zmod_mul {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (a b : ZMod m) : ζ ^ (a * b).val = (ζ ^ a.val) ^ b.val := by
  rw [← pow_mul, ZMod.val_mul]
  have h1 : ζ ^ ((a.val * b.val) % m) * (ζ ^ m) ^ ((a.val * b.val) / m) =
      ζ ^ (a.val * b.val) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  simpa [hζ.pow_eq_one] using h1

lemma root_pow_zmod_natCast {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (a : ZMod m) (k : ℕ) : (ζ ^ a.val) ^ k = ζ ^ (a * (k : ZMod m)).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, root_pow_zmod_add hζ]

lemma root_pow_zmod_inj {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {a b : ZMod m} (h : ζ ^ a.val = ζ ^ b.val) : a = b := by
  apply ZMod.val_injective
  exact hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h

lemma anPolyAction_monomial {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    (g : ZMod (n + 1)) (α : Exp n) (c : ℂ) :
    anPolyAction n ζ g (monomial α c) = monomial α (ζ ^ (g * monomWt hn α).val * c) := by
  simp only [anPolyAction, aeval_monomial, algebraMap_eq]
  have hprod : (α.prod fun i k => (C (anCoordScale n ζ g i) * X i) ^ k) =
      monomial α (∏ i : Fin n, anCoordScale n ζ g i ^ α i) := by
    have h1 : (α.prod fun i k => (C (anCoordScale n ζ g i) * X i) ^ k) =
        ∏ i : Fin n, (C (anCoordScale n ζ g i) ^ α i * X i ^ α i) := by
      unfold Finsupp.prod
      simp_rw [mul_pow]
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp hi]; simp
    simp_rw [← map_pow] at h1
    rw [h1, Finset.prod_mul_distrib, ← map_prod]
    have h2 : (∏ i : Fin n, (X i : Poly n) ^ α i) = monomial α 1 := by
      rw [monomial_eq, C_1, one_mul]
      unfold Finsupp.prod
      refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      rw [Finsupp.notMem_support_iff.mp hi]; simp
    rw [h2, C_mul_monomial, mul_one]
  rw [hprod, C_mul_monomial, mul_comm c]
  congr 2
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h => by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
  have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase i₁, anCoordScale n ζ g i ^ α i = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [Finset.mem_erase] at hi
    have h0 : i.val ≠ 0 := fun h => hi.2.1 (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hi.1 (Fin.ext h)
    simp [anCoordScale, h0, h1]
  rw [hrest, mul_one]
  have hs0 : anCoordScale n ζ g i₀ ^ α i₀ = ζ ^ (g * (α i₀ : ZMod (n + 1))).val := by
    simp [anCoordScale, i₀, root_pow_zmod_natCast hζ]
  have hs1 : anCoordScale n ζ g i₁ ^ α i₁ = ζ ^ (-(g * (α i₁ : ZMod (n + 1)))).val := by
    simp [anCoordScale, i₁, ← root_pow_zmod_neg hζ, root_pow_zmod_natCast hζ, neg_mul]
  rw [hs0, hs1, ← root_pow_zmod_add hζ]
  congr 2; simp [monomWt, i₀, i₁]; ring

lemma mk_monomial_eq_smul {n : ℕ} (I : Ideal (Poly n)) (β : Exp n) (c : ℂ) :
    Ideal.Quotient.mk I (monomial β c) = c • Ideal.Quotient.mk I (monomial β 1) := by
  have : monomial β c = c • monomial β (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.Quotient.mk_smul (I.restrictScalars ℂ) c (monomial β 1)

lemma ideal_smul_mem {n : ℕ} (I : Ideal (Poly n)) (c : ℂ) {f : Poly n} (hf : f ∈ I) :
    c • f ∈ I :=
  (I.restrictScalars ℂ).smul_mem c hf

structure HasMonomBasis {n : ℕ} (I : Ideal (Poly n)) (L : Finset (Exp n)) : Prop where
  span : ∀ f : Poly n, ∃ u : Exp n → ℂ, f - ∑ β ∈ L, monomial β (u β) ∈ I
  indep : ∀ u : Exp n → ℂ, (∑ β ∈ L, monomial β (u β)) ∈ I → ∀ β ∈ L, u β = 0

noncomputable def HasMonomBasis.basis {n : ℕ} {I : Ideal (Poly n)} {L : Finset (Exp n)}
    (hB : HasMonomBasis I L) : Module.Basis L ℂ (Poly n ⧸ I) :=
  Module.Basis.mk
    (v := fun β : L => Ideal.Quotient.mk I (monomial β.1 1))
    (by
      rw [Fintype.linearIndependent_iff]
      intro u hu
      have hmem : (∑ β ∈ L, monomial β (if h : β ∈ L then u ⟨β, h⟩ else 0)) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have : Ideal.Quotient.mk I
            (∑ β ∈ L, monomial β (if h : β ∈ L then u ⟨β, h⟩ else 0)) =
            ∑ β : L, u β • Ideal.Quotient.mk I (monomial β.1 1) := by
          rw [map_sum, ← Finset.sum_attach L]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [dif_pos β.2, mk_monomial_eq_smul]
        rw [this, hu]
      intro β
      simpa [β.2] using hB.indep _ hmem β.1 β.2)
    (by
      rintro x -
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨u, hu⟩ := hB.span f
      have hfx : Ideal.Quotient.mk I f = ∑ β : L, u β.1 • Ideal.Quotient.mk I (monomial β.1 1) := by
        rw [Ideal.Quotient.eq.mpr hu, map_sum, ← Finset.sum_attach L]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [mk_monomial_eq_smul]
      rw [hfx]
      exact Submodule.sum_mem _ fun β _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self β)))

lemma HasMonomBasis.card_eq_finrank {n : ℕ} {I : Ideal (Poly n)} {L : Finset (Exp n)}
    (hB : HasMonomBasis I L) : L.card = Module.finrank ℂ (Poly n ⧸ I) := by
  simpa using (Module.finrank_eq_card_basis hB.basis).symm

def wtCount {n : ℕ} (hn : 3 ≤ n) (L : Finset (Exp n)) (k : ZMod (n + 1)) : ℕ :=
  (L.filter fun α => monomWt hn α = k).card

lemma hasQuotientRep_of_wtCount_eq {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (n + 1)) {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    {I₁ I₂ : Ideal (Poly n)} (hinv₁ : IsAnInvariantIdeal n ζ I₁)
    (hinv₂ : IsAnInvariantIdeal n ζ I₂) {L₁ L₂ : Finset (Exp n)}
    (hB₁ : HasMonomBasis I₁ L₁) (hB₂ : HasMonomBasis I₂ L₂)
    (hwt : ∀ k : ZMod (n + 1), wtCount hn L₁ k = wtCount hn L₂ k)
    (hrep : HasQuotientRep n ζ ρ I₁) : HasQuotientRep n ζ ρ I₂ := by
  have hfib : ∀ k : ZMod (n + 1),
      Nonempty ({β : L₂ // monomWt hn β.1 = k} ≃ {β : L₁ // monomWt hn β.1 = k}) := by
    intro k
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have hc : ∀ L : Finset (Exp n),
        Fintype.card {β : L // monomWt hn β.1 = k} = wtCount hn L k := by
      intro L
      rw [wtCount, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x : {β : L // monomWt hn β.1 = k} =>
            (⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩ : ↥(L.filter fun α => monomWt hn α = k))
          invFun := fun y : ↥(L.filter fun α => monomWt hn α = k) =>
            ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hc, hc, hwt k]
  let efib := fun k => Classical.choice (hfib k)
  let σ : L₂ ≃ L₁ := Equiv.ofFiberEquiv (f := fun β : L₂ => monomWt hn β.1)
    (g := fun β : L₁ => monomWt hn β.1) efib
  have hσ : ∀ β : L₂, monomWt hn (σ β).1 = monomWt hn β.1 := fun β =>
    Equiv.ofFiberEquiv_map efib β
  let φ : (Poly n ⧸ I₂) ≃ₗ[ℂ] (Poly n ⧸ I₁) := hB₂.basis.equiv hB₁.basis σ
  let actMap : ∀ (I : Ideal (Poly n)), IsAnInvariantIdeal n ζ I → ZMod (n + 1) →
      (Poly n ⧸ I) →ₗ[ℂ] (Poly n ⧸ I) := fun I hinv g =>
    Submodule.mapQ (I.restrictScalars ℂ) (I.restrictScalars ℂ) (anPolyAction n ζ g).toLinearMap
      (fun f hf => hinv g f hf)
  have hφ_act : ∀ (g : ZMod (n + 1)) (x : Poly n ⧸ I₂),
      φ (actMap I₂ hinv₂ g x) = actMap I₁ hinv₁ g (φ x) := by
    intro g x
    have hlin : φ.toLinearMap.comp (actMap I₂ hinv₂ g) =
        (actMap I₁ hinv₁ g).comp φ.toLinearMap :=
      hB₂.basis.ext fun β => by
        have hb2 : hB₂.basis β = Ideal.Quotient.mk I₂ (monomial β.1 1) := by
          simp [HasMonomBasis.basis]
        have hb1 : hB₁.basis (σ β) = Ideal.Quotient.mk I₁ (monomial (σ β).1 1) := by
          simp [HasMonomBasis.basis]
        have hstep2 : actMap I₂ hinv₂ g (hB₂.basis β) =
            ζ ^ (g * monomWt hn β.1).val • hB₂.basis β := by
          rw [hb2]
          change Ideal.Quotient.mk I₂ (anPolyAction n ζ g (monomial β.1 1)) = _
          rw [anPolyAction_monomial hn hζ, mul_one, mk_monomial_eq_smul]
        have hstep1 : actMap I₁ hinv₁ g (hB₁.basis (σ β)) =
            ζ ^ (g * monomWt hn (σ β).1).val • hB₁.basis (σ β) := by
          rw [hb1]
          change Ideal.Quotient.mk I₁ (anPolyAction n ζ g (monomial (σ β).1 1)) = _
          rw [anPolyAction_monomial hn hζ, mul_one, mk_monomial_eq_smul]
        simp [φ, hstep2, hstep1, hσ β]
    exact LinearMap.congr_fun hlin x

  rcases hrep with ⟨e, he⟩
  refine ⟨φ.trans e, fun g f => ?_⟩
  have := hφ_act g (Ideal.Quotient.mk I₂ f)
  change φ (Ideal.Quotient.mk I₂ (anPolyAction n ζ g f)) =
    actMap I₁ hinv₁ g (φ (Ideal.Quotient.mk I₂ f)) at this
  obtain ⟨f₁, hf₁⟩ := Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk I₂ f))
  simp only [LinearEquiv.trans_apply, this, ← hf₁]
  exact he g f₁

lemma wtCount_eq_of_hasQuotientRep {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (n + 1)) {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    {I : Ideal (Poly n)} (hinv : IsAnInvariantIdeal n ζ I) {L : Finset (Exp n)}
    (hB : HasMonomBasis I L) (hrep : HasQuotientRep n ζ ρ I) (k : ZMod (n + 1)) :
    wtCount hn L k =
      Module.finrank ℂ (LinearMap.ker (ρ (Multiplicative.ofAdd 1) - ζ ^ k.val • LinearMap.id)) := by
  let T : (Poly n ⧸ I) →ₗ[ℂ] (Poly n ⧸ I) :=
    Submodule.mapQ (I.restrictScalars ℂ) (I.restrictScalars ℂ) (anPolyAction n ζ 1).toLinearMap
      (fun f hf => hinv 1 f hf)
  have hT_basis : ∀ β : L, T (hB.basis β) = ζ ^ (monomWt hn β.1).val • hB.basis β := by
    intro β
    have hb : hB.basis β = Ideal.Quotient.mk I (monomial β.1 1) := by simp [HasMonomBasis.basis]
    rw [hb]
    change Ideal.Quotient.mk I (anPolyAction n ζ 1 (monomial β.1 1)) = _
    rw [anPolyAction_monomial hn hζ, one_mul, mul_one, mk_monomial_eq_smul]
  let K := LinearMap.ker (T - ζ ^ k.val • LinearMap.id)
  let S := {β : L // monomWt hn β.1 = k}
  have hmem : ∀ β : S, hB.basis β.1 ∈ K := by
    intro β
    simp [K, LinearMap.mem_ker, hT_basis, β.2]
  let bK : Module.Basis S ℂ K :=
    Module.Basis.mk (v := fun β : S => ⟨hB.basis β.1, hmem β⟩)
      (by
        rw [Fintype.linearIndependent_iff]
        intro u hu
        have hu' : ∑ β : S, u β • hB.basis β.1 = 0 := by
          simpa using congrArg Subtype.val hu
        have hinj : Function.Injective (fun β : S => β.1) := Subtype.val_injective
        exact Fintype.linearIndependent_iff.mp (hB.basis.linearIndependent.comp _ hinj) u hu')
      (by
        rintro ⟨x, hx⟩ -
        have hzero : ∑ β : L, ((hB.basis.repr x β) * (ζ ^ (monomWt hn β.1).val - ζ ^ k.val)) •
            hB.basis β = 0 := by
          have hx' : T x - ζ ^ k.val • x = 0 := hx
          rw [← hB.basis.sum_repr x] at hx'
          simp only [map_sum, map_smul, hT_basis, Finset.smul_sum, ← Finset.sum_sub_distrib] at hx'
          rw [← hx']
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [mul_sub, sub_smul, smul_smul, smul_smul, mul_comm (ζ ^ k.val)]
        have hcoeff := Fintype.linearIndependent_iff.mp hB.basis.linearIndependent _ hzero
        have hsum : ∑ β : S, hB.basis.repr x β.1 • hB.basis β.1 =
            ∑ β : L, hB.basis.repr x β • hB.basis β :=
          Fintype.sum_of_injective (e := fun β : S => β.1) Subtype.val_injective
            (f := fun β : S => hB.basis.repr x β.1 • hB.basis β.1)
            (g := fun β : L => hB.basis.repr x β • hB.basis β)
            (fun β hnot => by
              have hne : monomWt hn β.1 ≠ k := fun heq => hnot ⟨⟨β, heq⟩, rfl⟩
              have hzne : ζ ^ (monomWt hn β.1).val - ζ ^ k.val ≠ 0 :=
                sub_ne_zero.mpr fun heq => hne (root_pow_zmod_inj hζ heq)
              have hr : hB.basis.repr x β = 0 :=
                (mul_eq_zero.mp (hcoeff β)).resolve_right hzne
              simp [hr])
            (fun _ => rfl)
        have hsub : (⟨x, hx⟩ : K) =
            ∑ β : S, hB.basis.repr x β.1 • (⟨hB.basis β.1, hmem β⟩ : K) := by
          apply Subtype.ext
          have hcoe : ((∑ β : S, hB.basis.repr x β.1 • (⟨hB.basis β.1, hmem β⟩ : K) : K) : Poly n ⧸ I) =
              ∑ β : S, hB.basis.repr x β.1 • hB.basis β.1 := by
            rw [AddSubmonoidClass.coe_finsetSum]
            rfl
          rw [hcoe, hsum, hB.basis.sum_repr x]
        rw [hsub]
        exact Submodule.sum_mem _ fun β _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self β)))
  have hcard : wtCount hn L k = Module.finrank ℂ K := by
    rw [Module.finrank_eq_card_basis bK, wtCount, ← Fintype.card_coe]
    exact (Fintype.card_congr
      { toFun := fun x : S =>
          (⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩ : ↥(L.filter fun α => monomWt hn α = k))
        invFun := fun y : ↥(L.filter fun α => monomWt hn α = k) =>
          ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).symm
  rw [hcard]
  rcases hrep with ⟨e, he⟩
  have heT : ∀ x, e (T x) = ρ (Multiplicative.ofAdd 1) (e x) := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact he 1 f
  let eK : K ≃ₗ[ℂ] LinearMap.ker (ρ (Multiplicative.ofAdd 1) - ζ ^ k.val • LinearMap.id) :=
    LinearEquiv.ofBijective
      (e.toLinearMap.restrict (p := K)
        (q := LinearMap.ker (ρ (Multiplicative.ofAdd 1) - ζ ^ k.val • LinearMap.id))
        fun x hx => by
          have hx' : T x - ζ ^ k.val • x = 0 := hx
          change ρ (Multiplicative.ofAdd 1) (e x) - ζ ^ k.val • e x = 0
          rw [← heT x, ← map_smul, ← map_sub, hx', map_zero])
      ⟨fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val hxy)),
       fun y => by
        refine ⟨⟨e.symm y.1, ?_⟩, Subtype.ext (e.apply_symm_apply y.1)⟩
        apply e.injective
        have hy := y.2
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, map_sub, map_smul, map_zero, heT, e.apply_symm_apply] at hy ⊢
        exact hy⟩
  exact eK.finrank_eq

def IsOrderIdeal {n : ℕ} (L : Finset (Exp n)) : Prop :=
  ∀ ⦃α β : Exp n⦄, α ∈ L → β ≤ α → β ∈ L

lemma expDeg_lt_card {n : ℕ} {L : Finset (Exp n)} (hL : IsOrderIdeal L)
    {α : Exp n} (hα : α ∈ L) : expDeg α < L.card := by
  suffices ∀ m (L : Finset (Exp n)), IsOrderIdeal L → ∀ α ∈ L, expDeg α = m → m < L.card from
    this (expDeg α) L hL α hα rfl
  intro m
  induction m with
  | zero =>
    intro L _ α hα _
    exact Finset.card_pos.mpr ⟨α, hα⟩
  | succ m ih =>
    intro L hL α hα hm
    have hpos : ∃ i : Fin n, 0 < α i := by
      by_contra hall
      push Not at hall
      have h0 : expDeg α = 0 := by
        rw [expDeg_eq_sum]
        exact Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hall i)
      omega
    rcases hpos with ⟨i, hi⟩
    let α' : Exp n := α - Finsupp.single i 1
    have hle : α' ≤ α := fun j => by simp [α']
    have hdeg' : expDeg α' = m := by
      have : expDeg α = expDeg α' + 1 := by
        simp only [expDeg_eq_sum]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j => α' j) (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, α' j = ∑ j ∈ Finset.univ.erase i, α j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [α', hne]
        have hi' : α' i = α i - 1 := by simp [α']
        omega
      omega
    let L' : Finset (Exp n) := L.filter fun β => β ≤ α'
    have hL' : IsOrderIdeal L' := by
      intro β γ hβ hγ
      simp only [L', Finset.mem_filter] at hβ ⊢
      exact ⟨hL hβ.1 hγ, hγ.trans hβ.2⟩
    have hα' : α' ∈ L' := Finset.mem_filter.mpr ⟨hL hα hle, le_rfl⟩
    have hlt := ih L' hL' α' hα' hdeg'
    have hsub : L' ⊆ L.erase α := by
      intro β hβ
      simp only [L', Finset.mem_filter] at hβ
      refine Finset.mem_erase.mpr ⟨?_, hβ.1⟩
      intro rfl
      have := hβ.2 i
      simp [α'] at this
      omega
    have hcard : L'.card ≤ (L.erase α).card := Finset.card_le_card hsub
    have herase : (L.erase α).card + 1 = L.card := Finset.card_erase_add_one hα
    omega

def monomIdeal {n : ℕ} (L : Finset (Exp n)) (hL : IsOrderIdeal L) : Ideal (Poly n) where
  carrier := {f | ∀ β ∈ L, coeff β f = 0}
  add_mem' {f g} hf hg β hβ := by simp [hf β hβ, hg β hβ]
  zero_mem' β _ := by simp
  smul_mem' p {f} hf β hβ := by
    rw [smul_eq_mul, p.as_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [f.as_sum, Finset.mul_sum, coeff_sum]
    refine Finset.sum_eq_zero fun δ _ => ?_
    rw [monomial_mul, coeff_monomial]
    split_ifs with hx
    · have hle : δ ≤ β := fun i => by have := DFunLike.congr_fun hx i; simp at this; omega
      simp [hf δ (hL hβ hle)]
    · rfl

lemma mem_monomIdeal {n : ℕ} {L : Finset (Exp n)} {hL : IsOrderIdeal L} {f : Poly n} :
    f ∈ monomIdeal L hL ↔ ∀ β ∈ L, coeff β f = 0 := Iff.rfl

lemma isAnInvariant_monomIdeal {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    {L : Finset (Exp n)} (hL : IsOrderIdeal L) :
    IsAnInvariantIdeal n ζ (monomIdeal L hL) := by
  intro g f hf β hβ
  rw [f.as_sum, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [anPolyAction_monomial hn hζ, coeff_monomial]
  split_ifs with h
  · subst h; simp [hf α hβ]
  · rfl

lemma hasMonomBasis_monomIdeal {n : ℕ} {L : Finset (Exp n)} (hL : IsOrderIdeal L) :
    HasMonomBasis (monomIdeal L hL) L where
  span f := ⟨fun β => coeff β f, fun β hβ => by simp [coeff_sum, coeff_monomial, hβ]⟩
  indep u hu β hβ := by
    have := hu β hβ
    simpa [coeff_sum, coeff_monomial, hβ] using this

/-! ### Section 3: Equivariant Gröbner degeneration to a monomial ideal -/

def toLexExp {n : ℕ} (α : Exp n) : Lex (Fin n → ℕ) :=
  toLex fun i => α i

lemma toLexExp_injective {n : ℕ} : Function.Injective (@toLexExp n) := by
  intro α β h
  ext i
  exact congrFun (congrArg ofLex h) i

def lexLt {n : ℕ} (α β : Exp n) : Prop :=
  toLexExp α < toLexExp β

lemma lexLt_wf (n : ℕ) : WellFounded (@lexLt n) :=
  InvImage.wf toLexExp wellFounded_lt

lemma lexLt_add_left {n : ℕ} {α β : Exp n} (γ : Exp n) (h : lexLt α β) :
    lexLt (γ + α) (γ + β) := by
  rcases h with ⟨i, hpre, hlt⟩
  refine ⟨i, fun j hj => ?_, ?_⟩
  · change γ j + α j = γ j + β j; exact congrArg (γ j + ·) (hpre j hj)
  · change γ i + α i < γ i + β i; exact Nat.add_lt_add_left hlt (γ i)

noncomputable def leadMon {n : ℕ} (f : Poly n) (hf : f ≠ 0) : Exp n :=
  have hne : (f.support.image toLexExp).Nonempty :=
    (support_nonempty.mpr hf).image toLexExp
  Classical.choose (Finset.mem_image.mp (Finset.max'_mem _ hne))

lemma leadMon_mem_support {n : ℕ} (f : Poly n) (hf : f ≠ 0) :
    leadMon f hf ∈ f.support :=
  (Classical.choose_spec (Finset.mem_image.mp
    (Finset.max'_mem _ ((support_nonempty.mpr hf).image toLexExp)))).1

lemma toLexExp_le_leadMon {n : ℕ} (f : Poly n) (hf : f ≠ 0) {β : Exp n} (hβ : β ∈ f.support) :
    toLexExp β ≤ toLexExp (leadMon f hf) := by
  have hspec := (Classical.choose_spec (Finset.mem_image.mp
    (Finset.max'_mem _ ((support_nonempty.mpr hf).image toLexExp)))).2
  change toLexExp β ≤ toLexExp (Classical.choose _)
  rw [hspec]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem toLexExp hβ)

lemma lexLt_of_mem_support_ne {n : ℕ} (f : Poly n) (hf : f ≠ 0) {β : Exp n}
    (hβ : β ∈ f.support) (hne : β ≠ leadMon f hf) : lexLt β (leadMon f hf) :=
  lt_of_le_of_ne (toLexExp_le_leadMon f hf hβ) (toLexExp_injective.ne hne)

lemma mul_monomial_one_ne_zero {n : ℕ} (γ : Exp n) {f : Poly n} (hf : f ≠ 0) :
    monomial γ (1 : ℂ) * f ≠ 0 := by
  intro h0
  have hα := mem_support_iff.mp (leadMon_mem_support f hf)
  have hc : coeff (γ + leadMon f hf) (monomial γ (1 : ℂ) * f) = coeff (leadMon f hf) f := by
    simp [coeff_monomial_mul]
  rw [h0, coeff_zero] at hc
  exact hα hc.symm

lemma leadMon_monomial_mul {n : ℕ} (γ : Exp n) {f : Poly n} (hf : f ≠ 0) :
    leadMon (monomial γ (1 : ℂ) * f) (mul_monomial_one_ne_zero γ hf) = γ + leadMon f hf := by
  set g := monomial γ (1 : ℂ) * f
  have hg : g ≠ 0 := mul_monomial_one_ne_zero γ hf
  apply toLexExp_injective
  apply le_antisymm
  · have hcoeff : coeff (leadMon g hg) (monomial γ (1 : ℂ) * f) ≠ 0 :=
      mem_support_iff.mp (leadMon_mem_support g hg)
    rw [f.as_sum, Finset.mul_sum, coeff_sum] at hcoeff
    obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [monomial_mul, one_mul, coeff_monomial] at hne
    split_ifs at hne with heq
    · rw [← heq]
      rcases eq_or_ne β (leadMon f hf) with rfl | hne'
      · exact le_rfl
      · exact le_of_lt (lexLt_add_left γ (lexLt_of_mem_support_ne f hf hβ hne'))
    · exact absurd rfl hne

  · refine toLexExp_le_leadMon g hg (mem_support_iff.mpr ?_)
    simpa [g, coeff_monomial_mul] using mem_support_iff.mp (leadMon_mem_support f hf)

def IsStdMonom {n : ℕ} (I : Ideal (Poly n)) (α : Exp n) : Prop :=
  ∀ (f : Poly n), f ∈ I → ∀ hf : f ≠ 0, leadMon f hf ≠ α

lemma linearIndependent_stdMonom {n : ℕ} (I : Ideal (Poly n)) (S : Finset (Exp n))
    (hS : ∀ β ∈ S, IsStdMonom I β) :
    LinearIndependent ℂ (fun β : S => Ideal.Quotient.mk I (monomial β.1 (1 : ℂ))) := by
  rw [Fintype.linearIndependent_iff]
  intro u hu
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨β₀, hβ₀⟩
  let f : Poly n := ∑ β : S, monomial β.1 (u β)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hc : coeff β₀.1 f = u β₀ := by
      simp only [f, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single β₀]
      · simp
      · intro β _ hne; have : β.1 ≠ β₀.1 := Subtype.val_injective.ne hne; simp [this]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [h0, coeff_zero] at hc
    exact hβ₀ hc.symm
  have hf_mem : f ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have : Ideal.Quotient.mk I f = ∑ β : S, u β • Ideal.Quotient.mk I (monomial β.1 (1 : ℂ)) := by
      simp only [f, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [mk_monomial_eq_smul]
    rw [this, hu]
  have hsupp : leadMon f hf_ne ∈ S := by
    have hc := mem_support_iff.mp (leadMon_mem_support f hf_ne)
    simp only [f, coeff_sum, coeff_monomial] at hc
    obtain ⟨β, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    split_ifs at hne with heq
    · exact heq ▸ β.2
    · exact absurd rfl hne
  exact hS _ hsupp f hf_mem hf_ne rfl

lemma finite_stdMonom {n : ℕ} (I : Ideal (Poly n)) [Module.Finite ℂ (Poly n ⧸ I)] :
    {α : Exp n | IsStdMonom I α}.Finite := by
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℂ (Poly n ⧸ I) + 1)
  have hli := linearIndependent_stdMonom I S fun β hβ => hSsub hβ
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hScard] at hle
  omega

noncomputable def projWt {n : ℕ} (_hn : 3 ≤ n) (ζ : ℂ) (k : ZMod (n + 1)) (f : Poly n) : Poly n :=
  ((n + 1 : ℂ)⁻¹) •
    ∑ g : ZMod (n + 1), (ζ ^ (g * k).val)⁻¹ • anPolyAction n ζ g f

lemma projWt_mem {n : ℕ} (_hn : 3 ≤ n) {ζ : ℂ} {I : Ideal (Poly n)}
    (hinv : IsAnInvariantIdeal n ζ I) (k : ZMod (n + 1)) {f : Poly n} (hf : f ∈ I) :
    projWt _hn ζ k f ∈ I :=
  (I.restrictScalars ℂ).smul_mem _ (I.sum_mem fun g _ => (I.restrictScalars ℂ).smul_mem _ (hinv g f hf))

lemma projWt_monomial {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    (k : ZMod (n + 1)) (β : Exp n) (r : ℂ) :
    projWt hn ζ k (monomial β r) = if monomWt hn β = k then monomial β r else 0 := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  simp only [projWt, anPolyAction_monomial hn hζ, smul_monomial, smul_eq_mul]
  have hcoef : ∀ g : ZMod (n + 1),
      (ζ ^ (g * k).val)⁻¹ * (ζ ^ (g * monomWt hn β).val * r) =
        ζ ^ (g * (monomWt hn β - k)).val * r := by
    intro g
    rw [← mul_assoc, ← root_pow_zmod_neg hζ, ← root_pow_zmod_add hζ]
    congr 3
    ring
  have hsum_rw : (∑ g : ZMod (n + 1), monomial β ((ζ ^ (g * k).val)⁻¹ * (ζ ^ (g * monomWt hn β).val * r))) =
      ∑ g : ZMod (n + 1), monomial β (ζ ^ (g * (monomWt hn β - k)).val * r) :=
    Finset.sum_congr rfl fun g _ => by rw [hcoef g]
  rw [hsum_rw]
  have hsum_mon : (∑ g : ZMod (n + 1), monomial β (ζ ^ (g * (monomWt hn β - k)).val * r)) =
      monomial β ((∑ g : ZMod (n + 1), ζ ^ (g * (monomWt hn β - k)).val) * r) := by
    rw [Finset.sum_mul, map_sum]
  rw [hsum_mon, smul_monomial, smul_eq_mul]
  split_ifs with heq
  · have hsum1 : (∑ _g : ZMod (n + 1), ζ ^ (0 : ZMod (n + 1)).val) = ((n : ℂ) + 1) := by
      rw [ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
    simp_rw [heq, sub_self, mul_zero]
    rw [hsum1, ← mul_assoc, inv_mul_cancel₀ hn1, one_mul]
  · have hd : monomWt hn β - k ≠ 0 := sub_ne_zero.mpr heq
    set δ := monomWt hn β - k
    let ξ : ℂ := ζ ^ δ.val
    have hξ1 : ξ ≠ 1 := by
      intro h1
      apply hd
      exact root_pow_zmod_inj hζ (by simpa [ξ] using h1)
    have hξpow : ξ ^ (n + 1) = 1 := by
      dsimp only [ξ]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hgeom : (∑ g : ZMod (n + 1), ζ ^ (g * δ).val) = 0 := by
      have hconv : (∑ g : ZMod (n + 1), ζ ^ (g * δ).val) =
          ∑ j ∈ Finset.range (n + 1), ξ ^ j := by
        calc ∑ g : ZMod (n + 1), ζ ^ (g * δ).val
            = ∑ g : ZMod (n + 1), ξ ^ g.val := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [mul_comm, root_pow_zmod_mul hζ]
          _ = ∑ j : Fin (n + 1), ξ ^ j.val :=
              Fintype.sum_equiv (ZMod.finEquiv (n + 1)).toEquiv (fun g : ZMod (n + 1) => ξ ^ g.val) (fun j : Fin (n + 1) => ξ ^ j.val) fun _ => rfl
          _ = ∑ j ∈ Finset.range (n + 1), ξ ^ j := Fin.sum_univ_eq_sum_range (fun j => ξ ^ j) _
      rw [hconv, geom_sum_eq hξ1, hξpow, sub_self, zero_div]
    rw [hgeom, zero_mul, mul_zero]; simp

lemma sum_monomial_eq {n : ℕ} {ι : Type*} (s : Finset ι) (β : Exp n) (g : ι → ℂ) :
    (∑ a ∈ s, monomial β (g a) : Poly n) = monomial β (∑ a ∈ s, g a) :=
  (map_sum (monomial β) g s).symm

lemma grobner_normal_forms {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    {I : Ideal (Poly n)} (hinv : IsAnInvariantIdeal n ζ I) [Module.Finite ℂ (Poly n ⧸ I)] :
    ∃ (L : Finset (Exp n)) (c : Exp n → Exp n → ℂ),
      IsOrderIdeal L ∧
      HasMonomBasis I L ∧
      (∀ α, α ∉ L → monomial α (1 : ℂ) - ∑ β ∈ L, monomial β (c α β) ∈ I) ∧
      (∀ α, α ∉ L → ∀ β ∈ L, c α β ≠ 0 → lexLt β α ∧ monomWt hn β = monomWt hn α) := by
  let L : Finset (Exp n) := (finite_stdMonom I).toFinset
  have hmemL : ∀ α, α ∈ L ↔ IsStdMonom I α := fun α => Set.Finite.mem_toFinset _
  have hL : IsOrderIdeal L := by
    intro α β hα hle
    rw [hmemL]
    intro f hf hfne heq
    have hmul_ne : monomial (α - β) (1 : ℂ) * f ≠ 0 := mul_monomial_one_ne_zero (α - β) hfne
    refine (hmemL α).mp hα (monomial (α - β) 1 * f) (I.mul_mem_left _ hf) hmul_ne ?_
    rw [leadMon_monomial_mul (α - β) hfne, heq, tsub_add_cancel_of_le hle]
  have hnf_raw : ∀ α : Exp n, ∃ u : Exp n → ℂ,
      (monomial α (1 : ℂ) - ∑ β ∈ L, monomial β (u β) ∈ I) ∧
      (∀ β ∈ L, u β ≠ 0 → β = α ∨ lexLt β α) := by
    intro α
    refine (lexLt_wf n).induction
      (C := fun α => ∃ u : Exp n → ℂ,
        (monomial α (1 : ℂ) - ∑ β ∈ L, monomial β (u β) ∈ I) ∧
        (∀ β ∈ L, u β ≠ 0 → β = α ∨ lexLt β α)) α fun α ih => ?_
    by_cases hα : α ∈ L
    · refine ⟨fun β => if β = α then 1 else 0, ?_, ?_⟩
      · have : ∑ β ∈ L, monomial β (if β = α then (1 : ℂ) else 0) = monomial α 1 := by
          rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hne; simp [hne]
          · intro habs; exact absurd hα habs
        rw [this, sub_self]; exact I.zero_mem
      · intro β _ hne
        by_cases heq : β = α
        · exact Or.inl heq
        · simp [heq] at hne
    · have hnot : ¬ IsStdMonom I α := fun hs => hα ((hmemL α).mpr hs)
      unfold IsStdMonom at hnot
      push Not at hnot
      rcases hnot with ⟨f, hfI, hfne, hlead⟩
      have hca : coeff α f ≠ 0 := hlead ▸ mem_support_iff.mp (leadMon_mem_support f hfne)
      let S : Finset (Exp n) := f.support.erase α
      have hltS : ∀ γ ∈ S, lexLt γ α := by
        intro γ hγ
        rw [Finset.mem_erase] at hγ
        have hne' : γ ≠ leadMon f hfne := hlead.symm ▸ hγ.1
        rw [← hlead]
        exact lexLt_of_mem_support_ne f hfne hγ.2 hne'
      have hdecomp : (coeff α f)⁻¹ • f =
          monomial α 1 + ∑ γ ∈ S, monomial γ ((coeff α f)⁻¹ * coeff γ f) := by
        conv_lhs => rw [f.as_sum]
        rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (hlead ▸ leadMon_mem_support f hfne)]
        simp [S, smul_monomial, inv_mul_cancel₀ hca]
      choose v hv_mem hv_lt using fun (γ : S) => ih γ.1 (hltS γ.1 γ.2)
      let u : Exp n → ℂ := fun β =>
        - ∑ γ : S, (coeff α f)⁻¹ * coeff γ.1 f * v γ β
      refine ⟨u, ?_, ?_⟩
      · have hdiff : monomial α (1 : ℂ) - ∑ β ∈ L, monomial β (u β) =
            (coeff α f)⁻¹ • f -
              ∑ γ : S, ((coeff α f)⁻¹ * coeff γ.1 f) •
                (monomial γ.1 1 - ∑ β ∈ L, monomial β (v γ β)) := by
          rw [hdecomp]
          have h1 : (∑ γ ∈ S, monomial γ ((coeff α f)⁻¹ * coeff γ f)) =
              ∑ γ : S, ((coeff α f)⁻¹ * coeff γ.1 f) • monomial γ.1 (1 : ℂ) := by
            rw [← Finset.sum_attach S]
            refine Finset.sum_congr rfl fun γ _ => ?_
            simp [smul_monomial]
          rw [h1]
          simp only [smul_sub, Finset.sum_sub_distrib, sub_sub_eq_add_sub]
          have h2 : ∑ β ∈ L, monomial β (u β) =
              - ∑ γ : S, ((coeff α f)⁻¹ * coeff γ.1 f) • ∑ β ∈ L, monomial β (v γ β) := by
            simp only [u, Finset.smul_sum, smul_monomial, smul_eq_mul]
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [sum_monomial_eq, ← map_neg]
          rw [h2]
          abel
        rw [hdiff]
        exact I.sub_mem (ideal_smul_mem I _ hfI) (I.sum_mem fun γ _ => ideal_smul_mem I _ (hv_mem γ))
      · intro β hβ hne
        simp only [u, neg_ne_zero] at hne
        obtain ⟨γ, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hvne : v γ β ≠ 0 := right_ne_zero_of_mul hterm
        rcases hv_lt γ β hβ hvne with rfl | hlt
        · exact Or.inr (hltS γ.1 γ.2)
        · exact Or.inr (lt_trans hlt (hltS γ.1 γ.2))
  choose u hu_mem hu_lt using hnf_raw
  let c : Exp n → Exp n → ℂ := fun α β =>
    if monomWt hn β = monomWt hn α then u α β else 0
  have hc_mem : ∀ α, α ∉ L → monomial α (1 : ℂ) - ∑ β ∈ L, monomial β (c α β) ∈ I := by
    intro α hα
    have hp := projWt_mem hn hinv (monomWt hn α) (hu_mem α)
    have heq : projWt hn ζ (monomWt hn α) (monomial α 1 - ∑ β ∈ L, monomial β (u α β)) =
        monomial α 1 - ∑ β ∈ L, monomial β (c α β) := by
      simp only [projWt, map_sub, smul_sub, Finset.sum_sub_distrib]
      congr 1
      · simpa [projWt] using projWt_monomial hn hζ (monomWt hn α) α 1
      · change projWt hn ζ (monomWt hn α) (∑ β ∈ L, monomial β (u α β)) = _
        have : projWt hn ζ (monomWt hn α) (∑ β ∈ L, monomial β (u α β)) =
            ∑ β ∈ L, projWt hn ζ (monomWt hn α) (monomial β (u α β)) := by
          simp only [projWt, map_sum, Finset.smul_sum]
          rw [Finset.sum_comm]
        rw [this]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [projWt_monomial hn hζ]
        simp only [c]
        split_ifs <;> simp
    rwa [heq] at hp
  have hc_prop : ∀ α, α ∉ L → ∀ β ∈ L, c α β ≠ 0 → lexLt β α ∧ monomWt hn β = monomWt hn α := by
    intro α hα β hβ hne
    simp only [c] at hne
    split_ifs at hne with hwt
    · refine ⟨?_, hwt⟩
      rcases hu_lt α β hβ hne with rfl | hlt
      · exact absurd hβ hα
      · exact hlt
    · exact absurd rfl hne
  have hB : HasMonomBasis I L :=
    ⟨fun f => ⟨fun β => ∑ α ∈ f.support, coeff α f * u α β, by
      have : f - ∑ β ∈ L, monomial β (∑ α ∈ f.support, coeff α f * u α β) =
          ∑ α ∈ f.support, coeff α f • (monomial α 1 - ∑ β ∈ L, monomial β (u α β)) := by
        have hfsum := f.as_sum
        simp only [smul_sub, Finset.sum_sub_distrib, smul_monomial, smul_eq_mul, mul_one,
          Finset.smul_sum]
        rw [← hfsum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => (sum_monomial_eq _ β _).symm
      rw [this]
      exact I.sum_mem fun α _ => ideal_smul_mem I _ (hu_mem α)⟩,
    fun v hv β hβ => by
      have hli := Fintype.linearIndependent_iff.mp
        (linearIndependent_stdMonom I L fun γ hγ => (hmemL γ).mp hγ)
      have h0 : ∑ γ : L, v γ.1 • Ideal.Quotient.mk I (monomial γ.1 1) = 0 := by
        have : (∑ γ : L, v γ.1 • Ideal.Quotient.mk I (monomial γ.1 1)) =
            Ideal.Quotient.mk I (∑ γ ∈ L, monomial γ (v γ)) := by
          rw [map_sum, ← Finset.sum_attach L]
          exact Finset.sum_congr rfl fun γ _ => (mk_monomial_eq_smul I γ.1 (v γ.1)).symm
        rw [this, Ideal.Quotient.eq_zero_iff_mem]
        exact hv
      exact hli (fun γ => v γ.1) h0 ⟨β, hβ⟩⟩
  exact ⟨L, c, hL, hB, hc_mem, hc_prop⟩

def lexWt {n : ℕ} (d : ℕ) (i : Fin n) : ℕ :=
  (d + 1) ^ (n - 1 - i.val)

def wtNat {n : ℕ} (d : ℕ) (α : Exp n) : ℕ :=
  ∑ i : Fin n, lexWt d i * α i

lemma sum_base_lt (d m : ℕ) : ∑ j ∈ Finset.range m, (d + 1) ^ j * d < (d + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (d + 1) ^ m * (d + 1) = (d + 1) ^ m + (d + 1) ^ m * d := by ring
    omega

lemma wtNat_lt_of_lexLt {n d : ℕ} {β α : Exp n} (hβ : ∀ i, β i ≤ d) (hlt : lexLt β α) :
    wtNat d β < wtNat d α := by
  rcases hlt with ⟨i₀, hpre, hi₀⟩
  simp only [toLexExp] at hpre hi₀
  have hsplit : ∀ γ : Exp n, wtNat d γ =
      (∑ i ∈ Finset.univ.filter (· < i₀), lexWt d i * γ i) +
      lexWt d i₀ * γ i₀ +
      (∑ i ∈ Finset.univ.filter (i₀ < ·), lexWt d i * γ i) := by
    intro γ
    unfold wtNat
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i₀)]
    have hnot : Finset.univ.filter (fun i : Fin n => ¬ i < i₀) =
        insert i₀ (Finset.univ.filter (i₀ < ·)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
      exact ⟨fun h => (lt_or_eq_of_le h).elim Or.inr (Or.inl ∘ Eq.symm),
        fun h => h.elim (fun hi => hi ▸ le_rfl) le_of_lt⟩
    rw [hnot, Finset.sum_insert (by simp), add_assoc]
  have hsame : ∑ i ∈ Finset.univ.filter (· < i₀), lexWt d i * β i =
      ∑ i ∈ Finset.univ.filter (· < i₀), lexWt d i * α i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact congrArg (lexWt d i * ·) (hpre i (Finset.mem_filter.mp hi).2)
  have htail : ∑ i ∈ Finset.univ.filter (i₀ < ·), lexWt d i * β i < lexWt d i₀ := by
    calc ∑ i ∈ Finset.univ.filter (i₀ < ·), lexWt d i * β i
        ≤ ∑ i ∈ Finset.univ.filter (i₀ < ·), (d + 1) ^ (n - 1 - i.val) * d := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hβ i)
      _ ≤ ∑ j ∈ Finset.range (n - 1 - i₀.val), (d + 1) ^ j * d := by
          have himg : (Finset.univ.filter (i₀ < ·)).image (fun i : Fin n => n - 1 - i.val) ⊆
              Finset.range (n - 1 - i₀.val) := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
            have hlt' : i₀.val < i.val := (Finset.mem_filter.mp hi).2
            have hilt : i.val < n := i.2
            exact Finset.mem_range.mpr (by omega)
          have hinj : Set.InjOn (fun i : Fin n => n - 1 - i.val)
              (Finset.univ.filter (i₀ < ·) : Set (Fin n)) := by
            intro i₁ _ i₂ _ heq
            dsimp only at heq
            apply Fin.ext
            have := i₁.2; have := i₂.2; omega
          rw [← Finset.sum_image (f := fun j => (d + 1) ^ j * d) hinj]
          exact Finset.sum_le_sum_of_subset himg
      _ < (d + 1) ^ (n - 1 - i₀.val) := sum_base_lt d _
  have hmid : lexWt d i₀ * (β i₀ + 1) ≤ lexWt d i₀ * α i₀ :=
    Nat.mul_le_mul_left _ hi₀
  have hmid' : lexWt d i₀ * β i₀ + lexWt d i₀ ≤ lexWt d i₀ * α i₀ := by
    simpa [mul_add] using hmid
  rw [hsplit β, hsplit α, hsame]
  omega

noncomputable def scaleAlg (n d : ℕ) (t : ℂ) : Poly n →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval fun i => C (t ^ lexWt d i) * X i

lemma scaleAlg_monomial {n d : ℕ} (t : ℂ) (α : Exp n) (r : ℂ) :
    scaleAlg n d t (monomial α r) = monomial α (t ^ wtNat d α * r) := by
  simp only [scaleAlg, aeval_monomial, algebraMap_eq]
  have hprod : (α.prod fun i k => (C (t ^ lexWt d i) * X i) ^ k) =
      monomial α (∏ i : Fin n, (t ^ lexWt d i) ^ α i) := by
    have h1 : (α.prod fun i k => (C (t ^ lexWt d i) * X i) ^ k) =
        ∏ i : Fin n, (C (t ^ lexWt d i) ^ α i * X i ^ α i) := by
      unfold Finsupp.prod
      simp_rw [mul_pow]
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp hi]; simp
    simp_rw [← map_pow] at h1
    rw [h1, Finset.prod_mul_distrib, ← map_prod]
    have h2 : (∏ i : Fin n, (X i : Poly n) ^ α i) = monomial α 1 := by
      rw [monomial_eq, C_1, one_mul]
      unfold Finsupp.prod
      refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      rw [Finsupp.notMem_support_iff.mp hi]; simp
    rw [h2, C_mul_monomial, mul_one]
  rw [hprod, C_mul_monomial, mul_comm r]
  congr 2
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

lemma scaleAlg_one (n d : ℕ) (f : Poly n) : scaleAlg n d 1 f = f := by
  have h := f.as_sum
  conv_lhs => rw [h]
  conv_rhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [scaleAlg_monomial, one_pow, one_mul]

lemma scaleAlg_comm_action {n d : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    (t : ℂ) (g : ZMod (n + 1)) (f : Poly n) :
    scaleAlg n d t (anPolyAction n ζ g f) = anPolyAction n ζ g (scaleAlg n d t f) := by
  rw [f.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [anPolyAction_monomial hn hζ, scaleAlg_monomial]
  ring_nf

lemma joined_to_monomIdeal {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    (x : EquivHilb n ζ ρ) :
    ∃ (L : Finset (Exp n)) (hL : IsOrderIdeal L)
      (hmem : IsAnInvariantIdeal n ζ (monomIdeal L hL) ∧ HasQuotientRep n ζ ρ (monomIdeal L hL)),
      Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal L hL, hmem⟩ x := by
  rcases x with ⟨I, hinv, hrep⟩
  have hfin : Module.Finite ℂ (Poly n ⧸ I) := by
    rcases hrep with ⟨e, _⟩
    exact Module.Finite.equiv e.symm
  set d := Module.finrank ℂ V
  have hrank : Module.finrank ℂ (Poly n ⧸ I) = d := by
    rcases hrep with ⟨e, _⟩
    exact e.finrank_eq
  obtain ⟨L, c, hL, hBI, hc_mem, hc_prop⟩ := grobner_normal_forms hn hζ hinv
  have hLcard : L.card = d := hBI.card_eq_finrank.trans hrank
  have hwt_lt : ∀ α, α ∉ L → ∀ β ∈ L, c α β ≠ 0 → wtNat d β < wtNat d α := by
    intro α hα β hβ hne
    refine wtNat_lt_of_lexLt (fun i => ?_) (hc_prop α hα β hβ hne).1
    exact le_of_lt ((single_le_expDeg β i).trans_lt ((expDeg_lt_card hL hβ).trans_eq hLcard))
  let J : ℂ → Ideal (Poly n) := fun t =>
    if t = 0 then monomIdeal L hL else I.comap (scaleAlg n d t).toRingHom
  have hJ_inv : ∀ t, IsAnInvariantIdeal n ζ (J t) := by
    intro t
    by_cases ht : t = 0
    · simpa [J, ht] using isAnInvariant_monomIdeal hn hζ hL
    · intro g f hf
      simp only [J, ht, ↓reduceIte, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe] at hf ⊢
      rw [scaleAlg_comm_action hn hζ]
      exact hinv g _ hf
  have hJ_nf : ∀ (t : ℂ) (α : Exp n), α ∉ L →
      monomial α (1 : ℂ) -
        ∑ β ∈ L, monomial β (c α β * t ^ (wtNat d α - wtNat d β)) ∈ J t := by
    intro t α hα
    by_cases ht : t = 0
    · subst ht
      simp only [J, ↓reduceIte, mem_monomIdeal]
      have h0 : ∑ β ∈ L, monomial β (c α β * (0 : ℂ) ^ (wtNat d α - wtNat d β)) =
          (0 : Poly n) := by
        refine Finset.sum_eq_zero fun β hβ => ?_
        by_cases hc0 : c α β = 0
        · simp [hc0]
        · have hpos : wtNat d α - wtNat d β ≠ 0 := by
            have := hwt_lt α hα β hβ hc0; omega
          rw [zero_pow hpos, mul_zero]; simp
      rw [h0, sub_zero]
      intro β hβ
      have hne : α ≠ β := fun h => hα (h ▸ hβ)
      simp [coeff_monomial, hne]
    · simp only [J, ht, ↓reduceIte, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hsc : scaleAlg n d t
          (monomial α 1 - ∑ β ∈ L, monomial β (c α β * t ^ (wtNat d α - wtNat d β))) =
          t ^ wtNat d α • (monomial α 1 - ∑ β ∈ L, monomial β (c α β)) := by
        simp only [map_sub, map_sum, scaleAlg_monomial, smul_sub, Finset.smul_sum,
          smul_monomial, smul_eq_mul, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun β hβ => ?_
        by_cases hc0 : c α β = 0
        · simp [hc0]
        · have hlt := hwt_lt α hα β hβ hc0
          congr 1
          calc t ^ wtNat d β * (c α β * t ^ (wtNat d α - wtNat d β))
              = (t ^ wtNat d β * t ^ (wtNat d α - wtNat d β)) * c α β := by ring
            _ = t ^ wtNat d α * c α β := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hsc]
      exact ideal_smul_mem I _ (hc_mem α hα)
  have hJ_indep : ∀ (t : ℂ) (u : Exp n → ℂ),
      (∑ β ∈ L, monomial β (u β)) ∈ J t → ∀ β ∈ L, u β = 0 := by
    intro t u hu β hβ
    by_cases ht : t = 0
    · subst ht
      simp only [J, ↓reduceIte] at hu
      exact (hasMonomBasis_monomIdeal hL).indep u hu β hβ
    · simp only [J, ht, ↓reduceIte, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sum, scaleAlg_monomial] at hu
      have := hBI.indep (fun γ => t ^ wtNat d γ * u γ) hu β hβ
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ ht)
  let cExt : Exp n → Exp n → ℂ := fun α β =>
    if α = β then 1 else if α ∈ L then 0 else c α β
  have hJ_decomp : ∀ (t : ℂ) (f : Poly n),
      f - ∑ β ∈ L, monomial β
        (∑ α ∈ f.support, coeff α f * (cExt α β * t ^ (wtNat d α - wtNat d β))) ∈ J t := by
    intro t f
    have heq : f - ∑ β ∈ L, monomial β
          (∑ α ∈ f.support, coeff α f * (cExt α β * t ^ (wtNat d α - wtNat d β))) =
        ∑ α ∈ f.support \ L, coeff α f •
          (monomial α 1 - ∑ β ∈ L, monomial β (c α β * t ^ (wtNat d α - wtNat d β))) := by
      have hterm : ∀ α : Exp n,
          monomial α (1 : ℂ) -
            ∑ β ∈ L, monomial β (cExt α β * t ^ (wtNat d α - wtNat d β)) =
          if α ∈ L then 0
          else monomial α 1 - ∑ β ∈ L, monomial β (c α β * t ^ (wtNat d α - wtNat d β)) := by
        intro α
        by_cases hα : α ∈ L
        · simp only [hα, ↓reduceIte]
          have : ∑ β ∈ L, monomial β (cExt α β * t ^ (wtNat d α - wtNat d β)) =
              monomial α 1 := by
            rw [Finset.sum_eq_single α]
            · simp [cExt]
            · intro β _ hne; simp [cExt, hne.symm, hα]
            · intro habs; exact absurd hα habs
          rw [this, sub_self]
        · simp only [hα, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hne : α ≠ β := fun h => hα (h ▸ hβ)
          simp [cExt, hne, hα]
      have hlhs : f - ∑ β ∈ L, monomial β
            (∑ α ∈ f.support, coeff α f * (cExt α β * t ^ (wtNat d α - wtNat d β))) =
          ∑ α ∈ f.support, coeff α f •
            (monomial α 1 - ∑ β ∈ L, monomial β (cExt α β * t ^ (wtNat d α - wtNat d β))) := by
        have hfsum := f.as_sum
        simp only [smul_sub, Finset.sum_sub_distrib, smul_monomial, smul_eq_mul, mul_one,
          Finset.smul_sum]
        rw [← hfsum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => (sum_monomial_eq _ β _).symm
      rw [hlhs, Finset.sdiff_eq_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hterm α]
      split_ifs <;> simp
    rw [heq]
    exact (J t).sum_mem fun α hα => ideal_smul_mem (J t) _ (hJ_nf t α (Finset.mem_sdiff.mp hα).2)
  have hJ_basis : ∀ t, HasMonomBasis (J t) L := fun t =>
    ⟨fun f => ⟨_, hJ_decomp t f⟩, hJ_indep t⟩
  have hJ_rep : ∀ t, HasQuotientRep n ζ ρ (J t) := fun t =>
    hasQuotientRep_of_wtCount_eq hn hζ hinv (hJ_inv t) hBI (hJ_basis t) (fun _ => rfl) hrep
  let γ : ℂ → EquivHilb n ζ ρ := fun t => ⟨J t, hJ_inv t, hJ_rep t⟩
  let eL : Fin d ≃ L := (Fintype.equivOfCardEq (by simp [hLcard]))
  let b : Fin d → BoundedMonom n (d + 1) := fun j =>
    ofExp (eL j).1 (by
      have := (expDeg_lt_card hL (eL j).2).trans_eq hLcard; omega)
  let P : BoundedMonom n (d + 1) → Fin d → Polynomial ℂ := fun α j =>
    Polynomial.monomial (wtNat d (toExp α) - wtNat d (eL j).1) (cExt (toExp α) (eL j).1)
  have hjoin : Joined (γ 0) (γ 1) := by
    refine joined_of_polyFamily γ b P ?_ ?_
    · intro t l j
      simp only [P, b, toExp_ofExp, Polynomial.eval_monomial]
      by_cases hlj : l = j
      · subst hlj; simp [cExt]
      · have hne : (eL l).1 ≠ (eL j).1 := fun h => hlj (eL.injective (Subtype.ext h))
        simp [cExt, hne, (eL l).2, hlj]
    · intro t v
      change boundedPolyEval n (d + 1) v ∈ J t ↔ _
      set f := boundedPolyEval n (d + 1) v
      have hsub := hJ_decomp t f
      have hmem_iff : f ∈ J t ↔ ∀ β ∈ L,
          ∑ α ∈ f.support, coeff α f * (cExt α β * t ^ (wtNat d α - wtNat d β)) = 0 := by
        constructor
        · intro hf
          have hsum : ∑ β ∈ L, monomial β
              (∑ α ∈ f.support, coeff α f * (cExt α β * t ^ (wtNat d α - wtNat d β))) ∈ J t := by
            simpa using (J t).sub_mem hf hsub
          exact hJ_indep t _ hsum
        · intro h0
          have hsum : ∑ β ∈ L, monomial β
              (∑ α ∈ f.support, coeff α f * (cExt α β * t ^ (wtNat d α - wtNat d β))) =
              (0 : Poly n) :=
            Finset.sum_eq_zero fun β hβ => by simp [h0 β hβ]
          rw [hsum, sub_zero] at hsub
          exact hsub
      have hsum_eq : ∀ j : Fin d,
          (∑ α ∈ f.support, coeff α f *
              (cExt α (eL j).1 * t ^ (wtNat d α - wtNat d (eL j).1))) =
            ∑ α : BoundedMonom n (d + 1), v α * (P α j).eval t := by
        intro j
        have hsupp : f.support ⊆ Finset.univ.image (@toExp n (d + 1)) := by
          intro α hα
          have hne := mem_support_iff.mp hα
          simp only [f, boundedPolyEval_apply, coeff_sum, coeff_monomial] at hne
          obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          split_ifs at hγ with heq
          · exact Finset.mem_image.mpr ⟨γ, Finset.mem_univ _, heq⟩
          · exact absurd rfl hγ
        rw [Finset.sum_subset hsupp (fun α _ hα => by simp [notMem_support_iff.mp hα]),
          Finset.sum_image fun _ _ _ _ h => toExp_injective h]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp [f, coeff_boundedPolyEval_toExp, P, Polynomial.eval_monomial]
      rw [hmem_iff]
      constructor
      · intro h j; rw [← hsum_eq j]; exact h (eL j).1 (eL j).2
      · intro h β hβ
        let j := eL.symm ⟨β, hβ⟩
        have hj : (eL j).1 = β := congrArg Subtype.val (eL.apply_symm_apply ⟨β, hβ⟩)
        rw [← hj, hsum_eq j]; exact h j
  have hJ0 : J 0 = monomIdeal L hL := by simp [J]
  have hJ1 : J 1 = I := by ext f; simp [J, scaleAlg_one]
  have hγ0 : γ 0 = ⟨monomIdeal L hL, ⟨isAnInvariant_monomIdeal hn hζ hL, hJ0 ▸ hJ_rep 0⟩⟩ :=
    Subtype.ext hJ0
  have hγ1 : γ 1 = ⟨I, ⟨hinv, hrep⟩⟩ := Subtype.ext hJ1
  rw [hγ0, hγ1] at hjoin
  exact ⟨L, hL, ⟨isAnInvariant_monomIdeal hn hζ hL, hJ0 ▸ hJ_rep 0⟩, hjoin⟩

/-! ### Section 4: Translated-upper-set `𝔸¹_ℂ`-swap between monomial ideals -/

def swapIdeal {n : ℕ} (B₀ Ttop : Finset (Exp n)) (p₁ p₂ : Exp n)
    (hB₀ : IsOrderIdeal B₀)
    (hL₁ : IsOrderIdeal (B₀ ∪ Ttop.image (p₁ + ·)))
    (hL₂ : IsOrderIdeal (B₀ ∪ Ttop.image (p₂ + ·)))
    (_hd₁ : Disjoint B₀ (Ttop.image (p₁ + ·)))
    (_hd₂ : Disjoint B₀ (Ttop.image (p₂ + ·)))
    (_hd₁₂ : Disjoint (Ttop.image (p₁ + ·)) (Ttop.image (p₂ + ·)))
    (a₁ a₂ : ℂ) : Ideal (Poly n) where
  carrier := {f | (∀ β ∈ B₀, coeff β f = 0) ∧
    (∀ u ∈ Ttop, a₂ * coeff (p₁ + u) f = a₁ * coeff (p₂ + u) f)}
  add_mem' {f g} hf hg :=
    ⟨fun β hβ => by simp [hf.1 β hβ, hg.1 β hβ],
     fun u hu => by simp [mul_add, hf.2 u hu, hg.2 u hu]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  smul_mem' p {f} hf := by
    rw [smul_eq_mul]
    refine ⟨fun β hβ => ?_, fun u hu => ?_⟩
    · rw [p.as_sum, Finset.sum_mul, coeff_sum]
      refine Finset.sum_eq_zero fun γ _ => ?_
      rw [f.as_sum, Finset.mul_sum, coeff_sum]
      refine Finset.sum_eq_zero fun δ _ => ?_
      rw [monomial_mul, coeff_monomial]
      split_ifs with hx
      · have hle : δ ≤ β := fun i => by have := DFunLike.congr_fun hx i; simp at this; omega
        simp [hf.1 δ (hB₀ hβ hle)]
      · rfl
    · have hrewrite : ∀ q : Exp n,
          coeff (q + u) (p * f) =
            ∑ γ ∈ p.support, coeff γ p * (if γ ≤ q + u then coeff (q + u - γ) f else 0) := by
        intro q
        conv_lhs => rw [p.as_sum]
        rw [Finset.sum_mul, coeff_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        have hmon : monomial γ (coeff γ p) = C (coeff γ p) * monomial γ 1 := by
          rw [C_mul_monomial, mul_one]
        rw [hmon, mul_assoc, coeff_C_mul]
        congr 1
        by_cases hle : γ ≤ q + u
        · rw [if_pos hle]
          conv_lhs => rw [show q + u = γ + (q + u - γ) from (add_tsub_cancel_of_le hle).symm]
          rw [coeff_monomial_mul, one_mul]
        · rw [if_neg hle, f.as_sum, Finset.mul_sum, coeff_sum]
          refine Finset.sum_eq_zero fun δ _ => ?_
          rw [monomial_mul, coeff_monomial, if_neg]
          intro heq
          exact hle fun i => by have : γ i + δ i = (q + u) i := DFunLike.congr_fun heq i; omega
      rw [hrewrite p₁, hrewrite p₂, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, mul_comm a₂ (coeff γ p), mul_assoc, ← mul_assoc a₁, mul_comm a₁ (coeff γ p), mul_assoc]
      congr 1
      by_cases hγu : ∃ u' ∈ Ttop, u = γ + u'
      · rcases hγu with ⟨u', hu', rfl⟩
        have hle1 : γ ≤ p₁ + (γ + u') := fun i => by simp; omega
        have hle2 : γ ≤ p₂ + (γ + u') := fun i => by simp; omega
        have hs1 : p₁ + (γ + u') - γ = p₁ + u' := by ext i; simp; omega
        have hs2 : p₂ + (γ + u') - γ = p₂ + u' := by ext i; simp; omega
        simp [hle1, hle2, hs1, hs2, hf.2 u' hu']
      · have hzero1 : (if γ ≤ p₁ + u then coeff (p₁ + u - γ) f else 0) = 0 := by
          split_ifs with hle
          · have hmem : p₁ + u - γ ∈ B₀ ∪ Ttop.image (p₁ + ·) :=
              hL₁ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
                (fun i => by simp)
            rcases Finset.mem_union.mp hmem with hB | hS
            · exact hf.1 _ hB
            · rcases Finset.mem_image.mp hS with ⟨u', hu', heq⟩
              exfalso; apply hγu
              refine ⟨u', hu', ?_⟩
              ext i
              have h1 := DFunLike.congr_fun heq i
              have h2 := hle i
              simp at h1 h2 ⊢; omega
          · rfl
        have hzero2 : (if γ ≤ p₂ + u then coeff (p₂ + u - γ) f else 0) = 0 := by
          split_ifs with hle
          · have hmem : p₂ + u - γ ∈ B₀ ∪ Ttop.image (p₂ + ·) :=
              hL₂ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
                (fun i => by simp)
            rcases Finset.mem_union.mp hmem with hB | hS
            · exact hf.1 _ hB
            · rcases Finset.mem_image.mp hS with ⟨u', hu', heq⟩
              exfalso; apply hγu
              refine ⟨u', hu', ?_⟩
              ext i
              have h1 := DFunLike.congr_fun heq i
              have h2 := hle i
              simp at h1 h2 ⊢; omega
          · rfl
        simp [hzero1, hzero2]

lemma joined_swap_half {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    (B₀ Ttop : Finset (Exp n)) (p₁ p₂ : Exp n)
    (hwt : monomWt hn p₁ = monomWt hn p₂)
    (hB₀ : IsOrderIdeal B₀)
    (hL₁ : IsOrderIdeal (B₀ ∪ Ttop.image (p₁ + ·)))
    (hL₂ : IsOrderIdeal (B₀ ∪ Ttop.image (p₂ + ·)))
    (hd₁ : Disjoint B₀ (Ttop.image (p₁ + ·)))
    (hd₂ : Disjoint B₀ (Ttop.image (p₂ + ·)))
    (hd₁₂ : Disjoint (Ttop.image (p₁ + ·)) (Ttop.image (p₂ + ·)))
    (hrep₂ : HasQuotientRep n ζ ρ (monomIdeal (B₀ ∪ Ttop.image (p₂ + ·)) hL₂)) :
    ∃ (hm₂ : IsAnInvariantIdeal n ζ (monomIdeal (B₀ ∪ Ttop.image (p₂ + ·)) hL₂) ∧
        HasQuotientRep n ζ ρ (monomIdeal (B₀ ∪ Ttop.image (p₂ + ·)) hL₂))
      (hm11 : IsAnInvariantIdeal n ζ (swapIdeal B₀ Ttop p₁ p₂ hB₀ hL₁ hL₂ hd₁ hd₂ hd₁₂ 1 1) ∧
        HasQuotientRep n ζ ρ (swapIdeal B₀ Ttop p₁ p₂ hB₀ hL₁ hL₂ hd₁ hd₂ hd₁₂ 1 1)),
      Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal (B₀ ∪ Ttop.image (p₂ + ·)) hL₂, hm₂⟩
        ⟨swapIdeal B₀ Ttop p₁ p₂ hB₀ hL₁ hL₂ hd₁ hd₂ hd₁₂ 1 1, hm11⟩ := by
  let S₁ := Ttop.image (p₁ + ·)
  let S₂ := Ttop.image (p₂ + ·)
  let L₁ := B₀ ∪ S₁
  let L₂ := B₀ ∪ S₂
  let J : ℂ → Ideal (Poly n) := fun t => swapIdeal B₀ Ttop p₁ p₂ hB₀ hL₁ hL₂ hd₁ hd₂ hd₁₂ 1 t
  have hwt_add : ∀ u : Exp n, monomWt hn (p₁ + u) = monomWt hn (p₂ + u) := by
    intro u
    simp only [monomWt, Finsupp.add_apply, Nat.cast_add]
    have := hwt; unfold monomWt at this
    linear_combination this
  have hJ_inv : ∀ t, IsAnInvariantIdeal n ζ (J t) := by
    intro t g f hf
    have hcoeff : ∀ α : Exp n, coeff α (anPolyAction n ζ g f) =
        ζ ^ (g * monomWt hn α).val * coeff α f := by
      intro α
      rw [f.as_sum, map_sum, coeff_sum]
      rw [Finset.sum_eq_single α]
      · simp [anPolyAction_monomial hn hζ, coeff_monomial]
      · intro β _ hne; simp [anPolyAction_monomial hn hζ, coeff_monomial, hne]
      · intro habs; simp [notMem_support_iff.mp habs]
    refine ⟨fun β hβ => by rw [hcoeff, hf.1 β hβ, mul_zero], fun u hu => ?_⟩
    rw [hcoeff, hcoeff, hwt_add u]
    have := hf.2 u hu
    linear_combination ζ ^ (g * monomWt hn (p₂ + u)).val * this
  have hJ_basis : ∀ t, HasMonomBasis (J t) L₂ := by
    intro t
    refine ⟨fun f => ?_, fun w hw β hβ => ?_⟩
    · let w : Exp n → ℂ := fun β =>
        if β ∈ B₀ then coeff β f
        else if h : ∃ u ∈ Ttop, p₂ + u = β then
          coeff β f - t * coeff (p₁ + Classical.choose h) f
        else 0
      refine ⟨w, fun β hβ => ?_, fun u hu => ?_⟩
      · have hmem : β ∈ L₂ := Finset.mem_union_left _ hβ
        simp [coeff_sum, coeff_monomial, hmem, w, hβ]
      · have h2mem : p₂ + u ∈ L₂ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
        have h2notB : p₂ + u ∉ B₀ := Finset.disjoint_right.mp hd₂ (Finset.mem_image_of_mem _ hu)
        have h1mem : p₁ + u ∈ S₁ := Finset.mem_image_of_mem _ hu
        have h1notL2 : p₁ + u ∉ L₂ := by
          intro hm
          rcases Finset.mem_union.mp hm with hB | hS
          · exact Finset.disjoint_left.mp hd₁ hB h1mem
          · exact Finset.disjoint_left.mp hd₁₂ h1mem hS
        have hex : ∃ u' ∈ Ttop, p₂ + u' = p₂ + u := ⟨u, hu, rfl⟩
        have hch : Classical.choose hex = u :=
          add_left_cancel (Classical.choose_spec hex).2
        have hw2 : w (p₂ + u) = coeff (p₂ + u) f - t * coeff (p₁ + u) f := by
          dsimp only [w]
          rw [if_neg h2notB, dif_pos hex, hch]
        simp [coeff_sum, coeff_monomial, h1notL2, h2mem, hw2]
    · rcases Finset.mem_union.mp hβ with hB | hS
      · have := hw.1 β hB
        simpa [coeff_sum, coeff_monomial, hβ] using this
      · rcases Finset.mem_image.mp hS with ⟨u, hu, rfl⟩
        have h1notL2 : p₁ + u ∉ L₂ := by
          intro hm
          rcases Finset.mem_union.mp hm with hB | hS'
          · exact Finset.disjoint_left.mp hd₁ hB (Finset.mem_image_of_mem _ hu)
          · exact Finset.disjoint_left.mp hd₁₂ (Finset.mem_image_of_mem _ hu) hS'
        have := hw.2 u hu
        simpa [coeff_sum, coeff_monomial, h1notL2, hβ] using this.symm
  have hJ_rep : ∀ t, HasQuotientRep n ζ ρ (J t) := fun t =>
    hasQuotientRep_of_wtCount_eq hn hζ (isAnInvariant_monomIdeal hn hζ hL₂) (hJ_inv t)
      (hasMonomBasis_monomIdeal hL₂) (hJ_basis t) (fun _ => rfl) hrep₂
  set d := Module.finrank ℂ V
  have hL₂card : L₂.card = d := by
    rcases hrep₂ with ⟨e, _⟩
    exact (hasMonomBasis_monomIdeal hL₂).card_eq_finrank.trans e.finrank_eq
  have hL₁card : L₁.card = d := by
    rw [← hL₂card]
    simp only [L₁, L₂, Finset.card_union_of_disjoint hd₁, Finset.card_union_of_disjoint hd₂,
      S₁, S₂, Finset.card_image_of_injective _ (add_right_injective p₁),
      Finset.card_image_of_injective _ (add_right_injective p₂)]
  let γ : ℂ → EquivHilb n ζ ρ := fun t => ⟨J t, hJ_inv t, hJ_rep t⟩
  let eL : Fin d ≃ L₂ := Fintype.equivOfCardEq (by simp [hL₂card])
  let b : Fin d → BoundedMonom n (d + 1) := fun j =>
    ofExp (eL j).1 (by have := (expDeg_lt_card hL₂ (eL j).2).trans_eq hL₂card; omega)
  let P : BoundedMonom n (d + 1) → Fin d → Polynomial ℂ := fun α j =>
    if toExp α = (eL j).1 then 1
    else if h : ∃ u ∈ Ttop, p₂ + u = (eL j).1 ∧ p₁ + u = toExp α then -Polynomial.X
    else 0
  have hnot_p1 : ∀ β ∈ L₂, ∀ u ∈ Ttop, p₁ + u ≠ β := by
    intro β hβ u hu heq
    subst heq
    rcases Finset.mem_union.mp hβ with hB | hS
    · exact Finset.disjoint_left.mp hd₁ hB (Finset.mem_image_of_mem _ hu)
    · exact Finset.disjoint_left.mp hd₁₂ (Finset.mem_image_of_mem _ hu) hS
  have hjoin : Joined (γ 0) (γ 1) := by
    refine joined_of_polyFamily γ b P ?_ ?_
    · intro t l j
      simp only [P, b, toExp_ofExp]
      by_cases hlj : l = j
      · subst hlj; simp
      · have hne : (eL l).1 ≠ (eL j).1 := fun h => hlj (eL.injective (Subtype.ext h))
        have hno : ¬ ∃ u ∈ Ttop, p₂ + u = (eL j).1 ∧ p₁ + u = (eL l).1 := by
          rintro ⟨u, hu, _, h1⟩
          exact hnot_p1 (eL l).1 (eL l).2 u hu h1
        simp [hne, hno, hlj]
    · intro t v
      change boundedPolyEval n (d + 1) v ∈ J t ↔ _
      set f := boundedPolyEval n (d + 1) v
      have hsum_B : ∀ (j : Fin d), (eL j).1 ∈ B₀ →
          ∑ α, v α * (P α j).eval t = coeff (eL j).1 f := by
        intro j hjB
        have hdeg : expDeg (eL j).1 ≤ d + 1 := by
          have := (expDeg_lt_card hL₂ (eL j).2).trans_eq hL₂card; omega
        rw [Finset.sum_eq_single (ofExp (eL j).1 hdeg)]
        · simp only [P, toExp_ofExp, ↓reduceIte, Polynomial.eval_one, mul_one, f]
          exact (coeff_boundedPolyEval_ofExp v (eL j).1 hdeg).symm
        · intro α _ hne
          have hne' : toExp α ≠ (eL j).1 := fun h => hne (toExp_injective (by simpa using h))
          have hno : ¬ ∃ u ∈ Ttop, p₂ + u = (eL j).1 ∧ p₁ + u = toExp α := by
            rintro ⟨u, hu, h2, _⟩
            exact Finset.disjoint_left.mp hd₂ hjB (h2 ▸ Finset.mem_image_of_mem _ hu)
          simp [P, hne', hno]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      have hsum_S : ∀ (j : Fin d) (u : Exp n), u ∈ Ttop → p₂ + u = (eL j).1 →
          ∑ α, v α * (P α j).eval t = coeff (p₂ + u) f - t * coeff (p₁ + u) f := by
        intro j u hu h2
        have hdeg2 : expDeg (p₂ + u) ≤ d + 1 := by
          have := (expDeg_lt_card hL₂ (h2 ▸ (eL j).2)).trans_eq hL₂card; omega
        have hdeg1 : expDeg (p₁ + u) ≤ d + 1 := by
          have h1 : p₁ + u ∈ L₁ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
          have := (expDeg_lt_card hL₁ h1).trans_eq hL₁card; omega
        let α₂ := ofExp (p₂ + u) hdeg2
        let α₁ := ofExp (p₁ + u) hdeg1
        have hne12 : α₂ ≠ α₁ := fun h =>
          hnot_p1 (eL j).1 (eL j).2 u hu (by
            have := congrArg toExp h; simpa [α₁, α₂, h2] using this.symm)
        have hpair : ∑ α, v α * (P α j).eval t =
            v α₂ * (P α₂ j).eval t + v α₁ * (P α₁ j).eval t := by
          rw [← Finset.sum_pair (f := fun α => v α * (P α j).eval t) hne12]
          refine (Finset.sum_subset (Finset.subset_univ _) fun α _ hα => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
          have hne2 : toExp α ≠ (eL j).1 := fun h =>
            hα.1 (toExp_injective (by simpa [α₂, h2] using h))
          have hno : ¬ ∃ u' ∈ Ttop, p₂ + u' = (eL j).1 ∧ p₁ + u' = toExp α := by
            rintro ⟨u', _, h2', h1'⟩
            have hu' : u' = u := add_left_cancel (h2'.trans h2.symm)
            subst hu'
            exact hα.2 (toExp_injective (by simpa [α₁] using h1'.symm))
          simp [P, hne2, hno]
        rw [hpair]
        have hP2 : (P α₂ j).eval t = 1 := by simp [P, α₂, h2]
        have hP1 : (P α₁ j).eval t = -t := by
          have hne' : p₁ + u ≠ (eL j).1 := hnot_p1 (eL j).1 (eL j).2 u hu
          have hex : ∃ u' ∈ Ttop, p₂ + u' = (eL j).1 ∧ p₁ + u' = p₁ + u := ⟨u, hu, h2, rfl⟩
          simp [P, α₁, hne', hu, h2]
        rw [hP2, hP1]
        simp only [f]
        rw [coeff_boundedPolyEval_ofExp v (p₂ + u) hdeg2,
          coeff_boundedPolyEval_ofExp v (p₁ + u) hdeg1]
        change v α₂ * 1 + v α₁ * (-t) = v α₂ - t * v α₁
        ring
      constructor
      · rintro ⟨hfB, hfT⟩ j
        rcases Finset.mem_union.mp (eL j).2 with hjB | hjS
        · rw [hsum_B j hjB, hfB _ hjB]
        · rcases Finset.mem_image.mp hjS with ⟨u, hu, h2⟩
          rw [hsum_S j u hu h2]
          have := hfT u hu; linear_combination -this
      · intro hall
        refine ⟨fun β hβ => ?_, fun u hu => ?_⟩
        · let j := eL.symm ⟨β, Finset.mem_union_left _ hβ⟩
          have hj : (eL j).1 = β := congrArg Subtype.val (eL.apply_symm_apply _)
          have := hall j
          rwa [hsum_B j (hj ▸ hβ), hj] at this
        · let j := eL.symm ⟨p₂ + u, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
          have hj : p₂ + u = (eL j).1 := (congrArg Subtype.val (eL.apply_symm_apply ⟨p₂ + u, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩)).symm
          have := hall j
          rw [hsum_S j u hu hj] at this
          linear_combination -this
  have hJ0 : J 0 = monomIdeal L₂ hL₂ := by
    ext f
    change ((∀ β ∈ B₀, coeff β f = 0) ∧ (∀ u ∈ Ttop, (0 : ℂ) * coeff (p₁ + u) f = (1 : ℂ) * coeff (p₂ + u) f)) ↔ ∀ β ∈ L₂, coeff β f = 0
    simp only [zero_mul, one_mul, L₂, Finset.mem_union, S₂, Finset.mem_image]
    constructor
    · rintro ⟨hB, hT⟩ β (hβ | ⟨u, hu, rfl⟩)
      · exact hB β hβ
      · exact (hT u hu).symm
    · intro h
      exact ⟨fun β hβ => h β (Or.inl hβ), fun u hu => (h _ (Or.inr ⟨u, hu, rfl⟩)).symm⟩
  refine ⟨⟨isAnInvariant_monomIdeal hn hζ hL₂, hrep₂⟩, ⟨hJ_inv 1, hJ_rep 1⟩, ?_⟩
  have h0eq : γ 0 = (⟨monomIdeal L₂ hL₂, ⟨isAnInvariant_monomIdeal hn hζ hL₂, hrep₂⟩⟩ : EquivHilb n ζ ρ) :=
    Subtype.ext hJ0
  rwa [h0eq] at hjoin

lemma wtCount_swap_eq {n : ℕ} (hn : 3 ≤ n) (B₀ Ttop : Finset (Exp n)) (p₁ p₂ : Exp n)
    (hwt : monomWt hn p₁ = monomWt hn p₂)
    (hd₁ : Disjoint B₀ (Ttop.image (p₁ + ·)))
    (hd₂ : Disjoint B₀ (Ttop.image (p₂ + ·)))
    (k : ZMod (n + 1)) :
    wtCount hn (B₀ ∪ Ttop.image (p₁ + ·)) k = wtCount hn (B₀ ∪ Ttop.image (p₂ + ·)) k := by
  simp only [wtCount, Finset.filter_union]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd₁),
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd₂)]
  congr 1
  have hcard : ∀ p : Exp n,
      ((Ttop.image (p + ·)).filter (fun α => monomWt hn α = k)).card =
        (Ttop.filter (fun u => monomWt hn p + monomWt hn u = k)).card := by
    intro p
    have : (Ttop.image (p + ·)).filter (fun α => monomWt hn α = k) =
        (Ttop.filter (fun u => monomWt hn p + monomWt hn u = k)).image (p + ·) := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hk⟩
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        rw [← hk]; simp [monomWt, add_sub_add_comm]
      · rintro ⟨u, ⟨hu, hk⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        rw [← hk]; simp [monomWt, add_sub_add_comm]
    rw [this, Finset.card_image_of_injective _ (add_right_injective p)]
  rw [hcard p₁, hcard p₂, hwt]

lemma joined_monomIdeal_swap {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    (B₀ Ttop : Finset (Exp n)) (p₁ p₂ : Exp n)
    (hwt : monomWt hn p₁ = monomWt hn p₂)
    (hB₀ : IsOrderIdeal B₀)
    (hL₁ : IsOrderIdeal (B₀ ∪ Ttop.image (p₁ + ·)))
    (hL₂ : IsOrderIdeal (B₀ ∪ Ttop.image (p₂ + ·)))
    (hd₁ : Disjoint B₀ (Ttop.image (p₁ + ·)))
    (hd₂ : Disjoint B₀ (Ttop.image (p₂ + ·)))
    (hd₁₂ : Disjoint (Ttop.image (p₁ + ·)) (Ttop.image (p₂ + ·)))
    (hm₁ : IsAnInvariantIdeal n ζ (monomIdeal (B₀ ∪ Ttop.image (p₁ + ·)) hL₁) ∧
      HasQuotientRep n ζ ρ (monomIdeal (B₀ ∪ Ttop.image (p₁ + ·)) hL₁)) :
    ∃ hm₂ : IsAnInvariantIdeal n ζ (monomIdeal (B₀ ∪ Ttop.image (p₂ + ·)) hL₂) ∧
        HasQuotientRep n ζ ρ (monomIdeal (B₀ ∪ Ttop.image (p₂ + ·)) hL₂),
      Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal (B₀ ∪ Ttop.image (p₁ + ·)) hL₁, hm₁⟩
        ⟨monomIdeal (B₀ ∪ Ttop.image (p₂ + ·)) hL₂, hm₂⟩ := by
  have hrep₂ : HasQuotientRep n ζ ρ (monomIdeal (B₀ ∪ Ttop.image (p₂ + ·)) hL₂) :=
    hasQuotientRep_of_wtCount_eq hn hζ hm₁.1 (isAnInvariant_monomIdeal hn hζ hL₂)
      (hasMonomBasis_monomIdeal hL₁) (hasMonomBasis_monomIdeal hL₂)
      (wtCount_swap_eq hn B₀ Ttop p₁ p₂ hwt hd₁ hd₂) hm₁.2
  obtain ⟨hm₂, hm11, hj₂⟩ :=
    joined_swap_half hn hζ B₀ Ttop p₁ p₂ hwt hB₀ hL₁ hL₂ hd₁ hd₂ hd₁₂ hrep₂
  obtain ⟨hm₁', hm11', hj₁⟩ :=
    joined_swap_half hn hζ B₀ Ttop p₂ p₁ hwt.symm hB₀ hL₂ hL₁ hd₂ hd₁ hd₁₂.symm hm₁.2
  have heq11 : (⟨swapIdeal B₀ Ttop p₂ p₁ hB₀ hL₂ hL₁ hd₂ hd₁ hd₁₂.symm 1 1, hm11'⟩ :
      EquivHilb n ζ ρ) =
      ⟨swapIdeal B₀ Ttop p₁ p₂ hB₀ hL₁ hL₂ hd₁ hd₂ hd₁₂ 1 1, hm11⟩ := by
    apply Subtype.ext
    ext f
    simp [swapIdeal, eq_comm]
  rw [heq11] at hj₁
  exact ⟨hm₂, hj₁.trans hj₂.symm⟩

/-! ### Section 5: 4-step canonical reduction of order ideals -/

noncomputable def basisExp {n : ℕ} (i : Fin n) : Exp n := Finsupp.single i 1

def nonX2Deg {n : ℕ} (hn : 3 ≤ n) (x : Exp n) : ℕ :=
  ∑ i : Fin n, if i = ⟨2, by omega⟩ then 0 else x i

def nonX2Pot {n : ℕ} (hn : 3 ≤ n) (L : Finset (Exp n)) : ℕ :=
  ∑ x ∈ L, nonX2Deg hn x

lemma crush_u0 {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    (u₀ : Exp n) (hu₀_ne : u₀ ≠ 0) (hu₀_2 : u₀ ⟨2, by omega⟩ = 0)
    (hu₀_wt : monomWt hn u₀ = 0)
    (Q : Exp n → Prop)
    (hQ : ∀ ⦃x y : Exp n⦄, (∀ i : Fin n, i ≠ ⟨2, by omega⟩ → y i ≤ x i) → Q x → Q y)
    (L : Finset (Exp n)) (hL : IsOrderIdeal L) (hQ_L : ∀ x ∈ L, Q x)
    (hm : IsAnInvariantIdeal n ζ (monomIdeal L hL) ∧ HasQuotientRep n ζ ρ (monomIdeal L hL)) :
    ∃ (L' : Finset (Exp n)) (hL' : IsOrderIdeal L')
      (hm' : IsAnInvariantIdeal n ζ (monomIdeal L' hL') ∧
        HasQuotientRep n ζ ρ (monomIdeal L' hL')),
      (∀ x ∈ L', Q x) ∧ (∀ x ∈ L', ¬ u₀ ≤ x) ∧
      Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal L hL, hm⟩ ⟨monomIdeal L' hL', hm'⟩ := by
  let i₂ : Fin n := ⟨2, by omega⟩
  let e₂ : Exp n := basisExp i₂
  have hu₀_pos : ∃ istar : Fin n, istar ≠ i₂ ∧ 0 < u₀ istar := by
    have : ∃ i, u₀ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hu₀_ne (Finsupp.ext hall)
    rcases this with ⟨i, hi⟩
    exact ⟨i, fun h => hi (h ▸ hu₀_2), Nat.pos_of_ne_zero hi⟩
  rcases hu₀_pos with ⟨istar, histarne, histarpos⟩
  have hu₀_deg : 0 < nonX2Deg hn u₀ := by
    unfold nonX2Deg
    refine lt_of_lt_of_le (by simp [show istar ≠ ⟨2, by omega⟩ from histarne, histarpos])
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ istar))
  suffices ∀ M (L : Finset (Exp n)) (hL : IsOrderIdeal L),
      nonX2Pot hn L ≤ M → (∀ x ∈ L, Q x) →
      ∀ (hm : IsAnInvariantIdeal n ζ (monomIdeal L hL) ∧ HasQuotientRep n ζ ρ (monomIdeal L hL)),
        ∃ (L' : Finset (Exp n)) (hL' : IsOrderIdeal L')
          (hm' : IsAnInvariantIdeal n ζ (monomIdeal L' hL') ∧
            HasQuotientRep n ζ ρ (monomIdeal L' hL')),
          (∀ x ∈ L', Q x) ∧ (∀ x ∈ L', ¬ u₀ ≤ x) ∧
          Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal L hL, hm⟩ ⟨monomIdeal L' hL', hm'⟩ from
    this (nonX2Pot hn L) L hL le_rfl hQ_L hm
  intro M
  induction M with
  | zero =>
    intro L hL hM hQL hm
    refine ⟨L, hL, hm, hQL, fun x hx hle => ?_, Joined.refl _⟩
    have hx0 : nonX2Deg hn x = 0 := by
      have h1 := Finset.single_le_sum (f := nonX2Deg hn) (fun _ _ => Nat.zero_le _) hx
      change nonX2Deg hn x ≤ nonX2Pot hn L at h1
      omega
    have hle_deg : nonX2Deg hn u₀ ≤ nonX2Deg hn x := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> [exact le_rfl; exact hle i]
    omega
  | succ M ih =>
    intro L hL hM hQL hm
    by_cases hex : ∃ x ∈ L, u₀ ≤ x
    · let Kvals : Finset ℕ :=
        (Finset.range (L.card + 1)).filter fun k => ∃ x ∈ L, k • u₀ ≤ x
      have h1mem : 1 ∈ Kvals := by
        rcases hex with ⟨x, hx, hle⟩
        have hpos : 0 < L.card := Finset.card_pos.mpr ⟨x, hx⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨x, hx, by simpa using hle⟩⟩
      let k : ℕ := Kvals.max' ⟨1, h1mem⟩
      have hk1 : 1 ≤ k := Finset.le_max' Kvals 1 h1mem
      have hk_ex : ∃ x ∈ L, k • u₀ ≤ x := (Finset.mem_filter.mp (Finset.max'_mem Kvals _)).2
      have hk_max : ∀ x ∈ L, ¬ (k + 1) • u₀ ≤ x := by
        intro x hx hle
        have hbound : k + 1 < L.card + 1 := by
          have h1 : (k + 1) * u₀ istar ≤ x istar := by simpa using hle istar
          have h2 : k + 1 ≤ (k + 1) * u₀ istar := Nat.le_mul_of_pos_right _ histarpos
          have h3 : x istar < L.card := (single_le_expDeg x istar).trans_lt (expDeg_lt_card hL hx)
          omega
        have hmem : k + 1 ∈ Kvals :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbound, ⟨x, hx, hle⟩⟩
        have := Finset.le_max' Kvals (k + 1) hmem
        omega
      let Kset : Finset (Exp n) := L.filter fun x => k • u₀ ≤ x
      have hKne : Kset.Nonempty := by
        rcases hk_ex with ⟨x, hx, hle⟩; exact ⟨x, Finset.mem_filter.mpr ⟨hx, hle⟩⟩
      let c : ℕ := (Kset.image fun x => x i₂).max' (hKne.image _)
      obtain ⟨xstar, hxstarK, hxstarc⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (Kset.image fun x => x i₂) (hKne.image _))
      have hc_max : ∀ x ∈ Kset, x i₂ ≤ c := fun x hx =>
        Finset.le_max' _ _ (Finset.mem_image_of_mem (fun y : Exp n => y i₂) hx)
      let p₁ : Exp n := k • u₀ + c • e₂
      have hp₁_mem : p₁ ∈ L := by
        rw [Finset.mem_filter] at hxstarK
        refine hL hxstarK.1 fun i => ?_
        by_cases hi : i = i₂
        · rw [hi]; have hu2 : u₀ i₂ = 0 := hu₀_2; simp [p₁, e₂, basisExp, hu2, hxstarc, c]
        · simp [p₁, e₂, basisExp, (Ne.symm hi)]
          exact hxstarK.2 i
      let T : Finset (Exp n) := (L.filter (p₁ ≤ ·)).image (· - p₁)
      have hmemT : ∀ t, t ∈ T ↔ p₁ + t ∈ L := by
        intro t
        simp only [T, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hx, hle⟩, rfl⟩
          rwa [add_tsub_cancel_of_le hle]
        · intro ht
          exact ⟨p₁ + t, ⟨ht, le_self_add⟩, add_tsub_cancel_left p₁ t⟩
      have hTne : T.Nonempty := ⟨0, (hmemT 0).mpr (by simpa using hp₁_mem)⟩
      have hT_ord : IsOrderIdeal T := by
        intro t s ht hle
        rw [hmemT] at ht ⊢
        exact hL ht (add_le_add_right hle p₁)
      have hT_2 : ∀ t ∈ T, t i₂ = 0 := by
        intro t ht
        rw [hmemT] at ht
        have hK : p₁ + t ∈ Kset := Finset.mem_filter.mpr
          ⟨ht, le_trans le_self_add (le_self_add : p₁ ≤ p₁ + t)⟩
        have := hc_max (p₁ + t) hK
        simp [p₁, e₂, basisExp, i₂, hu₀_2] at this
        exact this
      have hT_nou : ∀ t ∈ T, ¬ u₀ ≤ t := by
        intro t ht hle
        refine hk_max (p₁ + t) ((hmemT t).mp ht) fun i => ?_
        have := hle i
        simp only [p₁, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        calc (k + 1) * u₀ i = k * u₀ i + u₀ i := by ring
          _ ≤ k * u₀ i + (c • e₂) i + t i := by omega
      let Bbase : Finset (Exp n) := L.filter fun x => ¬ p₁ ≤ x
      have hBbase_ord : IsOrderIdeal Bbase := by
        intro x y hx hle
        simp only [Bbase, Finset.mem_filter] at hx ⊢
        exact ⟨hL hx.1 hle, fun hp => hx.2 (hp.trans hle)⟩
      have hex_Ct : ∀ z : Exp n, ∃ cc : ℕ, z + cc • e₂ ∉ Bbase := by
        intro z
        refine ⟨L.card, fun hmem => ?_⟩
        have hxL : z + L.card • e₂ ∈ L := (Finset.mem_filter.mp hmem).1
        have h1 : L.card ≤ (z + L.card • e₂) i₂ := by simp [e₂, basisExp]
        have h2 := (single_le_expDeg _ i₂).trans_lt (expDeg_lt_card hL hxL)
        omega
      let Ct : Exp n → ℕ := fun z => Nat.find (hex_Ct z)
      have hCt_not : ∀ z, z + Ct z • e₂ ∉ Bbase := fun z => Nat.find_spec (hex_Ct z)
      have hCt_mem : ∀ z cc, cc < Ct z → z + cc • e₂ ∈ Bbase := fun z cc hlt =>
        of_not_not (Nat.find_min (hex_Ct z) hlt)
      have hCt_anti : ∀ ⦃z₁ z₂ : Exp n⦄, z₁ ≤ z₂ → Ct z₂ ≤ Ct z₁ := by
        intro z₁ z₂ hle
        by_contra hlt; push Not at hlt
        exact hCt_not z₁ (hBbase_ord (hCt_mem z₂ (Ct z₁) hlt) (add_le_add_left hle _))
      let cmin : ℕ := (T.image Ct).min' (hTne.image Ct)
      have hcmin_le : ∀ t ∈ T, cmin ≤ Ct t := fun t ht =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem Ct ht)
      let Ttop : Finset (Exp n) := T.filter fun t => Ct t = cmin
      have hTtop_ne : Ttop.Nonempty := by
        obtain ⟨t, ht, hct⟩ := Finset.mem_image.mp (Finset.min'_mem (T.image Ct) (hTne.image Ct))
        exact ⟨t, Finset.mem_filter.mpr ⟨ht, hct⟩⟩
      have hTtop_up : ∀ ⦃t t' : Exp n⦄, t ∈ Ttop → t' ∈ T → t ≤ t' → t' ∈ Ttop := by
        intro t t' ht ht' hle
        simp only [Ttop, Finset.mem_filter] at ht ⊢
        refine ⟨ht', le_antisymm ?_ (hcmin_le t' ht')⟩
        exact (hCt_anti hle).trans_eq ht.2
      let p₂ : Exp n := cmin • e₂
      let S₁ : Finset (Exp n) := Ttop.image (p₁ + ·)
      let S₂ : Finset (Exp n) := Ttop.image (p₂ + ·)
      let B₀ : Finset (Exp n) := L \ S₁
      have hS₁_sub : S₁ ⊆ L := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        exact (hmemT t).mp (Finset.mem_filter.mp ht).1
      have hL_eq : B₀ ∪ S₁ = L := Finset.sdiff_union_of_subset hS₁_sub
      have hd₁ : Disjoint B₀ S₁ := Finset.sdiff_disjoint
      have hBbase_sub : Bbase ⊆ B₀ := by
        intro x hx
        simp only [Bbase, Finset.mem_filter] at hx
        refine Finset.mem_sdiff.mpr ⟨hx.1, ?_⟩
        intro hS
        rcases Finset.mem_image.mp hS with ⟨t, _, rfl⟩
        exact hx.2 le_self_add
      have hB₀_ord : IsOrderIdeal B₀ := by
        intro x y hx hle
        simp only [B₀, Finset.mem_sdiff] at hx ⊢
        refine ⟨hL hx.1 hle, ?_⟩
        intro hyS
        rcases Finset.mem_image.mp hyS with ⟨t, ht, rfl⟩
        have hp₁x : p₁ ≤ x := le_self_add.trans hle
        have ht' : x - p₁ ∈ T := (hmemT _).mpr (by rw [add_tsub_cancel_of_le hp₁x]; exact hx.1)
        have htle : t ≤ x - p₁ := fun i => by have := hle i; simp at this ⊢; omega
        have ht'top : x - p₁ ∈ Ttop := hTtop_up ht ht' htle
        exact hx.2 (Finset.mem_image.mpr ⟨x - p₁, ht'top, add_tsub_cancel_of_le hp₁x⟩)
      have hdisj_LS₂ : Disjoint L S₂ := by
        rw [Finset.disjoint_right]
        intro x hx hxL
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        obtain ⟨htT, hct⟩ := Finset.mem_filter.mp ht
        have hnotB : t + Ct t • e₂ ∉ Bbase := hCt_not t
        rw [hct, add_comm] at hnotB
        have hp₁le : p₁ ≤ p₂ + t := by
          by_contra hnp
          exact hnotB (Finset.mem_filter.mpr ⟨hxL, hnp⟩)
        refine hT_nou t htT fun i => ?_
        by_cases hi : i = i₂
        · subst hi; simp [i₂, hu₀_2]
        · have h1 : (p₁ : Exp n) i ≤ (p₂ + t) i := hp₁le i
          have he2i : e₂ i = 0 := Finsupp.single_eq_of_ne' (Ne.symm hi)
          simp only [p₁, p₂, Finsupp.add_apply, Finsupp.smul_apply, he2i, smul_eq_mul,
            mul_zero, add_zero, zero_add] at h1
          exact (Nat.le_mul_of_pos_left (u₀ i) hk1).trans h1
      have hd₂ : Disjoint B₀ S₂ := Disjoint.mono_left sdiff_le hdisj_LS₂
      have hd₁₂ : Disjoint S₁ S₂ := Disjoint.mono_left hS₁_sub hdisj_LS₂
      have hL₂_ord : IsOrderIdeal (B₀ ∪ S₂) := by
        intro x y hx hle
        rcases Finset.mem_union.mp hx with hxB | hxS
        · exact Finset.mem_union_left _ (hB₀_ord hxB hle)
        · rcases Finset.mem_image.mp hxS with ⟨t, ht, rfl⟩
          obtain ⟨htT, hct⟩ := Finset.mem_filter.mp ht
          let s : Exp n := y - y i₂ • e₂
          have hy_eq : y = s + y i₂ • e₂ := by
            ext i
            by_cases hi : i = i₂
            · subst hi; simp [s, e₂, basisExp]
            · simp [s, e₂, basisExp, (Ne.symm hi)]
          have hs_le : s ≤ t := by
            intro i
            by_cases hi : i = i₂
            · subst hi; simp [s, e₂, basisExp]
            · have := hle i
              simp [s, p₂, e₂, basisExp, (Ne.symm hi)] at this ⊢
              exact this
          have hsT : s ∈ T := hT_ord htT hs_le
          have hy2 : y i₂ ≤ cmin := by
            have := hle i₂
            simpa [p₂, e₂, basisExp, hT_2 t htT] using this
          have hcmin_s : cmin ≤ Ct s := hcmin_le s hsT
          by_cases hlt : y i₂ < Ct s
          · exact Finset.mem_union_left _ (hBbase_sub (hy_eq ▸ hCt_mem s (y i₂) hlt))
          · have heq1 : y i₂ = cmin := by omega
            have heq2 : Ct s = cmin := by omega
            refine Finset.mem_union_right _ ?_
            rw [hy_eq, heq1, add_comm]
            exact Finset.mem_image_of_mem (p₂ + ·) (Finset.mem_filter.mpr ⟨hsT, heq2⟩)
      have hwt_p : monomWt hn p₁ = monomWt hn p₂ := by
        have he₂_wt : monomWt hn e₂ = 0 := by simp [monomWt, e₂, basisExp, i₂]
        have hsmul_wt : ∀ (a : ℕ) (z : Exp n), monomWt hn (a • z) = a * monomWt hn z := by
          intro a z; simp [monomWt, mul_sub]
        have hadd_wt : ∀ z₁ z₂ : Exp n, monomWt hn (z₁ + z₂) = monomWt hn z₁ + monomWt hn z₂ := by
          intro z₁ z₂; simp [monomWt, add_sub_add_comm]
        simp [p₁, p₂, hadd_wt, hsmul_wt, hu₀_wt, he₂_wt]
      have hL₁_ord : IsOrderIdeal (B₀ ∪ S₁) := hL_eq.symm ▸ hL
      have hI₁_eq : monomIdeal (B₀ ∪ S₁) hL₁_ord = monomIdeal L hL := by
        ext f; simp [mem_monomIdeal, hL_eq]
      have hm₁ : IsAnInvariantIdeal n ζ (monomIdeal (B₀ ∪ S₁) hL₁_ord) ∧
          HasQuotientRep n ζ ρ (monomIdeal (B₀ ∪ S₁) hL₁_ord) := hI₁_eq.symm ▸ hm
      obtain ⟨hm₂, hjoin₁⟩ :=
        joined_monomIdeal_swap hn hζ B₀ Ttop p₁ p₂ hwt_p hB₀_ord hL₁_ord hL₂_ord
          hd₁ hd₂ hd₁₂ hm₁
      have hjoin₁' : Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal L hL, hm⟩ ⟨monomIdeal (B₀ ∪ S₂) hL₂_ord, hm₂⟩ := by
        have hpt : (⟨monomIdeal (B₀ ∪ S₁) hL₁_ord, hm₁⟩ : EquivHilb n ζ ρ) = ⟨monomIdeal L hL, hm⟩ :=
          Subtype.ext hI₁_eq
        rwa [hpt] at hjoin₁
      have hpot_lt : nonX2Pot hn (B₀ ∪ S₂) < nonX2Pot hn L := by
        rw [← hL_eq]
        simp only [nonX2Pot, Finset.sum_union hd₁, Finset.sum_union hd₂, S₁, S₂,
          Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
        refine Nat.add_lt_add_left (Finset.sum_lt_sum ?_ ?_) _
        · intro t _
          have h1 : nonX2Deg hn (p₁ + t) = k * nonX2Deg hn u₀ + nonX2Deg hn t := by
            simp only [nonX2Deg, p₁, e₂, basisExp, Finsupp.add_apply, Finsupp.smul_apply,
              smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hi
            · simp
            · have h0 : (Finsupp.single i₂ (1 : ℕ)) i = 0 := Finsupp.single_eq_of_ne' (Ne.symm hi)
              simp [h0]
          have h2 : nonX2Deg hn (p₂ + t) = nonX2Deg hn t := by
            simp only [nonX2Deg, p₂, e₂, basisExp, Finsupp.add_apply, Finsupp.smul_apply,
              smul_eq_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hi
            · rfl
            · have h0 : (Finsupp.single i₂ (1 : ℕ)) i = 0 := Finsupp.single_eq_of_ne' (Ne.symm hi)
              simp [h0]
          have hpos : 0 < k * nonX2Deg hn u₀ := Nat.mul_pos hk1 hu₀_deg
          omega
        · rcases hTtop_ne with ⟨t₀, ht₀⟩
          refine ⟨t₀, ht₀, ?_⟩
          have h1 : nonX2Deg hn (p₁ + t₀) = k * nonX2Deg hn u₀ + nonX2Deg hn t₀ := by
            simp only [nonX2Deg, p₁, e₂, basisExp, Finsupp.add_apply, Finsupp.smul_apply,
              smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hi
            · simp
            · have h0 : (Finsupp.single i₂ (1 : ℕ)) i = 0 := Finsupp.single_eq_of_ne' (Ne.symm hi)
              simp [h0]
          have h2 : nonX2Deg hn (p₂ + t₀) = nonX2Deg hn t₀ := by
            simp only [nonX2Deg, p₂, e₂, basisExp, Finsupp.add_apply, Finsupp.smul_apply,
              smul_eq_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hi
            · rfl
            · have h0 : (Finsupp.single i₂ (1 : ℕ)) i = 0 := Finsupp.single_eq_of_ne' (Ne.symm hi)
              simp [h0]
          have hpos : 0 < k * nonX2Deg hn u₀ := Nat.mul_pos hk1 hu₀_deg
          omega
      have hQL₂ : ∀ y ∈ B₀ ∪ S₂, Q y := by
        intro y hy
        rcases Finset.mem_union.mp hy with hyB | hyS
        · exact hQL y (Finset.mem_sdiff.mp hyB).1
        · rcases Finset.mem_image.mp hyS with ⟨t, ht, rfl⟩
          have hpt : p₁ + t ∈ L := (hmemT t).mp (Finset.mem_filter.mp ht).1
          refine hQ (fun i hi => ?_) (hQL (p₁ + t) hpt)
          simp [p₁, p₂, e₂, basisExp, i₂, (Ne.symm hi)]
      obtain ⟨L', hL', hm', hQL', hnou', hjoin₂⟩ :=
        ih (B₀ ∪ S₂) hL₂_ord (by omega) hQL₂ hm₂
      exact ⟨L', hL', hm', hQL', hnou', hjoin₁'.trans hjoin₂⟩
    · push Not at hex
      exact ⟨L, hL, hm, hQL, hex, Joined.refl _⟩

def IsWallReduced {n : ℕ} (hn : 3 ≤ n) (L : Finset (Exp n)) : Prop :=
  (∀ x ∈ L, ∀ i : Fin n, 3 ≤ i.val → x i = 0) ∧
  (∀ x ∈ L, x ⟨0, by omega⟩ = 0 ∨ x ⟨1, by omega⟩ = 0) ∧
  (∀ x ∈ L, x ⟨0, by omega⟩ < n + 1) ∧
  (∀ x ∈ L, x ⟨1, by omega⟩ < n + 1)

lemma reduce_to_wall {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    (L : Finset (Exp n)) (hL : IsOrderIdeal L)
    (hm : IsAnInvariantIdeal n ζ (monomIdeal L hL) ∧ HasQuotientRep n ζ ρ (monomIdeal L hL)) :
    ∃ (L' : Finset (Exp n)) (hL' : IsOrderIdeal L')
      (hm' : IsAnInvariantIdeal n ζ (monomIdeal L' hL') ∧
        HasQuotientRep n ζ ρ (monomIdeal L' hL')),
      IsWallReduced hn L' ∧ Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal L hL, hm⟩ ⟨monomIdeal L' hL', hm'⟩ := by
  have h2A : ∀ r : ℕ, ∃ (L₁ : Finset (Exp n)) (hL₁ : IsOrderIdeal L₁)
      (hm₁ : IsAnInvariantIdeal n ζ (monomIdeal L₁ hL₁) ∧
        HasQuotientRep n ζ ρ (monomIdeal L₁ hL₁)),
      (∀ x ∈ L₁, ∀ i : Fin n, 3 ≤ i.val → i.val < 3 + r → x i = 0) ∧
      Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal L hL, hm⟩ ⟨monomIdeal L₁ hL₁, hm₁⟩ := by
    intro r
    induction r with
    | zero => exact ⟨L, hL, hm, fun _ _ _ h1 h2 => by omega, Joined.refl _⟩
    | succ r ih =>
      obtain ⟨L₀, hL₀, hm₀, hQ₀, hj₀⟩ := ih
      by_cases hlt : 3 + r < n
      · let ir : Fin n := ⟨3 + r, hlt⟩
        obtain ⟨L₁, hL₁, hm₁, hQ₁, hnou, hj₁⟩ :=
          crush_u0 hn hζ (basisExp ir)
            (by intro h; have := DFunLike.congr_fun h ir; simp [basisExp] at this)
            (Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp [ir] at this; omega))
            (by
              have h0 : basisExp ir ⟨0, by omega⟩ = 0 :=
                Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp [ir] at this; omega)
              have h1 : basisExp ir ⟨1, by omega⟩ = 0 :=
                Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp [ir] at this; omega)
              simp [monomWt, h0, h1])
            (fun x => ∀ i : Fin n, 3 ≤ i.val → i.val < 3 + r → x i = 0)
            (fun x y hle hx i hi1 hi2 =>
              Nat.le_zero.mp ((hle i (by intro h; have : i.val = 2 := congrArg Fin.val h; omega)).trans_eq (hx i hi1 hi2)))
            L₀ hL₀ hQ₀ hm₀
        refine ⟨L₁, hL₁, hm₁, fun x hx i hi1 hi2 => ?_, hj₀.trans hj₁⟩
        by_cases heq : i.val = 3 + r
        · have hi : i = ir := Fin.ext heq
          subst hi
          by_contra hne
          refine hnou x hx fun j => ?_
          by_cases hj : j = ir
          · subst hj; simp [basisExp]; omega
          · simp [basisExp, (Ne.symm hj)]
        · exact hQ₁ x hx i hi1 (by omega)
      · exact ⟨L₀, hL₀, hm₀, fun x hx i hi1 _ => hQ₀ x hx i hi1 (by omega), hj₀⟩
  obtain ⟨L₁, hL₁, hm₁, hA, hj₁⟩ := h2A n
  have hA' : ∀ x ∈ L₁, ∀ i : Fin n, 3 ≤ i.val → x i = 0 :=
    fun x hx i hi => hA x hx i hi (by omega)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  obtain ⟨L₂, hL₂, hm₂, hA₂, hnouB, hj₂⟩ :=
    crush_u0 hn hζ (basisExp i₀ + basisExp i₁)
      (by intro h; have := DFunLike.congr_fun h i₀; simp [basisExp, i₀, i₁] at this)
      (by simp [basisExp, i₀, i₁, Fin.ext_iff])
      (by simp [monomWt, basisExp, i₀, i₁, Fin.ext_iff])
      (fun x => ∀ i : Fin n, 3 ≤ i.val → x i = 0)
      (fun x y hle hx i hi =>
        Nat.le_zero.mp ((hle i (by intro h; have : i.val = 2 := congrArg Fin.val h; omega)).trans_eq (hx i hi)))
      L₁ hL₁ hA' hm₁
  have hB₂ : ∀ x ∈ L₂, x i₀ = 0 ∨ x i₁ = 0 := by
    intro x hx
    by_contra hnot; push Not at hnot
    refine hnouB x hx fun j => ?_
    by_cases hj0 : j = i₀
    · subst hj0; simp [basisExp, i₀, i₁]; exact Nat.pos_of_ne_zero hnot.1
    · by_cases hj1 : j = i₁
      · subst hj1; simp [basisExp, i₀, i₁]; exact Nat.pos_of_ne_zero hnot.2
      · simp [basisExp, (Ne.symm hj0),
          (Ne.symm hj1)]
  obtain ⟨L₃, hL₃, hm₃, hAB₃, hnouCp, hj₃⟩ :=
    crush_u0 hn hζ ((n + 1) • basisExp i₀)
      (by intro h; have := DFunLike.congr_fun h i₀; simp [basisExp] at this)
      (by simp [basisExp, i₀, Fin.ext_iff])
      (by simp [monomWt, basisExp, i₀, Fin.ext_iff])
      (fun x => (∀ i : Fin n, 3 ≤ i.val → x i = 0) ∧ (x i₀ = 0 ∨ x i₁ = 0))
      (fun x y hle hx =>
        ⟨fun i hi => Nat.le_zero.mp ((hle i (by intro h; have : i.val = 2 := congrArg Fin.val h; omega)).trans_eq (hx.1 i hi)),
         hx.2.imp (fun h0 => Nat.le_zero.mp ((hle i₀ (by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega)).trans_eq h0))
           (fun h1 => Nat.le_zero.mp ((hle i₁ (by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega)).trans_eq h1))⟩)
      L₂ hL₂ (fun x hx => ⟨hA₂ x hx, hB₂ x hx⟩) hm₂
  have hCp₃ : ∀ x ∈ L₃, x i₀ < n + 1 := by
    intro x hx
    by_contra hge; push Not at hge
    refine hnouCp x hx fun j => ?_
    by_cases hj0 : j = i₀
    · subst hj0; simpa [basisExp] using hge
    · simp [basisExp, (Ne.symm hj0)]
  obtain ⟨L₄, hL₄, hm₄, hABC₄, hnouCm, hj₄⟩ :=
    crush_u0 hn hζ ((n + 1) • basisExp i₁)
      (by intro h; have := DFunLike.congr_fun h i₁; simp [basisExp] at this)
      (by simp [basisExp, i₁, Fin.ext_iff])
      (by simp [monomWt, basisExp, i₁, Fin.ext_iff])
      (fun x => (∀ i : Fin n, 3 ≤ i.val → x i = 0) ∧ (x i₀ = 0 ∨ x i₁ = 0) ∧ x i₀ < n + 1)
      (fun x y hle hx =>
        ⟨fun i hi => Nat.le_zero.mp ((hle i (by intro h; have : i.val = 2 := congrArg Fin.val h; omega)).trans_eq (hx.1 i hi)),
         hx.2.1.imp (fun h0 => Nat.le_zero.mp ((hle i₀ (by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega)).trans_eq h0))
           (fun h1 => Nat.le_zero.mp ((hle i₁ (by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega)).trans_eq h1)),
         (hle i₀ (by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega)).trans_lt hx.2.2⟩)
      L₃ hL₃ (fun x hx => ⟨(hAB₃ x hx).1, (hAB₃ x hx).2, hCp₃ x hx⟩) hm₃
  have hCm₄ : ∀ x ∈ L₄, x i₁ < n + 1 := by
    intro x hx
    by_contra hge; push Not at hge
    refine hnouCm x hx fun j => ?_
    by_cases hj1 : j = i₁
    · subst hj1; simpa [basisExp] using hge
    · simp [basisExp, (Ne.symm hj1)]
  exact ⟨L₄, hL₄, hm₄,
    ⟨fun x hx => (hABC₄ x hx).1, fun x hx => (hABC₄ x hx).2.1,
     fun x hx => (hABC₄ x hx).2.2, hCm₄⟩,
    hj₁.trans (hj₂.trans (hj₃.trans hj₄))⟩

/-! ### Step 2D: Balancing opposite-wall columns -/

def hstar (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => r 0
  | 1 => min (r 0) (r 1)
  | k + 2 => min (hstar r (k + 1)) (r (k + 2) - (r (k + 1) - hstar r (k + 1)))

lemma hstar_anti (r : ℕ → ℕ) : ∀ k, hstar r (k + 1) ≤ hstar r k
  | 0 => Nat.min_le_left _ _
  | _ + 1 => Nat.min_le_left _ _

lemma hstar_le_r (r : ℕ → ℕ) : ∀ k, hstar r k ≤ r k
  | 0 => le_rfl
  | 1 => Nat.min_le_right _ _
  | _ + 2 => (Nat.min_le_right _ _).trans (Nat.sub_le _ _)

def hpCol {n : ℕ} (hn : 3 ≤ n) (L : Finset (Exp n)) (a : ℕ) : ℕ :=
  (L.filter fun x => x ⟨0, by omega⟩ = a ∧ x ⟨1, by omega⟩ = 0).card

def hmCol {n : ℕ} (hn : 3 ≤ n) (L : Finset (Exp n)) (b : ℕ) : ℕ :=
  (L.filter fun x => x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = b).card

noncomputable def wallExp {n : ℕ} (hn : 3 ≤ n) (a b c : ℕ) : Exp n :=
  a • basisExp ⟨0, by omega⟩ + b • basisExp ⟨1, by omega⟩ + c • basisExp ⟨2, by omega⟩

lemma wallExp_eq {n : ℕ} (hn : 3 ≤ n) {x : Exp n}
    (h3 : ∀ i : Fin n, 3 ≤ i.val → x i = 0) :
    x = wallExp hn (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) := by
  ext i
  match h : i.val with
  | 0 => have hi : i = ⟨0, by omega⟩ := Fin.ext h; rw [hi]; simp [wallExp, basisExp]
  | 1 => have hi : i = ⟨1, by omega⟩ := Fin.ext h; rw [hi]; simp [wallExp, basisExp, Fin.ext_iff]
  | 2 => have hi : i = ⟨2, by omega⟩ := Fin.ext h; rw [hi]; simp [wallExp, basisExp, Fin.ext_iff]
  | m + 3 =>
    have h0 : i ≠ ⟨0, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
    have h1 : i ≠ ⟨1, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
    have h2 : i ≠ ⟨2, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
    simp [wallExp, basisExp, h3 i (by omega), h0.symm,
      h1.symm, h2.symm]

lemma wall_col_eq_image {n : ℕ} (hn : 3 ≤ n) {L : Finset (Exp n)} (hL : IsOrderIdeal L)
    (hw : IsWallReduced hn L) (a b : ℕ) :
    (L.filter fun x => x ⟨0, by omega⟩ = a ∧ x ⟨1, by omega⟩ = b) =
      (Finset.range (L.filter fun x => x ⟨0, by omega⟩ = a ∧ x ⟨1, by omega⟩ = b).card).image
        (wallExp hn a b) := by
  set F := L.filter fun x => x ⟨0, by omega⟩ = a ∧ x ⟨1, by omega⟩ = b
  have hinj : Function.Injective (wallExp hn a b) := fun c₁ c₂ h => by
    have := DFunLike.congr_fun h ⟨2, by omega⟩
    simpa [wallExp, basisExp] using this
  have hdown : ∀ c₁ c₂, c₁ ≤ c₂ → wallExp hn a b c₂ ∈ F → wallExp hn a b c₁ ∈ F := by
    intro c₁ c₂ hle h2
    rw [Finset.mem_filter] at h2 ⊢
    refine ⟨hL h2.1 fun i => ?_, by simp [wallExp, basisExp]⟩
    by_cases hi : i = ⟨2, by omega⟩
    · subst hi; simpa [wallExp, basisExp] using hle
    · simp [wallExp, basisExp, (Ne.symm hi)]
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have hxF := Finset.mem_filter.mp hx
    have hxeq : x = wallExp hn a b (x ⟨2, by omega⟩) := by
      simpa [hxF.2.1, hxF.2.2] using wallExp_eq hn (hw.1 x hxF.1)
    have hsub : (Finset.range (x ⟨2, by omega⟩ + 1)).image (wallExp hn a b) ⊆ F := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      exact hdown c (x ⟨2, by omega⟩) (by rw [Finset.mem_range] at hc; omega) (hxeq ▸ hx)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
    exact Finset.mem_image.mpr ⟨x ⟨2, by omega⟩, Finset.mem_range.mpr hcard, hxeq.symm⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

lemma mem_wall_hp_iff {n : ℕ} (hn : 3 ≤ n) {L : Finset (Exp n)} (hL : IsOrderIdeal L)
    (hw : IsWallReduced hn L) (a c : ℕ) :
    wallExp hn a 0 c ∈ L ↔ c < hpCol hn L a := by
  have hcol := wall_col_eq_image hn hL hw a 0
  have hmem : wallExp hn a 0 c ∈
      (L.filter fun x => x ⟨0, by omega⟩ = a ∧ x ⟨1, by omega⟩ = 0) ↔ wallExp hn a 0 c ∈ L := by
    simp [wallExp, basisExp]
  rw [← hmem, hcol, Finset.mem_image]
  constructor
  · rintro ⟨c', hc', heq⟩
    have : c' = c := by
      have := DFunLike.congr_fun heq ⟨2, by omega⟩; simpa [wallExp, basisExp] using this
    subst this; exact Finset.mem_range.mp hc'
  · intro hc; exact ⟨c, Finset.mem_range.mpr hc, rfl⟩

lemma mem_wall_hm_iff {n : ℕ} (hn : 3 ≤ n) {L : Finset (Exp n)} (hL : IsOrderIdeal L)
    (hw : IsWallReduced hn L) (b c : ℕ) :
    wallExp hn 0 b c ∈ L ↔ c < hmCol hn L b := by
  have hcol := wall_col_eq_image hn hL hw 0 b
  have hmem : wallExp hn 0 b c ∈
      (L.filter fun x => x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = b) ↔ wallExp hn 0 b c ∈ L := by
    simp [wallExp, basisExp]
  rw [← hmem, hcol, Finset.mem_image]
  constructor
  · rintro ⟨c', hc', heq⟩
    have : c' = c := by
      have := DFunLike.congr_fun heq ⟨2, by omega⟩; simpa [wallExp, basisExp] using this
    subst this; exact Finset.mem_range.mp hc'
  · intro hc; exact ⟨c, Finset.mem_range.mpr hc, rfl⟩

lemma hpCol_anti {n : ℕ} (hn : 3 ≤ n) {L : Finset (Exp n)} (hL : IsOrderIdeal L)
    (hw : IsWallReduced hn L) {a₁ a₂ : ℕ} (hle : a₁ ≤ a₂) :
    hpCol hn L a₂ ≤ hpCol hn L a₁ := by
  by_contra hlt; push Not at hlt
  have h2 := (mem_wall_hp_iff hn hL hw a₂ (hpCol hn L a₁)).mpr hlt
  have h1 : wallExp hn a₁ 0 (hpCol hn L a₁) ∈ L := hL h2 fun i => by
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simpa [wallExp, basisExp] using hle
    · simp [wallExp, basisExp, (Ne.symm hi)]
  exact lt_irrefl _ ((mem_wall_hp_iff hn hL hw a₁ _).mp h1)

lemma hmCol_anti {n : ℕ} (hn : 3 ≤ n) {L : Finset (Exp n)} (hL : IsOrderIdeal L)
    (hw : IsWallReduced hn L) {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) :
    hmCol hn L b₂ ≤ hmCol hn L b₁ := by
  by_contra hlt; push Not at hlt
  have h2 := (mem_wall_hm_iff hn hL hw b₂ (hmCol hn L b₁)).mpr hlt
  have h1 : wallExp hn 0 b₁ (hmCol hn L b₁) ∈ L := hL h2 fun i => by
    by_cases hi : i = ⟨1, by omega⟩
    · subst hi; simpa [wallExp, basisExp] using hle
    · simp [wallExp, basisExp, (Ne.symm hi)]
  exact lt_irrefl _ ((mem_wall_hm_iff hn hL hw b₁ _).mp h1)

lemma hp_hm_wtCount {n : ℕ} (hn : 3 ≤ n) {L : Finset (Exp n)} (hw : IsWallReduced hn L) :
    hpCol hn L 0 = wtCount hn L 0 ∧ hmCol hn L 0 = wtCount hn L 0 ∧
    ∀ k, 1 ≤ k → k < n + 1 →
      hpCol hn L k + hmCol hn L (n + 1 - k) = wtCount hn L (k : ZMod (n + 1)) := by
  have h0 : (L.filter fun x => monomWt hn x = 0) =
      (L.filter fun x => x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = 0) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [monomWt]
    exact ⟨fun ⟨hx, hwt⟩ => ⟨hx, by
      rcases hw.2.1 x hx with hx0 | hx1
      · refine ⟨hx0, ?_⟩
        simp [hx0] at hwt
        have hv := congrArg ZMod.val hwt
        rw [ZMod.val_natCast_of_lt (hw.2.2.2 x hx), ZMod.val_zero] at hv
        exact hv
      · refine ⟨?_, hx1⟩
        simp [hx1] at hwt
        have hv := congrArg ZMod.val hwt
        rw [ZMod.val_natCast_of_lt (hw.2.2.1 x hx), ZMod.val_zero] at hv
        exact hv⟩, fun ⟨hx, h0, h1⟩ => ⟨hx, by simp [h0, h1]⟩⟩

  refine ⟨by simp [hpCol, wtCount, h0], by simp [hmCol, wtCount, h0], fun k hk1 hkm => ?_⟩
  have hk_split : (L.filter fun x => monomWt hn x = (k : ZMod (n + 1))) =
      (L.filter fun x => x ⟨0, by omega⟩ = k ∧ x ⟨1, by omega⟩ = 0) ∪
      (L.filter fun x => x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = n + 1 - k) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    dsimp only [monomWt]
    constructor
    · rintro ⟨hx, hwt⟩
      rcases hw.2.1 x hx with hx0 | hx1
      · right
        refine ⟨hx, hx0, ?_⟩
        simp [hx0] at hwt
        have hsum : ((x ⟨1, by omega⟩ + k : ℕ) : ZMod (n + 1)) = 0 := by
          push_cast; linear_combination -hwt
        have hdvd : n + 1 ∣ x ⟨1, by omega⟩ + k := (ZMod.natCast_eq_zero_iff _ _).mp hsum
        have hlt1 := hw.2.2.2 x hx
        rcases hdvd with ⟨q, hq⟩
        have hq1 : q = 1 := by nlinarith
        subst hq1; omega
      · left
        refine ⟨hx, ?_, hx1⟩
        simp [hx1] at hwt
        have hv := congrArg ZMod.val hwt
        rwa [ZMod.val_natCast_of_lt (hw.2.2.1 x hx), ZMod.val_natCast_of_lt hkm] at hv
    · rintro (⟨hx, h0', h1'⟩ | ⟨hx, h0', h1'⟩)
      · exact ⟨hx, by simp [h0', h1']⟩
      · refine ⟨hx, ?_⟩
        simp only [h0', h1', Nat.cast_zero, zero_sub]
        have : ((n + 1 - k + k : ℕ) : ZMod (n + 1)) = 0 := by
          rw [Nat.sub_add_cancel (le_of_lt hkm), ZMod.natCast_self]
        push_cast at this
        linear_combination -this
  have hdisj : Disjoint
      (L.filter fun x => x ⟨0, by omega⟩ = k ∧ x ⟨1, by omega⟩ = 0)
      (L.filter fun x => x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = n + 1 - k) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    omega
  rw [wtCount, hk_split, Finset.card_union_of_disjoint hdisj, hpCol, hmCol]

lemma hpCol_le_hstar {n : ℕ} (hn : 3 ≤ n) {L : Finset (Exp n)} (hL : IsOrderIdeal L)
    (hw : IsWallReduced hn L) (r : ℕ → ℕ)
    (hr : ∀ k < n + 1, r k = wtCount hn L (k : ZMod (n + 1))) :
    ∀ k < n + 1, hpCol hn L k ≤ hstar r k := by
  obtain ⟨hp0, hm0, hsum⟩ := hp_hm_wtCount hn hw
  intro k
  induction k with
  | zero =>
    intro _; have h0 := hr 0 (by omega); simp only [Nat.cast_zero] at h0; simp [hstar, h0, hp0]
  | succ k ih =>
    intro hlt
    cases k with
    | zero =>
      simp only [hstar, le_min_iff]
      have h0 := hr 0 (by omega); simp only [Nat.cast_zero] at h0
      refine ⟨(hpCol_anti hn hL hw (Nat.zero_le 1)).trans_eq (by rw [hp0, h0]), ?_⟩
      rw [hr 1 hlt, ← hsum 1 le_rfl hlt]
      exact Nat.le_add_right _ _
    | succ j =>
      have hj1 : j + 1 < n + 1 := by omega
      have hih := ih hj1
      simp only [hstar, le_min_iff]
      refine ⟨(hpCol_anti hn hL hw (Nat.le_succ _)).trans hih, ?_⟩
      have h1 := hsum (j + 1) (by omega) hj1
      have h2 := hsum (j + 2) (by omega) hlt
      have hm_le : hmCol hn L (n + 1 - (j + 1)) ≤ hmCol hn L (n + 1 - (j + 2)) :=
        hmCol_anti hn hL hw (by omega)
      have hj1_eq : hpCol hn L (j + 1) + hmCol hn L (n + 1 - (j + 1)) = r (j + 1) := by
        rw [hr (j + 1) hj1]; exact h1
      have hj2_eq : hpCol hn L (j + 2) + hmCol hn L (n + 1 - (j + 2)) = r (j + 2) := by
        rw [hr (j + 2) hlt]; exact h2
      have : hpCol hn L (j + 2) + (r (j + 1) - hstar r (j + 1)) ≤ r (j + 2) := by omega
      exact Nat.le_sub_of_add_le this

lemma wall_eq_of_hp_eq_hstar {n : ℕ} (hn : 3 ≤ n) {L₁ L₂ : Finset (Exp n)}
    (hL₁ : IsOrderIdeal L₁) (hL₂ : IsOrderIdeal L₂)
    (hw₁ : IsWallReduced hn L₁) (hw₂ : IsWallReduced hn L₂)
    (r : ℕ → ℕ)
    (hr₁ : ∀ k < n + 1, r k = wtCount hn L₁ (k : ZMod (n + 1)))
    (hr₂ : ∀ k < n + 1, r k = wtCount hn L₂ (k : ZMod (n + 1)))
    (heq₁ : ∀ k < n + 1, hpCol hn L₁ k = hstar r k)
    (heq₂ : ∀ k < n + 1, hpCol hn L₂ k = hstar r k) : L₁ = L₂ := by
  obtain ⟨_, hm0₁, hsum₁⟩ := hp_hm_wtCount hn hw₁
  obtain ⟨_, hm0₂, hsum₂⟩ := hp_hm_wtCount hn hw₂
  have hhp : ∀ a < n + 1, hpCol hn L₁ a = hpCol hn L₂ a := fun a ha =>
    (heq₁ a ha).trans (heq₂ a ha).symm
  have hhm : ∀ b < n + 1, hmCol hn L₁ b = hmCol hn L₂ b := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0; have h1 := hr₁ 0 (by omega); have h2 := hr₂ 0 (by omega); simp only [Nat.cast_zero] at h1 h2; rw [hm0₁, hm0₂, ← h1, ← h2]
    · have hk1 : 1 ≤ n + 1 - b := by omega
      have hkm : n + 1 - b < n + 1 := by omega
      have h1 := hsum₁ (n + 1 - b) hk1 hkm
      have h2 := hsum₂ (n + 1 - b) hk1 hkm
      have hsub : n + 1 - (n + 1 - b) = b := by omega
      rw [hsub, ← hr₁ _ hkm] at h1
      rw [hsub, ← hr₂ _ hkm] at h2
      have := hhp (n + 1 - b) hkm
      omega
  ext x
  constructor
  · intro hx
    have hxeq := wallExp_eq hn (hw₁.1 x hx)
    rcases hw₁.2.1 x hx with hx0 | hx1
    · rw [hx0] at hxeq
      have hc := (mem_wall_hm_iff hn hL₁ hw₁ (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)).mp (hxeq ▸ hx)
      rw [hhm _ (hw₁.2.2.2 x hx)] at hc
      exact hxeq ▸ (mem_wall_hm_iff hn hL₂ hw₂ _ _).mpr hc
    · rw [hx1] at hxeq
      have hc := (mem_wall_hp_iff hn hL₁ hw₁ (x ⟨0, by omega⟩) (x ⟨2, by omega⟩)).mp (hxeq ▸ hx)
      rw [hhp _ (hw₁.2.2.1 x hx)] at hc
      exact hxeq ▸ (mem_wall_hp_iff hn hL₂ hw₂ _ _).mpr hc
  · intro hx
    have hxeq := wallExp_eq hn (hw₂.1 x hx)
    rcases hw₂.2.1 x hx with hx0 | hx1
    · rw [hx0] at hxeq
      have hc := (mem_wall_hm_iff hn hL₂ hw₂ (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)).mp (hxeq ▸ hx)
      rw [← hhm _ (hw₂.2.2.2 x hx)] at hc
      exact hxeq ▸ (mem_wall_hm_iff hn hL₁ hw₁ _ _).mpr hc
    · rw [hx1] at hxeq
      have hc := (mem_wall_hp_iff hn hL₂ hw₂ (x ⟨0, by omega⟩) (x ⟨2, by omega⟩)).mp (hxeq ▸ hx)
      rw [← hhp _ (hw₂.2.2.1 x hx)] at hc
      exact hxeq ▸ (mem_wall_hp_iff hn hL₁ hw₁ _ _).mpr hc

lemma balance_wall {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n + 1))
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V}
    (r : ℕ → ℕ)
    (hr_rep : ∀ k < n + 1, r k =
      Module.finrank ℂ
        (LinearMap.ker (ρ (Multiplicative.ofAdd 1) -
          ζ ^ (k : ZMod (n + 1)).val • LinearMap.id)))
    (L : Finset (Exp n)) (hL : IsOrderIdeal L) (hw : IsWallReduced hn L)
    (hm : IsAnInvariantIdeal n ζ (monomIdeal L hL) ∧ HasQuotientRep n ζ ρ (monomIdeal L hL)) :
    ∃ (L' : Finset (Exp n)) (hL' : IsOrderIdeal L')
      (hm' : IsAnInvariantIdeal n ζ (monomIdeal L' hL') ∧
        HasQuotientRep n ζ ρ (monomIdeal L' hL')),
      IsWallReduced hn L' ∧ (∀ k < n + 1, hpCol hn L' k = hstar r k) ∧
      Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal L hL, hm⟩ ⟨monomIdeal L' hL', hm'⟩ := by
  let gap : Finset (Exp n) → ℕ := fun M =>
    ∑ k ∈ Finset.Ico 1 (n + 1), (hstar r k - hpCol hn M k)
  suffices ∀ G (L : Finset (Exp n)) (hL : IsOrderIdeal L) (hw : IsWallReduced hn L)
      (hm : IsAnInvariantIdeal n ζ (monomIdeal L hL) ∧ HasQuotientRep n ζ ρ (monomIdeal L hL)),
      gap L = G →
      ∃ (L' : Finset (Exp n)) (hL' : IsOrderIdeal L')
        (hm' : IsAnInvariantIdeal n ζ (monomIdeal L' hL') ∧
          HasQuotientRep n ζ ρ (monomIdeal L' hL')),
        IsWallReduced hn L' ∧ (∀ k < n + 1, hpCol hn L' k = hstar r k) ∧
        Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal L hL, hm⟩ ⟨monomIdeal L' hL', hm'⟩ from
    this (gap L) L hL hw hm rfl
  intro G
  induction G with
  | zero =>
    intro L hL hw hm hG
    have hrL : ∀ k < n + 1, r k = wtCount hn L (k : ZMod (n + 1)) := fun k hk =>
      (hr_rep k hk).trans
        (wtCount_eq_of_hasQuotientRep hn hζ hm.1 (hasMonomBasis_monomIdeal hL) hm.2 _).symm
    have hle := hpCol_le_hstar hn hL hw r hrL
    refine ⟨L, hL, hm, hw, fun k hk => ?_, Joined.refl _⟩
    by_cases hk0 : k = 0
    · subst hk0
      have h0 := hrL 0 (by omega); simp only [Nat.cast_zero] at h0; simp [hstar, h0, (hp_hm_wtCount hn hw).1]
    · have hsub0 : hstar r k - hpCol hn L k = 0 :=
        (Finset.sum_eq_zero_iff.mp hG) k (Finset.mem_Ico.mpr ⟨by omega, hk⟩)
      have := hle k hk
      omega
  | succ G ih =>
    intro L hL hw hm hG
    have hrL : ∀ k < n + 1, r k = wtCount hn L (k : ZMod (n + 1)) := fun k hk =>
      (hr_rep k hk).trans
        (wtCount_eq_of_hasQuotientRep hn hζ hm.1 (hasMonomBasis_monomIdeal hL) hm.2 _).symm
    have hle := hpCol_le_hstar hn hL hw r hrL
    obtain ⟨hp0, hm0, hsum⟩ := hp_hm_wtCount hn hw
    let Bad : Finset ℕ := (Finset.Ico 1 (n + 1)).filter fun k => hpCol hn L k < hstar r k
    have hBad_ne : Bad.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : gap L = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnot : k ∉ Bad := by simp [hemp]
        have : ¬ hpCol hn L k < hstar r k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
        omega
      omega
    let k : ℕ := Bad.min' hBad_ne
    have hkBad := Finset.mem_filter.mp (Finset.min'_mem Bad hBad_ne)
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hkBad.1).1
    have hkm : k < n + 1 := (Finset.mem_Ico.mp hkBad.1).2
    have hk_lt : hpCol hn L k < hstar r k := hkBad.2
    have hk_prev : hpCol hn L (k - 1) = hstar r (k - 1) := by
      by_cases hk1' : k = 1
      · rw [hk1']; have h0 := hrL 0 (by omega); simp only [Nat.cast_zero] at h0; simp [hstar, h0, hp0]
      · have hnot : k - 1 ∉ Bad := fun hm' => by
          have := Finset.min'_le Bad (k - 1) hm'; omega
        have hle' := hle (k - 1) (by omega)
        have hnotlt : ¬ hpCol hn L (k - 1) < hstar r (k - 1) := fun hlt =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hlt⟩)
        omega
    let b : ℕ := n + 1 - k
    have hb1 : 1 ≤ b := by omega
    have hbm : b < n + 1 := by omega
    have hsum_k : hpCol hn L k + hmCol hn L b = r k := by
      rw [hrL k hkm]; exact hsum k hk1 hkm
    have hmb_pos : 1 ≤ hmCol hn L b := by
      have := hstar_le_r r k; omega
    have hpk_lt_prev : hpCol hn L k < hpCol hn L (k - 1) := by
      have hanti : hstar r k ≤ hstar r (k - 1) := by
        have := hstar_anti r (k - 1)
        rwa [Nat.sub_add_cancel hk1] at this
      omega
    have hmb_next : b + 1 < n + 1 → hmCol hn L (b + 1) ≤ hmCol hn L b - 1 := by
      intro hb1m
      have hk2 : 2 ≤ k := by omega
      have hhs : hstar r k ≤ r k - (r (k - 1) - hstar r (k - 1)) := by
        obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        rw [hj]; exact Nat.min_le_right _ _
      have hsum_prev : hpCol hn L (k - 1) + hmCol hn L (b + 1) = r (k - 1) := by
        rw [hrL (k - 1) (by omega)]
        have hbn : b + 1 = n + 1 - (k - 1) := by omega
        rw [hbn]; exact hsum (k - 1) (by omega) (by omega)
      omega
    let p₁ : Exp n := wallExp hn 0 b (hmCol hn L b - 1)
    let p₂ : Exp n := wallExp hn k 0 (hpCol hn L k)
    have hp₁_mem : p₁ ∈ L := (mem_wall_hm_iff hn hL hw b _).mpr (by omega)
    have hp₂_not : p₂ ∉ L := fun h => lt_irrefl _ ((mem_wall_hp_iff hn hL hw k _).mp h)
    let B₀ : Finset (Exp n) := L.erase p₁
    let Ttop : Finset (Exp n) := {0}
    have himg1 : Ttop.image (p₁ + ·) = {p₁} := by simp [Ttop]
    have himg2 : Ttop.image (p₂ + ·) = {p₂} := by simp [Ttop]
    have hL₁_eq : B₀ ∪ Ttop.image (p₁ + ·) = L := by
      rw [himg1, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hp₁_mem]
    have hB₀_ord : IsOrderIdeal B₀ := by
      intro x y hx hle
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨?_, hL hx.2 hle⟩
      intro rfl
      apply hx.1
      have hxeq := wallExp_eq hn (hw.1 x hx.2)
      have hxb : b ≤ x ⟨1, by omega⟩ := by
        have := hle ⟨1, by omega⟩; simpa [p₁, wallExp, basisExp] using this
      have hx0 : x ⟨0, by omega⟩ = 0 :=
        (hw.2.1 x hx.2).resolve_right (by omega)
      have hxc_ge : hmCol hn L b - 1 ≤ x ⟨2, by omega⟩ := by
        have := hle ⟨2, by omega⟩; simpa [p₁, wallExp, basisExp] using this
      have hxc_lt : x ⟨2, by omega⟩ < hmCol hn L (x ⟨1, by omega⟩) :=
        (mem_wall_hm_iff hn hL hw _ _).mp (by rw [hx0] at hxeq; exact hxeq ▸ hx.2)
      by_cases hbeq : x ⟨1, by omega⟩ = b
      · have hceq : x ⟨2, by omega⟩ = hmCol hn L b - 1 := by rw [hbeq] at hxc_lt; omega
        rw [hxeq, hx0, hbeq, hceq]
      · have hblt : b + 1 ≤ x ⟨1, by omega⟩ := by omega
        have h1 := hmCol_anti hn hL hw hblt
        have h2 := hmb_next (lt_of_le_of_lt hblt (hw.2.2.2 x hx.2))
        omega
    have hL₂_ord : IsOrderIdeal (B₀ ∪ Ttop.image (p₂ + ·)) := by
      rw [himg2]
      intro x y hx hle
      rcases Finset.mem_union.mp hx with hxB | hxp
      · exact Finset.mem_union_left _ (hB₀_ord hxB hle)
      · rw [Finset.mem_singleton.mp hxp] at hle
        by_cases heq : y = p₂
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr heq)
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)
          · intro rfl
            have := hle ⟨1, by omega⟩
            simp [p₁, p₂, wallExp, basisExp] at this
            omega
          · have hy3 : ∀ i : Fin n, 3 ≤ i.val → y i = 0 := by
              intro i hi
              have h0 : i ≠ ⟨0, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
              have h1 : i ≠ ⟨1, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
              have h2 : i ≠ ⟨2, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
              have := hle i
              simpa [p₂, wallExp, basisExp, h0.symm, h2.symm] using this
            have hy1 : y ⟨1, by omega⟩ = 0 := by
              have := hle ⟨1, by omega⟩; simpa [p₂, wallExp, basisExp] using this
            have hya : y ⟨0, by omega⟩ ≤ k := by
              have := hle ⟨0, by omega⟩; simpa [p₂, wallExp, basisExp] using this
            have hyc : y ⟨2, by omega⟩ ≤ hpCol hn L k := by
              have := hle ⟨2, by omega⟩; simpa [p₂, wallExp, basisExp] using this
            have hyeq : y = wallExp hn (y ⟨0, by omega⟩) 0 (y ⟨2, by omega⟩) := by
              simpa [hy1] using wallExp_eq hn hy3
            rw [hyeq, mem_wall_hp_iff hn hL hw]
            by_cases hclt : y ⟨2, by omega⟩ < hpCol hn L k
            · exact lt_of_lt_of_le hclt (hpCol_anti hn hL hw hya)
            · have hceq : y ⟨2, by omega⟩ = hpCol hn L k := by omega
              have halt : y ⟨0, by omega⟩ < k := by
                by_contra hge
                have haeq : y ⟨0, by omega⟩ = k := by omega
                exact heq (by rw [hyeq, haeq, hceq])
              have hle_prev : y ⟨0, by omega⟩ ≤ k - 1 := by omega
              exact hceq ▸ lt_of_lt_of_le hpk_lt_prev (hpCol_anti hn hL hw hle_prev)
    have hd₁ : Disjoint B₀ (Ttop.image (p₁ + ·)) := by rw [himg1]; simp [B₀]
    have hd₂ : Disjoint B₀ (Ttop.image (p₂ + ·)) := by
      rw [himg2, Finset.disjoint_singleton_right]
      exact fun h => hp₂_not (Finset.mem_of_mem_erase h)
    have hd₁₂ : Disjoint (Ttop.image (p₁ + ·)) (Ttop.image (p₂ + ·)) := by
      rw [himg1, himg2, Finset.disjoint_singleton]
      exact fun h => hp₂_not (h ▸ hp₁_mem)
    have hwt : monomWt hn p₁ = monomWt hn p₂ := by
      have hp1_0 : p₁ ⟨0, by omega⟩ = 0 := by simp [p₁, wallExp, basisExp, Fin.ext_iff]
      have hp1_1 : p₁ ⟨1, by omega⟩ = b := by simp [p₁, wallExp, basisExp, Fin.ext_iff]
      have hp2_0 : p₂ ⟨0, by omega⟩ = k := by simp [p₂, wallExp, basisExp, Fin.ext_iff]
      have hp2_1 : p₂ ⟨1, by omega⟩ = 0 := by simp [p₂, wallExp, basisExp, Fin.ext_iff]
      simp only [monomWt, hp1_0, hp1_1, hp2_0, hp2_1, Nat.cast_zero, zero_sub, sub_zero]
      have : ((b + k : ℕ) : ZMod (n + 1)) = 0 := by
        have hbk : b + k = n + 1 := by omega
        rw [hbk, ZMod.natCast_self]
      push_cast at this
      linear_combination -this
    have hL₁_ord : IsOrderIdeal (B₀ ∪ Ttop.image (p₁ + ·)) := hL₁_eq.symm ▸ hL
    have hI₁_eq : monomIdeal (B₀ ∪ Ttop.image (p₁ + ·)) hL₁_ord = monomIdeal L hL := by
      ext f; simp [mem_monomIdeal, hL₁_eq]
    have hm₁ : IsAnInvariantIdeal n ζ (monomIdeal (B₀ ∪ Ttop.image (p₁ + ·)) hL₁_ord) ∧
        HasQuotientRep n ζ ρ (monomIdeal (B₀ ∪ Ttop.image (p₁ + ·)) hL₁_ord) := hI₁_eq.symm ▸ hm
    obtain ⟨hm₂, hj₁⟩ :=
      joined_monomIdeal_swap hn hζ B₀ Ttop p₁ p₂ hwt hB₀_ord hL₁_ord hL₂_ord
        hd₁ hd₂ hd₁₂ hm₁
    have hj₁' : Joined (X := EquivHilb n ζ ρ) ⟨monomIdeal L hL, hm⟩
        ⟨monomIdeal (B₀ ∪ Ttop.image (p₂ + ·)) hL₂_ord, hm₂⟩ := by
      have hpt : (⟨monomIdeal (B₀ ∪ Ttop.image (p₁ + ·)) hL₁_ord, hm₁⟩ : EquivHilb n ζ ρ) =
          ⟨monomIdeal L hL, hm⟩ := Subtype.ext hI₁_eq
      rwa [hpt] at hj₁
    set L₂ := B₀ ∪ Ttop.image (p₂ + ·)
    have hL₂_eq : L₂ = insert p₂ (L.erase p₁) := by
      simp [L₂, B₀, himg2]
    have hw₂ : IsWallReduced hn L₂ := by
      have hp₂_3 : ∀ i : Fin n, 3 ≤ i.val → p₂ i = 0 := by
        intro i hi
        have h0 : i ≠ ⟨0, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
        have h1 : i ≠ ⟨1, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
        have h2 : i ≠ ⟨2, by omega⟩ := by intro e; simp [Fin.ext_iff] at e; omega
        simp [p₂, wallExp, basisExp, h0.symm, h2.symm]
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      all_goals
        rw [hL₂_eq, Finset.mem_insert] at hx
        rcases hx with rfl | hx
      · exact hp₂_3
      · exact hw.1 x (Finset.mem_of_mem_erase hx)
      · right; simp [p₂, wallExp, basisExp]
      · exact hw.2.1 x (Finset.mem_of_mem_erase hx)
      · simpa [p₂, wallExp, basisExp] using hkm
      · exact hw.2.2.1 x (Finset.mem_of_mem_erase hx)
      · simp [p₂, wallExp, basisExp]
      · exact hw.2.2.2 x (Finset.mem_of_mem_erase hx)
    have hhp_L₂ : ∀ a ∈ Finset.Ico 1 (n + 1),
        hpCol hn L₂ a = if a = k then hpCol hn L k + 1 else hpCol hn L a := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
      have hp₁_not : ¬ (p₁ ⟨0, by omega⟩ = a ∧ p₁ ⟨1, by omega⟩ = 0) := by
        simp [p₁, wallExp, basisExp]; omega
      have herase : (L.erase p₁).filter (fun x => x ⟨0, by omega⟩ = a ∧ x ⟨1, by omega⟩ = 0) =
          L.filter (fun x => x ⟨0, by omega⟩ = a ∧ x ⟨1, by omega⟩ = 0) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨fun e => hp₁_not (e ▸ h2), h1⟩, h2⟩⟩
      simp only [hpCol, hL₂_eq, Finset.filter_insert, herase]
      by_cases hak : a = k
      · rw [hak]
        have hp2c : p₂ ⟨0, by omega⟩ = k ∧ p₂ ⟨1, by omega⟩ = 0 := by
          simp [p₂, wallExp, basisExp, Fin.ext_iff]
        have hnotm : p₂ ∉ L.filter (fun x => x ⟨0, by omega⟩ = k ∧ x ⟨1, by omega⟩ = 0) :=
          fun h => hp₂_not (Finset.mem_filter.mp h).1
        simp [hp2c, Finset.card_insert_of_notMem hnotm]
      · have hp2c : ¬ (p₂ ⟨0, by omega⟩ = a ∧ p₂ ⟨1, by omega⟩ = 0) := by
          simp [p₂, wallExp, basisExp, Ne.symm hak]
        simp [hp2c, hak]
    have hgap₂ : gap L₂ = G := by
      have hkIco : k ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨hk1, hkm⟩
      have : gap L = gap L₂ + 1 := by
        simp only [gap]
        rw [← Finset.add_sum_erase _ _ hkIco,
          ← Finset.add_sum_erase _ (fun a => hstar r a - hpCol hn L₂ a) hkIco]
        have hrest : ∑ a ∈ (Finset.Ico 1 (n + 1)).erase k, (hstar r a - hpCol hn L₂ a) =
            ∑ a ∈ (Finset.Ico 1 (n + 1)).erase k, (hstar r a - hpCol hn L a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_erase] at ha
          rw [hhp_L₂ a ha.2, if_neg ha.1]
        rw [hrest, hhp_L₂ k hkIco, if_pos rfl]
        omega
      omega
    obtain ⟨L', hL', hm', hw', heq', hj₂⟩ := ih L₂ hL₂_ord hw₂ hm₂ hgap₂
    exact ⟨L', hL', hm', hw', heq', hj₁'.trans hj₂⟩

end Mo484130

theorem OMA.solution : type_of% @OMA.S_mo_484130.main := by
  intro n hn ζ hζ V _ _ _ ρ hne
  open Mo484130 OMA.S_mo_484130 in
  refine connectedSpace_of_joined fun x y => ?_
  let r : ℕ → ℕ := fun k =>
    Module.finrank ℂ
      (LinearMap.ker (ρ (Multiplicative.ofAdd 1) -
        ζ ^ (k : ZMod (n + 1)).val • LinearMap.id))
  have hr : ∀ k < n + 1, r k = _ := fun _ _ => rfl
  obtain ⟨Lx, hLx, hmx, hjx⟩ := joined_to_monomIdeal hn hζ x
  obtain ⟨Lx1, hLx1, hmx1, hwx1, hjx1⟩ := reduce_to_wall hn hζ Lx hLx hmx
  obtain ⟨Lx2, hLx2, hmx2, hwx2, heqx2, hjx2⟩ := balance_wall hn hζ r hr Lx1 hLx1 hwx1 hmx1
  obtain ⟨Ly, hLy, hmy, hjy⟩ := joined_to_monomIdeal hn hζ y
  obtain ⟨Ly1, hLy1, hmy1, hwy1, hjy1⟩ := reduce_to_wall hn hζ Ly hLy hmy
  obtain ⟨Ly2, hLy2, hmy2, hwy2, heqy2, hjy2⟩ := balance_wall hn hζ r hr Ly1 hLy1 hwy1 hmy1
  have hr_x : ∀ k < n + 1, r k = wtCount hn Lx2 (k : ZMod (n + 1)) := fun k hk =>
    (wtCount_eq_of_hasQuotientRep hn hζ hmx2.1 (hasMonomBasis_monomIdeal hLx2) hmx2.2 _).symm
  have hr_y : ∀ k < n + 1, r k = wtCount hn Ly2 (k : ZMod (n + 1)) := fun k hk =>
    (wtCount_eq_of_hasQuotientRep hn hζ hmy2.1 (hasMonomBasis_monomIdeal hLy2) hmy2.2 _).symm
  have hLeq : Lx2 = Ly2 :=
    wall_eq_of_hp_eq_hstar hn hLx2 hLy2 hwx2 hwy2 r hr_x hr_y heqx2 heqy2
  have hpt_eq : (⟨monomIdeal Lx2 hLx2, hmx2⟩ : EquivHilb n ζ ρ) =
      ⟨monomIdeal Ly2 hLy2, hmy2⟩ := by
    subst hLeq; rfl
  have hchain_x : Mo484130.Joined x ⟨monomIdeal Lx2 hLx2, hmx2⟩ :=
    hjx.symm.trans (hjx1.trans hjx2)
  have hchain_y : Mo484130.Joined y ⟨monomIdeal Ly2 hLy2, hmy2⟩ :=
    hjy.symm.trans (hjy1.trans hjy2)
  rw [hpt_eq] at hchain_x
  exact hchain_x.trans hchain_y.symm
