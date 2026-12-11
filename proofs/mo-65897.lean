import OMAStatements.S_mo_65897
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Real.Cardinality

namespace OMA.P_mo_65897

open OMA.S_mo_65897

/-! ### Section 1: Infinite `ℚ`-rank of `ℝ` and `ℝ^m ≃+ ℝ^n` -/

private lemma infinite_of_basis_rat_real {ι : Type*} (b : Module.Basis ι ℚ ℝ) :
    Infinite ι := by
  by_contra hnot
  have hfin : Finite ι := not_infinite_iff_finite.mp hnot
  have hcount_finsupp : Countable (ι →₀ ℚ) := by
    let e : (ι →₀ ℚ) ≃ (ι → ℚ) := Finsupp.equivFunOnFinite
    exact e.countable_iff.mpr inferInstance
  have hcount_real : Countable ℝ := b.repr.toEquiv.countable_iff.mpr hcount_finsupp
  exact not_countable hcount_real

private lemma aleph0_le_rank_rat_real : Cardinal.aleph0 ≤ Module.rank ℚ ℝ := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := infinite_of_basis_rat_real b
  rw [← b.mk_eq_rank'']
  exact Cardinal.aleph0_le_mk _

private noncomputable def realProdEquivReal : (ℝ × ℝ) ≃+ ℝ := by
  have hrank : Module.rank ℚ (ℝ × ℝ) = Module.rank ℚ ℝ := by
    rw [rank_prod', Cardinal.add_eq_self aleph0_le_rank_rat_real]
  exact (LinearEquiv.ofRankEq (ℝ × ℝ) ℝ hrank).toAddEquiv

private noncomputable def finRealEquivReal : ∀ {m : ℕ}, 1 ≤ m → (Fin m → ℝ) ≃+ ℝ
  | 0, hm => absurd hm (by omega)
  | 1, _ => AddEquiv.funUnique (Fin 1) ℝ
  | m + 2, _ =>
    let e_split : (Fin (m + 2) → ℝ) ≃+ ℝ × (Fin (m + 1) → ℝ) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by
          ext <;> simp
        map_add' := fun f g => by
          ext <;> simp }
    (e_split.trans ((AddEquiv.refl ℝ).prodCongr (finRealEquivReal (by omega)))).trans
      realProdEquivReal

private lemma finReal_nonempty_addEquiv (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nonempty ((Fin m → ℝ) ≃+ (Fin n → ℝ)) :=
  ⟨(finRealEquivReal hm).trans (finRealEquivReal hn).symm⟩

/-! ### Section 2: Splitting `AddCircle (1 : ℝ) ≃+ (ℚ / ℤ) × ℝ` and absorbing `ℝ^k` into `T^n` -/

private noncomputable def addCircleEquivQModZProdReal :
    AddCircle (1 : ℝ) ≃+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) × ℝ := by
  have hli : LinearIndepOn ℚ id ({(1 : ℝ)} : Set ℝ) := by
    rw [LinearIndepOn, linearIndependent_iff']
    intro s g hg i hi
    have hsub : s ⊆ {⟨(1 : ℝ), Set.mem_singleton 1⟩} := fun x _ => by
      simp only [Finset.mem_singleton, Subtype.ext_iff]
      exact Set.mem_singleton_iff.mp x.2
    have hi1 : i = ⟨1, Set.mem_singleton 1⟩ := by
      ext
      exact Set.mem_singleton_iff.mp i.2
    have hs_eq : s = {⟨(1 : ℝ), Set.mem_singleton 1⟩} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hi1 ▸ hi))
    subst hs_eq
    simp only [Finset.sum_singleton, id_eq, Rat.smul_def, mul_one, Rat.cast_eq_zero] at hg
    rwa [hi1]
  let b : Module.Basis (hli.extend (Set.subset_univ _)) ℚ ℝ := Module.Basis.extend hli
  have h1_mem : (1 : ℝ) ∈ hli.extend (Set.subset_univ _) :=
    hli.subset_extend (Set.subset_univ _) (Set.mem_singleton 1)
  let i₀ : hli.extend (Set.subset_univ _) := ⟨1, h1_mem⟩
  have hb_i₀ : b i₀ = 1 := by
    simp [b, i₀]
  let W := { i : hli.extend (Set.subset_univ _) // i ≠ i₀ }
  let e_real : ℝ ≃+ ℚ × (W →₀ ℚ) :=
    { toFun := fun x => (b.repr x i₀, Finsupp.subtypeDomain (· ≠ i₀) (b.repr x))
      invFun := fun p => b.repr.symm (Finsupp.single i₀ p.1 + Finsupp.mapDomain Subtype.val p.2)
      left_inv := fun x => by
        apply b.repr.injective
        rw [LinearEquiv.apply_symm_apply]
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [Finsupp.mapDomain_of_notMem_range]
        · have hmem : i = (⟨i, hi⟩ : W).1 := rfl
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi, zero_add, hmem,
            Finsupp.mapDomain_apply Subtype.val_injective, Finsupp.subtypeDomain_apply]
      right_inv := fun ⟨q, f⟩ => by
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        ext
        · simp [Finsupp.mapDomain_of_notMem_range]
        · rename_i w
          rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply,
            Finsupp.single_eq_of_ne w.2, zero_add,
            Finsupp.mapDomain_apply Subtype.val_injective]
      map_add' := fun x y => by
        ext <;> simp }
  have he_one : e_real 1 = (1, 0) := by
    have hrepr1 : b.repr 1 = Finsupp.single i₀ 1 := by
      simpa [hb_i₀] using b.repr_self i₀
    ext
    · simp [e_real, hrepr1]
    · rename_i w
      change Finsupp.subtypeDomain (· ≠ i₀) (b.repr 1) w = 0
      rw [hrepr1, Finsupp.subtypeDomain_apply, Finsupp.single_eq_of_ne w.2]
  have he_zsmul : ∀ z : ℤ, e_real (z • (1 : ℝ)) = (z • (1 : ℚ), 0) := by
    intro z
    rw [map_zsmul, he_one]
    ext <;> simp
  let toQ : ℝ →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) × (W →₀ ℚ) :=
    { toFun := fun x => (QuotientAddGroup.mk (e_real x).1, (e_real x).2)
      map_zero' := by
        simp only [map_zero, Prod.fst_zero, Prod.snd_zero]
        rfl
      map_add' := fun x y => by
        simp only [map_add, Prod.fst_add, Prod.snd_add, QuotientAddGroup.mk_add]
        rfl }
  have hker_le : AddSubgroup.zmultiples (1 : ℝ) ≤ toQ.ker := by
    intro x hx
    rcases hx with ⟨z, rfl⟩
    change toQ (z • (1 : ℝ)) = 0
    refine Prod.ext ?_ ?_
    · change (QuotientAddGroup.mk (e_real (z • (1 : ℝ))).1 :
        ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0
      rw [he_zsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨z, rfl⟩
    · change (e_real (z • (1 : ℝ))).2 = 0
      rw [he_zsmul]
  let fwd : AddCircle (1 : ℝ) →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) × (W →₀ ℚ) :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ)) toQ hker_le
  let invQ : (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) →+ AddCircle (1 : ℝ) :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
        (e_real.symm.toAddMonoidHom.comp (AddMonoidHom.inl ℚ (W →₀ ℚ))))
      (by
        intro q hq
        rcases hq with ⟨z, rfl⟩
        simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
          AddEquiv.coe_toAddMonoidHom, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        have hsymm : e_real.symm (z • (1 : ℚ), 0) = z • (1 : ℝ) := by
          apply e_real.injective
          rw [e_real.apply_symm_apply, he_zsmul]
        rw [hsymm]
        exact ⟨z, rfl⟩)
  let invW : (W →₀ ℚ) →+ AddCircle (1 : ℝ) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (e_real.symm.toAddMonoidHom.comp (AddMonoidHom.inr ℚ (W →₀ ℚ)))
  let bwd : (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) × (W →₀ ℚ) →+ AddCircle (1 : ℝ) :=
    invQ.coprod invW
  let e_quot : AddCircle (1 : ℝ) ≃+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) × (W →₀ ℚ) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        refine QuotientAddGroup.induction_on x fun r => ?_
        change bwd (fwd (QuotientAddGroup.mk r)) = QuotientAddGroup.mk r
        simp only [fwd, bwd, invQ, invW, toQ, QuotientAddGroup.lift_mk,
          AddMonoidHom.coprod_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          QuotientAddGroup.mk'_apply, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← QuotientAddGroup.mk_add, ← map_add]
        have hsum : ((e_real r).1, (0 : W →₀ ℚ)) + (0, (e_real r).2) = e_real r := by
          ext <;> simp
        rw [hsum, e_real.symm_apply_apply]
      right_inv := fun ⟨q, f⟩ => by
        refine QuotientAddGroup.induction_on q fun r => ?_
        simp only [fwd, bwd, invQ, invW, toQ, QuotientAddGroup.lift_mk,
          AddMonoidHom.coprod_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          QuotientAddGroup.mk'_apply, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]
        rw [← QuotientAddGroup.mk_add, ← map_add]
        have hsum : (r, (0 : W →₀ ℚ)) + (0, f) = (r, f) := by
          ext <;> simp
        rw [hsum, QuotientAddGroup.lift_mk]
        change (QuotientAddGroup.mk (e_real (e_real.symm (r, f))).1,
          (e_real (e_real.symm (r, f))).2) = (QuotientAddGroup.mk r, f)
        rw [e_real.apply_symm_apply]
      map_add' := fwd.map_add }
  have hinf_s : Infinite (hli.extend (Set.subset_univ _)) := infinite_of_basis_rat_real b
  have hcard_W : Cardinal.mk W = Cardinal.mk (hli.extend (Set.subset_univ _)) := by
    have hsplit : Option W ≃ hli.extend (Set.subset_univ _) := Equiv.optionSubtypeNe i₀
    have hmk : Cardinal.mk (Option W) = Cardinal.mk (hli.extend (Set.subset_univ _)) :=
      Cardinal.mk_congr hsplit
    rw [Cardinal.mk_option] at hmk
    have hinf_W : Infinite W := by
      by_contra hnot
      have : Finite W := not_infinite_iff_finite.mp hnot
      have : Finite (Option W) := inferInstance
      exact hinf_s.not_finite (Finite.of_equiv (Option W) hsplit)
    rw [Cardinal.add_one_eq (Cardinal.aleph0_le_mk W)] at hmk
    exact hmk
  have hW_equiv_s : Nonempty (W ≃ hli.extend (Set.subset_univ _)) :=
    Cardinal.eq.mp hcard_W
  let eWs : W ≃ hli.extend (Set.subset_univ _) := Classical.choice hW_equiv_s
  let eW_real : (W →₀ ℚ) ≃+ ℝ :=
    ((Finsupp.domLCongr eWs).trans b.repr.symm).toAddEquiv
  exact e_quot.trans ((AddEquiv.refl _).prodCongr eW_real)

private noncomputable def addCircleProdRealEquiv :
    AddCircle (1 : ℝ) × ℝ ≃+ AddCircle (1 : ℝ) :=
  ((addCircleEquivQModZProdReal.prodCongr (AddEquiv.refl ℝ)).trans
    AddEquiv.prodAssoc).trans
    (((AddEquiv.refl _).prodCongr realProdEquivReal).trans addCircleEquivQModZProdReal.symm)

private noncomputable def torusProdRealEquiv {n : ℕ} (hn : 1 ≤ n) :
    (Fin n → AddCircle (1 : ℝ)) × ℝ ≃+ (Fin n → AddCircle (1 : ℝ)) := by
  cases n with
  | zero => omega
  | succ m =>
    let e_split : (Fin (m + 1) → AddCircle (1 : ℝ)) ≃+
        AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by
          ext <;> simp
        map_add' := fun f g => by
          ext <;> simp }
    let e_swap : (AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ))) × ℝ ≃+
        (AddCircle (1 : ℝ) × ℝ) × (Fin m → AddCircle (1 : ℝ)) :=
      { toFun := fun p => ((p.1.1, p.2), p.1.2)
        invFun := fun p => ((p.1.1, p.2), p.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    exact (((e_split.prodCongr (AddEquiv.refl ℝ)).trans e_swap).trans
      (addCircleProdRealEquiv.prodCongr (AddEquiv.refl _))).trans e_split.symm

private noncomputable def torusEquivAbelianLieGroup {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (Fin n → AddCircle (1 : ℝ)) ≃+ AbelianLieGroup n k := by
  by_cases hk : k = 0
  · subst hk
    exact
      { toFun := fun t => (t, Fin.elim0)
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨t, v⟩ => by
          ext i
          · rfl
          · exact Fin.elim0 i
        map_add' := fun _ _ => by
          ext i
          · rfl
          · exact Fin.elim0 i }
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    exact (torusProdRealEquiv hn).symm.trans
      ((AddEquiv.refl _).prodCongr (finRealEquivReal hk1).symm)

/-! ### Section 3: Exact 2-torsion cardinality `2^n` -/

private lemma addCircle_two_torsion_iff (x : AddCircle (1 : ℝ)) :
    x + x = 0 ↔ x = 0 ∨ x = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    constructor
    · intro h
      have hmem : r + r ∈ AddSubgroup.zmultiples (1 : ℝ) := by
        rw [← QuotientAddGroup.eq_zero_iff]
        exact h
      rcases hmem with ⟨m, hm⟩
      simp only [zsmul_eq_mul, mul_one] at hm
      rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
      · left
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨q, ?_⟩
        simp only [zsmul_eq_mul, mul_one]
        have hqR : (m : ℝ) = (q : ℝ) + (q : ℝ) := by exact_mod_cast hq
        linarith
      · right
        rw [QuotientAddGroup.eq]
        refine ⟨-q, ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
        have hqR : (m : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
        linarith
    · rintro (h | h)
      · rw [h, zero_add]
      · rw [h, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
        refine ⟨1, ?_⟩
        norm_num

private lemma addCircle_half_ne_zero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  rcases h with ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have h2 : (2 * m : ℤ) = 1 := by
    have : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma card_two_torsion_abelianLieGroup (n k : ℕ) :
    Nat.card { x : AbelianLieGroup n k // x + x = 0 } = 2 ^ n := by
  let e1 : { x : AddCircle (1 : ℝ) // x + x = 0 } ≃ Bool :=
    { toFun := fun ⟨x, _⟩ => decide (x = 0)
      invFun := fun b => if b then ⟨0, by simp⟩
        else ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)),
          (addCircle_two_torsion_iff _).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases (addCircle_two_torsion_iff x).mp hx with rfl | rfl
        · simp
        · simp only [addCircle_half_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      right_inv := fun b => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, addCircle_half_ne_zero, decide_false]
        · simp }
  let eAll : { x : AbelianLieGroup n k // x + x = 0 } ≃ (Fin n → Bool) :=
    { toFun := fun ⟨⟨t, _⟩, hx⟩ i => e1 ⟨t i, by
        have h1 : t + t = 0 := (Prod.ext_iff.mp hx).1
        exact congrFun h1 i⟩
      invFun := fun b => ⟨(fun i => (e1.symm (b i)).1, 0), by
        ext i
        · exact (e1.symm (b i)).2
        · simp⟩
      left_inv := fun ⟨⟨t, v⟩, hx⟩ => by
        ext i
        · exact congrArg Subtype.val (e1.left_inv ⟨t i, congrFun (Prod.ext_iff.mp hx).1 i⟩)
        · have hv : v i + v i = 0 := congrFun (Prod.ext_iff.mp hx).2 i
          simp only [Pi.zero_apply]
          linarith
      right_inv := fun b => by
        ext i
        exact e1.right_inv (b i) }
  rw [Nat.card_congr eAll, Nat.card_eq_fintype_card]
  simp

/-! ### Section 4: Non-homeomorphism `T^n ≄ₜ T^n × ℝ^k` and full classification -/

private lemma torus_not_homeomorph_abelianLieGroup {n k : ℕ} (_hn : 1 ≤ n) (hk : 1 ≤ k) :
    IsEmpty ((Fin n → AddCircle (1 : ℝ)) ≃ₜ AbelianLieGroup n k) := by
  refine ⟨fun e => ?_⟩
  have hcomp_prod : CompactSpace (AbelianLieGroup n k) :=
    e.compactSpace
  let f : AbelianLieGroup n k → ℝ := fun p => p.2 ⟨0, hk⟩
  have hf_cont : Continuous f := (continuous_apply (⟨0, hk⟩ : Fin k)).comp continuous_snd
  have hf_surj : Function.Surjective f := fun r =>
    ⟨(0, fun _ => r), rfl⟩
  have hcomp_real : IsCompact (Set.univ : Set ℝ) := by
    rw [← hf_surj.range_eq, ← Set.image_univ]
    exact isCompact_univ.image hf_cont
  have hbdd : Bornology.IsBounded (Set.univ : Set ℝ) := hcomp_real.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
  have hmem : max R 0 + 1 ∈ Metric.closedBall (0 : ℝ) R := hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  have hpos : 0 ≤ max R 0 + 1 := by positivity
  rw [abs_of_nonneg hpos] at hmem
  linarith [le_max_left R 0]

private lemma abelianLieGroup_addEquiv_iff (n₁ k₁ n₂ k₂ : ℕ)
    (h1 : 1 ≤ n₁ + k₁) (h2 : 1 ≤ n₂ + k₂) :
    Nonempty (AbelianLieGroup n₁ k₁ ≃+ AbelianLieGroup n₂ k₂) ↔ n₁ = n₂ := by
  constructor
  · rintro ⟨e⟩
    have e2 : { x : AbelianLieGroup n₁ k₁ // x + x = 0 } ≃
        { y : AbelianLieGroup n₂ k₂ // y + y = 0 } :=
      { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [← map_add, hx, map_zero]⟩
        invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by rw [← map_add, hy, map_zero]⟩
        left_inv := fun ⟨x, _⟩ => by simp
        right_inv := fun ⟨y, _⟩ => by simp }
    have hcard : (2 : ℕ) ^ n₁ = 2 ^ n₂ := by
      rw [← card_two_torsion_abelianLieGroup n₁ k₁,
          ← card_two_torsion_abelianLieGroup n₂ k₂]
      exact Nat.card_congr e2
    exact Nat.pow_right_injective (by norm_num : 1 < 2) hcard
  · rintro rfl
    by_cases hn : n₁ = 0
    · subst hn
      have hk1 : 1 ≤ k₁ := by omega
      have hk2 : 1 ≤ k₂ := by omega
      let e_triv : ∀ k : ℕ, AbelianLieGroup 0 k ≃+ (Fin k → ℝ) := fun k =>
        { toFun := fun p => p.2
          invFun := fun v => (Fin.elim0, v)
          left_inv := fun ⟨t, v⟩ => by
            ext i
            · exact Fin.elim0 i
            · rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl }
      exact ⟨((e_triv k₁).trans (finRealEquivReal hk1)).trans
        ((finRealEquivReal hk2).symm.trans (e_triv k₂).symm)⟩
    · have hn1 : 1 ≤ n₁ := Nat.pos_of_ne_zero hn
      exact ⟨(torusEquivAbelianLieGroup hn1 k₁).symm.trans (torusEquivAbelianLieGroup hn1 k₂)⟩

end OMA.P_mo_65897

theorem OMA.solution : type_of% @OMA.S_mo_65897.main :=
  ⟨fun m n hm hn => OMA.P_mo_65897.finReal_nonempty_addEquiv m n hm hn,
   fun n k => OMA.P_mo_65897.card_two_torsion_abelianLieGroup n k,
   fun _ k hn hk =>
     ⟨⟨OMA.P_mo_65897.torusEquivAbelianLieGroup hn k⟩,
      OMA.P_mo_65897.torus_not_homeomorph_abelianLieGroup hn hk⟩,
   fun n₁ k₁ n₂ k₂ h1 h2 => OMA.P_mo_65897.abelianLieGroup_addEquiv_iff n₁ k₁ n₂ k₂ h1 h2⟩
