import OMAStatements.S_mo_326337

namespace OMA.IsotropyProof

open CategoryTheory hiding Arrow
open Set Function OMA.S_mo_326337
open scoped BigOperators

universe u v w z

private def IsRep {A : Type w} {H : Type z} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Submodule ℂ (A → ℂ))
    (convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)) (involution : (A → ℂ) → (A → ℂ))
    (iNorm : (A → ℂ) → ℝ) (ρ : (A → ℂ) → (H →L[ℂ] H)) : Prop :=
  (∀ g ∈ S, ∀ h ∈ S, ρ (g + h) = ρ g + ρ h) ∧
  (∀ c : ℂ, ∀ g ∈ S, ρ (c • g) = c • ρ g) ∧
  (∀ g ∈ S, ∀ h ∈ S, ρ (convolution g h) = (ρ g).comp (ρ h)) ∧
  (∀ g ∈ S, ρ (involution g) = (ρ g).adjoint) ∧
  (∀ g ∈ S, ‖ρ g‖ ≤ iNorm g)

private def q0 {A : Type w} (S : Submodule ℂ (A → ℂ))
    (convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)) (involution : (A → ℂ) → (A → ℂ))
    (iNorm : (A → ℂ) → ℝ) (f : A → ℂ) : Set ℝ :=
  {r | ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (ρ : (A → ℂ) → (H →L[ℂ] H)),
      IsRep S convolution involution iNorm ρ ∧ r = ‖ρ f‖}

private lemma q1 {A : Type w} (S : Submodule ℂ (A → ℂ))
    (convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)) (involution : (A → ℂ) → (A → ℂ))
    (iNorm : (A → ℂ) → ℝ) (f : A → ℂ) :
    fullNorm S convolution involution iNorm f = sSup (q0 S convolution involution iNorm f) := by
  simp only [fullNorm, q0, IsRep, and_assoc]

private lemma q2 {A : Type w} {S : Submodule ℂ (A → ℂ)}
    {convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)} {involution : (A → ℂ) → (A → ℂ)}
    {iNorm : (A → ℂ) → ℝ} {f : A → ℂ} (hf : f ∈ S) :
    BddAbove (q0 S convolution involution iNorm f) := by
  refine ⟨iNorm f, ?_⟩
  rintro r ⟨H, hn, hi, hc, ρ, hρ, rfl⟩
  exact hρ.2.2.2.2 f hf

private lemma q3 {A : Type w} (S : Submodule ℂ (A → ℂ))
    (convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)) (involution : (A → ℂ) → (A → ℂ))
    (iNorm : (A → ℂ) → ℝ) (f : A → ℂ) :
    0 ≤ sSup (q0 S convolution involution iNorm f) := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨H, hn, hi, hc, ρ, _, rfl⟩
  exact norm_nonneg _

section Groupoid

variable {X : Type u} [Groupoid.{v} X] [TopologicalSpace X] [TopologicalSpace (Arrow X)]

private abbrev q4 (x : X) {H : Type z} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)) :=
  IsRep (finiteFunctions (Isotropy x)) (isotropyConvolution x)
    (isotropyInvolution x) (fun h => ∑ᶠ a, ‖h a‖) ρ

private abbrev q5 {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ρ : (Arrow X → ℂ) → (K →L[ℂ] K)) :=
  IsRep (compactFunctions (Arrow X)) arrowConvolution arrowInvolution arrowINorm ρ

end Groupoid

private noncomputable def q6 {A : Type w} {I : Type z} (s : A → I) (f : A → ℂ)
    (i : I) : ℝ := ∑ᶠ g : {g // s g = i}, ‖f g‖

private def q7 {A : Type w} {I : Type z} (s : A → I) (f : A → ℂ) : Prop :=
  (∀ i, (support (fun g : {g // s g = i} => f g)).Finite) ∧
    ∃ C : ℝ, ∀ i, q6 s f i ≤ C

private lemma q8 {A : Type w} {I : Type z} [TopologicalSpace A]
    [TopologicalSpace I] {s : A → I} (hs : IsLocalHomeomorph s) {f : A → ℂ}
    {U : Set A} (hc : Continuous (fun a : U => f a))
    (hk : HasCompactSupport (fun a : U => f a)) (hz : ∀ a ∉ U, f a = 0) :
    q7 s f := by
  classical
  let V (a : A) : Set A := (hs.localInverseAt a).target
  have ho (a : A) : IsOpen (V a) := (hs.localInverseAt a).open_target
  have hv (a : A) : a ∈ V a := hs.self_mem_localInverseAt_target (x := a)
  have hi (a : A) : InjOn s (V a) := hs.injOn_localInverseAt_target (x := a)
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover
    (fun a : U => Subtype.val ⁻¹' V a) (fun a => (ho a).preimage continuous_subtype_val)
    (fun a _ => mem_iUnion.2 ⟨a, hv a⟩)
  obtain ⟨M, hM⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hk.norm
  have hcover (i : I) (g : support (fun g : {g // s g = i} => f g)) :
      ∃ a : t, g.1.1 ∈ V a.1 := by
    have hg : f g.1.1 ≠ 0 := g.2
    have hgU : g.1.1 ∈ U := by
      by_contra hu
      exact hg (hz _ hu)
    have hm := ht (subset_closure (s := support (fun a : U => f a))
      (show (⟨g.1.1, hgU⟩ : U) ∈ support (fun a : U => f a) from hg))
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    obtain ⟨hat, hga⟩ := mem_iUnion.1 ha
    exact ⟨⟨a, hat⟩, hga⟩
  let pick (i : I) (g : support (fun g : {g // s g = i} => f g)) : t :=
    (hcover i g).choose
  have hp (i : I) : Injective (pick i) := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact hi (pick i a).1 (hcover i a).choose_spec
      (hab.symm ▸ (hcover i b).choose_spec) (a.1.2.trans b.1.2.symm)
  have hf (i : I) : (support (fun g : {g // s g = i} => f g)).Finite := by
    letI := Finite.of_injective (pick i) (hp i)
    exact Set.toFinite _
  refine ⟨hf, (t.card : ℝ) * max M 0, fun i => ?_⟩
  let S := hf i
  have hnorm : support (fun g : {g // s g = i} => ‖f g‖) = support
      (fun g : {g // s g = i} => f g) := by
    ext g
    simp [Function.mem_support]
  have hcard : S.toFinset.card ≤ t.card := by
    let q (g : S.toFinset) : t := pick i ⟨g.1, S.mem_toFinset.mp g.2⟩
    have hq : Injective q := fun a b hab =>
      Subtype.ext (congrArg (fun g : support (fun g : {g // s g = i} => f g) => g.1)
        (hp i hab))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective q hq
  rw [q6, finsum_eq_sum_of_support_subset _ (s := S.toFinset) (by
    rw [hnorm]
    intro a ha
    exact S.mem_toFinset.mpr ha)]
  calc
    _ ≤ ∑ _g ∈ S.toFinset, max M 0 := by
      apply Finset.sum_le_sum
      intro g hg
      have hne : f g.1 ≠ 0 := S.mem_toFinset.mp hg
      have hgU : g.1 ∈ U := by
        by_contra hu
        exact hne (hz _ hu)
      exact (hM (mem_range_self (⟨g.1, hgU⟩ : U))).trans (le_max_left _ _)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_max_right _ _)

private lemma q9 {A : Type w} {I : Type z} [TopologicalSpace A]
    [TopologicalSpace I] {s : A → I} (hs : IsLocalHomeomorph s)
    {f : A → ℂ} (hf : f ∈ compactFunctions A) : q7 s f := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, _, _, hc, hk, hz⟩ := hf
    exact q8 hs hc hk hz
  | zero =>
    exact ⟨by simp, 0, by simp [q6]⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨hff, C, hC⟩ := ihf
    obtain ⟨hfg, D, hD⟩ := ihg
    refine ⟨fun i => ((hff i).union (hfg i)).subset ?_, C + D, fun i => ?_⟩
    · exact support_add (fun a : {a // s a = i} => f a) (fun a : {a // s a = i} => g a)
    · let F := fun a : {a // s a = i} => ‖f a‖
      let G := fun a : {a // s a = i} => ‖g a‖
      have hF : (support F).Finite := by simpa [F, support] using hff i
      have hG : (support G).Finite := by simpa [G, support] using hfg i
      have hfg' : (support (fun a : {a // s a = i} => ‖(f + g) a‖)).Finite := by
        apply ((hff i).union (hfg i)).subset
        intro a ha
        simp only [mem_union, mem_support]
        by_contra! h
        exact ha (by simp [h.1, h.2])
      calc
        _ ≤ ∑ᶠ a, (F + G) a :=
          finsum_le_finsum' hfg' ((hF.union hG).subset (support_add F G))
            (fun a => norm_add_le (f a) (g a))
        _ = q6 s f i + q6 s g i := finsum_add_distrib hF hG
        _ ≤ _ := add_le_add (hC i) (hD i)
  | smul c f _ ih =>
    obtain ⟨hff, C, hC⟩ := ih
    refine ⟨fun i => (hff i).subset ?_, ‖c‖ * C, fun i => ?_⟩
    · intro a ha hzero
      exact ha (by simp [hzero])
    · simp only [q6, Pi.smul_apply, smul_eq_mul, norm_mul]
      rw [← mul_finsum (fun a : {a // s a = i} => ‖f a‖) ‖c‖]
      exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg c)

section Schur

variable {J : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private abbrev qa (J : Type u) (H : Type v) [NormedAddCommGroup H] :=
  lp (fun _ : J => H) 2

private structure SchurBound (B : J → J → H →L[ℂ] H) (C : ℝ) where
  weight : J → J → ℝ
  nn (i j : J) : 0 ≤ weight i j
  norm_le (i j : J) : ‖B i j‖ ≤ weight i j
  rowFinite (i : J) : (support (weight i)).Finite
  colFinite (j : J) : (support (fun i => weight i j)).Finite
  row_le (i : J) : ∑ᶠ j, weight i j ≤ C
  col_le (j : J) : ∑ᶠ i, weight i j ≤ C
  bound_nn : 0 ≤ C

private noncomputable def qb (B : J → J → H →L[ℂ] H) (ξ : qa J H) (i : J) : H :=
  ∑ᶠ j, B i j (ξ j)

private lemma qc {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) (ξ : qa J H) (i : J) :
    support (fun j => B i j (ξ j)) ⊆ support (h.weight i) := by
  intro j hj
  contrapose! hj
  have hz : B i j = 0 := norm_le_zero_iff.mp ((h.norm_le i j).trans_eq (notMem_support.mp hj))
  simp [hz]

private lemma qd {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) (ξ : qa J H) (i : J) (s : Finset J)
    (hs : support (h.weight i) ⊆ s) :
    ‖qb B ξ i‖ ^ 2 ≤ C * ∑ j ∈ s, h.weight i j * ‖ξ j‖ ^ 2 := by
  classical
  rw [qb, finsum_eq_sum_of_support_subset _ ((qc h ξ i).trans hs)]
  have hb : ‖∑ j ∈ s, B i j (ξ j)‖ ≤ ∑ j ∈ s, h.weight i j * ‖ξ j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      ((B i j).le_opNorm (ξ j)).trans
        (mul_le_mul_of_nonneg_right (h.norm_le i j) (norm_nonneg _)))
  calc
    _ ≤ (∑ j ∈ s, h.weight i j * ‖ξ j‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hb _
    _ ≤ (∑ j ∈ s, h.weight i j) * ∑ j ∈ s, h.weight i j * ‖ξ j‖ ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun j _ => h.nn i j)
      · exact fun j _ => mul_nonneg (h.nn i j) (sq_nonneg _)
      · intro j _
        rw [mul_pow]
        ring_nf
        exact le_rfl
    _ ≤ _ := by
      rw [← finsum_eq_sum_of_support_subset _ hs]
      exact mul_le_mul_of_nonneg_right (h.row_le i) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (h.nn i j) (sq_nonneg _))

private lemma qe {f : J → ℝ} (hf : (support f).Finite)
    (hn : ∀ j, 0 ≤ f j) (s : Finset J) : ∑ j ∈ s, f j ≤ ∑ᶠ j, f j := by
  classical
  let S := s ∪ hf.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := S)
    (by
      intro j hj
      exact Finset.mem_union_right _ (hf.mem_toFinset.mpr hj))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun j _ _ => hn j

private lemma qf {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) (ξ : qa J H) (s : Finset J) :
    ∑ i ∈ s, ‖qb B ξ i‖ ^ 2 ≤ (C * ‖ξ‖) ^ 2 := by
  classical
  let t := s.biUnion fun i => (h.rowFinite i).toFinset
  have hsum : ∑ j ∈ t, ‖ξ j‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) ξ t
  calc
    _ ≤ ∑ i ∈ s, C * ∑ j ∈ t, h.weight i j * ‖ξ j‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => qd h ξ i t ?_
      intro j hj
      exact Finset.mem_biUnion.mpr ⟨i, hi, (h.rowFinite i).mem_toFinset.mpr hj⟩
    _ = C * ∑ j ∈ t, (∑ i ∈ s, h.weight i j) * ‖ξ j‖ ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ C * ∑ j ∈ t, C * ‖ξ j‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ h.bound_nn
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (qe (h.colFinite j) (fun i => h.nn i j) s).trans (h.col_le j)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_pow]
      calc
        _ ≤ C * (C * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum h.bound_nn) h.bound_nn
        _ = _ := by ring

private noncomputable def qg {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) : qa J H →L[ℂ] qa J H := by
  classical
  let L : qa J H →ₗ[ℂ] qa J H :=
    { toFun := fun ξ => ⟨qb B ξ, memℓp_gen' (p := 2) (C := (C * ‖ξ‖)^2) (by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using qf h ξ)⟩
      map_add' := by
        intro ξ η
        apply Subtype.ext
        funext i
        change qb B (ξ + η) i = qb B ξ i + qb B η i
        have hfin (ζ : qa J H) :=
          (h.rowFinite i).subset (qc h ζ i)
        simpa only [qb, lp.coeFn_add, Pi.add_apply, map_add] using
          (finsum_add_distrib (hfin ξ) (hfin η))
      map_smul' := by
        intro c ξ
        apply Subtype.ext
        funext i
        change qb B (c • ξ) i = c • qb B ξ i
        simp only [qb, lp.coeFn_smul, Pi.smul_apply, map_smul]
        exact (smul_finsum' c ((h.rowFinite i).subset (qc h ξ i))).symm }
  exact L.mkContinuous C fun ξ => lp.norm_le_of_forall_sum_le (by norm_num)
    (mul_nonneg h.bound_nn (norm_nonneg _)) (by
      simpa [L, ENNReal.toReal_ofNat, Real.rpow_two] using qf h ξ)

private lemma qh {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) (ξ : qa J H) (i : J) :
    qg h ξ i = qb B ξ i := by
  rfl

private lemma qi {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) : ‖qg h‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.bound_nn
  intro ξ
  apply lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg h.bound_nn (norm_nonneg _))
  simpa only [qh, ENNReal.toReal_ofNat, Real.rpow_two] using qf h ξ

private lemma qj [DecidableEq J] (B : J → J → H →L[ℂ] H) (i j : J) (a : H) :
    qb B (lp.single 2 j a) i = B i j a := by
  rw [qb, finsum_eq_single _ j]
  · rw [lp.single_apply_self]
  · intro k hk
    rw [lp.single_apply_ne _ _ _ hk, map_zero]

private lemma qk [DecidableEq J] {T S : qa J H →L[ℂ] qa J H}
    (h : ∀ i j (a : H), T (lp.single 2 j a) i = S (lp.single 2 j a) i) : T = S := by
  apply lp.ext_continuousLinearMap (by simp)
  intro j
  apply ContinuousLinearMap.ext
  intro a
  apply Subtype.ext
  funext i
  simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply] using h i j a

end Schur

section Orbit

variable {X : Type u} [Groupoid.{v} X]

private abbrev ql (x : X) := {y : X // Nonempty (x ⟶ y)}

private def qm (x : X) : ql x := ⟨x, ⟨𝟙 x⟩⟩

private noncomputable def qn {x : X} (i : ql x) : x ⟶ i.1 := by
  classical
  exact if h : i.1 = x then eqToHom h.symm else Classical.choice i.2

private lemma qo (x : X) : qn (qm x) = 𝟙 x := by
  unfold qn
  rw [dif_pos (show (qm x).1 = x from rfl)]
  rfl

private noncomputable def qp {x : X} (j i : ql x) :
    Isotropy x ≃ (j.1 ⟶ i.1) where
  toFun a := inv (qn j) ≫ a ≫ qn i
  invFun g := qn j ≫ g ≫ inv (qn i)
  left_inv a := by simp [Category.assoc]
  right_inv g := by simp [Category.assoc]

private noncomputable def qq {x : X} (i j : ql x) (a : Isotropy x) : Arrow X :=
  ⟨j.1, i.1, qp j i a⟩

private lemma qr {x : X} (a : Isotropy x) :
    qq (qm x) (qm x) a = ⟨x, x, a⟩ := by
  simp only [qq, qp, Equiv.coe_fn_mk, qo]
  simp [qm]

private lemma qs {x : X} (i j : ql x) (a : Isotropy x) :
    inverseArrow (qq i j a) = qq j i (Groupoid.inv a) := by
  simp [inverseArrow, qq, qp, Groupoid.inv_eq_inv, Category.assoc]

private noncomputable def qt {x : X} (f : Arrow X → ℂ)
    (i j : ql x) : Isotropy x → ℂ := fun a => f (qq i j a)

private lemma qu : Involutive (inverseArrow (X := X)) := by
  rintro ⟨a, b, g⟩
  simp [inverseArrow, Groupoid.inv_eq_inv]

private noncomputable def qv [TopologicalSpace X] [TopologicalSpace (Arrow X)]
    (he : IsEtale (X := X)) : Arrow X ≃ₜ Arrow X where
  toEquiv := qu.toPerm _
  continuous_toFun := he.continuous_inverse
  continuous_invFun := he.continuous_inverse

private lemma qw [TopologicalSpace X] [TopologicalSpace (Arrow X)]
    (he : IsEtale (X := X)) : IsLocalHomeomorph (fun g : Arrow X => g.2.1) :=
  he.source_local_homeomorph.comp (qv he).isLocalHomeomorph

private noncomputable def qx {x : X} (j : ql x) :
    (ql x × Isotropy x) ≃ {g : Arrow X // g.1 = j.1} := by
  refine Equiv.ofBijective (fun p => ⟨qq p.1 j p.2, rfl⟩) ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨k, b⟩ h
    have h' := congrArg Subtype.val h
    have hik : i = k := Subtype.ext (congrArg (fun g : Arrow X => g.2.1) h')
    subst k
    have hab : a = b := (qp j i).injective (by simpa [qq] using h')
    subst b
    rfl
  · rintro ⟨⟨y, z, g⟩, hg⟩
    change y = j.1 at hg
    subst y
    let i : ql x := ⟨z, ⟨qn j ≫ g⟩⟩
    refine ⟨(i, (qp j i).symm g), ?_⟩
    apply Subtype.ext
    change (⟨j.1, i.1, qp j i ((qp j i).symm g)⟩ : Arrow X) = ⟨j.1, z, g⟩
    rw [Equiv.apply_symm_apply]

private lemma qy {x : X} (j : ql x) (p : ql x × Isotropy x) :
    (qx j p).1 = qq p.1 j p.2 := rfl

private noncomputable def qz {x : X} (i : ql x) :
    (ql x × Isotropy x) ≃ {g : Arrow X // g.2.1 = i.1} :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.mk ((fun a : Isotropy x => Groupoid.inv a)) Groupoid.inv
      (fun a => by simp [Groupoid.inv_eq_inv]) (fun a => by simp [Groupoid.inv_eq_inv]))).trans
    ((qx i).trans {
      toFun := fun g => ⟨inverseArrow g.1, g.2⟩
      invFun := fun g => ⟨inverseArrow g.1, g.2⟩
      left_inv := fun g => Subtype.ext (qu g.1)
      right_inv := fun g => Subtype.ext (qu g.1) })

private lemma qA {x : X} (i : ql x) (p : ql x × Isotropy x) :
    (qz i p).1 = qq i p.1 p.2 := by
  change inverseArrow (qq p.1 i (Groupoid.inv p.2)) = _
  rw [qs]
  simp [Groupoid.inv_eq_inv]

private noncomputable def qB {y z : X} (g : y ⟶ z) (b : {a : Arrow X // a.1 = y}) :
    {p : Composable X // multiplyArrows p = ⟨y, z, g⟩} := by
  obtain ⟨⟨s, m, h⟩, hb⟩ := b
  change s = y at hb
  subst s
  exact ⟨⟨(⟨m, z, inv h ≫ g⟩, ⟨y, m, h⟩), rfl⟩, by
    simp [multiplyArrows, Category.assoc]⟩

private lemma qC {y z : X} (g : y ⟶ z) (b : {a : Arrow X // a.1 = y}) :
    (qB g b).1.1.2 = b.1 := by
  obtain ⟨⟨s, m, h⟩, hb⟩ := b
  change s = y at hb
  subst s
  rfl

private noncomputable def qD {y z : X} (g : y ⟶ z) :
    {a : Arrow X // a.1 = y} ≃ {p : Composable X // multiplyArrows p = ⟨y, z, g⟩} := by
  refine Equiv.ofBijective (qB g) ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    simpa only [qC] using congrArg (fun p : {p : Composable X // multiplyArrows p = ⟨y, z, g⟩} =>
      p.1.1.2) hab
  · rintro ⟨⟨⟨⟨s, t, l⟩, ⟨r, m, h⟩⟩, hm⟩, hp⟩
    change m = s at hm
    subst s
    change (⟨r, t, h ≫ l⟩ : Arrow X) = ⟨y, z, g⟩ at hp
    have hy := congrArg (fun a : Arrow X => a.1) hp
    have hz := congrArg (fun a : Arrow X => a.2.1) hp
    change r = y at hy
    change t = z at hz
    subst r
    subst t
    have hcomp : h ≫ l = g := by simpa using hp
    have hl : inv h ≫ g = l := by rw [← hcomp]; simp [Category.assoc]
    refine ⟨⟨⟨y, m, h⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change ((⟨m, z, inv h ≫ g⟩, ⟨y, m, h⟩) : Arrow X × Arrow X) =
      (⟨m, z, l⟩, ⟨y, m, h⟩)
    rw [hl]

private noncomputable def qE {x : X} (a : Isotropy x) :
    Isotropy x ≃ {p : Isotropy x × Isotropy x // p.2 ≫ p.1 = a} where
  toFun b := ⟨(inv b ≫ a, b), by simp [Category.assoc]⟩
  invFun p := p.1.2
  left_inv b := rfl
  right_inv := by
    rintro ⟨⟨c, b⟩, h⟩
    apply Subtype.ext
    change (inv b ≫ a, b) = (c, b)
    rw [← h]
    simp [Category.assoc]

private lemma qF {x : X} (i j k : ql x) (a b : Isotropy x) :
    (qD (qp j i a) (qx j (k, b))).1.1.1 =
      qq i k (inv b ≫ a) := by
  change (⟨k.1, i.1, inv (qp j k b) ≫ qp j i a⟩ : Arrow X) = _
  simp [qq, qp, Category.assoc]

end Orbit

private lemma qG {A : Type w} {f : A → ℂ} :
    f ∈ finiteFunctions A ↔ (support f).Finite := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.hasFiniteSupport
  · intro hf
    exact ⟨Finsupp.ofSupportFinite f hf, rfl⟩

private lemma qH {A : Type w} {B : Type z} {f : B → ℂ}
    (hf : (support f).Finite) {e : A → B} (he : Injective e) :
    (support (fun a => f (e a))).Finite :=
  hf.preimage he.injOn

section OrbitMatrix

variable {X : Type u} [Groupoid.{v} X] [TopologicalSpace X] [TopologicalSpace (Arrow X)]
variable {x : X}

private lemma qI (he : IsEtale (X := X)) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) (x : X) :
    restrictToIsotropy x f ∈ finiteFunctions (Isotropy x) := by
  let e (a : Isotropy x) : {g : Arrow X // g.1 = x} := ⟨⟨x, x, a⟩, rfl⟩
  have hinj : Injective e := by
    intro a b hab
    have hab' := congrArg (fun g : {g : Arrow X // g.1 = x} => g.1) hab
    simpa [e] using hab'
  apply qG.mpr
  exact qH ((q9 he.source_local_homeomorph hf).1 x) hinj

private lemma qJ (he : IsEtale (X := X)) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) (i : ql x) :
    (support (fun p : ql x × Isotropy x => qt f i p.1 p.2)).Finite := by
  have ht := (q9 (qw he) hf).1 i.1
  simpa only [qA, qt] using
    qH ht (qz i).injective

private lemma qK (he : IsEtale (X := X)) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) (j : ql x) :
    (support (fun p : ql x × Isotropy x => qt f p.1 j p.2)).Finite := by
  have hs := (q9 he.source_local_homeomorph hf).1 j.1
  simpa only [qy, qt] using
    qH hs (qx j).injective

private lemma qL (he : IsEtale (X := X)) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) (i j : ql x) :
    qt f i j ∈ finiteFunctions (Isotropy x) :=
  qG.mpr <|
    qH (qJ he hf i) (e := fun a : Isotropy x => (j, a))
      (fun _ _ h => congrArg Prod.snd h)

private noncomputable def qM (f : Arrow X → ℂ) (i j : ql x) : ℝ :=
  ∑ᶠ b, ‖qt f i j b‖

private lemma qN {A : Type w} {B : Type z} {M : Type*} [AddCommMonoid M]
    (g : A × B → M) :
    support (fun a => ∑ᶠ b, g (a, b)) ⊆ Prod.fst '' support g := by
  intro a ha
  by_contra hn
  apply ha
  have hz (b : B) : g (a, b) = 0 := by
    by_contra h
    exact hn ⟨(a, b), h, rfl⟩
  simp [hz]

private lemma qO {A : Type w} {I : Type z} {s : A → I} {f : A → ℂ}
    (h : q7 s f) : BddAbove (range (q6 s f)) := by
  obtain ⟨_, C, hC⟩ := h
  exact ⟨C, forall_mem_range.mpr hC⟩

private lemma qP (f : Arrow X → ℂ) : 0 ≤ arrowINorm f := by
  apply le_max_of_le_left
  exact Real.iSup_nonneg fun _ => finsum_nonneg fun _ => norm_nonneg _

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def qQ (ρ : (Isotropy x → ℂ) → (H →L[ℂ] H))
    (f : Arrow X → ℂ) (i j : ql x) : H →L[ℂ] H :=
  ρ (qt f i j)

private noncomputable def qR (he : IsEtale (X := X))
    {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} (hρ : q4 x ρ)
    {f : Arrow X → ℂ} (hf : f ∈ compactFunctions (Arrow X)) :
    SchurBound (qQ ρ f) (arrowINorm f) where
  weight := qM f
  nn _ _ := finsum_nonneg fun _ => norm_nonneg _
  norm_le i j := hρ.2.2.2.2 _ (qL he hf i j)
  rowFinite i := by
    let F (p : ql x × Isotropy x) := ‖qt f i p.1 p.2‖
    have hF : (support F).Finite := by simpa [F, support] using qJ he hf i
    exact (hF.image Prod.fst).subset (qN F)
  colFinite j := by
    let F (p : ql x × Isotropy x) := ‖qt f p.1 j p.2‖
    have hF : (support F).Finite := by simpa [F, support] using qK he hf j
    exact (hF.image Prod.fst).subset (qN F)
  row_le i := by
    let F (p : ql x × Isotropy x) := ‖qt f i p.1 p.2‖
    have hF : (support F).Finite := by simpa [F, support] using qJ he hf i
    change (∑ᶠ j, ∑ᶠ b, F (j, b)) ≤ _
    rw [← finsum_curry F hF]
    have hs := q9 (qw he) hf
    have hsum : (∑ᶠ p, F p) = q6 (fun g : Arrow X => g.2.1) f i.1 := by
      simpa only [F, qt, qA, q6] using
        (finsum_comp_equiv (qz i) (f := fun a => ‖f a.1‖))
    rw [hsum]
    exact (le_ciSup (qO hs) i.1).trans (le_max_right _ _)
  col_le j := by
    let F (p : ql x × Isotropy x) := ‖qt f p.1 j p.2‖
    have hF : (support F).Finite := by simpa [F, support] using qK he hf j
    change (∑ᶠ i, ∑ᶠ b, F (i, b)) ≤ _
    rw [← finsum_curry F hF]
    have hs := q9 he.source_local_homeomorph hf
    have hsum : (∑ᶠ p, F p) = q6 (fun g : Arrow X => g.1) f j.1 := by
      simpa only [F, qt, qy, q6] using
        (finsum_comp_equiv (qx j) (f := fun a => ‖f a.1‖))
    rw [hsum]
    exact (le_ciSup (qO hs) j.1).trans (le_max_left _ _)
  bound_nn := qP f

end OrbitMatrix

section OrbitAlgebra

variable {X : Type u} [Groupoid.{v} X] {x : X}

private lemma qS (f : Arrow X → ℂ) (i j : ql x) :
    qt (arrowInvolution f) i j = isotropyInvolution x (qt f j i) := by
  funext a
  simp only [qt, arrowInvolution, isotropyInvolution, qs]

private lemma qT (f : Arrow X → ℂ) :
    qt f (qm x) (qm x) = restrictToIsotropy x f := by
  funext a
  simp only [qt, restrictToIsotropy, qr]

private lemma qU {f : Arrow X → ℂ} {k j : ql x}
    (h : k ∉ Prod.fst '' support (fun p : ql x × Isotropy x => qt f p.1 j p.2)) :
    qt f k j = 0 := by
  funext b
  by_contra hb
  exact h ⟨(k, b), hb, rfl⟩

private lemma qV (f g : Arrow X → ℂ) (i j : ql x)
    (hg : (support (fun p : ql x × Isotropy x => qt g p.1 j p.2)).Finite)
    (t : Finset (ql x))
    (ht : Prod.fst '' support (fun p : ql x × Isotropy x => qt g p.1 j p.2) ⊆ t) :
    qt (arrowConvolution f g) i j =
      ∑ k ∈ t, isotropyConvolution x (qt f i k) (qt g k j) := by
  classical
  funext a
  let F (p : ql x × Isotropy x) :=
    qt f i p.1 (inv p.2 ≫ a) * qt g p.1 j p.2
  have hF : (support F).Finite := hg.subset fun p hp hpz => hp (by simp [F, hpz])
  have hsum : qt (arrowConvolution f g) i j a = ∑ᶠ p, F p := by
    change arrowConvolution f g ⟨j.1, i.1, qp j i a⟩ = _
    rw [arrowConvolution,
      ← finsum_comp_equiv ((qx j).trans (qD (qp j i a)))]
    apply finsum_congr
    rintro ⟨k, b⟩
    have hr := qC (qp j i a) (qx j (k, b))
    change (qD (qp j i a) (qx j (k, b))).1.1.2 =
      qq k j b at hr
    simp only [Equiv.trans_apply, qF, hr, F, qt]
  rw [hsum, finsum_curry F hF, finsum_eq_sum_of_support_subset _ (s := t)]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [isotropyConvolution, ← finsum_comp_equiv (qE a)]
    rfl
  · refine (qN F).trans ?_
    rintro k ⟨p, hp, rfl⟩
    exact ht ⟨p, fun hz => hp (by simp [F, hz]), rfl⟩

private lemma qW {f g : Isotropy x → ℂ}
    (hf : f ∈ finiteFunctions (Isotropy x)) (hg : g ∈ finiteFunctions (Isotropy x)) :
    isotropyConvolution x f g ∈ finiteFunctions (Isotropy x) := by
  apply qG.mpr
  apply (((qG.mp hf).prod (qG.mp hg)).image
    (fun p : Isotropy x × Isotropy x => p.2 ≫ p.1)).subset
  intro a ha
  by_contra hn
  apply ha
  unfold isotropyConvolution
  have hz (p : {p : Isotropy x × Isotropy x // p.2 ≫ p.1 = a}) :
      f p.1.1 * g p.1.2 = 0 := by
    by_contra hp
    exact hn ⟨p.1, mul_ne_zero_iff.mp hp, p.2⟩
  simp [hz]

end OrbitAlgebra

section RepresentationAlgebra

variable {A : Type w} {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Submodule ℂ (A → ℂ)}
    {conv : (A → ℂ) → (A → ℂ) → (A → ℂ)} {starFn : (A → ℂ) → (A → ℂ)}
    {iNorm : (A → ℂ) → ℝ} {ρ : (A → ℂ) → (H →L[ℂ] H)}

private lemma qX (hρ : IsRep S conv starFn iNorm ρ) : ρ 0 = 0 := by
  simpa using hρ.2.1 0 0 S.zero_mem

private lemma qY (hρ : IsRep S conv starFn iNorm ρ) {J : Type*}
    (t : Finset J) (f : J → A → ℂ) (hf : ∀ j ∈ t, f j ∈ S) :
    ρ (∑ j ∈ t, f j) = ∑ j ∈ t, ρ (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using qX hρ
  | insert a s ha ih =>
    have hs : ∀ j ∈ s, f j ∈ S := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hρ.1 _ (hf a (Finset.mem_insert_self _ _)) _ (S.sum_mem hs), ih hs]

end RepresentationAlgebra

section InducedOperators

variable {X : Type u} [Groupoid.{v} X] [TopologicalSpace X] [TopologicalSpace (Arrow X)] {x : X}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def qZ {J : Type u} (j : J) (a : H) : qa J H := by
  classical
  exact lp.single 2 j a

private lemma z0 {J : Type u} (j : J) (a : H) (ξ : qa J H) :
    inner ℂ (qZ j a) ξ = inner ℂ a (ξ j) := by
  classical
  exact lp.inner_single_left (𝕜 := ℂ) j a ξ

private lemma z1 {J : Type u} (ξ : qa J H) (j : J) (a : H) :
    inner ℂ ξ (qZ j a) = inner ℂ (ξ j) a := by
  classical
  exact lp.inner_single_right (𝕜 := ℂ) j a ξ

private lemma z2 {J : Type u} (j : J) (a : H) :
    ‖qZ j a‖ = ‖a‖ := by
  classical
  exact lp.norm_single (E := fun _ : J => H) (p := 2) (by norm_num) j a

private def z3 {J : Type u} (T : qa J H →L[ℂ] qa J H)
    (B : J → J → H →L[ℂ] H) : Prop := by
  classical
  exact ∀ i j (a : H), T (qZ j a) i = B i j a

private lemma z4 {J : Type u} {T S : qa J H →L[ℂ] qa J H}
    {B : J → J → H →L[ℂ] H} (hT : z3 T B) (hS : z3 S B) : T = S := by
  classical
  exact qk fun i j a => (hT i j a).trans (hS i j a).symm

private lemma z5 {J : Type u} {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) : z3 (qg h) B := by
  classical
  intro i j a
  exact qj B i j a

private noncomputable def z6 (ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)) (f : Arrow X → ℂ) :
    qa (ql x) H →L[ℂ] qa (ql x) H := by
  classical
  exact if h : ∃ T, z3 T (qQ ρ f) then h.choose else 0

private lemma z7 {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} {f : Arrow X → ℂ}
    {T : qa (ql x) H →L[ℂ] qa (ql x) H}
    (hT : z3 T (qQ ρ f)) : z6 ρ f = T := by
  classical
  unfold z6
  have hex : ∃ T', z3 T' (qQ ρ f) := ⟨T, hT⟩
  rw [dif_pos hex]
  exact z4 hex.choose_spec hT

private lemma z8 (he : IsEtale (X := X))
    {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} (hρ : q4 x ρ)
    {f : Arrow X → ℂ} (hf : f ∈ compactFunctions (Arrow X)) :
    z6 ρ f = qg (qR he hρ hf) :=
  z7 (z5 (qR he hρ hf))

private lemma z9 (he : IsEtale (X := X))
    {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} (hρ : q4 x ρ)
    {f : Arrow X → ℂ} (hf : f ∈ compactFunctions (Arrow X)) :
    z3 (z6 ρ f) (qQ ρ f) := by
  rw [z8 he hρ hf]
  exact z5 (qR he hρ hf)

private lemma za {J : Type u} {T : qa J H →L[ℂ] qa J H}
    {B : J → J → H →L[ℂ] H} (hT : z3 T B) :
    z3 T.adjoint (fun i j => (B j i).adjoint) := by
  classical
  intro i j a
  apply ext_inner_right ℂ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [← z1 (T.adjoint (qZ j a)) i b,
    ContinuousLinearMap.adjoint_inner_left, z0, hT j i b]

private lemma zb (he : IsEtale (X := X))
    {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} (hρ : q4 x ρ)
    {f g : Arrow X → ℂ} (hf : f ∈ compactFunctions (Arrow X)) (hg : g ∈ compactFunctions (Arrow X)) :
    z6 ρ (arrowConvolution f g) = (z6 ρ f).comp (z6 ρ g) := by
  classical
  apply z7
  intro i j a
  let t := ((qK he hg j).image Prod.fst).toFinset
  have ht : Prod.fst '' support (fun p : ql x × Isotropy x => qt g p.1 j p.2) ⊆ t :=
    fun _ h => ((qK he hg j).image Prod.fst).mem_toFinset.mpr h
  have hentry (k : ql x) :
      z6 ρ g (qZ j a) k = qQ ρ g k j a :=
    z9 he hρ hg k j a
  have hmatrix :
      qQ ρ (arrowConvolution f g) i j =
        ∑ k ∈ t, (qQ ρ f i k).comp (qQ ρ g k j) := by
    rw [qQ, qV f g i j (qK he hg j) t ht]
    rw [qY hρ _ _ (fun k _ =>
      qW (qL he hf i k) (qL he hg k j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hρ.2.2.1 _ (qL he hf i k) _ (qL he hg k j)
  change z6 ρ f (z6 ρ g (qZ j a)) i =
    qQ ρ (arrowConvolution f g) i j a
  rw [hmatrix, z8 he hρ hf, qh, qb]
  simp_rw [hentry]
  rw [finsum_eq_sum_of_support_subset _ (s := t)]
  · simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  · intro k hk
    by_contra hkt
    have hnot : k ∉ Prod.fst '' support
        (fun p : ql x × Isotropy x => qt g p.1 j p.2) :=
      fun hk' => hkt (ht hk')
    have hg0 := qU hnot
    exact hk (by simp [qQ, hg0, qX hρ])

end InducedOperators

section Groupoid

variable {X : Type u} [Groupoid.{v} X] [TopologicalSpace X] [TopologicalSpace (Arrow X)]

private lemma induce (he : IsEtale (X := X)) (x : X)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)) (hρ : q4 x ρ) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (T : (Arrow X → ℂ) → (K →L[ℂ] K)),
      q5 T ∧ ∀ f ∈ compactFunctions (Arrow X), ‖ρ (restrictToIsotropy x f)‖ ≤ ‖T f‖ := by
  classical
  refine ⟨qa (ql x) H, inferInstance, inferInstance, inferInstance, z6 ρ,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f hf g hg
    apply z7
    intro i j a
    change z6 ρ f (qZ j a) i + z6 ρ g (qZ j a) i =
      qQ ρ (f + g) i j a
    rw [z9 he hρ hf i j a, z9 he hρ hg i j a]
    exact (DFunLike.congr_fun
      (hρ.1 _ (qL he hf i j) _ (qL he hg i j)) a).symm
  · intro c f hf
    apply z7
    intro i j a
    change c • z6 ρ f (qZ j a) i = qQ ρ (c • f) i j a
    rw [z9 he hρ hf i j a]
    exact (DFunLike.congr_fun (hρ.2.1 c _ (qL he hf i j)) a).symm
  · exact fun _ hf _ hg => zb he hρ hf hg
  · intro f hf
    apply z7
    intro i j a
    have hentry := za (z9 he hρ hf) i j a
    rw [hentry, qQ, qS]
    exact (DFunLike.congr_fun (hρ.2.2.2.1 _ (qL he hf j i)) a).symm
  · intro f hf
    rw [z8 he hρ hf]
    exact qi (qR he hρ hf)
  · intro f hf
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    let j := qm x
    have hentry := z9 he hρ hf j j a
    change z6 ρ f (qZ j a) j = ρ (qt f j j) a at hentry
    rw [qT] at hentry
    rw [← hentry]
    calc
      _ ≤ ‖z6 ρ f (qZ j a)‖ :=
        lp.norm_apply_le_norm (by norm_num) _ _
      _ ≤ ‖z6 ρ f‖ * ‖qZ j a‖ :=
        (z6 ρ f).le_opNorm _
      _ = _ := by rw [z2]

private lemma zc (he : IsEtale (X := X)) (x : X) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) :
    fullIsotropyNorm x (restrictToIsotropy x f) ≤ fullGroupoidNorm f := by
  unfold fullIsotropyNorm fullGroupoidNorm
  rw [q1, q1]
  let S := q0 (finiteFunctions (Isotropy x)) (isotropyConvolution x)
    (isotropyInvolution x) (fun h => ∑ᶠ a, ‖h a‖) (restrictToIsotropy x f)
  change sSup S ≤ _
  by_cases hn : S.Nonempty
  · apply csSup_le hn
    rintro r ⟨H, hn, hi, hc, ρ, hρ, rfl⟩
    obtain ⟨K, kn, ki, kc, T, hT, hnorm⟩ := induce he x ρ hρ
    exact (hnorm f hf).trans
      (le_csSup (q2 hf) ⟨K, kn, ki, kc, T, hT, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    exact q3 _ _ _ _ _

end Groupoid

end OMA.IsotropyProof

open OMA.IsotropyProof
open OMA.S_mo_326337

theorem OMA.solution : type_of% @OMA.S_mo_326337.main := by
  intro X _ _ _ _ _ he x
  refine ⟨fun f hf => qI he hf x, ?_⟩
  intro ε hε
  exact ⟨ε, hε, fun f hf hnorm => (zc he x hf).trans_lt hnorm⟩
