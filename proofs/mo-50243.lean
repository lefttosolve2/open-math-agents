import OMAStatements.S_mo_50243

open TensorProduct
open OMA.S_mo_50243

namespace MO50243

section SimpleTensor

variable {F B R : Type*} [Field F] [Ring B] [Algebra F B] [IsSimpleRing B]
  [Ring R] [Algebra F R] [IsSimpleRing R] [Algebra.IsCentral F R]

private lemma isSimpleRing_tensorProduct : IsSimpleRing (B ⊗[F] R) := by
  classical
  have : Nontrivial (B ⊗[F] R) := by
    let bB := Module.Basis.ofVectorSpace F B
    let bR := Module.Basis.ofVectorSpace F R
    have hB : Nonempty (Module.Basis.ofVectorSpaceIndex F B) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hsub : Subsingleton B := bB.equivFun.subsingleton
      exact false_of_nontrivial_of_subsingleton B
    have hR : Nonempty (Module.Basis.ofVectorSpaceIndex F R) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hsub : Subsingleton R := bR.equivFun.subsingleton
      exact false_of_nontrivial_of_subsingleton R
    let f : B ⊗[F] R →ₗ[F] F :=
      TensorProduct.lift (LinearMap.mk₂ F (fun b r => bB.repr b (Classical.arbitrary _) * bR.repr r (Classical.arbitrary _))
        (fun b1 b2 r => by simp [add_mul])
        (fun c b r => by simp [mul_assoc])
        (fun b r1 r2 => by simp [mul_add])
        (fun c b r => by simp; ring))
    refine ⟨⟨bB (Classical.arbitrary _) ⊗ₜ[F] bR (Classical.arbitrary _), 0, fun h => ?_⟩⟩
    have hf := congrArg f h
    have hf1 : f (bB (Classical.arbitrary _) ⊗ₜ[F] bR (Classical.arbitrary _)) = 1 := by
      change bB.repr (bB (Classical.arbitrary _)) (Classical.arbitrary _) *
        bR.repr (bR (Classical.arbitrary _)) (Classical.arbitrary _) = 1
      simp
    rw [hf1, map_zero] at hf
    exact one_ne_zero hf
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  rw [eq_top_iff]
  intro _ _
  suffices h1 : (1 : B ⊗[F] R) ∈ I by
    have : I = ⊤ := (TwoSidedIdeal.one_mem_iff I).mp h1
    rw [this]; trivial
  let ι := Module.Basis.ofVectorSpaceIndex F B
  let e : Module.Basis ι F B := Module.Basis.ofVectorSpace F B
  let coord : ι → (B ⊗[F] R →ₗ[F] R) := fun j =>
    TensorProduct.lift (LinearMap.mk₂ F (fun b r => (e.repr b j) • r)
      (fun b1 b2 r => by simp [add_smul])
      (fun c b r => by simp [smul_smul])
      (fun b r1 r2 => by simp [smul_add])
      (fun c b r => smul_comm (e.repr b j) c r))
  have hcoord_tmul : ∀ j b r, coord j (b ⊗ₜ[F] r) = (e.repr b j) • r := fun _ _ _ => rfl
  have hcoord_left : ∀ j (u : R) (z : B ⊗[F] R),
      coord j (((1 : B) ⊗ₜ[F] u) * z) = u * coord j z := by
    intro j u z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b r =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hcoord_tmul, mul_smul_comm]
    | add x y hx hy => simp [mul_add, map_add, hx, hy]
  have hcoord_right : ∀ j (v : R) (z : B ⊗[F] R),
      coord j (z * ((1 : B) ⊗ₜ[F] v)) = coord j z * v := by
    intro j v z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b r =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hcoord_tmul, smul_mul_assoc]
    | add x y hx hy => simp [add_mul, map_add, hx, hy]
  have hcoord_sum : ∀ (s : Finset ι) (r : ι → R) (j : ι),
      coord j (∑ i ∈ s, e i ⊗ₜ[F] r i) = if j ∈ s then r j else 0 := by
    intro s r j
    rw [map_sum]
    by_cases hj : j ∈ s
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp [hcoord_tmul]
      · intro i _ hij
        simp [hcoord_tmul, Finsupp.single_eq_of_ne hij.symm]
      · intro h; exact absurd hj h
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hcoord_tmul, Finsupp.single_eq_of_ne hij.symm]
  have hrecon : ∀ z : B ⊗[F] R, ∃ s : Finset ι, z = ∑ i ∈ s, e i ⊗ₜ[F] coord i z := by
    intro z
    have hex : ∃ s : Finset ι, ∀ j ∉ s, coord j z = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨∅, fun _ _ => by simp⟩
      | tmul b r =>
        refine ⟨(e.repr b).support, fun j hj => ?_⟩
        rw [hcoord_tmul]
        rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
      | add x y hx hy =>
        obtain ⟨sx, hsx⟩ := hx
        obtain ⟨sy, hsy⟩ := hy
        refine ⟨sx ∪ sy, fun j hj => ?_⟩
        rw [Finset.mem_union, not_or] at hj
        rw [map_add, hsx j hj.1, hsy j hj.2, add_zero]
    obtain ⟨s, hs⟩ := hex
    refine ⟨s, ?_⟩
    have hdecomp : ∀ z' : B ⊗[F] R, ∃ t : Finset ι, ∃ r : ι → R, z' = ∑ i ∈ t, e i ⊗ₜ[F] r i := by
      intro z'
      induction z' using TensorProduct.induction_on with
      | zero => exact ⟨∅, fun _ => 0, by simp⟩
      | tmul b r =>
        refine ⟨(e.repr b).support, fun i => (e.repr b i) • r, ?_⟩
        have hb : b = ∑ i ∈ (e.repr b).support, (e.repr b i) • e i :=
          (e.linearCombination_repr b).symm
        conv_lhs => rw [hb]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.smul_tmul]
      | add x y hx hy =>
        obtain ⟨tx, rx, rfl⟩ := hx
        obtain ⟨ty, ry, rfl⟩ := hy
        refine ⟨tx ∪ ty, fun i => (if i ∈ tx then rx i else 0) + (if i ∈ ty then ry i else 0), ?_⟩
        simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
          · intro i _ hi; rw [if_neg hi, TensorProduct.tmul_zero]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
          · intro i _ hi; rw [if_neg hi, TensorProduct.tmul_zero]
    have hdiff : ∀ z' : B ⊗[F] R, (∀ j, coord j z' = 0) → z' = 0 := by
      intro z' hz'
      obtain ⟨t, r, rfl⟩ := hdecomp z'
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi0 := hz' i
      rw [hcoord_sum, if_pos hi] at hi0
      rw [hi0, TensorProduct.tmul_zero]
    apply sub_eq_zero.mp
    apply hdiff
    intro j
    rw [map_sub, hcoord_sum]
    by_cases hj : j ∈ s
    · rw [if_pos hj, sub_self]
    · rw [if_neg hj, hs j hj, sub_self]
  have hne : ∃ z ∈ I, z ≠ 0 := by
    by_contra h
    push Not at h
    apply hI
    ext z
    constructor
    · intro hz; exact h z hz
    · rintro rfl; exact I.zero_mem
  have hex_card : ∃ k : ℕ, ∃ s : Finset ι, s.card = k ∧
      ∃ z ∈ I, z ≠ 0 ∧ ∀ j ∉ s, coord j z = 0 := by
    obtain ⟨z, hzI, hz0⟩ := hne
    obtain ⟨s, hs⟩ := hrecon z
    refine ⟨s.card, s, rfl, z, hzI, hz0, fun j hj => ?_⟩
    rw [hs, hcoord_sum, if_neg hj]
  let k := Nat.find hex_card
  obtain ⟨s, hs_card, z, hzI, hz0, hz_supp⟩ := Nat.find_spec hex_card
  have hz_eq : z = ∑ i ∈ s, e i ⊗ₜ[F] coord i z := by
    obtain ⟨t, ht⟩ := hrecon z
    have hdiff : ∀ j, coord j (z - ∑ i ∈ s, e i ⊗ₜ[F] coord i z) = 0 := by
      intro j
      rw [map_sub, hcoord_sum]
      by_cases hj : j ∈ s
      · rw [if_pos hj, sub_self]
      · rw [if_neg hj, hz_supp j hj, sub_self]
    have hsub : z - ∑ i ∈ s, e i ⊗ₜ[F] coord i z = 0 := by
      obtain ⟨u, hu⟩ := hrecon (z - ∑ i ∈ s, e i ⊗ₜ[F] coord i z)
      rw [hu]
      exact Finset.sum_eq_zero fun i _ => by rw [hdiff i, TensorProduct.tmul_zero]
    exact sub_eq_zero.mp hsub
  have hex_i0 : ∃ i0 ∈ s, coord i0 z ≠ 0 := by
    by_contra h
    push Not at h
    apply hz0
    rw [hz_eq]
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi, TensorProduct.tmul_zero]
  obtain ⟨i0, hi0_mem, hi0_ne⟩ := hex_i0
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {x : R | ∃ z' ∈ I, (∀ j ∉ s, coord j z' = 0) ∧ coord i0 z' = x}
    ⟨0, I.zero_mem, fun _ _ => map_zero _, map_zero _⟩
    (by
      rintro x y ⟨zx, hzxI, hzxS, rfl⟩ ⟨zy, hzyI, hzyS, rfl⟩
      exact ⟨zx + zy, I.add_mem hzxI hzyI,
        fun j hj => by rw [map_add, hzxS j hj, hzyS j hj, add_zero], map_add _ _ _⟩)
    (by
      rintro x ⟨zx, hzxI, hzxS, rfl⟩
      exact ⟨-zx, I.neg_mem hzxI,
        fun j hj => by rw [map_neg, hzxS j hj, neg_zero], map_neg _ _⟩)
    (by
      rintro u x ⟨zx, hzxI, hzxS, rfl⟩
      exact ⟨((1 : B) ⊗ₜ[F] u) * zx, I.mul_mem_left _ _ hzxI,
        fun j hj => by rw [hcoord_left, hzxS j hj, mul_zero], hcoord_left i0 u zx⟩)
    (by
      rintro x v ⟨zx, hzxI, hzxS, rfl⟩
      exact ⟨zx * ((1 : B) ⊗ₜ[F] v), I.mul_mem_right _ _ hzxI,
        fun j hj => by rw [hcoord_right, hzxS j hj, zero_mul], hcoord_right i0 v zx⟩)
  have hzJ : coord i0 z ∈ J := ⟨z, hzI, hz_supp, by simp⟩
  have h1J : (1 : R) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J hi0_ne hzJ
  obtain ⟨z', hz'I, hz'_supp, hz'_i0⟩ := h1J
  rw [sub_zero] at hz'_i0
  have hz'_central : ∀ i ∈ s, coord i z' ∈ Subalgebra.center F R := by
    intro i _
    rw [Subalgebra.mem_center_iff]
    intro u
    let w : B ⊗[F] R := ((1 : B) ⊗ₜ[F] u) * z' - z' * ((1 : B) ⊗ₜ[F] u)
    have hwI : w ∈ I := I.sub_mem (I.mul_mem_left _ _ hz'I) (I.mul_mem_right _ _ hz'I)
    have hw_supp : ∀ j ∉ s.erase i0, coord j w = 0 := by
      intro j hj
      rw [map_sub, hcoord_left, hcoord_right]
      by_cases hji0 : j = i0
      · subst hji0; rw [hz'_i0, mul_one, one_mul, sub_self]
      · have hjs : j ∉ s := fun h => hj (Finset.mem_erase.mpr ⟨hji0, h⟩)
        rw [hz'_supp j hjs, mul_zero, zero_mul, sub_self]
    have hw0 : w = 0 := by
      by_contra hne_w
      have hlt : (s.erase i0).card < k := by
        rw [Finset.card_erase_of_mem hi0_mem, hs_card]
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i0, hi0_mem⟩
        omega
      exact Nat.find_min hex_card hlt ⟨s.erase i0, rfl, w, hwI, hne_w, hw_supp⟩
    have hci : coord i w = 0 := by rw [hw0, map_zero]
    rw [map_sub, hcoord_left, hcoord_right] at hci
    exact sub_eq_zero.mp hci
  have hcoeffs : ∀ i : ι, ∃ c : F, coord i z' = algebraMap F R c := by
    intro i
    by_cases hi : i ∈ s
    · have hc := hz'_central i hi
      rw [Algebra.IsCentral.center_eq_bot F R, Algebra.mem_bot] at hc
      obtain ⟨c, hc⟩ := hc
      exact ⟨c, hc.symm⟩
    · exact ⟨0, by rw [hz'_supp i hi, map_zero]⟩
  choose c hc using hcoeffs
  let b : B := ∑ i ∈ s, c i • e i
  have hz'_eq_b : z' = b ⊗ₜ[F] (1 : R) := by
    have hdiff : ∀ j, coord j (z' - b ⊗ₜ[F] (1 : R)) = 0 := by
      intro j
      rw [map_sub, hcoord_tmul]
      have hrepr_b : e.repr b j = if j ∈ s then c j else 0 := by
        simp only [b, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self]
        by_cases hj : j ∈ s
        · rw [if_pos hj, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Finsupp.single_eq_of_ne hij.symm]
          · intro h; exact absurd hj h
        · rw [if_neg hj]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp [Finsupp.single_eq_of_ne hij.symm]
      rw [hrepr_b]
      by_cases hj : j ∈ s
      · rw [if_pos hj, hc j, Algebra.algebraMap_eq_smul_one, sub_self]
      · rw [if_neg hj, hz'_supp j hj, zero_smul, sub_self]
    obtain ⟨u, hu⟩ := hrecon (z' - b ⊗ₜ[F] (1 : R))
    have h0 : z' - b ⊗ₜ[F] (1 : R) = 0 := by
      rw [hu]
      exact Finset.sum_eq_zero fun i _ => by rw [hdiff i, TensorProduct.tmul_zero]
    exact sub_eq_zero.mp h0
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, TensorProduct.zero_tmul] at hz'_eq_b
    rw [hz'_eq_b, map_zero] at hz'_i0
    exact zero_ne_one hz'_i0
  let K : TwoSidedIdeal B := TwoSidedIdeal.mk'
    {x : B | x ⊗ₜ[F] (1 : R) ∈ I}
    (by simp [I.zero_mem])
    (fun {x y} hx hy => by
      change (x + y) ⊗ₜ[F] (1 : R) ∈ I
      rw [TensorProduct.add_tmul]
      exact I.add_mem hx hy)
    (fun {x} hx => by
      change (-x) ⊗ₜ[F] (1 : R) ∈ I
      rw [TensorProduct.neg_tmul]
      exact I.neg_mem hx)
    (fun u {x} hx => by
      change (u * x) ⊗ₜ[F] (1 : R) ∈ I
      have : (u * x) ⊗ₜ[F] (1 : R) = (u ⊗ₜ[F] (1 : R)) * (x ⊗ₜ[F] (1 : R)) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [this]
      exact I.mul_mem_left _ _ hx)
    (fun {x} v hx => by
      change (x * v) ⊗ₜ[F] (1 : R) ∈ I
      have : (x * v) ⊗ₜ[F] (1 : R) = (x ⊗ₜ[F] (1 : R)) * (v ⊗ₜ[F] (1 : R)) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [this]
      exact I.mul_mem_right _ _ hx)
  have hbK : b ∈ K := by
    change (b - 0) ⊗ₜ[F] (1 : R) ∈ I
    rw [sub_zero, ← hz'_eq_b]
    exact hz'I
  have h1K : (1 : B) ∈ K :=
    IsSimpleRing.one_mem_of_ne_zero_mem K hb_ne hbK
  change ((1 : B) - 0) ⊗ₜ[F] (1 : R) ∈ I at h1K
  rwa [sub_zero] at h1K

end SimpleTensor

section DoubleCentralizer

variable {F A : Type} [Field F] [Ring A] [Algebra F A]
  [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A]

private noncomputable def bimodLeft (B : Subalgebra F A) : B →ₐ[F] Module.End F A :=
  { toFun := fun b => LinearMap.mulLeft F b.1
    map_one' := by ext x; simp
    map_mul' := fun b1 b2 => by ext x; simp
    map_zero' := by ext x; simp
    map_add' := fun b1 b2 => by ext x; simp [add_mul]
    commutes' := fun c => by ext x; simp [Algebra.smul_def] }

private noncomputable def bimodRight : Aᵐᵒᵖ →ₐ[F] Module.End F A :=
  { toFun := fun a => LinearMap.mulRight F a.unop
    map_one' := by ext x; simp
    map_mul' := fun a b => by ext x; simp [mul_assoc]
    map_zero' := by ext x; simp
    map_add' := fun a b => by ext x; simp [mul_add]
    commutes' := fun c => by ext x; simp [Algebra.smul_def, Algebra.commutes] }

/-- Bimodule action of `B ⊗[F] Aᵐᵒᵖ` on `A` via `(b ⊗ aᵒᵖ) • x = b * x * a`. -/
private noncomputable def bimodAlgHom (B : Subalgebra F A) :
    (B ⊗[F] Aᵐᵒᵖ) →ₐ[F] Module.End F A :=
  Algebra.TensorProduct.lift (bimodLeft B) bimodRight
    (fun b a => by ext x; simp [bimodLeft, bimodRight, mul_assoc])

omit [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A] in
private lemma bimodAlgHom_tmul (B : Subalgebra F A) (b : B) (a : Aᵐᵒᵖ) (x : A) :
    bimodAlgHom B (b ⊗ₜ[F] a) x = b.1 * x * a.unop := by
  have h := Algebra.TensorProduct.lift_tmul (bimodLeft B) bimodRight
    (fun b a => by ext y; simp [bimodLeft, bimodRight, mul_assoc]) b a
  change (Algebra.TensorProduct.lift (bimodLeft B) bimodRight _ (b ⊗ₜ[F] a)) x = _
  rw [h]
  simp [bimodLeft, bimodRight, mul_assoc]

private lemma simple_equiv_of_simple_artinian {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {s : ℕ} (I : Ideal R) [IsSimpleModule R I] (S : Submodule R M) [IsSimpleModule R S]
    (eR : R ≃ₗ[R] (Fin s → I)) : Nonempty (S ≃ₗ[R] I) := by
  classical
  have hS_nt : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨x, hx0⟩ := exists_ne (0 : S)
  let fRS : R →ₗ[R] S :=
    { toFun := fun r => r • x
      map_add' := fun r1 r2 => add_smul r1 r2 x
      map_smul' := fun r1 r2 => mul_smul r1 r2 x }
  let g : (Fin s → I) →ₗ[R] S := fRS.comp eR.symm.toLinearMap
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h1 : g (eR 1) = 0 := by rw [hg0]; rfl
    simp [g, fRS] at h1
    exact hx0 h1
  have hex_j : ∃ j : Fin s, g.comp (LinearMap.single R (fun _ : Fin s => I) j) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg_ne
    apply LinearMap.ext
    intro v
    have hv : v = ∑ j : Fin s, LinearMap.single R (fun _ : Fin s => I) j (v j) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      have := congrFun (congrArg DFunLike.coe (hall j)) (v j)
      simpa using this
  obtain ⟨j, hj⟩ := hex_j
  let hIS : I →ₗ[R] S := g.comp (LinearMap.single R (fun _ : Fin s => I) j)
  have hker : LinearMap.ker hIS = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun htop =>
      hj (LinearMap.ker_eq_top.mp htop)
  have hrange : LinearMap.range hIS = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot =>
      hj (LinearMap.range_eq_bot.mp hbot)
  exact ⟨(LinearEquiv.ofBijective hIS
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩).symm⟩

private lemma simple_artinian_end_dim {F R M : Type*} [Field F] [Ring R] [Algebra F R]
    [IsSimpleRing R] [Module.Finite F R] [AddCommGroup M] [Module F M] [Module R M]
    [IsScalarTower F R M] [Module.Finite F M] [Nontrivial M] :
    Module.finrank F R * Module.finrank F (Module.End R M) =
      Module.finrank F M * Module.finrank F M ∧
    IsSimpleRing (Module.End R M) := by
  classical
  have : IsArtinianRing R := isArtinian_of_tower F inferInstance
  have : Module.Finite R M := Module.Finite.of_restrictScalars_finite F R M
  have hR_iso := (IsSimpleRing.isIsotypic R R).linearEquiv_fun
  obtain ⟨s, hs_ne, I, hI_simple, ⟨eR⟩⟩ := hR_iso
  have hM_iso := (IsSimpleRing.isIsotypic R M).linearEquiv_fun
  obtain ⟨t, ht_ne, S, hS_simple, ⟨eM_S⟩⟩ := hM_iso
  have hSI : Nonempty (S ≃ₗ[R] I) := simple_equiv_of_simple_artinian I S eR
  obtain ⟨eSI⟩ := hSI
  let eM : M ≃ₗ[R] (Fin t → I) := eM_S.trans (LinearEquiv.piCongrRight fun _ => eSI)
  let D := Module.End R I
  let eR_mat : R ≃ₐ[F] Matrix (Fin s) (Fin s) Dᵐᵒᵖ :=
    (AlgEquiv.opOp F R).trans <|
      (AlgEquiv.op ((AlgEquiv.moduleEndSelf F).trans <|
        (eR.conjAlgEquiv F).trans (endVecAlgEquivMatrixEnd (Fin s) F R I))).trans
      (AlgEquiv.mopMatrix (R := F) (m := Fin s) (α := D)).symm
  let eEnd_mat : Module.End R M ≃ₐ[F] Matrix (Fin t) (Fin t) D :=
    (eM.conjAlgEquiv F).trans (endVecAlgEquivMatrixEnd (Fin t) F R I)
  let eR_lin : R ≃ₗ[F] Matrix (Fin s) (Fin s) Dᵐᵒᵖ :=
    { toFun := eR_mat
      invFun := eR_mat.symm
      left_inv := eR_mat.left_inv
      right_inv := eR_mat.right_inv
      map_add' := map_add eR_mat
      map_smul' := fun c x => by
        funext i j
        have h := congrFun (congrFun (map_smul eR_mat c x) i) j
        simp only [Algebra.smul_def, Matrix.algebraMap_eq_diagonal] at h
        simpa [Matrix.diagonal_mul, Matrix.smul_apply, Algebra.smul_def] using h }
  let eEnd_lin : Module.End R M ≃ₗ[F] Matrix (Fin t) (Fin t) D :=
    { toFun := eEnd_mat
      invFun := eEnd_mat.symm
      left_inv := eEnd_mat.left_inv
      right_inv := eEnd_mat.right_inv
      map_add' := map_add eEnd_mat
      map_smul' := fun c x => by
        funext i j
        have h := congrFun (congrFun (map_smul eEnd_mat c x) i) j
        simp only [Algebra.smul_def, Matrix.algebraMap_eq_diagonal] at h
        simpa [Matrix.diagonal_mul, Matrix.smul_apply, Algebra.smul_def] using h }
  have : Module.Finite F D := by
    have : Module.Finite F (Matrix (Fin s) (Fin s) Dᵐᵒᵖ) :=
      Module.Finite.equiv eR_lin
    let i0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs_ne.out⟩
    have hDop : Module.Finite F Dᵐᵒᵖ := Module.Finite.of_surjective
      ({ toFun := fun X : Matrix (Fin s) (Fin s) Dᵐᵒᵖ => X i0 i0
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Matrix (Fin s) (Fin s) Dᵐᵒᵖ →ₗ[F] Dᵐᵒᵖ)
      (fun d => ⟨Matrix.of fun _ _ => d, rfl⟩)
    exact Module.Finite.equiv (MulOpposite.opLinearEquiv F).symm
  have : Module.Finite F Dᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv F)
  have hfin_Dop : Module.finrank F Dᵐᵒᵖ = Module.finrank F D :=
    (MulOpposite.opLinearEquiv F).finrank_eq.symm
  have hfin_R_mat : Module.finrank F R = s ^ 2 * Module.finrank F D := by
    rw [eR_lin.finrank_eq, Module.finrank_matrix, Fintype.card_fin, hfin_Dop, sq]
  have hfin_R_I : Module.finrank F R = s * Module.finrank F I := by
    rw [(eR.restrictScalars F).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfin_I : Module.finrank F I = s * Module.finrank F D := by
    have hmul : s * Module.finrank F I = s * (s * Module.finrank F D) := by
      rw [← hfin_R_I, hfin_R_mat, sq, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs_ne.out) hmul
  have hfin_M : Module.finrank F M = t * s * Module.finrank F D := by
    rw [(eM.restrictScalars F).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hfin_I, mul_assoc]
  have hfin_End : Module.finrank F (Module.End R M) = t ^ 2 * Module.finrank F D := by
    rw [eEnd_lin.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hdim : Module.finrank F R * Module.finrank F (Module.End R M) =
      Module.finrank F M * Module.finrank F M := by
    rw [hfin_R_mat, hfin_End, hfin_M]
    ring
  have hEnd_simple : IsSimpleRing (Module.End R M) := by
    have : IsSimpleRing (Matrix (Fin t) (Fin t) D) := inferInstance
    exact IsSimpleRing.of_ringEquiv eEnd_mat.toRingEquiv.symm inferInstance
  exact ⟨hdim, hEnd_simple⟩

private lemma centralizer_dim_and_simple (B : Subalgebra F A) [IsSimpleRing B] :
    Module.finrank F B * Module.finrank F (Subalgebra.centralizer F (B : Set A)) =
      Module.finrank F A ∧
    IsSimpleRing (Subalgebra.centralizer F (B : Set A)) := by
  classical
  have : Algebra.IsCentral F Aᵐᵒᵖ := by
    refine ⟨fun x hx => ?_⟩
    rw [Subalgebra.mem_center_iff] at hx
    have hu : x.unop ∈ Subalgebra.center F A := by
      rw [Subalgebra.mem_center_iff]
      intro a
      have := congrArg MulOpposite.unop (hx (MulOpposite.op a))
      simpa using this.symm
    rw [Algebra.IsCentral.center_eq_bot F A, Algebra.mem_bot] at hu
    obtain ⟨c, hc⟩ := hu
    rw [Algebra.mem_bot]
    exact ⟨c, by apply MulOpposite.unop_injective; simpa using hc⟩
  let R := B ⊗[F] Aᵐᵒᵖ
  have : IsSimpleRing R := isSimpleRing_tensorProduct
  have : Module.Finite F B := Submodule.finiteDimensional_of_le (le_top : B.toSubmodule ≤ ⊤)
  have : Module.Finite F Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv F)
  have : Module.Finite F R := inferInstance
  let : Module R A := Module.compHom A (bimodAlgHom B).toRingHom
  have : IsScalarTower F R A :=
    { smul_assoc := fun c r x => by
        change (bimodAlgHom B) (c • r) x = c • (bimodAlgHom B) r x
        rw [map_smul, LinearMap.smul_apply] }
  obtain ⟨hR_end, hEnd_simple⟩ := simple_artinian_end_dim (F := F) (R := R) (M := A)
  have hsmul : ∀ (b : B) (a : Aᵐᵒᵖ) (x : A), (b ⊗ₜ[F] a) • x = b.1 * x * a.unop :=
    fun b a x => bimodAlgHom_tmul B b a x
  -- `Module.End R A ≃ₐ[F] Subalgebra.centralizer F (B : Set A)`
  let eEnd_cent : Module.End R A ≃ₐ[F] Subalgebra.centralizer F (B : Set A) :=
    { toFun := fun f =>
        ⟨f 1, by
          rw [Subalgebra.mem_centralizer_iff]
          intro b hb
          have hL : f (((⟨b, hb⟩ : B) ⊗ₜ[F] (1 : Aᵐᵒᵖ)) • (1 : A)) =
              ((⟨b, hb⟩ : B) ⊗ₜ[F] (1 : Aᵐᵒᵖ)) • f 1 := f.map_smul _ _
          have hR : f (((1 : B) ⊗ₜ[F] MulOpposite.op b) • (1 : A)) =
              ((1 : B) ⊗ₜ[F] MulOpposite.op b) • f 1 := f.map_smul _ _
          rw [hsmul, hsmul] at hL hR
          simp only [MulOpposite.unop_one, MulOpposite.unop_op, OneMemClass.coe_one,
            mul_one, one_mul] at hL hR
          rw [← hL, hR]⟩
      invFun := fun c =>
        { toFun := fun x => c.1 * x
          map_add' := fun x y => mul_add c.1 x y
          map_smul' := fun r x => by
            simp only [RingHom.id_apply]
            induction r using TensorProduct.induction_on with
            | zero =>
              have h0 : ∀ y : A, (0 : R) • y = 0 := fun y => zero_smul R y
              change c.1 * ((0 : R) • x) = (0 : R) • (c.1 * x)
              rw [h0, h0, mul_zero]
            | tmul b a =>
              rw [hsmul, hsmul]
              have hbc : b.1 * c.1 = c.1 * b.1 := by
                have hc := c.2
                rw [Subalgebra.mem_centralizer_iff] at hc
                exact hc b.1 b.2
              rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hbc]
            | add r1 r2 h1 h2 =>
              rw [add_smul, add_smul, mul_add]
              exact congrArg₂ (· + ·) h1 h2 }
      left_inv := fun f => by
        ext x
        have hR : f (((1 : B) ⊗ₜ[F] MulOpposite.op x) • (1 : A)) =
            ((1 : B) ⊗ₜ[F] MulOpposite.op x) • f 1 := f.map_smul _ _
        rw [hsmul, hsmul] at hR
        simpa using hR.symm
      right_inv := fun c => by ext; simp
      map_mul' := fun f g => by
        ext
        have hR : f (((1 : B) ⊗ₜ[F] MulOpposite.op (g 1)) • (1 : A)) =
            ((1 : B) ⊗ₜ[F] MulOpposite.op (g 1)) • f 1 := f.map_smul _ _
        rw [hsmul, hsmul] at hR
        simpa using hR
      map_add' := fun f g => by ext; simp
      commutes' := fun c => by ext; simp [Algebra.smul_def] }
  have hfin_C : Module.finrank F (Subalgebra.centralizer F (B : Set A)) =
      Module.finrank F (Module.End R A) := eEnd_cent.toLinearEquiv.finrank_eq.symm
  have hfin_R_tens : Module.finrank F R = Module.finrank F B * Module.finrank F A := by
    rw [Module.finrank_tensorProduct, (MulOpposite.opLinearEquiv F).finrank_eq.symm]
  have hdim : Module.finrank F B * Module.finrank F (Subalgebra.centralizer F (B : Set A)) =
      Module.finrank F A := by
    have hA_pos : 0 < Module.finrank F A := Module.finrank_pos
    have hprod : Module.finrank F B * Module.finrank F (Subalgebra.centralizer F (B : Set A)) *
        Module.finrank F A = Module.finrank F A * Module.finrank F A := by
      calc Module.finrank F B * Module.finrank F (Subalgebra.centralizer F (B : Set A)) *
            Module.finrank F A
          = (Module.finrank F B * Module.finrank F A) *
            Module.finrank F (Subalgebra.centralizer F (B : Set A)) := by ring
        _ = Module.finrank F R * Module.finrank F (Module.End R A) := by
            rw [hfin_R_tens, hfin_C]
        _ = Module.finrank F A * Module.finrank F A := hR_end
    exact Nat.eq_of_mul_eq_mul_right hA_pos hprod
  have hC_simple : IsSimpleRing (Subalgebra.centralizer F (B : Set A)) :=
    IsSimpleRing.of_ringEquiv eEnd_cent.toRingEquiv hEnd_simple
  exact ⟨hdim, hC_simple⟩

private lemma double_centralizer_eq (B : Subalgebra F A) [IsSimpleRing B] :
    Subalgebra.centralizer F ((Subalgebra.centralizer F (B : Set A)) : Set A) = B := by
  obtain ⟨hdimB, hC_simple⟩ := centralizer_dim_and_simple B
  have : IsSimpleRing (Subalgebra.centralizer F (B : Set A)) := hC_simple
  obtain ⟨hdimC, _⟩ := centralizer_dim_and_simple (Subalgebra.centralizer F (B : Set A))
  have hC_pos : 0 < Module.finrank F (Subalgebra.centralizer F (B : Set A)) := Module.finrank_pos
  have hfin_eq : Module.finrank F
      (Subalgebra.centralizer F ((Subalgebra.centralizer F (B : Set A)) : Set A)) =
      Module.finrank F B := by
    apply Nat.eq_of_mul_eq_mul_left hC_pos
    rw [hdimC, mul_comm, hdimB]
  have hle : B ≤ Subalgebra.centralizer F ((Subalgebra.centralizer F (B : Set A)) : Set A) := by
    intro b hb
    rw [Subalgebra.mem_centralizer_iff]
    intro c hc
    change c ∈ Subalgebra.centralizer F (B : Set A) at hc
    rw [Subalgebra.mem_centralizer_iff] at hc
    exact (hc b hb).symm
  have : Module.Finite F
      (Subalgebra.centralizer F ((Subalgebra.centralizer F (B : Set A)) : Set A)) :=
    Submodule.finiteDimensional_of_le (le_top :
      (Subalgebra.centralizer F ((Subalgebra.centralizer F (B : Set A)) : Set A)).toSubmodule ≤ ⊤)
  exact Subalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_eq hle hfin_eq.symm).symm

end DoubleCentralizer

section MaxSubfield

variable {F Δ : Type} [Field F] [DivisionRing Δ] [Algebra F Δ] [Module.Finite F Δ]

private lemma maxSubfield_dim (K : Subalgebra F Δ) (hK : IsMaximalSubfield K) :
    Module.finrank F Δ =
      Module.finrank F (Subalgebra.center F Δ) * (Module.finrank K Δ) ^ 2 := by
  classical
  have hK_comm : ∀ x y : K, x * y = y * x := hK.1
  have hK_cent : Subalgebra.centralizer F (K : Set Δ) = K := by
    apply le_antisymm
    · intro x hx
      let S := Algebra.adjoin F (insert x (K : Set Δ))
      have hS_comm : ∀ a b : S, a * b = b * a := by
        have hxK : ∀ y ∈ K, y * x = x * y := fun y hy => by
          rw [Subalgebra.mem_centralizer_iff] at hx
          exact hx y hy
        have hsub : insert x (K : Set Δ) ⊆ {a : Δ | ∀ b ∈ insert x (K : Set Δ), a * b = b * a} := by
          rintro a (rfl | ha) b (rfl | hb)
          · rfl
          · exact (hxK b hb).symm
          · exact hxK a ha
          · exact congrArg Subtype.val (hK_comm ⟨a, ha⟩ ⟨b, hb⟩)
        have hstep1 : ∀ b ∈ insert x (K : Set Δ), S ≤ Subalgebra.centralizer F {b} := by
          intro b hb
          rw [Algebra.adjoin_le_iff]
          intro a ha
          show a ∈ Subalgebra.centralizer F {b}
          rw [Subalgebra.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact (hsub ha b hb).symm
        have hstep2 : S ≤ Subalgebra.centralizer F (S : Set Δ) := by
          rw [Algebra.adjoin_le_iff]
          intro b hb
          show b ∈ Subalgebra.centralizer F (S : Set Δ)
          rw [Subalgebra.mem_centralizer_iff]
          intro a ha
          have h1 := hstep1 b hb ha
          rw [Subalgebra.mem_centralizer_iff] at h1
          exact (h1 b rfl).symm
        intro a b
        have hb2 := hstep2 b.2
        rw [Subalgebra.mem_centralizer_iff] at hb2
        exact Subtype.ext (hb2 a.1 a.2)
      have hSK : S = K := hK.2 S hS_comm (by
        intro y hy; exact Algebra.subset_adjoin (Set.mem_insert_of_mem x hy))
      rw [← hSK]
      exact Algebra.subset_adjoin (Set.mem_insert x _)
    · intro x hx
      rw [Subalgebra.mem_centralizer_iff]
      intro y hy
      exact congrArg Subtype.val (hK_comm ⟨y, hy⟩ ⟨x, hx⟩)
  have hK_inv : ∀ x : K, x ≠ 0 → (x.1)⁻¹ ∈ K := by
    intro x hx
    have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
    have hmem : (x.1)⁻¹ ∈ Subalgebra.centralizer F (K : Set Δ) := by
      rw [Subalgebra.mem_centralizer_iff]
      intro y hy
      have hcomm : x.1 * y = y * x.1 := congrArg Subtype.val (hK_comm x ⟨y, hy⟩)
      calc y * x.1⁻¹ = x.1⁻¹ * (x.1 * y) * x.1⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hx1, one_mul]
        _ = x.1⁻¹ * (y * x.1) * x.1⁻¹ := by rw [hcomm]
        _ = x.1⁻¹ * y := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hx1, mul_one]
    rwa [hK_cent] at hmem
  let instKComm : CommRing K := { (inferInstance : Ring K) with mul_comm := hK_comm }
  let instKField : Field K :=
    { instKComm, (inferInstance : Nontrivial K) with
      inv := fun x => if h : x = 0 then 0 else ⟨x.1⁻¹, hK_inv x h⟩
      inv_zero := dif_pos rfl
      mul_inv_cancel := fun x hx => by
        have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
        ext
        change x.1 * (if h : x = 0 then (0 : K) else ⟨x.1⁻¹, hK_inv x h⟩).1 = 1
        rw [dif_neg hx]
        exact mul_inv_cancel₀ hx1
      nnqsmul := _
      qsmul := _ }
  let Z := Subalgebra.center F Δ
  have hZ_inv : ∀ z : Z, z ≠ 0 → (z.1)⁻¹ ∈ Z := by
    intro z hz
    have hz1 : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
    rw [Subalgebra.mem_center_iff]
    intro x
    have hcomm : x * z.1 = z.1 * x := (Subalgebra.mem_center_iff.mp z.2) x
    calc x * z.1⁻¹ = z.1⁻¹ * (z.1 * x) * z.1⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hz1, one_mul]
      _ = z.1⁻¹ * (x * z.1) * z.1⁻¹ := by rw [← hcomm]
      _ = z.1⁻¹ * x := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hz1, mul_one]
  let instZField : Field Z :=
    { (inferInstance : CommRing Z), (inferInstance : Nontrivial Z) with
      inv := fun z => if h : z = 0 then 0 else ⟨z.1⁻¹, hZ_inv z h⟩
      inv_zero := dif_pos rfl
      mul_inv_cancel := fun z hz => by
        have hz1 : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
        ext
        change z.1 * (if h : z = 0 then (0 : Z) else ⟨z.1⁻¹, hZ_inv z h⟩).1 = 1
        rw [dif_neg hz]
        exact mul_inv_cancel₀ hz1
      nnqsmul := _
      qsmul := _ }
  have hZK : Z ≤ K := by
    intro z hz
    have hmem : z ∈ Subalgebra.centralizer F (K : Set Δ) := by
      rw [Subalgebra.mem_centralizer_iff]
      intro y _
      exact (Subalgebra.mem_center_iff.mp hz) y
    rwa [hK_cent] at hmem
  let instZAlg : Algebra Z Δ :=
    { smul := fun z x => z.1 * x
      algebraMap := Z.val.toRingHom
      commutes' := fun z x => ((Subalgebra.mem_center_iff.mp z.2) x).symm
      smul_def' := fun _ _ => rfl }
  have : IsScalarTower F Z Δ :=
    { smul_assoc := fun c z x => by
        change (c • z.1) * x = c • (z.1 * x)
        exact smul_mul_assoc c z.1 x }
  have : Algebra.IsCentral Z Δ := by
    refine ⟨fun x hx => ?_⟩
    rw [Subalgebra.mem_center_iff] at hx
    have hxZ : x ∈ Z := by
      rw [Subalgebra.mem_center_iff]
      exact hx
    rw [Algebra.mem_bot]
    exact ⟨⟨x, hxZ⟩, rfl⟩
  have : Module.Finite Z Δ := Module.Finite.of_restrictScalars_finite F Z Δ
  let Kz : Subalgebra Z Δ :=
    { carrier := (K : Set Δ)
      mul_mem' := fun hx hy => K.mul_mem hx hy
      one_mem' := K.one_mem
      add_mem' := fun hx hy => K.add_mem hx hy
      zero_mem' := K.zero_mem
      algebraMap_mem' := fun z => hZK z.2 }
  have : IsSimpleRing Kz := by
    have eK : K ≃+* Kz :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    exact IsSimpleRing.of_ringEquiv eK inferInstance
  obtain ⟨hdimZ, _⟩ := centralizer_dim_and_simple (F := Z) (A := Δ) Kz
  have hcentZ : Subalgebra.centralizer Z (Kz : Set Δ) = Kz := by
    ext x
    simp only [Subalgebra.mem_centralizer_iff]
    change (∀ y ∈ (K : Set Δ), y * x = x * y) ↔ x ∈ K
    rw [← Subalgebra.mem_centralizer_iff (R := F), hK_cent]
  rw [hcentZ] at hdimZ
  let instZKAlg : Algebra Z K :=
    { smul := fun z x => ⟨z.1 * x.1, K.mul_mem (hZK z.2) x.2⟩
      algebraMap :=
        { toFun := fun z => ⟨z.1, hZK z.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      commutes' := fun z x => Subtype.ext ((Subalgebra.mem_center_iff.mp z.2) x.1).symm
      smul_def' := fun _ _ => rfl }
  have : IsScalarTower F Z K :=
    { smul_assoc := fun c z x => Subtype.ext (smul_mul_assoc c z.1 x.1) }
  have : IsScalarTower Z K Δ :=
    { smul_assoc := fun z x y => by
        change (z.1 * x.1) * y = z.1 * (x.1 * y)
        exact mul_assoc _ _ _ }
  have : Module.Finite Z K := Module.Finite.of_restrictScalars_finite F Z K
  have : Module.Finite K Δ := Module.Finite.of_restrictScalars_finite F K Δ
  have hKz_eq_K : Module.finrank Z Kz = Module.finrank Z K := by
    let e : Kz ≃ₗ[Z] K :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have htowerZK : Module.finrank Z K * Module.finrank K Δ = Module.finrank Z Δ :=
    Module.finrank_mul_finrank Z K Δ
  have hZK_pos : 0 < Module.finrank Z K := Module.finrank_pos
  have hZK_eq_KΔ : Module.finrank Z K = Module.finrank K Δ := by
    apply Nat.eq_of_mul_eq_mul_left hZK_pos
    rw [htowerZK, ← hKz_eq_K, hdimZ]
  have hZΔ_sq : Module.finrank Z Δ = (Module.finrank K Δ) ^ 2 := by
    rw [← htowerZK, hZK_eq_KΔ, sq]
  have : Module.Finite F Z := Submodule.finiteDimensional_of_le (le_top : Z.toSubmodule ≤ ⊤)
  rw [← Module.finrank_mul_finrank F Z Δ, hZΔ_sq]

end MaxSubfield

section MatrixCenter

variable {F R S : Type} [Field F] [Ring R] [Algebra F R] [Ring S] [Algebra F S]

private lemma finrank_center_of_algEquiv (e : R ≃ₐ[F] S) :
    Module.finrank F (Subalgebra.center F R) = Module.finrank F (Subalgebra.center F S) := by
  let ec : Subalgebra.center F R ≃ₗ[F] Subalgebra.center F S :=
    { toFun := fun x => ⟨e x.1, by
        rw [Subalgebra.mem_center_iff]
        intro s
        have := congrArg e ((Subalgebra.mem_center_iff.mp x.2) (e.symm s))
        simpa using this⟩
      invFun := fun y => ⟨e.symm y.1, by
        rw [Subalgebra.mem_center_iff]
        intro r
        have := congrArg e.symm ((Subalgebra.mem_center_iff.mp y.2) (e r))
        simpa using this⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun c x => Subtype.ext (map_smul e c x.1) }
  exact ec.finrank_eq

private lemma finrank_center_matrix {n : ℕ} [NeZero n] :
    Module.finrank F (Subalgebra.center F (Matrix (Fin n) (Fin n) R)) =
      Module.finrank F (Subalgebra.center F R) := by
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero NeZero.out⟩
  let ec : Subalgebra.center F R ≃ₗ[F] Subalgebra.center F (Matrix (Fin n) (Fin n) R) :=
    { toFun := fun x => ⟨Matrix.scalar (Fin n) x.1, by
        rw [Subalgebra.mem_center_iff]
        intro M
        ext i j
        simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
        exact (Subalgebra.mem_center_iff.mp x.2) (M i j)⟩
      invFun := fun M => ⟨M.1 i0 i0, by
        rw [Subalgebra.mem_center_iff]
        intro r
        have h := congrFun (congrFun ((Subalgebra.mem_center_iff.mp M.2) (Matrix.scalar (Fin n) r)) i0) i0
        simpa [Matrix.scalar_apply] using h⟩
      left_inv := fun x => Subtype.ext (by simp [Matrix.scalar_apply])
      right_inv := fun M => by
        ext i j
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl]
          have h := congrFun (congrFun
            ((Subalgebra.mem_center_iff.mp M.2) (Matrix.single i0 i (1 : R))) i0) i
          simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero,
            ite_mul, one_mul, zero_mul, true_and, and_true,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
          exact h.symm
        · rw [if_neg hij]
          have h := congrFun (congrFun
            ((Subalgebra.mem_center_iff.mp M.2) (Matrix.single j j (1 : R))) i) j
          simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero,
            ite_mul, one_mul, zero_mul, and_true,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
          have hL : ∑ k : Fin n, (if j = i ∧ j = k then M.1 k j else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            simp [Ne.symm hij]
          rw [hL] at h
          exact h
      map_add' := fun _ _ => Subtype.ext (map_add (Matrix.scalar (Fin n)) _ _)
      map_smul' := fun c x => Subtype.ext (by
        ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]) }
  exact ec.finrank_eq.symm

end MatrixCenter

end MO50243

theorem OMA.solution : type_of% @OMA.S_mo_50243.main := by
  intro F A ΔA ΔB ΔC _ _ _ _ _ _ B _ n m k _ _ _ _ _ _ eA eB eC KA KB KC hKA hKB hKC
  have : Module.Finite F B := Submodule.finiteDimensional_of_le (le_top : B.toSubmodule ≤ ⊤)
  let C := Subalgebra.centralizer F (B : Set A)
  have : Module.Finite F C := Submodule.finiteDimensional_of_le (le_top : C.toSubmodule ≤ ⊤)
  obtain ⟨hdim_BC, hC_simple⟩ := MO50243.centralizer_dim_and_simple B
  have hCC : Subalgebra.centralizer F (C : Set A) = B := MO50243.double_centralizer_eq B
  have : NeZero n := neZero_iff.mpr fun hn => by
    subst hn
    have : Subsingleton A := eA.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton A
  have : NeZero m := neZero_iff.mpr fun hm => by
    subst hm
    have : Subsingleton B := eB.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton B
  have : NeZero k := neZero_iff.mpr fun hk => by
    subst hk
    have : IsSimpleRing C := hC_simple
    have : Subsingleton C := eC.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton C
  have : Module.Finite F ΔA := by
    have : Module.Finite F (Matrix (Fin n) (Fin n) ΔA) := Module.Finite.equiv eA.toLinearEquiv
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero NeZero.out⟩
    exact Module.Finite.of_surjective
      ({ toFun := fun M : Matrix (Fin n) (Fin n) ΔA => M i0 i0
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Matrix (Fin n) (Fin n) ΔA →ₗ[F] ΔA)
      (fun d => ⟨Matrix.of fun _ _ => d, rfl⟩)
  have : Module.Finite F ΔB := by
    have : Module.Finite F (Matrix (Fin m) (Fin m) ΔB) := Module.Finite.equiv eB.toLinearEquiv
    let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero NeZero.out⟩
    exact Module.Finite.of_surjective
      ({ toFun := fun M : Matrix (Fin m) (Fin m) ΔB => M i0 i0
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Matrix (Fin m) (Fin m) ΔB →ₗ[F] ΔB)
      (fun d => ⟨Matrix.of fun _ _ => d, rfl⟩)
  have : Module.Finite F ΔC := by
    have : Module.Finite F (Matrix (Fin k) (Fin k) ΔC) := Module.Finite.equiv eC.toLinearEquiv
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero NeZero.out⟩
    exact Module.Finite.of_surjective
      ({ toFun := fun M : Matrix (Fin k) (Fin k) ΔC => M i0 i0
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Matrix (Fin k) (Fin k) ΔC →ₗ[F] ΔC)
      (fun d => ⟨Matrix.of fun _ _ => d, rfl⟩)
  have hfinA : Module.finrank F A = n ^ 2 * Module.finrank F ΔA := by
    rw [eA.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hfinB : Module.finrank F B = m ^ 2 * Module.finrank F ΔB := by
    rw [eB.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hfinC : Module.finrank F C = k ^ 2 * Module.finrank F ΔC := by
    rw [eC.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hpart1 : m ^ 2 * Module.finrank F ΔB * (k ^ 2 * Module.finrank F ΔC) =
      n ^ 2 * Module.finrank F ΔA := by
    rw [← hfinB, ← hfinC, ← hfinA]
    exact hdim_BC
  refine ⟨hpart1, ?_⟩
  have hZA : Module.finrank F (Subalgebra.center F ΔA) = 1 := by
    rw [← MO50243.finrank_center_matrix (n := n), ← MO50243.finrank_center_of_algEquiv eA]
    rw [Algebra.IsCentral.center_eq_bot F A]
    have ebot : (⊥ : Subalgebra F A) ≃ₗ[F] F :=
      (Algebra.botEquiv F A).toLinearEquiv
    rw [ebot.finrank_eq, Module.finrank_self]
  have hZB : Module.finrank F (Subalgebra.center F ΔB) = Module.finrank F ↥(B ⊓ C) := by
    rw [← MO50243.finrank_center_matrix (n := m), ← MO50243.finrank_center_of_algEquiv eB]
    let eZB : Subalgebra.center F B ≃ₗ[F] ↥(B ⊓ C) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          show x.1.1 ∈ Subalgebra.centralizer F (B : Set A)
          rw [Subalgebra.mem_centralizer_iff]
          intro b hb
          exact congrArg Subtype.val ((Subalgebra.mem_center_iff.mp x.2) ⟨b, hb⟩)⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
          rw [Subalgebra.mem_center_iff]
          intro b
          have hy2 : y.1 ∈ Subalgebra.centralizer F (B : Set A) := y.2.2
          rw [Subalgebra.mem_centralizer_iff] at hy2
          exact Subtype.ext (hy2 b.1 b.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eZB.finrank_eq
  have hZC : Module.finrank F (Subalgebra.center F ΔC) = Module.finrank F ↥(B ⊓ C) := by
    rw [← MO50243.finrank_center_matrix (n := k), ← MO50243.finrank_center_of_algEquiv eC]
    let eZC : Subalgebra.center F C ≃ₗ[F] ↥(B ⊓ C) :=
      { toFun := fun x => ⟨x.1.1, by
          rw [← hCC]
          show x.1.1 ∈ Subalgebra.centralizer F (C : Set A)
          rw [Subalgebra.mem_centralizer_iff]
          intro c hc
          exact congrArg Subtype.val ((Subalgebra.mem_center_iff.mp x.2) ⟨c, hc⟩), x.1.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.2⟩, by
          rw [Subalgebra.mem_center_iff]
          intro c
          have hc2 : c.1 ∈ Subalgebra.centralizer F (B : Set A) := c.2
          rw [Subalgebra.mem_centralizer_iff] at hc2
          exact Subtype.ext (hc2 y.1 y.2.1).symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eZC.finrank_eq
  have hΔA := MO50243.maxSubfield_dim KA hKA
  have hΔB := MO50243.maxSubfield_dim KB hKB
  have hΔC := MO50243.maxSubfield_dim KC hKC
  rw [hZA, one_mul] at hΔA
  rw [hZB] at hΔB
  rw [hZC] at hΔC
  have hsq : (m * k * Module.finrank KB ΔB * Module.finrank KC ΔC * Module.finrank F ↥(B ⊓ C)) ^ 2 =
      (n * Module.finrank KA ΔA) ^ 2 := by
    have h1 := hpart1
    rw [hΔA, hΔB, hΔC] at h1
    linarith [show (m * k * Module.finrank KB ΔB * Module.finrank KC ΔC *
        Module.finrank F ↥(B ⊓ C)) ^ 2 =
        m ^ 2 * (Module.finrank F ↥(B ⊓ C) * Module.finrank KB ΔB ^ 2) *
          (k ^ 2 * (Module.finrank F ↥(B ⊓ C) * Module.finrank KC ΔC ^ 2)) by ring,
      show (n * Module.finrank KA ΔA) ^ 2 = n ^ 2 * Module.finrank KA ΔA ^ 2 by ring]
  dsimp only [C] at hsq
  exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq

