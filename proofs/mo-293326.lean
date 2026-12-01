import OMAStatements.S_mo_293326
import Mathlib

open CategoryTheory

namespace OMA.W222

open OMA.S_mo_293326

universe w

theorem circ_div (n : ℕ) (hn : n ≠ 0) (x : AddCircle (1 : ℚ)) :
    ∃ y : AddCircle (1 : ℚ), n • y = x := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((q / n : ℚ) : AddCircle (1 : ℚ)), ?_⟩
  rw [← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  field_simp

theorem embed_td (A : Type w) [AddCommGroup A] (hA : IsAddTorsion A) :
    IsSubgroupOf TorsionDivisible A := by
  let P := CharacterModule A → AddCircle (1 : ℚ)
  let B := AddCommGroup.torsion P
  have memB : ∀ y : P, y ∈ B ↔ ∃ k : ℕ, 0 < k ∧ k • y = 0 := fun y =>
    isOfFinAddOrder_iff_nsmul_eq_zero
  let f : A →+ B :=
    { toFun := fun a => ⟨fun c => c a, by
        obtain ⟨k, hk, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hA a)
        refine (memB _).mpr ⟨k, hk, ?_⟩
        funext c
        change k • c a = (0 : AddCircle (1 : ℚ))
        rw [← map_nsmul, hk0, map_zero]⟩
      map_zero' := Subtype.ext (funext fun c => map_zero c)
      map_add' := fun a b => Subtype.ext (funext fun c => map_add c a b) }
  refine ⟨B, inferInstance, ⟨?_, ?_⟩, f, ?_⟩
  · intro x
    obtain ⟨k, hk, hk0⟩ := (memB x.1).mp x.2
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, ?_⟩
    ext1; simpa using hk0
  · intro n hn t
    choose y hy using fun c => circ_div n hn (t.1 c)
    obtain ⟨k, hk, hk0⟩ := (memB t.1).mp t.2
    have hyB : y ∈ B := by
      refine (memB y).mpr ⟨k * n, Nat.mul_pos hk (Nat.pos_of_ne_zero hn), ?_⟩
      have : n • y = t.1 := funext hy
      rw [show k * n = n * k from Nat.mul_comm _ _, mul_nsmul, this, hk0]
    refine ⟨⟨y, hyB⟩, ?_⟩
    ext1
    exact funext hy
  · intro a b hab
    have h : ∀ c : CharacterModule A, c (a - b) = 0 := by
      intro c
      have := congrArg (fun z : B => z.1 c) hab
      change c a = c b at this
      rw [map_sub, this, sub_self]
    exact sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply h)

theorem sub_to_subq (P : GroupProperty.{w}) (A : Type w) [AddCommGroup A]
    (h : IsSubgroupOf P A) : IsSubquotientOf P A := by
  obtain ⟨B, hB, hP, f, hf⟩ := h
  let _ := hB
  refine ⟨B, hB, hP, f.range, (AddMonoidHom.ofInjective hf).symm.toAddMonoidHom, ?_⟩
  exact (AddMonoidHom.ofInjective hf).symm.surjective

theorem subq_fg_finite (A : Type w) [AddCommGroup A] (h : IsSubquotientOf FinitelyGenerated A)
    (hA : IsAddTorsion A) : Finite A := by
  obtain ⟨B, hB, hP, S, f, hf⟩ := h
  let _ := hB
  have hBf : Module.Finite ℤ B := Module.Finite.iff_addGroup_fg.mpr hP
  have hSf : Module.Finite ℤ S := by
    have : (AddSubgroup.toIntSubmodule S).FG := IsNoetherian.noetherian _
    exact Module.Finite.iff_fg.mpr this
  have hAf : Module.Finite ℤ A :=
    Module.Finite.of_surjective f.toIntLinearMap hf
  exact Module.finite_of_fg_torsion A (isAddTorsion_iff_isTorsion_int.mp hA)

end OMA.W222

namespace OMA.W222

open OMA.S_mo_293326

universe w

theorem disc_cmap (G V : Type*) [TopologicalSpace G] [CompactSpace G] [TopologicalSpace V]
    [DiscreteTopology V] : DiscreteTopology C(G, V) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun f => ?_
  have hfin : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  have hW : IsOpen (⋂ v ∈ Set.range f, {g : C(G, V) | Set.MapsTo g (f ⁻¹' {v}) {v}}) := by
    refine hfin.isOpen_biInter fun v _ => ?_
    exact ContinuousMap.isOpen_setOfPred_mapsTo
      ((isClosed_discrete {v}).preimage f.continuous).isCompact (isOpen_discrete _)
  convert hW using 1
  ext g
  simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro rfl v _ x hx; exact hx
  · intro h
    ext x
    exact h (f x) ⟨x, rfl⟩ (show f x ∈ ({f x} : Set V) from rfl)

theorem tors_cmap (G V : Type*) [TopologicalSpace G] [CompactSpace G] [TopologicalSpace V]
    [DiscreteTopology V] [AddCommGroup V] [IsTopologicalAddGroup V] (hV : IsAddTorsion V)
    (f : C(G, V)) : IsOfFinAddOrder f := by
  have hfin : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨∏ v ∈ hfin.toFinset, addOrderOf v, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ => (hV v).addOrderOf_pos
  · ext x
    simp only [ContinuousMap.coe_nsmul, Pi.smul_apply, ContinuousMap.zero_apply]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    exact Finset.dvd_prod_of_mem _ (by simp)

theorem homology_torsion (S : ShortComplex (TopModuleCat.{w} ℤ))
    (h : ∀ x : S.X₂, IsOfFinAddOrder x) : IsAddTorsion S.homology := by
  let D : S.LeftHomologyData :=
    ⟨_, _, _, _, _, TopModuleCat.isLimitKer _, by simp, TopModuleCat.isColimitCoker _⟩
  let e := D.homologyIso
  intro y
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective _ (e.hom y)
  obtain ⟨k, hk, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h z.1)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, ?_⟩
  have hz0 : k • z = 0 := Subtype.ext (by simpa using hk0)
  calc k • y = e.inv (e.hom (k • y)) := (e.hom_inv_id_apply _).symm
    _ = e.inv (k • e.hom y) := by rw [map_nsmul]
    _ = 0 := by rw [← hz, ← map_nsmul, hz0, map_zero, map_zero]

theorem coh_torsion (G : Type w) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (M : TopRep.{w} ℤ G) [DiscreteTopology M] (hM : IsAddTorsion M) (i : ℕ) :
    IsAddTorsion (continuousCohomology i M) := by
  have key : ∀ n, DiscreteTopology (TopRep.resolutionX M n) ∧
      IsAddTorsion (TopRep.resolutionX M n) := by
    intro n
    induction n with
    | zero => exact ⟨inferInstance, hM⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      exact ⟨disc_cmap G (TopRep.resolutionX M n), tors_cmap G _ h2⟩
  apply homology_torsion
  intro x
  obtain ⟨k, hk, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((key (i + 1)).2 x.1)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, Subtype.ext hk0⟩

end OMA.W222

namespace OMA.W222

open OMA.S_mo_293326

def QZ : Type := AddCircle (1 : ℚ)
instance : AddCommGroup QZ := inferInstanceAs (AddCommGroup (AddCircle (1 : ℚ)))
instance : TopologicalSpace QZ := ⊥
instance : DiscreteTopology QZ := ⟨rfl⟩

noncomputable def rho1 : ContRepresentation ℤ ℤˣ QZ :=
  ContRepresentation.ofMonoidHom
    ((algebraMap ℤ (QZ →L[ℤ] QZ)).toMonoidHom.comp (Units.coeHom ℤ))

noncomputable abbrev M1 : TopRep.{0} ℤ ℤˣ := TopRep.of rho1

theorem rho1_apply (u : ℤˣ) (v : QZ) : rho1 u v = (u : ℤ) • v := by
  change ((Int.castRingHom (QZ →L[ℤ] QZ)) (u : ℤ)) v = _
  simp

theorem qz_td : TorsionDivisible QZ := by
  refine ⟨fun x => ?_, fun n hn x => circ_div n hn x⟩
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective (show AddCircle (1 : ℚ) from x)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q.den, q.pos, ?_⟩
  change q.den • ((q : ℚ) : AddCircle (1 : ℚ)) = 0
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
  refine ⟨q.num, ?_⟩
  rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
  exact (Rat.mul_den_eq_num q).symm

theorem part1 : ¬ HoldsInCohomology.{0} TorsionDivisible TorsionDivisible := by
  intro h
  have hc : Continuous (fun p : ℤˣ × M1 => M1.ρ p.1 p.2) := continuous_of_discreteTopology
  have hH := h ℤˣ M1 hc qz_td 0
  let e := ContinuousCohomology.zeroIso M1
  let half : QZ := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  have hhalf_ne : half ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ)) (x := (1 / 2 : ℚ))).mp h0
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : (2 : ℚ) * n = 1 := by rw [hn]; norm_num
    have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  have hneg : -half = half := by
    rw [neg_eq_iff_add_eq_zero]
    change ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) + ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0
    rw [← AddCircle.coe_add]
    norm_num
  have hinv : half ∈ M1.ρ.invariants := by
    intro u
    change rho1 u half = half
    rw [rho1_apply]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp [hneg]
  let halfI : M1.ρ.invariants := ⟨half, hinv⟩
  obtain ⟨y, hy⟩ := hH.2 2 (by norm_num) (e.inv halfI)
  have hw : 2 • e.hom y = halfI := by
    have := congrArg e.hom hy
    simp only at this
    rw [map_nsmul] at this
    rw [this]
    exact e.inv_hom_id_apply halfI
  have hw1 : M1.ρ (-1) (e.hom y).1 = (e.hom y).1 := (e.hom y).2 (-1)
  change rho1 (-1) (e.hom y).1 = (e.hom y).1 at hw1
  rw [rho1_apply] at hw1
  have h2 : half = 2 • (e.hom y).1 := by
    have := congrArg Subtype.val hw
    exact this.symm
  apply hhalf_ne
  rw [h2, two_nsmul]
  nth_rewrite 1 [← hw1]
  simp

end OMA.W222

namespace OMA.W222

open OMA.S_mo_293326 CategoryTheory

abbrev G2 := Multiplicative (ℕ → ZMod 2)

noncomputable abbrev M2 : TopRep.{0} ℤ G2 := TopRep.of (ContRepresentation.trivial ℤ G2 (ZMod 2))

def chi (k : ℕ) (g : G2) : ZMod 2 := (Multiplicative.toAdd g) k

theorem chi_cont (k : ℕ) : Continuous (chi k) :=
  (continuous_apply k).comp continuous_toAdd

def Fk (k : ℕ) : C(G2, C(G2, ZMod 2)) :=
  ContinuousMap.curry ⟨fun p : G2 × G2 => chi k p.2 - chi k p.1,
    ((chi_cont k).comp continuous_snd).sub ((chi_cont k).comp continuous_fst)⟩

theorem Fk_apply (k : ℕ) (x y : G2) : Fk k x y = chi k y - chi k x := rfl

theorem Fk_inv (k : ℕ) : Fk k ∈ (TopRep.resolutionX M2 2).ρ.invariants := by
  intro g
  ext x y
  change Fk k (g⁻¹ * x) (g⁻¹ * y) = Fk k x y
  simp only [Fk_apply, chi, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply]
  abel

end OMA.W222

namespace OMA.W222

open OMA.S_mo_293326 CategoryTheory

def zk (k : ℕ) : (TopRep.homogeneousCochains M2).X 1 := ⟨Fk k, Fk_inv k⟩

theorem cocyc (k j : ℕ) :
    ((TopRep.homogeneousCochains M2).d 1 j).hom (zk k) = 0 := by
  by_cases hj : j = 2
  · subst hj
    apply Subtype.ext
    have h := TopRep.homogeneousCochains.d_apply M2 1 (zk k)
    refine h.trans ?_
    ext x y z
    rw [TopRep.hom_d_succ, TopRep.hom_d_succ, TopRep.d_zero]
    change Fk k y z - (Fk k x z - Fk k x y) = 0
    simp only [Fk_apply]
    abel
  · rw [(TopRep.homogeneousCochains M2).shape 1 j (by simp; omega)]
    rfl

theorem cobd (j : ℕ) (w : (TopRep.homogeneousCochains M2).X j) :
    ((TopRep.homogeneousCochains M2).d j 1).hom w = 0 := by
  by_cases hj : j = 0
  · subst hj
    apply Subtype.ext
    rw [TopRep.homogeneousCochains.d_apply]
    ext x y
    rw [TopRep.hom_d_succ, TopRep.d_zero]
    change (w.1 : C(G2, ZMod 2)) y - w.1 x = 0
    have := congrArg (fun f : C(G2, ZMod 2) => f x) (w.2 (x * y⁻¹))
    change w.1 ((x * y⁻¹)⁻¹ * x) = w.1 x at this
    rw [show (x * y⁻¹)⁻¹ * x = y by group] at this
    rw [this, sub_self]
  · rw [(TopRep.homogeneousCochains M2).shape j 1 (by simp; omega)]
    rfl

end OMA.W222

namespace OMA.W222

open OMA.S_mo_293326 CategoryTheory

theorem Fk_ne (a b : ℕ) (hab : a ≠ b) : Fk a ≠ Fk b := by
  intro h
  have := congrArg (fun F : C(G2, C(G2, ZMod 2)) => F 1 (Multiplicative.ofAdd (Pi.single a 1))) h
  simp only [Fk_apply, chi, toAdd_one, toAdd_ofAdd, Pi.zero_apply, sub_zero] at this
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab)] at this
  exact one_ne_zero this

theorem partE : ¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubquotientOf FinitelyGenerated) := by
  intro h
  have hc : Continuous (fun p : G2 × M2 => M2.ρ p.1 p.2) := by
    change Continuous (fun p : G2 × ZMod 2 => p.2)
    exact continuous_snd
  have hFG : FinitelyGenerated (ZMod 2) := inferInstance
  have hS := h G2 M2 hc hFG 1
  have htor := coh_torsion G2 M2 (fun x => isOfFinAddOrder_of_finite x) 1
  have hfin := subq_fg_finite _ hS htor
  let K := TopRep.homogeneousCochains M2
  let S := K.sc 1
  let D : S.LeftHomologyData :=
    ⟨_, _, _, _, _, TopModuleCat.isLimitKer _, by simp, TopModuleCat.isColimitCoker _⟩
  let e := D.homologyIso
  have memK : ∀ k, S.g.hom (zk k) = 0 := fun k => cocyc k _
  let ι : ℕ → continuousCohomology 1 M2 := fun k => e.inv (D.π ⟨zk k, memK k⟩)
  have hι : Function.Injective ι := by
    intro a b hab
    have h1 := congrArg e.hom hab
    simp only [ι, Iso.inv_hom_id_apply] at h1
    change Submodule.mkQ _ _ = Submodule.mkQ _ _ at h1
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h1
    obtain ⟨w, hw⟩ := h1
    have h3 := congrArg Subtype.val hw
    have h4 : S.f.hom w = zk a - zk b := h3
    have h5 : S.f.hom w = 0 := cobd _ w
    rw [h5] at h4
    have h6 : (zk a).1 = (zk b).1 := by
      rw [← sub_eq_zero]
      exact congrArg Subtype.val h4.symm
    by_contra hne
    exact Fk_ne a b hne h6
  exact @not_finite _ (Infinite.of_injective ι hι) hfin

end OMA.W222

theorem OMA.solution : type_of% @OMA.S_mo_293326.main := by
  refine ⟨OMA.W222.part1, ?_, ?_, ?_, ?_, OMA.W222.partE⟩
  · intro G _ _ _ _ _ _ M _ hc hP i
    exact OMA.W222.embed_td _ (OMA.W222.coh_torsion G M hP.1 i)
  · intro G _ _ _ _ _ _ M _ hc hP i
    exact OMA.W222.sub_to_subq _ _ (OMA.W222.embed_td _ (OMA.W222.coh_torsion G M hP.1 i))
  · intro h
    apply OMA.W222.partE
    intro G _ _ _ _ _ _ M _ hc hP i
    exact OMA.W222.sub_to_subq _ _
      ⟨_, inferInstance, h G M hc hP i, AddMonoidHom.id _, Function.injective_id⟩
  · intro h
    apply OMA.W222.partE
    intro G _ _ _ _ _ _ M _ hc hP i
    exact OMA.W222.sub_to_subq _ _ (h G M hc hP i)
