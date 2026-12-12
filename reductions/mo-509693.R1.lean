import OMAStatements.S_mo_509693
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Countable.Small

/-!
A normal subgroup with finite-index lower central terms already supplies the
required semidirect product if its quotient is finite or virtually infinite
cyclic. More generally, a section over a finite-index subgroup of the
quotient suffices. No residual hypothesis is needed for this splitting step.
-/

namespace OMA.R_mo_509693_R1

open OMA.S_mo_509693

universe u

private def Conclusion (G : Type u) [Group G] : Prop :=
  ∃ (H : Subgroup G) (_ : H.FiniteIndex) (N : Subgroup H) (_ : N.Normal)
    (K Q : Type u) (_ : Group K) (_ : Group Q) (action : Q →* MulAut K),
    Infinite K ∧ hasFiniteIndexLowerCentralSeries K ∧
      Nonempty ((H ⧸ N) ≃* (K ⋊[action] Q))

private theorem split_over_section {G : Type u} [Group G]
    (K : Subgroup G) [K.Normal] (Q : Subgroup (G ⧸ K)) [Q.FiniteIndex]
    (s : Q →* G) (hs : ∀ q : Q, QuotientGroup.mk' K (s q) = q.val)
    (hK : Infinite K) (hcs : hasFiniteIndexLowerCentralSeries K) : Conclusion G := by
  classical
  let π := QuotientGroup.mk' K
  let H := Q.comap π
  have hidx : H.FiniteIndex := ⟨by
    change (Q.comap π).index ≠ 0
    rw [Q.index_comap_of_surjective (QuotientGroup.mk'_surjective K)]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  let i : K →* H := K.subtype.codRestrict H fun x => by
    change π x.val ∈ Q
    have hx : π x.val = 1 := (QuotientGroup.eq_one_iff x.val).mpr x.property
    rw [hx]
    exact Q.one_mem
  let t : Q →* H := s.codRestrict H fun q => by
    change π (s q) ∈ Q
    rw [hs q]
    exact q.property
  let φ : Q →* MulAut K := K.normalizerMonoidHom.comp
    (s.codRestrict (Subgroup.normalizer (K : Set G)) (fun q => by
      rw [K.normalizer_eq_top]
      exact Subgroup.mem_top (s q)))
  let f : K ⋊[φ] Q →* H := SemidirectProduct.lift i t (by
    intro q
    ext x
    rfl)
  have fval (x : K ⋊[φ] Q) : (f x).val = x.left.val * s x.right := rfl
  have fquot (x : K ⋊[φ] Q) : π (f x).val = x.right.val := by
    have hx : π x.left.val = 1 := (QuotientGroup.eq_one_iff x.left.val).mpr x.left.property
    rw [fval, map_mul, hx, one_mul, hs]
  have finj : Function.Injective f := by
    intro x y eq
    have hr : x.right = y.right := Subtype.ext (by rw [← fquot, ← fquot, eq])
    have hl : x.left = y.left := Subtype.ext (by
      have h := congrArg (fun z : H => z.val) eq
      rw [fval, fval, hr] at h
      exact mul_right_cancel h)
    exact SemidirectProduct.ext hl hr
  have fsurj : Function.Surjective f := by
    intro x
    let q : Q := ⟨π x.val, x.property⟩
    let k : K := ⟨x.val * (s q)⁻¹, (QuotientGroup.eq_one_iff _).mp (by
      change π (x.val * (s q)⁻¹) = 1
      rw [map_mul, map_inv, hs]
      exact mul_inv_cancel _)⟩
    refine ⟨⟨k, q⟩, Subtype.ext ?_⟩
    change (x.val * (s q)⁻¹) * s q = x.val
    exact inv_mul_cancel_right _ _
  exact ⟨H, hidx, ⊥, inferInstance, K, Q, inferInstance, inferInstance, φ, hK, hcs,
    ⟨QuotientGroup.quotientBot.trans (MulEquiv.ofBijective f ⟨finj, fsurj⟩).symm⟩⟩

/-- An infinite normal subgroup with finite-index lower central terms and a
finite quotient gives a semidirect product with trivial complement. -/
private theorem split_over_finite {G : Type u} [Group G] (K : Subgroup G) [K.Normal]
    [Finite (G ⧸ K)] (hK : Infinite K) (hcs : hasFiniteIndexLowerCentralSeries K) : Conclusion G := by
  exact split_over_section K ⊥ 1 (fun q => (Subgroup.mem_bot.mp q.property).symm) hK hcs

/-- A generator of an infinite cyclic subgroup lifts to a section by taking
its integer powers. This applies to any finite-index infinite cyclic subgroup
of the quotient. -/
private theorem split_over_infinite_cyclic {G : Type u} [Group G]
    (K : Subgroup G) [K.Normal] (Q : Subgroup (G ⧸ K)) [Q.FiniteIndex] [Infinite Q] [IsCyclic Q]
    (hK : Infinite K) (hcs : hasFiniteIndexLowerCentralSeries K) : Conclusion G := by
  classical
  let e : Multiplicative ℤ ≃* Q := intCyclicMulEquiv
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective K (e (Multiplicative.ofAdd 1)).val
  let powers := zpowersHom G g
  let inclusion := Q.subtype.comp e.toMonoidHom
  have agree : (QuotientGroup.mk' K).comp powers = inclusion := by
    apply MonoidHom.ext_mint
    simpa [powers, inclusion] using hg
  apply split_over_section K Q (powers.comp e.symm.toMonoidHom) _ hK hcs
  intro q
  simpa [inclusion] using DFunLike.congr_fun agree (e.symm q)

/-- Commuting lifts of the basis of a free abelian subgroup extend to a section. -/
theorem commuting_lifts_section {G : Type u} [Group G] (K : Subgroup G) [K.Normal]
    (Q : Subgroup (G ⧸ K)) {m : ℕ} (e : (Fin m → Multiplicative ℤ) ≃* Q)
    (lift : Fin m → G) (comm : Pairwise (fun i j => Commute (lift i) (lift j)))
    (hl : ∀ i, QuotientGroup.mk' K (lift i) = (e (Pi.mulSingle i (Multiplicative.ofAdd 1))).val) :
    ∃ s : Q →* G, ∀ q : Q, QuotientGroup.mk' K (s q) = q.val := by
  let powers (i : Fin m) := zpowersHom G (lift i)
  let s := MonoidHom.noncommPiCoprod powers (fun i j hij x y =>
    (comm hij).zpow_zpow x.toAdd y.toAdd)
  let inclusion := Q.subtype.comp e.toMonoidHom
  have agree : (QuotientGroup.mk' K).comp s = inclusion := by
    apply MonoidHom.pi_ext
    intro i x
    have onAxis : (QuotientGroup.mk' K).comp (powers i) =
        inclusion.comp (MonoidHom.mulSingle (fun _ : Fin m => Multiplicative ℤ) i) := by
      apply MonoidHom.ext_mint
      simpa [powers, inclusion, MonoidHom.mulSingle_apply] using hl i
    change (QuotientGroup.mk' K) (s (Pi.mulSingle i x)) = inclusion (Pi.mulSingle i x)
    rw [show s (Pi.mulSingle i x) = powers i x from
      MonoidHom.noncommPiCoprod_mulSingle powers i x]
    exact DFunLike.congr_fun onAxis x
  refine ⟨s.comp e.symm.toMonoidHom, fun q => ?_⟩
  simpa [inclusion] using DFunLike.congr_fun agree (e.symm q)

universe v

private noncomputable def subEquiv {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) (S : Subgroup A) : S ≃* S.map e.toMonoidHom :=
  S.equivMapOfInjective e.toMonoidHom e.injective

private theorem index_map {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) (S : Subgroup A) : (S.map e.toMonoidHom).FiniteIndex ↔ S.FiniteIndex := by
  simp only [Subgroup.finiteIndex_iff]
  have eq := Subgroup.index_map_equiv S e
  change (S.map e.toMonoidHom).index = S.index at eq
  rw [eq]

private theorem map_lower_top {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) (n : ℕ) :
    (((⊤ : Subgroup A).lowerCentralSeries n).map e.toMonoidHom) =
      (⊤ : Subgroup B).lowerCentralSeries n := by
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]

private theorem lower_finite_transport {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) (h : hasFiniteIndexLowerCentralSeries A) :
    hasFiniteIndexLowerCentralSeries B := by
  intro n
  rw [← map_lower_top e n]
  exact (index_map e _).mpr (h n)

private theorem lower_separates_transport {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) (h : (⨅ n : ℕ, (⊤ : Subgroup A).lowerCentralSeries n) = ⊥) :
    (⨅ n : ℕ, (⊤ : Subgroup B).lowerCentralSeries n) = ⊥ := by
  simp only [← map_lower_top e, ← Subgroup.map_iInf e.toMonoidHom e.injective, h,
    Subgroup.map_bot]

private theorem subgroupOf_map {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) (S T : Subgroup A) :
    (S.subgroupOf T).map (subEquiv e T).toMonoidHom =
      (S.map e.toMonoidHom).subgroupOf (T.map e.toMonoidHom) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.val, hy, rfl⟩
  · rintro ⟨y, hy, eq⟩
    let y' := (subEquiv e T).symm x
    have info : (subEquiv e T) y' = x := (subEquiv e T).apply_symm_apply x
    have ey : y = y'.val := e.injective (eq.trans (congrArg Subtype.val info).symm)
    exact ⟨y', show y'.val ∈ S from ey ▸ hy, info⟩

private theorem hirsch_transport {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) (h : ℕ) (ha : virtuallyNilpotentWithHirschBound A h) :
    virtuallyNilpotentWithHirschBound B h := by
  obtain ⟨N, hN, hn, r, S, h0, hr, hle, hc, card⟩ := ha
  let E := subEquiv e N
  let T (i : ℕ) := (S i).map E.toMonoidHom
  have hnorm (i : Fin r) : ((T (i.val + 1)).subgroupOf (T i.val)).Normal := by
    obtain ⟨ni, _⟩ := hc i
    rw [← subgroupOf_map E (S (i.val + 1)) (S i.val)]
    exact ni.map _ (subEquiv E (S i.val)).surjective
  let factors (i : Fin r) :
      let _ := (hc i).choose
      let _ := hnorm i
      (S i.val ⧸ (S (i.val + 1)).subgroupOf (S i.val)) ≃*
        (T i.val ⧸ (T (i.val + 1)).subgroupOf (T i.val)) := by
    let _ := (hc i).choose
    let _ := hnorm i
    exact QuotientGroup.congr _ _ (subEquiv E (S i.val)) (subgroupOf_map E _ _)
  let _ := hn
  refine ⟨N.map e.toMonoidHom, (index_map e N).mpr hN, ?_, r, T, ?_, ?_, ?_, ?_, ?_⟩
  · exact Group.nilpotent_of_surjective E.toMonoidHom E.surjective
  · exact (congrArg (fun P : Subgroup N => P.map E.toMonoidHom) h0).trans
      (Subgroup.map_top_of_surjective _ E.surjective)
  · exact (congrArg (fun P : Subgroup N => P.map E.toMonoidHom) hr).trans (Subgroup.map_bot _)
  · exact fun i => Subgroup.map_mono (hle i)
  · intro i
    let _ := (hc i).choose
    let _ := hnorm i
    let _ := (hc i).choose_spec
    exact ⟨hnorm i, isCyclic_of_surjective (factors i).toMonoidHom (factors i).surjective⟩
  · have eq := Nat.card_congr (Equiv.subtypeEquivRight fun i => by
      let _ := (hc i).choose
      let _ := hnorm i
      exact (factors i).toEquiv.infinite_iff)
    exact eq.symm.le.trans card

private theorem quotient_hirsch_transport {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) (h : ℕ)
    (hb : ∀ N : Subgroup B, ∀ _ : N.Normal, N ≠ ⊥ →
      virtuallyNilpotentWithHirschBound (B ⧸ N) h) :
    ∀ N : Subgroup A, ∀ _ : N.Normal, N ≠ ⊥ → virtuallyNilpotentWithHirschBound (A ⧸ N) h := by
  intro N hn hne
  let _ : (N.map e.toMonoidHom).Normal := hn.map _ e.surjective
  have hne' : N.map e.toMonoidHom ≠ ⊥ := fun h => hne (
    (Subgroup.map_injective e.injective) (h.trans (Subgroup.map_bot _).symm))
  let E := QuotientGroup.congr N (N.map e.toMonoidHom) e rfl
  exact hirsch_transport E.symm h (hb _ inferInstance hne')

private theorem residual_transport {A : Type u} {B : Type v} [Group A] [Group B]
    [Group.ResiduallyFinite A] (e : A ≃* B) : Group.ResiduallyFinite B := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x ≠ 1 := fun h => hy (by simp [h])
  obtain ⟨S, hi, hs⟩ := Group.residuallyFinite_iff_exists_finiteIndex.mp inferInstance x hx
  refine ⟨S.map e.toMonoidHom, (index_map e S).mpr hi, ?_⟩
  rintro ⟨z, hz, h⟩
  exact hs (e.injective h ▸ hz)

private theorem conclusion_transport {A : Type} {B : Type u} [Group A] [Group B]
    (e : A ≃* B) (hc : Conclusion A) : Conclusion B := by
  obtain ⟨H, hi, N, hn, K, Q, _, _, act, kinf, klower, ⟨iso⟩⟩ := hc
  let E := subEquiv e H
  let _ : (N.map E.toMonoidHom).Normal := hn.map _ E.surjective
  let qiso := QuotientGroup.congr N (N.map E.toMonoidHom) E rfl
  let ek : K ≃* ULift.{u} K := MulEquiv.ulift.symm
  let eq : Q ≃* ULift.{u} Q := MulEquiv.ulift.symm
  exact ⟨H.map e.toMonoidHom, (index_map e H).mpr hi, N.map E.toMonoidHom, inferInstance,
    ULift.{u} K, ULift.{u} Q, inferInstance, inferInstance,
    (MulAut.congr ek).toMonoidHom.comp (act.comp eq.symm.toMonoidHom),
    ek.toEquiv.infinite_iff.mp kinf, lower_finite_transport ek klower,
    ⟨qiso.symm.trans (iso.trans (SemidirectProduct.congr' (φ₁ := act) ek eq))⟩⟩

private theorem fg_countable (G : Type u) [Group G] [Group.FG G] : Countable G := by
  obtain ⟨A, hA, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  let _ : Finite A := hA
  exact hf.countable

/-- A virtually abelian quotient remains only if no section exists over any
finite-index subgroup of the quotient. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G] (h : ℕ),
    (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥ →
    (∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ →
      virtuallyNilpotentWithHirschBound (G ⧸ N) h) →
    ∀ (K : Subgroup G) (_ : K.Normal), Infinite K → hasFiniteIndexLowerCentralSeries K →
      (∀ A : Subgroup (G ⧸ K), A.FiniteIndex →
        ¬ ∃ s : A →* G, ∀ a : A, QuotientGroup.mk' K (s a) = a.val) →
      (∃ A : Subgroup (G ⧸ K), A.FiniteIndex ∧ IsMulCommutative A) →
      ∃ (H : Subgroup G) (_ : H.FiniteIndex) (N : Subgroup H) (_ : N.Normal)
        (L Q : Type) (_ : Group L) (_ : Group Q) (act : Q →* MulAut L),
        Infinite L ∧ hasFiniteIndexLowerCentralSeries L ∧ Nonempty ((H ⧸ N) ≃* (L ⋊[act] Q))

/-- Handle the nonsplit case when the quotient has no finite-index abelian subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G] (h : ℕ),
    (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥ →
    (∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ →
      virtuallyNilpotentWithHirschBound (G ⧸ N) h) →
    ∀ (K : Subgroup G) (_ : K.Normal), Infinite K → hasFiniteIndexLowerCentralSeries K →
      (∀ A : Subgroup (G ⧸ K), A.FiniteIndex →
        ¬ ∃ s : A →* G, ∀ a : A, QuotientGroup.mk' K (s a) = a.val) →
      (∀ A : Subgroup (G ⧸ K), A.FiniteIndex → ¬ IsMulCommutative A) →
      ∃ (H : Subgroup G) (_ : H.FiniteIndex) (N : Subgroup H) (_ : N.Normal)
        (L Q : Type) (_ : Group L) (_ : Group Q) (act : Q →* MulAut L),
        Infinite L ∧ hasFiniteIndexLowerCentralSeries L ∧ Nonempty ((H ⧸ N) ≃* (L ⋊[act] Q))

theorem main : H1 → H2 → type_of% @OMA.S_mo_509693.main := by
  intro abelian nonabelian
  have small (A : Type) [Group A] [Group.FG A] [Group.ResiduallyFinite A]
      (h : ℕ) (hnil : (⨅ n : ℕ, (⊤ : Subgroup A).lowerCentralSeries n) = ⊥)
      (hquot : ∀ N : Subgroup A, ∀ _ : N.Normal, N ≠ ⊥ →
        virtuallyNilpotentWithHirschBound (A ⧸ N) h)
      (K : Subgroup A) [K.Normal] (kinf : Infinite K)
      (hcs : hasFiniteIndexLowerCentralSeries K) : Conclusion A := by
    classical
    by_cases fin : Finite (A ⧸ K)
    · exact split_over_finite K kinf hcs
    by_cases virt : ∃ Q : Subgroup (A ⧸ K), Q.FiniteIndex ∧ Infinite Q ∧ IsCyclic Q
    · obtain ⟨Q, qindex, qinf, qcyc⟩ := virt
      exact split_over_infinite_cyclic K Q kinf hcs
    by_cases sectionExists : ∃ Q : Subgroup (A ⧸ K), Q.FiniteIndex ∧
        ∃ s : Q →* A, ∀ q : Q, QuotientGroup.mk' K (s q) = q.val
    · obtain ⟨Q, _, s, hs⟩ := sectionExists
      exact split_over_section K Q s hs kinf hcs
    have noSection (Q : Subgroup (A ⧸ K)) (hQ : Q.FiniteIndex) :
        ¬ ∃ s : Q →* A, ∀ q : Q, QuotientGroup.mk' K (s q) = q.val :=
      fun hs => sectionExists ⟨Q, hQ, hs⟩
    by_cases ab : ∃ Q : Subgroup (A ⧸ K), Q.FiniteIndex ∧ IsMulCommutative Q
    · exact abelian A h hnil hquot K inferInstance kinf hcs noSection ab
    · exact nonabelian A h hnil hquot K inferInstance kinf hcs noSection (fun Q hi ha => ab ⟨Q, hi, ha⟩)
  rintro G _ _ _ h hnil hquot ⟨K, knorm, kinf, hcs⟩
  let _ := fg_countable G
  let A : Type := Shrink.{0} G
  let e : G ≃* A := Shrink.mulEquiv.symm
  let _ : Group.FG A := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  let _ : Group.ResiduallyFinite A := residual_transport e
  let L := K.map e.toMonoidHom
  let _ : L.Normal := knorm.map _ e.surjective
  let E := subEquiv e K
  exact conclusion_transport e.symm (small A h (lower_separates_transport e hnil)
    (quotient_hirsch_transport e.symm h hquot) L (E.toEquiv.infinite_iff.mp kinf)
    (lower_finite_transport E hcs))

end OMA.R_mo_509693_R1
