import OMAReductions.R_mo_141190_R1
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.CoprodI
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-! A normal subgroup of a direct product that leaves a nontrivial element of a
centerless simple factor alive comes entirely from the other factor. -/

namespace OMA.MO141190

theorem le_ker_snd_of_omits_simple_factor
    {G Q : Type*} [Group G] [Group Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥)
    (N : Subgroup (G × Q)) [hN : N.Normal]
    (q₀ : Q) (homit : ((1 : G), q₀) ∉ N) :
    N ≤ (MonoidHom.snd G Q).ker := by
  let K := N.comap (MonoidHom.inr G Q)
  have hK : K = ⊥ := by
    rcases (inferInstance : K.Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply homit
      show q₀ ∈ K
      rw [h]
      exact Subgroup.mem_top q₀
  rintro ⟨g, q⟩ hx
  change q = 1
  have hq : q ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun t => by
    have hc := N.mul_mem (hN.conj_mem (g, q) hx ((1 : G), t)) (N.inv_mem hx)
    have ht : t * q * t⁻¹ * q⁻¹ ∈ K := by
      change ((1 : G), t * q * t⁻¹ * q⁻¹) ∈ N
      simpa using hc
    rw [hK, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at ht
    exact ht
  rwa [hcenter, Subgroup.mem_bot] at hq


/-- Extending back from the kernel is testable in a single coordinate.
The lift `r` is chosen independently of the subgroup `J`. -/
theorem mem_sup_iff_mem_mul_inv_of_same_image
    {F Q : Type*} [Group F] [Group Q] (f : F →* Q)
    (J R : Subgroup F) [R.Normal] (hJ : J ≤ f.ker) (hR : R ⊓ f.ker ≤ J)
    {x r : F} (hr : r ∈ R) (heq : f x = f r) :
    x ∈ J ⊔ R ↔ x * r⁻¹ ∈ J := by
  constructor
  · intro hx
    obtain ⟨j, hj, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    have hj₁ : f j = 1 := hJ hj
    have htr : t * r⁻¹ ∈ f.ker := by
      change f (t * r⁻¹) = 1
      rw [map_mul, hj₁, one_mul] at heq
      simp [heq]
    have hjr : t * r⁻¹ ∈ J := hR ⟨R.mul_mem ht (R.inv_mem hr), htr⟩
    simpa [mul_assoc] using J.mul_mem hj hjr
  · intro hx
    have h := (J ⊔ R).mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hr)
    simpa using h

/-- Intersecting with the kernel and adjoining `R` recovers the original
subgroup when `R` surjects onto the quotient. -/
theorem inf_ker_sup_eq_of_surjective_on_subgroup
    {F Q : Type*} [Group F] [Group Q] (f : F →* Q)
    (P R : Subgroup F) (hRP : R ≤ P)
    (hR : Function.Surjective (fun r : R => f r)) :
    (P ⊓ f.ker) ⊔ R = P := by
  refine le_antisymm (sup_le inf_le_left hRP) ?_
  intro x hx
  obtain ⟨r, hr⟩ := hR (f x)
  have hk : x * (r : F)⁻¹ ∈ f.ker := by
    change f (x * (r : F)⁻¹) = 1
    simp [hr]
  have hp : x * (r : F)⁻¹ ∈ P := P.mul_mem hx (P.inv_mem (hRP r.property))
  have h := ((P ⊓ f.ker) ⊔ R).mul_mem
    (Subgroup.mem_sup_left ⟨hp, hk⟩) (Subgroup.mem_sup_right r.property)
  simpa using h



/-- Within the lower bound of the band, a single omitted lift detects the
upper bound when the quotient is centerless and simple. -/
theorem le_ker_iff_omits_lift
    {F Q : Type*} [Group F] [Group Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥) (f : F →* Q)
    (R J : Subgroup F) [R.Normal] [J.Normal]
    (hR : Function.Surjective (fun r : R => f r))
    (hRJ : R ⊓ f.ker ≤ J) {z : F} (hz : z ∈ R) (hfz : f z ≠ 1) :
    J ≤ f.ker ↔ z ∉ J := by
  refine ⟨fun h hzJ => hfz (h hzJ), ?_⟩
  intro homit
  let g : F →* (F ⧸ R) × Q := (QuotientGroup.mk' R).prod f
  have hg : Function.Surjective g := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective R a
    obtain ⟨r, hr⟩ := hR ((f x)⁻¹ * b)
    have hrq : QuotientGroup.mk' R (r : F) = 1 :=
      (QuotientGroup.eq_one_iff (r : F)).2 r.property
    refine ⟨x * r, Prod.ext ?_ ?_⟩
    · change QuotientGroup.mk' R (x * r) = a
      rw [map_mul, hrq, mul_one, hx]
    · change f (x * r) = b
      simp [hr]
  let : (J.map g).Normal := Subgroup.Normal.map inferInstance g hg
  have hzq : ((1 : F ⧸ R), f z) ∉ J.map g := by
    intro ht
    obtain ⟨y, hy, hy'⟩ := Subgroup.mem_map.mp ht
    have hyR : y ∈ R := (QuotientGroup.eq_one_iff y).mp (congrArg Prod.fst hy')
    have hfy : f y = f z := congrArg Prod.snd hy'
    have hzy : z * y⁻¹ ∈ R ⊓ f.ker := by
      refine ⟨R.mul_mem hz (R.inv_mem hyR), ?_⟩
      change f (z * y⁻¹) = 1
      simp [hfy]
    apply homit
    simpa using J.mul_mem (hRJ hzy) hy
  intro x hx
  exact le_ker_snd_of_omits_simple_factor hcenter (J.map g) (f z) hzq
    (Subgroup.mem_map_of_mem g hx)



/-- The kernel intersection distinguishes all normal subgroups surjecting
onto the same centerless simple quotient. -/
theorem eq_of_inf_ker_eq_of_surjective_on_subgroups
    {F Q : Type*} [Group F] [Group Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥) (f : F →* Q)
    (N M : Subgroup F) [N.Normal] [M.Normal]
    (hN : Function.Surjective (fun n : N => f n))
    (hM : Function.Surjective (fun m : M => f m))
    (heq : N ⊓ f.ker = M ⊓ f.ker) : N = M := by
  have side (P R : Subgroup F) [P.Normal] [R.Normal]
      (hP : Function.Surjective (fun p : P => f p))
      (hR : Function.Surjective (fun r : R => f r))
      (hPR : P ⊓ f.ker ≤ R) : P ≤ R := by
    intro x hx
    by_cases hfx : f x = 1
    · exact hPR ⟨hx, hfx⟩
    · by_contra hxR
      have hRker := (le_ker_iff_omits_lift hcenter f P R hP hPR hx hfx).mpr hxR
      obtain ⟨y, hy⟩ := hR (f x)
      exact hfx (hy.symm.trans (hRker y.property))
  exact le_antisymm (side N M hN hM (by rw [heq]; exact inf_le_left))
    (side M N hM hN (by rw [← heq]; exact inf_le_left))

open Set

/-- A multiplication table for the finite quotient, plus conjugation by the
chosen generators, gives a finite list normally generating the intersection. -/
theorem normalClosure_singleton_inf_ker_finitelyNormallyGenerated
    {F Q I : Type*} [Group F] [Group Q] [Finite Q] [Finite I]
    (generators : I → F) (hgen : Subgroup.closure (range generators) = ⊤)
    (f : F →* Q) (r : F)
    (hR : Function.Surjective (fun t : Subgroup.normalClosure ({r} : Set F) => f t)) :
    (Subgroup.normalClosure ({r} : Set F) ⊓ f.ker).IsFinitelyNormallyGenerated := by
  classical
  let R := Subgroup.normalClosure ({r} : Set F)
  let lift (q : Q) : F := (hR q).choose
  have lift_mem (q : Q) : lift q ∈ R := (hR q).choose.property
  have lift_eq (q : Q) : f (lift q) = q := (hR q).choose_spec
  let mulRel (p : Q × Q) := lift p.1 * lift p.2 * (lift (p.1 * p.2))⁻¹
  let conjRel (p : I × Q) :=
    generators p.1 * lift p.2 * (generators p.1)⁻¹ *
      (lift (f (generators p.1) * p.2 * (f (generators p.1))⁻¹))⁻¹
  let rRel := r * (lift (f r))⁻¹
  let T := range mulRel ∪ range conjRel ∪ {rRel}
  let H := Subgroup.normalClosure T
  have ht : T.Finite := ((finite_range _).union (finite_range _)).union (finite_singleton _)
  have hr : r ∈ R := Subgroup.subset_normalClosure (by simp)
  have hH : H ≤ R ⊓ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro x ((⟨⟨a, b⟩, rfl⟩ | ⟨⟨i, q⟩, rfl⟩) | rfl)
    · exact ⟨R.mul_mem (R.mul_mem (lift_mem a) (lift_mem b)) (R.inv_mem (lift_mem _)),
        by change f (mulRel (a, b)) = 1; simp [mulRel, lift_eq]⟩
    · exact ⟨R.mul_mem (Subgroup.Normal.conj_mem inferInstance _ (lift_mem q) (generators i))
          (R.inv_mem (lift_mem _)),
        by change f (conjRel (i, q)) = 1; simp [conjRel, lift_eq]⟩
    · exact ⟨R.mul_mem hr (R.inv_mem (lift_mem _)),
        by change f rRel = 1; simp [rRel, lift_eq]⟩
  let π := QuotientGroup.mk' H
  have quotient_mul (a b : Q) : π (lift a) * π (lift b) = π (lift (a * b)) := by
    have hm : mulRel (a, b) ∈ H := Subgroup.subset_normalClosure (Or.inl (Or.inl ⟨(a, b), rfl⟩))
    have hie : π (mulRel (a, b)) = 1 := (QuotientGroup.eq_one_iff _).2 hm
    simpa [mulRel, mul_inv_eq_one] using hie
  let u : Q →* F ⧸ H :=
    { toFun := fun q => π (lift q)
      map_one' := by
        have h := quotient_mul 1 1
        rw [one_mul] at h
        exact mul_left_cancel (h.trans (mul_one _).symm)
      map_mul' := fun a b => (quotient_mul a b).symm }
  have quotient_conj (i : I) (q : Q) :
      π (generators i) * u q * (π (generators i))⁻¹ =
        u (f (generators i) * q * (f (generators i))⁻¹) := by
    have hm : conjRel (i, q) ∈ H := Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨(i, q), rfl⟩))
    have hie : π (conjRel (i, q)) = 1 := (QuotientGroup.eq_one_iff _).2 hm
    simpa [conjRel, u, mul_inv_eq_one] using hie
  let L := u.range.comap π
  have hL : L.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    apply Subgroup.mem_normalizer_iff.mpr
    intro t
    change (π t ∈ u.range) ↔ (π (generators i * t * (generators i)⁻¹) ∈ u.range)
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨_, by rw [← quotient_conj, hq, map_mul, map_mul, map_inv]⟩
    · rintro ⟨q, hq⟩
      let a := f (generators i)
      refine ⟨a⁻¹ * q * a, ?_⟩
      apply mul_left_cancel (a := π (generators i))
      apply mul_right_cancel (b := (π (generators i))⁻¹)
      rw [quotient_conj]
      change u (a * (a⁻¹ * q * a) * a⁻¹) = _
      have ha : a * (a⁻¹ * q * a) * a⁻¹ = q := by group
      rw [ha, hq, map_mul, map_mul, map_inv]
  have hrL : r ∈ L := by
    have hz : rRel ∈ H := Subgroup.subset_normalClosure (Or.inr rfl)
    have hπ : π rRel = 1 := (QuotientGroup.eq_one_iff _).2 hz
    exact ⟨f r, (show π r = π (lift (f r)) by simpa [rRel, mul_inv_eq_one] using hπ).symm⟩
  have hRL : R ≤ L := by
    let : L.Normal := hL
    exact Subgroup.normalClosure_le_normal (singleton_subset_iff.mpr hrL)
  refine ⟨T, ht, le_antisymm hH ?_⟩
  intro x hx
  obtain ⟨q, hq⟩ := hRL hx.1
  have heq : π (lift q) = π x := hq
  have hmem : lift q * x⁻¹ ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (lift q * x⁻¹) = 1
    simp [heq]
  have hfx : f x = 1 := hx.2
  have hfmem : f (lift q * x⁻¹) = 1 := (hH hmem).2
  have hq₁ : q = 1 := by simpa [lift_eq, hfx] using hfmem
  apply (QuotientGroup.eq_one_iff _).mp
  change π x = 1
  rw [← hq, hq₁, map_one]

open OMA.S_mo_141190
open Set Topology

local instance : TopologicalSpace Prop := ⊥

private theorem continuous_mem_coordinate {k : ℕ} (x : FreeGroup (Fin k)) :
    Continuous (fun N : MarkedGroups k => x ∈ N.1) :=
  continuous_iInf_dom (i := x) continuous_induced_dom

theorem isClopen_above_normalClosure {k : ℕ} {S : Set (FreeGroup (Fin k))}
    (hS : S.Finite) :
    IsClopen {J : MarkedGroups k | Subgroup.normalClosure S ≤ J.1} := by
  let : DiscreteTopology Prop := ⟨rfl⟩
  have heq : {J : MarkedGroups k | Subgroup.normalClosure S ≤ J.1} =
      ⋂ w ∈ S, {J : MarkedGroups k | w ∈ J.1} := by
    ext J
    let : J.1.Normal := J.2
    simpa only [Set.mem_ofPred_eq, Set.mem_iInter, Set.subset_def, SetLike.mem_coe] using
      (Subgroup.normalClosure_subset_iff.symm :
        Subgroup.normalClosure S ≤ J.1 ↔ S ⊆ J.1)
  rw [heq]
  apply hS.isClopen_biInter
  intro w _
  simpa [Set.preimage] using
    (isClopen_discrete ({True} : Set Prop)).preimage (continuous_mem_coordinate w)

theorem isClopen_kernelBand
    {k : ℕ} {Q : Type*} [Group Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥) (f : FreeGroup (Fin k) →* Q)
    (R : Subgroup (FreeGroup (Fin k))) [R.Normal]
    (hR : Function.Surjective (fun r : R => f r))
    (hfinite : (R ⊓ f.ker).IsFinitelyNormallyGenerated)
    {z : FreeGroup (Fin k)} (hz : z ∈ R) (hfz : f z ≠ 1) :
    IsClopen {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} := by
  let : DiscreteTopology Prop := ⟨rfl⟩
  have heq :
      {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} =
        {J : MarkedGroups k | R ⊓ f.ker ≤ J.1} ∩ {J : MarkedGroups k | z ∉ J.1} := by
    ext J
    let : J.1.Normal := J.2
    exact and_congr_right fun hRJ => le_ker_iff_omits_lift hcenter f R J.1 hR hRJ hz hfz
  rw [heq]
  apply IsClopen.inter
  · obtain ⟨S, hS, hgen⟩ := hfinite
    rw [← hgen]
    exact isClopen_above_normalClosure hS
  · have hc : IsClopen {J : MarkedGroups k | z ∈ J.1} := by
      simpa [Set.preimage] using
        (isClopen_discrete ({True} : Set Prop)).preimage (continuous_mem_coordinate z)
    exact hc.compl

def kernelIntersection {k : ℕ} {Q : Type*} [Group Q]
    (f : FreeGroup (Fin k) →* Q) (P : MarkedGroups k) : MarkedGroups k := by
  letI : P.1.Normal := P.2
  exact ⟨P.1 ⊓ f.ker, inferInstance⟩

theorem continuous_kernelIntersection {k : ℕ} {Q : Type*} [Group Q]
    (f : FreeGroup (Fin k) →* Q) : Continuous (kernelIntersection f) := by
  apply continuous_iInf_rng.mpr
  intro x
  apply continuous_induced_rng.mpr
  change Continuous (fun P : MarkedGroups k => x ∈ P.1 ⊓ f.ker)
  by_cases hx : x ∈ f.ker
  · simpa only [Subgroup.mem_inf, hx, and_true] using continuous_mem_coordinate x
  · simpa only [Subgroup.mem_inf, hx, and_false] using
      (continuous_const : Continuous (fun _ : MarkedGroups k => False))

theorem injOn_kernelIntersection_of_surjective {k : ℕ} {Q : Type*}
    [Group Q] [IsSimpleGroup Q] (hcenter : Subgroup.center Q = ⊥)
    (f : FreeGroup (Fin k) →* Q) :
    InjOn (kernelIntersection f) {P | Function.Surjective (fun t : P.1 => f t)} := by
  intro P hP N hN hEq
  let : P.1.Normal := P.2
  let : N.1.Normal := N.2
  apply Subtype.ext
  exact eq_of_inf_ker_eq_of_surjective_on_subgroups hcenter f P.1 N.1 hP hN
    (congrArg Subtype.val hEq)

/-- For a fixed quotient, intersecting with its kernel embeds the cylinder of
markings containing `R` into the space of markings. The inverse adjoins `R`. -/
noncomputable def cylinderAboveHomeomorphKernelBand
    {k : ℕ} {Q : Type*} [Group Q] (f : FreeGroup (Fin k) →* Q)
    (R : Subgroup (FreeGroup (Fin k))) [R.Normal]
    (hR : Function.Surjective (fun r : R => f r)) :
    {P : MarkedGroups k | R ≤ P.1} ≃ₜ
      {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} where
  toFun P := ⟨kernelIntersection f P.1, inf_le_inf_right _ P.2, inf_le_right⟩
  invFun J := by
    letI : J.1.1.Normal := J.1.2
    exact ⟨⟨J.1.1 ⊔ R, inferInstance⟩, show R ≤ J.1.1 ⊔ R from le_sup_right⟩
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    exact inf_ker_sup_eq_of_surjective_on_subgroup f P.1.1 R P.2 hR
  right_inv J := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change (x ∈ J.1.1 ⊔ R ∧ x ∈ f.ker) ↔ x ∈ J.1.1
    constructor
    · rintro ⟨hx, hxK⟩
      have hx₁ : f x = f 1 := by simpa using hxK
      simpa using
        (mem_sup_iff_mem_mul_inv_of_same_image f J.1.1 R J.2.2 J.2.1
          (R.one_mem : (1 : FreeGroup (Fin k)) ∈ R) hx₁).mp hx
    · exact fun hx => ⟨Subgroup.mem_sup_left hx, J.2.2 hx⟩
  continuous_toFun :=
    ((continuous_kernelIntersection f).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iInf_rng.mpr
    intro x
    apply continuous_induced_rng.mpr
    change Continuous (fun J : {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} =>
      x ∈ J.1.1 ⊔ R)
    obtain ⟨r, hr⟩ := hR (f x)
    have hcoord (J : {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker}) :
        x ∈ J.1.1 ⊔ R ↔ x * (r : FreeGroup (Fin k))⁻¹ ∈ J.1.1 :=
      mem_sup_iff_mem_mul_inv_of_same_image f J.1.1 R J.2.2 J.2.1 r.property hr.symm
    simpa only [hcoord, Function.comp_def] using
      (continuous_mem_coordinate (x * (r : FreeGroup (Fin k))⁻¹)).comp continuous_subtype_val


private theorem surjective_on_normal_of_detects
    {F Q : Type*} [Group F] [Group Q] [IsSimpleGroup Q] (f : F →* Q)
    (hf : Function.Surjective f) (R : Subgroup F) [R.Normal] {r : F}
    (hrR : r ∈ R) (hr : f r ≠ 1) : Function.Surjective (fun t : R => f t) := by
  have htop : R.map f = ⊤ := by
    rcases (Subgroup.Normal.map (inferInstance : R.Normal) f hf).eq_bot_or_eq_top with h | h
    · exfalso
      apply hr
      have hfr : f r ∈ R.map f := Subgroup.mem_map_of_mem f hrR
      rwa [h, Subgroup.mem_bot] at hfr
    · exact h
  intro q
  have hq : q ∈ R.map f := by rw [htop]; exact Subgroup.mem_top q
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hq
  exact ⟨⟨x, hx⟩, rfl⟩

/-- A finite simple quotient detecting a relator places its cylinder in any
neighborhood described by words that the quotient also detects. -/
theorem exists_clopen_copy_of_relator_cylinder
    {k : ℕ} {Q : Type*} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥) (f : FreeGroup (Fin k) →* Q)
    (hf : Function.Surjective f) (r : FreeGroup (Fin k)) (hr : f r ≠ 1)
    (W : Set (FreeGroup (Fin k))) (hW : ∀ w ∈ W, f w ≠ 1) :
    ∃ D : Set (MarkedGroups k), IsClopen D ∧
      D = kernelIntersection f '' {P : MarkedGroups k | r ∈ P.1} ∧
      (∃ e : {P : MarkedGroups k | r ∈ P.1} ≃ₜ D,
        ∀ P, (e P).1 = kernelIntersection f P.1) ∧
      ∀ J ∈ D, ∀ w ∈ W, w ∉ J.1 := by
  let R := Subgroup.normalClosure ({r} : Set (FreeGroup (Fin k)))
  have hrR : r ∈ R := Subgroup.subset_normalClosure (by simp)
  have hR := surjective_on_normal_of_detects f hf R hrR hr
  let D : Set (MarkedGroups k) := {J | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker}
  have hfinite := normalClosure_singleton_inf_ker_finitelyNormallyGenerated
    FreeGroup.of (FreeGroup.closure_range_of (Fin k)) f r hR
  have hrel : {P : MarkedGroups k | r ∈ P.1} = {P : MarkedGroups k | R ≤ P.1} := by
    ext P
    let : P.1.Normal := P.2
    change r ∈ P.1 ↔ R ≤ P.1
    exact singleton_subset_iff.symm.trans Subgroup.normalClosure_subset_iff
  let e := cylinderAboveHomeomorphKernelBand f R hR
  refine ⟨D, isClopen_kernelBand hcenter f R hR hfinite hrR hr, ?_, ?_, ?_⟩
  · rw [hrel]
    ext J
    constructor
    · intro hJ
      let P := e.symm ⟨J, hJ⟩
      exact ⟨P.1, P.2, congrArg Subtype.val (e.apply_symm_apply ⟨J, hJ⟩)⟩
    · rintro ⟨P, hP, rfl⟩
      exact (e ⟨P, hP⟩).2
  · rw [hrel]
    exact ⟨e, fun _ => rfl⟩
  · intro J hJ w hw hwJ
    exact hW w hw (hJ.2 hwJ)


/-- Relators from finitely many membership coordinates suffice to detect a
compact set of markings away from the free marking. -/
theorem exists_finite_relators_cover
    {k : ℕ} (A : Set (MarkedGroups k)) (hA : IsCompact A)
    (hfree : ∀ P ∈ A, P.1 ≠ ⊥) :
    ∃ W : Finset (FreeGroup (Fin k)),
      (∀ w ∈ W, w ≠ 1) ∧ ∀ P ∈ A, ∃ w ∈ W, w ∈ P.1 := by
  classical
  let : DiscreteTopology Prop := ⟨rfl⟩
  let U (w : {w : FreeGroup (Fin k) // w ≠ 1}) : Set (MarkedGroups k) :=
    {P | w.1 ∈ P.1}
  have hU (w : {w : FreeGroup (Fin k) // w ≠ 1}) : IsOpen (U w) := by
    have hc := (isClopen_discrete ({True} : Set Prop)).preimage (continuous_mem_coordinate w.1)
    simpa [U, Set.preimage] using hc.isOpen
  have hcover : A ⊆ ⋃ w, U w := by
    intro P hP
    obtain ⟨w, hw, hne⟩ : ∃ w, w ∈ P.1 ∧ w ≠ 1 := by
      by_contra! h
      exact hfree P hP ((Subgroup.eq_bot_iff_forall P.1).mpr h)
    exact mem_iUnion.mpr ⟨⟨w, hne⟩, hw⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U hU hcover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro w hw
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hw
    exact w.2
  · intro P hP
    obtain ⟨w, hw, hwP⟩ := mem_iUnion₂.mp (hs hP)
    exact ⟨w.1, Finset.mem_image_of_mem _ hw, hwP⟩


def freeMark (k : ℕ) : MarkedGroups k := ⟨⊥, inferInstance⟩

private theorem kernelIntersection_ne_freeMark {k : ℕ} {Q : Type*}
    [Group Q] [Finite Q] (f : FreeGroup (Fin k) →* Q) (P : MarkedGroups k)
    {r : FreeGroup (Fin k)} (hr : r ∈ P.1) (hr₁ : r ≠ 1) :
    kernelIntersection f P ≠ freeMark k := by
  intro heq
  have hpow : r ^ Nat.card Q ∈ (kernelIntersection f P).1 := by
    refine ⟨P.1.pow_mem hr _, ?_⟩
    change f (r ^ Nat.card Q) = 1
    rw [map_pow, pow_card_eq_one']
  rw [heq] at hpow
  exact hr₁ ((pow_eq_one_iff_left Nat.card_pos.ne').mp (Subgroup.mem_bot.mp hpow))

/-- One finite simple quotient can copy an entire clopen set. Local
cylinders give openness, and normality gives global injectivity. -/
theorem exists_clopen_copy_of_finite_relator_cover
    {k : ℕ} {Q : Type*} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥) (f : FreeGroup (Fin k) →* Q)
    (hf : Function.Surjective f) (A : Set (MarkedGroups k)) (hA : IsClopen A)
    (T : Finset (FreeGroup (Fin k))) (hT : ∀ r ∈ T, f r ≠ 1)
    (hcover : ∀ P ∈ A, ∃ r ∈ T, r ∈ P.1)
    (W : Set (FreeGroup (Fin k))) (hW : ∀ w ∈ W, f w ≠ 1) :
    ∃ D : Set (MarkedGroups k), IsClopen D ∧ Nonempty (A ≃ₜ D) ∧ freeMark k ∉ D ∧
      ∀ J ∈ D, ∀ w ∈ W, w ∉ J.1 := by
  let : T2Space (MarkedGroups k) := markedGroups_t2 k
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  let g := kernelIntersection f
  have hg : Continuous g := continuous_kernelIntersection f
  have hgA : InjOn g A := by
    apply (injOn_kernelIntersection_of_surjective hcenter f).mono
    intro P hP
    obtain ⟨r, hrT, hrP⟩ := hcover P hP
    let : P.1.Normal := P.2
    exact surjective_on_normal_of_detects f hf P.1 hrP (hT r hrT)
  have hopen (r : FreeGroup (Fin k)) (hr : r ∈ T) :
      IsOpen (g '' (A ∩ {P | r ∈ P.1})) := by
    obtain ⟨D, hD, _, ⟨e, he⟩, _⟩ :=
      exists_clopen_copy_of_relator_cylinder hcenter f hf r (hT r hr) W hW
    let C : Set (MarkedGroups k) := {P | r ∈ P.1}
    have hmap : IsOpenMap (fun P : C => (e P).1) :=
      hD.isOpen.isOpenMap_subtype_val.comp e.isOpenMap
    have himage : g '' (A ∩ C) = (fun P : C => (e P).1) '' (Subtype.val ⁻¹' A) := by
      ext J
      constructor
      · rintro ⟨P, ⟨hPA, hPC⟩, rfl⟩
        exact ⟨⟨P, hPC⟩, hPA, he ⟨P, hPC⟩⟩
      · rintro ⟨P, hPA, rfl⟩
        exact ⟨P.1, ⟨hPA, P.2⟩, (he P).symm⟩
    rw [himage]
    exact hmap _ (hA.isOpen.preimage continuous_subtype_val)
  have hunion : g '' A = ⋃ r ∈ T, g '' (A ∩ {P | r ∈ P.1}) := by
    ext J
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨r, hr, hrP⟩ := hcover P hP
      exact mem_iUnion₂.mpr ⟨r, hr, ⟨P, ⟨hP, hrP⟩, rfl⟩⟩
    · intro hJ
      obtain ⟨r, _, P, hP, hPJ⟩ := mem_iUnion₂.mp hJ
      exact ⟨P, hP.1, hPJ⟩
  have hD : IsClopen (g '' A) :=
    ⟨(hA.isClosed.isCompact.image hg).isClosed, hunion.symm ▸ isOpen_biUnion hopen⟩
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isClosed.isCompact
  let e : A ≃ g '' A := Equiv.Set.imageOfInjOn g A hgA
  have he : Continuous e := (hg.comp continuous_subtype_val).subtype_mk _
  refine ⟨g '' A, hD, ⟨he.homeoOfEquivCompactToT2⟩, ?_, ?_⟩
  · rintro ⟨P, hP, hPJ⟩
    obtain ⟨r, hrT, hrP⟩ := hcover P hP
    exact kernelIntersection_ne_freeMark f P hrP (fun heq => hT r hrT (by simp [heq])) hPJ
  · rintro J ⟨P, _, rfl⟩ w hw hwJ
    exact hW w hw (show w ∈ f.ker from hwJ.2)


open Filter

/-- At the free marking every neighborhood contains a neighborhood specified
by finitely many nonidentity words that are forbidden to vanish. -/
theorem exists_finite_forbidden_words_of_nhds
    {k : ℕ} {B : Set (MarkedGroups k)} (hB : B ∈ 𝓝 (freeMark k)) :
    ∃ W : Finset (FreeGroup (Fin k)), (∀ w ∈ W, w ≠ 1) ∧
      {J : MarkedGroups k | ∀ w ∈ W, w ∉ J.1} ⊆ B := by
  classical
  let : DiscreteTopology Prop := ⟨rfl⟩
  let p := freeMark k
  let S (w : FreeGroup (Fin k)) := {J : MarkedGroups k | (w ∈ J.1) = (w ∈ p.1)}
  change B ∈ @nhds _ (⨅ w : FreeGroup (Fin k),
    TopologicalSpace.induced (fun J : MarkedGroups k => w ∈ J.1) ⊥) p at hB
  have heq : B ∈ ⨅ w, Filter.principal (S w) := by
    simp_rw [nhds_iInf, nhds_induced, nhds_discrete] at hB
    simp_rw [← Filter.principal_singleton, Filter.comap_principal] at hB
    simpa [S, Set.preimage] using hB
  obtain ⟨T, hT, hsub⟩ := (hasBasis_iInf_principal_finite S).mem_iff.mp heq
  let W := hT.toFinset.erase 1
  refine ⟨W, fun w hw => (Finset.mem_erase.mp hw).1, ?_⟩
  intro J hJ
  apply hsub
  apply mem_iInter₂.mpr
  intro w hw
  change (w ∈ J.1) = (w ∈ (⊥ : Subgroup (FreeGroup (Fin k))))
  by_cases hw₁ : w = 1
  · subst w
    simp
  · have hwW : w ∈ W := Finset.mem_erase.mpr ⟨hw₁, hT.mem_toFinset.mpr hw⟩
    exact propext (iff_of_false (hJ w hwW) (by simpa using hw₁))

/-- Finite centerless simple quotients can simultaneously detect each word
of any finite set of nonidentity words. -/
def HasSeparatingSimpleQuotients (k : ℕ) : Prop :=
  ∀ W : Finset (FreeGroup (Fin k)), (∀ w ∈ W, w ≠ 1) →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q)
      (f : FreeGroup (Fin k) →* Q),
      Subgroup.center Q = ⊥ ∧ Function.Surjective f ∧ ∀ w ∈ W, f w ≠ 1

/-- A single copy can be placed inside any neighborhood of the free marking,
and the copy itself avoids that marking. -/
theorem exists_clopen_copy_inside_free_neighborhood
    {k : ℕ} (hquotients : HasSeparatingSimpleQuotients k)
    {A B : Set (MarkedGroups k)} (hA : IsClopen A) (hfree : freeMark k ∉ A)
    (hB : B ∈ 𝓝 (freeMark k)) :
    ∃ D : Set (MarkedGroups k),
      IsClopen D ∧ Nonempty (A ≃ₜ D) ∧ freeMark k ∉ D ∧ D ⊆ B := by
  classical
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  obtain ⟨T, hT, hcover⟩ := exists_finite_relators_cover A hA.isClosed.isCompact (by
    intro P hP heq
    have hmark : P = freeMark k := Subtype.ext heq
    exact hfree (hmark ▸ hP))
  obtain ⟨W, hW, hsub⟩ := exists_finite_forbidden_words_of_nhds hB
  obtain ⟨Q, hQ, hfinite, hsimple, f, hcenter, hf, hdetect⟩ :=
    hquotients (T ∪ W) (by
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hT w hw
      · exact hW w hw)
  obtain ⟨D, hD, he, hp, havoid⟩ :=
    exists_clopen_copy_of_finite_relator_cover hcenter f hf A hA T
      (fun r hr => hdetect r (Finset.mem_union_left W hr)) hcover (↑W)
      (fun w hw => hdetect w (Finset.mem_union_right T hw))
  exact ⟨D, hD, he, hp, fun J hJ => hsub (havoid J hJ)⟩

/-- Starting with a clopen neighborhood, successively remove every
marking that kills a nonidentity word. -/
theorem exists_shrinking_clopen_neighborhoods
    {k : ℕ} {B : Set (MarkedGroups k)} (hB : IsClopen B) (hp : freeMark k ∈ B) :
    ∃ V : ℕ → Set (MarkedGroups k), V 0 = B ∧ Antitone V ∧
      (∀ n, IsClopen (V n)) ∧ (⋂ n, V n) = {freeMark k} := by
  classical
  obtain ⟨words, hall⟩ := exists_surjective_nat (FreeGroup (Fin k))
  let C (n : ℕ) : Set (MarkedGroups k) := {P | words n ≠ 1 → words n ∉ P.1}
  have hC (n : ℕ) : IsClopen (C n) := by
    by_cases hw : words n = 1
    · have heq : C n = univ := by ext P; simp [C, hw]
      rw [heq]
      exact isClopen_univ
    · let : DiscreteTopology Prop := ⟨rfl⟩
      have hc : IsClopen {P : MarkedGroups k | words n ∈ P.1} := by
        simpa [Set.preimage] using
          (isClopen_discrete ({True} : Set Prop)).preimage (continuous_mem_coordinate (words n))
      have heq : C n = {P : MarkedGroups k | words n ∈ P.1}ᶜ := by
        ext P
        change (words n ≠ 1 → words n ∉ P.1) ↔ words n ∉ P.1
        exact ⟨fun h => h hw, fun h _ => h⟩
      rw [heq]
      exact hc.compl
  let V : ℕ → Set (MarkedGroups k) := Nat.rec B (fun n U => U ∩ C n)
  have hmono : Antitone V := antitone_nat_of_succ_le fun _ => inter_subset_left
  have hc : ∀ n, IsClopen (V n) := by
    intro n
    induction n with
    | zero => exact hB
    | succ n ih => exact ih.inter (hC n)
  have hmem : ∀ n, freeMark k ∈ V n := by
    intro n
    induction n with
    | zero => exact hp
    | succ n ih => exact ⟨ih, fun hw => hw ∘ Subgroup.mem_bot.mp⟩
  refine ⟨V, rfl, hmono, hc, ?_⟩
  ext P
  simp only [mem_iInter, mem_singleton_iff]
  constructor
  · intro hP
    apply Subtype.ext
    apply le_antisymm _ bot_le
    intro w hw
    obtain ⟨n, rfl⟩ := hall w
    have hnext : P ∈ V n ∩ C n := hP (n + 1)
    exact Subgroup.mem_bot.mpr (not_not.mp (fun h => hnext.2 h hw))
  · rintro rfl
    exact hmem

/-- Away from the common point of the shrinking neighborhoods, one can
avoid the entire tail of the copies and then remove only a finite prefix. -/
theorem isOpen_remainder_of_shrinking_copies {X : Type*} [TopologicalSpace X]
    {p : X} {B : Set X} (hB : IsOpen B) {V D : ℕ → Set X}
    (hmono : Antitone V) (hV : ∀ n, IsClopen (V n))
    (hpoint : (⋂ n, V n) = {p}) (hD : ∀ n, IsClopen (D n))
    (hsub : ∀ n, D n ⊆ V n) :
    IsOpen (B \ ({p} ∪ ⋃ n, D n)) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hp : x ≠ p := fun h => hx.2 (Or.inl (mem_singleton_iff.mpr h))
  have hnot : ¬ ∀ n, x ∈ V n := by
    intro h
    exact hp (mem_singleton_iff.mp (hpoint ▸ mem_iInter.mpr h))
  obtain ⟨n, hn⟩ := not_forall.mp hnot
  let U := ⋃ i ∈ Finset.range n, D i
  have hU : IsClopen U := isClopen_biUnion_finset (fun i _ => hD i)
  refine ⟨(B \ V n) \ U, ?_, (hB.sdiff (hV n).isClosed).sdiff hU.isClosed, ?_⟩
  · intro y hy
    refine ⟨hy.1.1, ?_⟩
    rintro (hyp | hyD)
    · apply hy.1.2
      have hpin : p ∈ ⋂ n, V n := hpoint.symm ▸ mem_singleton p
      exact (mem_singleton_iff.mp hyp).symm ▸ mem_iInter.mp hpin n
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hyD
      by_cases hlt : i < n
      · exact hy.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hi⟩)
      · exact hy.1.2 (hmono (Nat.le_of_not_gt hlt) (hsub i hi))
  · refine ⟨⟨hx.1, hn⟩, ?_⟩
    intro hxU
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hxU
    exact hx.2 (Or.inr (mem_iUnion.mpr ⟨i, hi⟩))

/-- Each new copy can avoid the finitely many copies chosen earlier. -/
theorem exists_disjoint_clopen_copies
    {k : ℕ} (hquotients : HasSeparatingSimpleQuotients k)
    {A : Set (MarkedGroups k)} (hA : IsClopen A) (hpA : freeMark k ∉ A)
    (V : ℕ → Set (MarkedGroups k)) (hV : ∀ n, IsClopen (V n))
    (hpV : ∀ n, freeMark k ∈ V n) :
    ∃ D : ℕ → Set (MarkedGroups k),
      (∀ n, IsClopen (D n) ∧ Nonempty (A ≃ₜ D n) ∧ freeMark k ∉ D n ∧ D n ⊆ V n) ∧
        Pairwise (fun i j => Disjoint (D i) (D j)) := by
  classical
  let Copy := {D : Set (MarkedGroups k) // IsClopen D ∧ Nonempty (A ≃ₜ D) ∧ freeMark k ∉ D}
  let earlier (n : ℕ) (f : ∀ i, i < n → Copy) : Set (MarkedGroups k) :=
    ⋃ i : Fin n, (f i i.isLt).1
  have hex (n : ℕ) (f : ∀ i, i < n → Copy) :
      ∃ c : Copy, c.1 ⊆ V n \ earlier n f := by
    have hc : IsClopen (earlier n f) := isClopen_iUnion_of_finite fun i => (f i i.isLt).2.1
    have hp : freeMark k ∉ earlier n f := by
      intro hm
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      exact (f i i.isLt).2.2.2 hi
    have hn := ((hV n).isOpen.sdiff hc.isClosed).mem_nhds ⟨hpV n, hp⟩
    obtain ⟨D, hD, he, hpD, hsub⟩ :=
      exists_clopen_copy_inside_free_neighborhood hquotients hA hpA hn
    exact ⟨⟨D, hD, he, hpD⟩, hsub⟩
  let step (n : ℕ) (f : ∀ i, i < n → Copy) : Copy := (hex n f).choose
  let copies : ℕ → Copy := Nat.strongRec step
  have hsub (n : ℕ) : (copies n).1 ⊆ V n \ earlier n (fun i _ => copies i) := by
    have heq : copies n = step n (fun i _ => copies i) := by
      unfold copies
      rw [Nat.strongRec_eq]
    rw [heq]
    exact (hex n (fun i _ => copies i)).choose_spec
  refine ⟨fun n => (copies n).1, fun n =>
    ⟨(copies n).2.1, (copies n).2.2.1, (copies n).2.2.2, (hsub n).trans sdiff_subset⟩, ?_⟩
  have hlt (i j : ℕ) (hij : i < j) : Disjoint (copies i).1 (copies j).1 := by
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact (hsub j hxj).2 (mem_iUnion.mpr ⟨⟨i, hij⟩, hxi⟩)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

/-- The clopen absorption step follows from the separating quotient supply. -/
theorem h2_of_separating_simple_quotients
    (hsupply : ∀ k, 2 ≤ k → HasSeparatingSimpleQuotients k) :
    OMA.R_mo_141190_R1.H2 := by
  classical
  intro k hk A B hA hB hpA hpB
  change freeMark k ∉ A at hpA
  change freeMark k ∈ B at hpB
  obtain ⟨V, hzero, hmono, hV, hpoint⟩ := exists_shrinking_clopen_neighborhoods hB hpB
  have hpV (n : ℕ) : freeMark k ∈ V n :=
    mem_iInter.mp (hpoint.symm ▸ mem_singleton (freeMark k)) n
  obtain ⟨D, hD, hpair⟩ := exists_disjoint_clopen_copies (hsupply k hk) hA hpA V hV hpV
  let R := B \ ({freeMark k} ∪ ⋃ n, D n)
  let copies (n : ℕ) : Set B := Subtype.val ⁻¹' D n
  have hsub (n : ℕ) : D n ⊆ B :=
    (hD n).2.2.2.trans (hzero ▸ hmono (Nat.zero_le n))
  have hR : IsOpen R :=
    isOpen_remainder_of_shrinking_copies hB.isOpen hmono hV hpoint
      (fun n => (hD n).1) (fun n => (hD n).2.2.2)
  refine ⟨Subtype.val ⁻¹' R, copies, hR.preimage continuous_subtype_val,
    fun n => (hD n).1.isOpen.preimage continuous_subtype_val, ?_, ?_, ?_, ?_⟩
  · intro n
    exact Set.disjoint_left.mpr fun x hx hxD => hx.2 (Or.inr (mem_iUnion.mpr ⟨n, hxD⟩))
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => Set.disjoint_left.mp (hpair hij) hi hj
  · ext x
    have heq : x = (⟨freeMark k, hpB⟩ : B) ↔ x.1 = freeMark k :=
      ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    change x ∈ (Subtype.val ⁻¹' R ∪ ⋃ n, copies n) ↔ x ≠ ⟨freeMark k, hpB⟩
    simp only [mem_union, mem_preimage, R, Set.mem_sdiff, mem_singleton_iff, mem_iUnion,
      copies, x.2, true_and, ne_eq, heq]
    have hnone : (∃ n, x.1 ∈ D n) → x.1 ≠ freeMark k := by
      rintro ⟨n, hn⟩ he
      exact (hD n).2.2.1 (he ▸ hn)
    tauto
  · intro n
    obtain ⟨e⟩ := (hD n).2.1
    let en : D n ≃ₜ copies n :=
      { toFun := fun x => ⟨⟨x.1, hsub n x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact ⟨e.trans en⟩

end OMA.MO141190

namespace OMA.MO141190

private abbrev Word (d : ℕ) := FreeGroup (Option (Fin (d + 1)))

private abbrev State (d : ℕ) := Fin (d + 1) × Word d

private def wrapWord (d : ℕ) (i : Fin (d + 1)) : Word d :=
  if i = Fin.last d then FreeGroup.of none else 1

/-- Advance one state, recording a generator on each wraparound. -/
private def advance (d : ℕ) : Equiv.Perm (State d) where
  toFun x := (finRotate (d + 1) x.1, wrapWord d x.1 * x.2)
  invFun x := ((finRotate (d + 1)).symm x.1,
    (wrapWord d ((finRotate (d + 1)).symm x.1))⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Record the generator indexed by the current state. -/
private def record (d : ℕ) : Equiv.Perm (State d) where
  toFun x := (x.1, FreeGroup.of (some x.1) * x.2)
  invFun x := (x.1, (FreeGroup.of (some x.1))⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem advance_pow_of_le (d n : ℕ) (hn : n ≤ d) (w : Word d) :
    (advance d ^ n) (0, w) = (⟨n, by omega⟩, w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < d := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    have hne : (⟨n, by omega⟩ : Fin (d + 1)) ≠ Fin.last d :=
      fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
    change (finRotate (d + 1) ⟨n, by omega⟩, wrapWord d ⟨n, by omega⟩ * w) = _
    rw [finRotate_of_lt hlt]
    simp [wrapWord, hne]

private theorem advance_full_turn (d : ℕ) (w : Word d) :
    (advance d ^ (d + 1)) (0, w) = (0, FreeGroup.of none * w) := by
  rw [pow_succ', Equiv.Perm.mul_apply, advance_pow_of_le d d le_rfl]
  change (finRotate (d + 1) (Fin.last d), wrapWord d (Fin.last d) * w) = _
  simp [wrapWord]

private theorem advance_conj_record (d : ℕ) (i : Fin (d + 1)) (w : Word d) :
    ((advance d ^ (i : ℕ))⁻¹ * record d * advance d ^ (i : ℕ)) (0, w) =
      (0, FreeGroup.of (some i) * w) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, advance_pow_of_le d i (by omega)]
  change (advance d ^ (i : ℕ)).symm (i, FreeGroup.of (some i) * w) = _
  apply (advance d ^ (i : ℕ)).symm_apply_eq.mpr
  rw [advance_pow_of_le d i (by omega)]

private def rankWord (d : ℕ) : Option (Fin (d + 1)) → FreeGroup (Fin 2)
  | none => FreeGroup.of 0 ^ (d + 1)
  | some i => (FreeGroup.of 0 ^ (i : ℕ))⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 ^ (i : ℕ)

private def rankAction (d : ℕ) : FreeGroup (Fin 2) →* Equiv.Perm (State d) :=
  FreeGroup.lift fun i => if i = 0 then advance d else record d

/-- Embed a free group of rank d+2 in rank two by one power of the
first generator and d+1 conjugates of the second. -/
def rankEmbedding (d : ℕ) : FreeGroup (Fin (d + 2)) →* FreeGroup (Fin 2) :=
  (FreeGroup.lift (rankWord d)).comp (FreeGroup.map (finSuccEquiv (d + 1)))

private theorem rankAction_rankWord (d : ℕ) (i : Option (Fin (d + 1))) (w : Word d) :
    (rankAction d (rankWord d i)) (0, w) = (0, FreeGroup.of i * w) := by
  cases i with
  | none =>
    simpa [rankWord, rankAction] using advance_full_turn d w
  | some i =>
    simpa [rankWord, rankAction] using advance_conj_record d i w

theorem rankEmbedding_injective (d : ℕ) : Function.Injective (rankEmbedding d) := by
  have hact (x : Word d) (w : Word d) :
      (rankAction d (FreeGroup.lift (rankWord d) x)) (0, w) = (0, x * w) := by
    induction x using FreeGroup.induction_on generalizing w with
    | C1 => simp
    | of i => simpa only [FreeGroup.lift_apply_of] using rankAction_rankWord d i w
    | inv_of i ih =>
      rw [map_inv, map_inv]
      apply (rankAction d (FreeGroup.lift (rankWord d) (FreeGroup.of i))).symm_apply_eq.mpr
      rw [ih, mul_inv_cancel_left]
    | mul x y hx hy =>
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]
  have hinj : Function.Injective (FreeGroup.lift (rankWord d)) := by
    intro x y heq
    have h := hact x 1
    rw [heq, hact y 1, mul_one, mul_one] at h
    exact (congrArg Prod.snd h).symm
  exact hinj.comp (FreeGroup.map_injective (finSuccEquiv (d + 1)).injective)

theorem rankEmbedding_power_mem_range (d : ℕ) :
    FreeGroup.of (0 : Fin 2) ^ (d + 1) ∈ (rankEmbedding d).range := by
  refine ⟨FreeGroup.of ((finSuccEquiv (d + 1)).symm none), ?_⟩
  simp [rankEmbedding, rankWord]

theorem rankEmbedding_second_mem_range (d : ℕ) :
    FreeGroup.of (1 : Fin 2) ∈ (rankEmbedding d).range := by
  refine ⟨FreeGroup.of ((finSuccEquiv (d + 1)).symm (some 0)), ?_⟩
  change FreeGroup.lift (rankWord d)
    (FreeGroup.of (finSuccEquiv (d + 1) ((finSuccEquiv (d + 1)).symm (some 0)))) = _
  rw [Equiv.apply_symm_apply, FreeGroup.lift_apply_of]
  simp [rankWord]

end OMA.MO141190

namespace OMA.MO141190

open Matrix
open Matrix.SpecialLinearGroup

/-- Integer multiples of a parameter give the corresponding powers of a
transvection. -/
def transvectionFromInt {R : Type*} [CommRing R] {i j : Fin 2}
    (hij : i ≠ j) (c : R) : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun n := transvection hij ((Multiplicative.toAdd n : ℤ) * c)
  map_one' := by simp
  map_mul' m n := by
    change transvection hij (((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : R) * c) = _
    rw [Int.cast_add, add_mul, transvection_add]

theorem transvection_zpow {R : Type*} [CommRing R] {i j : Fin 2}
    (hij : i ≠ j) (c : R) (n : ℤ) :
    transvection hij c ^ n = transvection hij ((n : R) * c) := by
  let g := transvectionFromInt hij c
  have hg : g (Multiplicative.ofAdd 1) = transvection hij c := by
    simp [g, transvectionFromInt]
  rw [← hg, ← map_zpow]
  change transvection hij (((n • (1 : ℤ) : ℤ) : R) * c) = _
  simp

private theorem abs_lt_abs_add_twice_mul {x y n : ℤ} (hxy : |x| < |y|) (hn : n ≠ 0) :
    |y| < |x + (n * 2) * y| := by
  have hnabs := Int.one_le_abs hn
  have hscale : 2 * |y| ≤ |(n * 2) * y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    nlinarith [abs_nonneg y]
  have htriangle := abs_add_le (x + (n * 2) * y) (-x)
  have heq : x + (n * 2) * y + -x = (n * 2) * y := by ring
  rw [heq, abs_neg] at htriangle
  linarith

private theorem smul_transvection_coord {R : Type*} [CommRing R] {i j : Fin 2}
    (hij : i ≠ j) (c : R) (v : Fin 2 → R) :
    (transvection hij c • v) i = v i + c * v j ∧
      (transvection hij c • v) j = v j := by
  simp [Matrix.SpecialLinearGroup.smul_def, transvection_coe, add_mulVec, single_mulVec_eq, hij.symm]

/-- Every nonzero integer power sends vectors dominated by the source
coordinate into the cone dominated by the target coordinate. -/
theorem transvectionFromInt_cone {i j : Fin 2} (hij : i ≠ j)
    (n : Multiplicative ℤ) (hn : n ≠ 1) (v : Fin 2 → ℤ)
    (hv : |v i| < |v j|) :
    |(transvectionFromInt hij (2 : ℤ) n • v) j| < |(transvectionFromInt hij (2 : ℤ) n • v) i| := by
  change |(transvection hij (Multiplicative.toAdd n * 2) • v) j| <
    |(transvection hij (Multiplicative.toAdd n * 2) • v) i|
  obtain ⟨hi, hj⟩ := smul_transvection_coord hij (Multiplicative.toAdd n * 2) v
  rw [hi, hj]
  exact abs_lt_abs_add_twice_mul hv (show Multiplicative.toAdd n ≠ 0 from hn)

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem eq_other {i j : Fin 2} (h : i ≠ j) : j = other i := by
  fin_cases i <;> fin_cases j <;> simp_all [other]

private theorem ne_other (i : Fin 2) : i ≠ other i := by
  fin_cases i <;> decide

/-- The upper and lower integer transvections with parameter 2. -/
def integerTransvection (i : Fin 2) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  transvection (ne_other i) 2

open Cardinal
open scoped Function Pointwise

/-- The two integer transvections freely generate their subgroup. -/
theorem injective_integer_transvection_lift :
    Function.Injective (FreeGroup.lift integerTransvection) := by
  let f (i : Fin 2) : FreeGroup Unit →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    FreeGroup.lift fun _ => integerTransvection i
  have heq : FreeGroup.lift integerTransvection =
      (Monoid.CoprodI.lift f).comp freeGroupEquivCoprodI.toMonoidHom := by
    ext i
    simp [f]
  rw [heq, MonoidHom.coe_comp]
  apply Function.Injective.comp _ freeGroupEquivCoprodI.injective
  let cone (i : Fin 2) : Set (Fin 2 → ℤ) := {v | |v (other i)| < |v i|}
  apply Monoid.CoprodI.lift_injective_of_ping_pong f _ cone
  · intro i
    refine ⟨Pi.single i 1, ?_⟩
    change |(Pi.single i 1 : Fin 2 → ℤ) (other i)| < |(Pi.single i 1 : Fin 2 → ℤ) i|
    simp [Pi.single_eq_of_ne (ne_other i).symm]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro v hi hj
    change |v (other i)| < |v i| at hi
    change |v (other j)| < |v j| at hj
    rw [← eq_other hij] at hi
    rw [← eq_other hij.symm] at hj
    exact (lt_asymm hi) hj
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hn
    change FreeGroup.lift (fun _ : Unit => integerTransvection i) (FreeGroup.of () ^ n) •
      cone j ⊆ cone i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hn
      simp [FreeGroup.freeGroupUnitEquivInt]
    rw [integerTransvection, transvection_zpow]
    rintro _ ⟨v, hv, rfl⟩
    change |v (other j)| < |v j| at hv
    have hv' : |v i| < |v (other i)| := by
      rw [← eq_other hij]
      rw [← eq_other hij.symm] at hv
      exact hv
    exact transvectionFromInt_cone (ne_other i) (Multiplicative.ofAdd n) hn0 v hv'
  · right
    refine ⟨0, ?_⟩
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact natCast_le_aleph0

/-- A nonidentity word in the free pair gives a nonscalar matrix. -/
theorem integer_transvection_lift_not_mem_center {w : FreeGroup (Fin 2)} (hw : w ≠ 1) :
    FreeGroup.lift integerTransvection w ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  intro hc
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hr₂ : r ^ 2 = 1 := by simpa using hr
  have hsq : (FreeGroup.lift integerTransvection w) ^ 2 = 1 := by
    apply Subtype.ext
    change ((FreeGroup.lift integerTransvection w).1) ^ 2 = 1
    rw [← hscalar, ← map_pow, hr₂, map_one]
  have hw₂ : w ^ 2 = 1 := injective_integer_transvection_lift (by simpa only [map_pow, map_one])
  exact hw ((pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hw₂)

private theorem mem_center_iff_entries {R : Type*} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    M ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R) ↔
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  constructor
  · intro hm
    obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hm
    rw [← hr]
    simp [Matrix.scalar_apply]
  · rintro ⟨h01, h10, hdiag⟩
    have heq : Matrix.scalar (Fin 2) (M 0 0) = M.1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01, h10, hdiag]
    have hdet := M.2
    rw [← heq] at hdet
    exact Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨M 0 0, by simpa using hdet, heq⟩

private def nonscalarBound (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℕ :=
  max (M 0 1).natAbs (max (M 1 0).natAbs (M 0 0 - M 1 1).natAbs)

private theorem eq_zero_of_zmod_cast_eq_zero {a : ℤ} {p : ℕ}
    (hbound : a.natAbs < p) (hcast : (a : ZMod p) = 0) : a = 0 := by
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hcast
  by_contra ha
  have hnat : p ∣ a.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  exact (not_le_of_gt hbound) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hnat)

/-- The same large prime preserves every nonscalar matrix in a finite set. -/
theorem exists_prime_preserving_noncentral
    (S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (hS : ∀ M ∈ S, M ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∀ M ∈ S,
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) M ∉
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max N (S.sup nonscalarBound) + 1)
  have hmax : max N (S.sup nonscalarBound) < p := hp
  refine ⟨p, (le_max_left _ _).trans_lt hmax, hprime, ?_⟩
  intro M hM hcentral
  have hb : nonscalarBound M < p :=
    (Finset.le_sup hM).trans_lt ((le_max_right _ _).trans_lt hmax)
  obtain ⟨h01, h10, hd⟩ := (mem_center_iff_entries _).mp hcentral
  have h01' : (M 0 1 : ZMod p) = 0 := h01
  have h10' : (M 1 0 : ZMod p) = 0 := h10
  have hd' : ((M 0 0 - M 1 1 : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact hd
  apply hS M hM
  apply (mem_center_iff_entries _).mpr
  exact ⟨eq_zero_of_zmod_cast_eq_zero ((le_max_left _ _).trans_lt hb) h01',
    eq_zero_of_zmod_cast_eq_zero ((le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hb) h10',
    sub_eq_zero.mp (eq_zero_of_zmod_cast_eq_zero
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hb) hd')⟩

theorem map_transvection {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {i j : Fin 2} (hij : i ≠ j) (c : R) :
    Matrix.SpecialLinearGroup.map f (transvection hij c) = transvection hij (f c) := by
  apply Subtype.ext
  change f.mapMatrix (transvection hij c).1 = (transvection hij (f c)).1
  rw [transvection_coe, transvection_coe, map_add, map_one]
  exact congrArg (fun M => 1 + M) (Matrix.map_single i j c f)

/-- Over a prime field, two opposite transvections with nonzero
coefficients generate the whole special linear group. -/
theorem surjective_of_opposite_transvections {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (f : G →* Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hupper : transvection (by decide : (0 : Fin 2) ≠ 1) a ∈ f.range)
    (hlower : transvection (by decide : (1 : Fin 2) ≠ 0) b ∈ f.range) :
    Function.Surjective f := by
  have hall {i j : Fin 2} (hij : i ≠ j) (a c : ZMod p) (ha : a ≠ 0)
      (hm : transvection hij a ∈ f.range) : transvection hij c ∈ f.range := by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (c / a)
    have hpow := f.range.zpow_mem hm n
    rw [transvection_zpow, hn, div_mul_cancel₀ _ ha] at hpow
    exact hpow
  intro M
  apply Matrix.SL2.transvection_induction (fun A => A ∈ f.range) _ (fun _ _ => f.range.mul_mem) M
  intro i j hij c
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hall hij a c ha hupper
  · exact hall hij b c hb hlower
  · exact (hij rfl).elim

/-- Finite words detected by an integer representation survive in a
finite centerless simple quotient if the image contains opposite
transvections of nonzero integer coefficients. -/
theorem exists_separating_projective_quotient {G : Type} [Group G]
    (g : G →* Matrix.SpecialLinearGroup (Fin 2) ℤ) (W : Finset G)
    (hW : ∀ w ∈ W, g w ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hupper : transvection (by decide : (0 : Fin 2) ≠ 1) a ∈ g.range)
    (hlower : transvection (by decide : (1 : Fin 2) ≠ 0) b ∈ g.range) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q)
      (f : G →* Q),
      Subgroup.center Q = ⊥ ∧ Function.Surjective f ∧ ∀ w ∈ W, f w ≠ 1 := by
  classical
  obtain ⟨p, hp, hprime, hpreserve⟩ :=
    exists_prime_preserving_noncentral (W.image g)
      (fun _ hm => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
        exact hW w hw) (max 3 (max a.natAbs b.natAbs))
  have : Fact p.Prime := ⟨hprime⟩
  let SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)
  let reduce : Matrix.SpecialLinearGroup (Fin 2) ℤ →* SL :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  let centre := Subgroup.center SL
  let Q := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
  let f := (QuotientGroup.mk' centre).comp (reduce.comp g)
  have ha' : (a : ZMod p) ≠ 0 := fun h =>
    ha (eq_zero_of_zmod_cast_eq_zero (by omega) h)
  have hb' : (b : ZMod p) ≠ 0 := fun h =>
    hb (eq_zero_of_zmod_cast_eq_zero (by omega) h)
  have h2 : (2 : ZMod p) ≠ 0 := fun h =>
    (by decide : (2 : ℤ) ≠ 0) (eq_zero_of_zmod_cast_eq_zero (a := 2) (p := p) (by change 2 < p; omega) (by exact_mod_cast h))
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    (by decide : (3 : ℤ) ≠ 0) (eq_zero_of_zmod_cast_eq_zero (a := 3) (p := p) (by change 3 < p; omega) (by exact_mod_cast h))
  have h2sq : (2 : ZMod p) ^ 2 ≠ 1 := by
    intro heq
    apply h3
    linear_combination heq
  let : Group.IsPerfect SL := ⟨Matrix.SL2.commutator_eq_top h2 h2sq⟩
  let : IsSimpleGroup Q := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' ⟨2, h2, h2sq⟩
  refine ⟨Q, inferInstance, inferInstance, inferInstance, f,
    Group.IsPerfect.center_quotient_center_eq_bot SL, ?_, ?_⟩
  · apply (QuotientGroup.mk'_surjective centre).comp
    apply surjective_of_opposite_transvections (reduce.comp g) ha' hb'
    · obtain ⟨u, hu⟩ := hupper
      refine ⟨u, ?_⟩
      change reduce (g u) = _
      rw [hu]
      exact map_transvection (Int.castRingHom (ZMod p)) _ _
    · obtain ⟨u, hu⟩ := hlower
      refine ⟨u, ?_⟩
      change reduce (g u) = _
      rw [hu]
      exact map_transvection (Int.castRingHom (ZMod p)) _ _
  · intro w hw heq
    have hc : reduce (g w) ∈ centre := (QuotientGroup.eq_one_iff (reduce (g w))).mp heq
    exact hpreserve (g w) (Finset.mem_image_of_mem g hw) hc

/-- Rank two has the required simultaneous separation by finite
centerless simple quotients. -/
theorem exists_rank_two_separating_quotient (W : Finset (FreeGroup (Fin 2)))
    (hW : ∀ w ∈ W, w ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q)
      (f : FreeGroup (Fin 2) →* Q),
      Subgroup.center Q = ⊥ ∧ Function.Surjective f ∧ ∀ w ∈ W, f w ≠ 1 := by
  apply exists_separating_projective_quotient (FreeGroup.lift integerTransvection) W
    (fun w hw => integer_transvection_lift_not_mem_center (hW w hw))
    (a := 2) (b := 2) (by decide) (by decide)
  · exact ⟨FreeGroup.of 0, by rw [FreeGroup.lift_apply_of]; rfl⟩
  · exact ⟨FreeGroup.of 1, by rw [FreeGroup.lift_apply_of]; rfl⟩

end OMA.MO141190

namespace OMA.MO141190

open Matrix.SpecialLinearGroup

theorem hasSeparatingSimpleQuotients (k : ℕ) (hk : 2 ≤ k) :
    HasSeparatingSimpleQuotients k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  intro W hW
  let e := rankEmbedding d
  let g := (FreeGroup.lift integerTransvection).comp e
  apply exists_separating_projective_quotient g W
    (fun w hw => integer_transvection_lift_not_mem_center (w := e w)
      (fun he => hW w hw (rankEmbedding_injective d (he.trans (map_one e).symm))))
    (a := ((d + 1 : ℕ) : ℤ) * 2) (b := 2) (by omega) (by decide)
  · obtain ⟨w, hw⟩ := rankEmbedding_power_mem_range d
    refine ⟨w, ?_⟩
    change FreeGroup.lift integerTransvection (rankEmbedding d w) = _
    rw [hw, map_pow, FreeGroup.lift_apply_of, ← zpow_natCast, integerTransvection,
      transvection_zpow]
    simp
    rfl
  · obtain ⟨w, hw⟩ := rankEmbedding_second_mem_range d
    refine ⟨w, ?_⟩
    change FreeGroup.lift integerTransvection (rankEmbedding d w) = _
    rw [hw, FreeGroup.lift_apply_of]
    rfl

end OMA.MO141190

theorem OMA.solution : OMA.R_mo_141190_R1.H2 :=
  OMA.MO141190.h2_of_separating_simple_quotients OMA.MO141190.hasSeparatingSimpleQuotients
