import OMAStatements.S_mo_279517
import Mathlib

-- Problem: mo-279517
-- Upstream: https://mathoverflow.net/questions/279517
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_279517

namespace OMA.Aux_mo_279517
universe u
variable {p : ℕ} [Fact p.Prime]
noncomputable section
open MvPowerSeries

theorem na : NonarchimedeanRing ℚ_[p] where
  is_nonarchimedean U h := by
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨{ carrier := Metric.ball 0 r
              isOpen' := Metric.isOpen_ball
              zero_mem' := Metric.mem_ball_self hr
              neg_mem' := by simp
              add_mem' := ?_ }, hs⟩
    simp only [Metric.mem_ball, dist_zero_right]
    exact fun {a b} ha hb => lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b)
      (max_lt ha hb)

def ev : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p] := by
  letI := na (p := p)
  have s (a : TateAlgebra p 1) : Summable (fun i => coeff i a.val) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h : IsRestricted (fun _ => 1) a.val := a.property
    simpa [IsRestricted, Finsupp.prod] using h
  have c (a : ℚ_[p]) : (∑' i : Fin 1 →₀ ℕ, coeff i (C a)) = a := by
    simp [coeff_C]
  exact {
    toFun := fun a => ∑' i, coeff i a.val
    map_zero' := by simp
    map_one' := by simpa using c 1
    map_add' := fun a b => by simpa using (s a).tsum_add (s b)
    map_mul' := fun a b => by
      simpa only [Subalgebra.coe_mul, coeff_mul] using
        ((s a).tsum_mul_tsum_eq_tsum_sum_antidiagonal (s b)
          ((s a).mul_of_nonarchimedean (s b))).symm
    commutes' := c }

def origin : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p] :=
  { constantCoeff.comp (TateAlgebra p 1).val.toRingHom with
    commutes' := fun a => constantCoeff_C (σ := Fin 1) a }

def disc (p : ℕ) [Fact p.Prime] : Affinoid.{u} p where
  Ring := ULift.{u} (TateAlgebra p 1)
  quotient := ⟨1, ULift.algEquiv.symm.toAlgHom, ULift.algEquiv.symm.surjective⟩

def res (p : ℕ) [Fact p.Prime] : ResidueField.{u} p where
  Ring := ULift.{u} ℚ_[p]
  finite := Module.Finite.of_surjective
    (ULift.algEquiv (R := ℚ_[p])).symm.toLinearMap ULift.algEquiv.symm.surjective

variable {A : Affinoid.{u} p}

def ball (A : Affinoid.{u} p) (t : A.Ring) : Set A.Point :=
  {x | ∃ P : Polynomial ℤ_[p], P.Monic ∧
    P.eval₂ ((algebraMap ℚ_[p] A.Ring).comp (algebraMap ℤ_[p] ℚ_[p])) t ∈ x.val}

theorem memBall (t : A.Ring) (L : ResidueField.{u} p) (x : A.Ring →ₐ[ℚ_[p]] L.Ring) :
    (⟨RingHom.ker x.toRingHom, L, x, rfl⟩ : A.Point) ∈ ball A t ↔
      InValuationRing L (x t) := by
  have he : x.toRingHom.comp ((algebraMap ℚ_[p] A.Ring).comp (algebraMap ℤ_[p] ℚ_[p])) =
      (algebraMap ℚ_[p] L.Ring).comp (algebraMap ℤ_[p] ℚ_[p]) := by
    ext a
    exact x.commutes _
  apply exists_congr
  intro P
  apply and_congr_right
  intro _
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, he]
  rfl

theorem rat (t : A.Ring) : A.IsRational (ball A t) := by
  refine ⟨1, fun _ => t, 1, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) isUnit_one, ?_⟩
  intro L x
  simpa using memBall (A := A) t L x

theorem whole (A : Affinoid.{u} p) : ball A 0 = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨m, L, y, rfl⟩
  apply (memBall (A := A) 0 L y).mpr
  rw [map_zero]
  unfold InValuationRing
  exact ⟨Polynomial.X, Polynomial.monic_X, Polynomial.eval₂_X _ _⟩

theorem adm (t : A.Ring) : A.IsAdmissibleOpen (ball A t) := by
  classical
  refine ⟨{ball A t}, by simpa using rat (A := A) t, Set.sUnion_singleton _, ?_⟩
  intro T a ha
  have hu := whole T
  exact ⟨{Set.univ}, by
    intro W h
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨hu ▸ rat (A := T) 0, ball A t, rfl, fun x _ => ha x⟩,
    fun x => ⟨_, Finset.mem_singleton_self _, Set.mem_univ x⟩⟩

theorem allAdm (A : Affinoid.{u} p) : A.IsAdmissibleOpen Set.univ := by
  rw [← whole A]
  exact adm 0

open Classical in
def inc (U : Set A.Point) (i : ULift.{u} Bool) :
    A.Point ↪ {z : A.Point × Bool // z.1 ∈ U → z.2 = false} where
  toFun x := ⟨(x, if x ∈ U then false else i.down), fun h => if_pos h⟩
  inj' := fun _ _ h => congrArg (fun z => z.val.1) h

theorem overlap (U : Set A.Point) (i j : ULift.{u} Bool) (x : A.Point) :
    inc U i x ∈ Set.range (inc U j) ↔ i = j ∨ x ∈ U := by
  classical
  constructor
  · rintro ⟨y,h⟩
    have e : y = x := congrArg (fun z => z.val.1) h
    subst y
    by_cases hx : x ∈ U
    · exact Or.inr hx
    · left
      apply ULift.ext
      simpa [inc, hx] using congrArg (fun z => z.val.2) h.symm
  · rintro (rfl | hx)
    · exact ⟨x,rfl⟩
    · exact ⟨x, Subtype.ext (by simp [inc, hx])⟩

def doubled (U : Set A.Point) (ho : A.IsAdmissibleOpen U) : RigidSpace.{u} p where
  Point := {z : A.Point × Bool // z.1 ∈ U → z.2 = false}
  Index := ULift.{u} Bool
  chart _ := A
  incl := inc U
  covers := by
    rintro ⟨⟨x,b⟩,h⟩
    refine ⟨⟨b⟩,x,Subtype.ext ?_⟩
    by_cases hx : x ∈ U
    · simp [inc, show b = false from h hx]
    · simp [inc,hx]
  overlapOpen := by
    intro i j
    by_cases h : i = j
    · simpa [Set.ext_iff, h] using allAdm A
    · have he : inc U i ⁻¹' Set.range (inc U j) = U := by
        ext x
        rw [Set.mem_preimage, overlap]
        simp [h]
      rw [he]
      exact ho
  agrees := fun {_ i j} a b => a = b ∧ ∀ x,
    inc U i (Affinoid.pointMap a x) = inc U j (Affinoid.pointMap b x)
  agreesOnPoints := fun h => h.2
  transition := by
    intro T i j a ha
    refine ⟨a, ⟨rfl, fun x => ?_⟩, fun b hb => hb.1.symm⟩
    obtain ⟨y,hy⟩ := ha x
    have e : y = Affinoid.pointMap a x := congrArg (fun z => z.val.1) hy
    exact hy.symm.trans (congrArg (inc U j) e)
  agreesRefl := fun _ => ⟨rfl, fun _ => rfl⟩
  agreesSymm := fun h => ⟨h.1.symm, fun x => (h.2 x).symm⟩
  agreesTrans := fun h k => ⟨h.1.trans k.1, fun x => (h.2 x).trans (k.2 x)⟩
  agreesComp := fun h c => ⟨congrArg (fun a => c.comp a) h.1,
    fun x => h.2 (Affinoid.pointMap c x)⟩

def liftEv (x : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p]) :
    (disc.{u} p).Ring →ₐ[ℚ_[p]] (res.{u} p).Ring :=
  (ULift.algEquiv.symm.toAlgHom).comp (x.comp ULift.algEquiv.toAlgHom)

def tvar (p : ℕ) [Fact p.Prime] : TateAlgebra p 1 :=
  ⟨monomial (Finsupp.single 0 1) (p : ℚ_[p])⁻¹, isRestricted_monomial _ _ _⟩

theorem outside : ¬ InValuationRing (res.{u} p) (ULift.up (p : ℚ_[p])⁻¹) := by
  rintro ⟨P,hP,h⟩
  have hi : IsIntegral ℤ_[p] (p : ℚ_[p])⁻¹ := by
    refine ⟨P,hP,?_⟩
    let d : (res.{u} p).Ring →+* ℚ_[p] := ULift.ringEquiv.toRingHom
    have e := congrArg d h
    let f := (algebraMap ℚ_[p] (res.{u} p).Ring).comp (algebraMap ℤ_[p] ℚ_[p])
    exact (P.hom_eval₂ f d (ULift.up (p : ℚ_[p])⁻¹)).symm.trans (e.trans (map_zero d))
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hz' : ‖(p : ℚ_[p])⁻¹‖ ≤ 1 := hz ▸ z.property
  rw [norm_inv] at hz'
  exact (one_lt_inv₀ (norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).mpr
    Padic.norm_p_lt_one |>.not_ge hz'

theorem different (p : ℕ) [Fact p.Prime] :
    ∃ U : Set (disc.{u} p).Point, (disc p).IsAdmissibleOpen U ∧
      U.Nonempty ∧ ∃ x, x ∉ U := by
  let t : (disc.{u} p).Ring := ULift.up (tvar p)
  refine ⟨ball (disc p) t, adm t, ?_, ?_⟩
  · refine ⟨_, (memBall (A := disc p) t (res p) (liftEv origin)).mpr ?_⟩
    have he : liftEv origin t = 0 := by
      change ULift.up (constantCoeff (tvar p).val) = ULift.up 0
      simp [tvar, ← coeff_zero_eq_constantCoeff, coeff_monomial, eq_comm]
    rw [he]
    unfold InValuationRing
    exact ⟨Polynomial.X, Polynomial.monic_X, Polynomial.eval₂_X _ _⟩
  · refine ⟨_, mt (memBall (A := disc p) t (res p) (liftEv ev)).mp ?_⟩
    have he : liftEv ev t = ULift.up (p : ℚ_[p])⁻¹ := by
      change ULift.up (ev (tvar p)) = ULift.up _
      congr 1
      change (∑' i, coeff i (tvar p).val) = _
      simp [tvar, coeff_monomial]
    rw [he]
    exact outside

theorem trivialIdem (a : (disc.{u} p).Ring) (ha : a * a = a) : a = 0 ∨ a = 1 := by
  let g : (disc.{u} p).Ring →+* MvPowerSeries (Fin 1) ℚ_[p] :=
    (TateAlgebra p 1).val.toRingHom.comp ULift.ringEquiv.toRingHom
  have inj : Function.Injective g := Subtype.val_injective.comp ULift.ringEquiv.injective
  have he : g a * g a = g a := (map_mul g a a).symm.trans (congrArg g ha)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (g a) with h | h
  · right
    apply inj
    rw [map_one]
    exact h.mul_left_cancel (he.trans (mul_one _).symm)
  · left
    apply inj
    rw [map_zero]
    apply h.mul_left_cancel
    rw [sub_mul, one_mul, he, sub_self, mul_zero]

theorem impossible (A : Affinoid.{u} p) (idem : ∀ a : A.Ring, a * a = a → a = 0 ∨ a = 1)
    (U : Set A.Point) (ho : A.IsAdmissibleOpen U)
    (hin : U.Nonempty) (hout : ∃ x, x ∉ U)
    (h : type_of% @OMA.S_mo_279517.main.{u}) : False := by
  let Z := doubled U ho
  let f : Z.MapToAffinoid A := {
    pullback := fun _ => AlgHom.id ℚ_[p] A.Ring
    compatible := fun hab => congrArg (fun a => a.comp (AlgHom.id ℚ_[p] A.Ring)) hab.1 }
  let i : ULift.{u} Bool := ⟨false⟩
  let j : ULift.{u} Bool := ⟨true⟩
  obtain ⟨e, he, hl⟩ := @h p inferInstance A Z f i (fun _ => RingHom.Flat.id _)
    (fun b => ⟨i,b,rfl⟩) (RingHom.Finite.id _) (fun b => ⟨b,rfl⟩)
  let a : A.Ring := e.onChart j
  have hh (x : A.Point) : x ∈ U ↔ a - 1 ∈ x.val := by
    have hn : j ≠ i := by decide
    exact (iff_of_eq (by simp [hn] : (j = i ∨ x ∈ U) = (x ∈ U))).symm.trans
      ((overlap U j i x).symm.trans (hl j x))
  have ha : a ^ 2 = a := he j
  rw [sq] at ha
  rcases idem a ha with h0 | h1
  · obtain ⟨⟨m,L,y,rfl⟩,hx⟩ := hin
    have hm := (hh _).mp hx
    rw [h0, RingHom.mem_ker, map_sub, map_zero, map_one] at hm
    simp at hm
  · obtain ⟨x,hx⟩ := hout
    exact hx ((hh x).mpr (by rw [h1, sub_self]; exact x.val.zero_mem))

end
end OMA.Aux_mo_279517

open OMA.Aux_mo_279517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279517.main) := by
  intro h
  obtain ⟨U,ho,hi,he⟩ := different 2
  exact impossible (disc 2) trivialIdem U ho hi he h
