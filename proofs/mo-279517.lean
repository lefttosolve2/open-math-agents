import OMAStatements.S_mo_279517

/- Crux. For every natural number p with p.Prime and every universe u, take A
to be the affinoid with ring ULift.{u} (TateAlgebra p 1). There exist t : A.Ring
and x₀ x₁ : A.Point such that the value of t is integral over ℤ_[p] at x₀
and nonintegral at x₁, and for every e : A.Ring, e ^ 2 = e implies e = 0 ∨ e = 1. -/

open OMA.S_mo_279517
open scoped Topology

noncomputable section

namespace OMA

universe u

variable {p : ℕ} [Fact p.Prime]

private def toSeries : TateAlgebra p 1 →ₐ[ℚ_[p]] PowerSeries ℚ_[p] :=
  (MvPowerSeries.rename (fun _ : Fin 1 => ())).comp (TateAlgebra p 1).val

private lemma toSeries_coeff (f : TateAlgebra p 1) (n : ℕ) :
    PowerSeries.coeff n (toSeries f) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n) f.val := by
  let e : Fin 1 ↪ Unit := ⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _⟩
  change MvPowerSeries.coeff (Finsupp.single () n)
    (MvPowerSeries.rename e f.val) = _
  simpa only [Finsupp.embDomain_single] using
    MvPowerSeries.coeff_embDomain_rename e f.val (Finsupp.single 0 n)

private lemma summable_eval_norm (f : TateAlgebra p 1) {a : ℚ_[p]} (ha : ‖a‖ < 1) :
    Summable (fun n : ℕ => ‖PowerSeries.coeff n (toSeries f) * a ^ n‖) := by
  have hf : Filter.Tendsto (fun d => ‖MvPowerSeries.coeff d f.val‖)
      Filter.cofinite (𝓝 0) := by
    have h := f.property
    change MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) f.val at h
    simpa [MvPowerSeries.IsRestricted, Finsupp.prod] using h
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto_cofinite hf).exists_norm_le
  refine ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left C).of_nonneg_of_le
    (fun n => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, toSeries_coeff]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg a) n)
  simpa using hC _ ⟨Finsupp.single 0 n, rfl⟩

private def discEval (a : ℚ_[p]) (ha : ‖a‖ < 1) : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p] where
  toFun f := ∑' n : ℕ, PowerSeries.coeff n (toSeries f) * a ^ n
  map_zero' := by simp
  map_one' := by
    rw [tsum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro n hn
      simp [PowerSeries.coeff_one, hn]
  map_add' f g := by
    simp only [map_add, add_mul]
    exact ((summable_eval_norm f ha).of_norm).tsum_add (summable_eval_norm g ha).of_norm
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_eval_norm f ha) (summable_eval_norm g ha)]
    congr 1
    funext n
    rw [map_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro kl hkl
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
    ring
  commutes' c := by
    rw [tsum_eq_single 0]
    · simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    · intro n hn
      simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, hn]

private def variableX : TateAlgebra p 1 :=
  ⟨MvPowerSeries.X 0, MvPowerSeries.isRestricted_monomial _ (Finsupp.single 0 1) 1⟩

private lemma discEval_variableX (a : ℚ_[p]) (ha : ‖a‖ < 1) :
    discEval a ha (variableX (p := p)) = a := by
  have hX : toSeries (variableX (p := p)) = PowerSeries.X :=
    MvPowerSeries.rename_X (fun _ : Fin 1 => ()) 0
  change (∑' n : ℕ, PowerSeries.coeff n (toSeries variableX) * a ^ n) = a
  rw [hX, tsum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro n hn
    simp [PowerSeries.coeff_X, hn]

private def disc (p : ℕ) [Fact p.Prime] : Affinoid.{u} p where
  Ring := ULift.{u} (TateAlgebra p 1)
  quotient := ⟨1, ULift.algEquiv.symm.toAlgHom, ULift.algEquiv.symm.surjective⟩

private lemma disc_idempotent (e : (disc.{u} p).Ring) (he : e ^ 2 = e) :
    e = 0 ∨ e = 1 := by
  let f : MvPowerSeries (Fin 1) ℚ_[p] := e.down.val
  have hf : f ^ 2 = f := congrArg (fun x : (disc.{u} p).Ring => x.down.val) he
  have hz : f * (1 - f) = 0 := by rw [mul_sub, mul_one, ← pow_two, hf, sub_self]
  have h : f = 0 ∨ f = 1 := by
    by_cases hc : MvPowerSeries.constantCoeff f = 0
    · have hu : IsUnit (1 - f) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hc])
      exact Or.inl (hu.mul_right_cancel (hz.trans (zero_mul _).symm))
    · have hu : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
      exact Or.inr ((sub_eq_zero.mp (hu.mul_left_cancel (hz.trans (mul_zero _).symm))).symm)
  exact h.imp (fun h0 => ULift.ext _ _ (Subtype.ext h0))
    (fun h1 => ULift.ext _ _ (Subtype.ext h1))

private def integralRegion (A : Affinoid.{u} p) (t : A.Ring) : Set A.Point :=
  {x | ∃ P : Polynomial ℤ_[p], P.Monic ∧
      P.eval₂ ((algebraMap ℚ_[p] A.Ring).comp (algebraMap ℤ_[p] ℚ_[p])) t ∈ x.val}

private lemma integralRegion_pointMap {A T : Affinoid.{u} p}
    (f : A.Ring →ₐ[ℚ_[p]] T.Ring) (t : A.Ring) (x : T.Point) :
    Affinoid.pointMap f x ∈ integralRegion A t ↔ x ∈ integralRegion T (f t) := by
  have hf : f.toRingHom.comp ((algebraMap ℚ_[p] A.Ring).comp (algebraMap ℤ_[p] ℚ_[p])) =
      (algebraMap ℚ_[p] T.Ring).comp (algebraMap ℤ_[p] ℚ_[p]) := by
    ext z
    exact f.commutes _
  change (∃ P : Polynomial ℤ_[p], P.Monic ∧
    f.toRingHom (P.eval₂ ((algebraMap ℚ_[p] A.Ring).comp (algebraMap ℤ_[p] ℚ_[p])) t) ∈ x.val) ↔
    ∃ P : Polynomial ℤ_[p], P.Monic ∧
      P.eval₂ ((algebraMap ℚ_[p] T.Ring).comp (algebraMap ℤ_[p] ℚ_[p])) (f.toRingHom t) ∈ x.val
  simp only [Polynomial.hom_eval₂, hf]

private lemma integralRegion_rational (A : Affinoid.{u} p) (t : A.Ring) :
    A.IsRational (integralRegion A t) := by
  refine ⟨1, fun _ => t, 1, (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_insert _ _)), ?_⟩
  intro L f
  have hf : f.toRingHom.comp ((algebraMap ℚ_[p] A.Ring).comp (algebraMap ℤ_[p] ℚ_[p])) =
      (algebraMap ℚ_[p] L.Ring).comp (algebraMap ℤ_[p] ℚ_[p]) := by
    ext z
    exact f.commutes _
  change (∃ P : Polynomial ℤ_[p], P.Monic ∧
    f.toRingHom (P.eval₂ ((algebraMap ℚ_[p] A.Ring).comp (algebraMap ℤ_[p] ℚ_[p])) t) = 0) ↔ _
  simp only [Polynomial.hom_eval₂, hf, AlgHom.coe_toRingHom, map_one, div_one, Fin.forall_fin_one]
  exact (and_iff_right (one_ne_zero : (1 : L.Ring) ≠ 0)).symm

private lemma integralRegion_admissible (A : Affinoid.{u} p) (t : A.Ring) :
    A.IsAdmissibleOpen (integralRegion A t) := by
  classical
  refine ⟨{integralRegion A t}, ?_, by simp, ?_⟩
  · intro V hV
    obtain rfl : V = integralRegion A t := hV
    exact integralRegion_rational A t
  · intro T f hf
    refine ⟨{integralRegion T (f t)}, ?_, ?_⟩
    · intro W hW
      obtain rfl : W = integralRegion T (f t) := Finset.mem_singleton.mp hW
      exact ⟨integralRegion_rational T (f t), integralRegion A t, Set.mem_singleton _,
        fun x hx => (integralRegion_pointMap f t x).mpr hx⟩
    · intro x
      exact ⟨integralRegion T (f t), Finset.mem_singleton_self _,
        (integralRegion_pointMap f t x).mp (hf x)⟩

private lemma admissible_univ (A : Affinoid.{u} p) :
    A.IsAdmissibleOpen Set.univ := by
  have h : integralRegion A 0 = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    exact ⟨Polynomial.X, Polynomial.monic_X, by simp⟩
  rw [← h]
  exact integralRegion_admissible A 0

private def doubleIncl {A : Affinoid.{u} p} (U : Set A.Point) (i : Bool) :
    A.Point ↪ {z : A.Point × Bool // z.1 ∈ U → z.2 = false} := by
  classical
  exact ⟨fun x => ⟨(x, if x ∈ U then false else i), fun hx => if_pos hx⟩,
    fun _ _ h => congrArg (fun z => z.val.1) h⟩

private lemma doubleIncl_eq {A : Affinoid.{u} p} (U : Set A.Point)
    (i j : Bool) (x y : A.Point) :
    doubleIncl U i x = doubleIncl U j y ↔ x = y ∧ (i = j ∨ x ∈ U) := by
  classical
  constructor
  · intro h
    have hxy : x = y := congrArg (fun z => z.val.1) h
    subst y
    refine ⟨rfl, ?_⟩
    by_cases hx : x ∈ U
    · exact Or.inr hx
    · exact Or.inl (by
        simpa [doubleIncl, hx] using congrArg (fun z => z.val.2) h)
  · rintro ⟨rfl, hij | hx⟩
    · rw [hij]
    · exact Subtype.ext (by simp [doubleIncl, hx])

private lemma doubleIncl_overlap {A : Affinoid.{u} p} (U : Set A.Point) (i j : Bool)
    (x : A.Point) :
    doubleIncl U i x ∈ Set.range (doubleIncl U j) ↔ i = j ∨ x ∈ U := by
  constructor
  · rintro ⟨y, h⟩
    exact (doubleIncl_eq U i j x y).mp h.symm |>.2
  · intro h
    exact ⟨x, ((doubleIncl_eq U i j x x).mpr ⟨rfl, h⟩).symm⟩

private def doubled (A : Affinoid.{u} p) (U : Set A.Point) (hU : A.IsAdmissibleOpen U) :
    RigidSpace.{u} p where
  Point := {z : A.Point × Bool // z.1 ∈ U → z.2 = false}
  Index := ULift.{u} Bool
  chart _ := A
  incl i := doubleIncl U i.down
  covers := by
    classical
    rintro ⟨⟨x, i⟩, hi⟩
    refine ⟨⟨i⟩, x, Subtype.ext ?_⟩
    change x ∈ U → i = false at hi
    by_cases hx : x ∈ U
    · simp [doubleIncl, hx, hi hx]
    · simp [doubleIncl, hx]
  overlapOpen i j := by
    by_cases h : i.down = j.down
    · have hset : doubleIncl U i.down ⁻¹' Set.range (doubleIncl U j.down) = Set.univ := by
        ext x
        simp [doubleIncl_overlap, h]
      rw [hset]
      exact admissible_univ A
    · have hset : doubleIncl U i.down ⁻¹' Set.range (doubleIncl U j.down) = U := by
        ext x
        change doubleIncl U i.down x ∈ Set.range (doubleIncl U j.down) ↔ x ∈ U
        rw [doubleIncl_overlap, or_iff_right h]
      rw [hset]
      exact hU
  agrees := fun {_ i j} a b => a = b ∧ ∀ x,
    doubleIncl U i.down (Affinoid.pointMap a x) = doubleIncl U j.down (Affinoid.pointMap b x)
  agreesOnPoints h := h.2
  transition := by
    intro T i j a h
    refine ⟨a, ⟨rfl, ?_⟩, fun b hb => hb.1.symm⟩
    intro x
    exact (doubleIncl_eq U i.down j.down _ _).mpr
      ⟨rfl, (doubleIncl_overlap U i.down j.down _).mp (h x)⟩
  agreesRefl _ := ⟨rfl, fun _ => rfl⟩
  agreesSymm h := ⟨h.1.symm, fun x => (h.2 x).symm⟩
  agreesTrans h k := ⟨h.1.trans k.1, fun x => (h.2 x).trans (k.2 x)⟩
  agreesComp h c := ⟨congrArg (fun a => c.comp a) h.1, fun x => h.2 (Affinoid.pointMap c x)⟩

private def doubledMap {A : Affinoid.{u} p} {U : Set A.Point}
    (hU : A.IsAdmissibleOpen U) : (doubled A U hU).MapToAffinoid A where
  pullback _ := AlgHom.id _ _
  compatible h := congrArg (fun a => a.comp (AlgHom.id _ _)) h.1

private lemma pointMap_id {A : Affinoid.{u} p} (x : A.Point) :
    Affinoid.pointMap (AlgHom.id _ _) x = x := by
  apply Subtype.ext
  rfl

private def evalLift (a : ℚ_[p]) (ha : ‖a‖ < 1) :
    (disc.{u} p).Ring →ₐ[ℚ_[p]] ℚ_[p] :=
  (discEval a ha).comp ULift.algEquiv.toAlgHom

private def discPoint (a : ℚ_[p]) (ha : ‖a‖ < 1) : (disc.{u} p).Point :=
  ⟨RingHom.ker (evalLift a ha).toRingHom,
    ⟨{ Ring := ULift.{u} ℚ_[p], finite := inferInstance },
      ULift.algEquiv.symm.toAlgHom.comp (evalLift a ha), by
        ext z
        change ULift.up (evalLift a ha z) = ULift.up 0 ↔ evalLift a ha z = 0
        simp only [ULift.up.injEq]⟩⟩

private def overlapParam (p : ℕ) [Fact p.Prime] : (disc.{u} p).Ring :=
  algebraMap ℚ_[p] (disc.{u} p).Ring ((p : ℚ_[p]) ^ 2)⁻¹ *
    (show (disc.{u} p).Ring from ULift.up (variableX (p := p)))

private lemma overlapParam_eval (a : ℚ_[p]) (ha : ‖a‖ < 1) :
    evalLift.{u} a ha (overlapParam p) = ((p : ℚ_[p]) ^ 2)⁻¹ * a := by
  rw [overlapParam, map_mul, AlgHom.commutes]
  exact congrArg (fun v => ((p : ℚ_[p]) ^ 2)⁻¹ * v) (discEval_variableX a ha)

private lemma discPoint_mem (a : ℚ_[p]) (ha : ‖a‖ < 1) :
    discPoint.{u} a ha ∈ integralRegion (disc p) (overlapParam p) ↔
      IsIntegral ℤ_[p] (((p : ℚ_[p]) ^ 2)⁻¹ * a) := by
  have hf : (evalLift.{u} a ha).toRingHom.comp
      ((algebraMap ℚ_[p] (disc.{u} p).Ring).comp (algebraMap ℤ_[p] ℚ_[p])) =
      algebraMap ℤ_[p] ℚ_[p] := by
    ext z
    exact (evalLift a ha).commutes _
  change (∃ P : Polynomial ℤ_[p], P.Monic ∧
    (evalLift.{u} a ha).toRingHom
      (P.eval₂ ((algebraMap ℚ_[p] (disc.{u} p).Ring).comp (algebraMap ℤ_[p] ℚ_[p]))
        (overlapParam p)) = 0) ↔ _
  have heval : (evalLift.{u} a ha).toRingHom (overlapParam p) =
      ((p : ℚ_[p]) ^ 2)⁻¹ * a := overlapParam_eval.{u} a ha
  simp only [Polynomial.hom_eval₂, hf, heval] <;> rfl

private lemma discPoint_zero_mem :
    discPoint.{u} (0 : ℚ_[p]) (by simp) ∈ integralRegion (disc p) (overlapParam p) := by
  rw [discPoint_mem, mul_zero]
  exact isIntegral_zero

private lemma discPoint_p_not_mem :
    discPoint.{u} (p : ℚ_[p]) Padic.norm_p_lt_one ∉
      integralRegion (disc p) (overlapParam p) := by
  rw [discPoint_mem]
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have heq : ((p : ℚ_[p]) ^ 2)⁻¹ * p = (p : ℚ_[p])⁻¹ := by
    field_simp
  rw [heq]
  intro hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hz' : ‖(algebraMap ℤ_[p] ℚ_[p]) z‖ ≤ 1 := z.property
  rw [hz, norm_inv, Padic.norm_p, inv_inv] at hz'
  exact (not_le_of_gt (by exact_mod_cast (Fact.out : p.Prime).one_lt)) hz'

end OMA

open OMA in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279517.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := disc 2
  let U := integralRegion A (overlapParam 2)
  let hU : A.IsAdmissibleOpen U := integralRegion_admissible A _
  let Z := doubled A U hU
  let f := doubledMap hU
  obtain ⟨e, he, hlocus⟩ := h (p := 2) A Z f ⟨false⟩
    (fun _ => RingHom.Flat.id _)
    (fun b => ⟨⟨false⟩, b, pointMap_id b⟩)
    (AlgHom.Finite.id _ _)
    (fun b => ⟨b, pointMap_id b⟩)
  let x₀ : A.Point := discPoint (0 : ℚ_[2]) (by simp)
  let x₁ : A.Point := discPoint (2 : ℚ_[2]) Padic.norm_p_lt_one
  have h₀ : x₀ ∈ U := discPoint_zero_mem
  have h₁ : x₁ ∉ U := discPoint_p_not_mem
  have hm₀ := (hlocus ⟨true⟩ x₀).mp ((doubleIncl_overlap U true false x₀).mpr (Or.inr h₀))
  have hm₁ := (hlocus ⟨true⟩ x₁).mpr
  let c : A.Ring := e.onChart ⟨true⟩
  rcases disc_idempotent c (he ⟨true⟩) with hzero | hone
  · change c - 1 ∈ x₀.val at hm₀
    rw [hzero] at hm₀
    change evalLift (0 : ℚ_[2]) (by simp) ((0 : A.Ring) - 1) = 0 at hm₀
    have hz : (0 : ℚ_[2]) - 1 = 0 := by
      simpa only [map_sub, map_zero, map_one] using hm₀
    exact zero_ne_one (sub_eq_zero.mp hz)
  · have hmem : c - 1 ∈ x₁.val := by
      have hsub : c - 1 = 0 := sub_eq_zero.mpr hone
      rw [hsub]
      exact Ideal.zero_mem _
    exact h₁ (((doubleIncl_overlap U true false x₁).mp (hm₁ hmem)).resolve_left
      (fun htf => Bool.noConfusion htf))

