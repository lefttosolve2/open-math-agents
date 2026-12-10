import OMAStatements.S_mo_389213

namespace OMA.P_mo_389213

open OMA.S_mo_389213

/-! ## Basic Abelian Group Identities -/

private theorem ab_add_right_neg (G : AbGrp) (x : G.car) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_sub_eq_zero_iff (G : AbGrp) (x y : G.car) :
    subAb G x y = G.zero ↔ x = y := by
  constructor
  · intro h
    dsimp only [subAb] at h
    have h1 : G.add (G.add x (G.neg y)) y = G.add G.zero y := congrArg (fun u => G.add u y) h
    rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact ab_add_right_neg G x

private theorem ab_hom_map_neg {G H : AbGrp} (f : AbHom G H) (x : G.car) :
    f.fn (G.neg x) = H.neg (f.fn x) := by
  have h1 : H.add (f.fn (G.neg x)) (f.fn x) = H.zero := by
    rw [← f.map_add, G.add_left_neg, f.map_zero]
  have h2 := congrArg (fun u => H.add u (H.neg (f.fn x))) h1
  rw [H.add_assoc, ab_add_right_neg H, H.add_zero, H.zero_add] at h2
  exact h2

private theorem ab_hom_map_sub {G H : AbGrp} (f : AbHom G H) (x y : G.car) :
    f.fn (subAb G x y) = subAb H (f.fn x) (f.fn y) := by
  dsimp only [subAb]
  rw [f.map_add, ab_hom_map_neg]

/-! ## Part 1: Long Exact Sequence Cokernel Identification & Vanishing Criteria -/

private theorem part1_proof : part1_les_cokernel_characterization := by
  refine ⟨?_, ?_, ?_⟩
  · intro L
    let φ : Coker L.fPull → KerSub L.delta :=
      Quot.lift
        (fun y : L.HYq.car => ⟨L.alpha.fn y, L.exact_Q_comp y⟩)
        (fun y1 y2 hrel => by
          rcases hrel with ⟨x, hx⟩
          apply Subtype.ext
          have hsub : subAb L.HQq (L.alpha.fn y1) (L.alpha.fn y2) = L.HQq.zero := by
            rw [← ab_hom_map_sub L.alpha y1 y2, ← hx, L.exact_Y_comp x]
          exact (ab_sub_eq_zero_iff L.HQq (L.alpha.fn y1) (L.alpha.fn y2)).mp hsub)
    refine ⟨φ, fun _ => rfl, ?_, ?_⟩
    · intro c1 c2 hEq
      refine Quot.inductionOn c1 (fun y1 => ?_) hEq
      refine Quot.inductionOn c2 (fun y2 => ?_)
      intro h
      have hval : L.alpha.fn y1 = L.alpha.fn y2 := congrArg Subtype.val h
      have hsub : L.alpha.fn (subAb L.HYq y1 y2) = L.HQq.zero := by
        rw [ab_hom_map_sub L.alpha y1 y2, (ab_sub_eq_zero_iff L.HQq _ _).mpr hval]
      have him : InIm L.fPull (subAb L.HYq y1 y2) := L.exact_Y_ker (subAb L.HYq y1 y2) hsub
      exact Quot.sound him
    · intro k
      rcases L.exact_Q_ker k.1 k.2 with ⟨y, hy⟩
      refine ⟨Quot.mk (CokerRel L.fPull) y, ?_⟩
      apply Subtype.ext
      exact hy
  · intro L
    constructor
    · intro hsurj q1 q2 hq
      have hsub : L.delta.fn (subAb L.HQq q1 q2) = L.HXq1.zero := by
        rw [ab_hom_map_sub L.delta q1 q2, (ab_sub_eq_zero_iff L.HXq1 _ _).mpr hq]
      rcases L.exact_Q_ker (subAb L.HQq q1 q2) hsub with ⟨y, hy⟩
      rcases hsurj y with ⟨x, hx⟩
      have hzero : subAb L.HQq q1 q2 = L.HQq.zero := by
        rw [← hy, ← hx, L.exact_Y_comp x]
      exact (ab_sub_eq_zero_iff L.HQq q1 q2).mp hzero
    · intro hinj y
      have hdelta : L.delta.fn (L.alpha.fn y) = L.delta.fn L.HQq.zero := by
        rw [L.exact_Q_comp y, L.delta.map_zero]
      have halpha : L.alpha.fn y = L.HQq.zero := hinj (L.alpha.fn y) L.HQq.zero hdelta
      exact L.exact_Y_ker y halpha
  · intro L hsub y
    exact L.exact_Y_ker y (hsub (L.alpha.fn y))

/-! ## Part 2: Exact Mayer-Vietoris Conductor Descent Criterion -/

private theorem part2_proof : part2_mayer_vietoris_descent_criterion := by
  refine ⟨?_, ?_⟩
  · intro M
    constructor
    · intro hsurj y
      rcases hsurj y with ⟨x, hx⟩
      refine ⟨M.iPull.fn x, ?_⟩
      rw [← hx, M.sq_comm x]
    · intro hdesc y
      rcases hdesc y with ⟨z, hzg⟩
      rcases M.exact_YZ y z hzg with ⟨x, hxf, _⟩
      exact ⟨x, hxf⟩
  · intro M hg y
    rcases hg (M.jPull.fn y) with ⟨z, hz⟩
    rcases M.exact_YZ y z hz.symm with ⟨x, hxf, _⟩
    exact ⟨x, hxf⟩

/-! ## Part 3: Concrete Vanishing and Non-Vanishing Witnesses -/

private def zeroAbGrp : AbGrp where
  car := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

private def intAbGrp : AbGrp where
  car := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

private def idAbHom (G : AbGrp) : AbHom G G where
  fn x := x
  map_zero := rfl
  map_add _ _ := rfl

private def zeroAbHom (G H : AbGrp) : AbHom G H where
  fn _ := H.zero
  map_zero := rfl
  map_add _ _ := (H.add_zero H.zero).symm

/-- Nodal-curve normalization in degree 0: H^0(X)=Z ≃ H^0(Y)=Z, H^0(X,Q)=Z ↪ H^1(X)=Z. -/
private def nodalCurveLES : FiniteBirationalLES where
  HXq := intAbGrp
  HYq := intAbGrp
  HQq := intAbGrp
  HXq1 := intAbGrp
  fPull := idAbHom intAbGrp
  alpha := zeroAbHom intAbGrp intAbGrp
  delta := idAbHom intAbGrp
  exact_Y_comp _ := rfl
  exact_Y_ker y _ := ⟨y, rfl⟩
  exact_Q_comp _ := rfl
  exact_Q_ker _ h := ⟨(0 : Int), h.symm⟩

/-- Curve-gluing along involution in degree 1: H^1(X)=0, H^1(Y)=Z, H^1(Z)=0, H^1(E)=Z. -/
private def curveGluingMV : ConductorMV where
  HXq := zeroAbGrp
  HYq := intAbGrp
  HZq := zeroAbGrp
  HEq := intAbGrp
  fPull := zeroAbHom zeroAbGrp intAbGrp
  iPull := idAbHom zeroAbGrp
  jPull := idAbHom intAbGrp
  gPull := zeroAbHom zeroAbGrp intAbGrp
  sq_comm _ := rfl
  exact_YZ _ _ h := ⟨PUnit.unit, h.symm, rfl⟩

private theorem part3_proof : part3_concrete_vanishing_and_nonvanishing_witnesses := by
  refine ⟨?_, ?_⟩
  · refine ⟨nodalCurveLES, ?_, fun y => ⟨y, rfl⟩⟩
    intro hsub
    have h10 : (1 : Int) = 0 := hsub (1 : Int)
    exact absurd h10 (by decide)
  · refine ⟨curveGluingMV, ?_⟩
    intro hsurj
    rcases hsurj (1 : Int) with ⟨_, hx⟩
    have h01 : (0 : Int) = 1 := hx
    exact absurd h01 (by decide)

end OMA.P_mo_389213

theorem OMA.solution : type_of% @OMA.S_mo_389213.main :=
  ⟨OMA.P_mo_389213.part1_proof,
   OMA.P_mo_389213.part2_proof,
   OMA.P_mo_389213.part3_proof⟩
