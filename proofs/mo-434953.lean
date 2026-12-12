import OMAStatements.S_mo_434953

namespace OMA.P_mo_434953

open OMA.S_mo_434953

/-! ## Abelian Group & Homomorphism Lemmas -/

section AbLemmas

variable {A B : AbGroup}

private theorem ab_add_zero (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 : A.add (A.neg a) (A.add a b) = A.add (A.neg a) (A.add a c) := by rw [h]
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_eq_of_add_eq_zero {a b : A.Carrier} (h : A.add a b = A.zero) :
    A.neg a = b := by
  apply ab_add_left_cancel (a := a)
  rw [ab_add_right_neg, h]

private theorem ab_neg_zero : A.neg A.zero = A.zero :=
  ab_neg_eq_of_add_eq_zero (A.zero_add A.zero)

private theorem ab_neg_neg (x : A.Carrier) : A.neg (A.neg x) = x :=
  ab_neg_eq_of_add_eq_zero (A.add_left_neg x)

private theorem ab_neg_add (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply ab_neg_eq_of_add_eq_zero
  rw [A.add_assoc, ← A.add_assoc y (A.neg x) (A.neg y), A.add_comm y (A.neg x),
      A.add_assoc (A.neg x) y (A.neg y), ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private theorem ab_add_add_add_comm (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d]

private theorem ab_sub_self (x : A.Carrier) : abSub x x = A.zero :=
  ab_add_right_neg x

private theorem ab_sub_zero (x : A.Carrier) : abSub x A.zero = x := by
  simp only [abSub, ab_neg_zero, ab_add_zero]

private theorem ab_sub_add_cancel (a b : A.Carrier) : A.add (abSub a b) b = a := by
  simp only [abSub, A.add_assoc, A.add_left_neg, ab_add_zero]

private theorem ab_sub_add_sub (a b c d : A.Carrier) :
    A.add (abSub a b) (abSub c d) = abSub (A.add a c) (A.add b d) := by
  simp only [abSub, ab_neg_add, ab_add_add_add_comm]

private theorem ab_sub_eq_sub_iff (a b c d : A.Carrier) :
    abSub a b = abSub c d ↔ abSub a c = abSub b d := by
  constructor <;> intro h
  · have h1 : A.add (abSub a b) (abSub b c) = A.add (abSub c d) (abSub b c) := by rw [h]
    have hl : A.add (abSub a b) (abSub b c) = abSub a c := by
      simp only [abSub, A.add_assoc, ← A.add_assoc (A.neg b) b, A.add_left_neg, A.zero_add]
    have hr : A.add (abSub c d) (abSub b c) = abSub b d := by
      rw [A.add_comm]
      simp only [abSub, A.add_assoc, ← A.add_assoc (A.neg c) c, A.add_left_neg, A.zero_add]
    rw [hl, hr] at h1
    exact h1
  · have h1 : A.add (abSub a c) (abSub c b) = A.add (abSub b d) (abSub c b) := by rw [h]
    have hl : A.add (abSub a c) (abSub c b) = abSub a b := by
      simp only [abSub, A.add_assoc, ← A.add_assoc (A.neg c) c, A.add_left_neg, A.zero_add]
    have hr : A.add (abSub b d) (abSub c b) = abSub c d := by
      rw [A.add_comm]
      simp only [abSub, A.add_assoc, ← A.add_assoc (A.neg b) b, A.add_left_neg, A.zero_add]
    rw [hl, hr] at h1
    exact h1

private theorem ab_neg_sub (a b : A.Carrier) : A.neg (abSub a b) = abSub b a := by
  simp only [abSub, ab_neg_add, ab_neg_neg, A.add_comm]

private theorem ab_sub_cancel_left (a b c : A.Carrier) :
    abSub (abSub a b) (abSub a c) = abSub c b := by
  simp only [abSub, ab_neg_add, ab_neg_neg]
  rw [ab_add_add_add_comm, ab_add_right_neg, A.zero_add, A.add_comm]

private theorem ab_sub_sub_right (a b c : A.Carrier) :
    abSub (abSub a b) c = abSub a (A.add b c) := by
  simp only [abSub, ab_neg_add, A.add_assoc]

private theorem hom_map_zero (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

private theorem hom_map_neg (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  symm
  apply ab_neg_eq_of_add_eq_zero
  rw [← f.map_add, ab_add_right_neg, hom_map_zero]

private theorem hom_map_sub (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (abSub x y) = abSub (f.toFun x) (f.toFun y) := by
  simp only [abSub, f.map_add, hom_map_neg]

end AbLemmas

/-! ## Parts 1–4: Cheeger–Simons Differential Euler Character & `δ₂(χ̂(V)) = χ(V)` -/

section CheegerSimons

variable (RI : RealWithInt) (D : SphereBundleData RI)

private theorem exists_decomp (z : D.C2n1M.Carrier) (hz : D.d1M.toFun z = D.C2n2M.zero) :
    ∃ y : D.C2n1S.Carrier, ∃ w : D.C2nM.Carrier,
      D.d1S.toFun y = D.C2n2S.zero ∧
      z = D.C2n1M.add (D.pi1.toFun y) (D.d2M.toFun w) := by
  refine ⟨D.s1.toFun z, D.C2nM.zero, D.s1_cycle z hz, ?_⟩
  rw [D.pi1_s1, hom_map_zero, ab_add_zero]

private theorem cs_well_defined
    (z : D.C2n1M.Carrier) (y1 y2 : D.C2n1S.Carrier) (w1 w2 : D.C2nM.Carrier)
    (hy1 : D.d1S.toFun y1 = D.C2n2S.zero)
    (hy2 : D.d1S.toFun y2 = D.C2n2S.zero)
    (hz1 : z = D.C2n1M.add (D.pi1.toFun y1) (D.d2M.toFun w1))
    (hz2 : z = D.C2n1M.add (D.pi1.toFun y2) (D.d2M.toFun w2)) :
    ModInt RI (csRaw D y1 w1) (csRaw D y2 w2) := by
  obtain ⟨τ, hτ⟩ := D.pi2_surj (abSub w1 w2)
  let v : D.C2n1S.Carrier := D.C2n1S.add (abSub y1 y2) (D.d2S.toFun τ)
  have hv_cyc : D.d1S.toFun v = D.C2n2S.zero := by
    simp only [v, D.d1S.map_add, hom_map_sub, hy1, hy2, ab_sub_self, D.dS_sq, D.C2n2S.zero_add]
  have hv_vert : D.pi1.toFun v = D.C2n1M.zero := by
    simp only [v, D.pi1.map_add, hom_map_sub, D.pi_comm2, hτ]
    rw [ab_sub_add_sub, ← hz1, ← hz2, ab_sub_self]
  have hQ : D.Q.toFun v = RI.iota.toFun (D.u.toFun v) := D.fiber_norm v hv_cyc hv_vert
  refine ⟨D.u.toFun v, ?_⟩
  rw [← hQ]
  simp only [v, csRaw, D.Q.map_add, hom_map_sub, D.dQ_eq_piP, hτ, ab_sub_add_sub]

private theorem liftT1_agrees
    (z : D.C2n1M.Carrier) (y : D.C2n1S.Carrier) (w : D.C2nM.Carrier)
    (hz : D.d1M.toFun z = D.C2n2M.zero)
    (hy : D.d1S.toFun y = D.C2n2S.zero)
    (hzw : z = D.C2n1M.add (D.pi1.toFun y) (D.d2M.toFun w)) :
    ModInt RI ((liftT1 D).toFun z) (csRaw D y w) := by
  have hz0 : z = D.C2n1M.add (D.pi1.toFun (D.s1.toFun z)) (D.d2M.toFun D.C2nM.zero) := by
    rw [D.pi1_s1, hom_map_zero, ab_add_zero]
  obtain ⟨k0, hk0⟩ := cs_well_defined RI D z (D.s1.toFun z) y D.C2nM.zero w
    (D.s1_cycle z hz) hy hz0 hzw
  have hraw0 : csRaw D (D.s1.toFun z) D.C2nM.zero = D.Q.toFun (D.s1.toFun z) := by
    simp only [csRaw, hom_map_zero, ab_add_zero]
  rw [hraw0] at hk0
  let k0' : intGroup.Carrier := k0
  refine ⟨abSub k0' (D.u.toFun (D.s1.toFun z)), ?_⟩
  rw [hom_map_sub, ← hk0]
  simp only [liftT1, abSub]
  rw [RI.R.add_assoc, RI.R.add_comm (RI.R.neg (RI.iota.toFun (D.u.toFun (D.s1.toFun z)))),
      ← RI.R.add_assoc]

private theorem liftT1_coboundary (w : D.C2nM.Carrier) :
    (liftT1 D).toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (RI.iota.toFun (D.e.toFun w)) := by
  obtain ⟨τ, hτ⟩ := D.pi2_surj w
  let v : D.C2n1S.Carrier := abSub (D.s1.toFun (D.d2M.toFun w)) (D.d2S.toFun τ)
  have hv_cyc : D.d1S.toFun v = D.C2n2S.zero := by
    simp only [v, hom_map_sub, D.s1_cycle (D.d2M.toFun w) (D.dM_sq w), D.dS_sq, ab_sub_self]
  have hv_vert : D.pi1.toFun v = D.C2n1M.zero := by
    simp only [v, hom_map_sub, D.pi1_s1, D.pi_comm2, hτ, ab_sub_self]
  have hQ : D.Q.toFun v = RI.iota.toFun (D.u.toFun v) := D.fiber_norm v hv_cyc hv_vert
  simp only [v, hom_map_sub, D.dQ_eq_piP, D.du_eq_pie, hτ] at hQ
  rw [ab_sub_eq_sub_iff] at hQ
  exact hQ

private theorem liftT0_agrees
    (z : D.C2n1M.Carrier) (y : D.C2n1S.Carrier) (w : D.C2nM.Carrier)
    (hz : D.d1M.toFun z = D.C2n2M.zero)
    (hy : D.d1S.toFun y = D.C2n2S.zero)
    (hzw : z = D.C2n1M.add (D.pi1.toFun y) (D.d2M.toFun w)) :
    ModInt RI ((liftT0 D).toFun z) (csRaw D y w) := by
  have hz0 : z = D.C2n1M.add (D.pi1.toFun (D.s1.toFun z)) (D.d2M.toFun D.C2nM.zero) := by
    rw [D.pi1_s1, hom_map_zero, ab_add_zero]
  have hraw0 : csRaw D (D.s1.toFun z) D.C2nM.zero = (liftT0 D).toFun z := by
    simp only [csRaw, liftT0, hom_map_zero, ab_add_zero]
  rw [← hraw0]
  exact cs_well_defined RI D z (D.s1.toFun z) y D.C2nM.zero w (D.s1_cycle z hz) hy hz0 hzw

private theorem liftT0_coboundary (w : D.C2nM.Carrier) :
    (liftT0 D).toFun (D.d2M.toFun w) =
      abSub (D.P.toFun w) (RI.iota.toFun ((cocycleC0 D).toFun w)) := by
  have h1 := liftT1_coboundary RI D w
  simp only [liftT1] at h1
  have h2 : RI.R.add (abSub (D.Q.toFun (D.s1.toFun (D.d2M.toFun w)))
                             (RI.iota.toFun (D.u.toFun (D.s1.toFun (D.d2M.toFun w)))))
                     (RI.iota.toFun (D.u.toFun (D.s1.toFun (D.d2M.toFun w)))) =
            RI.R.add (abSub (D.P.toFun w) (RI.iota.toFun (D.e.toFun w)))
                     (RI.iota.toFun (D.u.toFun (D.s1.toFun (D.d2M.toFun w)))) := by
    rw [h1]
  rw [ab_sub_add_cancel] at h2
  simp only [liftT0, cocycleC0, hom_map_sub]
  rw [h2]
  simp only [abSub, ab_neg_add, ab_neg_neg, RI.R.add_assoc]

private theorem cocycleC0_cohomologous : IntCohomologous D.d2M (cocycleC0 D) D.e := by
  let k : AbHom D.C2n1M intGroup :=
    { toFun := fun x => intGroup.neg (D.u.toFun (D.s1.toFun x))
      map_add := fun x y => by
        rw [D.s1.map_add, D.u.map_add, ab_neg_add] }
  refine ⟨k, ?_⟩
  intro w
  simp only [cocycleC0, k, abSub]
  rw [intGroup.add_comm (D.e.toFun w), intGroup.add_assoc, ab_add_right_neg, ab_add_zero]

private theorem delta2_eq_euler
    (T : AbHom D.C2n1M RI.R) (c : AbHom D.C2nM intGroup)
    (diffInt : D.C2n1M.Carrier → Int)
    (hdiff : ∀ z : D.C2n1M.Carrier, D.d1M.toFun z = D.C2n2M.zero →
      abSub (T.toFun z) ((liftT1 D).toFun z) = RI.iota.toFun (diffInt z))
    (hcob : ∀ w : D.C2nM.Carrier,
      T.toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (RI.iota.toFun (c.toFun w))) :
    IntCohomologous D.d2M c D.e := by
  let f : D.C2n1M.Carrier → intGroup.Carrier := diffInt
  let k : AbHom D.C2n1M intGroup :=
    { toFun := fun x => intGroup.neg (f (D.cycleRetract.toFun x))
      map_add := fun x y => by
        have hx := D.retract_cycle x
        have hy := D.retract_cycle y
        have hxy := D.retract_cycle (D.C2n1M.add x y)
        have hadd : f (D.cycleRetract.toFun (D.C2n1M.add x y)) =
            intGroup.add (f (D.cycleRetract.toFun x)) (f (D.cycleRetract.toFun y)) := by
          apply RI.iota_inj
          rw [← hdiff _ hxy, RI.iota.map_add, ← hdiff _ hx, ← hdiff _ hy]
          rw [D.cycleRetract.map_add, T.map_add, (liftT1 D).map_add, ab_sub_add_sub]
        rw [hadd, ab_neg_add] }
  refine ⟨k, ?_⟩
  intro w
  apply RI.iota_inj
  have hcyc : D.d1M.toFun (D.d2M.toFun w) = D.C2n2M.zero := D.dM_sq w
  have hret : D.cycleRetract.toFun (D.d2M.toFun w) = D.d2M.toFun w :=
    D.retract_id_on_cycle (D.d2M.toFun w) hcyc
  have hk_val : RI.iota.toFun (k.toFun (D.d2M.toFun w)) =
      RI.R.neg (RI.iota.toFun (f (D.d2M.toFun w))) := by
    show RI.iota.toFun (intGroup.neg (f (D.cycleRetract.toFun (D.d2M.toFun w)))) = _
    rw [hret, hom_map_neg]
  rw [hk_val, hom_map_sub, ← hdiff (D.d2M.toFun w) hcyc, ab_neg_sub,
      liftT1_coboundary RI D w, hcob w, ab_sub_cancel_left]

end CheegerSimons

/-! ## Part 5: Non-Degenerate Concrete Sphere-Bundle Witness -/

private def intProdGroup : AbGroup where
  Carrier := Int × Int
  zero := (0, 0)
  add p q := (Int.add p.1 q.1, Int.add p.2 q.2)
  neg p := (Int.neg p.1, Int.neg p.2)
  add_assoc p q r := Prod.ext (Int.add_assoc p.1 q.1 r.1) (Int.add_assoc p.2 q.2 r.2)
  add_comm p q := Prod.ext (Int.add_comm p.1 q.1) (Int.add_comm p.2 q.2)
  zero_add p := Prod.ext (Int.zero_add p.1) (Int.zero_add p.2)
  add_left_neg p := Prod.ext (Int.add_left_neg p.1) (Int.add_left_neg p.2)

private def witnessRI : RealWithInt where
  R := intGroup
  iota :=
    { toFun := fun m => Int.add m m
      map_add := fun m n => by
        have h : ∀ a b : Int, Int.add (Int.add a b) (Int.add a b) =
            Int.add (Int.add a a) (Int.add b b) := by
          intro a b; change (a + b) + (a + b) = (a + a) + (b + b); omega
        exact h m n }
  iota_inj := fun m n h => by
    have h' : m + m = n + n := h
    omega

private def witnessBundle : SphereBundleData witnessRI where
  C2nM := intGroup
  C2n1M := intGroup
  C2n2M := intGroup
  d2M := { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
  d1M := { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
  dM_sq := fun _ => rfl
  C2nS := intGroup
  C2n1S := intProdGroup
  C2n2S := intGroup
  d2S := { toFun := fun m => ((0 : Int), m), map_add := fun _ _ => rfl }
  d1S := { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
  dS_sq := fun _ => rfl
  pi2 := { toFun := fun m => m, map_add := fun _ _ => rfl }
  pi1 := { toFun := fun p => p.1, map_add := fun _ _ => rfl }
  pi0 := { toFun := fun m => m, map_add := fun _ _ => rfl }
  pi_comm2 := fun _ => rfl
  pi_comm1 := fun _ => rfl
  Q :=
    { toFun := fun p => Int.add p.1 (Int.add p.2 p.2)
      map_add := fun p q => by
        cases p with | mk a1 b1 =>
        cases q with | mk a2 b2 =>
        have h : ∀ x1 y1 x2 y2 : Int,
            Int.add (Int.add x1 x2) (Int.add (Int.add y1 y2) (Int.add y1 y2)) =
            Int.add (Int.add x1 (Int.add y1 y1)) (Int.add x2 (Int.add y2 y2)) := by
          intro x1 y1 x2 y2; change (x1 + x2) + ((y1 + y2) + (y1 + y2)) = (x1 + (y1 + y1)) + (x2 + (y2 + y2)); omega
        exact h a1 b1 a2 b2 }
  P :=
    { toFun := fun m => Int.add m m
      map_add := fun m n => by
        have h : ∀ a b : Int, Int.add (Int.add a b) (Int.add a b) =
            Int.add (Int.add a a) (Int.add b b) := by
          intro a b; change (a + b) + (a + b) = (a + a) + (b + b); omega
        exact h m n }
  dQ_eq_piP := fun m => by
    show Int.add 0 (Int.add m m) = Int.add m m
    exact Int.zero_add _
  u :=
    { toFun := fun p => Int.add p.1 p.2
      map_add := fun p q => by
        cases p with | mk a1 b1 =>
        cases q with | mk a2 b2 =>
        have h : ∀ x1 y1 x2 y2 : Int,
            Int.add (Int.add x1 x2) (Int.add y1 y2) =
            Int.add (Int.add x1 y1) (Int.add x2 y2) := by
          intro x1 y1 x2 y2; change (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2); omega
        exact h a1 b1 a2 b2 }
  e := { toFun := fun m => m, map_add := fun _ _ => rfl }
  du_eq_pie := fun m => by
    show Int.add 0 m = m
    exact Int.zero_add m
  fiber_norm := fun v _ hv => by
    cases v with | mk a b =>
    have ha : a = 0 := hv
    subst ha
    show (0 : Int) + (b + b) = (0 + b) + (0 + b)
    omega
  s1 := { toFun := fun a => (a, (0 : Int)), map_add := fun _ _ => rfl }
  pi1_s1 := fun _ => rfl
  s1_cycle := fun _ _ => rfl
  pi2_surj := fun w => ⟨w, rfl⟩
  cycleRetract := { toFun := fun a => a, map_add := fun _ _ => rfl }
  retract_cycle := fun _ => rfl
  retract_id_on_cycle := fun _ _ => rfl

private theorem witness_nondegenerate :
    ∃ (RI : RealWithInt) (D : SphereBundleData RI) (w0 : D.C2nM.Carrier) (z0 : D.C2n1M.Carrier),
      D.e.toFun w0 ≠ intGroup.zero ∧
      D.d1M.toFun z0 = D.C2n2M.zero ∧
      ¬ ModInt RI ((liftT0 D).toFun z0) RI.R.zero := by
  refine ⟨witnessRI, witnessBundle, (1 : Int), (1 : Int), ?_, rfl, ?_⟩
  · intro h
    have h' : (1 : Int) = 0 := h
    omega
  · rintro ⟨k, hk⟩
    have hk' : (1 : Int) + (0 + 0) + -0 = k + k := hk
    omega

end OMA.P_mo_434953

theorem OMA.solution : type_of% @OMA.S_mo_434953.main := by
  constructor
  · intro RI D
    exact
      ⟨OMA.P_mo_434953.exists_decomp RI D,
       OMA.P_mo_434953.cs_well_defined RI D,
       ⟨OMA.P_mo_434953.liftT1_agrees RI D,
        OMA.P_mo_434953.liftT1_coboundary RI D⟩,
       ⟨OMA.P_mo_434953.liftT0_agrees RI D,
        OMA.P_mo_434953.liftT0_coboundary RI D,
        OMA.P_mo_434953.cocycleC0_cohomologous RI D⟩,
       OMA.P_mo_434953.delta2_eq_euler RI D⟩
  · exact OMA.P_mo_434953.witness_nondegenerate
