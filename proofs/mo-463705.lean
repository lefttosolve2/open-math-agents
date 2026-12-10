import OMAStatements.S_mo_463705

namespace OMA.P_mo_463705

open OMA.S_mo_463705

-- ============================================================================
-- Proof-private helpers
-- ============================================================================

private theorem finFreeAb0_eq_zero (x : (finFreeAb 0).Carrier) : x = (finFreeAb 0).zero :=
  funext fun j => Fin.elim0 j

private theorem abSub_zero (A : AbGroup) (y : A.Carrier) : abSub A y A.zero = y := by
  dsimp only [abSub]
  have h : A.neg A.zero = A.zero := by
    have h0 := A.add_left_neg A.zero
    rw [A.add_zero] at h0
    exact h0
  rw [h, A.add_zero]

private theorem abSub_self (A : AbGroup) (y : A.Carrier) : abSub A y y = A.zero := by
  dsimp only [abSub]
  rw [A.add_comm, A.add_left_neg]

private def idAbHom (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

private theorem fin1_eq (x y : (finFreeAb 1).Carrier)
    (h : x ⟨0, by omega⟩ = y ⟨0, by omega⟩) : x = y := by
  funext j
  have hj : j = ⟨0, by omega⟩ := by
    cases j with
    | mk v hv =>
      have : v = 0 := by omega
      subst this
      rfl
  rw [hj]
  exact h

private theorem fin2_eq (x y : (finFreeAb 2).Carrier)
    (h0 : x ⟨0, by omega⟩ = y ⟨0, by omega⟩)
    (h1 : x ⟨1, by omega⟩ = y ⟨1, by omega⟩) : x = y := by
  funext j
  cases j with
  | mk v hv =>
    match v with
    | 0 => exact h0
    | 1 => exact h1
    | _ + 2 => omega

-- ============================================================================
-- Part 1: Vanishing of higher homology for coequalizers of free spaces
-- ============================================================================

private theorem coequalizer_higher_homology_zero
    (v e : Nat) (s t : Fin e → Fin v) (X : ChainComplex)
    (phi : ChainMap (coequalizerComplex v e s t) X)
    (hphi : IsQuasiIso phi)
    (k : Nat) (y : (X.obj (k + 2)).Carrier)
    (hdy : (X.d (k + 1)).toFun y = (X.obj (k + 1)).zero) :
    ∃ u : (X.obj (k + 3)).Carrier, (X.d (k + 2)).toFun u = y := by
  obtain ⟨x, u, _, hu⟩ := (hphi.2.2 (k + 1)).2 y hdy
  have hx : x = ((coequalizerComplex v e s t).obj (k + 2)).zero :=
    finFreeAb0_eq_zero x
  rw [hx, (phi.f (k + 2)).map_zero, abSub_zero] at hu
  exact ⟨u, hu⟩

-- ============================================================================
-- Part 2a: S^1 lies in InPushoutClosure via suspension pushout of S^0 -> *
-- ============================================================================

private def s0ToPt : ChainMap (freeComplex 2) (freeComplex 1) where
  f := fun n =>
    match n with
    | 0 =>
      { toFun := fun x _ => x ⟨0, by omega⟩ + x ⟨1, by omega⟩
        map_add := fun x y => funext fun _ => by dsimp only [freeComplex, finFreeAb]; omega
        map_zero := funext fun _ => rfl
        map_neg := fun x => funext fun _ => by dsimp only [freeComplex, finFreeAb]; omega }
    | _ + 1 => zeroAbHom _ _
  comm := fun n x => by
    cases n with
    | zero => rfl
    | succ _ => rfl

private def phi1 : ChainMap (homotopyPushout s0ToPt s0ToPt) sphere1Complex where
  f := fun n =>
    match n with
    | 0 =>
      { toFun := fun p j => p.1 j + p.2 j
        map_add := fun p q => funext fun j => by
          dsimp only [homotopyPushout, freeComplex, sphere1Complex, abProd, finFreeAb]
          omega
        map_zero := funext fun _ => rfl
        map_neg := fun p => funext fun j => by
          dsimp only [homotopyPushout, freeComplex, sphere1Complex, abProd, finFreeAb]
          omega }
    | 1 =>
      { toFun := fun p _ => p.2 ⟨0, by omega⟩
        map_add := fun _ _ => rfl
        map_zero := rfl
        map_neg := fun _ => rfl }
    | _ + 2 => zeroAbHom _ _
  comm := fun n p => by
    cases n with
    | zero =>
      dsimp only [sphere1Complex, homotopyPushout, s0ToPt, freeComplex, zeroAbHom, abProd, abSub, finFreeAb]
      funext _
      omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ _ => rfl

private theorem phi1_isQuasiIso : IsQuasiIso phi1 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Degree 0 injectivity
    intro p ⟨_, hu⟩
    have hp : p.1 ⟨0, by omega⟩ + p.2 ⟨0, by omega⟩ = 0 := by
      have h0 := congrFun hu ⟨0, by omega⟩
      exact h0.symm
    refine ⟨((fun j => Fin.elim0 j, fun j => Fin.elim0 j),
              fun i => if i.val = 0 then p.1 ⟨0, by omega⟩ else 0), ?_⟩
    refine Prod.ext ?_ ?_
    · apply fin1_eq
      dsimp only [homotopyPushout, s0ToPt, freeComplex, zeroAbHom, abProd, finFreeAb]
      omega
    · apply fin1_eq
      dsimp only [homotopyPushout, s0ToPt, freeComplex, zeroAbHom, abProd, abSub, finFreeAb]
      omega
  · -- Degree 0 surjectivity
    intro y
    refine ⟨(y, (finFreeAb 1).zero), (sphere1Complex.obj 1).zero, ?_⟩
    apply fin1_eq
    dsimp only [sphere1Complex, phi1, zeroAbHom, abSub, finFreeAb]
    omega
  · -- Degrees n + 1
    intro n
    cases n with
    | zero =>
      refine ⟨?_, ?_⟩
      · -- Degree 1 injectivity
        intro x hdx ⟨_, hu⟩
        have h1 : x.2 ⟨0, by omega⟩ + x.2 ⟨1, by omega⟩ = 0 := by
          have hfst := congrFun (congrArg Prod.fst hdx) ⟨0, by omega⟩
          dsimp only [homotopyPushout, s0ToPt, freeComplex, zeroAbHom, abProd, finFreeAb] at hfst
          omega
        have h0 : x.2 ⟨0, by omega⟩ = 0 := by
          have h := congrFun hu ⟨0, by omega⟩
          exact h.symm
        refine ⟨((homotopyPushout s0ToPt s0ToPt).obj 2).zero, ?_⟩
        refine Prod.ext (Prod.ext (finFreeAb0_eq_zero x.1.1).symm (finFreeAb0_eq_zero x.1.2).symm) ?_
        apply fin2_eq
        · dsimp only [homotopyPushout, s0ToPt, freeComplex, zeroAbHom, abProd, finFreeAb]
          omega
        · dsimp only [homotopyPushout, s0ToPt, freeComplex, zeroAbHom, abProd, finFreeAb]
          omega
      · -- Degree 1 surjectivity
        intro y _
        refine ⟨((fun j => Fin.elim0 j, fun j => Fin.elim0 j),
                  fun i => if i.val = 0 then y ⟨0, by omega⟩ else -(y ⟨0, by omega⟩)),
                (sphere1Complex.obj 2).zero, ?_, ?_⟩
        · refine Prod.ext ?_ ?_
          · apply fin1_eq
            dsimp only [homotopyPushout, s0ToPt, freeComplex, zeroAbHom, abProd, finFreeAb]
            omega
          · apply fin1_eq
            dsimp only [homotopyPushout, s0ToPt, freeComplex, zeroAbHom, abProd, abSub, finFreeAb]
            omega
        · apply fin1_eq
          dsimp only [sphere1Complex, phi1, zeroAbHom, abSub, finFreeAb]
          omega
    | succ k =>
      refine ⟨?_, ?_⟩
      · -- Degree k + 2 injectivity
        intro x _ _
        refine ⟨((homotopyPushout s0ToPt s0ToPt).obj (k + 3)).zero, ?_⟩
        refine Prod.ext
          (Prod.ext (finFreeAb0_eq_zero _).symm (finFreeAb0_eq_zero _).symm)
          (finFreeAb0_eq_zero _).symm
      · -- Degree k + 2 surjectivity
        intro y _
        refine ⟨((homotopyPushout s0ToPt s0ToPt).obj (k + 2)).zero,
                (sphere1Complex.obj (k + 3)).zero, ?_, ?_⟩
        · exact ((homotopyPushout s0ToPt s0ToPt).d (k + 1)).map_zero
        · exact (finFreeAb0_eq_zero _).symm

private theorem sphere1_in_closure : InPushoutClosure sphere1Complex :=
  InPushoutClosure.qiso phi1
    (InPushoutClosure.pushout s0ToPt s0ToPt
      (InPushoutClosure.free 2)
      (InPushoutClosure.free 1)
      (InPushoutClosure.free 1))
    phi1_isQuasiIso

-- ============================================================================
-- Part 2b: S^2 lies in InPushoutClosure via suspension pushout of S^1 -> *
-- ============================================================================

private def s1ToPt : ChainMap sphere1Complex (freeComplex 1) where
  f := fun n =>
    match n with
    | 0 => idAbHom (finFreeAb 1)
    | _ + 1 => zeroAbHom _ _
  comm := fun n _ => by
    cases n with
    | zero => rfl
    | succ _ => rfl

private def phi2 : ChainMap (homotopyPushout s1ToPt s1ToPt) sphere2Complex where
  f := fun n =>
    match n with
    | 0 =>
      { toFun := fun p j => p.1 j + p.2 j
        map_add := fun p q => funext fun j => by
          dsimp only [homotopyPushout, freeComplex, sphere2Complex, abProd, finFreeAb]
          omega
        map_zero := funext fun _ => rfl
        map_neg := fun p => funext fun j => by
          dsimp only [homotopyPushout, freeComplex, sphere2Complex, abProd, finFreeAb]
          omega }
    | 1 => zeroAbHom _ _
    | 2 =>
      { toFun := fun p => p.2
        map_add := fun _ _ => rfl
        map_zero := rfl
        map_neg := fun _ => rfl }
    | _ + 3 => zeroAbHom _ _
  comm := fun n p => by
    cases n with
    | zero =>
      dsimp only [sphere2Complex, homotopyPushout, s1ToPt, idAbHom, freeComplex, zeroAbHom, abProd, abSub, finFreeAb]
      funext j
      omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ _ => rfl

private theorem phi2_isQuasiIso : IsQuasiIso phi2 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Degree 0 injectivity
    intro p ⟨_, hu⟩
    have hp : p.1 ⟨0, by omega⟩ + p.2 ⟨0, by omega⟩ = 0 := by
      have h0 := congrFun hu ⟨0, by omega⟩
      exact h0.symm
    refine ⟨((fun j => Fin.elim0 j, fun j => Fin.elim0 j), p.1), ?_⟩
    refine Prod.ext ?_ ?_
    · apply fin1_eq
      dsimp only [homotopyPushout, s1ToPt, idAbHom, freeComplex, zeroAbHom, abProd, finFreeAb]
      omega
    · apply fin1_eq
      dsimp only [homotopyPushout, s1ToPt, idAbHom, freeComplex, zeroAbHom, abProd, abSub, finFreeAb]
      omega
  · -- Degree 0 surjectivity
    intro y
    refine ⟨(y, (finFreeAb 1).zero), (sphere2Complex.obj 1).zero, ?_⟩
    apply fin1_eq
    dsimp only [sphere2Complex, phi2, zeroAbHom, abSub, finFreeAb]
    omega
  · -- Degrees n + 1
    intro n
    cases n with
    | zero =>
      refine ⟨?_, ?_⟩
      · -- Degree 1 injectivity
        intro x hdx _
        have hx2 : x.2 = (finFreeAb 1).zero := by
          apply fin1_eq
          have hfst := congrFun (congrArg Prod.fst hdx) ⟨0, by omega⟩
          dsimp only [homotopyPushout, s1ToPt, idAbHom, freeComplex, zeroAbHom, abProd, finFreeAb] at hfst
          dsimp only [finFreeAb]
          omega
        refine ⟨((homotopyPushout s1ToPt s1ToPt).obj 2).zero, ?_⟩
        refine Prod.ext
          (Prod.ext (finFreeAb0_eq_zero x.1.1).symm (finFreeAb0_eq_zero x.1.2).symm) ?_
        rw [hx2]
        rfl
      · -- Degree 1 surjectivity
        intro y _
        refine ⟨((homotopyPushout s1ToPt s1ToPt).obj 1).zero,
                (sphere2Complex.obj 2).zero, ?_, ?_⟩
        · exact ((homotopyPushout s1ToPt s1ToPt).d 0).map_zero
        · exact (finFreeAb0_eq_zero _).symm
    | succ k =>
      cases k with
      | zero =>
        refine ⟨?_, ?_⟩
        · -- Degree 2 injectivity
          intro x _ ⟨_, hu⟩
          refine ⟨((homotopyPushout s1ToPt s1ToPt).obj 3).zero, ?_⟩
          refine Prod.ext
            (Prod.ext (finFreeAb0_eq_zero x.1.1).symm (finFreeAb0_eq_zero x.1.2).symm) ?_
          apply fin1_eq
          have h0 := congrFun hu ⟨0, by omega⟩
          dsimp only [sphere2Complex, phi2, zeroAbHom, finFreeAb] at h0
          dsimp only [homotopyPushout, s1ToPt, sphere1Complex, zeroAbHom, abProd, finFreeAb]
          omega
        · -- Degree 2 surjectivity
          intro y _
          refine ⟨((fun j => Fin.elim0 j, fun j => Fin.elim0 j), y),
                  (sphere2Complex.obj 3).zero, ?_, ?_⟩
          · refine Prod.ext
              (Prod.ext (finFreeAb0_eq_zero _).symm (finFreeAb0_eq_zero _).symm) ?_
            apply fin1_eq
            dsimp only [homotopyPushout, s1ToPt, sphere1Complex, zeroAbHom, abProd, finFreeAb]
            rfl
          · apply fin1_eq
            dsimp only [sphere2Complex, phi2, zeroAbHom, abSub, finFreeAb]
            omega
      | succ m =>
        refine ⟨?_, ?_⟩
        · -- Degree m + 3 injectivity
          intro x _ _
          refine ⟨((homotopyPushout s1ToPt s1ToPt).obj (m + 4)).zero, ?_⟩
          refine Prod.ext
            (Prod.ext (finFreeAb0_eq_zero _).symm (finFreeAb0_eq_zero _).symm)
            (finFreeAb0_eq_zero _).symm
        · -- Degree m + 3 surjectivity
          intro y _
          refine ⟨((homotopyPushout s1ToPt s1ToPt).obj (m + 3)).zero,
                  (sphere2Complex.obj (m + 4)).zero, ?_, ?_⟩
          · exact ((homotopyPushout s1ToPt s1ToPt).d (m + 2)).map_zero
          · exact (finFreeAb0_eq_zero _).symm

private theorem sphere2_in_closure : InPushoutClosure sphere2Complex :=
  InPushoutClosure.qiso phi2
    (InPushoutClosure.pushout s1ToPt s1ToPt
      sphere1_in_closure
      (InPushoutClosure.free 1)
      (InPushoutClosure.free 1))
    phi2_isQuasiIso

-- ============================================================================
-- Part 2c: S^2 is NOT quasi-isomorphic to any coequalizer of free spaces
-- ============================================================================

private theorem sphere2_not_coequalizer_fwd
    (v e : Nat) (s t : Fin e → Fin v)
    (phi : ChainMap (coequalizerComplex v e s t) sphere2Complex) :
    ¬ IsQuasiIso phi := by
  intro hphi
  obtain ⟨u, hu⟩ := coequalizer_higher_homology_zero v e s t sphere2Complex phi hphi 0 (fun _ => 1) rfl
  have h0 := congrFun hu ⟨0, by omega⟩
  dsimp only [sphere2Complex, zeroAbHom, finFreeAb] at h0
  omega

private theorem sphere2_not_coequalizer_bwd
    (v e : Nat) (s t : Fin e → Fin v)
    (psi : ChainMap sphere2Complex (coequalizerComplex v e s t)) :
    ¬ IsQuasiIso psi := by
  intro hpsi
  have hu : ∃ u : ((coequalizerComplex v e s t).obj 3).Carrier,
      ((coequalizerComplex v e s t).d 2).toFun u = (psi.f 2).toFun (fun _ => 1) :=
    ⟨((coequalizerComplex v e s t).obj 3).zero, (finFreeAb0_eq_zero _).symm⟩
  obtain ⟨w, hw⟩ := (hpsi.2.2 1).1 (fun _ => 1) rfl hu
  have h0 := congrFun hw ⟨0, by omega⟩
  dsimp only [sphere2Complex, zeroAbHom, finFreeAb] at h0
  omega

-- ============================================================================
-- Part 3: Positive witness — S^1 IS a coequalizer of free spaces (Fin 1 ==> Fin 1)
-- ============================================================================

private theorem coeq_id_d0_zero (c : (finFreeAb 1).Carrier) :
    ((coequalizerComplex 1 1 (fun j => j) (fun j => j)).d 0).toFun c = (finFreeAb 1).zero := by
  apply fin1_eq
  dsimp only [coequalizerComplex, intFinSum, finFreeAb]
  omega

private def phiCoEqS1 : ChainMap (coequalizerComplex 1 1 (fun j => j) (fun j => j)) sphere1Complex where
  f := fun n =>
    match n with
    | 0 => idAbHom (finFreeAb 1)
    | 1 => idAbHom (finFreeAb 1)
    | _ + 2 => zeroAbHom _ _
  comm := fun n x => by
    cases n with
    | zero =>
      dsimp only [sphere1Complex, zeroAbHom, idAbHom]
      exact (coeq_id_d0_zero x).symm
    | succ k =>
      cases k with
      | zero => rfl
      | succ _ => rfl

private theorem phiCoEqS1_isQuasiIso : IsQuasiIso phiCoEqS1 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Degree 0 injectivity
    intro x ⟨_, hu⟩
    refine ⟨(finFreeAb 1).zero, ?_⟩
    rw [coeq_id_d0_zero]
    exact hu
  · -- Degree 0 surjectivity
    intro y
    refine ⟨y, (sphere1Complex.obj 1).zero, ?_⟩
    dsimp only [sphere1Complex, phiCoEqS1, idAbHom, zeroAbHom]
    exact (abSub_self (finFreeAb 1) y).symm
  · -- Degrees n + 1
    intro n
    cases n with
    | zero =>
      refine ⟨?_, ?_⟩
      · -- Degree 1 injectivity
        intro x _ ⟨_, hu⟩
        exact ⟨(finFreeAb 0).zero, hu⟩
      · -- Degree 1 surjectivity
        intro y _
        refine ⟨y, (sphere1Complex.obj 2).zero, coeq_id_d0_zero y, ?_⟩
        dsimp only [sphere1Complex, phiCoEqS1, idAbHom, zeroAbHom]
        exact (abSub_self (finFreeAb 1) y).symm
    | succ k =>
      refine ⟨?_, ?_⟩
      · intro x _ _
        exact ⟨(finFreeAb 0).zero, (finFreeAb0_eq_zero x).symm⟩
      · intro y _
        exact ⟨(finFreeAb 0).zero, (finFreeAb 0).zero, rfl, (finFreeAb0_eq_zero _).symm⟩

end OMA.P_mo_463705

theorem OMA.solution : type_of% @OMA.S_mo_463705.main :=
  ⟨OMA.P_mo_463705.coequalizer_higher_homology_zero,
   ⟨OMA.P_mo_463705.sphere2_in_closure,
    OMA.P_mo_463705.sphere2_not_coequalizer_fwd,
    OMA.P_mo_463705.sphere2_not_coequalizer_bwd⟩,
   ⟨OMA.P_mo_463705.sphere1_in_closure,
    1, 1, (fun j => j), (fun j => j),
    OMA.P_mo_463705.phiCoEqS1,
    OMA.P_mo_463705.phiCoEqS1_isQuasiIso⟩⟩
