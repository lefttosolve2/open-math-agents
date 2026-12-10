import OMAStatements.S_mo_306990

open OMA.S_mo_306990

namespace OMA.P_mo_306990

/-! ## Basic Module and Sum Lemmas -/

private theorem linMap_ext {R : CommRingData} {M N : RMod R} {f g : RLinMap R M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk tf fa fs =>
    cases g with
    | mk tg ga gs =>
      have hf : tf = tg := funext h
      subst hf
      rfl

private theorem mod_add_left_cancel {R : CommRingData} (M : RMod R) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  calc
    y = M.add M.zero y := (M.zero_add y).symm
    _ = M.add (M.add (M.neg x) x) y := by rw [M.add_left_neg]
    _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
    _ = M.add (M.neg x) (M.add x z) := by rw [h]
    _ = M.add (M.add (M.neg x) x) z := (M.add_assoc _ _ _).symm
    _ = M.add M.zero z := by rw [M.add_left_neg]
    _ = z := M.zero_add z

private theorem linMap_map_zero {R : CommRingData} {M N : RMod R} (f : RLinMap R M N) :
    f.toFun M.zero = N.zero := by
  apply mod_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.add_zero, N.add_zero]

private theorem linMap_map_modSum {R : CommRingData} {M N : RMod R} (f : RLinMap R M N) :
    ∀ (l : List M.Carrier), f.toFun (modSum M l) = modSum N (l.map f.toFun)
  | [] => linMap_map_zero f
  | x :: xs => by
    dsimp only [modSum, List.map]
    rw [f.map_add, linMap_map_modSum f xs]

private theorem modSum_map_add {R : CommRingData} (M : RMod R) {α : Type}
    (g h : α -> M.Carrier) :
    ∀ (l : List α),
      modSum M (l.map fun a => M.add (g a) (h a)) =
        M.add (modSum M (l.map g)) (modSum M (l.map h))
  | [] => (M.add_zero M.zero).symm
  | a :: as => by
    dsimp only [List.map, modSum]
    rw [modSum_map_add M g h as]
    calc
      M.add (M.add (g a) (h a)) (M.add (modSum M (as.map g)) (modSum M (as.map h)))
          = M.add (g a) (M.add (h a) (M.add (modSum M (as.map g)) (modSum M (as.map h)))) :=
              M.add_assoc _ _ _
      _ = M.add (g a) (M.add (M.add (h a) (modSum M (as.map g))) (modSum M (as.map h))) := by
              rw [← M.add_assoc (h a)]
      _ = M.add (g a) (M.add (M.add (modSum M (as.map g)) (h a)) (modSum M (as.map h))) := by
              rw [M.add_comm (h a)]
      _ = M.add (g a) (M.add (modSum M (as.map g)) (M.add (h a) (modSum M (as.map h)))) := by
              rw [M.add_assoc]
      _ = M.add (M.add (g a) (modSum M (as.map g))) (M.add (h a) (modSum M (as.map h))) :=
              (M.add_assoc _ _ _).symm

private theorem mod_smul_zero {R : CommRingData} (M : RMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.add_zero, M.add_zero]

private theorem modSum_map_smul {R : CommRingData} (M : RMod R) {α : Type}
    (r : R.Carrier) (g : α -> M.Carrier) :
    ∀ (l : List α),
      modSum M (l.map fun a => M.smul r (g a)) = M.smul r (modSum M (l.map g))
  | [] => (mod_smul_zero M r).symm
  | a :: as => by
    dsimp only [List.map, modSum]
    rw [modSum_map_smul M r g as, M.smul_add]

private theorem map_comp_list {α β γ : Type} (g : β -> γ) (f : α -> β) :
    ∀ (l : List α), (l.map f).map g = l.map (fun a => g (f a))
  | [] => rfl
  | _ :: as => congrArg (List.cons _) (map_comp_list g f as)

private theorem linMap_apply_modSum_map {R : CommRingData} {M N : RMod R} {α : Type}
    (f : RLinMap R M N) (g : α -> M.Carrier) (l : List α) :
    f.toFun (modSum M (l.map g)) = modSum N (l.map fun a => f.toFun (g a)) := by
  rw [linMap_map_modSum, map_comp_list]

private def mulLeftLin {R : CommRingData} (A : CommRAlg R) (x : A.mod.Carrier) :
    RLinMap R A.mod A.mod where
  toFun := fun y => A.mul x y
  map_add := fun y z => A.left_distrib x y z
  map_smul := fun r y => A.mul_smul_comm r x y

private def compLin {R : CommRingData} {M N P : RMod R}
    (g : RLinMap R N P) (f : RLinMap R M N) : RLinMap R M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

/-! ## Part 1: Self-Duality, Frobenius Relation, Cocommutativity, and Coassociativity -/

private def dualEvalInv {R : CommRingData} (A : CommFrobAlg R)
    (phi : RLinMap R A.alg.mod (ringMod R)) : A.alg.mod.Carrier :=
  modSum A.alg.mod (A.casimir.map fun p => A.alg.mod.smul (phi.toFun p.1) p.2)

private theorem dualEval_left_inv {R : CommRingData} (A : CommFrobAlg R)
    (u : A.alg.mod.Carrier) : dualEvalInv A (dualEvalFun A u) = u := by
  dsimp only [dualEvalInv, dualEvalFun]
  have hmap : (A.casimir.map fun p => A.alg.mod.smul (A.eps.toFun (A.alg.mul p.1 u)) p.2) =
      (A.casimir.map fun p => A.alg.mod.smul (A.eps.toFun (A.alg.mul u p.1)) p.2) := by
    congr 1
    funext p
    rw [A.alg.mul_comm p.1 u]
  rw [hmap]
  exact A.snake_left u

private theorem dualEval_right_inv {R : CommRingData} (A : CommFrobAlg R)
    (phi : RLinMap R A.alg.mod (ringMod R)) : dualEvalFun A (dualEvalInv A phi) = phi := by
  apply linMap_ext
  intro x
  dsimp only [dualEvalFun, dualEvalInv]
  let f : RLinMap R A.alg.mod (ringMod R) := compLin A.eps (mulLeftLin A.alg x)
  have h1 : A.eps.toFun (A.alg.mul x (modSum A.alg.mod
      (A.casimir.map fun p => A.alg.mod.smul (phi.toFun p.1) p.2))) =
      modSum (ringMod R) (A.casimir.map fun p =>
        R.mul (phi.toFun p.1) (A.eps.toFun (A.alg.mul x p.2))) := by
    change f.toFun (modSum A.alg.mod
      (A.casimir.map fun p => A.alg.mod.smul (phi.toFun p.1) p.2)) = _
    rw [linMap_apply_modSum_map]
    congr 1
    congr 1
    funext p
    dsimp only [f, compLin, mulLeftLin]
    rw [A.alg.mul_smul_comm, A.eps.map_smul]
  have h2 : modSum (ringMod R) (A.casimir.map fun p =>
      R.mul (phi.toFun p.1) (A.eps.toFun (A.alg.mul x p.2))) =
      phi.toFun (modSum A.alg.mod (A.casimir.map fun p =>
        A.alg.mod.smul (A.eps.toFun (A.alg.mul p.2 x)) p.1)) := by
    rw [linMap_apply_modSum_map]
    congr 1
    congr 1
    funext p
    rw [phi.map_smul, A.alg.mul_comm p.2 x]
    exact R.mul_comm _ _
  rw [h1, h2, A.snake_right x]

private def dualEvalEquiv {R : CommRingData} (A : CommFrobAlg R) :
    A.alg.mod.Carrier ≃ RLinMap R A.alg.mod (ringMod R) where
  toFun := dualEvalFun A
  invFun := dualEvalInv A
  left_inv := dualEval_left_inv A
  right_inv := dualEval_right_inv A

private theorem phi_eq_eps_mul {R : CommRingData} (A : CommFrobAlg R)
    (phi : RLinMap R A.alg.mod (ringMod R)) (x : A.alg.mod.Carrier) :
    phi.toFun x = A.eps.toFun (A.alg.mul x (dualEvalInv A phi)) := by
  have h := congrArg (fun g => g.toFun x) (dualEval_right_inv A phi)
  exact h.symm

private theorem comulEval_eq_eps {R : CommRingData} (A : CommFrobAlg R)
    (phi psi : RLinMap R A.alg.mod (ringMod R)) (x : A.alg.mod.Carrier) :
    comulEval A phi psi x =
      A.eps.toFun (A.alg.mul x (A.alg.mul (dualEvalInv A phi) (dualEvalInv A psi))) := by
  let u := dualEvalInv A phi
  let v := dualEvalInv A psi
  dsimp only [comulEval, ringSum]
  have h1 : (A.casimir.map fun p => R.mul (phi.toFun (A.alg.mul x p.1)) (psi.toFun p.2)) =
      (A.casimir.map fun p => psi.toFun (A.alg.mod.smul (A.eps.toFun (A.alg.mul (A.alg.mul x u) p.1)) p.2)) := by
    congr 1
    funext p
    rw [psi.map_smul, phi_eq_eps_mul A phi (A.alg.mul x p.1)]
    have hmul : A.alg.mul (A.alg.mul x p.1) u = A.alg.mul (A.alg.mul x u) p.1 := by
      rw [A.alg.mul_assoc, A.alg.mul_comm p.1 u, ← A.alg.mul_assoc]
    rw [hmul]
  rw [h1, ← linMap_apply_modSum_map, A.snake_left (A.alg.mul x u), phi_eq_eps_mul A psi,
      A.alg.mul_assoc]

private theorem frob_comul_laws {R : CommRingData} (A : CommFrobAlg R)
    (phi psi : RLinMap R A.alg.mod (ringMod R)) (x : A.alg.mod.Carrier) :
    comulEval A phi psi x =
      ringSum R (A.casimir.map fun p => R.mul (phi.toFun p.1) (psi.toFun (A.alg.mul x p.2))) ∧
    comulEval A phi psi x = comulEval A psi phi x := by
  let u := dualEvalInv A phi
  let v := dualEvalInv A psi
  constructor
  · rw [comulEval_eq_eps]
    dsimp only [ringSum]
    let psiX : RLinMap R A.alg.mod (ringMod R) := compLin psi (mulLeftLin A.alg x)
    have h1 : (A.casimir.map fun p => R.mul (phi.toFun p.1) (psi.toFun (A.alg.mul x p.2))) =
        (A.casimir.map fun p =>
          psiX.toFun (A.alg.mod.smul (A.eps.toFun (A.alg.mul u p.1)) p.2)) := by
      congr 1
      funext p
      rw [psiX.map_smul, phi_eq_eps_mul A phi p.1, A.alg.mul_comm p.1 u]
      rfl
    rw [h1, ← linMap_apply_modSum_map, A.snake_left u]
    dsimp only [psiX, compLin, mulLeftLin]
    rw [phi_eq_eps_mul A psi (A.alg.mul x u), A.alg.mul_assoc]
  · rw [comulEval_eq_eps, comulEval_eq_eps, A.alg.mul_comm (dualEvalInv A phi) (dualEvalInv A psi)]

private theorem frob_coassoc {R : CommRingData} (A : CommFrobAlg R)
    (phi psi chi : RLinMap R A.alg.mod (ringMod R)) (x : A.alg.mod.Carrier) :
    ringSum R (A.casimir.map fun p =>
      R.mul (comulEval A phi psi (A.alg.mul x p.1)) (chi.toFun p.2)) =
    ringSum R (A.casimir.map fun p =>
      R.mul (phi.toFun (A.alg.mul x p.1)) (comulEval A psi chi p.2)) := by
  let u := dualEvalInv A phi
  let v := dualEvalInv A psi
  let w := dualEvalInv A chi
  let uv : RLinMap R A.alg.mod (ringMod R) := dualEvalFun A (A.alg.mul u v)
  let vw : RLinMap R A.alg.mod (ringMod R) := dualEvalFun A (A.alg.mul v w)
  have hlhs : ringSum R (A.casimir.map fun p =>
      R.mul (comulEval A phi psi (A.alg.mul x p.1)) (chi.toFun p.2)) =
      comulEval A uv chi x := by
    dsimp only [comulEval, ringSum, uv, dualEvalFun]
    congr 1
    congr 1
    funext p
    exact congrArg (fun t => R.mul t (chi.toFun p.2)) (comulEval_eq_eps A phi psi (A.alg.mul x p.1))
  have hrhs : ringSum R (A.casimir.map fun p =>
      R.mul (phi.toFun (A.alg.mul x p.1)) (comulEval A psi chi p.2)) =
      comulEval A phi vw x := by
    dsimp only [comulEval, ringSum, vw, dualEvalFun]
    congr 1
    congr 1
    funext p
    exact congrArg (fun t => R.mul (phi.toFun (A.alg.mul x p.1)) t) (comulEval_eq_eps A psi chi p.2)
  rw [hlhs, hrhs, comulEval_eq_eps, comulEval_eq_eps]
  have huv : dualEvalInv A uv = A.alg.mul u v := dualEval_left_inv A (A.alg.mul u v)
  have hvw : dualEvalInv A vw = A.alg.mul v w := dualEval_left_inv A (A.alg.mul v w)
  rw [huv, hvw, A.alg.mul_assoc u v w]

/-! ## Part 2: Existence, Uniqueness, and Canonical Equivalence for 2d Foam Unzip -/

private def canonicalUnzipLin {R : CommRingData} (A B : CommFrobAlg R)
    (zip : RAlgHom R A.alg B.alg) : RLinMap R B.alg.mod A.alg.mod where
  toFun := canonicalUnzipFun A B zip
  map_add := fun b1 b2 => by
    dsimp only [canonicalUnzipFun, frobPair]
    rw [← modSum_map_add]
    congr 1
    congr 1
    funext p
    rw [B.alg.left_distrib, B.eps.map_add, A.alg.mod.add_smul]
  map_smul := fun r b => by
    dsimp only [canonicalUnzipFun, frobPair]
    rw [← modSum_map_smul]
    congr 1
    congr 1
    funext p
    rw [B.alg.mul_smul_comm, B.eps.map_smul, A.alg.mod.mul_smul]

private theorem canonicalUnzip_adjoint {R : CommRingData} (A B : CommFrobAlg R)
    (zip : RAlgHom R A.alg B.alg) (a : A.alg.mod.Carrier) (b : B.alg.mod.Carrier) :
    frobPair B (zip.lin.toFun a) b = frobPair A a (canonicalUnzipFun A B zip b) := by
  dsimp only [frobPair, canonicalUnzipFun]
  let f : RLinMap R A.alg.mod (ringMod R) := compLin A.eps (mulLeftLin A.alg a)
  have h1 : A.eps.toFun (A.alg.mul a (modSum A.alg.mod
      (A.casimir.map fun p => A.alg.mod.smul (B.eps.toFun (B.alg.mul (zip.lin.toFun p.1) b)) p.2))) =
      modSum (ringMod R) (A.casimir.map fun p =>
        R.mul (B.eps.toFun (B.alg.mul (zip.lin.toFun p.1) b)) (A.eps.toFun (A.alg.mul a p.2))) := by
    change f.toFun (modSum A.alg.mod
      (A.casimir.map fun p => A.alg.mod.smul (B.eps.toFun (B.alg.mul (zip.lin.toFun p.1) b)) p.2)) = _
    rw [linMap_apply_modSum_map]
    congr 1
    congr 1
    funext p
    dsimp only [f, compLin, mulLeftLin]
    rw [A.alg.mul_smul_comm, A.eps.map_smul]
  let g : RLinMap R A.alg.mod (ringMod R) :=
    compLin (compLin B.eps (mulLeftLin B.alg b)) zip.lin
  have h2 : modSum (ringMod R) (A.casimir.map fun p =>
      R.mul (B.eps.toFun (B.alg.mul (zip.lin.toFun p.1) b)) (A.eps.toFun (A.alg.mul a p.2))) =
      g.toFun (modSum A.alg.mod (A.casimir.map fun p =>
        A.alg.mod.smul (A.eps.toFun (A.alg.mul p.2 a)) p.1)) := by
    rw [linMap_apply_modSum_map]
    congr 1
    congr 1
    funext p
    rw [g.map_smul]
    dsimp only [g, compLin, mulLeftLin]
    rw [A.alg.mul_comm p.2 a, B.alg.mul_comm b (zip.lin.toFun p.1)]
    exact R.mul_comm _ _
  rw [h1, h2, A.snake_right a]
  dsimp only [g, compLin, mulLeftLin]
  rw [B.alg.mul_comm b (zip.lin.toFun a)]

private theorem unzip_unique {R : CommRingData} (A B : CommFrobAlg R)
    (zip : RAlgHom R A.alg B.alg) (u1 u2 : RLinMap R B.alg.mod A.alg.mod)
    (h1 : ∀ a b, frobPair B (zip.lin.toFun a) b = frobPair A a (u1.toFun b))
    (h2 : ∀ a b, frobPair B (zip.lin.toFun a) b = frobPair A a (u2.toFun b)) :
    u1 = u2 := by
  apply linMap_ext
  intro b
  apply (dualEvalEquiv A).injective
  apply linMap_ext
  intro a
  dsimp only [dualEvalEquiv, dualEvalFun]
  exact (h1 a b).symm.trans (h2 a b)

private def foamEquiv {R : CommRingData} : FoamFrobAlgebra R ≃ FrobAlgHomData R where
  toFun := fun F => ⟨F.facet, F.seam, F.zip⟩
  invFun := fun D =>
    ⟨D.facet, D.seam, D.zip, canonicalUnzipLin D.facet D.seam D.zip,
      canonicalUnzip_adjoint D.facet D.seam D.zip⟩
  left_inv := fun F => by
    cases F with
    | mk facet seam zip unzip adj =>
      dsimp only
      have hu : canonicalUnzipLin facet seam zip = unzip :=
        unzip_unique facet seam zip (canonicalUnzipLin facet seam zip) unzip
          (canonicalUnzip_adjoint facet seam zip) adj
      subst hu
      rfl
  right_inv := fun D => by
    cases D
    rfl

/-! ## Part 3: Automatic 2d Foam Laws -/

private theorem foam_reciprocity {R : CommRingData} (F : FoamFrobAlgebra R)
    (a : F.facet.alg.mod.Carrier) (b : F.seam.alg.mod.Carrier) :
    F.unzip.toFun (F.seam.alg.mul (F.zip.lin.toFun a) b) =
      F.facet.alg.mul a (F.unzip.toFun b) := by
  apply (dualEvalEquiv F.facet).injective
  apply linMap_ext
  intro x
  dsimp only [dualEvalEquiv, dualEvalFun]
  change frobPair F.facet x (F.unzip.toFun (F.seam.alg.mul (F.zip.lin.toFun a) b)) =
    frobPair F.facet x (F.facet.alg.mul a (F.unzip.toFun b))
  rw [← F.adjoint x (F.seam.alg.mul (F.zip.lin.toFun a) b)]
  dsimp only [frobPair]
  rw [← F.seam.alg.mul_assoc, ← F.zip.map_mul, ← F.facet.alg.mul_assoc]
  exact F.adjoint (F.facet.alg.mul x a) b

private theorem foam_blister {R : CommRingData} (F : FoamFrobAlgebra R)
    (a : F.facet.alg.mod.Carrier) :
    F.unzip.toFun (F.zip.lin.toFun a) = F.facet.alg.mul a (blisterElem F) := by
  have h := foam_reciprocity F a F.seam.alg.one
  rw [F.seam.alg.mul_one] at h
  exact h

private theorem foam_trivSeam_laws {R : CommRingData} (F : FoamFrobAlgebra R)
    (a1 a2 a3 : F.facet.alg.mod.Carrier) :
    trivSeam F a1 a2 a3 = trivSeam F a2 a1 a3 ∧
    trivSeam F a1 a2 a3 = trivSeam F a1 a3 a2 ∧
    F.unzip.toFun (trivSeam F a1 a2 a3) =
      F.facet.alg.mul (F.facet.alg.mul (F.facet.alg.mul a1 a2) a3) (blisterElem F) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [trivSeam]
    rw [F.seam.alg.mul_comm (F.zip.lin.toFun a1) (F.zip.lin.toFun a2)]
  · dsimp only [trivSeam]
    rw [F.seam.alg.mul_assoc, F.seam.alg.mul_comm (F.zip.lin.toFun a2) (F.zip.lin.toFun a3),
        ← F.seam.alg.mul_assoc]
  · dsimp only [trivSeam]
    rw [← F.zip.map_mul, ← F.zip.map_mul, foam_blister]

/-! ## Part 5: Khovanov Algebra `Z[X]/(X^2)` Positive and Negative Witnesses -/

private def khovanovEps : RLinMap intRing khovanovMod (ringMod intRing) where
  toFun := fun p => p.2
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def khovanovFrob : CommFrobAlg intRing where
  alg := khovanovAlg
  eps := khovanovEps
  casimir := [((1, 0), (0, 1)), ((0, 1), (1, 0))]
  snake_left := fun ⟨a, b⟩ => by
    dsimp only [modSum, List.map, khovanovEps, khovanovAlg, khovanovMod]
    apply Prod.ext <;> omega
  snake_right := fun ⟨a, b⟩ => by
    dsimp only [modSum, List.map, khovanovEps, khovanovAlg, khovanovMod]
    apply Prod.ext <;> omega

private abbrev khovanovProdMod : RMod intRing where
  Carrier := (Int × Int) × (Int × Int)
  zero := ((0, 0), (0, 0))
  add := fun p q => (khovanovMod.add p.1 q.1, khovanovMod.add p.2 q.2)
  neg := fun p => (khovanovMod.neg p.1, khovanovMod.neg p.2)
  smul := fun r p => (khovanovMod.smul r p.1, khovanovMod.smul r p.2)
  add_assoc := fun _ _ _ => Prod.ext (khovanovMod.add_assoc _ _ _) (khovanovMod.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (khovanovMod.zero_add _) (khovanovMod.zero_add _)
  add_zero := fun _ => Prod.ext (khovanovMod.add_zero _) (khovanovMod.add_zero _)
  add_comm := fun _ _ => Prod.ext (khovanovMod.add_comm _ _) (khovanovMod.add_comm _ _)
  add_left_neg := fun _ => Prod.ext (khovanovMod.add_left_neg _) (khovanovMod.add_left_neg _)
  one_smul := fun _ => Prod.ext (khovanovMod.one_smul _) (khovanovMod.one_smul _)
  mul_smul := fun _ _ _ => Prod.ext (khovanovMod.mul_smul _ _ _) (khovanovMod.mul_smul _ _ _)
  smul_add := fun _ _ _ => Prod.ext (khovanovMod.smul_add _ _ _) (khovanovMod.smul_add _ _ _)
  add_smul := fun _ _ _ => Prod.ext (khovanovMod.add_smul _ _ _) (khovanovMod.add_smul _ _ _)

private abbrev khovanovProdAlg : CommRAlg intRing where
  mod := khovanovProdMod
  one := ((1, 0), (1, 0))
  mul := fun p q => (khovanovAlg.mul p.1 q.1, khovanovAlg.mul p.2 q.2)
  mul_assoc := fun _ _ _ => Prod.ext (khovanovAlg.mul_assoc _ _ _) (khovanovAlg.mul_assoc _ _ _)
  one_mul := fun _ => Prod.ext (khovanovAlg.one_mul _) (khovanovAlg.one_mul _)
  mul_one := fun _ => Prod.ext (khovanovAlg.mul_one _) (khovanovAlg.mul_one _)
  mul_comm := fun _ _ => Prod.ext (khovanovAlg.mul_comm _ _) (khovanovAlg.mul_comm _ _)
  left_distrib := fun _ _ _ => Prod.ext (khovanovAlg.left_distrib _ _ _) (khovanovAlg.left_distrib _ _ _)
  right_distrib := fun _ _ _ => Prod.ext (khovanovAlg.right_distrib _ _ _) (khovanovAlg.right_distrib _ _ _)
  smul_mul_assoc := fun _ _ _ => Prod.ext (khovanovAlg.smul_mul_assoc _ _ _) (khovanovAlg.smul_mul_assoc _ _ _)
  mul_smul_comm := fun _ _ _ => Prod.ext (khovanovAlg.mul_smul_comm _ _ _) (khovanovAlg.mul_smul_comm _ _ _)

private def khovanovProdEps : RLinMap intRing khovanovProdMod (ringMod intRing) where
  toFun := fun p => p.1.2 + p.2.2
  map_add := fun x y => by
    change (x.1.2 + y.1.2) + (x.2.2 + y.2.2) = (x.1.2 + x.2.2) + (y.1.2 + y.2.2)
    omega
  map_smul := fun r x => by
    dsimp only [khovanovProdMod, khovanovMod, ringMod, intRing]
    exact (Int.mul_add r x.1.2 x.2.2).symm

private def khovanovProdFrob : CommFrobAlg intRing where
  alg := khovanovProdAlg
  eps := khovanovProdEps
  casimir :=
    [(((1, 0), (0, 0)), ((0, 1), (0, 0))),
     (((0, 1), (0, 0)), ((1, 0), (0, 0))),
     (((0, 0), (1, 0)), ((0, 0), (0, 1))),
     (((0, 0), (0, 1)), ((0, 0), (1, 0)))]
  snake_left := fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => by
    dsimp only [modSum, List.map, khovanovProdEps, khovanovProdAlg, khovanovProdMod,
      khovanovAlg, khovanovMod]
    apply Prod.ext <;> apply Prod.ext <;> dsimp only <;> omega
  snake_right := fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => by
    dsimp only [modSum, List.map, khovanovProdEps, khovanovProdAlg, khovanovProdMod,
      khovanovAlg, khovanovMod]
    apply Prod.ext <;> apply Prod.ext <;> dsimp only <;> omega

private def khovanovSeamFoam : FoamFrobAlgebra intRing where
  facet := khovanovFrob
  seam := khovanovProdFrob
  zip :=
    { lin :=
        { toFun := fun a => (a, a)
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      map_one := rfl
      map_mul := fun _ _ => rfl }
  unzip :=
    { toFun := fun p => khovanovMod.add p.1 p.2
      map_add := fun x y => by
        change ((x.1.1 + y.1.1) + (x.2.1 + y.2.1), (x.1.2 + y.1.2) + (x.2.2 + y.2.2)) =
          ((x.1.1 + x.2.1) + (y.1.1 + y.2.1), (x.1.2 + x.2.2) + (y.1.2 + y.2.2))
        apply Prod.ext <;> omega
      map_smul := fun r x => by
        dsimp only [khovanovProdMod, khovanovMod]
        apply Prod.ext <;> exact (Int.mul_add _ _ _).symm }
  adjoint := fun ⟨a1, a2⟩ ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩ => by
    dsimp only [frobPair, khovanovProdFrob, khovanovFrob, khovanovProdEps, khovanovEps,
      khovanovProdAlg, khovanovAlg, khovanovMod]
    rw [Int.mul_add, Int.mul_add]
    omega

private theorem modSum_khovanov_zero :
    ∀ (l : List ((Int × Int) × (Int × Int))),
      modSum khovanovMod
        (l.map fun p => khovanovMod.smul (augTrace (khovanovAlg.mul (0, 1) p.1)) p.2) = (0, 0)
  | [] => rfl
  | p :: ps => by
    dsimp only [List.map, modSum]
    rw [modSum_khovanov_zero ps]
    dsimp only [augTrace, khovanovAlg, khovanovMod]
    apply Prod.ext <;> omega

private theorem augTrace_no_frob :
    IsEmpty { A : CommFrobAlg intRing //
      ∃ hAlg : A.alg = khovanovAlg,
        ∀ x, A.eps.toFun (Eq.mpr (congrArg (fun X => X.mod.Carrier) hAlg) x) = augTrace x } := by
  refine ⟨fun ⟨A, hAlg, hEps⟩ => ?_⟩
  cases A with
  | mk alg eps casimir sl sr =>
    dsimp only at hAlg
    subst hAlg
    have hX := sl (0, 1)
    have hEq : (casimir.map fun p =>
        khovanovMod.smul (eps.toFun (khovanovAlg.mul (0, 1) p.1)) p.2) =
        (casimir.map fun p =>
        khovanovMod.smul (augTrace (khovanovAlg.mul (0, 1) p.1)) p.2) := by
      congr 1
      funext p
      have hp : eps.toFun (khovanovAlg.mul (0, 1) p.1) = augTrace (khovanovAlg.mul (0, 1) p.1) :=
        hEps (khovanovAlg.mul (0, 1) p.1)
      rw [hp]
    rw [hEq, modSum_khovanov_zero] at hX
    have h01 : (0 : Int) = 1 := congrArg Prod.snd hX
    omega

theorem main_proof : type_of% @OMA.S_mo_306990.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R A
    exact ⟨⟨dualEvalEquiv A, fun _ => rfl⟩, frob_comul_laws A, frob_coassoc A⟩
  · intro R A B zip
    exact ⟨canonicalUnzipLin A B zip, fun _ => rfl, canonicalUnzip_adjoint A B zip,
      fun u' hu' => unzip_unique A B zip u' (canonicalUnzipLin A B zip) hu'
        (canonicalUnzip_adjoint A B zip)⟩
  · intro R
    exact ⟨foamEquiv, fun _ => rfl⟩
  · intro R F
    exact ⟨foam_reciprocity F, foam_blister F, foam_trivSeam_laws F⟩
  · intro R A
    exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨⟨khovanovSeamFoam, rfl, rfl, rfl⟩, augTrace_no_frob⟩

end OMA.P_mo_306990

theorem OMA.solution : type_of% @OMA.S_mo_306990.main :=
  OMA.P_mo_306990.main_proof
