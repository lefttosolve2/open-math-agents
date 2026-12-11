import OMAStatements.S_mo_251909

namespace OMA.S_mo_251909

/-! ### 1. Basic `CRing` arithmetic lemmas -/

private theorem r_add_zero (R : CRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (R : CRing) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_left_comm (R : CRing) (a b c : R.Carrier) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

private theorem r_add_right_comm (R : CRing) (a b c : R.Carrier) :
    R.add (R.add a b) c = R.add (R.add a c) b := by
  rw [R.add_assoc, R.add_comm b c, ← R.add_assoc]

private theorem r_neg_unique (R : CRing) (a b : R.Carrier) (h : R.add a b = R.zero) :
    b = R.neg a :=
  calc
    b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [r_neg_add]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) R.zero := by rw [h]
    _ = R.neg a := r_add_zero R _

private theorem r_neg_zero (R : CRing) : R.neg R.zero = R.zero :=
  (r_neg_unique R R.zero R.zero (R.zero_add R.zero)).symm

private theorem r_neg_neg (R : CRing) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (r_neg_unique R (R.neg a) a (r_neg_add R a)).symm

private theorem r_neg_add_distrib (R : CRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  refine r_neg_unique R (R.add a b) (R.add (R.neg a) (R.neg b)) ?_
  rw [R.add_assoc, r_add_left_comm R b (R.neg a), R.add_neg, r_add_zero, R.add_neg]

private theorem r_right_distrib (R : CRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_zero (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  calc
    R.mul a R.zero = R.add (R.mul a R.zero) R.zero := (r_add_zero R _).symm
    _ = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by
        rw [R.add_neg]
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) :=
        (R.add_assoc _ _ _).symm
    _ = R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) := by rw [h]
    _ = R.zero := R.add_neg _

private theorem r_zero_mul (R : CRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (R : CRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) :=
  r_neg_unique R (R.mul a b) (R.mul a (R.neg b)) (by
    rw [← R.left_distrib, R.add_neg, r_mul_zero])

private theorem r_neg_mul (R : CRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_neg_mul_neg (R : CRing) (a b : R.Carrier) :
    R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

/-! ### 2. Part 1: Abelian group `(Chern4 R, chernOne, chernMul, chernInv)` and `chernDual` -/

private theorem chernMul_one_left (R : CRing) (a : Chern4 R) :
    chernMul (chernOne R) a = a := by
  cases a with
  | mk c1 c2 c3 c4 =>
    dsimp [chernMul, chernOne]
    congr 1
    · exact R.zero_add c1
    · rw [r_zero_mul, R.zero_add, R.zero_add]
    · rw [r_zero_mul, r_zero_mul, R.zero_add, R.zero_add, R.zero_add]
    · rw [r_zero_mul, r_zero_mul, r_zero_mul, R.zero_add, R.zero_add, R.zero_add, R.zero_add]

private theorem chernMul_comm (R : CRing) (a b : Chern4 R) :
    chernMul a b = chernMul b a := by
  cases a with
  | mk a1 a2 a3 a4 =>
    cases b with
    | mk b1 b2 b3 b4 =>
      dsimp [chernMul]
      congr 1
      · exact R.add_comm a1 b1
      · rw [R.mul_comm a1 b1, R.add_assoc, R.add_comm (R.mul b1 a1) b2,
            ← R.add_assoc, R.add_comm a2 b2, R.add_assoc, R.add_comm a2 (R.mul b1 a1),
            ← R.add_assoc]
      · rw [R.mul_comm a2 b1, R.mul_comm a1 b2]
        calc
          R.add (R.add (R.add a3 (R.mul b1 a2)) (R.mul b2 a1)) b3
            = R.add (R.add a3 (R.add (R.mul b2 a1) (R.mul b1 a2))) b3 := by
                rw [R.add_assoc a3, R.add_comm (R.mul b1 a2) (R.mul b2 a1)]
          _ = R.add b3 (R.add (R.add (R.mul b2 a1) (R.mul b1 a2)) a3) := by
                rw [R.add_comm _ b3, R.add_comm a3]
          _ = R.add (R.add (R.add b3 (R.mul b2 a1)) (R.mul b1 a2)) a3 := by
                rw [← R.add_assoc b3, ← R.add_assoc b3]
      · rw [R.mul_comm a3 b1, R.mul_comm a2 b2, R.mul_comm a1 b3]
        calc
          R.add (R.add (R.add (R.add a4 (R.mul b1 a3)) (R.mul b2 a2)) (R.mul b3 a1)) b4
            = R.add b4 (R.add (R.add (R.add a4 (R.mul b1 a3)) (R.mul b2 a2)) (R.mul b3 a1)) :=
                R.add_comm _ b4
          _ = R.add b4 (R.add (R.mul b3 a1) (R.add (R.mul b2 a2) (R.add (R.mul b1 a3) a4))) := by
                rw [R.add_comm _ (R.mul b3 a1), R.add_comm _ (R.mul b2 a2), R.add_comm a4]
          _ = R.add (R.add (R.add (R.add b4 (R.mul b3 a1)) (R.mul b2 a2)) (R.mul b1 a3)) a4 := by
                rw [← R.add_assoc b4, ← R.add_assoc (R.add b4 (R.mul b3 a1)),
                    ← R.add_assoc (R.add (R.add b4 (R.mul b3 a1)) (R.mul b2 a2))]

private theorem chernMul_assoc (R : CRing) (a b c : Chern4 R) :
    chernMul (chernMul a b) c = chernMul a (chernMul b c) := by
  cases a with
  | mk a1 a2 a3 a4 =>
    cases b with
    | mk b1 b2 b3 b4 =>
      cases c with
      | mk c1 c2 c3 c4 =>
        dsimp [chernMul]
        congr 1
        · exact R.add_assoc a1 b1 c1
        · simp only [r_right_distrib, R.left_distrib, R.add_assoc]
          rw [r_add_left_comm R b2 (R.mul a1 c1)]
        · simp only [r_right_distrib, R.left_distrib, R.mul_assoc, R.add_assoc]
          rw [r_add_left_comm R b3 (R.mul a2 c1),
              r_add_left_comm R (R.mul a1 b2) (R.mul a2 c1),
              r_add_left_comm R b3 (R.mul a1 (R.mul b1 c1)),
              r_add_left_comm R (R.mul b2 c1) (R.mul a1 c2),
              r_add_left_comm R b3 (R.mul a1 c2)]
        · simp only [r_right_distrib, R.left_distrib, R.mul_assoc, R.add_assoc]
          rw [r_add_left_comm R b4 (R.mul a3 c1),
              r_add_left_comm R (R.mul a1 b3) (R.mul a3 c1),
              r_add_left_comm R (R.mul a2 b2) (R.mul a3 c1),
              r_add_left_comm R b4 (R.mul a2 (R.mul b1 c1)),
              r_add_left_comm R (R.mul a1 b3) (R.mul a2 (R.mul b1 c1)),
              r_add_left_comm R (R.mul b3 c1) (R.mul a2 c2),
              r_add_left_comm R (R.mul a1 (R.mul b2 c1)) (R.mul a2 c2),
              r_add_left_comm R b4 (R.mul a2 c2),
              r_add_left_comm R (R.mul a1 b3) (R.mul a2 c2),
              r_add_left_comm R b4 (R.mul a1 (R.mul b2 c1)),
              r_add_left_comm R (R.mul b3 c1) (R.mul a1 (R.mul b1 c2)),
              r_add_left_comm R b4 (R.mul a1 (R.mul b1 c2)),
              r_add_left_comm R (R.mul b2 c2) (R.mul a1 c3),
              r_add_left_comm R (R.mul b3 c1) (R.mul a1 c3),
              r_add_left_comm R b4 (R.mul a1 c3)]

private theorem chernMul_inv_right (R : CRing) (a : Chern4 R) :
    chernMul a (chernInv a) = chernOne R := by
  cases a with
  | mk c1 c2 c3 c4 =>
    dsimp [chernMul, chernInv, chernOne]
    congr 1 <;> exact R.add_neg _

private theorem chernMul_one_right (R : CRing) (a : Chern4 R) :
    chernMul a (chernOne R) = a := by
  rw [chernMul_comm, chernMul_one_left]

private theorem chernMul_inv_left (R : CRing) (a : Chern4 R) :
    chernMul (chernInv a) a = chernOne R := by
  rw [chernMul_comm, chernMul_inv_right]

private theorem chernInv_unique (R : CRing) (a b : Chern4 R)
    (h : chernMul a b = chernOne R) : b = chernInv a :=
  calc
    b = chernMul (chernOne R) b := (chernMul_one_left R b).symm
    _ = chernMul (chernMul (chernInv a) a) b := by rw [chernMul_inv_left]
    _ = chernMul (chernInv a) (chernMul a b) := chernMul_assoc R _ _ _
    _ = chernMul (chernInv a) (chernOne R) := by rw [h]
    _ = chernInv a := chernMul_one_right R _

private theorem chernInv_inv (R : CRing) (a : Chern4 R) :
    chernInv (chernInv a) = a :=
  (chernInv_unique R (chernInv a) a (chernMul_inv_left R a)).symm

private theorem chernInv_one (R : CRing) :
    chernInv (chernOne R) = chernOne R :=
  (chernInv_unique R (chernOne R) (chernOne R) (chernMul_one_left R (chernOne R))).symm

private theorem chernDual_dual (R : CRing) (a : Chern4 R) :
    chernDual (chernDual a) = a := by
  cases a with
  | mk c1 c2 c3 c4 =>
    dsimp [chernDual]
    congr 1
    · exact r_neg_neg R c1
    · exact r_neg_neg R c3

private theorem chernDual_one (R : CRing) :
    chernDual (chernOne R) = chernOne R := by
  dsimp [chernDual, chernOne]
  congr 1 <;> exact r_neg_zero R

private theorem chernDual_mul (R : CRing) (a b : Chern4 R) :
    chernDual (chernMul a b) = chernMul (chernDual a) (chernDual b) := by
  cases a with
  | mk a1 a2 a3 a4 =>
    cases b with
    | mk b1 b2 b3 b4 =>
      dsimp [chernDual, chernMul]
      congr 1
      · exact r_neg_add_distrib R a1 b1
      · rw [r_neg_mul_neg]
      · rw [r_neg_add_distrib, r_neg_add_distrib, r_neg_add_distrib,
            r_mul_neg, r_neg_mul]
      · rw [r_neg_mul_neg, r_neg_mul_neg]

private theorem chernDual_inv (R : CRing) (a : Chern4 R) :
    chernDual (chernInv a) = chernInv (chernDual a) :=
  chernInv_unique R (chernDual a) (chernDual (chernInv a)) (by
    rw [← chernDual_mul, chernMul_inv_right, chernDual_one])

private theorem chernAltProd_map_dual (R : CRing) :
    ∀ res : List (Chern4 R),
      chernAltProd (res.map chernDual) = chernDual (chernAltProd res)
  | [] => (chernDual_one R).symm
  | x :: xs => by
      dsimp [List.map, chernAltProd]
      rw [chernAltProd_map_dual R xs, ← chernDual_inv, ← chernDual_mul]

private theorem chern_derived_dual (R : CRing) (res exts : List (Chern4 R))
    (cFdual : Chern4 R)
    (h : chernMul cFdual (chernInv (chernAltProd exts)) = chernAltProd (res.map chernDual)) :
    cFdual = chernMul (chernDual (chernAltProd res)) (chernAltProd exts) := by
  rw [chernAltProd_map_dual] at h
  calc
    cFdual = chernMul cFdual (chernOne R) := (chernMul_one_right R cFdual).symm
    _ = chernMul cFdual (chernMul (chernInv (chernAltProd exts)) (chernAltProd exts)) := by
        rw [chernMul_inv_left]
    _ = chernMul (chernMul cFdual (chernInv (chernAltProd exts))) (chernAltProd exts) :=
        (chernMul_assoc R _ _ _).symm
    _ = chernMul (chernDual (chernAltProd res)) (chernAltProd exts) := by rw [h]

private theorem chern_locally_free_dual (R : CRing) (res : List (Chern4 R))
    (cFdual : Chern4 R)
    (h : chernMul cFdual (chernInv (chernAltProd ([] : List (Chern4 R)))) =
      chernAltProd (res.map chernDual)) :
    cFdual = chernDual (chernAltProd res) := by
  have h1 := chern_derived_dual R res [] cFdual h
  dsimp [chernAltProd] at h1
  rw [chernMul_one_right] at h1
  exact h1

/-! ### 3. Part 2: Codimension `≥ 2` ideal sheaves have trivial dual `I_Z^∨ ≃ O_X` -/

private theorem fourTermExact_bijective (E : FourTermExact)
    (hA : ∀ a : E.A, a = E.zA) (hD : ∀ d : E.D, d = E.zD) :
    (∀ b₁ b₂ : E.B, E.g b₁ = E.g b₂ → b₁ = b₂) ∧
    (∀ c : E.C, ∃ b : E.B, E.g b = c) := by
  refine ⟨?_, ?_⟩
  · intro b₁ b₂ hg
    have hz : E.g (E.addB b₁ (E.negB b₂)) = E.zC := E.g_sub_zero b₁ b₂ hg
    rcases E.exact_B (E.addB b₁ (E.negB b₂)) hz with ⟨a, ha⟩
    rw [hA a, E.f_zero] at ha
    exact E.subB_eq_zero b₁ b₂ ha.symm
  · intro c
    exact E.exact_C c (hD (E.h c))

private theorem lci_codim2_ext1 (R : CRing) (cIZ cExt1 : Chern4 R)
    (h : chernMul (chernOne R) (chernInv cExt1) = chernDual cIZ) :
    cExt1 = chernInv (chernDual cIZ) := by
  rw [chernMul_one_left] at h
  rw [← h, chernInv_inv]

/-! ### 4. Part 3: Concrete Chow ring `A*(ℙ² × ℙ²) ≅ ℤ[h₁, h₂]/(h₁³, h₂³)` and `I_Δ` -/

private def chowP2P2Ring : CRing where
  Carrier := ChowP2P2
  zero := chowZero
  one := chowOne
  add := chowAdd
  neg := chowNeg
  mul := chowMul
  add_assoc a b c := by
    cases a; cases b; cases c
    dsimp [chowAdd]
    congr 1 <;> exact Int.add_assoc _ _ _
  add_comm a b := by
    cases a; cases b
    dsimp [chowAdd]
    congr 1 <;> exact Int.add_comm _ _
  zero_add a := by
    cases a
    dsimp [chowAdd, chowZero]
    congr 1 <;> exact Int.zero_add _
  add_neg a := by
    cases a
    dsimp [chowAdd, chowNeg, chowZero]
    congr 1 <;> exact Int.add_right_neg _
  mul_assoc a b c := by
    cases a; cases b; cases c
    dsimp [chowMul]
    congr 1 <;> grind
  mul_comm a b := by
    cases a; cases b
    dsimp [chowMul]
    congr 1 <;> grind
  one_mul a := by
    cases a
    dsimp [chowMul, chowOne]
    congr 1 <;> grind
  left_distrib a b c := by
    cases a; cases b; cases c
    dsimp [chowMul, chowAdd]
    congr 1 <;> grind

private theorem p2p2_diagonal_computation :
    ∃ (R : CRing) (toChow : R.Carrier → ChowP2P2) (ofChow : ChowP2P2 → R.Carrier),
      (∀ x, toChow (ofChow x) = x) ∧
      (∀ x, ofChow (toChow x) = x) ∧
      ofChow chowZero = R.zero ∧
      ofChow chowOne = R.one ∧
      (∀ x y, ofChow (chowAdd x y) = R.add (ofChow x) (ofChow y)) ∧
      (∀ x, ofChow (chowNeg x) = R.neg (ofChow x)) ∧
      (∀ x y, ofChow (chowMul x y) = R.mul (ofChow x) (ofChow y)) ∧
      let u : ChowP2P2 := chowAdd h1 (chowAdd h2 h2)
      let cE1 : Chern4 R := ⟨ofChow (chowNeg u), ofChow diagClass, R.zero, R.zero⟩
      let cE2 : Chern4 R := ⟨ofChow (chowNeg u), R.zero, R.zero, R.zero⟩
      let cID : Chern4 R := chernAltProd [cE1, cE2]
      let cExt1 : Chern4 R :=
        ⟨R.zero, ofChow (chowNeg diagClass), ofChow c3IDiag, ofChow c4Ext1Diag⟩
      cID = ⟨R.zero, ofChow diagClass, ofChow c3IDiag, ofChow c4IDiag⟩ ∧
      chernMul (chernDual cID) cExt1 = chernOne R ∧
      chernOne R ≠ chernDual cID := by
  refine ⟨chowP2P2Ring, id, id, fun _ => rfl, fun _ => rfl, rfl, rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro h
    have h2 : (chernOne chowP2P2Ring).c2 =
        (chernDual (chernAltProd [
          (⟨chowNeg (chowAdd h1 (chowAdd h2 h2)), diagClass, chowZero, chowZero⟩ : Chern4 chowP2P2Ring),
          ⟨chowNeg (chowAdd h1 (chowAdd h2 h2)), chowZero, chowZero, chowZero⟩])).c2 :=
      congrArg Chern4.c2 h
    have h20 : (0 : Int) = 1 := congrArg ChowP2P2.a20 h2
    cases h20

end OMA.S_mo_251909

/-! ### 5. Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_251909.main := by
  refine ⟨?_, OMA.S_mo_251909.fourTermExact_bijective,
    OMA.S_mo_251909.lci_codim2_ext1, OMA.S_mo_251909.p2p2_diagonal_computation⟩
  intro R
  exact ⟨OMA.S_mo_251909.chernMul_one_left R,
    OMA.S_mo_251909.chernMul_comm R,
    OMA.S_mo_251909.chernMul_assoc R,
    OMA.S_mo_251909.chernMul_inv_right R,
    OMA.S_mo_251909.chernDual_dual R,
    OMA.S_mo_251909.chernDual_mul R,
    OMA.S_mo_251909.chernAltProd_map_dual R,
    OMA.S_mo_251909.chern_derived_dual R,
    OMA.S_mo_251909.chern_locally_free_dual R⟩
