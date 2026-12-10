import OMAStatements.S_mo_446376

namespace OMA.P_mo_446376

open OMA.S_mo_446376

/-! ## Part 1: Discrete-Fiber Sheaf Pushforward and Direct-Product Refinement -/

private theorem part1_proof : part1_discrete_fiber_sheaf_pushforward := by
  refine ⟨?_, ?_⟩
  · intro X Y G U
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      funext x
      exact G.res_hom (U := preimageOpen (projYMap (discreteTop X) Y) U)
        (V := sliceOpen X Y x U) (fun _ hp => hp.2) s t
    · intro s t hst
      exact G.locality
        (preimageOpen (projYMap (discreteTop X) Y) U)
        (fun x : X => sliceOpen X Y x U)
        (fun _ _ hp => hp.2)
        (fun p hp => ⟨p.1, rfl, hp⟩)
        s t
        (fun x => congrFun hst x)
    · intro si
      have hglue := G.gluing
        (preimageOpen (projYMap (discreteTop X) Y) U)
        (fun x : X => sliceOpen X Y x U)
        (fun _ _ hp => hp.2)
        (fun p hp => ⟨p.1, rfl, hp⟩)
        si
        (fun i j W hi hj => by
          apply G.locality W (fun (_ : { p : X × Y.car // W.1 p }) => W)
            (fun _ _ hp => hp) (fun p hp => ⟨⟨p, hp⟩, hp⟩)
          intro k
          have hij : i = j := (hi k.1 k.2).1.symm.trans (hj k.1 k.2).1
          cases hij
          rfl)
      rcases hglue with ⟨s, hs⟩
      exact ⟨s, funext hs⟩
  · refine ⟨fun _ => (1 : Int), ?_⟩
    intro hfin
    rcases hfin with ⟨N, hN⟩
    have h10 : (1 : Int) = 0 := hN N (Nat.le_refl N)
    exact absurd h10 (by decide)

/-! ## Part 2: Derived-Category Integral Calculus & Fourier-Mukai Composition -/

private def isoSymm {C : Cat.{1}} {A B : C.Obj} (e : CatIso C A B) : CatIso C B A where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def isoTrans {C : Cat.{1}} {A B D : C.Obj}
    (e1 : CatIso C A B) (e2 : CatIso C B D) : CatIso C A D where
  hom := C.comp e2.hom e1.hom
  inv := C.comp e1.inv e2.inv
  hom_inv := by
    rw [C.assoc, ← C.assoc e1.hom, e1.hom_inv, C.id_comp, e2.hom_inv]
  inv_hom := by
    rw [C.assoc, ← C.assoc e2.inv, e2.inv_hom, C.id_comp, e1.inv_hom]

private def mapPush2Iso (IC : IntegralCalculus) {X Y : IC.Space}
    {A B : (IC.D (IC.prod X Y)).Obj} (e : CatIso (IC.D (IC.prod X Y)) A B) :
    CatIso (IC.D Y) (IC.push2 X Y A) (IC.push2 X Y B) where
  hom := IC.push2_map e.hom
  inv := IC.push2_map e.inv
  hom_inv := by
    rw [← IC.push2_map_comp, e.hom_inv, IC.push2_map_id]
  inv_hom := by
    rw [← IC.push2_map_comp, e.inv_hom, IC.push2_map_id]

private def mapPushXZIso (IC : IntegralCalculus) {X Y Z : IC.Space}
    {A B : (IC.D (IC.prod (IC.prod X Y) Z)).Obj}
    (e : CatIso (IC.D (IC.prod (IC.prod X Y) Z)) A B) :
    CatIso (IC.D (IC.prod X Z)) (IC.pushXZ X Y Z A) (IC.pushXZ X Y Z B) where
  hom := IC.pushXZ_map e.hom
  inv := IC.pushXZ_map e.inv
  hom_inv := by
    rw [← IC.pushXZ_map_comp, e.hom_inv, IC.pushXZ_map_id]
  inv_hom := by
    rw [← IC.pushXZ_map_comp, e.inv_hom, IC.pushXZ_map_id]

private def mapTensorLeftIso (IC : IntegralCalculus) {S : IC.Space}
    {A1 A2 : (IC.D S).Obj} (B : (IC.D S).Obj) (e : CatIso (IC.D S) A1 A2) :
    CatIso (IC.D S) (IC.tensor A1 B) (IC.tensor A2 B) where
  hom := IC.tensor_map e.hom ((IC.D S).id B)
  inv := IC.tensor_map e.inv ((IC.D S).id B)
  hom_inv := by
    rw [← IC.tensor_map_comp, e.hom_inv, (IC.D S).id_comp, IC.tensor_map_id]
  inv_hom := by
    rw [← IC.tensor_map_comp, e.inv_hom, (IC.D S).id_comp, IC.tensor_map_id]

private theorem part2_proof : part2_fourier_mukai_integral_calculus := by
  intro IC X Y Z P Q A
  let F := IC.tensor (IC.pi1 X Y A) P
  let H := IC.tensor (IC.piXY X Y Z F) (IC.piYZ X Y Z Q)
  -- Step 1: Base change along (X × Y × Z → Y × Z) / (X × Y → Y)
  let s1 := mapPush2Iso IC (mapTensorLeftIso IC Q (IC.base_change X Y Z F))
  -- Step 2: Projection formula along π_{YZ}
  let s2 := mapPush2Iso IC (IC.proj_formula_YZ X Y Z (IC.piXY X Y Z F) Q)
  -- Step 3: Fubini theorem π_{Z*} ∘ π_{YZ*} ≅ π_{Z*} ∘ π_{XZ*}
  let s3 := IC.fubini X Y Z H
  -- Step 4: Monoidality of pullback π_{XY}^*
  let s4 := mapPush2Iso IC (mapPushXZIso IC
    (mapTensorLeftIso IC (IC.piYZ X Y Z Q) (IC.piXY_tensor X Y Z (IC.pi1 X Y A) P)))
  -- Step 5: Associativity of tensor product on X × Y × Z
  let s5 := mapPush2Iso IC (mapPushXZIso IC
    (IC.tensor_assoc (IC.piXY X Y Z (IC.pi1 X Y A)) (IC.piXY X Y Z P) (IC.piYZ X Y Z Q)))
  -- Step 6: Compatibility of iterated pullbacks π_{XY}^* π_1^* A ≅ π_{XZ}^* π_1^* A
  let s6 := mapPush2Iso IC (mapPushXZIso IC
    (mapTensorLeftIso IC (IC.tensor (IC.piXY X Y Z P) (IC.piYZ X Y Z Q)) (IC.pull_compat X Y Z A)))
  -- Step 7: Inverse projection formula along π_{XZ}
  let s7 := mapPush2Iso IC (isoSymm
    (IC.proj_formula_XZ X Y Z (IC.pi1 X Z A) (IC.tensor (IC.piXY X Y Z P) (IC.piYZ X Y Z Q))))
  exact ⟨isoTrans s1 (isoTrans s2 (isoTrans s3 (isoTrans s4 (isoTrans s5 (isoTrans s6 s7)))))⟩

/-! ## Part 3: Concrete Finite-Fiber Summation Model -/

private theorem int_add_eq (a b : Int) : Int.add a b = a + b := rfl

private theorem int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl

private theorem sumFin_zero : ∀ {n : Nat}, sumFin (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | m + 1 => by
    simp only [sumFin, int_add_eq]
    rw [sumFin_zero (n := m)]
    rfl

private theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFin (fun i => Int.add (f i) (g i)) = Int.add (sumFin f) (sumFin g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add]
    simp only [int_add_eq]
    rw [Int.add_assoc, ← Int.add_assoc (sumFin (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        Int.add_comm (sumFin (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨m, Nat.lt_succ_self m⟩),
        Int.add_assoc, ← Int.add_assoc]

private theorem sumFin_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    Int.mul c (sumFin f) = sumFin (fun i => Int.mul c (f i))
  | 0, c, _ => Int.mul_zero c
  | m + 1, c, f => by
    simp only [sumFin, int_add_eq, int_mul_eq]
    rw [Int.mul_add]
    have ih := sumFin_mul_left c (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    simp only [int_mul_eq] at ih
    rw [ih]

private theorem sumFin_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    Int.mul (sumFin f) c = sumFin (fun i => Int.mul (f i) c)
  | 0, _, c => Int.zero_mul c
  | m + 1, f, c => by
    simp only [sumFin, int_add_eq, int_mul_eq]
    rw [Int.add_mul]
    have ih := sumFin_mul_right (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c
    simp only [int_mul_eq] at ih
    rw [ih]

private theorem sumFin_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    sumFin (fun y : Fin n => sumFin (fun x : Fin m => f x y)) =
    sumFin (fun x : Fin m => sumFin (fun y : Fin n => f x y))
  | 0, n, _ => by
    simp only [sumFin]
    exact sumFin_zero (n := n)
  | m + 1, n, f => by
    simp only [sumFin]
    rw [sumFin_add, sumFin_comm (m := m) (n := n)]

private theorem part3_proof : part3_concrete_finite_fiber_summation_model := by
  refine ⟨?_, ?_⟩
  · intro m n k P Q A z
    simp only [finFM, finConv]
    have h1 : (fun y : Fin n =>
        Int.mul (sumFin (fun x : Fin m => Int.mul (A x) (P (x, y)))) (Q (y, z))) =
      (fun y : Fin n =>
        sumFin (fun x : Fin m => Int.mul (Int.mul (A x) (P (x, y))) (Q (y, z)))) := by
      funext y
      exact sumFin_mul_right (fun x : Fin m => Int.mul (A x) (P (x, y))) (Q (y, z))
    rw [h1, sumFin_comm]
    congr 1
    funext x
    have h2 : (fun y : Fin n => Int.mul (Int.mul (A x) (P (x, y))) (Q (y, z))) =
      (fun y : Fin n => Int.mul (A x) (Int.mul (P (x, y)) (Q (y, z)))) := by
      funext y
      exact Int.mul_assoc (A x) (P (x, y)) (Q (y, z))
    rw [h2, ← sumFin_mul_left]
  · refine ⟨fun _ => (1 : Int), fun _ => (1 : Int), fun _ => (1 : Int), rfl, ?_⟩
    decide

end OMA.P_mo_446376

theorem OMA.solution : type_of% @OMA.S_mo_446376.main :=
  ⟨OMA.P_mo_446376.part1_proof,
   OMA.P_mo_446376.part2_proof,
   OMA.P_mo_446376.part3_proof⟩
