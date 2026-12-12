import OMAStatements.S_mo_508874

namespace OMA.S_mo_508874

/-! ### Basic `CRing` / `KMod` / `DMCoarseChowData` Helpers -/

private theorem ring_add_zero (K : CRing) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem ring_add_right_neg (K : CRing) (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem ring_add_left_cancel (K : CRing) {a b c : K.carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h2 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h2
  exact h2

private theorem ring_neg_unique (K : CRing) {a b : K.carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply ring_add_left_cancel K (a := a)
  rw [h, ring_add_right_neg]

private theorem ring_mul_zero (K : CRing) (a : K.carrier) : K.mul a K.zero = K.zero := by
  apply ring_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, ring_add_zero]

private theorem ring_add_neg_eq_zero (K : CRing) {a b : K.carrier}
    (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h2 := congrArg (fun t => K.add t b) h
  rw [K.add_assoc, K.add_left_neg, ring_add_zero, K.zero_add] at h2
  exact h2

private theorem mod_add_zero {K : CRing} (M : KMod K) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {K : CRing} (M : KMod K) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_add_left_cancel {K : CRing} (M : KMod K) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h2 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
  exact h2

private theorem mod_neg_unique {K : CRing} (M : KMod K) {x y : M.carrier}
    (h : M.add x y = M.zero) : y = M.neg x := by
  apply mod_add_left_cancel M (x := x)
  rw [h, mod_add_right_neg]

private theorem mod_neg_zero {K : CRing} (M : KMod K) : M.neg M.zero = M.zero := by
  symm
  apply mod_neg_unique M
  exact M.zero_add M.zero

private theorem hom_map_zero {K : CRing} {M N : KMod K} (f : KModHom M N) :
    f.fn M.zero = N.zero := by
  apply mod_add_left_cancel N (x := f.fn M.zero)
  rw [← f.map_add, M.zero_add, mod_add_zero]

private theorem hom_map_neg {K : CRing} {M N : KMod K} (f : KModHom M N) (x : M.carrier) :
    f.fn (M.neg x) = N.neg (f.fn x) := by
  apply mod_neg_unique N
  rw [← f.map_add, mod_add_right_neg, hom_map_zero]

private theorem interDeg_zero_left {K : CRing} (D : DMCoarseChowData K) (β : D.A_stack_c.carrier) :
    D.interDeg D.A_stack_k.zero β = K.zero := by
  apply ring_add_left_cancel K (a := D.interDeg D.A_stack_k.zero β)
  rw [← D.interDeg_add_left, D.A_stack_k.zero_add, ring_add_zero]

private theorem interDeg_zero_right {K : CRing} (D : DMCoarseChowData K) (α : D.A_stack_k.carrier) :
    D.interDeg α D.A_stack_c.zero = K.zero := by
  apply ring_add_left_cancel K (a := D.interDeg α D.A_stack_c.zero)
  rw [← D.interDeg_add_right, D.A_stack_c.zero_add, ring_add_zero]

private theorem interDeg_neg_left {K : CRing} (D : DMCoarseChowData K)
    (α : D.A_stack_k.carrier) (β : D.A_stack_c.carrier) :
    D.interDeg (D.A_stack_k.neg α) β = K.neg (D.interDeg α β) := by
  apply ring_neg_unique K
  rw [← D.interDeg_add_left, mod_add_right_neg, interDeg_zero_left]

private theorem interDeg_neg_right {K : CRing} (D : DMCoarseChowData K)
    (α : D.A_stack_k.carrier) (β : D.A_stack_c.carrier) :
    D.interDeg α (D.A_stack_c.neg β) = K.neg (D.interDeg α β) := by
  apply ring_neg_unique K
  rw [← D.interDeg_add_right, mod_add_right_neg, interDeg_zero_right]

private theorem interDeg_eq_of_stackNumRel {K : CRing} (D : DMCoarseChowData K)
    {α1 α2 : D.A_stack_k.carrier} (h : StackNumRel D α1 α2) (β : D.A_stack_c.carrier) :
    D.interDeg α1 β = D.interDeg α2 β := by
  apply ring_add_neg_eq_zero K
  rw [← interDeg_neg_left, ← D.interDeg_add_left]
  exact h β

private theorem interDeg_eq_of_compNumRel {K : CRing} (D : DMCoarseChowData K)
    {β1 β2 : D.A_stack_c.carrier} (h : CompNumRel D β1 β2) (α : D.A_stack_k.carrier) :
    D.interDeg α β1 = D.interDeg α β2 := by
  apply ring_add_neg_eq_zero K
  rw [← interDeg_neg_right, ← D.interDeg_add_right]
  exact h α

/-! ### Part 1: Universal Non-Degenerate Pairing on `NInt × NIntComp` & Surjection `q : NInt ↠ NOp` -/

private theorem stack_imp_coarse {K : CRing} (D : DMCoarseChowData K) (α : D.A_stack_k.carrier)
    (h : IsStackNumTriv D α) : IsCoarseNumTriv D (D.piPush.toHom.fn α) := by
  intro c
  rw [D.proj_formula c α, h (D.piPull.fn c), ring_mul_zero]

theorem part1 {K : CRing} (D : DMCoarseChowData K) :
    (∀ α, IsStackNumTriv D α → IsCoarseNumTriv D (D.piPush.toHom.fn α)) ∧
    (∃ q : NInt D → NOp D,
       (∀ α, q (Quot.mk (StackNumRel D) α) = Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α)) ∧
       (∀ y : NOp D, ∃ x : NInt D, q x = y)) ∧
    (∃ pairInt : NInt D → NIntComp D → K.carrier,
       (∀ α β, pairInt (Quot.mk (StackNumRel D) α) (Quot.mk (CompNumRel D) β) = D.interDeg α β) ∧
       (∀ x1 x2 : NInt D, (∀ y : NIntComp D, pairInt x1 y = pairInt x2 y) → x1 = x2) ∧
       (∀ y1 y2 : NIntComp D, (∀ x : NInt D, pairInt x y1 = pairInt x y2) → y1 = y2)) := by
  refine ⟨fun α h => stack_imp_coarse D α h, ?_, ?_⟩
  · let q : NInt D → NOp D :=
      Quot.lift (fun α => Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
        (fun α1 α2 h => by
          apply Quot.sound
          have hC : IsCoarseNumTriv D (D.piPush.toHom.fn (D.A_stack_k.add α1 (D.A_stack_k.neg α2))) :=
            stack_imp_coarse D _ h
          rw [D.piPush.toHom.map_add, hom_map_neg] at hC
          exact hC)
    refine ⟨q, fun _ => rfl, fun y => ?_⟩
    refine Quot.ind (β := fun y => ∃ x : NInt D, q x = y) (fun x => ?_) y
    refine ⟨Quot.mk (StackNumRel D) (D.piPush.invHom.fn x), ?_⟩
    change Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn (D.piPush.invHom.fn x)) = Quot.mk (CoarseNumRel D) x
    rw [D.piPush.right_inv]
  · let pairInt : NInt D → NIntComp D → K.carrier :=
      Quot.lift
        (fun α => Quot.lift (fun β => D.interDeg α β)
          (fun _ _ hβ => interDeg_eq_of_compNumRel D hβ α))
        (fun α1 α2 hα => funext (fun y =>
          Quot.ind (β := fun y => Quot.lift (fun β => D.interDeg α1 β) _ y =
                                  Quot.lift (fun β => D.interDeg α2 β) _ y)
            (fun β => interDeg_eq_of_stackNumRel D hα β) y))
    refine ⟨pairInt, fun _ _ => rfl, ?_, ?_⟩
    · intro x1 x2
      refine Quot.ind (β := fun x1 => (∀ y : NIntComp D, pairInt x1 y = pairInt x2 y) → x1 = x2) (fun α1 => ?_) x1
      refine Quot.ind (β := fun x2 => (∀ y : NIntComp D, pairInt (Quot.mk _ α1) y = pairInt x2 y) →
          Quot.mk (StackNumRel D) α1 = x2) (fun α2 hEq => ?_) x2
      apply Quot.sound
      intro β
      have hβ : D.interDeg α1 β = D.interDeg α2 β := hEq (Quot.mk (CompNumRel D) β)
      rw [D.interDeg_add_left, interDeg_neg_left, hβ, ring_add_right_neg]
    · intro y1 y2
      refine Quot.ind (β := fun y1 => (∀ x : NInt D, pairInt x y1 = pairInt x y2) → y1 = y2) (fun β1 => ?_) y1
      refine Quot.ind (β := fun y2 => (∀ x : NInt D, pairInt x (Quot.mk _ β1) = pairInt x y2) →
          Quot.mk (CompNumRel D) β1 = y2) (fun β2 hEq => ?_) y2
      apply Quot.sound
      intro α
      have hα : D.interDeg α β1 = D.interDeg α β2 := hEq (Quot.mk (StackNumRel D) α)
      rw [D.interDeg_add_right, interDeg_neg_right, hα, ring_add_right_neg]

/-! ### Part 2: Exact Equivalence Criterion for Questions 1 & 2 -/

private theorem coarse_iff_pull {K : CRing} (D : DMCoarseChowData K) (α : D.A_stack_k.carrier) :
    IsCoarseNumTriv D (D.piPush.toHom.fn α) ↔ ∀ c : D.Op_coarse_k.carrier, D.interDeg α (D.piPull.fn c) = K.zero := by
  constructor
  · intro h c
    have hc := h c
    rw [D.proj_formula c α] at hc
    have hMul := congrArg (K.mul D.degFactorInv) hc
    rw [← K.mul_assoc, D.degFactor_inv, K.one_mul, ring_mul_zero] at hMul
    exact hMul
  · intro h c
    rw [D.proj_formula c α, h c, ring_mul_zero]

private theorem build_pairOp {K : CRing} (D : DMCoarseChowData K)
    (hEquiv : ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) :
    ∃ pairOp : NOp D → NIntComp D → K.carrier,
      (∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                     (Quot.mk (CompNumRel D) β) = D.interDeg α β) ∧
      (∀ x1 x2 : NOp D, (∀ y : NIntComp D, pairOp x1 y = pairOp x2 y) → x1 = x2) := by
  have hWell : ∀ x1 x2 : D.A_coarse_k.carrier, CoarseNumRel D x1 x2 →
      ∀ β : D.A_stack_c.carrier, D.interDeg (D.piPush.invHom.fn x1) β = D.interDeg (D.piPush.invHom.fn x2) β := by
    intro x1 x2 hRel β
    have hPush : D.piPush.toHom.fn (D.A_stack_k.add (D.piPush.invHom.fn x1) (D.A_stack_k.neg (D.piPush.invHom.fn x2))) =
        D.A_coarse_k.add x1 (D.A_coarse_k.neg x2) := by
      rw [D.piPush.toHom.map_add, hom_map_neg, D.piPush.right_inv, D.piPush.right_inv]
    have hStack : StackNumRel D (D.piPush.invHom.fn x1) (D.piPush.invHom.fn x2) := by
      apply hEquiv
      rw [hPush]
      exact hRel
    exact interDeg_eq_of_stackNumRel D hStack β
  let pairOp : NOp D → NIntComp D → K.carrier :=
    Quot.lift
      (fun x => Quot.lift (fun β => D.interDeg (D.piPush.invHom.fn x) β)
        (fun _ _ hβ => interDeg_eq_of_compNumRel D hβ (D.piPush.invHom.fn x)))
      (fun x1 x2 hx => funext (fun y =>
        Quot.ind (β := fun y => Quot.lift (fun β => D.interDeg (D.piPush.invHom.fn x1) β) _ y =
                                Quot.lift (fun β => D.interDeg (D.piPush.invHom.fn x2) β) _ y)
          (fun β => hWell x1 x2 hx β) y))
  refine ⟨pairOp, ?_, ?_⟩
  · intro α β
    change D.interDeg (D.piPush.invHom.fn (D.piPush.toHom.fn α)) β = D.interDeg α β
    rw [D.piPush.left_inv]
  · intro x1 x2
    refine Quot.ind (β := fun x1 => (∀ y : NIntComp D, pairOp x1 y = pairOp x2 y) → x1 = x2) (fun u1 => ?_) x1
    refine Quot.ind (β := fun x2 => (∀ y : NIntComp D, pairOp (Quot.mk _ u1) y = pairOp x2 y) →
        Quot.mk (CoarseNumRel D) u1 = x2) (fun u2 hEq => ?_) x2
    apply Quot.sound
    have hStack : IsStackNumTriv D (D.A_stack_k.add (D.piPush.invHom.fn u1) (D.A_stack_k.neg (D.piPush.invHom.fn u2))) := by
      intro β
      have hβ : D.interDeg (D.piPush.invHom.fn u1) β = D.interDeg (D.piPush.invHom.fn u2) β :=
        hEq (Quot.mk (CompNumRel D) β)
      rw [D.interDeg_add_left, interDeg_neg_left, hβ, ring_add_right_neg]
    have hC := stack_imp_coarse D _ hStack
    rw [D.piPush.toHom.map_add, hom_map_neg, D.piPush.right_inv, D.piPush.right_inv] at hC
    exact hC

theorem part2 {K : CRing} (D : DMCoarseChowData K) :
    ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
     (∃ pairOp : NOp D → NIntComp D → K.carrier,
        ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                      (Quot.mk (CompNumRel D) β) = D.interDeg α β)) ∧
    ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
     (∀ α, (∀ c, D.interDeg α (D.piPull.fn c) = K.zero) → IsStackNumTriv D α)) ∧
    ((∀ β : D.A_stack_c.carrier, ∃ c : D.Op_coarse_k.carrier, D.piPull.fn c = β) →
     ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hEquiv
      rcases build_pairOp D hEquiv with ⟨pairOp, hSpec, _⟩
      exact ⟨pairOp, hSpec⟩
    · rintro ⟨pairOp, hSpec⟩ α hCoarse β
      have hRel : CoarseNumRel D (D.piPush.toHom.fn α) (D.piPush.toHom.fn D.A_stack_k.zero) := by
        unfold CoarseNumRel
        rw [hom_map_zero, mod_neg_zero, mod_add_zero]
        exact hCoarse
      have hMk : Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α) =
                 Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn D.A_stack_k.zero) := Quot.sound hRel
      have hEq : pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α)) (Quot.mk (CompNumRel D) β) =
                 pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn D.A_stack_k.zero)) (Quot.mk (CompNumRel D) β) :=
        congrArg (fun x => pairOp x (Quot.mk (CompNumRel D) β)) hMk
      rw [hSpec α β, hSpec D.A_stack_k.zero β, interDeg_zero_left] at hEq
      exact hEq
  · constructor
    · intro h α hPull
      exact h α ((coarse_iff_pull D α).mpr hPull)
    · intro h α hCoarse
      exact h α ((coarse_iff_pull D α).mp hCoarse)
  · intro hSurj α hCoarse β
    rcases hSurj β with ⟨c, hc⟩
    rw [← hc]
    exact (coarse_iff_pull D α).mp hCoarse c

/-! ### Part 3: Concrete Separation Witnesses over `F_3` (`d = 2`) -/

private def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def dotF3 (u v : Fin 3 × Fin 3) : Fin 3 := f3Add (f3Mul u.1 v.1) (f3Mul u.2 v.2)

private def f3PairMod : KMod f3Ring where
  carrier := Fin 3 × Fin 3
  zero := (⟨0, by decide⟩, ⟨0, by decide⟩)
  add := fun x y => (f3Add x.1 y.1, f3Add x.2 y.2)
  neg := fun x => (f3Neg x.1, f3Neg x.2)
  smul := fun r x => (f3Mul r x.1, f3Mul r x.2)
  add_assoc := fun x y z => Prod.ext (f3Ring.add_assoc x.1 y.1 z.1) (f3Ring.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (f3Ring.add_comm x.1 y.1) (f3Ring.add_comm x.2 y.2)
  zero_add := fun x => Prod.ext (f3Ring.zero_add x.1) (f3Ring.zero_add x.2)
  add_left_neg := fun x => Prod.ext (f3Ring.add_left_neg x.1) (f3Ring.add_left_neg x.2)
  one_smul := fun x => Prod.ext (f3Ring.one_mul x.1) (f3Ring.one_mul x.2)
  mul_smul := fun r s x => Prod.ext (f3Ring.mul_assoc r s x.1) (f3Ring.mul_assoc r s x.2)
  smul_add := fun r x y => Prod.ext (f3Ring.left_distrib r x.1 y.1) (f3Ring.left_distrib r x.2 y.2)
  add_smul := fun r s x => by
    have h : ∀ r s a : Fin 3, f3Mul (f3Add r s) a = f3Add (f3Mul r a) (f3Mul s a) := by decide
    exact Prod.ext (h r s x.1) (h r s x.2)

private def f3BaseMod : KMod f3Ring where
  carrier := Fin 3
  zero := ⟨0, by decide⟩
  add := f3Add
  neg := f3Neg
  smul := f3Mul
  add_assoc := f3Ring.add_assoc
  add_comm := f3Ring.add_comm
  zero_add := f3Ring.zero_add
  add_left_neg := f3Ring.add_left_neg
  one_smul := f3Ring.one_mul
  mul_smul := f3Ring.mul_assoc
  smul_add := f3Ring.left_distrib
  add_smul := fun r s x => by
    have h : ∀ r s a : Fin 3, f3Mul (f3Add r s) a = f3Add (f3Mul r a) (f3Mul s a) := by decide
    exact h r s x

private def idPairIso : KModIso f3PairMod f3PairMod where
  toHom := { fn := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  invHom := { fn := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem dotF3_add_left (u1 u2 v : Fin 3 × Fin 3) :
    dotF3 (f3PairMod.add u1 u2) v = f3Add (dotF3 u1 v) (dotF3 u2 v) := by
  have h : ∀ a1 a2 b1 b2 c1 c2 : Fin 3,
      dotF3 (f3Add a1 b1, f3Add a2 b2) (c1, c2) = f3Add (dotF3 (a1, a2) (c1, c2)) (dotF3 (b1, b2) (c1, c2)) := by
    decide
  exact h u1.1 u1.2 u2.1 u2.2 v.1 v.2

private theorem dotF3_add_right (u v1 v2 : Fin 3 × Fin 3) :
    dotF3 u (f3PairMod.add v1 v2) = f3Add (dotF3 u v1) (dotF3 u v2) := by
  have h : ∀ a1 a2 b1 b2 c1 c2 : Fin 3,
      dotF3 (a1, a2) (f3Add b1 c1, f3Add b2 c2) = f3Add (dotF3 (a1, a2) (b1, b2)) (dotF3 (a1, a2) (c1, c2)) := by
    decide
  exact h u.1 u.2 v1.1 v1.2 v2.1 v2.2

private theorem dotF3_smul_left (r : Fin 3) (u v : Fin 3 × Fin 3) :
    dotF3 (f3PairMod.smul r u) v = f3Mul r (dotF3 u v) := by
  have h : ∀ r a1 a2 b1 b2 : Fin 3,
      dotF3 (f3Mul r a1, f3Mul r a2) (b1, b2) = f3Mul r (dotF3 (a1, a2) (b1, b2)) := by decide
  exact h r u.1 u.2 v.1 v.2

private theorem dotF3_smul_right (r : Fin 3) (u v : Fin 3 × Fin 3) :
    dotF3 u (f3PairMod.smul r v) = f3Mul r (dotF3 u v) := by
  have h : ∀ r a1 a2 b1 b2 : Fin 3,
      dotF3 (a1, a2) (f3Mul r b1, f3Mul r b2) = f3Mul r (dotF3 (a1, a2) (b1, b2)) := by decide
  exact h r u.1 u.2 v.1 v.2

private def goodData : DMCoarseChowData f3Ring where
  A_stack_k := f3PairMod
  A_stack_c := f3PairMod
  A_coarse_k := f3PairMod
  Op_coarse_k := f3PairMod
  piPush := idPairIso
  piPull := { fn := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  interDeg := dotF3
  interDeg_add_left := dotF3_add_left
  interDeg_add_right := dotF3_add_right
  interDeg_smul_left := dotF3_smul_left
  interDeg_smul_right := dotF3_smul_right
  opDeg := fun c x => f3Mul ⟨2, by decide⟩ (dotF3 x c)
  opDeg_add_right := fun c x1 x2 => by
    have h : ∀ c1 c2 a1 a2 b1 b2 : Fin 3,
        f3Mul ⟨2, by decide⟩ (dotF3 (f3Add a1 b1, f3Add a2 b2) (c1, c2)) =
        f3Add (f3Mul ⟨2, by decide⟩ (dotF3 (a1, a2) (c1, c2)))
              (f3Mul ⟨2, by decide⟩ (dotF3 (b1, b2) (c1, c2))) := by decide
    exact h c.1 c.2 x1.1 x1.2 x2.1 x2.2
  degFactor := ⟨2, by decide⟩
  degFactorInv := ⟨2, by decide⟩
  degFactor_inv := rfl
  proj_formula := fun _ _ => rfl

private def badData : DMCoarseChowData f3Ring where
  A_stack_k := f3PairMod
  A_stack_c := f3PairMod
  A_coarse_k := f3PairMod
  Op_coarse_k := f3BaseMod
  piPush := idPairIso
  piPull := {
    fn := fun c => (c, ⟨0, by decide⟩)
    map_add := fun _ _ => rfl
    map_smul := fun r x => by
      have h : ∀ r : Fin 3, f3Mul r ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
      exact Prod.ext rfl (h r).symm
  }
  interDeg := dotF3
  interDeg_add_left := dotF3_add_left
  interDeg_add_right := dotF3_add_right
  interDeg_smul_left := dotF3_smul_left
  interDeg_smul_right := dotF3_smul_right
  opDeg := fun c x => f3Mul ⟨2, by decide⟩ (f3Mul x.1 c)
  opDeg_add_right := fun c x1 x2 => by
    have h : ∀ c a1 b1 : Fin 3,
        f3Mul ⟨2, by decide⟩ (f3Mul (f3Add a1 b1) c) =
        f3Add (f3Mul ⟨2, by decide⟩ (f3Mul a1 c)) (f3Mul ⟨2, by decide⟩ (f3Mul b1 c)) := by decide
    exact h c x1.1 x2.1
  degFactor := ⟨2, by decide⟩
  degFactorInv := ⟨2, by decide⟩
  degFactor_inv := rfl
  proj_formula := fun c α => by
    have h : ∀ c a1 a2 : Fin 3,
        f3Mul ⟨2, by decide⟩ (f3Mul a1 c) = f3Mul ⟨2, by decide⟩ (dotF3 (a1, a2) (c, ⟨0, by decide⟩)) := by
      decide
    exact h c α.1 α.2

theorem part3a :
    ∃ D : DMCoarseChowData f3Ring,
      (∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) ↔ IsStackNumTriv D α) ∧
      (∃ pairOp : NOp D → NIntComp D → f3Ring.carrier,
         (∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                        (Quot.mk (CompNumRel D) β) = D.interDeg α β) ∧
         (∀ x1 x2 : NOp D, (∀ y : NIntComp D, pairOp x1 y = pairOp x2 y) → x1 = x2) ∧
         (∃ x y, pairOp x y ≠ f3Ring.zero)) := by
  have hSurj : ∀ β : goodData.A_stack_c.carrier, ∃ c : goodData.Op_coarse_k.carrier, goodData.piPull.fn c = β :=
    fun β => ⟨β, rfl⟩
  have hImp : ∀ α, IsCoarseNumTriv goodData (goodData.piPush.toHom.fn α) → IsStackNumTriv goodData α :=
    (part2 goodData).2.2 hSurj
  rcases build_pairOp goodData hImp with ⟨pairOp, hSpec, hNonDeg⟩
  refine ⟨goodData, fun α => ⟨hImp α, stack_imp_coarse goodData α⟩, pairOp, hSpec, hNonDeg, ?_⟩
  let e1 : Fin 3 × Fin 3 := (⟨1, by decide⟩, ⟨0, by decide⟩)
  refine ⟨Quot.mk (CoarseNumRel goodData) (goodData.piPush.toHom.fn e1), Quot.mk (CompNumRel goodData) e1, ?_⟩
  rw [hSpec e1 e1]
  have hNe : dotF3 e1 e1 ≠ (⟨0, Nat.zero_lt_succ 2⟩ : Fin 3) := by decide
  exact hNe

theorem part3b :
    ∃ D : DMCoarseChowData f3Ring,
      (∃ α : D.A_stack_k.carrier,
         IsCoarseNumTriv D (D.piPush.toHom.fn α) ∧ ¬ IsStackNumTriv D α) ∧
      (¬ ∃ pairOp : NOp D → NIntComp D → f3Ring.carrier,
         ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                       (Quot.mk (CompNumRel D) β) = D.interDeg α β) := by
  let e2 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  have hCoarse : IsCoarseNumTriv badData (badData.piPush.toHom.fn e2) := by
    intro c
    have h : ∀ c : Fin 3, f3Mul ⟨2, by decide⟩ (f3Mul ⟨0, by decide⟩ c) = ⟨0, by decide⟩ := by decide
    exact h c
  have hNotStack : ¬ IsStackNumTriv badData e2 := by
    intro hS
    have h1 := hS e2
    have hNe : dotF3 e2 e2 ≠ (⟨0, Nat.zero_lt_succ 2⟩ : Fin 3) := by decide
    exact hNe h1
  refine ⟨badData, ⟨e2, hCoarse, hNotStack⟩, ?_⟩
  intro hEx
  have hImp := (part2 badData).1.mpr hEx
  exact hNotStack (hImp e2 hCoarse)

end OMA.S_mo_508874

theorem OMA.solution : type_of% @OMA.S_mo_508874.main :=
  ⟨fun D => OMA.S_mo_508874.part1 D,
   fun D => OMA.S_mo_508874.part2 D,
   OMA.S_mo_508874.part3a,
   OMA.S_mo_508874.part3b⟩
