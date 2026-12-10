import OMAStatements.S_mo_483186

namespace OMA.S_mo_483186.Proof
open OMA.S_mo_483186

/-! # Proof of MathOverflow 483186

Constructive, choice-free proof of `OMA.S_mo_483186.main`:
1. Căldăraru's derived-category vanishing theorem for arbitrary shifted additive categories
   with a heart of cohomological dimension `≤ 1` and finite cohomology splitting.
2. Full verification of `D₂ ∘ D₁ = 0` on the dg Hochschild cochain complex `CC•(A)` for
   arbitrary `Z`-graded dg-algebras `A`, homotopy centrality of `ev₀`, and vanishing of
   `ev₀` whenever `H²(A) = 0`.
3. Non-degenerate dg witnesses: `HH²(Z[ε]/(ε²)) ≠ 0` despite `H² = 0` (via constant-term
   obstruction `1 ≠ 0`), contrasted with `HH²(Z) = 0`.
4. Non-degenerate positive (`Ext¹ ≠ 0, Ext² = 0`) and negative (`Ext² ≠ 0, Nat(Id,[2]) ≠ 0`)
   witnesses for the shifted-additive vanishing theorem.
-/

/-! ## Section 1: Clause 1 — Căldăraru's derived-category vanishing theorem -/

private theorem homSum_comp_left (C : ShiftedAddCat) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (fs : List (C.Hom X Y)) :
    C.comp g (homSum C fs) = homSum C (fs.map (C.comp g)) := by
  induction fs with
  | nil => exact C.comp_zero_right g
  | cons f rest ih =>
    show C.comp g (C.add f (homSum C rest)) = C.add (C.comp g f) (homSum C (rest.map (C.comp g)))
    rw [C.comp_add_right, ih]

private theorem homSum_all_zero (C : ShiftedAddCat) {X Y : C.Obj}
    (fs : List (C.Hom X Y)) (hz : ∀ f ∈ fs, f = C.zero X Y) :
    homSum C fs = C.zero X Y := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    have hf : f = C.zero X Y := hz f List.mem_cons_self
    have hrest : ∀ g ∈ rest, g = C.zero X Y := fun g hg => hz g (List.mem_cons_of_mem f hg)
    show C.add f (homSum C rest) = C.zero X Y
    rw [hf, ih hrest, C.zero_add]

private theorem clause1_derived_vanishing
    (C : ShiftedAddCat) (Heart : C.Obj → Prop)
    (hExt2 : ∀ F, Heart F → ∀ f : C.Hom F (C.shift 2 F), f = C.zero F (C.shift 2 F))
    (hSplit : ∀ X, Nonempty (HeartSplitting C Heart X))
    (η : NatShift2 C) (X : C.Obj) :
    η.comp X = C.zero X (C.shift 2 X) := by
  rcases hSplit X with ⟨sp⟩
  have hid : η.comp X = C.comp (η.comp X) (C.id X) := (C.comp_id (η.comp X)).symm
  rw [hid, ← sp.decomp, homSum_comp_left]
  apply homSum_all_zero
  intro f hf
  rw [List.mem_map] at hf
  rcases hf with ⟨u, hu, rfl⟩
  rw [List.mem_ofFn] at hu
  rcases hu with ⟨i, rfl⟩
  rw [← C.comp_assoc, η.naturality (sp.inc i)]
  have hvan : η.comp (C.shift (sp.summands.get i).1 (sp.summands.get i).2) =
      C.zero _ _ :=
    C.shift_vanish2 (sp.summands.get i).1 (sp.summands.get i).2
      (hExt2 (sp.summands.get i).2 (sp.inHeart i))
      (η.comp (C.shift (sp.summands.get i).1 (sp.summands.get i).2))
  rw [hvan, C.comp_zero_right, C.comp_zero_left]

/-! ## Section 2: DG-algebra arithmetic and signed-sum cancellation helpers -/

private theorem dga_add_zero (A : DGAlg) (a : A.Carrier) : A.add a A.zero = a :=
  Eq.trans (A.add_comm a A.zero) (A.zero_add a)

private theorem dga_add_right_neg (A : DGAlg) (a : A.Carrier) : A.add a (A.neg a) = A.zero :=
  Eq.trans (A.add_comm a (A.neg a)) (A.add_left_neg a)

private theorem dga_neg_zero (A : DGAlg) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [dga_add_zero] at h
  exact h

private theorem dga_neg_add (A : DGAlg) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg b) (A.neg a) := by
  have h : A.add (A.add (A.neg b) (A.neg a)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg a) a b, A.add_left_neg, A.zero_add, A.add_left_neg]
  have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h
  rw [A.add_assoc, dga_add_right_neg, dga_add_zero, A.zero_add] at h2
  exact h2.symm

private theorem dga_neg_neg (A : DGAlg) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h := congrArg (fun t => A.add (A.neg (A.neg a)) t) (A.add_left_neg a)
  rw [dga_add_zero, ← A.add_assoc, A.add_left_neg, A.zero_add] at h
  exact h.symm

private theorem dga_eq_of_sub_zero (A : DGAlg) (a b : A.Carrier)
    (h : dgaSub A a b = A.zero) : a = b := by
  have h2 := congrArg (fun t => A.add t b) h
  unfold dgaSub at h2
  rw [A.add_assoc, A.add_left_neg, dga_add_zero, A.zero_add] at h2
  exact h2

private theorem dga_add_map_zero (A : DGAlg) (f : A.Carrier → A.Carrier)
    (hf : ∀ x y, f (A.add x y) = A.add (f x) (f y)) : f A.zero = A.zero := by
  have h := hf A.zero A.zero
  rw [A.zero_add] at h
  have h2 := congrArg (fun t => A.add (A.neg (f A.zero)) t) h
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem dga_add_map_neg (A : DGAlg) (f : A.Carrier → A.Carrier)
    (hf : ∀ x y, f (A.add x y) = A.add (f x) (f y)) (x : A.Carrier) :
    f (A.neg x) = A.neg (f x) := by
  have h0 : f A.zero = A.zero := dga_add_map_zero A f hf
  have h := hf (A.neg x) x
  rw [A.add_left_neg, h0] at h
  have h2 := congrArg (fun t => A.add t (A.neg (f x))) h
  rw [A.zero_add, A.add_assoc, dga_add_right_neg, dga_add_zero] at h2
  exact h2.symm

private theorem dga_d_zero (A : DGAlg) : A.d A.zero = A.zero :=
  dga_add_map_zero A A.d A.d_add

private theorem dga_d_neg (A : DGAlg) (a : A.Carrier) : A.d (A.neg a) = A.neg (A.d a) :=
  dga_add_map_neg A A.d A.d_add a

private theorem dga_mul_zero (A : DGAlg) (a : A.Carrier) : A.mul a A.zero = A.zero :=
  dga_add_map_zero A (A.mul a) (A.mul_add a)

private theorem dga_zero_mul (A : DGAlg) (b : A.Carrier) : A.mul A.zero b = A.zero :=
  dga_add_map_zero A (fun x => A.mul x b) (fun x y => A.add_mul x y b)

private theorem dga_mul_neg (A : DGAlg) (a b : A.Carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) :=
  dga_add_map_neg A (A.mul a) (A.mul_add a) b

private theorem dga_neg_mul (A : DGAlg) (a b : A.Carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) :=
  dga_add_map_neg A (fun x => A.mul x b) (fun x y => A.add_mul x y b) a

private theorem negIfOdd_add (A : DGAlg) (p : Int) (x y : A.Carrier) :
    negIfOdd A p (A.add x y) = A.add (negIfOdd A p x) (negIfOdd A p y) := by
  unfold negIfOdd
  cases (p % 2 == 0)
  · simp only [Bool.false_eq_true, ite_false]
    rw [dga_neg_add, A.add_comm]
  · simp only [ite_true]

private theorem negIfOdd_neg (A : DGAlg) (p : Int) (x : A.Carrier) :
    negIfOdd A p (A.neg x) = A.neg (negIfOdd A p x) := by
  unfold negIfOdd
  cases (p % 2 == 0) <;> simp only [Bool.false_eq_true, ite_false, ite_true]

private theorem negIfOdd_mul_left (A : DGAlg) (p : Int) (x y : A.Carrier) :
    A.mul (negIfOdd A p x) y = negIfOdd A p (A.mul x y) := by
  unfold negIfOdd
  cases (p % 2 == 0)
  · simp only [Bool.false_eq_true, ite_false]; exact dga_neg_mul A x y
  · simp only [ite_true]

private theorem negIfOdd_mul_right (A : DGAlg) (p : Int) (x y : A.Carrier) :
    A.mul x (negIfOdd A p y) = negIfOdd A p (A.mul x y) := by
  unfold negIfOdd
  cases (p % 2 == 0)
  · simp only [Bool.false_eq_true, ite_false]; exact dga_mul_neg A x y
  · simp only [ite_true]

private theorem negIfOdd_d (A : DGAlg) (p : Int) (x : A.Carrier) :
    A.d (negIfOdd A p x) = negIfOdd A p (A.d x) := by
  unfold negIfOdd
  cases (p % 2 == 0)
  · simp only [Bool.false_eq_true, ite_false]; exact dga_d_neg A x
  · simp only [ite_true]

private theorem negIfOdd_succ (A : DGAlg) (p : Int) (x : A.Carrier) :
    negIfOdd A (p + 1) x = A.neg (negIfOdd A p x) := by
  unfold negIfOdd
  have hmod : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have h1' : (p + 1) % 2 = 1 := by omega
    have hb0 : (p % 2 == 0) = true := beq_iff_eq.mpr h0
    have hb1 : ((p + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hb0, hb1]
    simp only [Bool.false_eq_true, ite_false, ite_true]
  · have h0' : (p + 1) % 2 = 0 := by omega
    have hb0 : (p % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hb1 : ((p + 1) % 2 == 0) = true := beq_iff_eq.mpr h0'
    rw [hb0, hb1]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    exact (dga_neg_neg A x).symm

private theorem negIfOdd_twice (A : DGAlg) (p : Int) (x : A.Carrier) :
    negIfOdd A p (negIfOdd A p x) = x := by
  unfold negIfOdd
  cases (p % 2 == 0)
  · simp only [Bool.false_eq_true, ite_false]; exact dga_neg_neg A x
  · simp only [ite_true]

private theorem negIfOdd_add_deg (A : DGAlg) (p q : Int) (x : A.Carrier) :
    negIfOdd A (p + q) x = negIfOdd A p (negIfOdd A q x) := by
  unfold negIfOdd
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have hbp : (p % 2 == 0) = true := beq_iff_eq.mpr hp
    have hbq : (q % 2 == 0) = true := beq_iff_eq.mpr hq
    have hbpq : ((p + q) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    rw [hbp, hbq, hbpq]
    simp only [ite_true]
  · have hbp : (p % 2 == 0) = true := beq_iff_eq.mpr hp
    have hbq : (q % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hbpq : ((p + q) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hbp, hbq, hbpq]
    simp only [Bool.false_eq_true, ite_false, ite_true]
  · have hbp : (p % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hbq : (q % 2 == 0) = true := beq_iff_eq.mpr hq
    have hbpq : ((p + q) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hbp, hbq, hbpq]
    simp only [Bool.false_eq_true, ite_false, ite_true]
  · have hbp : (p % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hbq : (q % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hbpq : ((p + q) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    rw [hbp, hbq, hbpq]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    exact (dga_neg_neg A x).symm

private theorem dga_leibniz_negIfOdd (A : DGAlg) (p : Int) (a b : A.Carrier) (ha : A.isDeg p a) :
    A.d (A.mul a b) = A.add (A.mul (A.d a) b) (negIfOdd A p (A.mul a (A.d b))) :=
  A.leibniz p a b ha

/-- Signed sum in `A.Carrier` for clean cancellation of multi-term coboundary identities. -/
private def dgaSignedSum (A : DGAlg) : List (Bool × A.Carrier) → A.Carrier
  | [] => A.zero
  | (true, x) :: xs => A.add x (dgaSignedSum A xs)
  | (false, x) :: xs => A.add (A.neg x) (dgaSignedSum A xs)

private theorem dgaSignedSum_cons_swap (A : DGAlg) (p q : Bool × A.Carrier)
    (l : List (Bool × A.Carrier)) :
    dgaSignedSum A (p :: q :: l) = dgaSignedSum A (q :: p :: l) := by
  rcases p with ⟨s1, x1⟩; rcases q with ⟨s2, x2⟩
  cases s1 <;> cases s2
  · show A.add (A.neg x1) (A.add (A.neg x2) (dgaSignedSum A l)) =
      A.add (A.neg x2) (A.add (A.neg x1) (dgaSignedSum A l))
    rw [← A.add_assoc, A.add_comm (A.neg x1) (A.neg x2), A.add_assoc]
  · show A.add (A.neg x1) (A.add x2 (dgaSignedSum A l)) =
      A.add x2 (A.add (A.neg x1) (dgaSignedSum A l))
    rw [← A.add_assoc, A.add_comm (A.neg x1) x2, A.add_assoc]
  · show A.add x1 (A.add (A.neg x2) (dgaSignedSum A l)) =
      A.add (A.neg x2) (A.add x1 (dgaSignedSum A l))
    rw [← A.add_assoc, A.add_comm x1 (A.neg x2), A.add_assoc]
  · show A.add x1 (A.add x2 (dgaSignedSum A l)) =
      A.add x2 (A.add x1 (dgaSignedSum A l))
    rw [← A.add_assoc, A.add_comm x1 x2, A.add_assoc]

private def listRemoveAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: listRemoveAt n xs

private def listGetAt {α : Type} (d : α) : Nat → List α → α
  | _, [] => d
  | 0, x :: _ => x
  | n + 1, _ :: xs => listGetAt d n xs

private theorem dgaSignedSum_moveAt (A : DGAlg) (k : Nat) (l : List (Bool × A.Carrier))
    (hk : k < l.length) :
    dgaSignedSum A l = dgaSignedSum A (listGetAt (true, A.zero) k l :: listRemoveAt k l) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => cases hk
    | cons _ _ => rfl
  | succ k ih =>
    cases l with
    | nil => cases hk
    | cons x xs =>
      have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
      have h1 : dgaSignedSum A (x :: xs) =
          dgaSignedSum A (x :: listGetAt (true, A.zero) k xs :: listRemoveAt k xs) := by
        rcases x with ⟨s, v⟩
        cases s with
        | true => exact congrArg (A.add v) (ih xs hk')
        | false => exact congrArg (A.add (A.neg v)) (ih xs hk')
      exact Eq.trans h1 (dgaSignedSum_cons_swap A x (listGetAt (true, A.zero) k xs) (listRemoveAt k xs))

private theorem dgaSignedSum_cancel (A : DGAlg) (x : A.Carrier) (l : List (Bool × A.Carrier)) :
    dgaSignedSum A ((true, x) :: (false, x) :: l) = dgaSignedSum A l := by
  show A.add x (A.add (A.neg x) (dgaSignedSum A l)) = dgaSignedSum A l
  rw [← A.add_assoc, dga_add_right_neg, A.zero_add]

private theorem dgaSignedSum_cancel' (A : DGAlg) (x : A.Carrier) (l : List (Bool × A.Carrier)) :
    dgaSignedSum A ((false, x) :: (true, x) :: l) = dgaSignedSum A l := by
  show A.add (A.neg x) (A.add x (dgaSignedSum A l)) = dgaSignedSum A l
  rw [← A.add_assoc, A.add_left_neg, A.zero_add]

/-! ## Section 3: Clause 2 — `D₂ ∘ D₁ = 0`, homotopy centrality of `ev₀`, and `H² = 0 → ev₀ = 0` -/

private theorem clause2_d2_d1_zero (A : DGAlg) (φ : CC2 A) (hcob : isCoboundary2 A φ) :
    isCocycle2 A φ := by
  rcases hcob with ⟨ψ, h0, h1, h2⟩
  have hψ1_neg : ∀ x, ψ.c1 (A.neg x) = A.neg (ψ.c1 x) := dga_add_map_neg A ψ.c1 ψ.c1_add
  have hψ1_zero : ψ.c1 A.zero = A.zero := dga_add_map_zero A ψ.c1 ψ.c1_add
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 0-ary: d(d(ψ₀)) = 0
    rw [h0]; exact A.d_d ψ.c0
  · -- 1-ary: (d(φ₁ a) + φ₁(d a)) - (a·φ₀ - φ₀·a) = 0
    intro p a ha
    rw [h0, h1 p a ha, h1 (p + 1) (A.d a) (A.isDeg_d p a ha)]
    unfold dgaSub
    rw [A.d_add, A.d_add, A.d_add, dga_d_neg, dga_d_neg, A.d_d, A.d_d, hψ1_zero]
    rw [negIfOdd_d, dga_leibniz_negIfOdd A p a ψ.c0 ha,
        dga_leibniz_negIfOdd A 1 ψ.c0 a ψ.c0_deg]
    rw [negIfOdd_add, negIfOdd_twice, negIfOdd_succ]
    -- Also simplify negIfOdd A 1 (mul ψ₀ (d a)) = neg (mul ψ₀ (d a))
    have hneg1 : negIfOdd A 1 (A.mul ψ.c0 (A.d a)) = A.neg (A.mul ψ.c0 (A.d a)) := rfl
    rw [hneg1, dga_neg_zero, dga_add_zero, dga_neg_add, dga_neg_add, dga_neg_neg, dga_neg_neg]
    -- Convert to dgaSignedSum (8 terms: 4 cancelling pairs!)
    have hsum : A.add
        (A.add
          (A.add (A.add A.zero (A.neg (A.d (ψ.c1 (A.d a)))))
            (A.add (A.add (negIfOdd A p (A.mul (A.d a) ψ.c0)) (A.mul a (A.d ψ.c0)))
              (A.add (A.mul ψ.c0 (A.d a)) (A.neg (A.mul (A.d ψ.c0) a)))))
          (A.add (A.d (ψ.c1 (A.d a)))
            (A.add (A.neg (negIfOdd A p (A.mul (A.d a) ψ.c0))) (A.neg (A.mul ψ.c0 (A.d a))))))
        (A.add (A.mul (A.d ψ.c0) a) (A.neg (A.mul a (A.d ψ.c0)))) =
      dgaSignedSum A
        [(false, A.d (ψ.c1 (A.d a))), (true, negIfOdd A p (A.mul (A.d a) ψ.c0)),
         (true, A.mul a (A.d ψ.c0)), (true, A.mul ψ.c0 (A.d a)),
         (false, A.mul (A.d ψ.c0) a), (true, A.d (ψ.c1 (A.d a))),
         (false, negIfOdd A p (A.mul (A.d a) ψ.c0)), (false, A.mul ψ.c0 (A.d a)),
         (true, A.mul (A.d ψ.c0) a), (false, A.mul a (A.d ψ.c0))] := by
      rw [A.zero_add]
      simp only [dgaSignedSum, dga_add_zero, A.add_assoc]
    rw [hsum]
    rw [dgaSignedSum_moveAt A 5 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel]
    rw [dgaSignedSum_moveAt A 4 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 5 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 2 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_cancel']
    rfl
  · -- 2-ary: (d(φ₂ a b) - φ₂(d a, b) - (-1)^p φ₂(a, d b)) - ((-1)^p a·φ₁ b - φ₁(a·b) + φ₁ a·b) = 0
    intro p q a b ha hb
    rw [h2 p q a b ha hb,
        h2 (p + 1) q (A.d a) b (A.isDeg_d p a ha) hb,
        h2 p (q + 1) a (A.d b) ha (A.isDeg_d q b hb),
        h1 q b hb, h1 (p + q) (A.mul a b) (A.isDeg_mul p q a b ha hb), h1 p a ha]
    unfold dgaSub
    -- Expand d on φ₂(a, b) and on ψ₁(a*b)
    rw [A.d_add, A.d_add, dga_d_neg,
        dga_leibniz_negIfOdd A p a (ψ.c1 b) ha,
        dga_leibniz_negIfOdd A p (ψ.c1 a) b (ψ.c1_deg p a ha),
        dga_leibniz_negIfOdd A p a b ha,
        ψ.c1_add]
    -- Expand negIfOdd and multiplications
    -- Expand negIfOdd, multiplications, and ψ₁ over negIfOdd
    have hψ1_nio : ∀ x, ψ.c1 (negIfOdd A p x) = negIfOdd A p (ψ.c1 x) := by
      intro x; unfold negIfOdd; cases (p % 2 == 0)
      · simp only [Bool.false_eq_true, ite_false]; exact hψ1_neg x
      · simp only [ite_true]
    rw [hψ1_nio]
    rw [A.mul_add, A.mul_add, A.mul_add, dga_mul_neg, dga_mul_neg,
        A.add_mul, A.add_mul, A.add_mul, dga_neg_mul, dga_neg_mul,
        negIfOdd_mul_right, negIfOdd_mul_left,
        negIfOdd_add, negIfOdd_add, negIfOdd_add, negIfOdd_add, negIfOdd_add,
        negIfOdd_neg, negIfOdd_neg, negIfOdd_neg,
        negIfOdd_add_deg,
        A.mul_assoc, A.mul_assoc, A.mul_assoc]
    simp only [dga_neg_add, dga_neg_neg]
    -- Convert to dgaSignedSum (24 terms = 12 cancelling pairs!)
    let t1 := A.mul (A.d a) (ψ.c1 b)
    let t2 := negIfOdd A p (A.mul a (A.d (ψ.c1 b)))
    let t3 := A.d (ψ.c1 (A.mul a b))
    let t4 := A.mul (A.d (ψ.c1 a)) b
    let t5 := negIfOdd A p (A.mul (ψ.c1 a) (A.d b))
    let t6 := ψ.c1 (A.mul (A.d a) b)
    let t7 := A.mul (ψ.c1 (A.d a)) b
    let t8 := negIfOdd A p (A.mul a (ψ.c1 (A.d b)))
    let t9 := negIfOdd A p (ψ.c1 (A.mul a (A.d b)))
    let t10 := negIfOdd A p (negIfOdd A q (A.mul a (A.mul b ψ.c0)))
    let t11 := negIfOdd A p (A.mul a (A.mul ψ.c0 b))
    let t12 := A.mul ψ.c0 (A.mul a b)
    have hsum :
        A.add
          (A.add
            (A.add
              (A.add (A.add (A.add t1 t2) (A.neg t3)) (A.add t4 t5))
              (A.add (A.neg t7) (A.add t6 (A.neg t1))))
            (A.add (A.neg t5) (A.add t9 (A.neg t8))))
          (A.add
            (A.add (A.add t12 (A.neg t11)) (A.add t7 (A.neg t4)))
            (A.add
              (A.add (A.add t3 (A.add (A.neg t9) (A.neg t6))) (A.add t10 (A.neg t12)))
              (A.add (A.add t11 (A.neg t10)) (A.add t8 (A.neg t2))))) =
        dgaSignedSum A
          [(true, t1), (true, t2), (false, t3), (true, t4), (true, t5),
           (false, t7), (true, t6), (false, t1),
           (false, t5), (true, t9), (false, t8),
           (true, t12), (false, t11), (true, t7), (false, t4),
           (true, t3), (false, t9), (false, t6), (true, t10), (false, t12),
           (true, t11), (false, t10), (true, t8), (false, t2)] := by
      simp only [dgaSignedSum, dga_add_zero, A.add_assoc]
    rw [hsum]
    rw [dgaSignedSum_moveAt A 7 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 21 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 12 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel]
    rw [dgaSignedSum_moveAt A 10 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 3 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 6 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel]
    rw [dgaSignedSum_moveAt A 6 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 4 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 7 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel]
    rw [dgaSignedSum_moveAt A 3 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 2 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel]
    rw [dgaSignedSum_cancel]
    rfl
  · -- 3-ary: a·φ₂(b, c) - φ₂(a·b, c) + φ₂(a, b·c) - φ₂(a, b)·c = 0
    intro p q r a b c ha hb hc
    rw [h2 q r b c hb hc,
        h2 (p + q) r (A.mul a b) c (A.isDeg_mul p q a b ha hb) hc,
        h2 p (q + r) a (A.mul b c) ha (A.isDeg_mul q r b c hb hc),
        h2 p q a b ha hb]
    unfold dgaSub
    rw [A.mul_add, A.mul_add, dga_mul_neg,
        A.add_mul, A.add_mul, dga_neg_mul,
        A.mul_assoc, A.mul_assoc, A.mul_assoc, A.mul_assoc,
        dga_neg_add, dga_neg_add, dga_neg_add, dga_neg_add, dga_neg_neg, dga_neg_neg]
    have hsum :
        A.add
          (A.add
            (A.add
              (A.add (A.add (A.mul a (A.mul b (ψ.c1 c))) (A.neg (A.mul a (ψ.c1 (A.mul b c)))))
                (A.mul a (A.mul (ψ.c1 b) c)))
              (A.add (A.neg (A.mul (ψ.c1 (A.mul a b)) c))
                (A.add (ψ.c1 (A.mul a (A.mul b c))) (A.neg (A.mul a (A.mul b (ψ.c1 c)))))))
            (A.add (A.add (A.mul a (ψ.c1 (A.mul b c))) (A.neg (ψ.c1 (A.mul a (A.mul b c)))))
              (A.mul (ψ.c1 a) (A.mul b c))))
          (A.add (A.neg (A.mul (ψ.c1 a) (A.mul b c)))
            (A.add (A.mul (ψ.c1 (A.mul a b)) c) (A.neg (A.mul a (A.mul (ψ.c1 b) c))))) =
      dgaSignedSum A
        [(true, A.mul a (A.mul b (ψ.c1 c))), (false, A.mul a (ψ.c1 (A.mul b c))),
         (true, A.mul a (A.mul (ψ.c1 b) c)), (false, A.mul (ψ.c1 (A.mul a b)) c),
         (true, ψ.c1 (A.mul a (A.mul b c))), (false, A.mul a (A.mul b (ψ.c1 c))),
         (true, A.mul a (ψ.c1 (A.mul b c))), (false, ψ.c1 (A.mul a (A.mul b c))),
         (true, A.mul (ψ.c1 a) (A.mul b c)), (false, A.mul (ψ.c1 a) (A.mul b c)),
         (true, A.mul (ψ.c1 (A.mul a b)) c), (false, A.mul a (A.mul (ψ.c1 b) c))] := by
      simp only [dgaSignedSum, dga_add_zero, A.add_assoc]
    rw [hsum]
    rw [dgaSignedSum_moveAt A 5 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 4 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel]
    rw [dgaSignedSum_moveAt A 7 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_moveAt A 5 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel]
    rw [dgaSignedSum_moveAt A 1 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [dgaSignedSum_cancel']
    rw [dgaSignedSum_cancel]
    rfl

private theorem clause2_ev0_homotopy_central (A : DGAlg) (φ : Z2HH A) (p : Int) (a : A.Carrier)
    (ha : A.isDeg p a) (hda : A.d a = A.zero) :
    dgaSub A (A.mul a φ.1.c0) (A.mul φ.1.c0 a) = A.d (φ.1.c1 a) := by
  have h := φ.2.2.1 p a ha
  have hc10 : φ.1.c1 A.zero = A.zero := dga_add_map_zero A φ.1.c1 φ.1.c1_add
  rw [hda, hc10, dga_add_zero] at h
  exact (dga_eq_of_sub_zero A _ _ h).symm

private theorem clause2_ev0_vanishes (A : DGAlg)
    (hH2 : ∀ x : H2Deg A, x = h2DegZero A) (c : HH2 A) :
    ev0 A c = h2DegZero A :=
  hH2 (ev0 A c)

/-! ## Section 4: Clause 3 — Concrete dg witnesses (`Z[ε]/(ε²)` and `Z`) -/

private theorem dualNum_H2Deg_zero (x : H2Deg dualNumDGA) : x = h2DegZero dualNumDGA := by
  induction x using Quot.ind with
  | _ z =>
    rcases z with ⟨v, hvdeg, hvd⟩
    have hv0 : v = (0, 0) := by
      cases hvdeg with
      | inl h20 => cases h20
      | inr hv => exact hv
    have heq : (⟨v, hvdeg, hvd⟩ : Z2Deg dualNumDGA) = ⟨(0, 0), Or.inr rfl, rfl⟩ :=
      Subtype.ext hv0
    exact congrArg (Quot.mk _) heq

private theorem dualNum_isCocycle2 : isCocycle2 dualNumDGA dualNumCocycle2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro p a _
    dsimp only [dgaSub, dualNumDGA, dualNumCocycle2]
    apply Prod.ext
    · simp only [Int.mul_zero, Int.zero_mul]; rfl
    · simp only [Int.mul_zero, Int.zero_mul]; rfl
  · intro p q a b _ _
    dsimp only [dgaSub, negIfOdd, dualNumDGA, dualNumCocycle2]
    cases (p % 2 == 0)
    · simp only [Bool.false_eq_true, ite_false, Int.mul_zero, Int.zero_mul]; rfl
    · simp only [ite_true, Int.mul_zero, Int.zero_mul]; rfl
  · intro p q r a b c _ _ _
    apply Prod.ext
    · show ((a.1 * (b.2 * c.2) + -((a.1 * b.2 + a.2 * b.1) * c.2)) + a.2 * (b.1 * c.2 + b.2 * c.1)) +
        -((a.2 * b.2) * c.1) = 0
      rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      omega
    · show ((a.1 * 0 + a.2 * (b.2 * c.2) + -0) + 0) + -((a.2 * b.2) * c.2 + 0 * c.1) = 0
      rw [Int.mul_zero, Int.zero_mul, Int.mul_assoc]
      omega

private theorem dualNum_not_coboundary : ¬ isCoboundary2 dualNumDGA dualNumCocycle2 := by
  rintro ⟨ψ, _, _, h2⟩
  have hε : dualNumDGA.isDeg 0 (0, 1) := Or.inl rfl
  have h := h2 0 0 (0, 1) (0, 1) hε hε
  have hψ0 : ψ.c1 (0, 0) = (0, 0) := dga_add_map_zero dualNumDGA ψ.c1 ψ.c1_add
  have h1 := congrArg Prod.fst h
  change (1 * 1 : Int) =
    (((0 : Int) * (ψ.c1 (0, 1)).1 + -((ψ.c1 (0 * 0, 0 * 1 + 1 * 0)).1)) + (ψ.c1 (0, 1)).1 * 0) at h1
  have h00 : ((0 : Int) * 0, (0 : Int) * 1 + 1 * 0) = (0, 0) := rfl
  rw [h00, hψ0, Int.zero_mul, Int.mul_zero] at h1
  cases h1

private theorem int_add_hom_eq (g : Int → Int) (hg : ∀ x y, g (x + y) = g x + g y) (x : Int) :
    g x = x * g 1 := by
  have hg0 : g 0 = 0 := by
    have h := hg 0 0
    rw [Int.zero_add] at h
    omega
  have hgneg : ∀ u, g (-u) = -g u := by
    intro u
    have h := hg (-u) u
    rw [Int.add_left_neg, hg0] at h
    omega
  have hnat : ∀ n : Nat, g (Int.ofNat n) = Int.ofNat n * g 1 := by
    intro n
    induction n with
    | zero =>
      change g 0 = 0 * g 1
      rw [Int.zero_mul]
      exact hg0
    | succ k ih =>
      have hsucc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      rw [hsucc, hg, ih, Int.add_mul, Int.one_mul]
  cases x with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hns : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [hns, hgneg, hnat (n + 1), Int.neg_mul]

private theorem intDGA_HH2_zero (φ : CC2 intDGA) (_hcoc : isCocycle2 intDGA φ) :
    isCoboundary2 intDGA φ := by
  let c : Int := φ.c2 (1 : Int) (1 : Int)
  let ψ : CC1 intDGA := {
    c0 := (0 : Int)
    c0_deg := Or.inr rfl
    c1 := fun (m : Int) => m * c
    c1_add := fun (a b : Int) => Int.add_mul a b c
    c1_deg := fun p (a : Int) ha => by
      cases ha with
      | inl hp => exact Or.inl hp
      | inr ha0 =>
        have ha0' : a = (0 : Int) := ha0
        rw [ha0', Int.zero_mul]
        exact Or.inr rfl
  }
  refine ⟨ψ, ?_, ?_, ?_⟩
  · -- φ.c0 = 0
    cases φ.c0_deg with
    | inl h20 => cases h20
    | inr h0 => exact h0
  · -- φ.c1 a = 0 for homogeneous a
    intro p a ha
    change Int at a
    have hdeg := φ.c1_deg p a ha
    have hc10 : φ.c1 (0 : Int) = (0 : Int) := dga_add_map_zero intDGA φ.c1 φ.c1_add
    have hlhs : φ.c1 a = (0 : Int) := by
      cases ha with
      | inl hp =>
        rw [hp] at hdeg
        cases hdeg with
        | inl h10 => cases h10
        | inr h0 => exact h0
      | inr ha0 => rw [ha0]; exact hc10
    rw [hlhs]
    dsimp only [dgaSub, negIfOdd, intDGA, ψ]
    rw [Int.zero_mul, Int.mul_zero, Int.zero_mul]
    cases (p % 2 == 0) <;> rfl
  · -- φ.c2 a b = a * (b * c) - (a * b) * c + (a * c) * b = a * b * c
    intro p q a b _ _
    change Int at a b
    let fR : Int → Int := fun y => φ.c2 a y
    let fL : Int → Int := fun x => φ.c2 x (1 : Int)
    have h1 : fR b = b * fR 1 :=
      int_add_hom_eq fR (fun y₁ y₂ => φ.c2_add_right a y₁ y₂) b
    have h2 : fL a = a * c :=
      int_add_hom_eq fL (fun x₁ x₂ => φ.c2_add_left x₁ x₂ (1 : Int)) a
    have h12 : fR 1 = fL a := rfl
    change fR b = (a * (b * c) + -((a * b) * c)) + (a * c) * b
    rw [h1, h12, h2, Int.mul_assoc, Int.add_right_neg, Int.zero_add, Int.mul_comm]

/-! ## Section 5: Clause 4 — Positive (`Ext¹ ≠ 0, Ext² = 0`) and negative (`Ext² ≠ 0`) witnesses -/

/-- Shifted additive category `C₁` modeling `Λ(ε)` with `|ε| = 1`:
`Hom X Y = Z` when `Y = X` or `Y = X + 1`, and `0` otherwise (`Ext¹ = Z ≠ 0`, `Ext² = 0`). -/
private def catExt1Nonzero : ShiftedAddCat where
  Obj := Int
  Hom X Y := { v : Int // (Y = X ∨ Y = X + 1) ∨ v = 0 }
  zero X Y := ⟨0, Or.inr rfl⟩
  add f g := ⟨f.1 + g.1, by
    cases f.2 with
    | inl h => exact Or.inl h
    | inr hf =>
      cases g.2 with
      | inl h => exact Or.inl h
      | inr hg => rw [hf, hg]; exact Or.inr rfl⟩
  neg f := ⟨-f.1, by
    cases f.2 with
    | inl h => exact Or.inl h
    | inr hf => rw [hf]; exact Or.inr rfl⟩
  add_assoc f g h := Subtype.ext (Int.add_assoc f.1 g.1 h.1)
  zero_add f := Subtype.ext (Int.zero_add f.1)
  add_comm f g := Subtype.ext (Int.add_comm f.1 g.1)
  add_left_neg f := Subtype.ext (Int.add_left_neg f.1)
  id X := ⟨1, Or.inl (Or.inl rfl)⟩
  comp {X Y Z} g f :=
    if h : Z = X ∨ Z = X + 1 then ⟨g.1 * f.1, Or.inl h⟩ else ⟨0, Or.inr rfl⟩
  comp_assoc {W X Y Z} h g f := by
    apply Subtype.ext
    rcases Decidable.em (Z = W ∨ Z = W + 1) with hWZ | hWZ
    · simp only [dif_pos hWZ]
      cases f.2 with
      | inr hf0 =>
        rcases Decidable.em (Y = W ∨ Y = W + 1) with hWY | hWY <;>
        rcases Decidable.em (Z = X ∨ Z = X + 1) with hXZ | hXZ <;>
        simp only [dite_true, dite_false, hWY, hXZ, hf0, Int.mul_zero]
      | inl hf =>
        cases g.2 with
        | inr hg0 =>
          rcases Decidable.em (Y = W ∨ Y = W + 1) with hWY | hWY <;>
          rcases Decidable.em (Z = X ∨ Z = X + 1) with hXZ | hXZ <;>
          simp only [dite_true, dite_false, hWY, hXZ, hg0, Int.mul_zero, Int.zero_mul]
        | inl hg =>
          cases h.2 with
          | inr hh0 =>
            rcases Decidable.em (Y = W ∨ Y = W + 1) with hWY | hWY <;>
            rcases Decidable.em (Z = X ∨ Z = X + 1) with hXZ | hXZ <;>
            simp only [dite_true, dite_false, hWY, hXZ, hh0, Int.zero_mul]
          | inl hh =>
            have hXZ : Z = X ∨ Z = X + 1 := by omega
            have hWY : Y = W ∨ Y = W + 1 := by omega
            simp only [dif_pos hXZ, dif_pos hWY, Int.mul_assoc]
    · simp only [dif_neg hWZ]
  id_comp {X Y} f := by
    apply Subtype.ext
    rcases Decidable.em (Y = X ∨ Y = X + 1) with h | h
    · simp only [dif_pos h, Int.one_mul]
    · simp only [dif_neg h]
      cases f.2 with
      | inl hf => exact absurd hf h
      | inr hf0 => exact hf0.symm
  comp_id {X Y} f := by
    apply Subtype.ext
    rcases Decidable.em (Y = X ∨ Y = X + 1) with h | h
    · simp only [dif_pos h, Int.mul_one]
    · simp only [dif_neg h]
      cases f.2 with
      | inl hf => exact absurd hf h
      | inr hf0 => exact hf0.symm
  comp_zero_left {X Y Z} f := by
    apply Subtype.ext
    rcases Decidable.em (Z = X ∨ Z = X + 1) with h | h
    · simp only [dif_pos h, Int.zero_mul]
    · simp only [dif_neg h]
  comp_zero_right {X Y Z} g := by
    apply Subtype.ext
    rcases Decidable.em (Z = X ∨ Z = X + 1) with h | h
    · simp only [dif_pos h, Int.mul_zero]
    · simp only [dif_neg h]
  comp_add_left {X Y Z} g₁ g₂ f := by
    apply Subtype.ext
    rcases Decidable.em (Z = X ∨ Z = X + 1) with h | h
    · simp only [dif_pos h, Int.add_mul]
    · simp only [dif_neg h]; rfl
  comp_add_right {X Y Z} g f₁ f₂ := by
    apply Subtype.ext
    rcases Decidable.em (Z = X ∨ Z = X + 1) with h | h
    · simp only [dif_pos h, Int.mul_add]
    · simp only [dif_neg h]; rfl
  shift n X := X + n
  shiftHom n {X Y} f := ⟨f.1, by
    cases f.2 with
    | inl h => exact Or.inl (by omega)
    | inr h0 => exact Or.inr h0⟩
  shiftHom_id _ _ := rfl
  shiftHom_comp n {X Y Z} g f := by
    apply Subtype.ext
    rcases Decidable.em (Z = X ∨ Z = X + 1) with h | h
    · have h' : Z + n = X + n ∨ Z + n = X + n + 1 := by omega
      simp only [dif_pos h, dif_pos h']
    · have h' : ¬(Z + n = X + n ∨ Z + n = X + n + 1) := by omega
      simp only [dif_neg h, dif_neg h']
  shiftHom_zero _ _ _ := rfl
  shift_vanish2 n F _ g := by
    apply Subtype.ext
    cases g.2 with
    | inl h => omega
    | inr h0 => exact h0

private theorem witness_positive_ext1 :
    ∃ (C₁ : ShiftedAddCat) (Heart₁ : C₁.Obj → Prop),
      (∀ F, Heart₁ F → ∀ f : C₁.Hom F (C₁.shift 2 F), f = C₁.zero F (C₁.shift 2 F)) ∧
      (∀ X, Nonempty (HeartSplitting C₁ Heart₁ X)) ∧
      (∃ (F : C₁.Obj) (e : C₁.Hom F (C₁.shift 1 F)),
        Heart₁ F ∧ e ≠ C₁.zero F (C₁.shift 1 F)) := by
  refine ⟨catExt1Nonzero, fun (X : Int) => X = (0 : Int), ?_, ?_, ?_⟩
  · intro (F : Int) _ f
    apply Subtype.ext
    cases f.2 with
    | inl h =>
      have h' : F + 2 = F ∨ F + 2 = F + 1 := h
      omega
    | inr h0 => exact h0
  · intro (X : Int)
    refine ⟨{
      summands := [(X, (0 : Int))]
      inHeart := fun i => by
        rcases i with ⟨k, hk⟩
        cases k with
        | zero => rfl
        | succ k => cases hk with | step hk' => cases hk'
      inc := fun i => ⟨1, Or.inl (Or.inl (by
        rcases i with ⟨k, hk⟩
        cases k with
        | zero => show X = (0 : Int) + X; omega
        | succ k => cases hk with | step hk' => cases hk'))⟩
      proj := fun i => ⟨1, Or.inl (Or.inl (by
        rcases i with ⟨k, hk⟩
        cases k with
        | zero => show (0 : Int) + X = X; omega
        | succ k => cases hk with | step hk' => cases hk'))⟩
      decomp := by
        apply Subtype.ext
        change (if h : X = X ∨ X = X + 1 then (⟨1 * 1, Or.inl h⟩ : catExt1Nonzero.Hom X X) else ⟨0, Or.inr rfl⟩).1 + 0 = 1
        rw [dif_pos (Or.inl rfl)]
        rfl
    }⟩
  · refine ⟨(0 : Int), ⟨1, Or.inl (Or.inr rfl)⟩, rfl, ?_⟩
    intro h
    have h1 := congrArg Subtype.val h
    cases h1

/-- Shifted additive category `C₂` with `Hom X Y = Z` (`Ext² ≠ 0`), carrying a nonzero `η : Id ⇒ [2]`. -/
private def catExt2Nonzero : ShiftedAddCat where
  Obj := Int
  Hom _ _ := Int
  zero _ _ := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  id _ := 1
  comp := (· * ·)
  comp_assoc := Int.mul_assoc
  id_comp := Int.one_mul
  comp_id := Int.mul_one
  comp_zero_left := Int.zero_mul
  comp_zero_right := Int.mul_zero
  comp_add_left := Int.add_mul
  comp_add_right := Int.mul_add
  shift n X := X + n
  shiftHom _ {_ _} f := f
  shiftHom_id _ _ := rfl
  shiftHom_comp _ {_ _ _} _ _ := rfl
  shiftHom_zero _ _ _ := rfl
  shift_vanish2 _ _ h g := h g

private theorem witness_negative_ext2 :
    ∃ (C₂ : ShiftedAddCat) (Heart₂ : C₂.Obj → Prop),
      (∀ X, Nonempty (HeartSplitting C₂ Heart₂ X)) ∧
      (∃ (η : NatShift2 C₂) (X : C₂.Obj), η.comp X ≠ C₂.zero X (C₂.shift 2 X)) := by
  refine ⟨catExt2Nonzero, fun (X : Int) => X = (0 : Int), ?_, ?_⟩
  · intro (X : Int)
    refine ⟨{
      summands := [(X, (0 : Int))]
      inHeart := fun i => by
        rcases i with ⟨k, hk⟩
        cases k with
        | zero => rfl
        | succ k => cases hk with | step hk' => cases hk'
      inc := fun _ => (1 : Int)
      proj := fun _ => (1 : Int)
      decomp := rfl
    }⟩
  · refine ⟨{
      comp := fun _ => (1 : Int)
      naturality := fun f => Eq.trans (Int.one_mul f) (Int.mul_one f).symm
    }, (0 : Int), ?_⟩
    intro h
    cases h

/-! ## Section 6: Assembly of `OMA.S_mo_483186.main` -/

theorem main_proof :
    (∀ (C : ShiftedAddCat) (Heart : C.Obj → Prop),
      (∀ F, Heart F → ∀ f : C.Hom F (C.shift 2 F), f = C.zero F (C.shift 2 F)) →
      (∀ X, Nonempty (HeartSplitting C Heart X)) →
      ∀ (η : NatShift2 C) (X : C.Obj), η.comp X = C.zero X (C.shift 2 X)) ∧
    ((∀ (A : DGAlg) (φ : CC2 A), isCoboundary2 A φ → isCocycle2 A φ) ∧
     (∀ (A : DGAlg) (φ : Z2HH A) (p : Int) (a : A.Carrier),
       A.isDeg p a → A.d a = A.zero →
       dgaSub A (A.mul a φ.1.c0) (A.mul φ.1.c0 a) = A.d (φ.1.c1 a)) ∧
     (∀ (A : DGAlg), (∀ x : H2Deg A, x = h2DegZero A) →
       ∀ c : HH2 A, ev0 A c = h2DegZero A)) ∧
    ((∀ x : H2Deg dualNumDGA, x = h2DegZero dualNumDGA) ∧
     isCocycle2 dualNumDGA dualNumCocycle2 ∧
     ¬ isCoboundary2 dualNumDGA dualNumCocycle2 ∧
     (∀ φ : CC2 intDGA, isCocycle2 intDGA φ → isCoboundary2 intDGA φ)) ∧
    ((∃ (C₁ : ShiftedAddCat) (Heart₁ : C₁.Obj → Prop),
        (∀ F, Heart₁ F → ∀ f : C₁.Hom F (C₁.shift 2 F), f = C₁.zero F (C₁.shift 2 F)) ∧
        (∀ X, Nonempty (HeartSplitting C₁ Heart₁ X)) ∧
        (∃ (F : C₁.Obj) (e : C₁.Hom F (C₁.shift 1 F)),
          Heart₁ F ∧ e ≠ C₁.zero F (C₁.shift 1 F))) ∧
     (∃ (C₂ : ShiftedAddCat) (Heart₂ : C₂.Obj → Prop),
        (∀ X, Nonempty (HeartSplitting C₂ Heart₂ X)) ∧
        (∃ (η : NatShift2 C₂) (X : C₂.Obj), η.comp X ≠ C₂.zero X (C₂.shift 2 X)))) :=
  ⟨clause1_derived_vanishing,
   ⟨clause2_d2_d1_zero, clause2_ev0_homotopy_central, clause2_ev0_vanishes⟩,
   ⟨dualNum_H2Deg_zero, dualNum_isCocycle2, dualNum_not_coboundary, intDGA_HH2_zero⟩,
   ⟨witness_positive_ext1, witness_negative_ext2⟩⟩

end OMA.S_mo_483186.Proof

theorem OMA.solution : type_of% @OMA.S_mo_483186.main :=
  OMA.S_mo_483186.Proof.main_proof
