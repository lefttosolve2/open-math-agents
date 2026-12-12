import OMAStatements.S_mo_487570

namespace OMA.P_mo_487570

open OMA.S_mo_487570

universe u

/-! ## Helper Lemmas for Additive Maps and Cohomology -/

private theorem add_map_zero {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hadd 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem add_map_neg {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h := hadd (-x) x
  rw [neg_add_cancel, add_map_zero f hadd] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem add_map_sub {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y) (x y : A) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hadd, add_map_neg f hadd, ← sub_eq_add_neg]

private theorem add_sub_add_comm {G : Type u} [AddCommGroup G] (x₁ x₂ y₁ y₂ : G) :
    (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]

private theorem neg_eq_neg_add_sub {G : Type u} [AddCommGroup G] (u v : G) :
    -v = -u + (u - v) := by
  rw [sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]

private theorem cohomologyMap_id {R : Type u} [Ring R] (C : CochainComplex R) (k : Int)
    (q : Cohomology C k) : cohomologyMap (CochainMap.id C) k q = q := by
  induction q using Quot.ind with
  | _ _ => rfl

private theorem cohomologyMap_comp {R : Type u} [Ring R] {C D E : CochainComplex R}
    (g : CochainMap D E) (f : CochainMap C D) (k : Int) (q : Cohomology C k) :
    cohomologyMap (g.comp f) k q = cohomologyMap g k (cohomologyMap f k q) := by
  induction q using Quot.ind with
  | _ _ => rfl

private theorem cohomologyMap_homotopic_succ {R : Type u} [Ring R] {C D : CochainComplex R}
    {f g : CochainMap C D} (h : ChainHomotopy f g) (j : Int) (q : Cohomology C (j + 1)) :
    cohomologyMap f (j + 1) q = cohomologyMap g (j + 1) q := by
  induction q using Quot.ind with
  | _ x =>
    refine Quot.sound ⟨j, rfl, h.hom j x.val, ?_⟩
    dsimp only
    have heq := h.homotopy_eq j x.val
    rw [x.property, add_map_zero (h.hom (j + 1)) (h.hom_add (j + 1)), add_zero] at heq
    exact heq.symm

private theorem cohomologyMap_homotopic {R : Type u} [Ring R] {C D : CochainComplex R}
    {f g : CochainMap C D} (h : ChainHomotopy f g) (k : Int) (q : Cohomology C k) :
    cohomologyMap f k q = cohomologyMap g k q := by
  have hk : (k - 1) + 1 = k := Int.sub_add_cancel k 1
  generalize k - 1 = j at hk
  subst hk
  exact cohomologyMap_homotopic_succ h j q

/-! ## Part 2: Levelwise Chain Homotopy Equivalences Are Quasi-Isomorphisms -/

private theorem chainHomotopyEquiv_isQuasiIso {R : Type u} [Ring R] {C D : CochainComplex R}
    {f : CochainMap C D} (hf : IsChainHomotopyEquiv f) : IsQuasiIso f := by
  rcases hf with ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩
  intro k
  have hgf : ∀ q : Cohomology C k, cohomologyMap g k (cohomologyMap f k q) = q := fun q => by
    rw [← cohomologyMap_comp, cohomologyMap_homotopic h₁, cohomologyMap_id]
  have hfg : ∀ q : Cohomology D k, cohomologyMap f k (cohomologyMap g k q) = q := fun q => by
    rw [← cohomologyMap_comp, cohomologyMap_homotopic h₂, cohomologyMap_id]
  exact ⟨fun q₁ q₂ hq => by rw [← hgf q₁, ← hgf q₂, hq],
         fun q => ⟨cohomologyMap g k q, hfg q⟩⟩

private theorem part2 (A : InvRingSys.{u}) (K M : InvComplex A) (ψ : InvComplexMap K M)
    (hψ : IsLevelwiseHomotopyEquiv ψ) : IsInvQuasiIso ψ :=
  fun n => chainHomotopyEquiv_isQuasiIso (hψ n)

/-! ## Part 1: Stacks Project 091F Surjective Replacement -/

private abbrev prod3AddCommGroup {X Y Z : Type u}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] : AddCommGroup (X × Y × Z) where
  zero := (0, 0, 0)
  add a b := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  neg a := (-a.1, -a.2.1, -a.2.2)
  sub a b := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))
  zero_add _ := Prod.ext (zero_add _) (Prod.ext (zero_add _) (zero_add _))
  add_zero _ := Prod.ext (add_zero _) (Prod.ext (add_zero _) (add_zero _))
  add_comm _ _ := Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))
  neg_add_cancel _ := Prod.ext (neg_add_cancel _) (Prod.ext (neg_add_cancel _) (neg_add_cancel _))
  sub_eq_add_neg _ _ := Prod.ext (sub_eq_add_neg _ _) (Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _))
  nsmul n a := (n • a.1, n • a.2.1, n • a.2.2)
  nsmul_zero _ := Prod.ext (zero_nsmul _) (Prod.ext (zero_nsmul _) (zero_nsmul _))
  nsmul_succ _ _ := Prod.ext (succ_nsmul _ _) (Prod.ext (succ_nsmul _ _) (succ_nsmul _ _))
  zsmul n a := (n • a.1, n • a.2.1, n • a.2.2)
  zsmul_zero' _ := Prod.ext (zero_zsmul _) (Prod.ext (zero_zsmul _) (zero_zsmul _))
  zsmul_succ' n a := Prod.ext (SubNegMonoid.zsmul_succ' n a.1)
    (Prod.ext (SubNegMonoid.zsmul_succ' n a.2.1) (SubNegMonoid.zsmul_succ' n a.2.2))
  zsmul_neg' n a := Prod.ext (SubNegMonoid.zsmul_neg' n a.1)
    (Prod.ext (SubNegMonoid.zsmul_neg' n a.2.1) (SubNegMonoid.zsmul_neg' n a.2.2))

private abbrev prod3Module {R S : Type u} [Ring R] [Ring S] (ρ : R →+* S)
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module S Y] [Module S Z] :
    letI : AddCommGroup (X × Y × Z) := prod3AddCommGroup
    Module R (X × Y × Z) :=
  letI : AddCommGroup (X × Y × Z) := prod3AddCommGroup
  { smul := fun r a => (r • a.1, (ρ r) • a.2.1, (ρ r) • a.2.2)
    one_smul := fun a => Prod.ext (one_smul R a.1)
      (Prod.ext (by change (ρ 1) • a.2.1 = a.2.1; rw [map_one, one_smul])
                (by change (ρ 1) • a.2.2 = a.2.2; rw [map_one, one_smul]))
    mul_smul := fun r₁ r₂ a => Prod.ext (mul_smul r₁ r₂ a.1)
      (Prod.ext (by change (ρ (r₁ * r₂)) • a.2.1 = (ρ r₁) • (ρ r₂) • a.2.1; rw [map_mul, mul_smul])
                (by change (ρ (r₁ * r₂)) • a.2.2 = (ρ r₁) • (ρ r₂) • a.2.2; rw [map_mul, mul_smul]))
    smul_zero := fun r => Prod.ext (smul_zero r)
      (Prod.ext (smul_zero (ρ r)) (smul_zero (ρ r)))
    smul_add := fun r a b => Prod.ext (smul_add r a.1 b.1)
      (Prod.ext (smul_add (ρ r) a.2.1 b.2.1) (smul_add (ρ r) a.2.2 b.2.2))
    add_smul := fun r₁ r₂ a => Prod.ext (add_smul r₁ r₂ a.1)
      (Prod.ext (by change (ρ (r₁ + r₂)) • a.2.1 = (ρ r₁) • a.2.1 + (ρ r₂) • a.2.1; rw [map_add, add_smul])
                (by change (ρ (r₁ + r₂)) • a.2.2 = (ρ r₁) • a.2.2 + (ρ r₂) • a.2.2; rw [map_add, add_smul]))
    zero_smul := fun a => Prod.ext (zero_smul R a.1)
      (Prod.ext (by change (ρ 0) • a.2.1 = 0; rw [map_zero, zero_smul])
                (by change (ρ 0) • a.2.2 = 0; rw [map_zero, zero_smul])) }

private def eqCast {α : Type} {P : α → Type u} {a b : α} (h : a = b) (x : P a) : P b :=
  h ▸ x

private theorem eqCast_add {α : Type} {P : α → Type u} [∀ i, AddCommGroup (P i)]
    {a b : α} (h : a = b) (x y : P a) : eqCast h (x + y) = eqCast h x + eqCast h y := by
  subst h; rfl

private theorem eqCast_neg {α : Type} {P : α → Type u} [∀ i, AddCommGroup (P i)]
    {a b : α} (h : a = b) (x : P a) : eqCast h (-x) = -eqCast h x := by
  subst h; rfl

private theorem eqCast_zero {α : Type} {P : α → Type u} [∀ i, AddCommGroup (P i)]
    {a b : α} (h : a = b) : eqCast h (0 : P a) = (0 : P b) := by
  subst h; rfl

private theorem eqCast_smul {R : Type u} [Ring R] {α : Type} {P : α → Type u}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    {a b : α} (h : a = b) (r : R) (x : P a) : eqCast h (r • x) = r • eqCast h x := by
  subst h; rfl

private theorem eqCast_symm_apply {α : Type} {P : α → Type u}
    {a b : α} (h : a = b) (x : P a) : eqCast h.symm (eqCast h x) = x := by
  subst h; rfl

private theorem d_eqCast_gen {R : Type u} [Ring R] (C : CochainComplex R) {j k : Int}
    (h : j + 1 = k) (x : C.obj j) :
    C.d k (eqCast h (C.d j x)) = 0 := by
  subst h; exact C.d_comp_d j x

private theorem d_eqCast_sub_add {R : Type u} [Ring R] (C : CochainComplex R) (k : Int)
    (x : C.obj (k - 1)) :
    C.d k (eqCast (Int.sub_add_cancel k 1) (C.d (k - 1) x)) = 0 :=
  d_eqCast_gen C (Int.sub_add_cancel k 1) x

private theorem d_eqCast_gen2 {R : Type u} [Ring R] (C : CochainComplex R) {j k : Int}
    (h : j = k) (h' : j + 1 = k + 1) (y : C.obj j) :
    eqCast h' (C.d j y) = C.d k (eqCast h y) := by
  subst h; rfl

private theorem d_eqCast_add_sub {R : Type u} [Ring R] (C : CochainComplex R) (k : Int)
    (y : C.obj ((k + 1) - 1)) :
    eqCast (Int.sub_add_cancel (k + 1) 1) (C.d ((k + 1) - 1) y) =
      C.d k (eqCast (Int.add_sub_cancel k 1) y) :=
  d_eqCast_gen2 C (Int.add_sub_cancel k 1) (Int.sub_add_cancel (k + 1) 1) y

/-- Inductive step data for the Stacks Project 091F replacement at level `n`. -/
private structure RepStep {A : InvRingSys.{u}} (K : InvComplex A) (n : Nat) where
  complex : CochainComplex (A.ring n)
  inc : CochainMap (K.level n) complex
  htpyEquiv : IsChainHomotopyEquiv inc

private def zeroHomotopy {R : Type u} [Ring R] (C : CochainComplex R) :
    ChainHomotopy (CochainMap.id C) (CochainMap.id C) where
  hom _ _ := 0
  hom_add _ _ _ := (add_zero 0).symm
  hom_smul _ r _ := (smul_zero r).symm
  homotopy_eq k x := by
    change x - x = C.d k 0 + 0
    rw [sub_self, add_zero, add_map_zero (C.d k) (C.d_add k)]

/-- Step from level `n` to level `n + 1`: $M_{n+1} = K_{n+1} \oplus C(\mathrm{id}_{M_n[-1]})$. -/
private def nextComplex {A : InvRingSys.{u}} (K : InvComplex A) (n : Nat)
    (Mn : CochainComplex (A.ring n)) : CochainComplex (A.ring (n + 1)) where
  obj k := (K.level (n + 1)).obj k × Mn.obj k × Mn.obj (k - 1)
  addCommGroup _ := prod3AddCommGroup
  module _ := prod3Module (A.map n)
  d k a :=
    ( (K.level (n + 1)).d k a.1,
      Mn.d k a.2.1,
      eqCast (Int.add_sub_cancel k 1).symm
        (a.2.1 - eqCast (Int.sub_add_cancel k 1) (Mn.d (k - 1) a.2.2)) )
  d_add k a b := Prod.ext ((K.level (n + 1)).d_add k a.1 b.1) (Prod.ext (Mn.d_add k a.2.1 b.2.1) (by
    change eqCast (Int.add_sub_cancel k 1).symm
        ((a.2.1 + b.2.1) - eqCast (Int.sub_add_cancel k 1) (Mn.d (k - 1) (a.2.2 + b.2.2))) =
      eqCast (Int.add_sub_cancel k 1).symm
        (a.2.1 - eqCast (Int.sub_add_cancel k 1) (Mn.d (k - 1) a.2.2)) +
      eqCast (Int.add_sub_cancel k 1).symm
        (b.2.1 - eqCast (Int.sub_add_cancel k 1) (Mn.d (k - 1) b.2.2))
    rw [Mn.d_add, eqCast_add (Int.sub_add_cancel k 1), ← eqCast_add (Int.add_sub_cancel k 1).symm]
    congr 1
    exact add_sub_add_comm _ _ _ _))
  d_smul k r a := Prod.ext ((K.level (n + 1)).d_smul k r a.1)
    (Prod.ext (Mn.d_smul k (A.map n r) a.2.1) (by
      change eqCast (Int.add_sub_cancel k 1).symm
          ((A.map n r) • a.2.1 - eqCast (Int.sub_add_cancel k 1) (Mn.d (k - 1) ((A.map n r) • a.2.2))) =
        (A.map n r) • eqCast (Int.add_sub_cancel k 1).symm
          (a.2.1 - eqCast (Int.sub_add_cancel k 1) (Mn.d (k - 1) a.2.2))
      rw [Mn.d_smul, eqCast_smul, ← smul_sub, eqCast_smul]))
  d_comp_d k a := Prod.ext ((K.level (n + 1)).d_comp_d k a.1)
    (Prod.ext (Mn.d_comp_d k a.2.1) (by
      change eqCast (Int.add_sub_cancel (k + 1) 1).symm
          (Mn.d k a.2.1 - eqCast (Int.sub_add_cancel (k + 1) 1)
            (Mn.d ((k + 1) - 1)
              (eqCast (Int.add_sub_cancel k 1).symm
                (a.2.1 - eqCast (Int.sub_add_cancel k 1) (Mn.d (k - 1) a.2.2))))) = 0
      rw [d_eqCast_add_sub, eqCast_symm_apply, add_map_sub (Mn.d k) (Mn.d_add k),
          d_eqCast_sub_add, sub_zero, sub_self, eqCast_zero]))

private def nextInc {A : InvRingSys.{u}} (K : InvComplex A) (n : Nat)
    (Mn : CochainComplex (A.ring n)) :
    CochainMap (K.level (n + 1)) (nextComplex K n Mn) where
  map _ z := (z, 0, 0)
  map_add _ _ _ := Prod.ext rfl (Prod.ext (add_zero 0).symm (add_zero 0).symm)
  map_smul _ r _ := Prod.ext rfl (Prod.ext (smul_zero (A.map n r)).symm (smul_zero (A.map n r)).symm)
  comm k z := Prod.ext rfl (Prod.ext (add_map_zero (Mn.d k) (Mn.d_add k)) (by
    change eqCast (Int.add_sub_cancel k 1).symm
        ((0 : Mn.obj k) - eqCast (Int.sub_add_cancel k 1) (Mn.d (k - 1) 0)) = 0
    rw [add_map_zero (Mn.d (k - 1)) (Mn.d_add (k - 1)), eqCast_zero, sub_zero, eqCast_zero]))

private def nextProj {A : InvRingSys.{u}} (K : InvComplex A) (n : Nat)
    (Mn : CochainComplex (A.ring n)) :
    CochainMap (nextComplex K n Mn) (K.level (n + 1)) where
  map _ a := a.1
  map_add _ _ _ := rfl
  map_smul _ _ _ := rfl
  comm _ _ := rfl

private def nextHtpy {A : InvRingSys.{u}} (K : InvComplex A) (n : Nat)
    (Mn : CochainComplex (A.ring n)) :
    ChainHomotopy ((nextInc K n Mn).comp (nextProj K n Mn))
      (CochainMap.id (nextComplex K n Mn)) where
  hom k a := (0, -eqCast (Int.add_sub_cancel k 1) a.2.2, 0)
  hom_add k a b := Prod.ext (add_zero 0).symm
    (Prod.ext (by
      change -eqCast (Int.add_sub_cancel k 1) (a.2.2 + b.2.2) =
        -eqCast (Int.add_sub_cancel k 1) a.2.2 + -eqCast (Int.add_sub_cancel k 1) b.2.2
      rw [eqCast_add, neg_add]) (add_zero 0).symm)
  hom_smul k r a := Prod.ext (smul_zero r).symm
    (Prod.ext (by
      change -eqCast (Int.add_sub_cancel k 1) ((A.map n r) • a.2.2) =
        (A.map n r) • (-eqCast (Int.add_sub_cancel k 1) a.2.2)
      rw [eqCast_smul, smul_neg]) (smul_zero (A.map n r)).symm)
  homotopy_eq k a := Prod.ext (by
      change a.1 - a.1 = (K.level (n + 1)).d k 0 + 0
      rw [sub_self, add_zero, add_map_zero ((K.level (n + 1)).d k) ((K.level (n + 1)).d_add k)])
    (Prod.ext (by
      change (0 : Mn.obj (k + 1)) - a.2.1 =
        Mn.d k (-eqCast (Int.add_sub_cancel k 1) a.2.2) +
        -eqCast (Int.add_sub_cancel (k + 1) 1)
          (eqCast (Int.add_sub_cancel (k + 1) 1).symm
            (a.2.1 - eqCast (Int.sub_add_cancel (k + 1) 1) (Mn.d ((k + 1) - 1) a.2.2)))
      rw [eqCast_symm_apply, d_eqCast_add_sub, add_map_neg (Mn.d k) (Mn.d_add k),
          zero_sub, neg_sub]
      exact neg_eq_neg_add_sub _ _)
      (by
        change (0 : Mn.obj ((k + 1) - 1)) - a.2.2 =
          eqCast (Int.add_sub_cancel k 1).symm
            (-eqCast (Int.add_sub_cancel k 1) a.2.2 -
              eqCast (Int.sub_add_cancel k 1) (Mn.d (k - 1) 0)) + 0
        rw [add_zero, add_map_zero (Mn.d (k - 1)) (Mn.d_add (k - 1)), eqCast_zero,
            sub_zero, eqCast_neg, eqCast_symm_apply, zero_sub]))

private def buildStep {A : InvRingSys.{u}} (K : InvComplex A) : (n : Nat) → RepStep K n
  | 0 =>
    { complex := K.level 0
      inc := CochainMap.id (K.level 0)
      htpyEquiv := ⟨CochainMap.id (K.level 0),
        ⟨zeroHomotopy (K.level 0)⟩, ⟨zeroHomotopy (K.level 0)⟩⟩ }
  | n + 1 =>
    let prev := buildStep K n
    { complex := nextComplex K n prev.complex
      inc := nextInc K n prev.complex
      htpyEquiv := ⟨nextProj K n prev.complex,
        ⟨{ hom := fun _ _ => 0
           hom_add := fun _ _ _ => (add_zero 0).symm
           hom_smul := fun _ r _ => (smul_zero r).symm
           homotopy_eq := fun k x => by
             change x - x = (K.level (n + 1)).d k 0 + 0
             rw [sub_self, add_zero,
                 add_map_zero ((K.level (n + 1)).d k) ((K.level (n + 1)).d_add k)] }⟩,
        ⟨nextHtpy K n prev.complex⟩⟩ }

private def repInvComplex {A : InvRingSys.{u}} (K : InvComplex A) : InvComplex A where
  level n := (buildStep K n).complex
  trans n k a := (buildStep K n).inc.map k (K.trans n k a.1) + a.2.1
  trans_add n k a b := by
    change (buildStep K n).inc.map k (K.trans n k (a.1 + b.1)) + (a.2.1 + b.2.1) = _
    rw [K.trans_add, (buildStep K n).inc.map_add, add_add_add_comm]
  trans_smul n k r a := by
    change (buildStep K n).inc.map k (K.trans n k (r • a.1)) + (A.map n r) • a.2.1 = _
    rw [K.trans_smul, (buildStep K n).inc.map_smul, ← smul_add]
  trans_d n k a := by
    change (buildStep K n).complex.d k ((buildStep K n).inc.map k (K.trans n k a.1) + a.2.1) =
      (buildStep K n).inc.map (k + 1) (K.trans n (k + 1) ((K.level (n + 1)).d k a.1)) +
        (buildStep K n).complex.d k a.2.1
    rw [(buildStep K n).complex.d_add, (buildStep K n).inc.comm, K.trans_d]

private def repInvMap {A : InvRingSys.{u}} (K : InvComplex A) :
    InvComplexMap K (repInvComplex K) where
  level n := (buildStep K n).inc
  comm_trans n k z := by
    change (buildStep K n).inc.map k (K.trans n k z) + 0 =
      (buildStep K n).inc.map k (K.trans n k z)
    exact add_zero _

private theorem repInvComplex_surjective {A : InvRingSys.{u}} (K : InvComplex A) :
    (repInvComplex K).IsSurjective := by
  intro n k m
  dsimp only [repInvComplex] at m ⊢
  refine ⟨(0, m, 0), ?_⟩
  change (buildStep K n).inc.map k (K.trans n k 0) + m = m
  rw [add_map_zero (K.trans n k) (K.trans_add n k),
      add_map_zero ((buildStep K n).inc.map k) ((buildStep K n).inc.map_add k),
      zero_add]

private theorem part1 (A : InvRingSys.{u}) (K : InvComplex A) :
    ∃ (M : InvComplex A) (ψ : InvComplexMap K M),
      M.IsSurjective ∧ IsLevelwiseHomotopyEquiv ψ ∧ IsInvQuasiIso ψ :=
  ⟨repInvComplex K, repInvMap K, repInvComplex_surjective K,
   fun n => (buildStep K n).htpyEquiv,
   part2 A K (repInvComplex K) (repInvMap K) (fun n => (buildStep K n).htpyEquiv)⟩

/-! ## Part 3: Obstruction in $K(\mathcal{A}^{\omega^{\mathrm{op}}})$ -/

private abbrev punitAddCommGroup : AddCommGroup PUnit where
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  sub _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  sub_eq_add_neg _ _ := rfl
  nsmul _ _ := PUnit.unit
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul _ _ := PUnit.unit
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private abbrev punitIntModule :
    letI : AddCommGroup PUnit := punitAddCommGroup
    Module Int PUnit :=
  letI : AddCommGroup PUnit := punitAddCommGroup
  { smul := fun _ _ => PUnit.unit
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl
    smul_zero := fun _ => rfl
    smul_add := fun _ _ _ => rfl
    add_smul := fun _ _ _ => rfl
    zero_smul := fun _ => rfl }

private def zeroIntComplex : CochainComplex Int where
  obj _ := PUnit
  addCommGroup _ := punitAddCommGroup
  module _ := punitIntModule
  d _ _ := PUnit.unit
  d_add _ _ _ := rfl
  d_smul _ _ _ := rfl
  d_comp_d _ _ := rfl

private def SpikeObj : Int → Type
  | Int.ofNat 0 => Int
  | Int.ofNat (_ + 1) => PUnit
  | Int.negSucc _ => PUnit

private abbrev spikeAddCommGroup : (k : Int) → AddCommGroup (SpikeObj k)
  | Int.ofNat 0 => (inferInstance : AddCommGroup Int)
  | Int.ofNat (_ + 1) => punitAddCommGroup
  | Int.negSucc _ => punitAddCommGroup

private abbrev spikeModule : (k : Int) →
    letI : AddCommGroup (SpikeObj k) := spikeAddCommGroup k
    Module Int (SpikeObj k)
  | Int.ofNat 0 => (inferInstance : Module Int Int)
  | Int.ofNat (_ + 1) => punitIntModule
  | Int.negSucc _ => punitIntModule

private def spikeZero : (k : Int) → SpikeObj k
  | Int.ofNat 0 => (0 : Int)
  | Int.ofNat (_ + 1) => PUnit.unit
  | Int.negSucc _ => PUnit.unit

private def spikeLevel0 : CochainComplex Int where
  obj := SpikeObj
  addCommGroup := spikeAddCommGroup
  module := spikeModule
  d k _ := spikeZero (k + 1)
  d_add k _ _ := by
    generalize k + 1 = m
    cases m with
    | ofNat n => cases n <;> rfl
    | negSucc _ => rfl
  d_smul k r _ := by
    generalize k + 1 = m
    cases m with
    | ofNat n =>
      cases n with
      | zero => exact (mul_zero r).symm
      | succ _ => rfl
    | negSucc _ => rfl
  d_comp_d k _ := by
    generalize k + 1 + 1 = m
    cases m with
    | ofNat n => cases n <;> rfl
    | negSucc _ => rfl

private def spikeInvComplex : InvComplex constIntRingSys where
  level
    | 0 => spikeLevel0
    | _ + 1 => zeroIntComplex
  trans
    | 0, k, _ => spikeZero k
    | _ + 1, _, _ => PUnit.unit
  trans_add
    | 0, k, _, _ => by
      cases k with
      | ofNat n => cases n <;> rfl
      | negSucc _ => rfl
    | _ + 1, _, _, _ => rfl
  trans_smul
    | 0, k, r, _ => by
      cases k with
      | ofNat n =>
        cases n with
        | zero => exact (mul_zero r).symm
        | succ _ => rfl
      | negSucc _ => rfl
    | _ + 1, _, _, _ => rfl
  trans_d
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl

private theorem spike_not_homotopyEquiv_surjective
    (M : InvComplex constIntRingSys) (φ : InvComplexMap spikeInvComplex M)
    (hM : M.IsSurjective) : ¬ IsInvHomotopyEquiv φ := by
  rintro ⟨g, ⟨h⟩, _⟩
  rcases hM 0 0 ((φ.level 0).map 0 (1 : Int)) with ⟨m₁, hm₁⟩
  have hcomm := g.comm_trans 0 0 m₁
  rw [hm₁] at hcomm
  have hgf : ((g.comp φ).level 0).map 0 (1 : Int) = (0 : Int) := hcomm.symm
  have heq := (h.level 0).homotopy_eq (-1) (show (spikeInvComplex.level 0).obj (-1 + 1) from (1 : Int))
  have h1 : (show Int from ((g.comp φ).level 0).map 0 (1 : Int)) - (1 : Int) =
    (0 : Int) + (show Int from (h.level 0).hom 0 PUnit.unit) := heq
  have h0 : (h.level 0).hom 0 PUnit.unit = (0 : Int) :=
    add_map_zero ((h.level 0).hom 0) ((h.level 0).hom_add 0)
  rw [hgf, h0] at h1
  exact absurd h1 (by decide)

private theorem mainProof :
    (∀ (A : InvRingSys.{u}) (K : InvComplex A),
      ∃ (M : InvComplex A) (ψ : InvComplexMap K M),
        M.IsSurjective ∧ IsLevelwiseHomotopyEquiv ψ ∧ IsInvQuasiIso ψ) ∧
    (∀ (A : InvRingSys.{u}) (K M : InvComplex A) (ψ : InvComplexMap K M),
      IsLevelwiseHomotopyEquiv ψ → IsInvQuasiIso ψ) ∧
    (∃ K : InvComplex constIntRingSys,
      (∀ (M : InvComplex constIntRingSys) (φ : InvComplexMap K M),
        M.IsSurjective → ¬ IsInvHomotopyEquiv φ) ∧
      (∃ (M : InvComplex constIntRingSys) (ψ : InvComplexMap K M),
        M.IsSurjective ∧ IsLevelwiseHomotopyEquiv ψ ∧ IsInvQuasiIso ψ ∧
        ¬ IsInvHomotopyEquiv ψ)) := by
  refine ⟨part1, part2, spikeInvComplex, spike_not_homotopyEquiv_surjective, ?_⟩
  rcases part1 constIntRingSys spikeInvComplex with ⟨M, ψ, hsurj, hlev, hqi⟩
  exact ⟨M, ψ, hsurj, hlev, hqi, spike_not_homotopyEquiv_surjective M ψ hsurj⟩

end OMA.P_mo_487570

theorem OMA.solution : type_of% @OMA.S_mo_487570.main :=
  OMA.P_mo_487570.mainProof
