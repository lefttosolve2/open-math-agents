import Mathlib.Init

namespace OMA.S_mo_242143

/-- A commutative ring with unity. -/
structure CommRingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Coordinate extraction for a formal finite `R`-linear combination of elements of `α`. -/
def rawCoeff {R α : Type} [DecidableEq α] (cR : CommRingData R)
    (l : List (α × R)) (a : α) : R :=
  l.foldr (fun p acc => if p.1 = a then cR.add p.2 acc else acc) cR.zero

/-- Equivalence of formal finite linear combinations by equality of all coordinates. -/
def freeModSetoid {R α : Type} [DecidableEq α] (cR : CommRingData R) :
    Setoid (List (α × R)) where
  r l₁ l₂ := ∀ a, rawCoeff cR l₁ a = rawCoeff cR l₂ a
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h a => (h a).symm
      trans := fun h₁ h₂ a => (h₁ a).trans (h₂ a) }

/-- The free `R`-module on a basis type `α`. -/
abbrev FreeMod (R α : Type) [DecidableEq α] (cR : CommRingData R) : Type :=
  Quotient (freeModSetoid (α := α) cR)

/-- The zero element of `FreeMod R α cR`. -/
def FreeMod.zero {R α : Type} [DecidableEq α] {cR : CommRingData R} :
    FreeMod R α cR :=
  Quotient.mk (freeModSetoid cR) []

/-- The basis element `r • a` in `FreeMod R α cR`. -/
def FreeMod.single {R α : Type} [DecidableEq α] {cR : CommRingData R}
    (a : α) (r : R) : FreeMod R α cR :=
  Quotient.mk (freeModSetoid cR) [(a, r)]

/-- Addition in `FreeMod R α cR`. -/
def FreeMod.add {R α : Type} [DecidableEq α] {cR : CommRingData R} :
    FreeMod R α cR → FreeMod R α cR → FreeMod R α cR :=
  Quotient.lift₂
    (fun l₁ l₂ => Quotient.mk (freeModSetoid cR) (l₁ ++ l₂))
    (fun l₁ l₂ m₁ m₂ h₁ h₂ => Quotient.sound fun a => by
      have happ : ∀ u v : List (α × R),
          rawCoeff cR (u ++ v) a = cR.add (rawCoeff cR u a) (rawCoeff cR v a) := by
        intro u v
        induction u with
        | nil => simp [rawCoeff, cR.zero_add]
        | cons p t ih =>
          simp only [List.cons_append, rawCoeff, List.foldr_cons] at ih ⊢
          split
          · rw [ih, cR.add_assoc]
          · exact ih
      rw [happ l₁ l₂, happ m₁ m₂, h₁ a, h₂ a])

/-- Scalar multiplication in `FreeMod R α cR`. -/
def FreeMod.smul {R α : Type} [DecidableEq α] {cR : CommRingData R} (r : R) :
    FreeMod R α cR → FreeMod R α cR :=
  Quotient.lift
    (fun l => Quotient.mk (freeModSetoid cR) (l.map fun p => (p.1, cR.mul r p.2)))
    (fun l₁ l₂ h => Quotient.sound fun a => by
      have hadd_zero : ∀ x : R, cR.add x cR.zero = x := fun x => by
        rw [cR.add_comm, cR.zero_add]
      have hmul_zero : ∀ x : R, cR.mul x cR.zero = cR.zero := fun x => by
        have h0 : cR.add (cR.mul x cR.zero) (cR.mul x cR.zero) = cR.mul x cR.zero := by
          rw [← cR.left_distrib, cR.zero_add]
        have h1 := congrArg (fun y => cR.add y (cR.neg (cR.mul x cR.zero))) h0
        simpa only [cR.add_assoc, cR.add_neg_cancel, hadd_zero] using h1
      have hmap : ∀ u : List (α × R),
          rawCoeff cR (u.map fun p => (p.1, cR.mul r p.2)) a = cR.mul r (rawCoeff cR u a) := by
        intro u
        induction u with
        | nil => simp [rawCoeff, hmul_zero]
        | cons p t ih =>
          simp only [List.map_cons, rawCoeff, List.foldr_cons] at ih ⊢
          split
          · rw [ih, cR.left_distrib]
          · exact ih
      rw [hmap l₁, hmap l₂, h a])

/-- Finite sum over `Fin n` in `FreeMod R α cR`. -/
def FreeMod.finSum {R α : Type} [DecidableEq α] {cR : CommRingData R} {n : Nat}
    (f : Fin n → FreeMod R α cR) : FreeMod R α cR :=
  (List.finRange n).foldr (fun k acc => FreeMod.add (f k) acc) FreeMod.zero

/-- Universal linear extension of a map on basis elements `α → FreeMod R β cR`. -/
def FreeMod.lift {R α β : Type} [DecidableEq α] [DecidableEq β] {cR : CommRingData R}
    (f : α → FreeMod R β cR) : FreeMod R α cR → FreeMod R β cR :=
  let rawLift (l : List (α × R)) : FreeMod R β cR :=
    l.foldr (fun p acc => FreeMod.add (FreeMod.smul p.2 (f p.1)) acc) FreeMod.zero
  Quotient.lift rawLift fun l₁ l₂ h => by
    have hadd_zero : ∀ x : R, cR.add x cR.zero = x := fun x => by
      rw [cR.add_comm, cR.zero_add]
    have hmul_zero : ∀ x : R, cR.mul x cR.zero = cR.zero := fun x => by
      have h0 : cR.add (cR.mul x cR.zero) (cR.mul x cR.zero) = cR.mul x cR.zero := by
        rw [← cR.left_distrib, cR.zero_add]
      have h1 := congrArg (fun y => cR.add y (cR.neg (cR.mul x cR.zero))) h0
      simpa only [cR.add_assoc, cR.add_neg_cancel, hadd_zero] using h1
    have hzero_mul : ∀ x : R, cR.mul cR.zero x = cR.zero := fun x => by
      rw [cR.mul_comm, hmul_zero]
    have hright_distrib : ∀ x y z : R,
        cR.mul (cR.add x y) z = cR.add (cR.mul x z) (cR.mul y z) := fun x y z => by
      rw [cR.mul_comm, cR.left_distrib, cR.mul_comm z x, cR.mul_comm z y]
    have happ : ∀ (u v : List (β × R)) (b : β),
        rawCoeff cR (u ++ v) b = cR.add (rawCoeff cR u b) (rawCoeff cR v b) := by
      intro u v b
      induction u with
      | nil => simp [rawCoeff, cR.zero_add]
      | cons p t ih =>
        simp only [List.cons_append, rawCoeff, List.foldr_cons] at ih ⊢
        split
        · rw [ih, cR.add_assoc]
        · exact ih
    have hmap : ∀ (r : R) (u : List (β × R)) (b : β),
        rawCoeff cR (u.map fun p => (p.1, cR.mul r p.2)) b = cR.mul r (rawCoeff cR u b) := by
      intro r u b
      induction u with
      | nil => simp [rawCoeff, hmul_zero]
      | cons p t ih =>
        simp only [List.map_cons, rawCoeff, List.foldr_cons] at ih ⊢
        split
        · rw [ih, cR.left_distrib]
        · exact ih
    let evalSum (l : List (α × R)) (g : α → R) : R :=
      l.foldr (fun p acc => cR.add (cR.mul p.2 (g p.1)) acc) cR.zero
    have hsplit : ∀ (a : α) (l : List (α × R)) (g : α → R),
        evalSum l g =
          cR.add (cR.mul (rawCoeff cR l a) (g a))
            (evalSum (l.filter fun p => decide (p.1 ≠ a)) g) := by
      intro a l g
      induction l with
      | nil => simp [evalSum, rawCoeff, hzero_mul, cR.zero_add]
      | cons p t ih =>
        dsimp only [evalSum, rawCoeff] at ih ⊢
        simp only [List.foldr_cons, List.filter_cons]
        by_cases hpa : p.1 = a
        · subst hpa
          simp only [ite_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ite_false]
          rw [ih, hright_distrib, cR.add_assoc]
        · simp only [hpa, ite_false, ne_eq, not_false_eq_true, decide_true, ite_true,
            List.foldr_cons]
          rw [ih, ← cR.add_assoc, cR.add_comm (cR.mul p.2 (g p.1)), cR.add_assoc]
    have hfilt : ∀ (a : α) (l : List (α × R)) (x : α),
        rawCoeff cR (l.filter fun p => decide (p.1 ≠ a)) x =
          if x = a then cR.zero else rawCoeff cR l x := by
      intro a l x
      induction l with
      | nil => simp [rawCoeff]
      | cons p t ih =>
        dsimp only [rawCoeff] at ih ⊢
        simp only [List.filter_cons, List.foldr_cons]
        by_cases hpa : p.1 = a
        · simp only [hpa, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
          rw [ih]
          by_cases hxa : x = a
          · simp [hxa]
          · have hax : a ≠ x := fun heq => hxa heq.symm
            simp [hxa, hax]
        · simp only [hpa, ne_eq, not_false_eq_true, decide_true, ite_true, List.foldr_cons]
          rw [ih]
          by_cases hxa : x = a
          · subst hxa; simp [hpa]
          · by_cases hpx : p.1 = x <;> simp [hxa, hpx]
    have hevalEq : ∀ (g : α → R) (k : Nat) (u₁ u₂ : List (α × R)),
        u₁.length + u₂.length ≤ k →
        (∀ a, rawCoeff cR u₁ a = rawCoeff cR u₂ a) →
        evalSum u₁ g = evalSum u₂ g := by
      intro g k
      induction k with
      | zero =>
        intro u₁ u₂ hlen _
        cases u₁ with
        | nil =>
          cases u₂ with
          | nil => rfl
          | cons _ _ => simp at hlen
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro u₁ u₂ hlen hc
        cases u₁ with
        | nil =>
          cases u₂ with
          | nil => rfl
          | cons p t =>
            have hlen' : (t.filter fun q => decide (q.1 ≠ p.1)).length ≤ t.length :=
              List.length_filter_le _ _
            have hsp := hsplit p.1 (p :: t) g
            have hcp : rawCoeff cR (p :: t) p.1 = cR.zero := (hc p.1).symm
            have hsub : evalSum [] g = evalSum ((p :: t).filter fun q => decide (q.1 ≠ p.1)) g := by
              apply ih
              · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                  Bool.false_eq_true, ite_false, List.length_nil, Nat.zero_add]
                simp only [List.length_nil, List.length_cons, Nat.zero_add] at hlen
                exact Nat.le_trans hlen' (Nat.le_of_succ_le_succ hlen)
              · intro x
                rw [hfilt]
                by_cases hxp : x = p.1
                · simp [hxp, rawCoeff]
                · simp [hxp, ← hc x]
            rw [hsp, hcp, hzero_mul, cR.zero_add]
            exact hsub
        | cons p t =>
          rw [hsplit p.1 (p :: t) g, hsplit p.1 u₂ g, hc p.1]
          congr 1
          apply ih
          · have hf1 : (t.filter fun q => decide (q.1 ≠ p.1)).length ≤ t.length :=
              List.length_filter_le _ _
            have hf2 : (u₂.filter fun q => decide (q.1 ≠ p.1)).length ≤ u₂.length :=
              List.length_filter_le _ _
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, ite_false]
            simp only [List.length_cons, Nat.succ_add] at hlen
            exact Nat.le_trans (Nat.add_le_add hf1 hf2) (Nat.le_of_succ_le_succ hlen)
          · intro x
            rw [hfilt, hfilt]
            by_cases hxp : x = p.1
            · simp [hxp]
            · simp [hxp, hc x]
    let qCoeff (b : β) : FreeMod R β cR → R :=
      @Quotient.lift _ _ (freeModSetoid cR) (fun m => rawCoeff cR m b) (fun _ _ hm => hm b)
    have hcoeffLift : ∀ (l : List (α × R)) (b : β),
        qCoeff b (rawLift l) = evalSum l (fun a => qCoeff b (f a)) := by
      intro l b
      induction l with
      | nil => rfl
      | cons p t ih =>
        change qCoeff b (FreeMod.add (FreeMod.smul p.2 (f p.1)) (rawLift t)) =
          cR.add (cR.mul p.2 (qCoeff b (f p.1))) (evalSum t fun a => qCoeff b (f a))
        rcases Quotient.exists_rep (f p.1) with ⟨m₁, hm₁⟩
        rcases Quotient.exists_rep (rawLift t) with ⟨m₂, hm₂⟩
        rw [← hm₁, ← hm₂]
        rw [← hm₂] at ih
        change rawCoeff cR ((m₁.map fun q => (q.1, cR.mul p.2 q.2)) ++ m₂) b =
          cR.add (cR.mul p.2 (rawCoeff cR m₁ b)) (evalSum t fun a => qCoeff b (f a))
        rw [happ, hmap]
        exact congrArg (cR.add (cR.mul p.2 (rawCoeff cR m₁ b))) ih
    rcases Quotient.exists_rep (rawLift l₁) with ⟨m₁, hm₁⟩
    rcases Quotient.exists_rep (rawLift l₂) with ⟨m₂, hm₂⟩
    rw [← hm₁, ← hm₂]
    apply Quotient.sound
    intro b
    have h1 := hcoeffLift l₁ b
    have h2 := hcoeffLift l₂ b
    rw [← hm₁] at h1
    rw [← hm₂] at h2
    exact h1.trans
      ((hevalEq (fun a => qCoeff b (f a)) (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) h).trans
        h2.symm)

/-- Pure tensor product `x ⊗ y` in `FreeMod R (α × β) cR`. -/
def FreeMod.tensor {R α β : Type} [DecidableEq α] [DecidableEq β] {cR : CommRingData R}
    (x : FreeMod R α cR) (y : FreeMod R β cR) : FreeMod R (α × β) cR :=
  FreeMod.lift (fun a => FreeMod.lift (fun b => FreeMod.single (a, b) cR.one) y) x

/-- `f ⊗ id` on `FreeMod R (α × γ) cR`. -/
def FreeMod.mapLeft {R α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {cR : CommRingData R} (f : FreeMod R α cR → FreeMod R β cR) :
    FreeMod R (α × γ) cR → FreeMod R (β × γ) cR :=
  FreeMod.lift fun p => FreeMod.tensor (f (FreeMod.single p.1 cR.one)) (FreeMod.single p.2 cR.one)

/-- `id ⊗ f` on `FreeMod R (α × β) cR`. -/
def FreeMod.mapRight {R α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {cR : CommRingData R} (f : FreeMod R β cR → FreeMod R γ cR) :
    FreeMod R (α × β) cR → FreeMod R (α × γ) cR :=
  FreeMod.lift fun p => FreeMod.tensor (FreeMod.single p.1 cR.one) (f (FreeMod.single p.2 cR.one))

/-- Canonical associator `(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)`. -/
def FreeMod.reassoc {R α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {cR : CommRingData R} :
    FreeMod R ((α × β) × γ) cR → FreeMod R (α × (β × γ)) cR :=
  FreeMod.lift fun p => FreeMod.single (p.1.1, (p.1.2, p.2)) cR.one

/-- Left counit contraction `ε ⊗ id : A ⊗ B → B`. -/
def FreeMod.counitLeft {R α β : Type} [DecidableEq α] [DecidableEq β] {cR : CommRingData R}
    (ε : FreeMod R α cR → R) : FreeMod R (α × β) cR → FreeMod R β cR :=
  FreeMod.lift fun p => FreeMod.single p.2 (ε (FreeMod.single p.1 cR.one))

/-- Right counit contraction `id ⊗ ε : A ⊗ B → A`. -/
def FreeMod.counitRight {R α β : Type} [DecidableEq α] [DecidableEq β] {cR : CommRingData R}
    (ε : FreeMod R β cR → R) : FreeMod R (α × β) cR → FreeMod R α cR :=
  FreeMod.lift fun p => FreeMod.single p.1 (ε (FreeMod.single p.2 cR.one))

/-- Componentwise multiplication on `B ⊗ B` induced by a multiplication on `B`. -/
def FreeMod.tensorMul {R α : Type} [DecidableEq α] {cR : CommRingData R}
    (mul : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (u v : FreeMod R (α × α) cR) : FreeMod R (α × α) cR :=
  FreeMod.lift
    (fun p =>
      FreeMod.lift
        (fun q =>
          FreeMod.tensor
            (mul (FreeMod.single p.1 cR.one) (FreeMod.single q.1 cR.one))
            (mul (FreeMod.single p.2 cR.one) (FreeMod.single q.2 cR.one)))
        v)
    u

/-- `R`-linearity predicate on `FreeMod`. -/
def IsLinear {R α β : Type} [DecidableEq α] [DecidableEq β] {cR : CommRingData R}
    (f : FreeMod R α cR → FreeMod R β cR) : Prop :=
  (∀ x y, f (FreeMod.add x y) = FreeMod.add (f x) (f y)) ∧
  (∀ r x, f (FreeMod.smul r x) = FreeMod.smul r (f x))

/-- `R`-bilinearity predicate on `FreeMod`. -/
def IsBilinear {R α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {cR : CommRingData R}
    (m : FreeMod R α cR → FreeMod R β cR → FreeMod R γ cR) : Prop :=
  (∀ y, IsLinear fun x => m x y) ∧ (∀ x, IsLinear fun y => m x y)

/-- A full `R`-bialgebra structure on the free `R`-module `FreeMod R α cR`. -/
structure BialgebraData (R α : Type) [DecidableEq α] (cR : CommRingData R) where
  mul : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR
  one : FreeMod R α cR
  comul : FreeMod R α cR → FreeMod R (α × α) cR
  counit : FreeMod R α cR → R
  mul_bilinear : IsBilinear mul
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  comul_linear : IsLinear comul
  counit_add : ∀ x y, counit (FreeMod.add x y) = cR.add (counit x) (counit y)
  counit_smul : ∀ r x, counit (FreeMod.smul r x) = cR.mul r (counit x)
  coassoc : ∀ x, FreeMod.reassoc (FreeMod.mapLeft comul (comul x)) =
    FreeMod.mapRight comul (comul x)
  counit_left : ∀ x, FreeMod.counitLeft counit (comul x) = x
  counit_right : ∀ x, FreeMod.counitRight counit (comul x) = x
  comul_one : comul one = FreeMod.tensor one one
  comul_mul : ∀ x y, comul (mul x y) = FreeMod.tensorMul mul (comul x) (comul y)
  counit_one : counit one = cR.one
  counit_mul : ∀ x y, counit (mul x y) = cR.mul (counit x) (counit y)

/-- Basis of the tensor algebra `T(V)` for an `n`-dimensional free module `V` with basis `v_i`. -/
abbrev WordV (n : Nat) : Type := List (Fin n)

/-- Basis of `T(V^* ⊗ V)` indexed by words in matrix units `e_{ij}`. -/
abbrev WordE (n : Nat) : Type := List (Fin n × Fin n)

/-- Basis of the crossed product space `T(V) ⊗ T(V^* ⊗ V)`. -/
abbrev CrossBasis (n : Nat) : Type := WordV n × WordE n

/-- Basis element `u # h` of `T(V) ⊗ T(V^* ⊗ V)`. -/
def basisElem {R : Type} (cR : CommRingData R) {n : Nat}
    (u : WordV n) (h : WordE n) : FreeMod R (CrossBasis n) cR :=
  FreeMod.single (u, h) cR.one

/-- Generator `v_r # 1` of `T(V)` inside `T(V) ⊗ T(V^* ⊗ V)`. -/
def genV {R : Type} (cR : CommRingData R) {n : Nat} (r : Fin n) :
    FreeMod R (CrossBasis n) cR :=
  basisElem cR [r] []

/-- Generator `1 # e_{ij}` of `T(V^* ⊗ V)` inside `T(V) ⊗ T(V^* ⊗ V)`. -/
def genE {R : Type} (cR : CommRingData R) {n : Nat} (i j : Fin n) :
    FreeMod R (CrossBasis n) cR :=
  basisElem cR [] [(i, j)]

/-- Unit basis element `1 # 1` of `T(V) ⊗ T(V^* ⊗ V)`. -/
def unitElem {R : Type} (cR : CommRingData R) (n : Nat) :
    FreeMod R (CrossBasis n) cR :=
  basisElem cR (n := n) [] []

/-- Main theorem for `mo-242143`: for every commutative ring `R` and finite dimension `n`,
there exists a non-trivial bialgebra structure on the crossed product
`T(V) ⋊ T(V^* ⊗ V)` (realized on `T(V) ⊗_R T(V^* ⊗ V)`) in which `T(V)` embeds as a
subalgebra, `T(V^* ⊗ V)` embeds as a matrix sub-bialgebra with
`Δ(e_{ij}) = ∑_k e_{ik} ⊗ e_{kj}` and `ε(e_{ij}) = δ_{ij}`, multiplication satisfies the
smash product crossing law `(1 # e_{ij})(v_r # 1) = ∑_k (e_{ik} ▷ v_r) # e_{kj}`, and
comultiplication satisfies the Radford biproduct / smash coproduct law on `V`. -/
theorem main :
    ∀ (R : Type) (cR : CommRingData R) (n : Nat),
      ∃ B : BialgebraData R (CrossBasis n) cR,
        B.one = unitElem cR n ∧
        (∀ u₁ u₂ : WordV n,
          B.mul (basisElem cR u₁ []) (basisElem cR u₂ []) = basisElem cR (u₁ ++ u₂) []) ∧
        (∀ h₁ h₂ : WordE n,
          B.mul (basisElem cR [] h₁) (basisElem cR [] h₂) = basisElem cR [] (h₁ ++ h₂)) ∧
        (∀ (u : WordV n) (h : WordE n),
          B.mul (basisElem cR u []) (basisElem cR [] h) = basisElem cR u h) ∧
        (∀ i j : Fin n,
          B.comul (genE cR i j) =
            FreeMod.finSum (fun k : Fin n => FreeMod.tensor (genE cR i k) (genE cR k j)) ∧
          B.counit (genE cR i j) = if i = j then cR.one else cR.zero) ∧
        (∀ i j r : Fin n,
          B.mul (genE cR i j) (genV cR r) =
            FreeMod.finSum (fun k : Fin n =>
              if k = r then basisElem cR [i] [(k, j)] else FreeMod.zero)) ∧
        (∀ r : Fin n,
          B.comul (genV cR r) =
            FreeMod.add
              (FreeMod.tensor (genV cR r) (unitElem cR n))
              (FreeMod.finSum (fun s : Fin n => FreeMod.tensor (genE cR r s) (genV cR s))) ∧
          B.counit (genV cR r) = cR.zero) ∧
        (cR.one ≠ cR.zero → (h2 : 2 ≤ n) →
          B.mul (genE cR ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩ ⟨1, h2⟩)
                (genV cR ⟨1, h2⟩) ≠
          B.mul (genV cR ⟨1, h2⟩)
                (genE cR ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩ ⟨1, h2⟩)) := by
  sorry

end OMA.S_mo_242143
