import OMAStatements.S_mo_158440

namespace OMA.P_mo_158440

open OMA.S_mo_158440

/-! ### Helper lemmas for `AbGroup`, `sact`, and `parity` -/

private lemma ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [G.add_zero] at h
  exact h

private lemma ab_add_right_neg (G : AbGroup) (x : G.A) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private lemma ab_neg_neg (G : AbGroup) (x : G.A) : G.neg (G.neg x) = x := by
  have h := congrArg (G.add (G.neg (G.neg x))) (G.add_left_neg x)
  rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h
  exact h.symm

private lemma ab_neg_add (G : AbGroup) (x y : G.A) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  have h1 : G.add (G.add x y) (G.add (G.neg x) (G.neg y)) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc y, G.add_comm y (G.neg x),
      G.add_assoc (G.neg x), ab_add_right_neg, G.add_zero, ab_add_right_neg]
  have h2 := congrArg (G.add (G.neg (G.add x y))) h1
  rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h2
  exact h2.symm

private lemma hom_zero {C D : Cochain} {n : Int} (f : HomMap C D n) (m : Int) :
    f.fn m C.G.zero = D.G.zero := by
  have h := f.map_add m C.G.zero C.G.zero
  rw [C.G.zero_add] at h
  have h2 := congrArg (D.G.add (D.G.neg (f.fn m C.G.zero))) h
  rw [← D.G.add_assoc, D.G.add_left_neg, D.G.zero_add] at h2
  exact h2.symm

private lemma hom_neg {C D : Cochain} {n : Int} (f : HomMap C D n) (m : Int) (x : C.G.A) :
    f.fn m (C.G.neg x) = D.G.neg (f.fn m x) := by
  have h1 := f.map_add m (C.G.neg x) x
  rw [C.G.add_left_neg, hom_zero] at h1
  have h2 := congrArg (fun z => D.G.add z (D.G.neg (f.fn m x))) h1
  rw [D.G.zero_add, D.G.add_assoc, ab_add_right_neg, D.G.add_zero] at h2
  exact h2.symm

private lemma d_zero (C : Cochain) (m : Int) : C.d m C.G.zero = C.G.zero := by
  have h := C.d_add m C.G.zero C.G.zero
  rw [C.G.zero_add] at h
  have h2 := congrArg (C.G.add (C.G.neg (C.d m C.G.zero))) h
  rw [← C.G.add_assoc, C.G.add_left_neg, C.G.zero_add] at h2
  exact h2.symm

private lemma d_neg (C : Cochain) (m : Int) (x : C.G.A) : C.d m (C.G.neg x) = C.G.neg (C.d m x) := by
  have h1 := C.d_add m (C.G.neg x) x
  rw [C.G.add_left_neg, d_zero] at h1
  have h2 := congrArg (fun z => C.G.add z (C.G.neg (C.d m x))) h1
  rw [C.G.zero_add, C.G.add_assoc, ab_add_right_neg, C.G.add_zero] at h2
  exact h2.symm

private lemma act_zero_left {A : DGAlg} {C : Cochain} (M : RightDGMod A C) (a : A.G.A) :
    M.act C.G.zero a = C.G.zero := by
  have h := M.act_add_left C.G.zero C.G.zero a
  rw [C.G.zero_add] at h
  have h2 := congrArg (C.G.add (C.G.neg (M.act C.G.zero a))) h
  rw [← C.G.add_assoc, C.G.add_left_neg, C.G.zero_add] at h2
  exact h2.symm

private lemma act_neg_left {A : DGAlg} {C : Cochain} (M : RightDGMod A C) (x : C.G.A) (a : A.G.A) :
    M.act (C.G.neg x) a = C.G.neg (M.act x a) := by
  have h1 := M.act_add_left (C.G.neg x) x a
  rw [C.G.add_left_neg, act_zero_left] at h1
  have h2 := congrArg (fun z => C.G.add z (C.G.neg (M.act x a))) h1
  rw [C.G.zero_add, C.G.add_assoc, ab_add_right_neg, C.G.add_zero] at h2
  exact h2.symm

private lemma sact_sact (G : AbGroup) (b₁ b₂ : Bool) (x : G.A) :
    sact G b₁ (sact G b₂ x) = sact G (xor b₁ b₂) x := by
  cases b₁ <;> cases b₂
  · rfl
  · rfl
  · rfl
  · exact ab_neg_neg G x

private lemma sact_neg (G : AbGroup) (b : Bool) (x : G.A) :
    sact G b (G.neg x) = G.neg (sact G b x) := by
  cases b <;> rfl

private lemma sact_not (G : AbGroup) (b : Bool) (x : G.A) :
    sact G (!b) x = G.neg (sact G b x) := by
  cases b
  · rfl
  · exact (ab_neg_neg G x).symm

private lemma sact_add (G : AbGroup) (b : Bool) (x y : G.A) :
    sact G b (G.add x y) = G.add (sact G b x) (sact G b y) := by
  cases b
  · rfl
  · exact ab_neg_add G x y

private lemma sact_sub (G : AbGroup) (b : Bool) (x y : G.A) :
    sact G b (G.sub x y) = G.sub (sact G b x) (sact G b y) := by
  simp only [AbGroup.sub, sact_add, sact_neg]

private lemma hom_sact {C D : Cochain} {n : Int} (f : HomMap C D n) (b : Bool) (m : Int) (x : C.G.A) :
    f.fn m (sact C.G b x) = sact D.G b (f.fn m x) := by
  cases b
  · rfl
  · exact hom_neg f m x

private lemma d_sact (C : Cochain) (b : Bool) (m : Int) (x : C.G.A) :
    C.d m (sact C.G b x) = sact C.G b (C.d m x) := by
  cases b
  · rfl
  · exact d_neg C m x

private lemma act_sact_left {A : DGAlg} {C : Cochain} (M : RightDGMod A C) (b : Bool) (x : C.G.A) (a : A.G.A) :
    M.act (sact C.G b x) a = sact C.G b (M.act x a) := by
  cases b
  · rfl
  · exact act_neg_left M x a

private lemma parity_zero : parity 0 = false := rfl

private lemma parity_add (n p : Int) : parity (n + p) = xor (parity n) (parity p) := by
  unfold parity
  have h : (n + p) % 2 = (n % 2 + p % 2) % 2 := Int.add_emod n p 2
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases hn with hn | hn <;> rcases hp with hp | hp <;> simp [h, hn, hp]

private lemma parity_succ (n : Int) : parity (n + 1) = !(parity n) := by
  rw [parity_add]
  cases parity n <;> rfl

private lemma parity_mul (n p : Int) : parity (n * p) = (parity n && parity p) := by
  unfold parity
  have h : (n * p) % 2 = (n % 2 * (p % 2)) % 2 := Int.mul_emod n p 2
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases hn with hn | hn <;> rcases hp with hp | hp <;> simp [h, hn, hp]

/-! ### Part 1: OP's Shift Functor `[1]` is a Genuine DG Functor -/

private lemma part1a (C : Cochain) (m : Int) (x : C.G.A) :
    (phiOP (idHom C)).fn m x = (idHom (shiftC C)).fn m x := rfl

private lemma part1b (C D E : Cochain) (n p : Int)
    (g : HomMap D E p) (f : HomMap C D n) (m : Int) (x : C.G.A) :
    (phiOP (compHom g f)).fn m x = (compHom (phiOP g) (phiOP f)).fn m x := by
  simp only [phiOP, compHom]
  rw [hom_sact, sact_sact, ← parity_add, Int.add_right_comm m 1 n]

private lemma part1c (C D : Cochain) (n : Int) (f : HomMap C D n) (m : Int) (x : C.G.A) :
    dHomFn (phiOP f) m x = sact D.G (parity (n + 1)) (dHomFn f (m + 1) x) := by
  simp only [dHomFn, phiOP, shiftC, AbGroup.sub]
  rw [d_sact, hom_neg, sact_neg, sact_neg, sact_sact, parity_succ, sact_not,
    sact_add, sact_neg, sact_sact, ab_neg_add, Int.add_right_comm m n 1]


/-! ### Part 2: Right DG Module Shift & Koszul Functor Reconciliation -/

private def shiftRightDG {A : DGAlg} {C : Cochain} (M : RightDGMod A C) : RightDGMod A (shiftC C) where
  act := M.act
  act_one := M.act_one
  act_mul := M.act_mul
  act_add_left := M.act_add_left
  act_add_right := M.act_add_right
  d_act m n x a := by
    let x' : C.G.A := x
    change C.G.neg (C.d (m + n + 1) (M.act x' a)) =
      C.G.add (M.act (C.G.neg (C.d (m + 1) x')) a) (sact C.G (parity m) (M.act x' (A.d n a)))
    rw [Int.add_right_comm m n 1, M.d_act, ab_neg_add, act_neg_left,
      parity_succ, sact_not, ab_neg_neg]

private lemma part2a (A : DGAlg) (C : Cochain) (M : RightDGMod A C) :
    ∃ M1 : RightDGMod A (shiftC C),
      (∀ (x : C.G.A) (a : A.G.A), M1.act x a = M.act x a) ∧
      (∀ (n : Int) (a : A.G.A) (m : Int) (x : C.G.A),
        toDGFunctorFn M1 n a m x = sact C.G (parity n) (toDGFunctorFn M n a (m + 1) x)) ∧
      (∀ (n p : Int) (a b : A.G.A) (m : Int) (x : C.G.A),
        toDGFunctorFn M (n + p) (A.mul a b) m x =
          sact C.G (parity (n * p)) (toDGFunctorFn M p b (m + n) (toDGFunctorFn M n a m x))) := by
  refine ⟨shiftRightDG M, fun _ _ => rfl, ?_, ?_⟩
  · intro n a m x
    change sact C.G (parity (m * n)) (M.act x a) =
      sact C.G (parity n) (sact C.G (parity ((m + 1) * n)) (M.act x a))
    rw [sact_sact, ← parity_add]
    have hpar : parity (m * n) = parity (n + (m + 1) * n) := by
      rw [parity_add, Int.add_mul, Int.one_mul, parity_add, parity_mul]
      cases parity m <;> cases parity n <;> rfl
    rw [hpar]
  · intro n p a b m x
    simp only [toDGFunctorFn]
    rw [act_sact_left, sact_sact, sact_sact, M.act_mul]
    have hpar : parity (m * (n + p)) = xor (parity (n * p)) (xor (parity ((m + n) * p)) (parity (m * n))) := by
      rw [Int.mul_add, Int.add_mul, parity_add, parity_add, parity_mul, parity_mul, parity_mul]
      cases parity m <;> cases parity n <;> cases parity p <;> rfl
    have hxor : xor (parity (n * p)) (xor (parity ((m + n) * p)) (parity (m * n))) =
        xor (xor (parity (n * p)) (parity ((m + n) * p))) (parity (m * n)) := by
      cases parity (n * p) <;> cases parity ((m + n) * p) <;> cases parity (m * n) <;> rfl
    rw [hpar, hxor]

/-! ### Part 3: Universal Failure Identities for `phiNaive` and `psiPaper` -/

private lemma part3a (C D : Cochain) (n : Int) (f : HomMap C D n) (m : Int) (x : C.G.A) :
    dHomFn (phiNaive f) m x = D.G.neg (dHomFn f (m + 1) x) := by
  simp only [dHomFn, phiNaive, shiftC, AbGroup.sub]
  rw [hom_neg, sact_neg, ab_neg_add, ab_neg_neg, Int.add_right_comm m n 1]

private lemma part3b (C D E : Cochain) (n p : Int)
    (g : HomMap D E p) (f : HomMap C D n) (m : Int) (x : C.G.A) :
    psiPaperFn g (m + n) (psiPaperFn f m x) =
      sact E.G (parity (n * p)) (psiPaperFn (compHom g f) m x) := by
  simp only [psiPaperFn, compHom]
  rw [hom_sact, sact_sact, sact_sact, Int.add_right_comm m n 1]
  have hpar : xor (parity ((m + n) * p)) (parity (m * n)) = xor (parity (n * p)) (parity (m * (p + n))) := by
    rw [Int.add_mul, Int.mul_add, parity_add, parity_add, parity_mul, parity_mul, parity_mul]
    cases parity m <;> cases parity n <;> cases parity p <;> rfl
  rw [hpar]

/-! ### Part 4: Concrete Non-Degenerate Witnesses over `Int` -/

private abbrev intAbGroup : AbGroup where
  A := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

private abbrev intCochain : Cochain where
  G := intAbGroup
  d m x := if parity m then 0 else x
  d_add m x y := by
    cases parity m <;> rfl
  d_sq m x := by
    rw [parity_succ]
    cases parity m <;> rfl

private def shiftId1 : HomMap intCochain intCochain 1 where
  fn _ x := x
  map_add _ _ _ := rfl

private lemma part4a :
    ∃ (C : Cochain) (f : HomMap C C 1) (m : Int) (x : C.G.A),
      dHomFn (phiNaive f) m x ≠ dHomFn f (m + 1) x ∧
      psiPaperFn f (m + 1) (psiPaperFn f m x) ≠ psiPaperFn (compHom f f) m x ∧
      dHomFn (phiOP f) m x = sact C.G (parity (1 + 1)) (dHomFn f (m + 1) x) ∧
      (phiOP (compHom f f)).fn m x = (compHom (phiOP f) (phiOP f)).fn m x := by
  refine ⟨intCochain, shiftId1, 0, (1 : Int), ?_, ?_,
    part1c intCochain intCochain 1 shiftId1 0 (1 : Int),
    part1b intCochain intCochain intCochain 1 1 shiftId1 shiftId1 0 (1 : Int)⟩
  · change (-1 : Int) ≠ (1 : Int)
    decide
  · change (-1 : Int) ≠ (1 : Int)
    decide

private abbrev intDGAlg : DGAlg where
  G := intAbGroup
  d _ _ := (0 : Int)
  d_add _ _ _ := rfl
  d_sq _ _ := rfl
  one := (1 : Int)
  mul := Int.mul
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add_left := Int.add_mul
  mul_add_right := Int.mul_add
  d_mul n _ a b := by
    change (0 : Int) = (0 * b) + (sact intAbGroup (parity n) (a * 0))
    rw [Int.zero_mul, Int.mul_zero]
    cases parity n <;> rfl

private abbrev int2AbGroup : AbGroup where
  A := Int × Int
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  add_assoc x y z := Prod.ext (Int.add_assoc x.1 y.1 z.1) (Int.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (Int.zero_add x.1) (Int.zero_add x.2)
  add_zero x := Prod.ext (Int.add_zero x.1) (Int.add_zero x.2)
  add_left_neg x := Prod.ext (Int.add_left_neg x.1) (Int.add_left_neg x.2)
  add_comm x y := Prod.ext (Int.add_comm x.1 y.1) (Int.add_comm x.2 y.2)

private abbrev int2Cochain : Cochain where
  G := int2AbGroup
  d _ x := (0, x.1)
  d_add _ _ _ := Prod.ext rfl rfl
  d_sq _ _ := rfl

private def int2RightDGMod : RightDGMod intDGAlg int2Cochain where
  act x a := (x.1 * a, x.2 * a)
  act_one x := Prod.ext (Int.mul_one x.1) (Int.mul_one x.2)
  act_mul x a b := Prod.ext (Int.mul_assoc x.1 a b) (Int.mul_assoc x.2 a b)
  act_add_left x y a := Prod.ext (Int.add_mul x.1 y.1 a) (Int.add_mul x.2 y.2 a)
  act_add_right x a b := Prod.ext (Int.mul_add x.1 a b) (Int.mul_add x.2 a b)
  d_act m _ x a := by
    have h0 : (x.1 * 0, x.2 * 0) = ((0 : Int), (0 : Int)) :=
      Prod.ext (Int.mul_zero x.1) (Int.mul_zero x.2)
    have hsn : sact int2AbGroup (parity m) (x.1 * 0, x.2 * 0) = ((0 : Int), (0 : Int)) := by
      rw [h0]
      cases parity m <;> rfl
    change ((0 : Int), x.1 * a) =
      int2AbGroup.add ((0 : Int) * a, x.1 * a) (sact int2AbGroup (parity m) (x.1 * 0, x.2 * 0))
    rw [hsn, Int.zero_mul]
    exact Prod.ext rfl (Int.add_zero (x.1 * a)).symm

private lemma part4b :
    ∃ (A : DGAlg) (C : Cochain) (_ : RightDGMod A C) (m : Int) (x : C.G.A),
      C.d m x ≠ C.G.zero :=
  ⟨intDGAlg, int2Cochain, int2RightDGMod, 0, ((1 : Int), (0 : Int)), by decide⟩

end OMA.P_mo_158440

theorem OMA.solution : type_of% @OMA.S_mo_158440.main :=
  ⟨OMA.P_mo_158440.part1a,
   OMA.P_mo_158440.part1b,
   OMA.P_mo_158440.part1c,
   OMA.P_mo_158440.part2a,
   OMA.P_mo_158440.part3a,
   OMA.P_mo_158440.part3b,
   OMA.P_mo_158440.part4a,
   OMA.P_mo_158440.part4b⟩
