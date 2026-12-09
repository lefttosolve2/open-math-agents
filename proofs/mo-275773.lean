import OMAStatements.S_mo_275773

namespace OMA.P_mo_275773

open OMA.S_mo_275773

/-! ### Helper Lemmas for `CommRingStr`, `AbGroupStr`, `evalMul`, `evalBilin` -/

private theorem add_zero_ab {M : Type} (g : AbGroupStr M) (x : M) : g.add x g.zero = x := by
  rw [g.add_comm, g.zero_add]

private theorem add_zero_ring {R : Type} (r : CommRingStr R) (x : R) : r.add x r.zero = x := by
  rw [r.add_comm, r.zero_add]

private theorem add_left_cancel_ring {R : Type} (r : CommRingStr R) {a b c : R}
    (h : r.add a b = r.add a c) : b = c := by
  have h1 := congrArg (r.add (r.neg a)) h
  rw [← r.add_assoc, ← r.add_assoc, r.add_left_neg, r.zero_add, r.zero_add] at h1
  exact h1

private theorem mul_zero_ring {R : Type} (r : CommRingStr R) (x : R) : r.mul x r.zero = r.zero := by
  apply add_left_cancel_ring r (a := r.mul x r.zero)
  rw [← r.left_distrib, r.zero_add, add_zero_ring]

private theorem zero_mul_ring {R : Type} (r : CommRingStr R) (x : R) : r.mul r.zero x = r.zero := by
  rw [r.mul_comm, mul_zero_ring]

private theorem mul_one_ring {R : Type} (r : CommRingStr R) (x : R) : r.mul x r.one = x := by
  rw [r.mul_comm, r.one_mul]

private theorem evalMul_map {R S : Type} (rR : CommRingStr R) (rS : CommRingStr S)
    (f : RingHomStr rR rS) :
    ∀ e : List (R × R),
      evalMul rS (e.map (fun p => (f.toFun p.1, f.toFun p.2))) = f.toFun (evalMul rR e)
  | [] => f.map_zero.symm
  | (x, y) :: rest => by
      dsimp [List.map, evalMul]
      rw [evalMul_map rR rS f rest, ← f.map_mul, ← f.map_add]

private theorem evalMul_append {R : Type} (rR : CommRingStr R) :
    ∀ e₁ e₂ : List (R × R),
      evalMul rR (e₁ ++ e₂) = rR.add (evalMul rR e₁) (evalMul rR e₂)
  | [], e₂ => (rR.zero_add (evalMul rR e₂)).symm
  | (x, y) :: rest, e₂ => by
      dsimp [List.cons_append, evalMul]
      rw [evalMul_append rR rest e₂, rR.add_assoc]

private theorem evalBilin_map {R S M : Type} (gM : AbGroupStr M) (fn : S → S → M) (f : R → S) :
    ∀ e : List (R × R),
      evalBilin gM fn (e.map (fun p => (f p.1, f p.2))) =
      evalBilin gM (fun x y => fn (f x) (f y)) e
  | [] => rfl
  | (x, y) :: rest => by
      dsimp [List.map, evalBilin]
      rw [evalBilin_map gM fn f rest]

private theorem evalBilin_append {R M : Type} (gM : AbGroupStr M) (fn : R → R → M) :
    ∀ e₁ e₂ : List (R × R),
      evalBilin gM fn (e₁ ++ e₂) = gM.add (evalBilin gM fn e₁) (evalBilin gM fn e₂)
  | [], e₂ => (gM.zero_add (evalBilin gM fn e₂)).symm
  | (x, y) :: rest, e₂ => by
      dsimp [List.cons_append, evalBilin]
      rw [evalBilin_append gM fn rest e₂, gM.add_assoc]

private theorem evalBilin_congr {R M : Type} (gM : AbGroupStr M) (fn₁ fn₂ : R → R → M)
    (h : ∀ x y, fn₁ x y = fn₂ x y) :
    ∀ e : List (R × R), evalBilin gM fn₁ e = evalBilin gM fn₂ e
  | [] => rfl
  | (x, y) :: rest => by
      dsimp [evalBilin]
      rw [h x y, evalBilin_congr gM fn₁ fn₂ h rest]

/-! ### Part 1: DeMeyer–Ingraham Tower Descent (`A → B → C`) -/

theorem tower_descent :
    ∀ {A B C : Type} (rA : CommRingStr A) (rB : CommRingStr B) (rC : CommRingStr C)
      (ιAB : RingHomStr rA rB) (ιBC : RingHomStr rB rC),
      IsSeparable rA rC (compHom ιBC ιAB) → IsSeparable rB rC ιBC := by
  intro A B C rA rB rC ιAB ιBC ⟨e, hμ, hcent⟩
  refine ⟨e, hμ, ?_⟩
  intro M gM β c
  let βA : BilinOver rA rC (compHom ιBC ιAB) gM := {
    fn := β.fn
    map_zero_left := β.map_zero_left
    map_zero_right := β.map_zero_right
    map_add_left := β.map_add_left
    map_add_right := β.map_add_right
    map_smul_mid := fun a x y => β.map_smul_mid (ιAB.toFun a) x y
  }
  exact hcent M gM βA c

/-! ### Part 2: Subring Descent via Algebra Retraction (Question 1 Positive) -/

theorem retraction_descent :
    ∀ {A B C : Type} (rA : CommRingStr A) (rB : CommRingStr B) (rC : CommRingStr C)
      (ιAB : RingHomStr rA rB) (ιBC : RingHomStr rB rC) (ret : RingHomStr rC rB),
      (∀ b : B, ret.toFun (ιBC.toFun b) = b) →
      IsSeparable rA rC (compHom ιBC ιAB) → IsSeparable rA rB ιAB := by
  intro A B C rA rB rC ιAB ιBC ret hret ⟨e, hμ, hcent⟩
  refine ⟨e.map (fun p => (ret.toFun p.1, ret.toFun p.2)), ?_, ?_⟩
  · rw [evalMul_map rC rB ret e, hμ, ret.map_one]
  · intro M gM β b
    let βC : BilinOver rA rC (compHom ιBC ιAB) gM := {
      fn := fun x y => β.fn (ret.toFun x) (ret.toFun y)
      map_zero_left := fun y => by rw [ret.map_zero, β.map_zero_left]
      map_zero_right := fun x => by rw [ret.map_zero, β.map_zero_right]
      map_add_left := fun x₁ x₂ y => by rw [ret.map_add, β.map_add_left]
      map_add_right := fun x y₁ y₂ => by rw [ret.map_add, β.map_add_right]
      map_smul_mid := fun a x y => by
        dsimp [compHom]
        rw [ret.map_mul, ret.map_mul, hret (ιAB.toFun a)]
        exact β.map_smul_mid a (ret.toFun x) (ret.toFun y)
    }
    rw [evalBilin_map, evalBilin_map]
    have hL : evalBilin gM (fun x y => β.fn (rB.mul b (ret.toFun x)) (ret.toFun y)) e =
        evalBilin gM (fun x y => βC.fn (rC.mul (ιBC.toFun b) x) y) e := by
      apply evalBilin_congr
      intro x y
      dsimp [βC]
      rw [ret.map_mul, hret b]
    have hR : evalBilin gM (fun x y => β.fn (ret.toFun x) (rB.mul b (ret.toFun y))) e =
        evalBilin gM (fun x y => βC.fn x (rC.mul (ιBC.toFun b) y)) e := by
      apply evalBilin_congr
      intro x y
      dsimp [βC]
      rw [ret.map_mul, hret b]
    rw [hL, hR]
    exact hcent M gM βC (ιBC.toFun b)

/-! ### Part 3: Surjection Preservation & Split Product Lifting (Question 2 Positive) -/

theorem surj_preserve :
    ∀ {A B C : Type} (rA : CommRingStr A) (rB : CommRingStr B) (rC : CommRingStr C)
      (ιAB : RingHomStr rA rB) (ιAC : RingHomStr rA rC) (π : RingHomStr rB rC),
      (∀ a : A, π.toFun (ιAB.toFun a) = ιAC.toFun a) →
      Function.Surjective π.toFun →
      IsSeparable rA rB ιAB → IsSeparable rA rC ιAC := by
  intro A B C rA rB rC ιAB ιAC π hπ hsurj ⟨e, hμ, hcent⟩
  refine ⟨e.map (fun p => (π.toFun p.1, π.toFun p.2)), ?_, ?_⟩
  · rw [evalMul_map rB rC π e, hμ, π.map_one]
  · intro M gM β c
    obtain ⟨b, rfl⟩ := hsurj c
    let βB : BilinOver rA rB ιAB gM := {
      fn := fun x y => β.fn (π.toFun x) (π.toFun y)
      map_zero_left := fun y => by rw [π.map_zero, β.map_zero_left]
      map_zero_right := fun x => by rw [π.map_zero, β.map_zero_right]
      map_add_left := fun x₁ x₂ y => by rw [π.map_add, β.map_add_left]
      map_add_right := fun x y₁ y₂ => by rw [π.map_add, β.map_add_right]
      map_smul_mid := fun a x y => by
        rw [π.map_mul, π.map_mul, hπ a]
        exact β.map_smul_mid a (π.toFun x) (π.toFun y)
    }
    rw [evalBilin_map, evalBilin_map]
    have hL : evalBilin gM (fun x y => β.fn (rC.mul (π.toFun b) (π.toFun x)) (π.toFun y)) e =
        evalBilin gM (fun x y => βB.fn (rB.mul b x) y) e := by
      apply evalBilin_congr
      intro x y
      dsimp [βB]
      rw [π.map_mul]
    have hR : evalBilin gM (fun x y => β.fn (π.toFun x) (rC.mul (π.toFun b) (π.toFun y))) e =
        evalBilin gM (fun x y => βB.fn x (rB.mul b y)) e := by
      apply evalBilin_congr
      intro x y
      dsimp [βB]
      rw [π.map_mul]
    rw [hL, hR]
    exact hcent M gM βB b

private theorem evalMul_embedLeft {C D : Type} (rC : CommRingStr C) (rD : CommRingStr D) :
    ∀ e : List (C × C),
      evalMul (prodRing rC rD) (e.map (fun p => ((p.1, rD.zero), (p.2, rD.zero)))) =
      (evalMul rC e, rD.zero)
  | [] => rfl
  | (x, y) :: rest => by
      show (rC.add (rC.mul x y) (evalMul (prodRing rC rD) (rest.map (fun p => ((p.1, rD.zero), (p.2, rD.zero))))).1,
            rD.add (rD.mul rD.zero rD.zero) (evalMul (prodRing rC rD) (rest.map (fun p => ((p.1, rD.zero), (p.2, rD.zero))))).2) =
           (rC.add (rC.mul x y) (evalMul rC rest), rD.zero)
      rw [evalMul_embedLeft rC rD rest, mul_zero_ring, rD.zero_add]

private theorem evalMul_embedRight {C D : Type} (rC : CommRingStr C) (rD : CommRingStr D) :
    ∀ e : List (D × D),
      evalMul (prodRing rC rD) (e.map (fun p => ((rC.zero, p.1), (rC.zero, p.2)))) =
      (rC.zero, evalMul rD e)
  | [] => rfl
  | (x, y) :: rest => by
      show (rC.add (rC.mul rC.zero rC.zero) (evalMul (prodRing rC rD) (rest.map (fun p => ((rC.zero, p.1), (rC.zero, p.2))))).1,
            rD.add (rD.mul x y) (evalMul (prodRing rC rD) (rest.map (fun p => ((rC.zero, p.1), (rC.zero, p.2))))).2) =
           (rC.zero, rD.add (rD.mul x y) (evalMul rD rest))
      rw [evalMul_embedRight rC rD rest, mul_zero_ring, rC.zero_add]

theorem prod_lift :
    ∀ {A C D : Type} (rA : CommRingStr A) (rC : CommRingStr C) (rD : CommRingStr D)
      (ιC : RingHomStr rA rC) (ιD : RingHomStr rA rD),
      IsSeparable rA rC ιC → IsSeparable rA rD ιD →
      IsSeparable rA (prodRing rC rD) (diagHom ιC ιD) := by
  intro A C D rA rC rD ιC ιD ⟨eC, hμC, hcentC⟩ ⟨eD, hμD, hcentD⟩
  let e₁ := eC.map (fun p => ((p.1, rD.zero), (p.2, rD.zero)))
  let e₂ := eD.map (fun p => ((rC.zero, p.1), (rC.zero, p.2)))
  refine ⟨e₁ ++ e₂, ?_, ?_⟩
  · rw [evalMul_append, evalMul_embedLeft, evalMul_embedRight, hμC, hμD]
    dsimp [prodRing]
    exact congrArg₂ Prod.mk (add_zero_ring rC rC.one) (rD.zero_add rD.one)
  · intro M gM β ⟨c, d⟩
    rw [evalBilin_append, evalBilin_append]
    let βC : BilinOver rA rC ιC gM := {
      fn := fun x y => β.fn (x, rD.zero) (y, rD.zero)
      map_zero_left := fun y => β.map_zero_left (y, rD.zero)
      map_zero_right := fun x => β.map_zero_right (x, rD.zero)
      map_add_left := fun x₁ x₂ y => by
        have h : β.fn (rC.add x₁ x₂, rD.add rD.zero rD.zero) (y, rD.zero) =
            gM.add (β.fn (x₁, rD.zero) (y, rD.zero)) (β.fn (x₂, rD.zero) (y, rD.zero)) :=
          β.map_add_left (x₁, rD.zero) (x₂, rD.zero) (y, rD.zero)
        rw [rD.zero_add] at h
        exact h
      map_add_right := fun x y₁ y₂ => by
        have h : β.fn (x, rD.zero) (rC.add y₁ y₂, rD.add rD.zero rD.zero) =
            gM.add (β.fn (x, rD.zero) (y₁, rD.zero)) (β.fn (x, rD.zero) (y₂, rD.zero)) :=
          β.map_add_right (x, rD.zero) (y₁, rD.zero) (y₂, rD.zero)
        rw [rD.zero_add] at h
        exact h
      map_smul_mid := fun a x y => by
        have h : β.fn (rC.mul (ιC.toFun a) x, rD.mul (ιD.toFun a) rD.zero) (y, rD.zero) =
            β.fn (x, rD.zero) (rC.mul (ιC.toFun a) y, rD.mul (ιD.toFun a) rD.zero) :=
          β.map_smul_mid a (x, rD.zero) (y, rD.zero)
        rw [mul_zero_ring] at h
        exact h
    }
    let βD : BilinOver rA rD ιD gM := {
      fn := fun x y => β.fn (rC.zero, x) (rC.zero, y)
      map_zero_left := fun y => β.map_zero_left (rC.zero, y)
      map_zero_right := fun x => β.map_zero_right (rC.zero, x)
      map_add_left := fun x₁ x₂ y => by
        have h : β.fn (rC.add rC.zero rC.zero, rD.add x₁ x₂) (rC.zero, y) =
            gM.add (β.fn (rC.zero, x₁) (rC.zero, y)) (β.fn (rC.zero, x₂) (rC.zero, y)) :=
          β.map_add_left (rC.zero, x₁) (rC.zero, x₂) (rC.zero, y)
        rw [rC.zero_add] at h
        exact h
      map_add_right := fun x y₁ y₂ => by
        have h : β.fn (rC.zero, x) (rC.add rC.zero rC.zero, rD.add y₁ y₂) =
            gM.add (β.fn (rC.zero, x) (rC.zero, y₁)) (β.fn (rC.zero, x) (rC.zero, y₂)) :=
          β.map_add_right (rC.zero, x) (rC.zero, y₁) (rC.zero, y₂)
        rw [rC.zero_add] at h
        exact h
      map_smul_mid := fun a x y => by
        have h : β.fn (rC.mul (ιC.toFun a) rC.zero, rD.mul (ιD.toFun a) x) (rC.zero, y) =
            β.fn (rC.zero, x) (rC.mul (ιC.toFun a) rC.zero, rD.mul (ιD.toFun a) y) :=
          β.map_smul_mid a (rC.zero, x) (rC.zero, y)
        rw [mul_zero_ring] at h
        exact h
    }
    have h1 : evalBilin gM (fun x y => β.fn ((prodRing rC rD).mul (c, d) x) y) e₁ =
        evalBilin gM (fun x y => β.fn x ((prodRing rC rD).mul (c, d) y)) e₁ := by
      dsimp [e₁]
      rw [evalBilin_map gM _ (fun x => (x, rD.zero)),
          evalBilin_map gM _ (fun x => (x, rD.zero))]
      have hL : evalBilin gM (fun x y => β.fn ((prodRing rC rD).mul (c, d) (x, rD.zero)) (y, rD.zero)) eC =
          evalBilin gM (fun x y => βC.fn (rC.mul c x) y) eC := by
        apply evalBilin_congr
        intro x y
        show β.fn (rC.mul c x, rD.mul d rD.zero) (y, rD.zero) = β.fn (rC.mul c x, rD.zero) (y, rD.zero)
        rw [mul_zero_ring]
      have hR : evalBilin gM (fun x y => β.fn (x, rD.zero) ((prodRing rC rD).mul (c, d) (y, rD.zero))) eC =
          evalBilin gM (fun x y => βC.fn x (rC.mul c y)) eC := by
        apply evalBilin_congr
        intro x y
        show β.fn (x, rD.zero) (rC.mul c y, rD.mul d rD.zero) = β.fn (x, rD.zero) (rC.mul c y, rD.zero)
        rw [mul_zero_ring]
      rw [hL, hR]
      exact hcentC M gM βC c
    have h2 : evalBilin gM (fun x y => β.fn ((prodRing rC rD).mul (c, d) x) y) e₂ =
        evalBilin gM (fun x y => β.fn x ((prodRing rC rD).mul (c, d) y)) e₂ := by
      dsimp [e₂]
      rw [evalBilin_map gM _ (fun x => (rC.zero, x)),
          evalBilin_map gM _ (fun x => (rC.zero, x))]
      have hL : evalBilin gM (fun x y => β.fn ((prodRing rC rD).mul (c, d) (rC.zero, x)) (rC.zero, y)) eD =
          evalBilin gM (fun x y => βD.fn (rD.mul d x) y) eD := by
        apply evalBilin_congr
        intro x y
        show β.fn (rC.mul c rC.zero, rD.mul d x) (rC.zero, y) = β.fn (rC.zero, rD.mul d x) (rC.zero, y)
        rw [mul_zero_ring]
      have hR : evalBilin gM (fun x y => β.fn (rC.zero, x) ((prodRing rC rD).mul (c, d) (rC.zero, y))) eD =
          evalBilin gM (fun x y => βD.fn x (rD.mul d y)) eD := by
        apply evalBilin_congr
        intro x y
        show β.fn (rC.zero, x) (rC.mul c rC.zero, rD.mul d y) = β.fn (rC.zero, x) (rC.zero, rD.mul d y)
        rw [mul_zero_ring]
      rw [hL, hR]
      exact hcentD M gM βD d
    rw [h1, h2]

/-! ### Parts 4 & 5: Concrete Non-Degenerate Witnesses (`ℤ ↪ B ↪ ℤ × ℤ`, `B ↠ ℤ`) -/

private def idHom {A : Type} (rA : CommRingStr A) : RingHomStr rA rA where
  toFun := id
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private theorem self_separable {A : Type} (rA : CommRingStr A) :
    IsSeparable rA rA (idHom rA) := by
  refine ⟨[(rA.one, rA.one)], ?_, ?_⟩
  · dsimp [evalMul]
    rw [rA.one_mul, add_zero_ring]
  · intro M gM β a
    dsimp [evalBilin]
    rw [add_zero_ab, add_zero_ab]
    exact β.map_smul_mid a rA.one rA.one

private theorem sep_of_hom_eq {A R : Type} (rA : CommRingStr A) (rR : CommRingStr R)
    {ι₁ ι₂ : RingHomStr rA rR} (h : ∀ a, ι₁.toFun a = ι₂.toFun a)
    (hs : IsSeparable rA rR ι₁) : IsSeparable rA rR ι₂ := by
  rcases hs with ⟨e, hμ, hcent⟩
  refine ⟨e, hμ, ?_⟩
  intro M gM β r
  let β₁ : BilinOver rA rR ι₁ gM := {
    fn := β.fn
    map_zero_left := β.map_zero_left
    map_zero_right := β.map_zero_right
    map_add_left := β.map_add_left
    map_add_right := β.map_add_right
    map_smul_mid := fun a x y => by
      rw [h a]
      exact β.map_smul_mid a x y
  }
  exact hcent M gM β₁ r

private def intAbGroup : AbGroupStr Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

private def betaTest : BilinOver intRing subParityRing intToSubParity intAbGroup where
  fn := fun p q => p.1 * q.2
  map_zero_left := fun _ => Int.zero_mul _
  map_zero_right := fun _ => Int.mul_zero _
  map_add_left := fun _ _ _ => Int.add_mul _ _ _
  map_add_right := fun _ _ _ => Int.mul_add _ _ _
  map_smul_mid := fun a ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ => by
    show (a * x₁) * y₂ = x₁ * (a * y₂ + 0 * y₁ + 2 * 0 * y₂)
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
    ac_rfl

private theorem evalBilin_left_eps :
    ∀ e : List ((Int × Int) × (Int × Int)),
      evalBilin intAbGroup (fun x y => betaTest.fn (subParityRing.mul (0, 1) x) y) e = 0
  | [] => rfl
  | (⟨x₁, x₂⟩, ⟨y₁, y₂⟩) :: rest => by
      show (0 * x₁) * y₂ +
        evalBilin intAbGroup (fun x y => betaTest.fn (subParityRing.mul (0, 1) x) y) rest = 0
      rw [evalBilin_left_eps rest, Int.zero_mul, Int.zero_mul]
      rfl

private theorem evalBilin_right_eps :
    ∀ e : List ((Int × Int) × (Int × Int)),
      evalBilin intAbGroup (fun x y => betaTest.fn x (subParityRing.mul (0, 1) y)) e =
      (evalMul subParityRing e).1 + 2 * evalBilin intAbGroup betaTest.fn e
  | [] => rfl
  | (⟨x₁, x₂⟩, ⟨y₁, y₂⟩) :: rest => by
      show x₁ * (0 * y₂ + 1 * y₁ + 2 * 1 * y₂) +
          evalBilin intAbGroup (fun x y => betaTest.fn x (subParityRing.mul (0, 1) y)) rest =
        x₁ * y₁ + (evalMul subParityRing rest).1 +
          2 * (x₁ * y₂ + evalBilin intAbGroup betaTest.fn rest)
      rw [evalBilin_right_eps rest]
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.mul_one, Int.mul_add]
      ac_rfl

private theorem subParity_not_separable :
    ¬ IsSeparable intRing subParityRing intToSubParity := by
  rintro ⟨e, hμ, hcent⟩
  have h0 := hcent Int intAbGroup betaTest (0, 1)
  rw [evalBilin_left_eps e, evalBilin_right_eps e, hμ] at h0
  dsimp [subParityRing] at h0
  have hmod := congrArg (fun z : Int => z % 2) h0
  have h1 : (1 + 2 * evalBilin intAbGroup betaTest.fn e) % 2 = 1 := by
    rw [Int.add_mul_emod_self_left]
    rfl
  rw [h1] at hmod
  exact absurd hmod (by decide)

private theorem subParityToProd_inj : Function.Injective subParityToProd.toFun := by
  rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h
  have ha : a₁ = a₂ := congrArg Prod.fst h
  have hb : a₁ + 2 * k₁ = a₂ + 2 * k₂ := congrArg Prod.snd h
  subst ha
  have h2k : 2 * k₁ = 2 * k₂ := Int.add_left_cancel hb
  have hk : k₁ = k₂ := by
    have hdiv := congrArg (fun z : Int => z / 2) h2k
    rw [Int.mul_ediv_cancel_left k₁ (by decide : (2 : Int) ≠ 0),
        Int.mul_ediv_cancel_left k₂ (by decide : (2 : Int) ≠ 0)] at hdiv
    exact hdiv
  exact congrArg₂ Prod.mk rfl hk

theorem witness_q1 :
    Function.Injective intToSubParity.toFun ∧
    Function.Injective subParityToProd.toFun ∧
    IsSeparable intRing (prodRing intRing intRing) (compHom subParityToProd intToSubParity) ∧
    IsSeparable subParityRing (prodRing intRing intRing) subParityToProd ∧
    ¬ IsSeparable intRing subParityRing intToSubParity := by
  have hProd : IsSeparable intRing (prodRing intRing intRing)
      (compHom subParityToProd intToSubParity) := by
    apply sep_of_hom_eq intRing (prodRing intRing intRing)
      (ι₁ := diagHom (idHom intRing) (idHom intRing))
    · intro a
      dsimp [diagHom, idHom, compHom, subParityToProd, intToSubParity]
      exact congrArg₂ Prod.mk rfl (by simp only [Int.add_zero])
    · exact prod_lift intRing intRing intRing (idHom intRing) (idHom intRing)
        (self_separable intRing) (self_separable intRing)
  refine ⟨fun _ _ h => congrArg Prod.fst h,
          subParityToProd_inj,
          hProd,
          tower_descent intRing subParityRing (prodRing intRing intRing)
            intToSubParity subParityToProd hProd,
          subParity_not_separable⟩

theorem witness_q2 :
    Function.Surjective subParityProj.toFun ∧
    (∀ a : Int, subParityProj.toFun (intToSubParity.toFun a) = a) ∧
    IsSeparable intRing intRing (compHom subParityProj intToSubParity) ∧
    ¬ IsSeparable intRing subParityRing intToSubParity := by
  refine ⟨fun a => ⟨(a, 0), rfl⟩,
          fun _ => rfl,
          sep_of_hom_eq intRing intRing (fun _ => rfl) (self_separable intRing),
          subParity_not_separable⟩

end OMA.P_mo_275773

/-! ### Final Theorem Binding (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_275773.main :=
  ⟨OMA.P_mo_275773.tower_descent,
   OMA.P_mo_275773.retraction_descent,
   ⟨OMA.P_mo_275773.surj_preserve, OMA.P_mo_275773.prod_lift⟩,
   OMA.P_mo_275773.witness_q1,
   OMA.P_mo_275773.witness_q2⟩
