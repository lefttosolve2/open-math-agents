import OMAStatements.S_mo_240061

open OMA.S_mo_240061

/-! ### Part 0: Abelian group and Koszul sign helpers -/

private theorem alg_add_zero (E : MinimalAInfAlg) (x : E.A) : E.add x E.zero = x := by
  rw [E.add_comm, E.zero_add]

private theorem alg_neg_add (E : MinimalAInfAlg) (x : E.A) : E.add (E.neg x) x = E.zero := by
  rw [E.add_comm, E.add_neg]

private theorem alg_neg_unique (E : MinimalAInfAlg) {x y : E.A}
    (h : E.add x y = E.zero) : y = E.neg x := by
  calc
    y = E.add E.zero y := (E.zero_add y).symm
    _ = E.add (E.add (E.neg x) x) y := by rw [alg_neg_add]
    _ = E.add (E.neg x) (E.add x y) := E.add_assoc (E.neg x) x y
    _ = E.add (E.neg x) E.zero := by rw [h]
    _ = E.neg x := alg_add_zero E (E.neg x)

private theorem alg_neg_zero (E : MinimalAInfAlg) : E.neg E.zero = E.zero :=
  (alg_neg_unique E (E.zero_add E.zero)).symm

private theorem alg_neg_neg (E : MinimalAInfAlg) (x : E.A) : E.neg (E.neg x) = x :=
  (alg_neg_unique E (alg_neg_add E x)).symm

private theorem alg_neg_add_dist (E : MinimalAInfAlg) (x y : E.A) :
    E.neg (E.add x y) = E.add (E.neg x) (E.neg y) := by
  symm
  apply alg_neg_unique E
  rw [E.add_assoc x y, ← E.add_assoc y (E.neg x), E.add_comm y (E.neg x),
      E.add_assoc (E.neg x) y, E.add_neg, alg_add_zero, E.add_neg]

private theorem alg_swap2 (E : MinimalAInfAlg) (a b c d : E.A) :
    E.add (E.add a b) (E.add c d) = E.add (E.add a c) (E.add b d) := by
  rw [E.add_assoc a b (E.add c d), ← E.add_assoc b c d, E.add_comm b c,
      E.add_assoc c b d, ← E.add_assoc a c (E.add b d)]

private theorem alg_m2_zero_left (E : MinimalAInfAlg) (y : E.A) : E.m2 E.zero y = E.zero := by
  have h : E.m2 E.zero y = E.add (E.m2 E.zero y) (E.m2 E.zero y) := by
    conv => lhs; rw [← E.zero_add E.zero]
    exact E.m2_add_left E.zero E.zero y
  calc
    E.m2 E.zero y = E.add (E.m2 E.zero y) E.zero := (alg_add_zero E _).symm
    _ = E.add (E.m2 E.zero y) (E.add (E.m2 E.zero y) (E.neg (E.m2 E.zero y))) := by
        rw [E.add_neg]
    _ = E.add (E.add (E.m2 E.zero y) (E.m2 E.zero y)) (E.neg (E.m2 E.zero y)) :=
        (E.add_assoc _ _ _).symm
    _ = E.add (E.m2 E.zero y) (E.neg (E.m2 E.zero y)) := by rw [← h]
    _ = E.zero := E.add_neg _

private theorem alg_m2_zero_right (E : MinimalAInfAlg) (x : E.A) : E.m2 x E.zero = E.zero := by
  have h : E.m2 x E.zero = E.add (E.m2 x E.zero) (E.m2 x E.zero) := by
    conv => lhs; rw [← E.zero_add E.zero]
    exact E.m2_add_right x E.zero E.zero
  calc
    E.m2 x E.zero = E.add (E.m2 x E.zero) E.zero := (alg_add_zero E _).symm
    _ = E.add (E.m2 x E.zero) (E.add (E.m2 x E.zero) (E.neg (E.m2 x E.zero))) := by
        rw [E.add_neg]
    _ = E.add (E.add (E.m2 x E.zero) (E.m2 x E.zero)) (E.neg (E.m2 x E.zero)) :=
        (E.add_assoc _ _ _).symm
    _ = E.add (E.m2 x E.zero) (E.neg (E.m2 x E.zero)) := by rw [← h]
    _ = E.zero := E.add_neg _

private theorem alg_m2_neg_left (E : MinimalAInfAlg) (x y : E.A) :
    E.m2 (E.neg x) y = E.neg (E.m2 x y) := by
  apply alg_neg_unique E
  rw [← E.m2_add_left, E.add_neg, alg_m2_zero_left]

private theorem alg_m2_neg_right (E : MinimalAInfAlg) (x y : E.A) :
    E.m2 x (E.neg y) = E.neg (E.m2 x y) := by
  apply alg_neg_unique E
  rw [← E.m2_add_right, E.add_neg, alg_m2_zero_right]

private theorem alg_m3_zero_1 (E : MinimalAInfAlg) (y z : E.A) : E.m3 E.zero y z = E.zero := by
  have h : E.m3 E.zero y z = E.add (E.m3 E.zero y z) (E.m3 E.zero y z) := by
    conv => lhs; rw [← E.zero_add E.zero]
    exact E.m3_add_1 E.zero E.zero y z
  calc
    E.m3 E.zero y z = E.add (E.m3 E.zero y z) E.zero := (alg_add_zero E _).symm
    _ = E.add (E.m3 E.zero y z) (E.add (E.m3 E.zero y z) (E.neg (E.m3 E.zero y z))) := by
        rw [E.add_neg]
    _ = E.add (E.add (E.m3 E.zero y z) (E.m3 E.zero y z)) (E.neg (E.m3 E.zero y z)) :=
        (E.add_assoc _ _ _).symm
    _ = E.add (E.m3 E.zero y z) (E.neg (E.m3 E.zero y z)) := by rw [← h]
    _ = E.zero := E.add_neg _

private theorem alg_m3_zero_3 (E : MinimalAInfAlg) (x y : E.A) : E.m3 x y E.zero = E.zero := by
  have h : E.m3 x y E.zero = E.add (E.m3 x y E.zero) (E.m3 x y E.zero) := by
    conv => lhs; rw [← E.zero_add E.zero]
    exact E.m3_add_3 x y E.zero E.zero
  calc
    E.m3 x y E.zero = E.add (E.m3 x y E.zero) E.zero := (alg_add_zero E _).symm
    _ = E.add (E.m3 x y E.zero) (E.add (E.m3 x y E.zero) (E.neg (E.m3 x y E.zero))) := by
        rw [E.add_neg]
    _ = E.add (E.add (E.m3 x y E.zero) (E.m3 x y E.zero)) (E.neg (E.m3 x y E.zero)) :=
        (E.add_assoc _ _ _).symm
    _ = E.add (E.m3 x y E.zero) (E.neg (E.m3 x y E.zero)) := by rw [← h]
    _ = E.zero := E.add_neg _

private theorem alg_g_zero_left (E : MinimalAInfAlg) (g : DegNeg1Map E) (y : E.A) :
    g.toFun E.zero y = E.zero := by
  have h : g.toFun E.zero y = E.add (g.toFun E.zero y) (g.toFun E.zero y) := by
    conv => lhs; rw [← E.zero_add E.zero]
    exact g.map_add_left E.zero E.zero y
  calc
    g.toFun E.zero y = E.add (g.toFun E.zero y) E.zero := (alg_add_zero E _).symm
    _ = E.add (g.toFun E.zero y) (E.add (g.toFun E.zero y) (E.neg (g.toFun E.zero y))) := by
        rw [E.add_neg]
    _ = E.add (E.add (g.toFun E.zero y) (g.toFun E.zero y)) (E.neg (g.toFun E.zero y)) :=
        (E.add_assoc _ _ _).symm
    _ = E.add (g.toFun E.zero y) (E.neg (g.toFun E.zero y)) := by rw [← h]
    _ = E.zero := E.add_neg _

private theorem alg_g_zero_right (E : MinimalAInfAlg) (g : DegNeg1Map E) (x : E.A) :
    g.toFun x E.zero = E.zero := by
  have h : g.toFun x E.zero = E.add (g.toFun x E.zero) (g.toFun x E.zero) := by
    conv => lhs; rw [← E.zero_add E.zero]
    exact g.map_add_right x E.zero E.zero
  calc
    g.toFun x E.zero = E.add (g.toFun x E.zero) E.zero := (alg_add_zero E _).symm
    _ = E.add (g.toFun x E.zero) (E.add (g.toFun x E.zero) (E.neg (g.toFun x E.zero))) := by
        rw [E.add_neg]
    _ = E.add (E.add (g.toFun x E.zero) (g.toFun x E.zero)) (E.neg (g.toFun x E.zero)) :=
        (E.add_assoc _ _ _).symm
    _ = E.add (g.toFun x E.zero) (E.neg (g.toFun x E.zero)) := by rw [← h]
    _ = E.zero := E.add_neg _

private theorem alg_signAct_zero (E : MinimalAInfAlg) (p : Nat) :
    signAct E.neg p E.zero = E.zero := by
  unfold signAct
  split
  · rfl
  · exact alg_neg_zero E

private theorem alg_signAct_add (E : MinimalAInfAlg) (p : Nat) (x y : E.A) :
    signAct E.neg p (E.add x y) = E.add (signAct E.neg p x) (signAct E.neg p y) := by
  unfold signAct
  split
  · rfl
  · exact alg_neg_add_dist E x y

private theorem alg_signAct_neg (E : MinimalAInfAlg) (p : Nat) (x : E.A) :
    signAct E.neg p (E.neg x) = E.neg (signAct E.neg p x) := by
  unfold signAct
  split
  · rfl
  · rfl

private theorem alg_signAct_m2_left (E : MinimalAInfAlg) (p : Nat) (x y : E.A) :
    E.m2 (signAct E.neg p x) y = signAct E.neg p (E.m2 x y) := by
  unfold signAct
  split
  · rfl
  · exact alg_m2_neg_left E x y

private theorem alg_signAct_m2_right (E : MinimalAInfAlg) (p : Nat) (x y : E.A) :
    E.m2 x (signAct E.neg p y) = signAct E.neg p (E.m2 x y) := by
  unfold signAct
  split
  · rfl
  · exact alg_m2_neg_right E x y

private theorem alg_signAct_comp (E : MinimalAInfAlg) (p q : Nat) (x : E.A) :
    signAct E.neg p (signAct E.neg q x) = signAct E.neg (p + q) x := by
  unfold signAct
  have hmod : (p + q) % 2 = (p % 2 + q % 2) % 2 := Nat.add_mod p q 2
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;>
  simp [hp, hq, hmod, alg_neg_neg]

/-! ### Part 1: Hochschild 3-coboundaries and Formality Criterion -/

private theorem part1_coboundary_cocycle (E : MinimalAInfAlg) (g : DegNeg1Map E)
    (p q : Nat) (a b c d : E.A) :
    E.add (E.m2 (deltaHH E g p a b c) d) (signAct E.neg p (E.m2 a (deltaHH E g q b c d))) =
    E.add (E.add (deltaHH E g (p + q) (E.m2 a b) c d)
                 (E.neg (deltaHH E g p a (E.m2 b c) d)))
          (deltaHH E g p a b (E.m2 c d)) := by
  dsimp only [deltaHH, MinimalAInfAlg.sub]
  rw [E.m2_add_left, E.m2_add_left, E.m2_add_left,
      alg_m2_neg_left, alg_m2_neg_left, alg_signAct_m2_left,
      E.m2_add_right, E.m2_add_right, E.m2_add_right,
      alg_m2_neg_right, alg_m2_neg_right, alg_signAct_m2_right,
      alg_signAct_add, alg_signAct_add, alg_signAct_add,
      alg_signAct_neg, alg_signAct_neg, alg_signAct_comp,
      alg_neg_add_dist, alg_neg_add_dist, alg_neg_add_dist, alg_neg_neg, alg_neg_neg,
      ← E.m2_assoc a b (g.toFun c d), ← E.m2_assoc a b c, ← E.m2_assoc b c d,
      ← E.m2_assoc (g.toFun a b) c d, ← E.m2_assoc a (g.toFun b c) d]
  generalize signAct E.neg (p + q) (E.m2 (E.m2 a b) (g.toFun c d)) = t1
  generalize g.toFun (E.m2 (E.m2 a b) c) d = t2
  generalize g.toFun (E.m2 a b) (E.m2 c d) = t3
  generalize E.m2 (g.toFun (E.m2 a b) c) d = t4
  generalize signAct E.neg p (E.m2 a (g.toFun (E.m2 b c) d)) = t5
  generalize g.toFun a (E.m2 (E.m2 b c) d) = t6
  generalize E.m2 (g.toFun a (E.m2 b c)) d = t7
  generalize signAct E.neg p (E.m2 a (g.toFun b (E.m2 c d))) = t8
  generalize E.m2 (E.m2 (g.toFun a b) c) d = t9
  generalize signAct E.neg p (E.m2 (E.m2 a (g.toFun b c)) d) = t10
  have hLHS :
      E.add (E.add (E.add (E.add t10 (E.neg t4)) t7) (E.neg t9))
            (E.add (E.add (E.add t1 (E.neg t5)) t8) (E.neg t10)) =
      E.add (E.add (E.add t1 (E.neg t4)) (E.add t7 (E.neg t9)))
            (E.add (E.neg t5) t8) := by
    have hL1 : E.add (E.add (E.add t10 (E.neg t4)) t7) (E.neg t9) =
               E.add t10 (E.add (E.neg t4) (E.add t7 (E.neg t9))) := by
      rw [E.add_assoc t10 (E.neg t4) t7, E.add_assoc t10 (E.add (E.neg t4) t7) (E.neg t9),
          E.add_assoc (E.neg t4) t7 (E.neg t9)]
    have hL2 : E.add (E.add (E.add t1 (E.neg t5)) t8) (E.neg t10) =
               E.add (E.neg t10) (E.add t1 (E.add (E.neg t5) t8)) := by
      rw [E.add_comm _ (E.neg t10), E.add_assoc t1 (E.neg t5) t8]
    rw [hL1, hL2, alg_swap2 E t10 _ (E.neg t10) _, E.add_neg, E.zero_add,
        alg_swap2 E (E.neg t4) (E.add t7 (E.neg t9)) t1 (E.add (E.neg t5) t8),
        E.add_comm (E.neg t4) t1,
        E.add_comm (E.add t7 (E.neg t9)) (E.add (E.neg t5) t8),
        ← E.add_assoc (E.add t1 (E.neg t4)) (E.add (E.neg t5) t8) (E.add t7 (E.neg t9)),
        E.add_assoc (E.add t1 (E.neg t4)) (E.add (E.neg t5) t8),
        E.add_comm (E.add (E.neg t5) t8) (E.add t7 (E.neg t9)),
        ← E.add_assoc]
  have hRHS :
      E.add (E.add (E.add (E.add (E.add t1 (E.neg t2)) t3) (E.neg t4))
                   (E.add (E.add (E.add (E.neg t5) t2) (E.neg t6)) t7))
            (E.add (E.add (E.add t8 (E.neg t3)) t6) (E.neg t9)) =
      E.add (E.add (E.add t1 (E.neg t4)) (E.add t7 (E.neg t9)))
            (E.add (E.neg t5) t8) := by
    have h12 :
        E.add (E.add (E.add (E.add t1 (E.neg t2)) t3) (E.neg t4))
              (E.add (E.add (E.add (E.neg t5) t2) (E.neg t6)) t7) =
        E.add (E.add (E.add t1 (E.neg t4)) (E.add (E.neg t5) t7))
              (E.add t3 (E.neg t6)) := by
      have ha : E.add (E.add (E.add t1 (E.neg t2)) t3) (E.neg t4) =
                E.add (E.add (E.add t1 (E.neg t4)) t3) (E.neg t2) := by
        rw [E.add_assoc t1 (E.neg t2) t3, E.add_comm (E.neg t2) t3, ← E.add_assoc t1 t3 (E.neg t2),
            E.add_assoc (E.add t1 t3) (E.neg t2) (E.neg t4), E.add_comm (E.neg t2) (E.neg t4),
            ← E.add_assoc (E.add t1 t3) (E.neg t4) (E.neg t2),
            E.add_assoc t1 t3 (E.neg t4), E.add_comm t3 (E.neg t4), ← E.add_assoc t1 (E.neg t4) t3]
      have hb : E.add (E.add (E.add (E.neg t5) t2) (E.neg t6)) t7 =
                E.add t2 (E.add (E.add (E.neg t5) t7) (E.neg t6)) := by
        rw [E.add_comm (E.neg t5) t2, E.add_assoc t2 (E.neg t5) (E.neg t6),
            E.add_assoc t2 (E.add (E.neg t5) (E.neg t6)) t7,
            E.add_assoc (E.neg t5) (E.neg t6) t7, E.add_comm (E.neg t6) t7,
            ← E.add_assoc (E.neg t5) t7 (E.neg t6)]
      rw [ha, hb, E.add_assoc _ (E.neg t2), ← E.add_assoc (E.neg t2) t2,
          alg_neg_add, E.zero_add,
          alg_swap2 E (E.add t1 (E.neg t4)) t3 (E.add (E.neg t5) t7) (E.neg t6)]
    have h3 : E.add (E.add (E.add t8 (E.neg t3)) t6) (E.neg t9) =
              E.add (E.add (E.neg t3) t6) (E.add t8 (E.neg t9)) := by
      rw [E.add_comm t8 (E.neg t3), E.add_assoc (E.neg t3) t8 t6, E.add_comm t8 t6,
          ← E.add_assoc (E.neg t3) t6 t8, E.add_assoc (E.add (E.neg t3) t6) t8 (E.neg t9)]
    have hcancel : E.add (E.add t3 (E.neg t6)) (E.add (E.neg t3) t6) = E.zero := by
      rw [alg_swap2 E t3 (E.neg t6) (E.neg t3) t6, E.add_neg, alg_neg_add, E.zero_add]
    rw [h12, h3, E.add_assoc _ (E.add t3 (E.neg t6)),
        ← E.add_assoc (E.add t3 (E.neg t6)) (E.add (E.neg t3) t6),
        hcancel, E.zero_add,
        E.add_assoc (E.add t1 (E.neg t4)) (E.add (E.neg t5) t7) (E.add t8 (E.neg t9)),
        alg_swap2 E (E.neg t5) t7 t8 (E.neg t9),
        E.add_comm (E.add (E.neg t5) t8) (E.add t7 (E.neg t9)),
        ← E.add_assoc]
  exact hLHS.trans hRHS.symm

private def formalize (E : MinimalAInfAlg) : MinimalAInfAlg where
  A := E.A
  zero := E.zero
  add := E.add
  neg := E.neg
  one := E.one
  isHom := E.isHom
  m2 := E.m2
  m3 := fun _ _ _ => E.zero
  add_assoc := E.add_assoc
  add_comm := E.add_comm
  zero_add := E.zero_add
  add_neg := E.add_neg
  hom_zero := E.hom_zero
  hom_add := E.hom_add
  hom_neg := E.hom_neg
  hom_one := E.hom_one
  m2_add_left := E.m2_add_left
  m2_add_right := E.m2_add_right
  m2_assoc := E.m2_assoc
  m2_one_left := E.m2_one_left
  m2_one_right := E.m2_one_right
  m2_hom := E.m2_hom
  m3_add_1 := fun _ _ _ _ => (E.zero_add E.zero).symm
  m3_add_2 := fun _ _ _ _ => (E.zero_add E.zero).symm
  m3_add_3 := fun _ _ _ _ => (E.zero_add E.zero).symm
  m3_one_1 := fun _ _ => rfl
  m3_one_2 := fun _ _ => rfl
  m3_one_3 := fun _ _ => rfl
  m3_hom := fun p q r _ _ _ _ _ _ _ => E.hom_zero (p + q + r - 1)
  m3_deg0 := fun _ _ _ _ _ _ => rfl
  stasheff4 := fun p a _ _ d _ => by
    rw [alg_m2_zero_left, alg_m2_zero_right, alg_signAct_zero, alg_neg_zero,
        E.zero_add, E.zero_add]
  stasheff5 := fun p q _ _ _ _ _ _ _ => by
    rw [alg_signAct_zero, alg_signAct_zero, E.zero_add, E.zero_add]

private theorem qiso_f1_zero {E B : MinimalAInfAlg} (f : AInfQuasiIso E B) :
    f.f1 E.zero = B.zero := by
  have h : f.f1 E.zero = B.add (f.f1 E.zero) (f.f1 E.zero) := by
    conv => lhs; rw [← E.zero_add E.zero]
    exact f.f1_add E.zero E.zero
  calc
    f.f1 E.zero = B.add (f.f1 E.zero) B.zero := (alg_add_zero B _).symm
    _ = B.add (f.f1 E.zero) (B.add (f.f1 E.zero) (B.neg (f.f1 E.zero))) := by rw [B.add_neg]
    _ = B.add (B.add (f.f1 E.zero) (f.f1 E.zero)) (B.neg (f.f1 E.zero)) := (B.add_assoc _ _ _).symm
    _ = B.add (f.f1 E.zero) (B.neg (f.f1 E.zero)) := by rw [← h]
    _ = B.zero := B.add_neg _

private theorem qiso_inv_add {E B : MinimalAInfAlg} (f : AInfQuasiIso E B) (x y : B.A) :
    f.f1.symm (B.add x y) = E.add (f.f1.symm x) (f.f1.symm y) := by
  apply f.f1.injective
  rw [f.f1_add, f.f1.apply_symm_apply, f.f1.apply_symm_apply, f.f1.apply_symm_apply]

private theorem qiso_inv_zero {E B : MinimalAInfAlg} (f : AInfQuasiIso E B) :
    f.f1.symm B.zero = E.zero := by
  apply f.f1.injective
  rw [f.f1.apply_symm_apply, qiso_f1_zero]

private theorem qiso_inv_neg {E B : MinimalAInfAlg} (f : AInfQuasiIso E B) (x : B.A) :
    f.f1.symm (B.neg x) = E.neg (f.f1.symm x) := by
  apply alg_neg_unique E
  rw [← qiso_inv_add, B.add_neg, qiso_inv_zero]

private theorem qiso_inv_signAct {E B : MinimalAInfAlg} (f : AInfQuasiIso E B)
    (p : Nat) (x : B.A) :
    f.f1.symm (signAct B.neg p x) = signAct E.neg p (f.f1.symm x) := by
  unfold signAct
  split
  · rfl
  · exact qiso_inv_neg f x

private theorem qiso_inv_m2 {E B : MinimalAInfAlg} (f : AInfQuasiIso E B) (x y : B.A) :
    f.f1.symm (B.m2 x y) = E.m2 (f.f1.symm x) (f.f1.symm y) := by
  apply f.f1.injective
  rw [f.map_m2, f.f1.apply_symm_apply, f.f1.apply_symm_apply, f.f1.apply_symm_apply]

private theorem part1_formal_iff (E : MinimalAInfAlg) :
    IsFormal E ↔
      ∃ g : DegNeg1Map E, ∀ p : Nat, ∀ a b c : E.A,
        E.isHom p a → E.m3 a b c = deltaHH E g p a b c := by
  constructor
  · rintro ⟨B, hBm3, ⟨f⟩⟩
    refine ⟨{
      toFun := fun x y => f.f1.symm (f.f2 x y)
      map_add_left := fun x1 x2 y => by rw [f.f2_add_left, qiso_inv_add]
      map_add_right := fun x y1 y2 => by rw [f.f2_add_right, qiso_inv_add]
      map_hom := fun p q x y hx hy hpq => f.f1_inv_hom _ _ (f.f2_hom p q x y hx hy hpq)
      map_deg0 := fun x y hx hy => by rw [f.f2_deg0 x y hx hy, qiso_inv_zero]
    }, ?_⟩
    intro p a b c ha
    have hm := congrArg f.f1.symm (f.map_m3 p a b c ha)
    rw [hBm3, B.zero_add,
        qiso_inv_add, qiso_inv_add, qiso_inv_neg, f.f1.symm_apply_apply,
        qiso_inv_add, qiso_inv_signAct, qiso_inv_m2, f.f1.symm_apply_apply,
        qiso_inv_neg, qiso_inv_m2, f.f1.symm_apply_apply] at hm
    dsimp only [deltaHH, MinimalAInfAlg.sub]
    generalize E.m3 a b c = M at hm ⊢
    generalize f.f1.symm (f.f2 (E.m2 a b) c) = U at hm ⊢
    generalize f.f1.symm (f.f2 a (E.m2 b c)) = V at hm ⊢
    generalize signAct E.neg p (E.m2 a (f.f1.symm (f.f2 b c))) = S at hm ⊢
    generalize E.m2 (f.f1.symm (f.f2 a b)) c = W at hm ⊢
    have hstep := congrArg (fun t => E.add t (E.add V (E.neg U))) hm
    have hL : E.add (E.add (E.add M U) (E.neg V)) (E.add V (E.neg U)) = M := by
      rw [E.add_assoc (E.add M U) (E.neg V) (E.add V (E.neg U)),
          ← E.add_assoc (E.neg V) V (E.neg U), alg_neg_add, E.zero_add,
          E.add_assoc M U (E.neg U), E.add_neg, alg_add_zero]
    have hR : E.add (E.add S (E.neg W)) (E.add V (E.neg U)) =
              E.add (E.add (E.add S (E.neg U)) V) (E.neg W) := by
      rw [E.add_comm V (E.neg U), alg_swap2 E S (E.neg W) (E.neg U) V,
          E.add_comm (E.neg W) V, ← E.add_assoc]
    rw [hL, hR] at hstep
    exact hstep
  · rintro ⟨g, hg⟩
    refine ⟨formalize E, fun _ _ _ => rfl, ⟨{
      f1 := Equiv.refl E.A
      f2 := g.toFun
      f1_add := fun _ _ => rfl
      f1_hom := fun _ _ h => h
      f1_inv_hom := fun _ _ h => h
      f2_add_left := g.map_add_left
      f2_add_right := g.map_add_right
      f2_hom := g.map_hom
      f2_deg0 := g.map_deg0
      map_m2 := fun _ _ => rfl
      map_m3 := fun p a b c ha => by
        change E.add (E.add (E.m3 a b c) (g.toFun (E.m2 a b) c)) (E.neg (g.toFun a (E.m2 b c))) =
               E.add (E.add E.zero (signAct E.neg p (E.m2 a (g.toFun b c))))
                     (E.neg (E.m2 (g.toFun a b) c))
        rw [hg p a b c ha, E.zero_add]
        dsimp only [deltaHH, MinimalAInfAlg.sub]
        generalize signAct E.neg p (E.m2 a (g.toFun b c)) = S
        generalize g.toFun (E.m2 a b) c = U
        generalize g.toFun a (E.m2 b c) = V
        generalize E.m2 (g.toFun a b) c = W
        rw [E.add_assoc (E.add (E.add S (E.neg U)) V) (E.neg W) U,
            E.add_comm (E.neg W) U, ← E.add_assoc (E.add (E.add S (E.neg U)) V) U (E.neg W),
            E.add_assoc (E.add S (E.neg U)) V U, E.add_comm V U,
            ← E.add_assoc (E.add S (E.neg U)) U V,
            E.add_assoc S (E.neg U) U, alg_neg_add, alg_add_zero,
            E.add_assoc (E.add S V) (E.neg W) (E.neg V),
            E.add_comm (E.neg W) (E.neg V), ← E.add_assoc (E.add S V) (E.neg V) (E.neg W),
            E.add_assoc S V (E.neg V), E.add_neg, alg_add_zero]
    }⟩⟩

/-! ### Part 2: Explicit Counterexample to MO-240061 -/

private structure CexEl where
  c1 : Int
  cEps : Int
  cX : Int
  cY : Int
  cZ : Int

private theorem cexEl_ext {u v : CexEl}
    (h1 : u.c1 = v.c1) (h2 : u.cEps = v.cEps) (h3 : u.cX = v.cX)
    (h4 : u.cY = v.cY) (h5 : u.cZ = v.cZ) : u = v := by
  cases u; cases v; cases h1; cases h2; cases h3; cases h4; cases h5; rfl

private def cexIsHom (n : Nat) (u : CexEl) : Prop :=
  match n with
  | 0 => u.cX = 0 ∧ u.cY = 0 ∧ u.cZ = 0
  | 1 => u.c1 = 0 ∧ u.cEps = 0 ∧ u.cY = 0 ∧ u.cZ = 0
  | 3 => u.c1 = 0 ∧ u.cEps = 0 ∧ u.cX = 0
  | _ => u.c1 = 0 ∧ u.cEps = 0 ∧ u.cX = 0 ∧ u.cY = 0 ∧ u.cZ = 0

private theorem cex_mul_assoc_coord (a1 a2 b1 b2 c1 c2 : Int) :
    (a1 * b1) * c2 + (a1 * b2 + a2 * b1) * c1 =
    a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
      ← Int.add_assoc]

private theorem cex_add_mul_coord (a1 a2 b1 b2 c1 c2 : Int) :
    (a1 + b1) * c2 + (a2 + b2) * c1 = (a1 * c2 + a2 * c1) + (b1 * c2 + b2 * c1) := by
  rw [Int.add_mul, Int.add_mul, Int.add_assoc, ← Int.add_assoc (b1 * c2),
      Int.add_comm (b1 * c2) (a2 * c1), Int.add_assoc (a2 * c1), ← Int.add_assoc]

private theorem cex_mul_add_coord (a1 a2 b1 b2 c1 c2 : Int) :
    a1 * (b2 + c2) + a2 * (b1 + c1) = (a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1) := by
  rw [Int.mul_add, Int.mul_add, Int.add_assoc, ← Int.add_assoc (a1 * c2),
      Int.add_comm (a1 * c2) (a2 * b1), Int.add_assoc (a2 * b1), ← Int.add_assoc]

private theorem cex_stasheff4_coord (a1 aE b1 bE bX c1 cX cY d1 dY : Int) :
    (aE * bX * cY) * d1 + a1 * (bE * cX * dY) =
    ((a1 * bE + aE * b1) * cX * dY + -(aE * (b1 * cX + bX * c1) * dY)) +
      aE * bX * (c1 * dY + cY * d1) := by
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add,
      Int.neg_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
      Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
      Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  generalize a1 * (bE * (cX * dY)) = p1
  generalize aE * (b1 * (cX * dY)) = p2
  generalize aE * (bX * (c1 * dY)) = p3
  generalize aE * (bX * (cY * d1)) = p4
  calc
    p4 + p1 = p1 + p4 := Int.add_comm p4 p1
    _ = (p1 + 0) + (0 + p4) := by rw [Int.add_zero, Int.zero_add]
    _ = (p1 + (p2 + -p2)) + ((-p3 + p3) + p4) := by
        rw [Int.add_right_neg, Int.add_left_neg]
    _ = ((p1 + p2) + (-p2 + -p3)) + (p3 + p4) := by
        rw [← Int.add_assoc p1 p2 (-p2),
            Int.add_assoc (p1 + p2) (-p2) ((-p3 + p3) + p4),
            Int.add_assoc (-p3) p3 p4,
            ← Int.add_assoc (-p2) (-p3) (p3 + p4),
            ← Int.add_assoc (p1 + p2) (-p2 + -p3) (p3 + p4)]

private def counterexAlg : MinimalAInfAlg where
  A := CexEl
  zero := ⟨0, 0, 0, 0, 0⟩
  add u v := ⟨u.c1 + v.c1, u.cEps + v.cEps, u.cX + v.cX, u.cY + v.cY, u.cZ + v.cZ⟩
  neg u := ⟨-u.c1, -u.cEps, -u.cX, -u.cY, -u.cZ⟩
  one := ⟨1, 0, 0, 0, 0⟩
  isHom := cexIsHom
  m2 u v := ⟨u.c1 * v.c1,
             u.c1 * v.cEps + u.cEps * v.c1,
             u.c1 * v.cX + u.cX * v.c1,
             u.c1 * v.cY + u.cY * v.c1,
             u.c1 * v.cZ + u.cZ * v.c1⟩
  m3 u v w := ⟨0, 0, 0, 0, u.cEps * v.cX * w.cY⟩
  add_assoc u v w := cexEl_ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
    (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm u v := cexEl_ext (Int.add_comm _ _) (Int.add_comm _ _)
    (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add u := cexEl_ext (Int.zero_add _) (Int.zero_add _)
    (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
  add_neg u := cexEl_ext (Int.add_right_neg _) (Int.add_right_neg _)
    (Int.add_right_neg _) (Int.add_right_neg _) (Int.add_right_neg _)
  hom_zero n := by
    cases n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n1 =>
      cases n1 with
      | zero => exact ⟨rfl, rfl, rfl, rfl⟩
      | succ n2 =>
        cases n2 with
        | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | succ n3 =>
          cases n3 with
          | zero => exact ⟨rfl, rfl, rfl⟩
          | succ _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  hom_add n u v hu hv := by
    cases n with
    | zero =>
      rcases hu with ⟨h1, h2, h3⟩; rcases hv with ⟨g1, g2, g3⟩
      exact ⟨by simp [h1, g1], by simp [h2, g2], by simp [h3, g3]⟩
    | succ n1 =>
      cases n1 with
      | zero =>
        rcases hu with ⟨h1, h2, h3, h4⟩; rcases hv with ⟨g1, g2, g3, g4⟩
        exact ⟨by simp [h1, g1], by simp [h2, g2], by simp [h3, g3], by simp [h4, g4]⟩
      | succ n2 =>
        cases n2 with
        | zero =>
          rcases hu with ⟨h1, h2, h3, h4, h5⟩; rcases hv with ⟨g1, g2, g3, g4, g5⟩
          exact ⟨by simp [h1, g1], by simp [h2, g2], by simp [h3, g3],
                 by simp [h4, g4], by simp [h5, g5]⟩
        | succ n3 =>
          cases n3 with
          | zero =>
            rcases hu with ⟨h1, h2, h3⟩; rcases hv with ⟨g1, g2, g3⟩
            exact ⟨by simp [h1, g1], by simp [h2, g2], by simp [h3, g3]⟩
          | succ _ =>
            rcases hu with ⟨h1, h2, h3, h4, h5⟩; rcases hv with ⟨g1, g2, g3, g4, g5⟩
            exact ⟨by simp [h1, g1], by simp [h2, g2], by simp [h3, g3],
                   by simp [h4, g4], by simp [h5, g5]⟩
  hom_neg n u hu := by
    cases n with
    | zero =>
      rcases hu with ⟨h1, h2, h3⟩
      exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩
    | succ n1 =>
      cases n1 with
      | zero =>
        rcases hu with ⟨h1, h2, h3, h4⟩
        exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4]⟩
      | succ n2 =>
        cases n2 with
        | zero =>
          rcases hu with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5]⟩
        | succ n3 =>
          cases n3 with
          | zero =>
            rcases hu with ⟨h1, h2, h3⟩
            exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩
          | succ _ =>
            rcases hu with ⟨h1, h2, h3, h4, h5⟩
            exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5]⟩
  hom_one := ⟨rfl, rfl, rfl⟩
  m2_add_left u v w := cexEl_ext (Int.add_mul _ _ _)
    (cex_add_mul_coord _ _ _ _ _ _) (cex_add_mul_coord _ _ _ _ _ _)
    (cex_add_mul_coord _ _ _ _ _ _) (cex_add_mul_coord _ _ _ _ _ _)
  m2_add_right u v w := cexEl_ext (Int.mul_add _ _ _)
    (cex_mul_add_coord _ _ _ _ _ _) (cex_mul_add_coord _ _ _ _ _ _)
    (cex_mul_add_coord _ _ _ _ _ _) (cex_mul_add_coord _ _ _ _ _ _)
  m2_assoc u v w := cexEl_ext (Int.mul_assoc _ _ _)
    (cex_mul_assoc_coord _ _ _ _ _ _) (cex_mul_assoc_coord _ _ _ _ _ _)
    (cex_mul_assoc_coord _ _ _ _ _ _) (cex_mul_assoc_coord _ _ _ _ _ _)
  m2_one_left u := cexEl_ext (Int.one_mul _)
    (by simp) (by simp) (by simp) (by simp)
  m2_one_right u := cexEl_ext (Int.mul_one _)
    (by simp) (by simp) (by simp) (by simp)
  m2_hom p q u v hu hv := by
    have hzero : ∀ n : Nat, cexIsHom n ⟨0, 0, 0, 0, 0⟩ := by
      intro n
      cases n with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ n1 =>
        cases n1 with
        | zero => exact ⟨rfl, rfl, rfl, rfl⟩
        | succ n2 =>
          cases n2 with
          | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          | succ n3 =>
            cases n3 with
            | zero => exact ⟨rfl, rfl, rfl⟩
            | succ _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    cases p with
    | zero =>
      rcases hu with ⟨hx, hy, hz⟩
      cases q with
      | zero =>
        rcases hv with ⟨gx, gy, gz⟩
        exact ⟨by simp [hx, gx], by simp [hy, gy], by simp [hz, gz]⟩
      | succ q1 =>
        cases q1 with
        | zero =>
          rcases hv with ⟨g1, gE, gy, gz⟩
          exact ⟨by simp [g1], by simp [g1, gE], by simp [hy, gy, g1], by simp [hz, gz, g1]⟩
        | succ q2 =>
          cases q2 with
          | zero =>
            rcases hv with ⟨g1, gE, gx, gy, gz⟩
            exact ⟨by simp [g1], by simp [g1, gE], by simp [hx, gx, g1],
                   by simp [hy, gy, g1], by simp [hz, gz, g1]⟩
          | succ q3 =>
            cases q3 with
            | zero =>
              rcases hv with ⟨g1, gE, gx⟩
              exact ⟨by simp [g1], by simp [g1, gE], by simp [hx, gx, g1]⟩
            | succ _ =>
              rcases hv with ⟨g1, gE, gx, gy, gz⟩
              exact ⟨by simp [g1], by simp [g1, gE], by simp [hx, gx, g1],
                     by simp [hy, gy, g1], by simp [hz, gz, g1]⟩
    | succ p1 =>
      have hu1 : u.c1 = 0 := by
        cases p1 with
        | zero => exact hu.1
        | succ p2 =>
          cases p2 with
          | zero => exact hu.1
          | succ p3 =>
            cases p3 with
            | zero => exact hu.1
            | succ _ => exact hu.1
      cases q with
      | zero =>
        rcases hv with ⟨gx, gy, gz⟩
        cases p1 with
        | zero =>
          rcases hu with ⟨h1, hE, hy, gz'⟩
          exact ⟨by simp [h1], by simp [h1, hE], by simp [h1, hy, gy], by simp [h1, gz', gz]⟩
        | succ p2 =>
          cases p2 with
          | zero =>
            rcases hu with ⟨h1, hE, hx, hy, hz⟩
            exact ⟨by simp [h1], by simp [h1, hE], by simp [h1, hx, gx],
                   by simp [h1, hy, gy], by simp [h1, hz, gz]⟩
          | succ p3 =>
            cases p3 with
            | zero =>
              rcases hu with ⟨h1, hE, hx⟩
              exact ⟨by simp [h1], by simp [h1, hE], by simp [h1, hx, gx]⟩
            | succ _ =>
              rcases hu with ⟨h1, hE, hx, hy, hz⟩
              exact ⟨by simp [h1], by simp [h1, hE], by simp [h1, hx, gx],
                     by simp [h1, hy, gy], by simp [h1, hz, gz]⟩
      | succ q1 =>
        have hv1 : v.c1 = 0 := by
          cases q1 with
          | zero => exact hv.1
          | succ q2 =>
            cases q2 with
            | zero => exact hv.1
            | succ q3 =>
              cases q3 with
              | zero => exact hv.1
              | succ _ => exact hv.1
        have hmul0 : (⟨u.c1 * v.c1,
                       u.c1 * v.cEps + u.cEps * v.c1,
                       u.c1 * v.cX + u.cX * v.c1,
                       u.c1 * v.cY + u.cY * v.c1,
                       u.c1 * v.cZ + u.cZ * v.c1⟩ : CexEl) = ⟨0, 0, 0, 0, 0⟩ :=
          cexEl_ext (by simp [hu1]) (by simp [hu1, hv1]) (by simp [hu1, hv1])
                    (by simp [hu1, hv1]) (by simp [hu1, hv1])
        rw [hmul0]
        exact hzero _
  m3_add_1 u1 u2 v w := cexEl_ext rfl rfl rfl rfl (by rw [Int.add_mul, Int.add_mul])
  m3_add_2 u v1 v2 w := cexEl_ext rfl rfl rfl rfl (by rw [Int.mul_add, Int.add_mul])
  m3_add_3 u v w1 w2 := cexEl_ext rfl rfl rfl rfl (by rw [Int.mul_add])
  m3_one_1 _ _ := cexEl_ext rfl rfl rfl rfl (by simp)
  m3_one_2 _ _ := cexEl_ext rfl rfl rfl rfl (by simp)
  m3_one_3 _ _ := cexEl_ext rfl rfl rfl rfl (by simp)
  m3_hom p q r u v w hu hv hw _ := by
    have hzero : ∀ n : Nat, cexIsHom n ⟨0, 0, 0, 0, 0⟩ := by
      intro n
      cases n with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ n1 =>
        cases n1 with
        | zero => exact ⟨rfl, rfl, rfl, rfl⟩
        | succ n2 =>
          cases n2 with
          | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          | succ n3 =>
            cases n3 with
            | zero => exact ⟨rfl, rfl, rfl⟩
            | succ _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    cases p with
    | zero =>
      cases q with
      | zero =>
        have hvx : v.cX = 0 := hv.1
        have h0 : (⟨0, 0, 0, 0, u.cEps * v.cX * w.cY⟩ : CexEl) = ⟨0, 0, 0, 0, 0⟩ :=
          cexEl_ext rfl rfl rfl rfl (by simp [hvx])
        rw [h0]; exact hzero _
      | succ q1 =>
        cases q1 with
        | zero =>
          cases r with
          | zero =>
            have hwy : w.cY = 0 := hw.2.1
            have h0 : (⟨0, 0, 0, 0, u.cEps * v.cX * w.cY⟩ : CexEl) = ⟨0, 0, 0, 0, 0⟩ :=
              cexEl_ext rfl rfl rfl rfl (by simp [hwy])
            rw [h0]; exact hzero _
          | succ r1 =>
            cases r1 with
            | zero =>
              have hwy : w.cY = 0 := hw.2.2.1
              have h0 : (⟨0, 0, 0, 0, u.cEps * v.cX * w.cY⟩ : CexEl) = ⟨0, 0, 0, 0, 0⟩ :=
                cexEl_ext rfl rfl rfl rfl (by simp [hwy])
              rw [h0]; exact hzero _
            | succ r2 =>
              cases r2 with
              | zero =>
                have hwy : w.cY = 0 := hw.2.2.2.1
                have h0 : (⟨0, 0, 0, 0, u.cEps * v.cX * w.cY⟩ : CexEl) = ⟨0, 0, 0, 0, 0⟩ :=
                  cexEl_ext rfl rfl rfl rfl (by simp [hwy])
                rw [h0]; exact hzero _
              | succ r3 =>
                cases r3 with
                | zero => exact ⟨rfl, rfl, rfl⟩
                | succ _ =>
                  have hwy : w.cY = 0 := hw.2.2.2.1
                  have h0 : (⟨0, 0, 0, 0, u.cEps * v.cX * w.cY⟩ : CexEl) = ⟨0, 0, 0, 0, 0⟩ :=
                    cexEl_ext rfl rfl rfl rfl (by simp [hwy])
                  rw [h0]; exact hzero _
        | succ q2 =>
          have hvx : v.cX = 0 := by
            cases q2 with
            | zero => exact hv.2.2.1
            | succ q3 =>
              cases q3 with
              | zero => exact hv.2.2
              | succ _ => exact hv.2.2.1
          have h0 : (⟨0, 0, 0, 0, u.cEps * v.cX * w.cY⟩ : CexEl) = ⟨0, 0, 0, 0, 0⟩ :=
            cexEl_ext rfl rfl rfl rfl (by simp [hvx])
          rw [h0]; exact hzero _
    | succ p1 =>
      have huE : u.cEps = 0 := by
        cases p1 with
        | zero => exact hu.2.1
        | succ p2 =>
          cases p2 with
          | zero => exact hu.2.1
          | succ p3 =>
            cases p3 with
            | zero => exact hu.2.1
            | succ _ => exact hu.2.1
      have h0 : (⟨0, 0, 0, 0, u.cEps * v.cX * w.cY⟩ : CexEl) = ⟨0, 0, 0, 0, 0⟩ :=
        cexEl_ext rfl rfl rfl rfl (by simp [huE])
      rw [h0]; exact hzero _
  m3_deg0 _ _ _ _ hv _ := cexEl_ext rfl rfl rfl rfl (by simp [hv.1])
  stasheff4 p a b c d ha := by
    have hsign :
        signAct (fun u : CexEl => ⟨-u.c1, -u.cEps, -u.cX, -u.cY, -u.cZ⟩) p
          ⟨a.c1 * 0, a.c1 * 0 + a.cEps * 0, a.c1 * 0 + a.cX * 0, a.c1 * 0 + a.cY * 0,
           a.c1 * (b.cEps * c.cX * d.cY) + a.cZ * 0⟩ =
        ⟨0, 0, 0, 0, a.c1 * (b.cEps * c.cX * d.cY)⟩ := by
      cases p with
      | zero =>
        unfold signAct
        exact cexEl_ext (by simp) (by simp) (by simp) (by simp) (by simp)
      | succ p1 =>
        have ha1 : a.c1 = 0 := by
          cases p1 with
          | zero => exact ha.1
          | succ p2 =>
            cases p2 with
            | zero => exact ha.1
            | succ p3 =>
              cases p3 with
              | zero => exact ha.1
              | succ _ => exact ha.1
        unfold signAct
        split
        · exact cexEl_ext (by simp [ha1]) (by simp [ha1]) (by simp [ha1])
                          (by simp [ha1]) (by simp [ha1])
        · exact cexEl_ext (by simp [ha1]) (by simp [ha1]) (by simp [ha1])
                          (by simp [ha1]) (by simp [ha1])
    dsimp only
    rw [hsign]
    exact cexEl_ext (by simp) (by simp) (by simp) (by simp) (by
      simp only [Int.zero_mul, Int.zero_add]
      exact cex_stasheff4_coord a.c1 a.cEps b.c1 b.cEps b.cX c.c1 c.cX c.cY d.c1 d.cY)
  stasheff5 p q _ _ _ _ _ _ _ := by
    have h0 : ∀ n : Nat,
        signAct (fun u : CexEl => ⟨-u.c1, -u.cEps, -u.cX, -u.cY, -u.cZ⟩) n
          ⟨0, 0, 0, 0, 0⟩ = ⟨0, 0, 0, 0, 0⟩ := by
      intro n
      unfold signAct
      split
      · rfl
      · rfl
    dsimp only
    simp only [Int.zero_mul, Int.mul_zero]
    rw [h0 p, h0 (p + q)]
    rfl

private theorem cex_vanishes_deg012 : VanishesOnDeg012 counterexAlg := by
  intro p q r _ _ hr a b c _ _ hc
  have hcy : c.cY = 0 := by
    cases r with
    | zero => exact hc.2.1
    | succ r1 =>
      cases r1 with
      | zero => exact hc.2.2.1
      | succ r2 =>
        cases r2 with
        | zero => exact hc.2.2.2.1
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr)))
  exact cexEl_ext rfl rfl rfl rfl (by dsimp only [counterexAlg]; simp [hcy])

private theorem cex_vanishes_pos : VanishesOnPosDeg counterexAlg := by
  intro p q r hp _ _ a b c ha _ _
  have haE : a.cEps = 0 := by
    cases p with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hp)
    | succ p1 =>
      cases p1 with
      | zero => exact ha.2.1
      | succ p2 =>
        cases p2 with
        | zero => exact ha.2.1
        | succ p3 =>
          cases p3 with
          | zero => exact ha.2.1
          | succ _ => exact ha.2.1
  exact cexEl_ext rfl rfl rfl rfl (by dsimp only [counterexAlg]; simp [haE])

private theorem cex_witness_m3_nonzero :
    ∃ a b c : counterexAlg.A,
      counterexAlg.isHom 0 a ∧ counterexAlg.isHom 1 b ∧ counterexAlg.isHom 3 c ∧
      counterexAlg.m3 a b c ≠ counterexAlg.zero := by
  refine ⟨⟨0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0⟩,
          ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro h
  have hz := congrArg CexEl.cZ h
  exact Int.one_ne_zero hz

private theorem cex_not_formal : ¬ IsFormal counterexAlg := by
  intro hF
  rcases (part1_formal_iff counterexAlg).mp hF with ⟨g, hg⟩
  let eps : counterexAlg.A := ⟨0, 1, 0, 0, 0⟩
  let x : counterexAlg.A := ⟨0, 0, 1, 0, 0⟩
  let y : counterexAlg.A := ⟨0, 0, 0, 1, 0⟩
  have heps : counterexAlg.isHom 0 eps := ⟨rfl, rfl, rfl⟩
  have hx : counterexAlg.isHom 1 x := ⟨rfl, rfl, rfl, rfl⟩
  have hy : counterexAlg.isHom 3 y := ⟨rfl, rfl, rfl⟩
  have heq := hg 0 eps x y heps
  have hm2_ex : counterexAlg.m2 eps x = counterexAlg.zero := rfl
  have hm2_xy : counterexAlg.m2 x y = counterexAlg.zero := rfl
  have hg_ex_hom : counterexAlg.isHom 0 (g.toFun eps x) :=
    g.map_hom 0 1 eps x heps hx (Nat.le_refl 1)
  have hg_ex_z : (g.toFun eps x).cZ = 0 := hg_ex_hom.2.2
  dsimp only [deltaHH, MinimalAInfAlg.sub, signAct] at heq
  rw [hm2_ex, hm2_xy, alg_g_zero_left counterexAlg g y, alg_g_zero_right counterexAlg g eps] at heq
  have hz := congrArg CexEl.cZ heq
  simp [counterexAlg, eps, x, y, hg_ex_z] at hz

private theorem part2_formal_witness :
    ∃ E : MinimalAInfAlg, VanishesOnDeg012 E ∧ VanishesOnPosDeg E ∧ IsFormal E := by
  refine ⟨formalize counterexAlg,
          fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
          fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
          ⟨formalize counterexAlg, fun _ _ _ => rfl, ⟨{
            f1 := Equiv.refl _
            f2 := fun _ _ => (formalize counterexAlg).zero
            f1_add := fun _ _ => rfl
            f1_hom := fun _ _ h => h
            f1_inv_hom := fun _ _ h => h
            f2_add_left := fun _ _ _ => ((formalize counterexAlg).zero_add _).symm
            f2_add_right := fun _ _ _ => ((formalize counterexAlg).zero_add _).symm
            f2_hom := fun p q _ _ _ _ _ => (formalize counterexAlg).hom_zero (p + q - 1)
            f2_deg0 := fun _ _ _ _ => rfl
            map_m2 := fun _ _ => rfl
            map_m3 := fun p a _ _ _ => by
              change (formalize counterexAlg).add
                       ((formalize counterexAlg).add (formalize counterexAlg).zero
                                                     (formalize counterexAlg).zero)
                       ((formalize counterexAlg).neg (formalize counterexAlg).zero) =
                     (formalize counterexAlg).add
                       ((formalize counterexAlg).add (formalize counterexAlg).zero
                         (signAct (formalize counterexAlg).neg p
                           ((formalize counterexAlg).m2 a (formalize counterexAlg).zero)))
                       ((formalize counterexAlg).neg
                         ((formalize counterexAlg).m2 (formalize counterexAlg).zero _))
              rw [alg_m2_zero_right, alg_m2_zero_left, alg_signAct_zero,
                  alg_neg_zero, (formalize counterexAlg).zero_add,
                  (formalize counterexAlg).zero_add]
          }⟩⟩⟩

/-! ### Part 3: Positive Generation Obstruction -/

private theorem part3_gen_right (E : MinimalAInfAlg)
    (h012 : VanishesOnDeg012 E) (hpos : VanishesOnPosDeg E) :
    ∀ a b c : E.A, E.isHom 0 a → E.isHom 1 b → GenByMul E 1 2 c → E.m3 a b c = E.zero := by
  intro a b c ha hb hc
  induction hc with
  | zero => exact alg_m3_zero_3 E a b
  | prod u v hu hv =>
    have hst := E.stasheff4 0 a b u v ha
    have h1 : E.m3 a b u = E.zero :=
      h012 0 1 1 (by decide) (by decide) (by decide) a b u ha hb hu
    have h2 : E.m3 b u v = E.zero :=
      hpos 1 1 2 (by decide) (by decide) (by decide) b u v hb hu hv
    have h3 : E.m3 (E.m2 a b) u v = E.zero :=
      hpos 1 1 2 (by decide) (by decide) (by decide) (E.m2 a b) u v (E.m2_hom 0 1 a b ha hb) hu hv
    have h4 : E.m3 a (E.m2 b u) v = E.zero :=
      h012 0 2 2 (by decide) (by decide) (by decide) a (E.m2 b u) v ha (E.m2_hom 1 1 b u hb hu) hv
    rw [h1, h2, h3, h4, alg_m2_zero_left, alg_m2_zero_right, alg_signAct_zero,
        alg_neg_zero, E.zero_add, E.zero_add] at hst
    exact hst.symm
  | add _ _ ih1 ih2 =>
    rw [E.m3_add_3, ih1, ih2, E.zero_add]

private theorem part3_gen_left (E : MinimalAInfAlg)
    (h012 : VanishesOnDeg012 E) (hpos : VanishesOnPosDeg E) :
    ∀ a b c : E.A, GenByMul E 2 1 a → E.isHom 1 b → E.isHom 0 c → E.m3 a b c = E.zero := by
  intro a b c ha hb hc
  induction ha with
  | zero => exact alg_m3_zero_1 E b c
  | prod u v hu hv =>
    have hst := E.stasheff4 2 u v b c hu
    have h1 : E.m3 u v b = E.zero :=
      hpos 2 1 1 (by decide) (by decide) (by decide) u v b hu hv hb
    have h2 : E.m3 v b c = E.zero :=
      h012 1 1 0 (by decide) (by decide) (by decide) v b c hv hb hc
    have h3 : E.m3 u (E.m2 v b) c = E.zero :=
      h012 2 2 0 (by decide) (by decide) (by decide) u (E.m2 v b) c hu (E.m2_hom 1 1 v b hv hb) hc
    have h4 : E.m3 u v (E.m2 b c) = E.zero :=
      hpos 2 1 1 (by decide) (by decide) (by decide) u v (E.m2 b c) hu hv (E.m2_hom 1 0 b c hb hc)
    rw [h1, h2, h3, h4, alg_m2_zero_left, alg_m2_zero_right, alg_signAct_zero,
        alg_neg_zero, E.zero_add, alg_add_zero, alg_add_zero] at hst
    exact hst.symm
  | add _ _ ih1 ih2 =>
    rw [E.m3_add_1, ih1, ih2, E.zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_240061.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E g p q a b c d _ _
    exact part1_coboundary_cocycle E g p q a b c d
  · exact part1_formal_iff
  · exact ⟨counterexAlg, cex_vanishes_deg012, cex_vanishes_pos,
           cex_witness_m3_nonzero, cex_not_formal⟩
  · exact part2_formal_witness
  · intro E h012 hpos
    exact ⟨part3_gen_right E h012 hpos, part3_gen_left E h012 hpos⟩

