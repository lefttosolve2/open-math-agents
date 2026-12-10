import OMAStatements.S_mo_268891

open OMA.S_mo_268891

/-! ### Part 0: Abelian group, pre-Lie, and Koszul sign helpers -/

private theorem dio_add_zero (D : DioperadPreLie) (x : D.A) : D.add x D.zero = x := by
  rw [D.add_comm, D.zero_add]

private theorem dio_neg_add (D : DioperadPreLie) (x : D.A) : D.add (D.neg x) x = D.zero := by
  rw [D.add_comm, D.add_neg]

private theorem dio_neg_unique (D : DioperadPreLie) {x y : D.A}
    (h : D.add x y = D.zero) : y = D.neg x := by
  calc
    y = D.add D.zero y := (D.zero_add y).symm
    _ = D.add (D.add (D.neg x) x) y := by rw [dio_neg_add]
    _ = D.add (D.neg x) (D.add x y) := D.add_assoc (D.neg x) x y
    _ = D.add (D.neg x) D.zero := by rw [h]
    _ = D.neg x := dio_add_zero D (D.neg x)

private theorem dio_neg_zero (D : DioperadPreLie) : D.neg D.zero = D.zero :=
  (dio_neg_unique D (D.zero_add D.zero)).symm

private theorem dio_neg_neg (D : DioperadPreLie) (x : D.A) : D.neg (D.neg x) = x :=
  (dio_neg_unique D (dio_neg_add D x)).symm

private theorem dio_neg_add_dist (D : DioperadPreLie) (x y : D.A) :
    D.neg (D.add x y) = D.add (D.neg x) (D.neg y) := by
  symm
  apply dio_neg_unique D
  rw [D.add_assoc x y, ← D.add_assoc y (D.neg x), D.add_comm y (D.neg x),
      D.add_assoc (D.neg x) y, D.add_neg, dio_add_zero, D.add_neg]

private theorem dio_eq_of_sub_zero (D : DioperadPreLie) {x y : D.A}
    (h : D.add x (D.neg y) = D.zero) : x = y := by
  calc
    x = D.add x D.zero := (dio_add_zero D x).symm
    _ = D.add x (D.add (D.neg y) y) := by rw [dio_neg_add]
    _ = D.add (D.add x (D.neg y)) y := (D.add_assoc x (D.neg y) y).symm
    _ = D.add D.zero y := by rw [h]
    _ = y := D.zero_add y

private theorem dio_sub_eq_zero (D : DioperadPreLie) {x y : D.A} (h : x = y) :
    D.add x (D.neg y) = D.zero := by
  rw [h, D.add_neg]

private theorem dio_swap2 (D : DioperadPreLie) (a b c d : D.A) :
    D.add (D.add a b) (D.add c d) = D.add (D.add a c) (D.add b d) := by
  rw [D.add_assoc a b (D.add c d), ← D.add_assoc b c d, D.add_comm b c,
      D.add_assoc c b d, ← D.add_assoc a c (D.add b d)]

private theorem dio_comp_zero_left (D : DioperadPreLie) (y : D.A) : D.comp D.zero y = D.zero := by
  have h : D.comp D.zero y = D.add (D.comp D.zero y) (D.comp D.zero y) := by
    conv => lhs; rw [← D.zero_add D.zero]
    exact D.comp_add_left D.zero D.zero y
  calc
    D.comp D.zero y = D.add (D.comp D.zero y) D.zero := (dio_add_zero D _).symm
    _ = D.add (D.comp D.zero y) (D.add (D.comp D.zero y) (D.neg (D.comp D.zero y))) := by
        rw [D.add_neg]
    _ = D.add (D.add (D.comp D.zero y) (D.comp D.zero y)) (D.neg (D.comp D.zero y)) :=
        (D.add_assoc _ _ _).symm
    _ = D.add (D.comp D.zero y) (D.neg (D.comp D.zero y)) := by rw [← h]
    _ = D.zero := D.add_neg _

private theorem dio_comp_zero_right (D : DioperadPreLie) (x : D.A) : D.comp x D.zero = D.zero := by
  have h : D.comp x D.zero = D.add (D.comp x D.zero) (D.comp x D.zero) := by
    conv => lhs; rw [← D.zero_add D.zero]
    exact D.comp_add_right x D.zero D.zero
  calc
    D.comp x D.zero = D.add (D.comp x D.zero) D.zero := (dio_add_zero D _).symm
    _ = D.add (D.comp x D.zero) (D.add (D.comp x D.zero) (D.neg (D.comp x D.zero))) := by
        rw [D.add_neg]
    _ = D.add (D.add (D.comp x D.zero) (D.comp x D.zero)) (D.neg (D.comp x D.zero)) :=
        (D.add_assoc _ _ _).symm
    _ = D.add (D.comp x D.zero) (D.neg (D.comp x D.zero)) := by rw [← h]
    _ = D.zero := D.add_neg _

private theorem dio_comp_neg_left (D : DioperadPreLie) (x y : D.A) :
    D.comp (D.neg x) y = D.neg (D.comp x y) := by
  apply dio_neg_unique D
  rw [← D.comp_add_left, D.add_neg, dio_comp_zero_left]

private theorem dio_comp_neg_right (D : DioperadPreLie) (x y : D.A) :
    D.comp x (D.neg y) = D.neg (D.comp x y) := by
  apply dio_neg_unique D
  rw [← D.comp_add_right, D.add_neg, dio_comp_zero_right]

private theorem dio_signAct_zero (D : DioperadPreLie) (k : Nat) :
    signAct D.neg k D.zero = D.zero := by
  unfold signAct
  split
  · rfl
  · exact dio_neg_zero D

private theorem dio_signAct_add (D : DioperadPreLie) (k : Nat) (x y : D.A) :
    signAct D.neg k (D.add x y) = D.add (signAct D.neg k x) (signAct D.neg k y) := by
  unfold signAct
  split
  · rfl
  · exact dio_neg_add_dist D x y

private theorem dio_signAct_neg (D : DioperadPreLie) (k : Nat) (x : D.A) :
    signAct D.neg k (D.neg x) = D.neg (signAct D.neg k x) := by
  unfold signAct
  split
  · rfl
  · rfl

private theorem dio_signAct_hom (D : DioperadPreLie) (k p : Nat) {x : D.A} (hx : D.isHom p x) :
    D.isHom p (signAct D.neg k x) := by
  unfold signAct
  split
  · exact hx
  · exact D.hom_neg p x hx

private theorem dio_signAct_comp_left (D : DioperadPreLie) (k : Nat) (x y : D.A) :
    D.comp (signAct D.neg k x) y = signAct D.neg k (D.comp x y) := by
  unfold signAct
  split
  · rfl
  · exact dio_comp_neg_left D x y

private theorem dio_signAct_comp_right (D : DioperadPreLie) (k : Nat) (x y : D.A) :
    D.comp x (signAct D.neg k y) = signAct D.neg k (D.comp x y) := by
  unfold signAct
  split
  · rfl
  · exact dio_comp_neg_right D x y

private theorem dio_signAct_congr (D : DioperadPreLie) {k1 k2 : Nat}
    (h : k1 % 2 = k2 % 2) (x : D.A) :
    signAct D.neg k1 x = signAct D.neg k2 x := by
  unfold signAct
  rw [h]

private theorem dio_signAct_add_exp (D : DioperadPreLie) (k1 k2 : Nat) (x : D.A) :
    signAct D.neg k1 (signAct D.neg k2 x) = signAct D.neg (k1 + k2) x := by
  unfold signAct
  have hmod : (k1 + k2) % 2 = (k1 % 2 + k2 % 2) % 2 := Nat.add_mod k1 k2 2
  rcases Nat.mod_two_eq_zero_or_one k1 with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one k2 with h2 | h2 <;>
  simp [h1, h2, hmod, dio_neg_neg]

private theorem dio_signAct_invol (D : DioperadPreLie) (k : Nat) (x : D.A) :
    signAct D.neg k (signAct D.neg k x) = x := by
  rw [dio_signAct_add_exp]
  unfold signAct
  have hmod : (k + k) % 2 = 0 := by
    rw [← Nat.two_mul, Nat.mul_mod_right]
  simp [hmod]

private theorem dio_bracket_zero_left (D : DioperadPreLie) (p q : Nat) (y : D.A) :
    dioBracket D p q D.zero y = D.zero := by
  dsimp only [dioBracket]
  rw [dio_comp_zero_left, dio_comp_zero_right, dio_signAct_zero, dio_neg_zero, D.zero_add]

private theorem dio_bracket_zero_right (D : DioperadPreLie) (p q : Nat) (x : D.A) :
    dioBracket D p q x D.zero = D.zero := by
  dsimp only [dioBracket]
  rw [dio_comp_zero_right, dio_comp_zero_left, dio_signAct_zero, dio_neg_zero, D.zero_add]

private theorem dio_bracket_hom (D : DioperadPreLie) (p q : Nat) {x y : D.A}
    (hx : D.isHom p x) (hy : D.isHom q y) :
    D.isHom (p + q) (dioBracket D p q x y) := by
  dsimp only [dioBracket]
  apply D.hom_add
  · exact D.comp_hom p q x y hx hy
  · apply D.hom_neg
    apply dio_signAct_hom
    rw [Nat.add_comm]
    exact D.comp_hom q p y x hy hx

private theorem dio_signAct_one (D : DioperadPreLie) (x : D.A) :
    signAct D.neg (1 * 1) x = D.neg x := rfl

private theorem dio_bracket_signAct_right (D : DioperadPreLie) (k p q : Nat) (x y : D.A) :
    dioBracket D p q x (signAct D.neg k y) = signAct D.neg k (dioBracket D p q x y) := by
  dsimp only [dioBracket]
  rw [dio_signAct_comp_right D k x y,
      dio_signAct_comp_left D k y x, dio_signAct_add_exp,
      Nat.add_comm (p * q) k, ← dio_signAct_add_exp D k (p * q),
      ← dio_signAct_neg, ← dio_signAct_add]

/-! ### Part 1: Graded Antisymmetry and Graded Jacobi Identity -/

private theorem part1_antisym (D : DioperadPreLie) (p q : Nat) (x y : D.A) :
    dioBracket D p q x y = D.neg (signAct D.neg (p * q) (dioBracket D q p y x)) := by
  dsimp only [dioBracket]
  rw [dio_signAct_add, dio_signAct_neg, dio_neg_add_dist, dio_neg_neg,
      Nat.mul_comm q p, dio_signAct_invol, D.add_comm]

private theorem part1_jacobi (D : DioperadPreLie) (p q r : Nat) (x y z : D.A)
    (hx : D.isHom p x) (hy : D.isHom q y) (hz : D.isHom r z) :
    dioBracket D p (q + r) x (dioBracket D q r y z) =
    D.add (dioBracket D (p + q) r (dioBracket D p q x y) z)
          (signAct D.neg (p * q) (dioBracket D q (p + r) y (dioBracket D p r x z))) := by
  apply dio_eq_of_sub_zero D
  -- Pre-Lie associator identities for x, y, z
  have hAx :
      D.add (D.add (D.comp x (D.comp y z)) (D.neg (D.comp (D.comp x y) z)))
            (signAct D.neg (q * r)
              (D.add (D.comp (D.comp x z) y) (D.neg (D.comp x (D.comp z y))))) = D.zero := by
    rw [← D.preLie q r x y z hy hz, D.add_comm (D.comp (D.comp x y) z),
        dio_swap2, D.add_neg, dio_neg_add, D.zero_add]
  have hAy :
      signAct D.neg (p * q)
        (D.add (D.add (D.comp (D.comp y x) z) (D.neg (D.comp y (D.comp x z))))
               (D.neg (signAct D.neg (p * r)
                 (D.add (D.comp (D.comp y z) x) (D.neg (D.comp y (D.comp z x))))))) = D.zero := by
    rw [D.preLie p r y x z hx hz, D.add_neg, dio_signAct_zero]
  have hAz :
      D.neg (signAct D.neg ((p + q) * r)
        (D.add (D.add (D.comp (D.comp z x) y) (D.neg (D.comp z (D.comp x y))))
               (D.neg (signAct D.neg (p * q)
                 (D.add (D.comp (D.comp z y) x) (D.neg (D.comp z (D.comp y x)))))))) = D.zero := by
    rw [D.preLie p q z x y hx hy, D.add_neg, dio_signAct_zero, dio_neg_zero]
  -- Normalize the 3 associator sums into atomic terms
  have hmod1 : (p * q + q * (p + r)) % 2 = (q * r) % 2 := by
    rw [Nat.mul_add, Nat.mul_comm q p, ← Nat.add_assoc, ← Nat.two_mul,
        Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  have hmod2 : (p * q + (q * (p + r) + p * r)) % 2 = ((p + q) * r) % 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm q p, ← Nat.add_assoc, ← Nat.add_assoc,
        ← Nat.two_mul, Nat.add_assoc (2 * (p * q)), Nat.add_comm (q * r) (p * r),
        Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  have hmod3 : (p * q + p * r) % 2 = (p * (q + r)) % 2 := by
    rw [Nat.mul_add]
  have hmod4 : ((p + q) * r + p * q) % 2 = (p * (q + r) + q * r) % 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm (q * r) (p * q),
        ← Nat.add_assoc, Nat.add_comm (p * r) (p * q)]
  -- Expand target LHS completely
  dsimp only [dioBracket]
  rw [D.comp_add_right, D.comp_add_left, D.comp_add_left, D.comp_add_right,
      D.comp_add_left, D.comp_add_right,
      dio_comp_neg_right, dio_comp_neg_left, dio_comp_neg_left, dio_comp_neg_right,
      dio_comp_neg_left, dio_comp_neg_right,
      dio_signAct_comp_right, dio_signAct_comp_left, dio_signAct_comp_left,
      dio_signAct_comp_right, dio_signAct_comp_left, dio_signAct_comp_right]
  simp only [dio_signAct_add, dio_signAct_neg, dio_neg_add_dist, dio_neg_neg,
             dio_signAct_add_exp]
  rw [dio_signAct_congr D hmod1, dio_signAct_congr D hmod2,
      dio_signAct_congr D hmod3, dio_signAct_congr D hmod4]
  -- Also expand hAx, hAy, hAz to match the exact 12 atomic terms
  simp only [dio_signAct_add, dio_signAct_neg, dio_neg_add_dist, dio_neg_neg,
             dio_signAct_add_exp] at hAx hAy hAz
  simp only [dio_signAct_congr D hmod3] at hAy
  simp only [dio_signAct_congr D hmod4] at hAz
  -- Generalize the 12 atomic terms
  generalize D.comp x (D.comp y z) = x1 at hAx ⊢
  generalize D.comp (D.comp x y) z = x2 at hAx ⊢
  generalize signAct D.neg (q * r) (D.comp (D.comp x z) y) = x3 at hAx ⊢
  generalize signAct D.neg (q * r) (D.comp x (D.comp z y)) = x4 at hAx ⊢
  generalize signAct D.neg (p * q) (D.comp (D.comp y x) z) = y1 at hAy ⊢
  generalize signAct D.neg (p * q) (D.comp y (D.comp x z)) = y2 at hAy ⊢
  generalize signAct D.neg (p * (q + r)) (D.comp (D.comp y z) x) = y3 at hAy ⊢
  generalize signAct D.neg (p * (q + r)) (D.comp y (D.comp z x)) = y4 at hAy ⊢
  generalize signAct D.neg ((p + q) * r) (D.comp (D.comp z x) y) = z1 at hAz ⊢
  generalize signAct D.neg ((p + q) * r) (D.comp z (D.comp x y)) = z2 at hAz ⊢
  generalize signAct D.neg (p * (q + r) + q * r) (D.comp (D.comp z y) x) = z3 at hAz ⊢
  generalize signAct D.neg (p * (q + r) + q * r) (D.comp z (D.comp y x)) = z4 at hAz ⊢
  have htotal :
      D.add (D.add (D.add (D.add x1 (D.neg x2)) (D.add x3 (D.neg x4)))
                   (D.add (D.add y1 (D.neg y2)) (D.add (D.neg y3) y4)))
            (D.add (D.add (D.neg z1) z2) (D.add z3 (D.neg z4))) = D.zero := by
    rw [hAx, hAy, hAz, D.zero_add, D.zero_add]
  rw [← htotal]
  -- Match the 12 terms between target and htotal
  have hL :
      D.add
        (D.add (D.add x1 (D.neg x4)) (D.add (D.neg y3) z3))
        (D.add
          (D.add (D.add (D.neg x2) y1) (D.add z2 (D.neg z4)))
          (D.add (D.add (D.neg y2) y4) (D.add x3 (D.neg z1)))) =
      D.add (D.add (D.add (D.add x1 (D.neg x2)) (D.add x3 (D.neg x4)))
                   (D.add (D.add y1 (D.neg y2)) (D.add (D.neg y3) y4)))
            (D.add (D.add (D.neg z1) z2) (D.add z3 (D.neg z4))) := by
    have p1 : D.add (D.add (D.neg x2) y1) (D.add (D.neg y2) y4) =
              D.add (D.neg x2) (D.add (D.add y1 (D.neg y2)) y4) := by
      rw [D.add_assoc (D.neg x2) y1 (D.add (D.neg y2) y4), ← D.add_assoc y1 (D.neg y2) y4]
    have p2 : D.add (D.add z2 (D.neg z4)) (D.add x3 (D.neg z1)) =
              D.add x3 (D.add (D.add (D.neg z1) z2) (D.neg z4)) := by
      rw [D.add_comm (D.add z2 (D.neg z4)) (D.add x3 (D.neg z1)),
          D.add_assoc x3 (D.neg z1) (D.add z2 (D.neg z4)),
          ← D.add_assoc (D.neg z1) z2 (D.neg z4)]
    rw [dio_swap2 D (D.add (D.neg x2) y1) (D.add z2 (D.neg z4))
                    (D.add (D.neg y2) y4) (D.add x3 (D.neg z1)),
        p1, p2,
        dio_swap2 D (D.neg x2) (D.add (D.add y1 (D.neg y2)) y4)
                    x3 (D.add (D.add (D.neg z1) z2) (D.neg z4)),
        dio_swap2 D (D.add x1 (D.neg x4)) (D.add (D.neg y3) z3)
                    (D.add (D.neg x2) x3)
                    (D.add (D.add (D.add y1 (D.neg y2)) y4) (D.add (D.add (D.neg z1) z2) (D.neg z4)))]
    have q1 : D.add (D.add x1 (D.neg x4)) (D.add (D.neg x2) x3) =
              D.add (D.add x1 (D.neg x2)) (D.add x3 (D.neg x4)) := by
      rw [dio_swap2 D x1 (D.neg x4) (D.neg x2) x3, D.add_comm (D.neg x4) x3]
    have q2 : D.add (D.add (D.neg y3) z3)
                    (D.add (D.add (D.add y1 (D.neg y2)) y4) (D.add (D.add (D.neg z1) z2) (D.neg z4))) =
              D.add (D.add (D.add y1 (D.neg y2)) (D.add (D.neg y3) y4))
                    (D.add (D.add (D.neg z1) z2) (D.add z3 (D.neg z4))) := by
      rw [dio_swap2 D (D.neg y3) z3 (D.add (D.add y1 (D.neg y2)) y4) (D.add (D.add (D.neg z1) z2) (D.neg z4)),
          D.add_comm (D.neg y3) (D.add (D.add y1 (D.neg y2)) y4),
          D.add_assoc (D.add y1 (D.neg y2)) y4 (D.neg y3), D.add_comm y4 (D.neg y3),
          D.add_comm z3 (D.add (D.add (D.neg z1) z2) (D.neg z4)),
          D.add_assoc (D.add (D.neg z1) z2) (D.neg z4) z3, D.add_comm (D.neg z4) z3]
    rw [q1, q2, ← D.add_assoc]
  exact hL

/-! ### Part 2: Maurer-Cartan Differential and Bialgebra Bicomplex -/

private theorem part2_mc_diff (D : DioperadPreLie) (alpha : D.A)
    (ha : D.isHom 1 alpha) (hmc : D.comp alpha alpha = D.zero) :
    (∀ (p : Nat) (x : D.A), D.isHom p x →
      mcDiff D alpha (1 + p) (mcDiff D alpha p x) = D.zero) ∧
    (∀ (p q : Nat) (x y : D.A), D.isHom p x → D.isHom q y →
      mcDiff D alpha (p + q) (dioBracket D p q x y) =
      D.add (dioBracket D (1 + p) q (mcDiff D alpha p x) y)
            (signAct D.neg p (dioBracket D p (1 + q) x (mcDiff D alpha q y)))) := by
  refine ⟨?_, ?_⟩
  · intro p x hx
    have hj := part1_jacobi D 1 1 p alpha alpha x ha ha hx
    have hbr0 : dioBracket D 1 1 alpha alpha = D.zero := by
      dsimp only [dioBracket]
      rw [dio_signAct_one, hmc, dio_neg_zero, dio_neg_zero, D.zero_add]
    dsimp only [mcDiff] at ⊢
    rw [hbr0, dio_bracket_zero_left, D.zero_add, dio_signAct_one] at hj
    have h2 : D.add (dioBracket D 1 (1 + p) alpha (dioBracket D 1 p alpha x))
                    (dioBracket D 1 (1 + p) alpha (dioBracket D 1 p alpha x)) = D.zero := by
      conv => rhs; rw [← D.add_neg (dioBracket D 1 (1 + p) alpha (dioBracket D 1 p alpha x))]
      exact congrArg (D.add (dioBracket D 1 (1 + p) alpha (dioBracket D 1 p alpha x))) hj
    exact D.two_torsion_free _ h2
  · intro p q x y hx hy
    have hj := part1_jacobi D 1 p q alpha x y ha hx hy
    dsimp only [mcDiff]
    rw [Nat.one_mul] at hj
    exact hj

private theorem part2_bicomplex (D : DioperadPreLie) (mu delta : D.A)
    (hmu : D.isBiHom 2 1 mu) (hdel : D.isBiHom 1 2 delta)
    (hmm : D.comp mu mu = D.zero) (hdd : D.comp delta delta = D.zero)
    (hcompat : dioBracket D 1 1 mu delta = D.zero) :
    D.comp (D.add mu delta) (D.add mu delta) = D.zero ∧
    (∀ (p : Nat) (x : D.A), D.isHom p x →
      mcDiff D (D.add mu delta) p x = D.add (mcDiff D mu p x) (mcDiff D delta p x) ∧
      D.add (mcDiff D mu (1 + p) (mcDiff D delta p x))
            (mcDiff D delta (1 + p) (mcDiff D mu p x)) = D.zero) ∧
    (∀ (p q : Nat) (x y : D.A), D.isHom p x → D.isHom q y →
      IsMcCocycle D (D.add mu delta) p x → IsMcCocycle D (D.add mu delta) q y →
      IsMcCocycle D (D.add mu delta) (p + q) (dioBracket D p q x y)) ∧
    (∀ (p q : Nat) (x y : D.A), D.isHom p x → D.isHom q y →
      IsMcCocycle D (D.add mu delta) p x → IsMcCoboundary D (D.add mu delta) q y →
      IsMcCoboundary D (D.add mu delta) (p + q) (dioBracket D p q x y)) := by
  have hmu1 : D.isHom 1 mu := D.bihom_to_hom 2 1 mu hmu
  have hdel1 : D.isHom 1 delta := D.bihom_to_hom 1 2 delta hdel
  have hsum1 : D.isHom 1 (D.add mu delta) := D.hom_add 1 mu delta hmu1 hdel1
  have hmd0 : D.add (D.comp mu delta) (D.comp delta mu) = D.zero := by
    dsimp only [dioBracket] at hcompat
    rw [dio_signAct_one, dio_neg_neg] at hcompat
    exact hcompat
  have hmc : D.comp (D.add mu delta) (D.add mu delta) = D.zero := by
    rw [D.comp_add_left, D.comp_add_right, D.comp_add_right, hmm, hdd,
        D.zero_add, dio_add_zero, hmd0]
  have hleib := (part2_mc_diff D (D.add mu delta) hsum1 hmc).2
  refine ⟨hmc, ?_, ?_, ?_⟩
  · intro p x hx
    refine ⟨?_, ?_⟩
    · dsimp only [mcDiff, dioBracket]
      rw [D.comp_add_left, D.comp_add_right, dio_signAct_add, dio_neg_add_dist,
          dio_swap2]
    · have hj := part1_jacobi D 1 1 p mu delta x hmu1 hdel1 hx
      dsimp only [mcDiff]
      rw [hcompat, dio_bracket_zero_left, D.zero_add, dio_signAct_one] at hj
      rw [hj, dio_neg_add]
  · intro p q x y hx hy hcx hcy
    dsimp only [IsMcCocycle] at hcx hcy ⊢
    rw [hleib p q x y hx hy, hcx, hcy,
        dio_bracket_zero_left, dio_bracket_zero_right, dio_signAct_zero, D.zero_add]
  · intro p q x y hx hy hcx ⟨u, hu, hq1, hdu⟩
    have hqeq : 1 + (q - 1) = q := by
      cases q with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 hq1)
      | succ k => exact Nat.add_comm 1 k
    have hpq1 : 1 ≤ p + q := Nat.le_trans hq1 (Nat.le_add_left q p)
    have hdeg : p + (q - 1) = p + q - 1 := by
      cases q with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 hq1)
      | succ k => rfl
    refine ⟨signAct D.neg p (dioBracket D p (q - 1) x u),
            dio_signAct_hom D p _ (hdeg ▸ dio_bracket_hom D p (q - 1) hx hu),
            hpq1, ?_⟩
    have hL := hleib p (q - 1) x u hx hu
    rw [hcx, dio_bracket_zero_left, D.zero_add] at hL
    have hdu' : mcDiff D (D.add mu delta) (q - 1) u = y := hdu
    rw [hdu'] at hL
    have hstep : mcDiff D (D.add mu delta) (p + (q - 1)) (signAct D.neg p (dioBracket D p (q - 1) x u)) =
                 dioBracket D p q x y := by
      dsimp only [mcDiff] at hL ⊢
      rw [dio_bracket_signAct_right, hL, dio_signAct_invol]
      rw [hqeq]
    rw [← hdeg]
    exact hstep

/-! ### Part 3: Concrete Non-Degenerate Dioperad Witnesses -/

private structure DioEl where
  a11 : Int
  a21 : Int
  b21 : Int
  a12 : Int
  b12 : Int
  a22 : Int

private theorem dioEl_ext {u v : DioEl}
    (h1 : u.a11 = v.a11) (h2 : u.a21 = v.a21) (h3 : u.b21 = v.b21)
    (h4 : u.a12 = v.a12) (h5 : u.b12 = v.b12) (h6 : u.a22 = v.a22) : u = v := by
  cases u; cases v; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

private def dioIsHom (p : Nat) (u : DioEl) : Prop :=
  match p with
  | 0 => u.a21 = 0 ∧ u.b21 = 0 ∧ u.a12 = 0 ∧ u.b12 = 0 ∧ u.a22 = 0
  | 1 => u.a11 = 0 ∧ u.a22 = 0
  | 2 => u.a11 = 0 ∧ u.a21 = 0 ∧ u.b21 = 0 ∧ u.a12 = 0 ∧ u.b12 = 0
  | _ => u.a11 = 0 ∧ u.a21 = 0 ∧ u.b21 = 0 ∧ u.a12 = 0 ∧ u.b12 = 0 ∧ u.a22 = 0

private def dioIsBiHom (m n : Nat) (u : DioEl) : Prop :=
  match m, n with
  | 1, 1 => u.a21 = 0 ∧ u.b21 = 0 ∧ u.a12 = 0 ∧ u.b12 = 0 ∧ u.a22 = 0
  | 2, 1 => u.a11 = 0 ∧ u.a12 = 0 ∧ u.b12 = 0 ∧ u.a22 = 0
  | 1, 2 => u.a11 = 0 ∧ u.a21 = 0 ∧ u.b21 = 0 ∧ u.a22 = 0
  | 2, 2 => u.a11 = 0 ∧ u.a21 = 0 ∧ u.b21 = 0 ∧ u.a12 = 0 ∧ u.b12 = 0
  | _, _ => u.a11 = 0 ∧ u.a21 = 0 ∧ u.b21 = 0 ∧ u.a12 = 0 ∧ u.b12 = 0 ∧ u.a22 = 0

private theorem dioIsHom_zero (p : Nat) : dioIsHom p ⟨0, 0, 0, 0, 0, 0⟩ := by
  cases p with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ p1 =>
    cases p1 with
    | zero => exact ⟨rfl, rfl⟩
    | succ p2 =>
      cases p2 with
      | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | succ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dioIsBiHom_zero (m n : Nat) : dioIsBiHom m n ⟨0, 0, 0, 0, 0, 0⟩ := by
  cases m with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ m1 =>
    cases m1 with
    | zero =>
      cases n with
      | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ n1 =>
        cases n1 with
        | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | succ n2 =>
          cases n2 with
          | zero => exact ⟨rfl, rfl, rfl, rfl⟩
          | succ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ m2 =>
      cases m2 with
      | zero =>
        cases n with
        | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | succ n1 =>
          cases n1 with
          | zero => exact ⟨rfl, rfl, rfl, rfl⟩
          | succ n2 =>
            cases n2 with
            | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            | succ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem int_two_torsion_free (k : Int) (h : k + k = 0) : k = 0 := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      have h1 : Int.ofNat (m + 1) + Int.ofNat (m + 1) = Int.ofNat (m + 1 + (m + 1)) := rfl
      rw [h1] at h
      have h2 := Int.ofNat.inj h
      exact False.elim (Nat.noConfusion h2)
  | negSucc n =>
    have h1 : Int.negSucc n + Int.negSucc n = Int.negSucc (n + n + 1) := rfl
    rw [h1] at h
    exact False.elim (Int.noConfusion h)

private def concreteDioperad : DioperadPreLie where
  A := DioEl
  zero := ⟨0, 0, 0, 0, 0, 0⟩
  add u v := ⟨u.a11 + v.a11, u.a21 + v.a21, u.b21 + v.b21,
              u.a12 + v.a12, u.b12 + v.b12, u.a22 + v.a22⟩
  neg u := ⟨-u.a11, -u.a21, -u.b21, -u.a12, -u.b12, -u.a22⟩
  isHom := dioIsHom
  isBiHom := dioIsBiHom
  comp u v := ⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩
  add_assoc u v w := dioEl_ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
    (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm u v := dioEl_ext (Int.add_comm _ _) (Int.add_comm _ _)
    (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add u := dioEl_ext (Int.zero_add _) (Int.zero_add _)
    (Int.zero_add _) (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
  add_neg u := dioEl_ext (Int.add_right_neg _) (Int.add_right_neg _)
    (Int.add_right_neg _) (Int.add_right_neg _) (Int.add_right_neg _) (Int.add_right_neg _)
  two_torsion_free u h := dioEl_ext
    (int_two_torsion_free u.a11 (congrArg DioEl.a11 h))
    (int_two_torsion_free u.a21 (congrArg DioEl.a21 h))
    (int_two_torsion_free u.b21 (congrArg DioEl.b21 h))
    (int_two_torsion_free u.a12 (congrArg DioEl.a12 h))
    (int_two_torsion_free u.b12 (congrArg DioEl.b12 h))
    (int_two_torsion_free u.a22 (congrArg DioEl.a22 h))
  hom_zero := dioIsHom_zero
  hom_add p u v hu hv := by
    cases p with
    | zero =>
      rcases hu with ⟨h1, h2, h3, h4, h5⟩; rcases hv with ⟨g1, g2, g3, g4, g5⟩
      exact ⟨by simp [h1, g1], by simp [h2, g2], by simp [h3, g3],
             by simp [h4, g4], by simp [h5, g5]⟩
    | succ p1 =>
      cases p1 with
      | zero =>
        rcases hu with ⟨h1, h2⟩; rcases hv with ⟨g1, g2⟩
        exact ⟨by simp [h1, g1], by simp [h2, g2]⟩
      | succ p2 =>
        cases p2 with
        | zero =>
          rcases hu with ⟨h1, h2, h3, h4, h5⟩; rcases hv with ⟨g1, g2, g3, g4, g5⟩
          exact ⟨by simp [h1, g1], by simp [h2, g2], by simp [h3, g3],
                 by simp [h4, g4], by simp [h5, g5]⟩
        | succ _ =>
          rcases hu with ⟨h1, h2, h3, h4, h5, h6⟩; rcases hv with ⟨g1, g2, g3, g4, g5, g6⟩
          exact ⟨by simp [h1, g1], by simp [h2, g2], by simp [h3, g3],
                 by simp [h4, g4], by simp [h5, g5], by simp [h6, g6]⟩
  hom_neg p u hu := by
    cases p with
    | zero =>
      rcases hu with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5]⟩
    | succ p1 =>
      cases p1 with
      | zero =>
        rcases hu with ⟨h1, h2⟩
        exact ⟨by simp [h1], by simp [h2]⟩
      | succ p2 =>
        cases p2 with
        | zero =>
          rcases hu with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5]⟩
        | succ _ =>
          rcases hu with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨by simp [h1], by simp [h2], by simp [h3],
                 by simp [h4], by simp [h5], by simp [h6]⟩
  bihom_to_hom m n u hu := by
    cases m with
    | zero =>
      have hu0 : u = ⟨0, 0, 0, 0, 0, 0⟩ :=
        dioEl_ext hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
      rw [hu0]; exact dioIsHom_zero _
    | succ m1 =>
      cases m1 with
      | zero =>
        cases n with
        | zero =>
          have hu0 : u = ⟨0, 0, 0, 0, 0, 0⟩ :=
            dioEl_ext hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
          rw [hu0]; exact dioIsHom_zero _
        | succ n1 =>
          cases n1 with
          | zero => exact hu
          | succ n2 =>
            cases n2 with
            | zero => exact ⟨hu.1, hu.2.2.2⟩
            | succ _ =>
              have hu0 : u = ⟨0, 0, 0, 0, 0, 0⟩ :=
                dioEl_ext hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
              rw [hu0]; exact dioIsHom_zero _
      | succ m2 =>
        cases m2 with
        | zero =>
          cases n with
          | zero =>
            have hu0 : u = ⟨0, 0, 0, 0, 0, 0⟩ :=
              dioEl_ext hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
            rw [hu0]; exact dioIsHom_zero _
          | succ n1 =>
            cases n1 with
            | zero => exact ⟨hu.1, hu.2.2.2⟩
            | succ n2 =>
              cases n2 with
              | zero => exact hu
              | succ _ =>
                have hu0 : u = ⟨0, 0, 0, 0, 0, 0⟩ :=
                  dioEl_ext hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
                rw [hu0]; exact dioIsHom_zero _
        | succ _ =>
          have hu0 : u = ⟨0, 0, 0, 0, 0, 0⟩ :=
            dioEl_ext hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
          rw [hu0]; exact dioIsHom_zero _
  comp_add_left x1 x2 y := dioEl_ext rfl rfl (Int.add_mul _ _ _) rfl rfl (Int.add_mul _ _ _)
  comp_add_right x y1 y2 := dioEl_ext rfl rfl (Int.mul_add _ _ _) rfl rfl (Int.mul_add _ _ _)
  comp_hom p q u v hu hv := by
    cases p with
    | zero =>
      have hu21 : u.a21 = 0 := hu.1
      have h0 : (⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩ : DioEl) = ⟨0, 0, 0, 0, 0, 0⟩ :=
        dioEl_ext rfl rfl (by simp [hu21]) rfl rfl (by simp [hu21])
      rw [h0]; exact dioIsHom_zero _
    | succ p1 =>
      cases p1 with
      | zero =>
        cases q with
        | zero =>
          have hvb : v.b12 = 0 := hv.2.2.2.1
          exact ⟨rfl, by simp [hvb]⟩
        | succ q1 =>
          cases q1 with
          | zero =>
            have hva : v.a11 = 0 := hv.1
            exact ⟨rfl, rfl, by simp [hva], rfl, rfl⟩
          | succ q2 =>
            have hva : v.a11 = 0 := by cases q2 <;> exact hv.1
            have hvb : v.b12 = 0 := by
              cases q2 with
              | zero => exact hv.2.2.2.2
              | succ _ => exact hv.2.2.2.2.1
            have h0 : (⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩ : DioEl) = ⟨0, 0, 0, 0, 0, 0⟩ :=
              dioEl_ext rfl rfl (by simp [hva]) rfl rfl (by simp [hvb])
            rw [h0]; exact dioIsHom_zero _
      | succ p2 =>
        have hu21 : u.a21 = 0 := by
          cases p2 with
          | zero => exact hu.2.1
          | succ _ => exact hu.2.1
        have h0 : (⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩ : DioEl) = ⟨0, 0, 0, 0, 0, 0⟩ :=
          dioEl_ext rfl rfl (by simp [hu21]) rfl rfl (by simp [hu21])
        rw [h0]; exact dioIsHom_zero _
  comp_bihom m1 n1 m2 n2 u v _ _ _ _ hu hv := by
    have hzeroCase : u.a21 = 0 →
        dioIsBiHom (m1 + m2 - 1) (n1 + n2 - 1) ⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩ := by
      intro hu21
      have h0 : (⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩ : DioEl) = ⟨0, 0, 0, 0, 0, 0⟩ :=
        dioEl_ext rfl rfl (by simp [hu21]) rfl rfl (by simp [hu21])
      rw [h0]; exact dioIsBiHom_zero _ _
    cases m1 with
    | zero => exact hzeroCase hu.2.1
    | succ a1 =>
      cases a1 with
      | zero =>
        cases n1 with
        | zero => exact hzeroCase hu.2.1
        | succ b1 =>
          cases b1 with
          | zero => exact hzeroCase hu.1
          | succ b2 =>
            cases b2 with
            | zero => exact hzeroCase hu.2.1
            | succ _ => exact hzeroCase hu.2.1
      | succ a2 =>
        cases a2 with
        | zero =>
          cases n1 with
          | zero => exact hzeroCase hu.2.1
          | succ b1 =>
            cases b1 with
            | zero =>
              -- (m1, n1) = (2, 1)
              cases m2 with
              | zero =>
                have hva : v.a11 = 0 := hv.1
                have hvb : v.b12 = 0 := hv.2.2.2.2.1
                have h0 : (⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩ : DioEl) = ⟨0, 0, 0, 0, 0, 0⟩ :=
                  dioEl_ext rfl rfl (by simp [hva]) rfl rfl (by simp [hvb])
                rw [h0]; exact dioIsBiHom_zero _ _
              | succ c1 =>
                cases c1 with
                | zero =>
                  cases n2 with
                  | zero =>
                    have hva : v.a11 = 0 := hv.1
                    have hvb : v.b12 = 0 := hv.2.2.2.2.1
                    have h0 : (⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩ : DioEl) = ⟨0, 0, 0, 0, 0, 0⟩ :=
                      dioEl_ext rfl rfl (by simp [hva]) rfl rfl (by simp [hvb])
                    rw [h0]; exact dioIsBiHom_zero _ _
                  | succ d1 =>
                    cases d1 with
                    | zero =>
                      -- (m2, n2) = (1, 1) -> (2, 1)
                      exact ⟨rfl, rfl, rfl, by simp [hv.2.2.2.1]⟩
                    | succ d2 =>
                      cases d2 with
                      | zero =>
                        -- (m2, n2) = (1, 2) -> (2, 2)
                        exact ⟨rfl, rfl, by simp [hv.1], rfl, rfl⟩
                      | succ _ =>
                        have hva : v.a11 = 0 := hv.1
                        have hvb : v.b12 = 0 := hv.2.2.2.2.1
                        have h0 : (⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩ : DioEl) = ⟨0, 0, 0, 0, 0, 0⟩ :=
                          dioEl_ext rfl rfl (by simp [hva]) rfl rfl (by simp [hvb])
                        rw [h0]; exact dioIsBiHom_zero _ _
                | succ c2 =>
                  have hva : v.a11 = 0 := by
                    cases c2 with
                    | zero =>
                      cases n2 with
                      | zero => exact hv.1
                      | succ d1 =>
                        cases d1 with
                        | zero => exact hv.1
                        | succ d2 =>
                          cases d2 with
                          | zero => exact hv.1
                          | succ _ => exact hv.1
                    | succ _ => exact hv.1
                  have hvb : v.b12 = 0 := by
                    cases c2 with
                    | zero =>
                      cases n2 with
                      | zero => exact hv.2.2.2.2.1
                      | succ d1 =>
                        cases d1 with
                        | zero => exact hv.2.2.1
                        | succ d2 =>
                          cases d2 with
                          | zero => exact hv.2.2.2.2
                          | succ _ => exact hv.2.2.2.2.1
                    | succ _ => exact hv.2.2.2.2.1
                  have h0 : (⟨0, 0, u.a21 * v.a11, 0, 0, u.a21 * v.b12⟩ : DioEl) = ⟨0, 0, 0, 0, 0, 0⟩ :=
                    dioEl_ext rfl rfl (by simp [hva]) rfl rfl (by simp [hvb])
                  rw [h0]; exact dioIsBiHom_zero _ _
            | succ b2 =>
              cases b2 with
              | zero => exact hzeroCase hu.2.1
              | succ _ => exact hzeroCase hu.2.1
        | succ _ => exact hzeroCase hu.2.1
  preLie q r _ _ _ _ _ := by
    have h0 : ∀ n : Nat,
        signAct (fun u : DioEl => ⟨-u.a11, -u.a21, -u.b21, -u.a12, -u.b12, -u.a22⟩) n
          ⟨0, 0, 0, 0, 0, 0⟩ = ⟨0, 0, 0, 0, 0, 0⟩ := by
      intro n
      unfold signAct
      split
      · rfl
      · rfl
    dsimp only
    simp only [Int.zero_mul, Int.mul_zero, Int.neg_zero, Int.add_zero]
    rw [h0 (q * r)]

private theorem part3_witness :
    ∃ (D : DioperadPreLie) (mu delta deltaBad f : D.A),
      D.isBiHom 2 1 mu ∧ D.isBiHom 1 2 delta ∧ D.isBiHom 1 2 deltaBad ∧ D.isBiHom 1 1 f ∧
      mu ≠ D.zero ∧ delta ≠ D.zero ∧
      D.comp mu mu = D.zero ∧ D.comp delta delta = D.zero ∧
      dioBracket D 1 1 mu delta = D.zero ∧
      mcDiff D mu 0 f ≠ D.zero ∧
      D.comp deltaBad deltaBad = D.zero ∧
      dioBracket D 1 1 mu deltaBad ≠ D.zero ∧
      D.comp (D.add mu deltaBad) (D.add mu deltaBad) ≠ D.zero := by
  refine ⟨concreteDioperad,
          ⟨0, 1, 0, 0, 0, 0⟩,
          ⟨0, 0, 0, 1, 0, 0⟩,
          ⟨0, 0, 0, 0, 1, 0⟩,
          ⟨1, 0, 0, 0, 0, 0⟩,
          ⟨rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl, rfl⟩,
          ?_, ?_, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · intro h; exact Int.one_ne_zero (congrArg DioEl.a21 h)
  · intro h; exact Int.one_ne_zero (congrArg DioEl.a12 h)
  · intro h; exact Int.one_ne_zero (congrArg DioEl.b21 h)
  · intro h; exact Int.one_ne_zero (congrArg DioEl.a22 h)
  · intro h; exact Int.one_ne_zero (congrArg DioEl.a22 h)

theorem OMA.solution : type_of% @OMA.S_mo_268891.main := by
  refine ⟨part1_antisym, part1_jacobi, part2_mc_diff, part2_bicomplex, part3_witness⟩
