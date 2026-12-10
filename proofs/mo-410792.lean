import OMAStatements.S_mo_410792

namespace OMA.S_mo_410792

/-! ### Part 1: Abstract Hopf Algebra Ring & Tensor Helpers -/

private theorem h_add_zero (A : HopfAlg) (a : A.H) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem h_neg_add (A : HopfAlg) (a : A.H) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem h_neg_unique (A : HopfAlg) {a b : A.H} (h : A.add a b = A.zero) :
    a = A.neg b := by
  calc
    a = A.add a A.zero := (h_add_zero A a).symm
    _ = A.add a (A.add b (A.neg b)) := by rw [A.add_neg]
    _ = A.add (A.add a b) (A.neg b) := (A.add_assoc a b (A.neg b)).symm
    _ = A.add A.zero (A.neg b) := by rw [h]
    _ = A.neg b := A.zero_add (A.neg b)

private theorem h_neg_add_dist (A : HopfAlg) (a b : A.H) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply h_neg_unique
  calc
    A.add (A.add (A.neg a) (A.neg b)) (A.add a b)
      = A.add (A.neg a) (A.add (A.neg b) (A.add a b)) := A.add_assoc _ _ _
    _ = A.add (A.neg a) (A.add (A.neg b) (A.add b a)) := by rw [A.add_comm a b]
    _ = A.add (A.neg a) (A.add (A.add (A.neg b) b) a) := by rw [← A.add_assoc (A.neg b) b a]
    _ = A.add (A.neg a) (A.add A.zero a) := by rw [h_neg_add]
    _ = A.add (A.neg a) a := by rw [A.zero_add]
    _ = A.zero := h_neg_add A a

private theorem h_neg_neg (A : HopfAlg) (a : A.H) : A.neg (A.neg a) = a :=
  (h_neg_unique A (A.add_neg a)).symm

private theorem h_mul_zero (A : HopfAlg) (a : A.H) : A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  calc
    A.mul a A.zero = A.add (A.mul a A.zero) A.zero := (h_add_zero A _).symm
    _ = A.add (A.mul a A.zero) (A.add (A.mul a A.zero) (A.neg (A.mul a A.zero))) := by rw [A.add_neg]
    _ = A.add (A.add (A.mul a A.zero) (A.mul a A.zero)) (A.neg (A.mul a A.zero)) := (A.add_assoc _ _ _).symm
    _ = A.add (A.mul a A.zero) (A.neg (A.mul a A.zero)) := by rw [h]
    _ = A.zero := A.add_neg _

private theorem h_zero_mul (A : HopfAlg) (a : A.H) : A.mul A.zero a = A.zero := by
  have h : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
    rw [← A.right_distrib, A.zero_add]
  calc
    A.mul A.zero a = A.add (A.mul A.zero a) A.zero := (h_add_zero A _).symm
    _ = A.add (A.mul A.zero a) (A.add (A.mul A.zero a) (A.neg (A.mul A.zero a))) := by rw [A.add_neg]
    _ = A.add (A.add (A.mul A.zero a) (A.mul A.zero a)) (A.neg (A.mul A.zero a)) := (A.add_assoc _ _ _).symm
    _ = A.add (A.mul A.zero a) (A.neg (A.mul A.zero a)) := by rw [h]
    _ = A.zero := A.add_neg _

private theorem h_mul_neg (A : HopfAlg) (a b : A.H) : A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply h_neg_unique
  rw [← A.left_distrib, h_neg_add, h_mul_zero]

private theorem h_neg_mul (A : HopfAlg) (a b : A.H) : A.mul (A.neg a) b = A.neg (A.mul a b) := by
  apply h_neg_unique
  rw [← A.right_distrib, h_neg_add, h_zero_mul]

private theorem t_add_zero (A : HopfAlg) (u : A.T) : A.tAdd u A.tZero = u := by
  rw [A.tAdd_comm, A.tZero_add]

private theorem t_neg_add (A : HopfAlg) (u : A.T) : A.tAdd (A.tNeg u) u = A.tZero := by
  rw [A.tAdd_comm, A.tAdd_neg]

private theorem t_neg_unique (A : HopfAlg) {u v : A.T} (h : A.tAdd u v = A.tZero) :
    u = A.tNeg v := by
  calc
    u = A.tAdd u A.tZero := (t_add_zero A u).symm
    _ = A.tAdd u (A.tAdd v (A.tNeg v)) := by rw [A.tAdd_neg]
    _ = A.tAdd (A.tAdd u v) (A.tNeg v) := (A.tAdd_assoc u v (A.tNeg v)).symm
    _ = A.tAdd A.tZero (A.tNeg v) := by rw [h]
    _ = A.tNeg v := A.tZero_add (A.tNeg v)

private theorem t_neg_add_dist (A : HopfAlg) (u v : A.T) :
    A.tNeg (A.tAdd u v) = A.tAdd (A.tNeg u) (A.tNeg v) := by
  symm
  apply t_neg_unique
  calc
    A.tAdd (A.tAdd (A.tNeg u) (A.tNeg v)) (A.tAdd u v)
      = A.tAdd (A.tNeg u) (A.tAdd (A.tNeg v) (A.tAdd u v)) := A.tAdd_assoc _ _ _
    _ = A.tAdd (A.tNeg u) (A.tAdd (A.tNeg v) (A.tAdd v u)) := by rw [A.tAdd_comm u v]
    _ = A.tAdd (A.tNeg u) (A.tAdd (A.tAdd (A.tNeg v) v) u) := by rw [← A.tAdd_assoc (A.tNeg v) v u]
    _ = A.tAdd (A.tNeg u) (A.tAdd A.tZero u) := by rw [t_neg_add]
    _ = A.tAdd (A.tNeg u) u := by rw [A.tZero_add]
    _ = A.tZero := t_neg_add A u

private theorem t_add4_cancel (A : HopfAlg) (a b c d : A.T) :
    A.tAdd (A.tAdd (A.tAdd a b) c) (A.tNeg (A.tAdd (A.tAdd d b) c)) =
      A.tAdd a (A.tNeg d) := by
  rw [t_neg_add_dist, t_neg_add_dist]
  calc
    A.tAdd (A.tAdd (A.tAdd a b) c) (A.tAdd (A.tAdd (A.tNeg d) (A.tNeg b)) (A.tNeg c))
      = A.tAdd (A.tAdd a b) (A.tAdd c (A.tAdd (A.tAdd (A.tNeg d) (A.tNeg b)) (A.tNeg c))) :=
          A.tAdd_assoc _ _ _
    _ = A.tAdd (A.tAdd a b) (A.tAdd (A.tAdd c (A.tNeg c)) (A.tAdd (A.tNeg d) (A.tNeg b))) := by
          rw [A.tAdd_comm (A.tAdd (A.tNeg d) (A.tNeg b)) (A.tNeg c), ← A.tAdd_assoc c (A.tNeg c)]
    _ = A.tAdd (A.tAdd a b) (A.tAdd (A.tNeg d) (A.tNeg b)) := by rw [A.tAdd_neg, A.tZero_add]
    _ = A.tAdd a (A.tAdd b (A.tAdd (A.tNeg d) (A.tNeg b))) := A.tAdd_assoc _ _ _
    _ = A.tAdd a (A.tAdd (A.tAdd b (A.tNeg b)) (A.tNeg d)) := by
          rw [A.tAdd_comm (A.tNeg d) (A.tNeg b), ← A.tAdd_assoc b (A.tNeg b)]
    _ = A.tAdd a (A.tNeg d) := by rw [A.tAdd_neg, A.tZero_add]

private theorem h_cancel_sum3 (A : HopfAlg) (a b c d e f : A.H) :
    A.add (A.add (A.add (A.add a (A.neg b)) (A.add c (A.neg d)))
                 (A.add (A.add d (A.neg e)) (A.add b (A.neg f))))
          (A.add (A.add f (A.neg c)) (A.add e (A.neg a))) = A.zero := by
  have swap2 : ∀ p q r s : A.H,
      A.add (A.add p q) (A.add r s) = A.add (A.add p r) (A.add q s) := by
    intro p q r s
    rw [A.add_assoc p q (A.add r s), ← A.add_assoc q r s, A.add_comm q r,
        A.add_assoc r q s, ← A.add_assoc p r (A.add q s)]
  have chain : ∀ u v w : A.H,
      A.add (A.add u (A.neg v)) (A.add v (A.neg w)) = A.add u (A.neg w) := by
    intro u v w
    rw [A.add_assoc u (A.neg v), ← A.add_assoc (A.neg v) v, h_neg_add, A.zero_add]
  have step1 : A.add (A.add (A.add a (A.neg b)) (A.add c (A.neg d)))
                     (A.add (A.add d (A.neg e)) (A.add b (A.neg f))) =
               A.add (A.add a (A.neg f)) (A.add c (A.neg e)) := by
    rw [A.add_comm (A.add d (A.neg e)) (A.add b (A.neg f)),
        swap2 (A.add a (A.neg b)) (A.add c (A.neg d)) (A.add b (A.neg f)) (A.add d (A.neg e)),
        chain a b f, chain c d e]
  rw [step1]
  rw [A.add_comm (A.add f (A.neg c)) (A.add e (A.neg a)),
      swap2 (A.add a (A.neg f)) (A.add c (A.neg e)) (A.add e (A.neg a)) (A.add f (A.neg c))]
  have hL : A.add (A.add a (A.neg f)) (A.add e (A.neg a)) = A.add e (A.neg f) := by
    rw [A.add_comm (A.add a (A.neg f)) (A.add e (A.neg a)), chain e a f]
  have hR : A.add (A.add c (A.neg e)) (A.add f (A.neg c)) = A.add f (A.neg e) := by
    rw [A.add_comm (A.add c (A.neg e)) (A.add f (A.neg c)), chain f c e]
  rw [hL, hR, chain e f e, A.add_neg]

/-! ### Part 2: Abstract Hopf Algebra Theorems (Primitives, Grouplikes, Morphisms) -/

private theorem prim_laws (A : HopfAlg) :
    IsPrimitive A A.zero ∧
    (∀ x y : A.H, IsPrimitive A x → IsPrimitive A y → IsPrimitive A (A.add x y)) ∧
    (∀ x : A.H, IsPrimitive A x → IsPrimitive A (A.neg x)) ∧
    (∀ x y : A.H, IsPrimitive A x → IsPrimitive A y → IsPrimitive A (A.bracket x y)) ∧
    (∀ x : A.H, IsPrimitive A x → A.antipode x = A.neg x) ∧
    (∀ x y z : A.H,
      A.add (A.add (A.bracket x (A.bracket y z)) (A.bracket y (A.bracket z x)))
        (A.bracket z (A.bracket x y)) = A.zero) := by
  have hZero : IsPrimitive A A.zero := by
    refine ⟨?_, A.counit_zero⟩
    rw [A.coprod_zero, A.pure_zero_left, A.pure_zero_right, A.tZero_add]
  have hAdd : ∀ x y : A.H, IsPrimitive A x → IsPrimitive A y → IsPrimitive A (A.add x y) := by
    intro x y ⟨hx, hcx⟩ ⟨hy, hcy⟩
    refine ⟨?_, by rw [A.counit_add, hcx, hcy]; rfl⟩
    rw [A.coprod_add, hx, hy, A.pure_add_left, A.pure_add_right]
    rw [A.tAdd_assoc (A.pure x A.one), ← A.tAdd_assoc (A.pure A.one x),
        A.tAdd_comm (A.pure A.one x) (A.pure y A.one),
        A.tAdd_assoc (A.pure y A.one), ← A.tAdd_assoc (A.pure x A.one)]
  have hNeg : ∀ x : A.H, IsPrimitive A x → IsPrimitive A (A.neg x) := by
    intro x ⟨hx, hcx⟩
    refine ⟨?_, by rw [A.counit_neg, hcx]; rfl⟩
    rw [A.coprod_neg, hx, t_neg_add_dist, A.pure_neg_left, A.pure_neg_right]
  have hBrack : ∀ x y : A.H, IsPrimitive A x → IsPrimitive A y → IsPrimitive A (A.bracket x y) := by
    intro x y ⟨hx, hcx⟩ ⟨hy, hcy⟩
    refine ⟨?_, by
      change A.counit (A.add (A.mul x y) (A.neg (A.mul y x))) = 0
      rw [A.counit_add, A.counit_neg, A.counit_mul, A.counit_mul, hcx, hcy]; rfl⟩
    change A.coprod (A.add (A.mul x y) (A.neg (A.mul y x))) =
           A.tAdd (A.pure (A.add (A.mul x y) (A.neg (A.mul y x))) A.one)
                  (A.pure A.one (A.add (A.mul x y) (A.neg (A.mul y x))))
    have hxy : A.coprod (A.mul x y) =
        A.tAdd (A.tAdd (A.tAdd (A.pure (A.mul x y) A.one) (A.pure x y)) (A.pure y x))
               (A.pure A.one (A.mul x y)) := by
      rw [A.coprod_mul, hx, hy, A.tRight_distrib, A.tLeft_distrib, A.tLeft_distrib,
          A.pure_mul, A.pure_mul, A.pure_mul, A.pure_mul]
      simp only [A.one_mul, A.mul_one]
      rw [← A.tAdd_assoc]
    have hyx : A.coprod (A.mul y x) =
        A.tAdd (A.tAdd (A.tAdd (A.pure (A.mul y x) A.one) (A.pure x y)) (A.pure y x))
               (A.pure A.one (A.mul y x)) := by
      rw [A.coprod_mul, hy, hx, A.tRight_distrib, A.tLeft_distrib, A.tLeft_distrib,
          A.pure_mul, A.pure_mul, A.pure_mul, A.pure_mul]
      simp only [A.one_mul, A.mul_one]
      rw [← A.tAdd_assoc,
          A.tAdd_assoc (A.pure (A.mul y x) A.one),
          A.tAdd_comm (A.pure y x) (A.pure x y),
          ← A.tAdd_assoc (A.pure (A.mul y x) A.one)]
    rw [A.coprod_add, A.coprod_neg, hxy, hyx]
    rw [A.pure_add_left, A.pure_neg_left, A.pure_add_right, A.pure_neg_right]
    rw [t_neg_add_dist (A := A) (A.tAdd (A.tAdd (A.pure (A.mul y x) A.one) (A.pure x y)) (A.pure y x))
                       (A.pure A.one (A.mul y x))]
    rw [A.tAdd_assoc (A.tAdd (A.tAdd (A.pure (A.mul x y) A.one) (A.pure x y)) (A.pure y x)),
        ← A.tAdd_assoc (A.pure A.one (A.mul x y)),
        A.tAdd_comm (A.pure A.one (A.mul x y)),
        A.tAdd_assoc (A.tNeg (A.tAdd (A.tAdd (A.pure (A.mul y x) A.one) (A.pure x y)) (A.pure y x))),
        ← A.tAdd_assoc (A.tAdd (A.tAdd (A.pure (A.mul x y) A.one) (A.pure x y)) (A.pure y x))]
    rw [t_add4_cancel A (A.pure (A.mul x y) A.one) (A.pure x y) (A.pure y x) (A.pure (A.mul y x) A.one)]
  have hAnti : ∀ x : A.H, IsPrimitive A x → A.antipode x = A.neg x := by
    intro x ⟨hx, hcx⟩
    have hlaw := A.antipode_prim_law x hx hcx
    rw [A.mul_one, A.antipode_one, A.one_mul] at hlaw
    exact h_neg_unique A hlaw
  have hJacobi : ∀ x y z : A.H,
      A.add (A.add (A.bracket x (A.bracket y z)) (A.bracket y (A.bracket z x)))
        (A.bracket z (A.bracket x y)) = A.zero := by
    intro x y z
    have expB : ∀ u v w : A.H,
        A.bracket u (A.bracket v w) =
          A.add (A.add (A.mul (A.mul u v) w) (A.neg (A.mul (A.mul u w) v)))
                (A.add (A.mul (A.mul w v) u) (A.neg (A.mul (A.mul v w) u))) := by
      intro u v w
      unfold HopfAlg.bracket
      rw [A.left_distrib, h_mul_neg, A.right_distrib, h_neg_mul,
          h_neg_add_dist, h_neg_neg, A.add_comm (A.neg (A.mul (A.mul v w) u)),
          ← A.mul_assoc, ← A.mul_assoc]
    rw [expB x y z, expB y z x, expB z x y]
    exact h_cancel_sum3 A
      (A.mul (A.mul x y) z) (A.mul (A.mul x z) y)
      (A.mul (A.mul z y) x) (A.mul (A.mul y z) x)
      (A.mul (A.mul y x) z) (A.mul (A.mul z x) y)
  exact ⟨hZero, hAdd, hNeg, hBrack, hAnti, hJacobi⟩

private theorem group_laws (A : HopfAlg) :
    IsGrouplike A A.one ∧
    (∀ g h : A.H, IsGrouplike A g → IsGrouplike A h → IsGrouplike A (A.mul g h)) ∧
    (∀ g : A.H, IsGrouplike A g →
      A.mul (A.antipode g) g = A.one ∧ A.mul g (A.antipode g) = A.one) := by
  refine ⟨⟨A.coprod_one, A.counit_one⟩, ?_, ?_⟩
  · intro g h ⟨hg, hcg⟩ ⟨hh, hch⟩
    refine ⟨?_, by rw [A.counit_mul, hcg, hch]; rfl⟩
    rw [A.coprod_mul, hg, hh, A.pure_mul]
  · intro g ⟨hg, hcg⟩
    exact A.antipode_group_law g hg hcg

private theorem hom_laws (A B : HopfAlg) (f : HopfHom A B) :
    (∀ x : A.H, IsPrimitive A x → IsPrimitive B (f.toFun x)) ∧
    (∀ x y : A.H, f.toFun (A.bracket x y) = B.bracket (f.toFun x) (f.toFun y)) ∧
    (∀ g : A.H, IsGrouplike A g → IsGrouplike B (f.toFun g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x ⟨hx, hcx⟩
    refine ⟨?_, by rw [f.map_counit, hcx]⟩
    rw [f.map_coprod, hx, f.map_tAdd, f.map_pure, f.map_pure, f.map_one]
  · intro x y
    unfold HopfAlg.bracket
    rw [f.map_add, f.map_neg, f.map_mul, f.map_mul]
  · intro g ⟨hg, hcg⟩
    refine ⟨?_, by rw [f.map_counit, hcg]⟩
    rw [f.map_coprod, hg, f.map_pure]

/-! ### Part 3: Divided-Power Hopf Algebra `DPSeries` & Exponential–Logarithm Correspondence -/

private theorem dp_prim_iff (p : DPSeries) : IsPrimDP p ↔ p = primDP (p 1) := by
  constructor
  · rintro ⟨hcop, hcoun⟩
    funext n
    cases n with
    | zero => exact hcoun
    | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
        have h := hcop (k + 1) 1
        change p (k + 2) = p (k + 1) * 0 + 0 * p 1 at h
        rw [Int.mul_zero, Int.zero_mul, Int.add_zero] at h
        exact h
  · intro h
    rw [h]
    refine ⟨?_, rfl⟩
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => change p 1 = 0 * 0 + 1 * p 1; rw [Int.zero_mul, Int.one_mul, Int.zero_add]
        | succ k => change 0 = 0 * 0 + 1 * 0; rfl
    | succ m =>
      have hge2 : ∀ t : Nat, 2 ≤ t → primDP (p 1) t = 0 := by
        intro t ht
        cases t with
        | zero => omega
        | succ t' =>
          cases t' with
          | zero => omega
          | succ _ => rfl
      cases m with
      | zero =>
        cases j with
        | zero => change p 1 = p 1 * 1 + 0 * 0; rw [Int.mul_one, Int.zero_mul, Int.add_zero]
        | succ k =>
          unfold coprodDP
          rw [hge2 (1 + (k + 1)) (by omega)]
          change 0 = p 1 * 0 + 0 * _
          rw [Int.mul_zero, Int.zero_mul, Int.add_zero]
      | succ k =>
        cases j with
        | zero => change 0 = 0 * 1 + 0 * 0; rfl
        | succ l =>
          unfold coprodDP
          rw [hge2 ((k + 2) + (l + 1)) (by omega)]
          change 0 = 0 * 0 + 0 * _
          rw [Int.mul_zero, Int.zero_mul, Int.add_zero]

private theorem dp_group_iff (g : DPSeries) : IsGroupDP g ↔ g = expDP (g 1) := by
  constructor
  · rintro ⟨hcop, hcoun⟩
    funext n
    induction n with
    | zero => exact hcoun.trans (Int.pow_zero (g 1)).symm
    | succ m ih =>
      have h := hcop m 1
      change g (m + 1) = g m * g 1 at h
      rw [h, ih]
      exact (Int.pow_succ (g 1) m).symm
  · intro h
    rw [h]
    refine ⟨?_, Int.pow_zero (g 1)⟩
    intro i j
    exact Int.pow_add (g 1) i j

private theorem dp_prim_and_group (c : Int) :
    IsPrimDP (primDP c) ∧ IsGroupDP (expDP c) := by
  constructor
  · exact (dp_prim_iff (primDP c)).mpr rfl
  · have h1 : expDP c 1 = c := Int.pow_one c
    exact (dp_group_iff (expDP c)).mpr (by rw [h1])

private theorem sumTo_add (f g : Nat → Int) :
    ∀ n : Nat, sumTo (fun k => f k + g k) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by
      change sumTo (fun k => f k + g k) n + (f (n + 1) + g (n + 1)) =
             (sumTo f n + f (n + 1)) + (sumTo g n + g (n + 1))
      rw [sumTo_add f g n]
      rw [Int.add_assoc (sumTo f n), Int.add_assoc (sumTo f n)]
      apply congrArg (sumTo f n + ·)
      rw [← Int.add_assoc (sumTo g n), Int.add_comm (sumTo g n) (f (n + 1)), Int.add_assoc]

private theorem sumTo_mul_left (a : Int) (f : Nat → Int) :
    ∀ n : Nat, sumTo (fun k => a * f k) n = a * sumTo f n
  | 0 => rfl
  | n + 1 => by
      change sumTo (fun k => a * f k) n + a * f (n + 1) = a * (sumTo f n + f (n + 1))
      rw [sumTo_mul_left a f n, Int.mul_add]

private theorem sumTo_congr (f g : Nat → Int) :
    ∀ n : Nat, (∀ k : Nat, k ≤ n → f k = g k) → sumTo f n = sumTo g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
      change sumTo f n + f (n + 1) = sumTo g n + g (n + 1)
      rw [sumTo_congr f g n (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl _)]

private theorem sumTo_shift (f : Nat → Int) :
    ∀ n : Nat, sumTo f (n + 1) = f 0 + sumTo (fun k => f (k + 1)) n
  | 0 => rfl
  | n + 1 => by
      change sumTo f (n + 1) + f (n + 2) = f 0 + (sumTo (fun k => f (k + 1)) n + f (n + 2))
      rw [sumTo_shift f n, Int.add_assoc]

private theorem natChoose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
      change natChoose n n + natChoose n (n + 1) = 1
      have hgt : ∀ a b : Nat, a < b → natChoose a b = 0 := by
        intro a
        induction a with
        | zero => intro b hb; cases b with | zero => cases hb | succ _ => rfl
        | succ a ih =>
          intro b hb
          cases b with
          | zero => cases hb
          | succ b =>
            change natChoose a b + natChoose a (b + 1) = 0
            rw [ih b (Nat.lt_of_succ_lt_succ hb), ih (b + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hb))]
      rw [natChoose_self n, hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem natChoose_succ_zero (n : Nat) : natChoose n (n + 1) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change natChoose n (n + 1) + natChoose n (n + 2) = 0
    have hgt : ∀ a b : Nat, a < b → natChoose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => cases hb | succ _ => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => cases hb
        | succ b =>
          change natChoose a b + natChoose a (b + 1) = 0
          rw [iha b (Nat.lt_of_succ_lt_succ hb), iha (b + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hb))]
    rw [ih, hgt n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n))]

private theorem binomial_sum (c d : Int) :
    ∀ n : Nat, sumTo (fun k => (natChoose n k : Int) * c ^ k * d ^ (n - k)) n = (c + d) ^ n
  | 0 => by
      simp only [sumTo, natChoose, Nat.sub_zero, Int.pow_zero, Int.mul_one]
      rfl
  | n + 1 => by
      rw [sumTo_shift]
      have h0 : (natChoose (n + 1) 0 : Int) * c ^ 0 * d ^ (n + 1 - 0) =
                d * ((natChoose n 0 : Int) * c ^ 0 * d ^ (n - 0)) := by
        simp only [natChoose, Nat.sub_zero, Int.natCast_one, Int.pow_zero, Int.pow_succ, Int.one_mul, Int.mul_one]
        exact Int.mul_comm (d ^ n) d
      have hmid : sumTo (fun k => (natChoose (n + 1) (k + 1) : Int) * c ^ (k + 1) * d ^ (n + 1 - (k + 1))) n =
                  sumTo (fun k => c * ((natChoose n k : Int) * c ^ k * d ^ (n - k))) n +
                  sumTo (fun k => d * ((natChoose n (k + 1) : Int) * c ^ (k + 1) * d ^ (n - (k + 1)))) n := by
        rw [← sumTo_add]
        apply sumTo_congr
        intro k hk
        have hch : (natChoose (n + 1) (k + 1) : Int) = (natChoose n k : Int) + (natChoose n (k + 1) : Int) := by
          change ((natChoose n k + natChoose n (k + 1) : Nat) : Int) = _
          exact Int.natCast_add _ _
        have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        rw [hch, hsub, Int.add_mul, Int.add_mul]
        apply congrArg₂ (· + ·)
        · rw [Int.pow_succ c k, Int.mul_comm (c ^ k) c,
              ← Int.mul_assoc (natChoose n k : Int) c (c ^ k),
              Int.mul_comm (natChoose n k : Int) c,
              Int.mul_assoc c, Int.mul_assoc c]
        · cases Nat.lt_or_ge k n with
          | inl hlt =>
            have hsub2 : n - k = (n - (k + 1)) + 1 := by
              have h1 : n - (k + 1) + (k + 1) = n := Nat.sub_add_cancel hlt
              have h2 : (n - (k + 1) + 1) + k = n := by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact h1
              exact (congrArg (fun t => t - k) h2.symm).trans (Nat.add_sub_cancel _ k)
            rw [hsub2, Int.pow_succ d (n - (k + 1))]
            rw [← Int.mul_assoc, Int.mul_comm _ d]
          | inr hge =>
            have hkn : k = n := Nat.le_antisymm hk hge
            rw [hkn, natChoose_succ_zero n]
            simp only [Int.natCast_zero, Int.zero_mul, Int.mul_zero]
      rw [h0, hmid]
      rw [← Int.add_assoc, Int.add_comm (d * _), Int.add_assoc]
      rw [sumTo_mul_left c, binomial_sum c d n]
      have hd : d * ((natChoose n 0 : Int) * c ^ 0 * d ^ (n - 0)) +
                sumTo (fun k => d * ((natChoose n (k + 1) : Int) * c ^ (k + 1) * d ^ (n - (k + 1)))) n =
                d * (c + d) ^ n := by
        rw [sumTo_mul_left d, ← Int.mul_add]
        apply congrArg (d * ·)
        have hshift := sumTo_shift (fun k => (natChoose n k : Int) * c ^ k * d ^ (n - k)) n
        have hlast : (natChoose n (n + 1) : Int) * c ^ (n + 1) * d ^ (n - (n + 1)) = 0 := by
          rw [natChoose_succ_zero n]
          change (0 : Int) * _ * _ = 0
          rw [Int.zero_mul, Int.zero_mul]
        have hsum : sumTo (fun k => (natChoose n k : Int) * c ^ k * d ^ (n - k)) (n + 1) =
                    sumTo (fun k => (natChoose n k : Int) * c ^ k * d ^ (n - k)) n := by
          change sumTo (fun k => (natChoose n k : Int) * c ^ k * d ^ (n - k)) n +
                 (natChoose n (n + 1) : Int) * c ^ (n + 1) * d ^ (n - (n + 1)) =
                 sumTo (fun k => (natChoose n k : Int) * c ^ k * d ^ (n - k)) n
          rw [hlast, Int.add_zero]
        rw [← hshift, hsum]
        exact binomial_sum c d n
      rw [hd, ← Int.add_mul, Int.mul_comm]
      exact (Int.pow_succ (c + d) n).symm

private theorem dp_mul_exp (c d : Int) :
    mulDP (expDP c) (expDP d) = expDP (c + d) := by
  funext n
  exact binomial_sum c d n

private theorem dp_antipode_exp (c : Int) :
    antipodeDP (expDP c) = expDP (-c) := by
  funext n
  unfold antipodeDP expDP
  induction n with
  | zero =>
    simp only [Int.pow_zero, Int.mul_one]
  | succ m ih =>
    simp only [Int.pow_succ]
    rw [← ih]
    have hmul4 : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := by
      intro p q r s
      rw [Int.mul_assoc p q (r * s), ← Int.mul_assoc q r s, Int.mul_comm q r,
          Int.mul_assoc r q s, ← Int.mul_assoc p r (q * s)]
    rw [hmul4, Int.neg_one_mul]

private theorem dp_exp_inv (c : Int) :
    mulDP (expDP c) (antipodeDP (expDP c)) = oneDP := by
  rw [dp_antipode_exp, dp_mul_exp, Int.add_right_neg]
  funext n
  cases n with
  | zero => rfl
  | succ m =>
    simp only [expDP, oneDP, Int.pow_succ, Int.mul_zero]

private theorem dp_log_exp (c : Int) : logDP (expDP c) = primDP c := by
  unfold logDP expDP
  rw [Int.pow_one]

/-! ### Part 4: Concrete Non-Degenerate Witness `z2GroupHopf` (`ℤ[ℤ/2ℤ]`) -/

private def z2Hopf : HopfAlg where
  H := Bool → Int
  zero _ := 0
  one b := if b then 0 else 1
  add a b k := a k + b k
  neg a k := -a k
  mul a b k := a false * b k + a true * b (!k)
  add_assoc a b c := funext fun k => Int.add_assoc (a k) (b k) (c k)
  add_comm a b := funext fun k => Int.add_comm (a k) (b k)
  zero_add a := funext fun k => Int.zero_add (a k)
  add_neg a := funext fun k => Int.add_right_neg (a k)
  mul_assoc a b c := funext fun k => by
    cases k <;>
    · simp only [Bool.not_false, Bool.not_true, Int.add_mul, Int.mul_add, Int.mul_assoc]
      omega
  one_mul a := funext fun k => by
    simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.add_zero]
  mul_one a := funext fun k => by
    cases k <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  left_distrib a b c := funext fun k => by
    dsimp only
    simp only [Int.mul_add]
    rw [Int.add_assoc (a false * b k), Int.add_assoc (a false * b k)]
    apply congrArg (a false * b k + ·)
    rw [← Int.add_assoc (a false * c k), Int.add_comm (a false * c k) (a true * b (!k)), Int.add_assoc]
  right_distrib a b c := funext fun k => by
    dsimp only
    simp only [Int.add_mul]
    rw [Int.add_assoc (a false * c k), Int.add_assoc (a false * c k)]
    apply congrArg (a false * c k + ·)
    rw [← Int.add_assoc (b false * c k), Int.add_comm (b false * c k) (a true * c (!k)), Int.add_assoc]
  T := Bool → Bool → Int
  tZero _ _ := 0
  tAdd u v i j := u i j + v i j
  tNeg u i j := -u i j
  tMul u v i j :=
    (u false false * v i j + u false true * v i (!j)) +
    (u true false * v (!i) j + u true true * v (!i) (!j))
  pure a b i j := a i * b j
  tAdd_assoc u v w := funext fun i => funext fun j => Int.add_assoc _ _ _
  tAdd_comm u v := funext fun i => funext fun j => Int.add_comm _ _
  tZero_add u := funext fun i => funext fun j => Int.zero_add _
  tAdd_neg u := funext fun i => funext fun j => Int.add_right_neg _
  tLeft_distrib u v w := funext fun i => funext fun j => by
    dsimp only
    simp only [Int.mul_add]
    omega
  tRight_distrib u v w := funext fun i => funext fun j => by
    dsimp only
    simp only [Int.add_mul]
    omega
  pure_mul a b c d := funext fun i => funext fun j => by
    dsimp only
    simp only [Int.add_mul, Int.mul_add]
    have rearr : ∀ p q r s : Int, p * q * (r * s) = (p * r) * (q * s) := by
      intro p q r s
      rw [Int.mul_assoc p q (r * s), ← Int.mul_assoc q r s, Int.mul_comm q r,
          Int.mul_assoc r q s, ← Int.mul_assoc p r (q * s)]
    rw [rearr (a false) (b false), rearr (a false) (b true),
        rearr (a true) (b false), rearr (a true) (b true)]
    omega
  pure_add_left a b c := funext fun i => funext fun j => Int.add_mul _ _ _
  pure_add_right a b c := funext fun i => funext fun j => Int.mul_add _ _ _
  pure_neg_left a b := funext fun i => funext fun j => Int.neg_mul _ _
  pure_neg_right a b := funext fun i => funext fun j => Int.mul_neg _ _
  pure_zero_left b := funext fun i => funext fun j => Int.zero_mul _
  pure_zero_right a := funext fun i => funext fun j => Int.mul_zero _
  coprod a i j := if i = j then a i else 0
  counit a := a false + a true
  antipode a := a
  coprod_add a b := funext fun i => funext fun j => by cases i <;> cases j <;> rfl
  coprod_neg a := funext fun i => funext fun j => by cases i <;> cases j <;> rfl
  coprod_zero := funext fun i => funext fun j => by cases i <;> cases j <;> rfl
  coprod_one := funext fun i => funext fun j => by cases i <;> cases j <;> rfl
  coprod_mul a b := funext fun i => funext fun j => by
    cases i <;> cases j <;>
      simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
                 Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
  counit_add a b := by
    dsimp only
    rw [Int.add_assoc (a false), Int.add_assoc (a false)]
    apply congrArg (a false + ·)
    rw [← Int.add_assoc (b false), Int.add_comm (b false) (a true), Int.add_assoc]
  counit_neg a := by dsimp only; omega
  counit_zero := rfl
  counit_one := rfl
  counit_mul a b := by
    simp only [Bool.not_false, Bool.not_true, Int.add_mul, Int.mul_add]
    omega
  antipode_one := rfl
  antipode_prim_law x hcop hcoun := by
    have h00 : x false = x false * 1 + 1 * x false :=
      congrFun (congrFun hcop false) false
    rw [Int.mul_one, Int.one_mul] at h00
    have hxf : x false = 0 := by
      have h : x false + (-x false) = (x false + x false) + (-x false) :=
        congrArg (· + (-x false)) h00
      rw [Int.add_right_neg, Int.add_assoc, Int.add_right_neg, Int.add_zero] at h
      exact h.symm
    have hxt : x true = 0 := by
      change x false + x true = 0 at hcoun
      rw [hxf, Int.zero_add] at hcoun
      exact hcoun
    funext k
    cases k <;> simp only [hxf, hxt, Bool.not_false, Bool.not_true] <;> rfl
  antipode_group_law g hcop hcoun := by
    have h01 : (0 : Int) = g false * g true :=
      congrFun (congrFun hcop false) true
    have hprod : g false * g true = 0 := h01.symm
    have hmul : (fun k => g false * g k + g true * g (!k)) = (fun b => if b then 0 else 1) := by
      cases Int.mul_eq_zero.mp hprod with
      | inl hgf =>
        have hgt : g true = 1 := by
          change g false + g true = 1 at hcoun
          rw [hgf, Int.zero_add] at hcoun
          exact hcoun
        funext k
        cases k <;> simp only [hgf, hgt, Bool.not_false, Bool.not_true] <;> rfl
      | inr hgt =>
        have hgf : g false = 1 := by
          change g false + g true = 1 at hcoun
          rw [hgt, Int.add_zero] at hcoun
          exact hcoun
        funext k
        cases k <;> simp only [hgf, hgt, Bool.not_false, Bool.not_true] <;> rfl
    exact ⟨hmul, hmul⟩

private theorem witnesses_part :
    (∃ (A : HopfAlg) (g₁ g₂ x : A.H),
      IsGrouplike A g₁ ∧ IsGrouplike A g₂ ∧ g₁ ≠ g₂ ∧
      A.counit x = 0 ∧ ¬ IsPrimitive A x) ∧
    (IsPrimDP (primDP 1) ∧ primDP 1 1 = 1 ∧ ¬ IsGroupDP (primDP 1) ∧
      IsGroupDP (expDP 2) ∧ expDP 2 2 = 4 ∧ ¬ IsPrimDP (expDP 2) ∧
      mulDP (expDP 2) (expDP 3) = expDP 5) := by
  have hHopf : ∃ (A : HopfAlg) (g₁ g₂ x : A.H),
      IsGrouplike A g₁ ∧ IsGrouplike A g₂ ∧ g₁ ≠ g₂ ∧
      A.counit x = 0 ∧ ¬ IsPrimitive A x := by
    let g₁ : z2Hopf.H := fun b => if b then 0 else 1
    let g₂ : z2Hopf.H := fun b => if b then 1 else 0
    let x : z2Hopf.H := fun b => if b then -1 else 1
    refine ⟨z2Hopf, g₁, g₂, x, ?_, ?_, ?_, rfl, ?_⟩
    · refine ⟨funext fun i => funext fun j => by cases i <;> cases j <;> rfl, rfl⟩
    · refine ⟨funext fun i => funext fun j => by cases i <;> cases j <;> rfl, rfl⟩
    · intro h
      have h0 : (1 : Int) = 0 := congrFun h false
      cases h0
    · rintro ⟨hcop, _⟩
      have h00 : (1 : Int) = 2 := congrFun (congrFun hcop false) false
      cases h00
  have hDP : IsPrimDP (primDP 1) ∧ primDP 1 1 = 1 ∧ ¬ IsGroupDP (primDP 1) ∧
      IsGroupDP (expDP 2) ∧ expDP 2 2 = 4 ∧ ¬ IsPrimDP (expDP 2) ∧
      mulDP (expDP 2) (expDP 3) = expDP 5 := by
    refine ⟨(dp_prim_and_group 1).1, rfl, ?_, (dp_prim_and_group 2).2, rfl, ?_, dp_mul_exp 2 3⟩
    · rintro ⟨_, hc⟩; cases hc
    · rintro ⟨_, hc⟩; cases hc
  exact ⟨hHopf, hDP⟩

end OMA.S_mo_410792

theorem OMA.solution : type_of% @OMA.S_mo_410792.main :=
  ⟨⟨OMA.S_mo_410792.prim_laws,
    OMA.S_mo_410792.group_laws,
    OMA.S_mo_410792.hom_laws⟩,
   ⟨OMA.S_mo_410792.dp_prim_iff,
    OMA.S_mo_410792.dp_group_iff,
    OMA.S_mo_410792.dp_prim_and_group,
    OMA.S_mo_410792.dp_mul_exp,
    OMA.S_mo_410792.dp_antipode_exp,
    OMA.S_mo_410792.dp_exp_inv,
    OMA.S_mo_410792.dp_log_exp⟩,
   OMA.S_mo_410792.witnesses_part⟩
