import OMAStatements.S_mo_264451

namespace OMA.S_mo_264451

section RingAndSpaceLemmas

variable {K V : Type} (R : CommRingHalf K)

private theorem r_add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_cancel_left {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_zero : R.neg R.zero = R.zero := by
  have h := R.add_neg R.zero
  rw [R.zero_add] at h
  exact h

private theorem r_neg_neg (a : K) : R.neg (R.neg a) = a := by
  apply r_add_cancel_left R (a := R.neg a)
  rw [R.add_neg, r_neg_add]

private theorem r_neg_add_distrib (a b : K) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply r_add_cancel_left R (a := R.add a b)
  rw [R.add_neg, R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
      R.add_assoc (R.neg a) b (R.neg b), R.add_neg, r_add_zero, R.add_neg]

private theorem r_mul_one (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_zero (a : K) : R.mul a R.zero = R.zero := by
  apply r_add_cancel_left R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, r_add_zero]

private theorem r_zero_mul (a : K) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (a b : K) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply r_add_cancel_left R (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, r_mul_zero, R.add_neg]

private theorem r_neg_mul (a b : K) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_neg_mul_neg (a b : K) : R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

private theorem r_add_add_add_comm (a b c d : K) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c,
      R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

private theorem r_eq_zero_of_neg_eq {a : K} (h : R.neg a = a) : a = R.zero := by
  have h2 : R.add a a = R.zero := by
    have h1 := R.add_neg a
    rw [h] at h1
    exact h1
  have hmul : R.mul (R.add R.one R.one) a = R.zero := by
    rw [r_right_distrib, R.one_mul]
    exact h2
  have h3 := congrArg (R.mul R.half) hmul
  rw [← R.mul_assoc, R.mul_comm R.half (R.add R.one R.one),
      R.two_mul_half, R.one_mul, r_mul_zero] at h3
  exact h3

-- Inner product space basic lemmas
variable {R} (E : InnerProdSpace R V)

private theorem v_add_zero (v : V) : E.add v E.zero = v := by
  rw [E.add_comm, E.zero_add]

private theorem v_neg_add (v : V) : E.add (E.neg v) v = E.zero := by
  rw [E.add_comm, E.add_neg]

private theorem v_add_cancel_left {u v w : V} (h : E.add u v = E.add u w) : v = w := by
  have h1 := congrArg (E.add (E.neg u)) h
  rw [← E.add_assoc, ← E.add_assoc, v_neg_add, E.zero_add, E.zero_add] at h1
  exact h1

private theorem v_neg_zero : E.neg E.zero = E.zero := by
  have h := E.add_neg E.zero
  rw [E.zero_add] at h
  exact h

private theorem v_neg_neg (v : V) : E.neg (E.neg v) = v := by
  apply v_add_cancel_left E (u := E.neg v)
  rw [E.add_neg, v_neg_add]

private theorem v_neg_add_distrib (u v : V) :
    E.neg (E.add u v) = E.add (E.neg u) (E.neg v) := by
  apply v_add_cancel_left E (u := E.add u v)
  rw [E.add_neg, E.add_assoc, ← E.add_assoc v (E.neg u) (E.neg v), E.add_comm v (E.neg u),
      E.add_assoc (E.neg u) v (E.neg v), E.add_neg, v_add_zero, E.add_neg]

private theorem v_zero_smul (v : V) : E.smul R.zero v = E.zero := by
  apply v_add_cancel_left E (u := E.smul R.zero v)
  rw [← E.add_smul, R.zero_add, v_add_zero]

private theorem v_smul_zero (a : K) : E.smul a E.zero = E.zero := by
  apply v_add_cancel_left E (u := E.smul a E.zero)
  rw [← E.smul_add, E.zero_add, v_add_zero]

private theorem v_smul_neg (a : K) (v : V) : E.smul a (E.neg v) = E.neg (E.smul a v) := by
  apply v_add_cancel_left E (u := E.smul a v)
  rw [← E.smul_add, E.add_neg, v_smul_zero, E.add_neg]

private theorem v_neg_smul (a : K) (v : V) : E.smul (R.neg a) v = E.neg (E.smul a v) := by
  apply v_add_cancel_left E (u := E.smul a v)
  rw [← E.add_smul, R.add_neg, v_zero_smul, E.add_neg]

private theorem v_eq_zero_of_neg_eq {v : V} (h : E.neg v = v) : v = E.zero := by
  have h2 : E.add v v = E.zero := by
    have h1 := E.add_neg v
    rw [h] at h1
    exact h1
  have hsmul : E.smul (R.add R.one R.one) v = E.zero := by
    rw [E.add_smul, E.smul_one]
    exact h2
  have h3 := congrArg (E.smul R.half) hsmul
  rw [← E.smul_mul, R.mul_comm R.half (R.add R.one R.one),
      R.two_mul_half, E.smul_one, v_smul_zero] at h3
  exact h3

private theorem v_add_add_add_comm (a b c d : V) :
    E.add (E.add a b) (E.add c d) = E.add (E.add a c) (E.add b d) := by
  rw [E.add_assoc a b (E.add c d), ← E.add_assoc b c d, E.add_comm b c,
      E.add_assoc c b d, ← E.add_assoc a c (E.add b d)]

private theorem g_add_right (u v w : V) :
    E.g u (E.add v w) = R.add (E.g u v) (E.g u w) := by
  rw [E.g_symm, E.g_add_left, E.g_symm v u, E.g_symm w u]

private theorem g_smul_right (a : K) (u v : V) :
    E.g u (E.smul a v) = R.mul a (E.g u v) := by
  rw [E.g_symm, E.g_smul_left, E.g_symm v u]

private theorem g_neg_left (u v : V) : E.g (E.neg u) v = R.neg (E.g u v) := by
  have h : E.neg u = E.smul (R.neg R.one) u := by
    rw [v_neg_smul, E.smul_one]
  rw [h, E.g_smul_left, r_neg_mul, R.one_mul]

private theorem g_neg_right (u v : V) : E.g u (E.neg v) = R.neg (E.g u v) := by
  rw [E.g_symm, g_neg_left, E.g_symm]

end RingAndSpaceLemmas

section Part1

private theorem reflect_X {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X : V)
    (hX : E.g X X = R.one) : reflect E X X = X := by
  unfold reflect vsub
  rw [hX, r_mul_one, E.add_smul, E.smul_one, E.add_assoc, E.add_neg, v_add_zero]

private theorem reflect_perp {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X Y : V)
    (hY : IsPerp E X Y) : reflect E X Y = E.neg Y := by
  unfold reflect vsub
  unfold IsPerp at hY
  rw [hY, r_mul_zero, v_zero_smul, E.zero_add]

private theorem reflect_add {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X u v : V) :
    reflect E X (E.add u v) = E.add (reflect E X u) (reflect E X v) := by
  unfold reflect vsub
  rw [E.g_add_left, R.left_distrib, E.add_smul, v_neg_add_distrib, v_add_add_add_comm]

private theorem reflect_smul {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X : V)
    (a : K) (v : V) : reflect E X (E.smul a v) = E.smul a (reflect E X v) := by
  unfold reflect vsub
  rw [E.g_smul_left, E.smul_add, v_smul_neg, ← E.smul_mul]
  congr 2
  rw [← R.mul_assoc, R.mul_comm (R.add R.one R.one) a, R.mul_assoc]

private theorem reflect_invol {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X : V)
    (hX : E.g X X = R.one) (v : V) : reflect E X (reflect E X v) = v := by
  have hg : E.g (reflect E X v) X = E.g v X := by
    unfold reflect vsub
    rw [E.g_add_left, E.g_smul_left, hX, r_mul_one, g_neg_left,
        r_right_distrib, R.one_mul, R.add_assoc, R.add_neg, r_add_zero]
  change vsub E (E.smul (R.mul (R.add R.one R.one) (E.g (reflect E X v) X)) X) (reflect E X v) = v
  rw [hg]
  unfold reflect vsub
  rw [v_neg_add_distrib, v_neg_neg, ← E.add_assoc, E.add_neg, E.zero_add]

private theorem reflect_orthog {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X : V)
    (hX : E.g X X = R.one) (u v : V) :
    E.g (reflect E X u) (reflect E X v) = E.g u v := by
  unfold reflect vsub
  let two := R.add R.one R.one
  let au := R.mul two (E.g u X)
  let av := R.mul two (E.g v X)
  change E.g (E.add (E.smul au X) (E.neg u)) (E.add (E.smul av X) (E.neg v)) = E.g u v
  rw [E.g_add_left, g_add_right, g_add_right,
      E.g_smul_left, g_smul_right, hX, r_mul_one,
      E.g_smul_left, g_neg_right, r_mul_neg, E.g_symm X v,
      g_neg_left, g_smul_right,
      g_neg_left, g_neg_right, r_neg_neg]
  have hsum : R.add (R.add (R.mul au av) (R.neg (R.mul au (E.g v X))))
      (R.neg (R.mul av (E.g u X))) = R.zero := by
    have h1 : R.mul au av = R.add (R.mul au (E.g v X)) (R.mul av (E.g u X)) := by
      show R.mul (R.mul two (E.g u X)) (R.mul two (E.g v X)) =
           R.add (R.mul (R.mul two (E.g u X)) (E.g v X))
                 (R.mul (R.mul two (E.g v X)) (E.g u X))
      have hcomm : R.mul (R.mul two (E.g v X)) (E.g u X) =
          R.mul (R.mul two (E.g u X)) (E.g v X) := by
        rw [R.mul_assoc two (E.g v X) (E.g u X), R.mul_comm (E.g v X) (E.g u X),
            ← R.mul_assoc two (E.g u X) (E.g v X)]
      rw [hcomm, ← r_right_distrib R (R.mul two (E.g u X)) (R.mul two (E.g u X)) (E.g v X)]
      rw [← R.left_distrib two (E.g u X) (E.g u X)]
      have h2u : R.mul (R.mul two (E.g u X)) two = R.mul two (R.add (E.g u X) (E.g u X)) := by
        rw [R.mul_comm (R.mul two (E.g u X)) two]
        congr 1
        show R.mul (R.add R.one R.one) (E.g u X) = R.add (E.g u X) (E.g u X)
        rw [r_right_distrib, R.one_mul]
      rw [← R.mul_assoc (R.mul two (E.g u X)) two (E.g v X), h2u]
    rw [h1, R.add_assoc, ← r_neg_add_distrib, R.add_neg]
  rw [← R.add_assoc, hsum, R.zero_add]

private theorem part1_reflection (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V)
    (X : V) (hX : E.g X X = R.one) :
    reflect E X X = X ∧
    (∀ Y, IsPerp E X Y → reflect E X Y = E.neg Y) ∧
    (∀ u v, reflect E X (E.add u v) = E.add (reflect E X u) (reflect E X v)) ∧
    (∀ a v, reflect E X (E.smul a v) = E.smul a (reflect E X v)) ∧
    (∀ v, reflect E X (reflect E X v) = v) ∧
    (∀ u v, E.g (reflect E X u) (reflect E X v) = E.g u v) ∧
    (∀ v, reflect E X v = v ↔ v = E.smul (E.g v X) X) ∧
    (∀ v, reflect E X v = E.neg v ↔ IsPerp E X v) := by
  refine ⟨reflect_X E X hX, reflect_perp E X, reflect_add E X, reflect_smul E X,
          reflect_invol E X hX, reflect_orthog E X hX, ?_, ?_⟩
  · -- Fixed-point eigenspace: F(v) = v ↔ v = g(v, X) · X
    intro v
    constructor
    · intro hfix
      have hdiff : E.neg (vsub E v (E.smul (E.g v X) X)) = vsub E v (E.smul (E.g v X) X) := by
        unfold reflect vsub at hfix
        unfold vsub
        rw [r_right_distrib, R.one_mul, E.add_smul] at hfix
        -- hfix : (g(v,X)X + g(v,X)X) + (-v) = v
        have h1 := congrArg (fun z => E.add z (E.neg (E.smul (E.g v X) X))) hfix
        rw [E.add_comm (E.add (E.smul (E.g v X) X) (E.smul (E.g v X) X)) (E.neg v),
            E.add_assoc (E.neg v) _ (E.neg (E.smul (E.g v X) X)),
            E.add_assoc (E.smul (E.g v X) X) (E.smul (E.g v X) X) (E.neg (E.smul (E.g v X) X)),
            E.add_neg, v_add_zero] at h1
        rw [v_neg_add_distrib, v_neg_neg]
        exact h1
      have h0 := v_eq_zero_of_neg_eq E hdiff
      unfold vsub at h0
      have h1 := congrArg (fun z => E.add z (E.smul (E.g v X) X)) h0
      rw [E.add_assoc, v_neg_add, v_add_zero, E.zero_add] at h1
      exact h1
    · intro hv
      have h1 := congrArg (reflect E X) hv
      rw [reflect_smul, reflect_X E X hX, ← hv] at h1
      exact h1
  · -- (-1)-eigenspace: F(v) = -v ↔ g(v, X) = 0
    intro v
    constructor
    · intro hneg
      have hg := congrArg (fun z => E.g z X) hneg
      have hgf : E.g (reflect E X v) X = E.g v X := by
        unfold reflect vsub
        rw [E.g_add_left, E.g_smul_left, hX, r_mul_one, g_neg_left,
            r_right_distrib, R.one_mul, R.add_assoc, R.add_neg, r_add_zero]
      rw [hgf, g_neg_left] at hg
      exact r_eq_zero_of_neg_eq R hg.symm
    · exact reflect_perp E X v

end Part1

section Part2And3

private theorem ksum_zero {K : Type} (R : CommRingHalf K) {n : Nat} :
    ksum R (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold ksum
    rw [ih, R.zero_add]

private theorem ksum_congr {K : Type} (R : CommRingHalf K) {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) : ksum R f = ksum R g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold ksum
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem part2_curvature_laws (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V)
    (X : V) (hX : E.g X X = R.one) :
    (∀ (Rm : AlgCurvature E), CurvInv (reflect E X) Rm →
      (∀ Y₁ Y₂ Y₃, IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ →
        Rm.eval Y₁ Y₂ Y₃ X = R.zero ∧
        Rm.eval Y₁ Y₂ X Y₃ = R.zero ∧
        Rm.eval Y₁ X Y₂ Y₃ = R.zero ∧
        Rm.eval X Y₁ Y₂ Y₃ = R.zero) ∧
      (∀ (n : Nat) (e : Fin (n + 1) → V),
        e ⟨0, by omega⟩ = X →
        (∀ i : Fin n, IsPerp E X (e i.succ)) →
        ∀ Y, IsPerp E X Y → ricci e Rm X Y = R.zero)) ∧
    (∀ (DR : CovCurvDeriv E), DerivInv (reflect E X) DR →
      ∀ Y₀ Y₁ Y₂ Y₃ Y₄,
        IsPerp E X Y₀ → IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ → IsPerp E X Y₄ →
        DR.eval Y₀ Y₁ Y₂ Y₃ Y₄ = R.zero ∧
        DR.eval X Y₁ Y₂ Y₃ X = R.zero ∧
        DR.eval Y₀ Y₁ X X Y₂ = R.zero) := by
  have hFX := reflect_X E X hX
  constructor
  · intro Rm hInv
    have hodd : ∀ Y₁ Y₂ Y₃, IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ →
        Rm.eval Y₁ Y₂ Y₃ X = R.zero ∧
        Rm.eval Y₁ Y₂ X Y₃ = R.zero ∧
        Rm.eval Y₁ X Y₂ Y₃ = R.zero ∧
        Rm.eval X Y₁ Y₂ Y₃ = R.zero := by
      intro Y₁ Y₂ Y₃ h1 h2 h3
      have hF1 := reflect_perp E X Y₁ h1
      have hF2 := reflect_perp E X Y₂ h2
      have hF3 := reflect_perp E X Y₃ h3
      have c1 : Rm.eval Y₁ Y₂ Y₃ X = R.zero := by
        have h := hInv Y₁ Y₂ Y₃ X
        rw [hF1, hF2, hF3, hFX, Rm.neg_1, Rm.neg_2, Rm.neg_3, r_neg_neg] at h
        exact r_eq_zero_of_neg_eq R h
      have c2 : Rm.eval Y₁ Y₂ X Y₃ = R.zero := by
        rw [Rm.skew_34, c1, r_neg_zero]
      have c3 : Rm.eval Y₁ X Y₂ Y₃ = R.zero := by
        rw [Rm.pair_symm]
        have h := hInv Y₂ Y₃ Y₁ X
        rw [hF2, hF3, hF1, hFX, Rm.neg_1, Rm.neg_2, Rm.neg_3, r_neg_neg] at h
        exact r_eq_zero_of_neg_eq R h
      have c4 : Rm.eval X Y₁ Y₂ Y₃ = R.zero := by
        rw [Rm.skew_12, c3, r_neg_zero]
      exact ⟨c1, c2, c3, c4⟩
    refine ⟨hodd, ?_⟩
    intro n e he0 heperp Y hY
    unfold ricci
    have hzero_term : ∀ i : Fin (n + 1), Rm.eval (e i) X Y (e i) = R.zero := by
      intro i
      refine Fin.cases ?_ ?_ i
      · change Rm.eval (e ⟨0, by omega⟩) X Y (e ⟨0, by omega⟩) = R.zero
        rw [he0]
        exact r_eq_zero_of_neg_eq R (Rm.skew_12 X X Y X).symm
      · intro j
        exact (hodd (e j.succ) Y (e j.succ) (heperp j) hY (heperp j)).2.2.1
    rw [ksum_congr R hzero_term, ksum_zero]
  · intro DR hInv Y₀ Y₁ Y₂ Y₃ Y₄ h0 h1 h2 h3 h4
    have hF0 := reflect_perp E X Y₀ h0
    have hF1 := reflect_perp E X Y₁ h1
    have hF2 := reflect_perp E X Y₂ h2
    have hF3 := reflect_perp E X Y₃ h3
    have hF4 := reflect_perp E X Y₄ h4
    refine ⟨?_, ?_, ?_⟩
    · have h := hInv Y₀ Y₁ Y₂ Y₃ Y₄
      rw [hF0, hF1, hF2, hF3, hF4, DR.neg_1, DR.neg_2, DR.neg_3, DR.neg_4, DR.neg_5,
          r_neg_neg, r_neg_neg] at h
      exact r_eq_zero_of_neg_eq R h
    · have h := hInv X Y₁ Y₂ Y₃ X
      rw [hFX, hF1, hF2, hF3, DR.neg_2, DR.neg_3, DR.neg_4, r_neg_neg] at h
      exact r_eq_zero_of_neg_eq R h
    · have h := hInv Y₀ Y₁ X X Y₂
      rw [hF0, hF1, hFX, hF2, DR.neg_1, DR.neg_2, DR.neg_5, r_neg_neg] at h
      exact r_eq_zero_of_neg_eq R h

private theorem part3_geodesic_field (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V)
    (X nablaXX : V) (_hX : E.g X X = R.one)
    (hfix : reflect E X nablaXX = nablaXX)
    (hperp : IsPerp E X nablaXX) :
    nablaXX = E.zero := by
  have hneg := reflect_perp E X nablaXX hperp
  rw [hfix] at hneg
  exact v_eq_zero_of_neg_eq E hneg.symm

end Part2And3

section Part4

/-- General algebraic curvature tensor `R_B(u, v, w, z) = B(u, z) B(v, w) - B(u, w) B(v, z)`
associated to any symmetric odd-bilinear form `B` on `(V, g)`. -/
private def bilinCurv {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (B : V → V → K)
    (hB_symm : ∀ u v, B u v = B v u)
    (hB_neg_left : ∀ u v, B (E.neg u) v = R.neg (B u v)) :
    AlgCurvature E where
  eval := fun u v w z => R.add (R.mul (B u z) (B v w)) (R.neg (R.mul (B u w) (B v z)))
  neg_1 := fun u v w z => by
    rw [hB_neg_left u z, hB_neg_left u w, r_neg_mul, r_neg_mul, r_neg_add_distrib]
  neg_2 := fun u v w z => by
    rw [hB_neg_left v w, hB_neg_left v z, r_mul_neg, r_mul_neg, r_neg_add_distrib]
  neg_3 := fun u v w z => by
    have hnr : ∀ a b, B a (E.neg b) = R.neg (B a b) := fun a b => by
      rw [hB_symm, hB_neg_left, hB_symm]
    rw [hnr v w, hnr u w, r_mul_neg, r_neg_mul, r_neg_add_distrib]
  neg_4 := fun u v w z => by
    have hnr : ∀ a b, B a (E.neg b) = R.neg (B a b) := fun a b => by
      rw [hB_symm, hB_neg_left, hB_symm]
    rw [hnr u z, hnr v z, r_neg_mul, r_mul_neg, r_neg_add_distrib]
  skew_12 := fun u v w z => by
    rw [r_neg_add_distrib, r_neg_neg, R.add_comm,
        R.mul_comm (B v w) (B u z), R.mul_comm (B v z) (B u w)]
  skew_34 := fun u v w z => by
    rw [r_neg_add_distrib, r_neg_neg, R.add_comm]
  pair_symm := fun u v w z => by
    rw [hB_symm w v, hB_symm z u, hB_symm w u, hB_symm z v,
        R.mul_comm (B v w) (B u z), R.mul_comm (B u w) (B v z)]
  bianchi := fun u v w z => by
    have cancel3 : ∀ a b c : K,
        R.add (R.add (R.add a (R.neg b)) (R.add b (R.neg c))) (R.add c (R.neg a)) = R.zero := by
      intro a b c
      rw [R.add_assoc a (R.neg b) (R.add b (R.neg c)),
          ← R.add_assoc (R.neg b) b (R.neg c), r_neg_add, R.zero_add,
          R.add_assoc a (R.neg c) (R.add c (R.neg a)),
          ← R.add_assoc (R.neg c) c (R.neg a), r_neg_add, R.zero_add, R.add_neg]
    rw [hB_symm w u, hB_symm v u, hB_symm w v,
        R.mul_comm (B v z) (B u w), R.mul_comm (B w z) (B u v), R.mul_comm (B v w) (B u z)]
    exact cancel3 (R.mul (B u z) (B v w)) (R.mul (B u w) (B v z)) (R.mul (B u v) (B w z))

private theorem bilinCurv_inv {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (B : V → V → K) (hB_symm : ∀ u v, B u v = B v u)
    (hB_neg_left : ∀ u v, B (E.neg u) v = R.neg (B u v))
    (F : V → V) (hFB : ∀ u v, B (F u) (F v) = B u v) :
    CurvInv F (bilinCurv E B hB_symm hB_neg_left) := by
  intro u v w z
  unfold bilinCurv
  dsimp only
  rw [hFB u z, hFB v w, hFB u w, hFB v z]

private theorem vec3_e0_unit {K : Type} (R : CommRingHalf K) :
    (vec3Space R).g (vec3E0 R) (vec3E0 R) = R.one := by
  unfold vec3Space vec3E0
  dsimp only
  rw [R.one_mul, r_mul_zero, r_add_zero, r_add_zero]

private theorem reflect_vec3E0 {K : Type} (R : CommRingHalf K) (u : Vec3 K) :
    reflect (vec3Space R) (vec3E0 R) u = ⟨u.x, R.neg u.y, R.neg u.z⟩ := by
  cases u with | mk ux uy uz =>
  unfold reflect vsub vec3Space vec3E0
  dsimp only
  simp only [r_mul_one, r_mul_zero, r_add_zero, R.zero_add,
             r_right_distrib, R.one_mul, R.add_assoc, R.add_neg]

private theorem part4_non_uniqueness (K : Type) (R : CommRingHalf K) (hne : R.one ≠ R.zero) :
    ∃ (Rm0 Rm1 RmProd : AlgCurvature (vec3Space R)),
      CurvInv (reflect (vec3Space R) (vec3E0 R)) Rm0 ∧
      CurvInv (reflect (vec3Space R) (vec3E0 R)) Rm1 ∧
      CurvInv (reflect (vec3Space R) (vec3E0 R)) RmProd ∧
      Rm0.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero ∧
      Rm0.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.zero ∧
      Rm1.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.one ∧
      Rm1.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one ∧
      RmProd.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero ∧
      RmProd.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one ∧
      Rm0 ≠ Rm1 ∧ Rm0 ≠ RmProd ∧ Rm1 ≠ RmProd := by
  let E := vec3Space R
  let B0 : Vec3 K → Vec3 K → K := fun _ _ => R.zero
  let B1 : Vec3 K → Vec3 K → K := E.g
  let Bperp : Vec3 K → Vec3 K → K := fun u v => R.add (R.mul u.y v.y) (R.mul u.z v.z)
  have hB0_s : ∀ u v, B0 u v = B0 v u := fun _ _ => rfl
  have hB0_n : ∀ u v, B0 (E.neg u) v = R.neg (B0 u v) := fun _ _ => (r_neg_zero R).symm
  have hB1_s : ∀ u v, B1 u v = B1 v u := E.g_symm
  have hB1_n : ∀ u v, B1 (E.neg u) v = R.neg (B1 u v) := g_neg_left E
  have hBp_s : ∀ u v, Bperp u v = Bperp v u := fun u v => by
    show R.add (R.mul u.y v.y) (R.mul u.z v.z) = R.add (R.mul v.y u.y) (R.mul v.z u.z)
    rw [R.mul_comm u.y v.y, R.mul_comm u.z v.z]
  have hBp_n : ∀ u v, Bperp (E.neg u) v = R.neg (Bperp u v) := fun u v => by
    show R.add (R.mul (R.neg u.y) v.y) (R.mul (R.neg u.z) v.z) =
         R.neg (R.add (R.mul u.y v.y) (R.mul u.z v.z))
    rw [r_neg_mul, r_neg_mul, r_neg_add_distrib]
  let Rm0 := bilinCurv E B0 hB0_s hB0_n
  let Rm1 := bilinCurv E B1 hB1_s hB1_n
  let RmProd := bilinCurv E Bperp hBp_s hBp_n
  have hInv0 : CurvInv (reflect E (vec3E0 R)) Rm0 :=
    bilinCurv_inv E B0 hB0_s hB0_n _ (fun _ _ => rfl)
  have hInv1 : CurvInv (reflect E (vec3E0 R)) Rm1 :=
    bilinCurv_inv E B1 hB1_s hB1_n _ (reflect_orthog E (vec3E0 R) (vec3_e0_unit R))
  have hInvP : CurvInv (reflect E (vec3E0 R)) RmProd := by
    refine bilinCurv_inv E Bperp hBp_s hBp_n _ (fun u v => ?_)
    rw [reflect_vec3E0, reflect_vec3E0]
    show R.add (R.mul (R.neg u.y) (R.neg v.y)) (R.mul (R.neg u.z) (R.neg v.z)) =
         R.add (R.mul u.y v.y) (R.mul u.z v.z)
    rw [r_neg_mul_neg, r_neg_mul_neg]
  have h0_01 : Rm0.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero := by
    show R.add (R.mul R.zero R.zero) (R.neg (R.mul R.zero R.zero)) = R.zero
    rw [r_mul_zero, r_neg_zero, R.zero_add]
  have h0_12 : Rm0.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.zero := h0_01
  have h1_01 : Rm1.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.one := by
    show R.add (R.mul (E.g (vec3E0 R) (vec3E0 R)) (E.g (vec3E1 R) (vec3E1 R)))
               (R.neg (R.mul (E.g (vec3E0 R) (vec3E1 R)) (E.g (vec3E1 R) (vec3E0 R)))) = R.one
    unfold E vec3Space vec3E0 vec3E1
    simp only [R.one_mul, r_mul_zero, r_zero_mul, R.zero_add, r_add_zero, r_neg_zero]
  have h1_12 : Rm1.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one := by
    show R.add (R.mul (E.g (vec3E1 R) (vec3E1 R)) (E.g (vec3E2 R) (vec3E2 R)))
               (R.neg (R.mul (E.g (vec3E1 R) (vec3E2 R)) (E.g (vec3E2 R) (vec3E1 R)))) = R.one
    unfold E vec3Space vec3E1 vec3E2
    simp only [R.one_mul, r_mul_zero, r_zero_mul, R.zero_add, r_add_zero, r_neg_zero]
  have hP_01 : RmProd.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero := by
    show R.add (R.mul (Bperp (vec3E0 R) (vec3E0 R)) (Bperp (vec3E1 R) (vec3E1 R)))
               (R.neg (R.mul (Bperp (vec3E0 R) (vec3E1 R)) (Bperp (vec3E1 R) (vec3E0 R)))) = R.zero
    unfold Bperp vec3E0 vec3E1
    simp only [R.one_mul, r_mul_zero, r_zero_mul, R.zero_add, r_add_zero, r_neg_zero]
  have hP_12 : RmProd.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one := by
    show R.add (R.mul (Bperp (vec3E1 R) (vec3E1 R)) (Bperp (vec3E2 R) (vec3E2 R)))
               (R.neg (R.mul (Bperp (vec3E1 R) (vec3E2 R)) (Bperp (vec3E2 R) (vec3E1 R)))) = R.one
    unfold Bperp vec3E1 vec3E2
    simp only [R.one_mul, r_mul_zero, r_zero_mul, R.zero_add, r_add_zero, r_neg_zero]
  refine ⟨Rm0, Rm1, RmProd, hInv0, hInv1, hInvP, h0_01, h0_12, h1_01, h1_12, hP_01, hP_12,
          ?_, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun T => T.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R)) heq
    rw [h0_01, h1_01] at h
    exact hne h.symm
  · intro heq
    have h := congrArg (fun T => T.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R)) heq
    rw [h0_12, hP_12] at h
    exact hne h.symm
  · intro heq
    have h := congrArg (fun T => T.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R)) heq
    rw [h1_01, hP_01] at h
    exact hne h

end Part4

end OMA.S_mo_264451

theorem OMA.solution : type_of% @OMA.S_mo_264451.main :=
  ⟨OMA.S_mo_264451.part1_reflection,
   OMA.S_mo_264451.part2_curvature_laws,
   OMA.S_mo_264451.part3_geodesic_field,
   OMA.S_mo_264451.part4_non_uniqueness⟩
