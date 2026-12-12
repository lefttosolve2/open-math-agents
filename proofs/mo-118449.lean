import OMAStatements.S_mo_118449

namespace OMA.S_mo_118449

/-! ### Elementary algebraic helper lemmas (zero extra imports) -/

private theorem add_left_cancel' {R : Type} [CommRing R] {a b c : R}
    (h : c + a = c + b) : a = b :=
  calc a = 0 + a := (zero_add a).symm
    _ = (-c + c) + a := by rw [neg_add_cancel]
    _ = -c + (c + a) := add_assoc (-c) c a
    _ = -c + (c + b) := by rw [h]
    _ = (-c + c) + b := (add_assoc (-c) c b).symm
    _ = 0 + b := by rw [neg_add_cancel]
    _ = b := zero_add b

private theorem neg_eq_of_add_eq_zero' {R : Type} [CommRing R] {a b : R}
    (h : a + b = 0) : -a = b :=
  add_left_cancel' (c := a) (by rw [add_neg_cancel, h])

private theorem neg_zero' {R : Type} [CommRing R] : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero' (add_zero 0)

private theorem neg_neg' {R : Type} [CommRing R] (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero' (neg_add_cancel a)

private theorem neg_inj' {R : Type} [CommRing R] {a b : R} (h : -a = -b) : a = b := by
  rw [← neg_neg' a, h, neg_neg']

private theorem neg_mul' {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, add_neg_cancel, zero_mul]
  exact (neg_eq_of_add_eq_zero' h).symm

private theorem mul_neg' {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul', mul_comm]

private theorem mul_sub' {R : Type} [CommRing R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg', ← sub_eq_add_neg]

private theorem sub_eq_zero_iff' {R : Type} [CommRing R] (a b : R) :
    a - b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = (a - b) + b := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      _ = 0 + b := by rw [h]
      _ = b := zero_add b
  · intro h
    rw [h, sub_eq_add_neg, add_neg_cancel]

private theorem mul4_ring {R : Type} [CommRing R] (a b c d : R) :
    (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d) = a * (b * (c * d)) := mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [mul_comm b c]
    _ = a * (c * (b * d)) := by rw [mul_assoc c b d]
    _ = (a * c) * (b * d) := (mul_assoc a c (b * d)).symm

private theorem mul4_grp {G : Type} [CommGroup G] (a b c d : G) :
    (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d) = a * (b * (c * d)) := mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [mul_comm b c]
    _ = a * (c * (b * d)) := by rw [mul_assoc c b d]
    _ = (a * c) * (b * d) := (mul_assoc a c (b * d)).symm

private theorem inv_eq_of_mul_eq_one' {G : Type} [Group G] {a b : G}
    (h : a * b = 1) : a⁻¹ = b :=
  calc a⁻¹ = a⁻¹ * 1 := (mul_one a⁻¹).symm
    _ = a⁻¹ * (a * b) := by rw [h]
    _ = (a⁻¹ * a) * b := (mul_assoc a⁻¹ a b).symm
    _ = 1 * b := by rw [inv_mul_cancel]
    _ = b := one_mul b

private theorem inv_one' {G : Type} [Group G] : (1 : G)⁻¹ = 1 :=
  inv_eq_of_mul_eq_one' (one_mul 1)

private theorem inv_inv' {G : Type} [Group G] (a : G) : a⁻¹⁻¹ = a :=
  inv_eq_of_mul_eq_one' (inv_mul_cancel a)

private theorem inv_mul_inv' {G : Type} [CommGroup G] (a b : G) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ :=
  inv_eq_of_mul_eq_one' <| by
    rw [mul4_grp, mul_inv_cancel, mul_inv_cancel, one_mul]

/-! ### Part 1: Tame Symbol / Brauer Residue of Quaternion Algebras -/

private theorem npowG_one {G : Type} [Group G] : ∀ n : Nat, npowG (1 : G) n = 1
  | 0 => rfl
  | n + 1 => by dsimp only [npowG]; rw [npowG_one n, one_mul]

private theorem npowG_mul_base {G : Type} [CommGroup G] (g h : G) :
    ∀ n : Nat, npowG (g * h) n = npowG g n * npowG h n
  | 0 => (one_mul 1).symm
  | n + 1 => by
      dsimp only [npowG]
      rw [npowG_mul_base g h n, mul4_grp]

private theorem zpowG_one_base {G : Type} [Group G] : ∀ n : Int, zpowG (1 : G) n = 1
  | Int.ofNat n => npowG_one n
  | Int.negSucc n => by dsimp only [zpowG]; rw [npowG_one, inv_one']

private theorem zpowG_mul_base {G : Type} [CommGroup G] (g h : G) :
    ∀ n : Int, zpowG (g * h) n = zpowG g n * zpowG h n
  | Int.ofNat n => npowG_mul_base g h n
  | Int.negSucc n => by
      dsimp only [zpowG]
      rw [npowG_mul_base, inv_mul_inv']

private theorem zpowG_neg {G : Type} [Group G] (g : G) :
    ∀ n : Int, zpowG g (-n) = (zpowG g n)⁻¹
  | Int.ofNat 0 => inv_one'.symm
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc k => (inv_inv' (npowG g (k + 1))).symm

private theorem zpowG_add_one {G : Type} [CommGroup G] (g : G) :
    ∀ n : Int, zpowG g (n + 1) = zpowG g n * g
  | Int.ofNat _ => rfl
  | Int.negSucc 0 => by
      change (1 : G) = (1 * g)⁻¹ * g
      rw [one_mul, inv_mul_cancel]
  | Int.negSucc (k + 1) => by
      change (npowG g (k + 1))⁻¹ = (npowG g (k + 1) * g)⁻¹ * g
      rw [inv_mul_inv', mul_assoc, inv_mul_cancel, mul_one]

private theorem zpowG_sub_one {G : Type} [CommGroup G] (g : G) (n : Int) :
    zpowG g (n - 1) = zpowG g n * g⁻¹ := by
  have h : zpowG g ((n - 1) + 1) = zpowG g (n - 1) * g := zpowG_add_one g (n - 1)
  have h1 : (n - 1) + 1 = n := by omega
  rw [h1] at h
  calc zpowG g (n - 1) = (zpowG g (n - 1) * g) * g⁻¹ := by
          rw [mul_assoc, mul_inv_cancel, mul_one]
    _ = zpowG g n * g⁻¹ := by rw [← h]

private theorem zpowG_add_nat {G : Type} [CommGroup G] (g : G) (m : Int) :
    ∀ k : Nat, zpowG g (m + Int.ofNat k) = zpowG g m * npowG g k
  | 0 => by
      change zpowG g (m + 0) = zpowG g m * 1
      rw [Int.add_zero, mul_one]
  | k + 1 => by
      have h : m + Int.ofNat (k + 1) = (m + Int.ofNat k) + 1 := (Int.add_assoc m (Int.ofNat k) 1).symm
      rw [h, zpowG_add_one, zpowG_add_nat g m k, mul_assoc]
      rfl

private theorem zpowG_add_negSucc {G : Type} [CommGroup G] (g : G) (m : Int) :
    ∀ k : Nat, zpowG g (m + Int.negSucc k) = zpowG g m * (npowG g (k + 1))⁻¹
  | 0 => by
      have h : m + Int.negSucc 0 = m - 1 := by omega
      rw [h, zpowG_sub_one]
      change zpowG g m * g⁻¹ = zpowG g m * (1 * g)⁻¹
      rw [one_mul]
  | k + 1 => by
      have h : m + Int.negSucc (k + 1) = (m + Int.negSucc k) - 1 := by omega
      rw [h, zpowG_sub_one, zpowG_add_negSucc g m k, mul_assoc]
      change zpowG g m * ((npowG g (k + 1))⁻¹ * g⁻¹) = zpowG g m * (npowG g (k + 1) * g)⁻¹
      rw [inv_mul_inv']

private theorem zpowG_add {G : Type} [CommGroup G] (g : G) (m : Int) :
    ∀ n : Int, zpowG g (m + n) = zpowG g m * zpowG g n
  | Int.ofNat k => zpowG_add_nat g m k
  | Int.negSucc k => zpowG_add_negSucc g m k

private theorem zpowG_two_mul {G : Type} [CommGroup G] (g : G) (n : Int) :
    zpowG g (2 * n) = zpowG g n * zpowG g n := by
  have h : 2 * n = n + n := by omega
  rw [h, zpowG_add]

private theorem zpowG_eps_even {G : Type} [CommGroup G] {eps : G}
    (heps : eps * eps = 1) (k : Int) : zpowG eps (2 * k) = 1 := by
  rw [zpowG_two_mul, ← zpowG_mul_base, heps, zpowG_one_base]

private theorem part1 :
    ∀ (U Kstar : Type) [CommGroup U] [CommGroup Kstar]
      (ρ : U → Kstar) (eps : Kstar),
      (∀ u₁ u₂, ρ (u₁ * u₂) = ρ u₁ * ρ u₂) →
      eps * eps = 1 →
      (∀ (a₁ a₂ b : U × Int),
        tameSymbol ρ eps (a₁.1 * a₂.1, a₁.2 + a₂.2) b =
          tameSymbol ρ eps a₁ b * tameSymbol ρ eps a₂ b) ∧
      (∀ (a b₁ b₂ : U × Int),
        tameSymbol ρ eps a (b₁.1 * b₂.1, b₁.2 + b₂.2) =
          tameSymbol ρ eps a b₁ * tameSymbol ρ eps a b₂) ∧
      (∀ (a b : U × Int),
        sameModSq (tameSymbol ρ eps a b) (tameSymbol ρ eps b a)) ∧
      (∀ (u w : U), tameSymbol ρ eps (u, 0) (w, 0) = 1) ∧
      (∀ (a : U × Int), tameSymbol ρ eps a a = zpowG eps (a.2 * a.2)) ∧
      (∀ (a b c : U × Int),
        sameModSq
          (tameSymbol ρ eps (a.1 * (c.1 * c.1), a.2 + 2 * c.2) b)
          (tameSymbol ρ eps a b)) ∧
      (∀ (u : U),
        tameSymbol ρ eps (u, 0) (1, 1) = ρ u ∧
        (sameModSq (tameSymbol ρ eps (u, 0) (1, 1)) 1 ↔ ∃ r : Kstar, r * r = ρ u)) ∧
      (∀ (u : U) (m : Int),
        sameModSq (tameSymbol ρ eps (u, 0) (1, 2 * m)) 1) := by
  intro U Kstar _ _ ρ eps hρ heps
  have hbimul1 : ∀ (a₁ a₂ b : U × Int),
      tameSymbol ρ eps (a₁.1 * a₂.1, a₁.2 + a₂.2) b =
        tameSymbol ρ eps a₁ b * tameSymbol ρ eps a₂ b := by
    intro ⟨u₁, m₁⟩ ⟨u₂, m₂⟩ ⟨w, n⟩
    dsimp only [tameSymbol]
    have hmul : (m₁ + m₂) * n = m₁ * n + m₂ * n := Int.add_mul m₁ m₂ n
    have hneg : -(m₁ + m₂) = -m₁ + -m₂ := by omega
    rw [hmul, hneg, hρ, zpowG_add, zpowG_mul_base, zpowG_add]
    rw [mul4_grp (zpowG eps (m₁ * n)) (zpowG eps (m₂ * n)) (zpowG (ρ u₁) n) (zpowG (ρ u₂) n)]
    rw [mul4_grp]
  have hbimul2 : ∀ (a b₁ b₂ : U × Int),
      tameSymbol ρ eps a (b₁.1 * b₂.1, b₁.2 + b₂.2) =
        tameSymbol ρ eps a b₁ * tameSymbol ρ eps a b₂ := by
    intro ⟨u, m⟩ ⟨w₁, n₁⟩ ⟨w₂, n₂⟩
    dsimp only [tameSymbol]
    have hmul : m * (n₁ + n₂) = m * n₁ + m * n₂ := Int.mul_add m n₁ n₂
    rw [hmul, hρ, zpowG_add, zpowG_add, zpowG_mul_base]
    rw [mul4_grp (zpowG eps (m * n₁)) (zpowG eps (m * n₂)) (zpowG (ρ u) n₁) (zpowG (ρ u) n₂)]
    rw [mul4_grp]
  refine ⟨hbimul1, hbimul2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨u, m⟩ ⟨w, n⟩
    refine ⟨zpowG (ρ u) n * zpowG (ρ w) (-m), ?_⟩
    dsimp only [tameSymbol]
    have hcomm : n * m = m * n := Int.mul_comm n m
    rw [hcomm]
    have h1 : zpowG (ρ w) m * zpowG (ρ u) (-n) *
        (zpowG (ρ u) n * zpowG (ρ w) (-m)) = 1 := by
      rw [mul_comm (zpowG (ρ w) m) (zpowG (ρ u) (-n)), mul4_grp, ← zpowG_add, ← zpowG_add]
      have hz1 : -n + n = 0 := by omega
      have hz2 : m + -m = 0 := by omega
      rw [hz1, hz2]
      exact mul_one 1
    calc zpowG eps (m * n) * zpowG (ρ u) n * zpowG (ρ w) (-m)
        = zpowG eps (m * n) * 1 * (zpowG (ρ u) n * zpowG (ρ w) (-m)) := by
            rw [mul_one, mul_assoc]
      _ = zpowG eps (m * n) *
            (zpowG (ρ w) m * zpowG (ρ u) (-n) * (zpowG (ρ u) n * zpowG (ρ w) (-m))) *
            (zpowG (ρ u) n * zpowG (ρ w) (-m)) := by rw [h1]
      _ = zpowG eps (m * n) * zpowG (ρ w) m * zpowG (ρ u) (-n) *
            (zpowG (ρ u) n * zpowG (ρ w) (-m) * (zpowG (ρ u) n * zpowG (ρ w) (-m))) := by
            simp only [mul_assoc]
  · intro u w
    dsimp only [tameSymbol]
    change (1 : Kstar) * 1 * 1 = 1
    rw [one_mul, one_mul]
  · intro ⟨u, m⟩
    dsimp only [tameSymbol]
    rw [mul_assoc, ← zpowG_add]
    have hz : m + -m = 0 := by omega
    rw [hz]
    exact mul_one _
  · intro a b ⟨c, k⟩
    rw [hbimul1 a (c * c, 2 * k) b]
    refine ⟨zpowG (ρ c) b.2 * zpowG (ρ b.1) (-k), ?_⟩
    congr 1
    dsimp only [tameSymbol]
    have he1 : 2 * k * b.2 = 2 * (k * b.2) := Int.mul_assoc 2 k b.2
    have he2 : -(2 * k) = 2 * (-k) := by omega
    rw [he1, zpowG_eps_even heps, one_mul, hρ, zpowG_mul_base, he2, zpowG_two_mul, mul4_grp]
  · intro u
    have hval : tameSymbol ρ eps (u, 0) (1, 1) = ρ u := by
      dsimp only [tameSymbol]
      change (1 : Kstar) * (1 * ρ u) * 1 = ρ u
      rw [one_mul, one_mul, mul_one]
    refine ⟨hval, ?_⟩
    rw [hval]
    constructor
    · rintro ⟨r, hr⟩
      rw [one_mul] at hr
      exact ⟨r, hr.symm⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, by rw [one_mul, hr]⟩
  · intro u m
    refine ⟨zpowG (ρ u) m, ?_⟩
    dsimp only [tameSymbol]
    have h0 : (0 : Int) * (2 * m) = 0 := Int.zero_mul (2 * m)
    rw [h0, zpowG_two_mul]
    change (1 : Kstar) * (zpowG (ρ u) m * zpowG (ρ u) m) * 1 =
      1 * (zpowG (ρ u) m * zpowG (ρ u) m)
    rw [mul_one]

/-! ### Part 2: Split Singular Conic ↔ Square in Residue Field -/

private theorem mul_ne_zero_field {κ : Type} [Field κ] {a b : κ}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have hb0 : b = 0 :=
    calc b = 1 * b := (one_mul b).symm
      _ = (a⁻¹ * a) * b := by rw [mul_comm a⁻¹ a, Field.mul_inv_cancel a ha]
      _ = a⁻¹ * (a * b) := mul_assoc a⁻¹ a b
      _ = a⁻¹ * 0 := by rw [hab]
      _ = 0 := mul_zero a⁻¹
  exact hb hb0

private theorem two_mul_ring {R : Type} [CommRing R] (x : R) : (2 : R) * x = x + x := by
  have h2 : (2 : R) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, right_distrib, one_mul]

private theorem part2_split {κ : Type} [Field κ] (h2 : (2 : κ) ≠ 0)
    (α : κ) (hα : α ≠ 0) :
    isSplitSingularConic α ↔ ∃ r : κ, r * r = α := by
  constructor
  · rintro ⟨a₁, b₁, a₂, b₂, _, hfac⟩
    have h10 : a₁ * a₂ = 1 := by
      have h := hfac 1 0
      simp only [mul_one, mul_zero, add_zero, sub_eq_add_neg, neg_zero'] at h
      exact h
    have h01 : b₁ * b₂ = -α := by
      have h := hfac 0 1
      simp only [mul_zero, mul_one, zero_add, sub_eq_add_neg] at h
      exact h
    have h11 : a₁ * b₂ + b₁ * a₂ = 0 := by
      have h := hfac 1 1
      simp only [mul_one, sub_eq_add_neg] at h
      have hexp : (a₁ + b₁) * (a₂ + b₂) = (1 + -α) + (a₁ * b₂ + b₁ * a₂) := by
        rw [right_distrib, left_distrib, left_distrib, h10, h01]
        calc (1 + a₁ * b₂) + (b₁ * a₂ + -α)
            = 1 + (a₁ * b₂ + (b₁ * a₂ + -α)) := add_assoc _ _ _
          _ = 1 + ((a₁ * b₂ + b₁ * a₂) + -α) := by rw [add_assoc]
          _ = 1 + (-α + (a₁ * b₂ + b₁ * a₂)) := by rw [add_comm (a₁ * b₂ + b₁ * a₂) (-α)]
          _ = (1 + -α) + (a₁ * b₂ + b₁ * a₂) := (add_assoc _ _ _).symm
      rw [hexp] at h
      exact add_left_cancel' (c := 1 + -α) (by rw [h, add_zero])
    have hb2 : b₂ = -(b₁ * (a₂ * a₂)) := by
      have hm : a₂ * (a₁ * b₂ + b₁ * a₂) = 0 := by rw [h11, mul_zero]
      rw [left_distrib, ← mul_assoc a₂ a₁ b₂, mul_comm a₂ a₁, h10, one_mul,
          mul_comm a₂ (b₁ * a₂), mul_assoc b₁ a₂ a₂] at hm
      exact (neg_eq_of_add_eq_zero' (by rw [add_comm, hm])).symm
    refine ⟨b₁ * a₂, ?_⟩
    apply neg_inj'
    calc -((b₁ * a₂) * (b₁ * a₂)) = -(b₁ * (b₁ * (a₂ * a₂))) := by
            rw [mul4_ring, mul_assoc]
      _ = b₁ * -(b₁ * (a₂ * a₂)) := (mul_neg' _ _).symm
      _ = b₁ * b₂ := by rw [← hb2]
      _ = -α := h01
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hr
      exact hα hr.symm
    refine ⟨1, r, 1, -r, ?_, ?_⟩
    · intro hdet
      have h2r : -(2 * r) = 0 := by
        calc -(2 * r) = -(r + r) := by rw [two_mul_ring]
          _ = 1 * (-r) - 1 * r := by
                rw [one_mul, one_mul, sub_eq_add_neg]
                apply neg_eq_of_add_eq_zero'
                calc (r + r) + (-r + -r)
                    = ((r + r) + -r) + -r := (add_assoc _ _ _).symm
                  _ = (r + (r + -r)) + -r := by rw [add_assoc r r (-r)]
                  _ = (r + 0) + -r := by rw [add_neg_cancel]
                  _ = r + -r := by rw [add_zero]
                  _ = 0 := add_neg_cancel r
          _ = 0 := hdet
      have h2r0 : 2 * r = 0 := neg_inj' (by rw [h2r, neg_zero'])
      exact mul_ne_zero_field h2 hr0 h2r0
    · intro x y
      rw [one_mul, right_distrib, left_distrib, left_distrib,
          neg_mul', mul_neg', mul_neg', mul_comm (r * y) x,
          mul4_ring r y r y, hr]
      calc (x * x + -(x * (r * y))) + (x * (r * y) + -(α * (y * y)))
          = x * x + (-(x * (r * y)) + (x * (r * y) + -(α * (y * y)))) := add_assoc _ _ _
        _ = x * x + ((-(x * (r * y)) + x * (r * y)) + -(α * (y * y))) := by rw [add_assoc]
        _ = x * x + (0 + -(α * (y * y))) := by rw [neg_add_cancel]
        _ = x * x + -(α * (y * y)) := by rw [zero_add]
        _ = x * x - α * (y * y) := (sub_eq_add_neg _ _).symm

private theorem even_of_sq_even (x : Int) (h : (x * x) % 2 = 0) : x % 2 = 0 := by
  have hmul : (x * x) % 2 = ((x % 2) * (x % 2)) % 2 := Int.mul_emod x x 2
  have hsplit : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hsplit with h0 | h1
  · exact h0
  · rw [h1] at hmul
    omega

private theorem two_mul_sq_int (k : Int) : (2 * k) * (2 * k) = 4 * (k * k) :=
  calc (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Int.mul_assoc 2 k (2 * k)
    _ = 2 * ((k * 2) * k) := by rw [Int.mul_assoc k 2 k]
    _ = 2 * ((2 * k) * k) := by rw [Int.mul_comm k 2]
    _ = 2 * (2 * (k * k)) := by rw [Int.mul_assoc 2 k k]
    _ = (2 * 2) * (k * k) := (Int.mul_assoc 2 2 (k * k)).symm
    _ = 4 * (k * k) := rfl

private theorem two_mul_sq_ne_sq_aux :
    ∀ (n : Nat) (p q : Int), q.natAbs = n → q ≠ 0 → 2 * (q * q) ≠ p * p := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih p q hqn hq hEq
  have hp_even : p % 2 = 0 := even_of_sq_even p (by omega)
  let p' : Int := p / 2
  have hp_eq : p = 2 * p' := by omega
  have hq2 : q * q = 2 * (p' * p') := by
    have h1 : p * p = 4 * (p' * p') := by rw [hp_eq, two_mul_sq_int]
    omega
  have hq_even : q % 2 = 0 := even_of_sq_even q (by omega)
  let q' : Int := q / 2
  have hq_eq : q = 2 * q' := by omega
  have hq'_ne : q' ≠ 0 := by omega
  have hstep : 2 * (q' * q') = p' * p' := by
    have h1 : q * q = 4 * (q' * q') := by rw [hq_eq, two_mul_sq_int]
    omega
  have hlt : q'.natAbs < n := by omega
  exact ih q'.natAbs hlt p' q' rfl hq'_ne hstep

/-! ### Part 3: Codimension-1 Contraction & Even-Valuation Smoothing -/

private theorem part3 :
    ∀ (R : Type) [CommRing R] (ϖ r : R),
      (∀ u y z : R,
        (ϖ * u + r * y) * (ϖ * u + r * y) - (r * r) * (y * y) - ϖ * (z * z) =
          ϖ * (u * (ϖ * u + 2 * r * y) - z * z)) ∧
      ((∀ a : R, ϖ * a = 0 → a = 0) →
        ∀ u y z : R,
          (ϖ * u + r * y) * (ϖ * u + r * y) - (r * r) * (y * y) = ϖ * (z * z) ↔
            u * (ϖ * u + 2 * r * y) = z * z) ∧
      mat3Det (0 : R) r 0 r 0 0 0 0 (-1) = r * r ∧
      (∀ (α : R) (m : Nat) (x y z : R),
        let p := npowR ϖ m
        (x * x - α * (y * y) = (p * p) * (z * z) ↔
          x * x - α * (y * y) = (p * z) * (p * z)) ∧
        mat3Det (1 : R) 0 0 0 (-α) 0 0 0 (-1) = α) := by
  intro R _ ϖ r
  have hid : ∀ u y z : R,
      (ϖ * u + r * y) * (ϖ * u + r * y) - (r * r) * (y * y) - ϖ * (z * z) =
        ϖ * (u * (ϖ * u + 2 * r * y) - z * z) := by
    intro u y z
    have hsq : (ϖ * u + r * y) * (ϖ * u + r * y) - (r * r) * (y * y) =
        ϖ * (u * (ϖ * u + 2 * r * y)) := by
      have h1 : (ϖ * u + r * y) * (ϖ * u + r * y) =
          ((ϖ * u) * (ϖ * u) + (ϖ * u * (r * y) + ϖ * u * (r * y))) + (r * r) * (y * y) := by
        rw [right_distrib, left_distrib, left_distrib, mul4_ring r y r y,
            mul_comm (r * y) (ϖ * u)]
        simp only [add_assoc]
      have h2 : ϖ * u * (r * y) + ϖ * u * (r * y) = ϖ * (u * (2 * r * y)) := by
        rw [← two_mul_ring, ← mul_assoc 2 (ϖ * u) (r * y),
            mul_comm 2 (ϖ * u), mul_assoc (ϖ * u) 2 (r * y),
            mul_assoc ϖ u (2 * (r * y)), ← mul_assoc 2 r y]
      have h3 : (ϖ * u) * (ϖ * u) = ϖ * (u * (ϖ * u)) := mul_assoc ϖ u (ϖ * u)
      rw [h1, h2, h3, ← left_distrib, ← left_distrib, sub_eq_add_neg, add_assoc,
          add_neg_cancel, add_zero]
    rw [hsq, ← mul_sub']
  refine ⟨hid, ?_, ?_, ?_⟩
  · intro hreg u y z
    rw [← sub_eq_zero_iff', hid u y z, ← sub_eq_zero_iff' (u * (ϖ * u + 2 * r * y)) (z * z)]
    exact ⟨hreg _, fun h => by rw [h, mul_zero]⟩
  · dsimp only [mat3Det]
    simp only [mul_zero, sub_eq_add_neg, zero_add, add_zero,
               neg_zero', mul_neg', neg_neg', mul_one]
  · intro α m x y z
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [mul4_ring (npowR ϖ m) z (npowR ϖ m) z]
    · dsimp only [mat3Det]
      simp only [mul_zero, one_mul, mul_one, sub_eq_add_neg,
                 add_zero, neg_zero', mul_neg', neg_neg']

/-! ### Part 4: Higher-Dimensional Global Monodromy Obstruction -/

private theorem iter_inv {E : Type} {γ : E → E} {S : E → Prop}
    (hγ : ∀ x, S (γ x) ↔ S x) : ∀ (k : Nat) (x : E), S (iter γ k x) ↔ S x
  | 0, _ => Iff.rfl
  | k + 1, x => (hγ (iter γ k x)).trans (iter_inv hγ k x)

private theorem part4_gen :
    ∀ (E : Type) (τ γ : E → E),
      (∀ e, τ (τ e) = e) →
      (∀ e, τ e ≠ e) →
      (∃ (e : E) (k : Nat), iter γ k e = τ e) →
      ¬ ∃ (S : E → Prop), (∀ x, S x ↔ ¬ S (τ x)) ∧ (∀ x, S (γ x) ↔ S x) := by
  intro E τ γ _ _ ⟨e, k, hke⟩ ⟨S, hτ, hγ⟩
  have heq : S (τ e) ↔ S e := by
    rw [← hke]
    exact iter_inv hγ k e
  have hneq : S e ↔ ¬ S (τ e) := hτ e
  have hcontra : S e ↔ ¬ S e := hneq.trans (not_congr heq)
  have hns : ¬ S e := fun hs => hcontra.1 hs hs
  exact hns (hcontra.2 hns)

end OMA.S_mo_118449

theorem OMA.solution : type_of% @OMA.S_mo_118449.main := by
  refine ⟨OMA.S_mo_118449.part1, ?_, ?_, OMA.S_mo_118449.part3, ?_⟩
  · intro κ _ h2 α hα
    exact OMA.S_mo_118449.part2_split h2 α hα
  · intro p q hq
    exact OMA.S_mo_118449.two_mul_sq_ne_sq_aux q.natAbs p q rfl hq
  · refine ⟨OMA.S_mo_118449.part4_gen, ?_, ?_⟩
    · exact OMA.S_mo_118449.part4_gen Bool Bool.not Bool.not
        (fun b => by cases b <;> rfl)
        (fun b => by cases b <;> decide)
        ⟨false, 1, rfl⟩
    · exact ⟨fun b => b = true, fun b => by cases b <;> simp, fun _ => Iff.rfl⟩
