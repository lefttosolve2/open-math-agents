import OMAStatements.S_mo_267415

namespace OMA.S_mo_267415

section Proofs

variable {R : Type*} [CommRing R] {x₁ x₂ x₃ : R}

private lemma quad_mul_mk {S : Type*} [CommRing S] {x : S} (a1 a2 b1 b2 : S) :
    (⟨a1, a2⟩ : QuadExt S x) * ⟨b1, b2⟩ = ⟨a1 * b1 + x * a2 * b2, a1 * b2 + a2 * b1⟩ := rfl

private lemma quad_add_mk {S : Type*} [CommRing S] {x : S} (a1 a2 b1 b2 : S) :
    (⟨a1, a2⟩ : QuadExt S x) + ⟨b1, b2⟩ = ⟨a1 + b1, a2 + b2⟩ := rfl

private lemma quad_neg_mk {S : Type*} [CommRing S] {x : S} (a1 a2 : S) :
    -(⟨a1, a2⟩ : QuadExt S x) = ⟨-a1, -a2⟩ := rfl

private lemma bid_mul_mk (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    (⟨a0, a1, a2, a3⟩ : BidoubleCover R x₁ x₂ x₃) * ⟨b0, b1, b2, b3⟩ =
    ⟨a0 * b0 + x₂ * x₃ * a1 * b1 + x₃ * x₁ * a2 * b2 + x₁ * x₂ * a3 * b3,
     a0 * b1 + a1 * b0 + x₁ * (a2 * b3 + a3 * b2),
     a0 * b2 + a2 * b0 + x₂ * (a3 * b1 + a1 * b3),
     a0 * b3 + a3 * b0 + x₃ * (a1 * b2 + a2 * b1)⟩ := rfl

private lemma bid_add_mk (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    (⟨a0, a1, a2, a3⟩ : BidoubleCover R x₁ x₂ x₃) + ⟨b0, b1, b2, b3⟩ =
    ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3⟩ := rfl

private lemma bid_smul_mk (r a0 a1 a2 a3 : R) :
    r • (⟨a0, a1, a2, a3⟩ : BidoubleCover R x₁ x₂ x₃) =
    ⟨r * a0, r * a1, r * a2, r * a3⟩ := rfl

private lemma odd_add_mk (u0 u1 u2 u3 v0 v1 v2 v3 : R) :
    (⟨u0, u1, u2, u3⟩ : OddPart R x₁ x₂ x₃) + ⟨v0, v1, v2, v3⟩ =
    ⟨u0 + v0, u1 + v1, u2 + v2, u3 + v3⟩ := rfl

private lemma odd_neg_mk (u0 u1 u2 u3 : R) :
    -(⟨u0, u1, u2, u3⟩ : OddPart R x₁ x₂ x₃) = ⟨-u0, -u1, -u2, -u3⟩ := rfl

private lemma odd_smul_mk (a0 a1 a2 a3 u0 u1 u2 u3 : R) :
    (⟨a0, a1, a2, a3⟩ : BidoubleCover R x₁ x₂ x₃) • (⟨u0, u1, u2, u3⟩ : OddPart R x₁ x₂ x₃) =
    ⟨a0 * u0 + a1 * u1 + a2 * u2 + a3 * u3,
     a0 * u1 + x₂ * x₃ * a1 * u0 + x₃ * a2 * u3 + x₂ * a3 * u2,
     a0 * u2 + x₃ * x₁ * a2 * u0 + x₁ * a3 * u1 + x₃ * a1 * u3,
     a0 * u3 + x₁ * x₂ * a3 * u0 + x₂ * a1 * u2 + x₁ * a2 * u1⟩ := rfl

private lemma cube_smul_mk (r c0 c1 c2 c3 c23 c31 c12 c123 : R) :
    r • (mkCube c0 c1 c2 c3 c23 c31 c12 c123 : CubeCover R x₁ x₂ x₃) =
    mkCube (r * c0) (r * c1) (r * c2) (r * c3) (r * c23) (r * c31) (r * c12) (r * c123) := rfl

private lemma algebraMap_cube (r : R) :
    algebraMap R (CubeCover R x₁ x₂ x₃) r = mkCube r 0 0 0 0 0 0 0 := rfl

private lemma algebraMap_bid (r : R) :
    algebraMap R (BidoubleCover R x₁ x₂ x₃) r = ⟨r, 0, 0, 0⟩ := rfl

private lemma bid_one_eq : (1 : BidoubleCover R x₁ x₂ x₃) = ⟨1, 0, 0, 0⟩ := rfl

private lemma quadExt_mk_eq {S : Type*} {x : S} {a1 a2 b1 b2 : S}
    (h1 : a1 = b1) (h2 : a2 = b2) :
    (⟨a1, a2⟩ : QuadExt S x) = ⟨b1, b2⟩ :=
  congrArg₂ QuadExt.mk h1 h2

private lemma cube_eq_iff (a b : CubeCover R x₁ x₂ x₃)
    (h0 : a.re.re.re = b.re.re.re) (h1 : a.re.re.im = b.re.re.im)
    (h2 : a.re.im.re = b.re.im.re) (h12 : a.re.im.im = b.re.im.im)
    (h3 : a.im.re.re = b.im.re.re) (h31 : a.im.re.im = b.im.re.im)
    (h23 : a.im.im.re = b.im.im.re) (h123 : a.im.im.im = b.im.im.im) :
    a = b := by
  rcases a with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
  rcases b with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
  exact quadExt_mk_eq (quadExt_mk_eq (quadExt_mk_eq h0 h1) (quadExt_mk_eq h2 h12))
    (quadExt_mk_eq (quadExt_mk_eq h3 h31) (quadExt_mk_eq h23 h123))

private lemma σ₁_map_mul (a b : CubeCover R x₁ x₂ x₃) : σ₁ (a * b) = σ₁ a * σ₁ b := by
  rcases a with ⟨⟨⟨a0, a1⟩, ⟨a2, a12⟩⟩, ⟨⟨a3, a31⟩, ⟨a23, a123⟩⟩⟩
  rcases b with ⟨⟨⟨b0, b1⟩, ⟨b2, b12⟩⟩, ⟨⟨b3, b31⟩, ⟨b23, b123⟩⟩⟩
  simp only [σ₁, mkCube, quad_mul_mk, quad_add_mk]
  apply cube_eq_iff <;> ring

private lemma σ₂_map_mul (a b : CubeCover R x₁ x₂ x₃) : σ₂ (a * b) = σ₂ a * σ₂ b := by
  rcases a with ⟨⟨⟨a0, a1⟩, ⟨a2, a12⟩⟩, ⟨⟨a3, a31⟩, ⟨a23, a123⟩⟩⟩
  rcases b with ⟨⟨⟨b0, b1⟩, ⟨b2, b12⟩⟩, ⟨⟨b3, b31⟩, ⟨b23, b123⟩⟩⟩
  simp only [σ₂, mkCube, quad_mul_mk, quad_add_mk]
  apply cube_eq_iff <;> ring

private lemma σ₃_map_mul (a b : CubeCover R x₁ x₂ x₃) : σ₃ (a * b) = σ₃ a * σ₃ b := by
  rcases a with ⟨⟨⟨a0, a1⟩, ⟨a2, a12⟩⟩, ⟨⟨a3, a31⟩, ⟨a23, a123⟩⟩⟩
  rcases b with ⟨⟨⟨b0, b1⟩, ⟨b2, b12⟩⟩, ⟨⟨b3, b31⟩, ⟨b23, b123⟩⟩⟩
  simp only [σ₃, mkCube, quad_mul_mk, quad_add_mk]
  apply cube_eq_iff <;> ring

private def algEquivσ₁ : CubeCover R x₁ x₂ x₃ ≃ₐ[R] CubeCover R x₁ x₂ x₃ where
  toFun := σ₁
  invFun := σ₁
  left_inv z := by
    rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    apply cube_eq_iff <;> dsimp only [σ₁, mkCube] <;> ring
  right_inv z := by
    rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    apply cube_eq_iff <;> dsimp only [σ₁, mkCube] <;> ring
  map_mul' := σ₁_map_mul
  map_add' a b := by
    rcases a with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    rcases b with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    simp only [σ₁, mkCube, quad_add_mk]
    apply cube_eq_iff <;> ring
  commutes' r := by
    rw [algebraMap_cube]
    apply cube_eq_iff <;> dsimp only [σ₁, mkCube] <;> ring

private def algEquivσ₂ : CubeCover R x₁ x₂ x₃ ≃ₐ[R] CubeCover R x₁ x₂ x₃ where
  toFun := σ₂
  invFun := σ₂
  left_inv z := by
    rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    apply cube_eq_iff <;> dsimp only [σ₂, mkCube] <;> ring
  right_inv z := by
    rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    apply cube_eq_iff <;> dsimp only [σ₂, mkCube] <;> ring
  map_mul' := σ₂_map_mul
  map_add' a b := by
    rcases a with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    rcases b with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    simp only [σ₂, mkCube, quad_add_mk]
    apply cube_eq_iff <;> ring
  commutes' r := by
    rw [algebraMap_cube]
    apply cube_eq_iff <;> dsimp only [σ₂, mkCube] <;> ring

private def algEquivσ₃ : CubeCover R x₁ x₂ x₃ ≃ₐ[R] CubeCover R x₁ x₂ x₃ where
  toFun := σ₃
  invFun := σ₃
  left_inv z := by
    rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    apply cube_eq_iff <;> dsimp only [σ₃, mkCube] <;> ring
  right_inv z := by
    rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    apply cube_eq_iff <;> dsimp only [σ₃, mkCube] <;> ring
  map_mul' := σ₃_map_mul
  map_add' a b := by
    rcases a with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    rcases b with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    simp only [σ₃, mkCube, quad_add_mk]
    apply cube_eq_iff <;> ring
  commutes' r := by
    rw [algebraMap_cube]
    apply cube_eq_iff <;> dsimp only [σ₃, mkCube] <;> ring

private lemma eq_zero_of_neg_eq_self (h2 : IsUnit (2 : R)) {r : R} (h : -r = r) : r = 0 := by
  obtain ⟨u, hu⟩ := h2
  have h2r : (2 : R) * r = 0 := by
    calc
      (2 : R) * r = r + r := two_mul r
      _ = -r + r := by rw [h]
      _ = 0 := neg_add_cancel r
  calc
    r = 1 * r := (one_mul r).symm
    _ = ((u⁻¹ : Rˣ) : R) * (u : R) * r := by rw [Units.inv_mul]
    _ = ((u⁻¹ : Rˣ) : R) * ((2 : R) * r) := by rw [hu, mul_assoc]
    _ = 0 := by rw [h2r, mul_zero]

private lemma coeff123_odd_mul_toCube (u : OddPart R x₁ x₂ x₃) (a : BidoubleCover R x₁ x₂ x₃) :
    coeff123 (oddToCube u * toCube a) =
    u.u0 * a.a0 + u.u1 * a.a1 + u.u2 * a.a2 + u.u3 * a.a3 := by
  cases u; cases a
  simp only [coeff123, oddToCube, toCube, mkCube, quad_mul_mk, quad_add_mk]
  ring

private def dualFun (u : OddPart R x₁ x₂ x₃) : DualModule R x₁ x₂ x₃ where
  toFun a := coeff123 (oddToCube u * toCube a)
  map_add' a b := by
    rw [coeff123_odd_mul_toCube, coeff123_odd_mul_toCube, coeff123_odd_mul_toCube]
    cases u; cases a; cases b
    simp only [bid_add_mk]
    ring
  map_smul' r a := by
    rw [coeff123_odd_mul_toCube, coeff123_odd_mul_toCube]
    cases u; cases a
    simp only [bid_smul_mk, RingHom.id_apply, smul_eq_mul]
    ring

private def dualEquiv : OddPart R x₁ x₂ x₃ ≃ₗ[BidoubleCover R x₁ x₂ x₃] DualModule R x₁ x₂ x₃ where
  toFun := dualFun
  map_add' u v := by
    apply LinearMap.ext; intro a
    change coeff123 (oddToCube (u + v) * toCube a) =
      coeff123 (oddToCube u * toCube a) + coeff123 (oddToCube v * toCube a)
    rw [coeff123_odd_mul_toCube, coeff123_odd_mul_toCube, coeff123_odd_mul_toCube]
    cases u; cases v; cases a
    simp only [odd_add_mk]
    ring
  map_smul' a u := by
    apply LinearMap.ext; intro b
    change coeff123 (oddToCube (a • u) * toCube b) = coeff123 (oddToCube u * toCube (a * b))
    rw [coeff123_odd_mul_toCube, coeff123_odd_mul_toCube]
    cases a; cases u; cases b
    simp only [odd_smul_mk, bid_mul_mk]
    ring
  invFun φ := ⟨φ 1, φ (w₁ R x₁ x₂ x₃), φ (w₂ R x₁ x₂ x₃), φ (w₃ R x₁ x₂ x₃)⟩
  left_inv u := by
    cases u
    dsimp only [dualFun]
    simp only [coeff123_odd_mul_toCube, bid_one_eq, w₁, w₂, w₃]
    congr 1 <;> ring
  right_inv φ := by
    apply LinearMap.ext; intro a
    rcases a with ⟨a0, a1, a2, a3⟩
    have ha : (⟨a0, a1, a2, a3⟩ : BidoubleCover R x₁ x₂ x₃) =
        a0 • (1 : BidoubleCover R x₁ x₂ x₃) +
        a1 • w₁ R x₁ x₂ x₃ + a2 • w₂ R x₁ x₂ x₃ + a3 • w₃ R x₁ x₂ x₃ := by
      simp only [bid_one_eq, w₁, w₂, w₃, bid_smul_mk, bid_add_mk]
      congr 1 <;> ring
    change coeff123 (oddToCube ⟨φ 1, φ (w₁ R x₁ x₂ x₃), φ (w₂ R x₁ x₂ x₃), φ (w₃ R x₁ x₂ x₃)⟩ *
      toCube ⟨a0, a1, a2, a3⟩) = φ ⟨a0, a1, a2, a3⟩
    rw [coeff123_odd_mul_toCube]
    conv_rhs => rw [ha]
    let f : BidoubleCover R x₁ x₂ x₃ →ₗ[R] R := φ
    have hmap : f (a0 • (1 : BidoubleCover R x₁ x₂ x₃) +
          a1 • w₁ R x₁ x₂ x₃ + a2 • w₂ R x₁ x₂ x₃ + a3 • w₃ R x₁ x₂ x₃) =
        a0 * f 1 + a1 * f (w₁ R x₁ x₂ x₃) + a2 * f (w₂ R x₁ x₂ x₃) + a3 * f (w₃ R x₁ x₂ x₃) := by
      simp only [LinearMap.map_add, LinearMap.map_smul, smul_eq_mul]
    change f 1 * a0 + f (w₁ R x₁ x₂ x₃) * a1 + f (w₂ R x₁ x₂ x₃) * a2 + f (w₃ R x₁ x₂ x₃) * a3 = f _
    rw [hmap]
    ring

private theorem main_proof :
    ∀ (R : Type*) [CommRing R] (x₁ x₂ x₃ : R),
      (y₁ R x₁ x₂ x₃ * y₁ R x₁ x₂ x₃ = algebraMap R _ x₁ ∧
       y₂ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ = algebraMap R _ x₂ ∧
       y₃ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃ = algebraMap R _ x₃ ∧
       (∃ e₁ e₂ e₃ : CubeCover R x₁ x₂ x₃ ≃ₐ[R] CubeCover R x₁ x₂ x₃,
         (∀ z, e₁ z = σ₁ z) ∧ (∀ z, e₂ z = σ₂ z) ∧ (∀ z, e₃ z = σ₃ z) ∧
         e₁ (y₁ R x₁ x₂ x₃) = -y₁ R x₁ x₂ x₃ ∧
         e₁ (y₂ R x₁ x₂ x₃) = y₂ R x₁ x₂ x₃ ∧
         e₁ (y₃ R x₁ x₂ x₃) = y₃ R x₁ x₂ x₃ ∧
         e₂ (y₁ R x₁ x₂ x₃) = y₁ R x₁ x₂ x₃ ∧
         e₂ (y₂ R x₁ x₂ x₃) = -y₂ R x₁ x₂ x₃ ∧
         e₂ (y₃ R x₁ x₂ x₃) = y₃ R x₁ x₂ x₃ ∧
         e₃ (y₁ R x₁ x₂ x₃) = y₁ R x₁ x₂ x₃ ∧
         e₃ (y₂ R x₁ x₂ x₃) = y₂ R x₁ x₂ x₃ ∧
         e₃ (y₃ R x₁ x₂ x₃) = -y₃ R x₁ x₂ x₃)) ∧
      (Function.Injective (toCube (R := R) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)) ∧
       (∀ a b : BidoubleCover R x₁ x₂ x₃, toCube (a * b) = toCube a * toCube b) ∧
       toCube (w₁ R x₁ x₂ x₃) = y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃ ∧
       toCube (w₂ R x₁ x₂ x₃) = y₃ R x₁ x₂ x₃ * y₁ R x₁ x₂ x₃ ∧
       toCube (w₃ R x₁ x₂ x₃) = y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ ∧
       w₁ R x₁ x₂ x₃ * w₁ R x₁ x₂ x₃ = algebraMap R _ (x₂ * x₃) ∧
       w₂ R x₁ x₂ x₃ * w₂ R x₁ x₂ x₃ = algebraMap R _ (x₃ * x₁) ∧
       w₃ R x₁ x₂ x₃ * w₃ R x₁ x₂ x₃ = algebraMap R _ (x₁ * x₂) ∧
       w₁ R x₁ x₂ x₃ * w₂ R x₁ x₂ x₃ = x₃ • w₃ R x₁ x₂ x₃ ∧
       w₂ R x₁ x₂ x₃ * w₃ R x₁ x₂ x₃ = x₁ • w₁ R x₁ x₂ x₃ ∧
       w₃ R x₁ x₂ x₃ * w₁ R x₁ x₂ x₃ = x₂ • w₂ R x₁ x₂ x₃ ∧
       (∀ a : BidoubleCover R x₁ x₂ x₃, ∀ u : OddPart R x₁ x₂ x₃,
         oddToCube (a • u) = toCube a * oddToCube u) ∧
       (IsUnit (2 : R) →
         (∀ z : CubeCover R x₁ x₂ x₃, τ z = z ↔ ∃ a, toCube a = z) ∧
         (∀ z : CubeCover R x₁ x₂ x₃, τ z = -z ↔ ∃ u, oddToCube u = z))) ∧
      (∃ Φ : OddPart R x₁ x₂ x₃ ≃ₗ[BidoubleCover R x₁ x₂ x₃] DualModule R x₁ x₂ x₃,
        (∀ u a, Φ u a = coeff123 (oddToCube u * toCube a)) ∧
        (Φ ⟨1, 0, 0, 0⟩ 1 = 1 ∧ Φ ⟨1, 0, 0, 0⟩ (w₁ R x₁ x₂ x₃) = 0 ∧
         Φ ⟨1, 0, 0, 0⟩ (w₂ R x₁ x₂ x₃) = 0 ∧ Φ ⟨1, 0, 0, 0⟩ (w₃ R x₁ x₂ x₃) = 0) ∧
        (Φ ⟨0, 1, 0, 0⟩ 1 = 0 ∧ Φ ⟨0, 1, 0, 0⟩ (w₁ R x₁ x₂ x₃) = 1 ∧
         Φ ⟨0, 1, 0, 0⟩ (w₂ R x₁ x₂ x₃) = 0 ∧ Φ ⟨0, 1, 0, 0⟩ (w₃ R x₁ x₂ x₃) = 0) ∧
        (Φ ⟨0, 0, 1, 0⟩ 1 = 0 ∧ Φ ⟨0, 0, 1, 0⟩ (w₁ R x₁ x₂ x₃) = 0 ∧
         Φ ⟨0, 0, 1, 0⟩ (w₂ R x₁ x₂ x₃) = 1 ∧ Φ ⟨0, 0, 1, 0⟩ (w₃ R x₁ x₂ x₃) = 0) ∧
        (Φ ⟨0, 0, 0, 1⟩ 1 = 0 ∧ Φ ⟨0, 0, 0, 1⟩ (w₁ R x₁ x₂ x₃) = 0 ∧
         Φ ⟨0, 0, 0, 1⟩ (w₂ R x₁ x₂ x₃) = 0 ∧ Φ ⟨0, 0, 0, 1⟩ (w₃ R x₁ x₂ x₃) = 1) ∧
        (∀ u a, Φ (-oddσ₁ u) a = Φ u (barσ₁ a)) ∧
        (∀ u a, Φ (-oddσ₂ u) a = Φ u (barσ₂ a)) ∧
        (∀ u a, Φ (-oddσ₃ u) a = Φ u (barσ₃ a)) ∧
        (-oddσ₁ (⟨1, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨1, 0, 0, 0⟩ ∧
         -oddσ₂ (⟨1, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨1, 0, 0, 0⟩ ∧
         -oddσ₃ (⟨1, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨1, 0, 0, 0⟩) ∧
        (-oddσ₁ (⟨0, 1, 0, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨0, 1, 0, 0⟩ ∧
         -oddσ₂ (⟨0, 1, 0, 0⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 1, 0, 0⟩ ∧
         -oddσ₃ (⟨0, 1, 0, 0⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 1, 0, 0⟩) ∧
        (-oddσ₁ (⟨0, 0, 1, 0⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 0, 1, 0⟩ ∧
         -oddσ₂ (⟨0, 0, 1, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨0, 0, 1, 0⟩ ∧
         -oddσ₃ (⟨0, 0, 1, 0⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 0, 1, 0⟩) ∧
        (-oddσ₁ (⟨0, 0, 0, 1⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 0, 0, 1⟩ ∧
         -oddσ₂ (⟨0, 0, 0, 1⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 0, 0, 1⟩ ∧
         -oddσ₃ (⟨0, 0, 0, 1⟩ : OddPart R x₁ x₂ x₃) = ⟨0, 0, 0, 1⟩) ∧
        (IsUnit (2 : R) → IsUnit x₁ → IsUnit x₂ → IsUnit x₃ →
          ∀ u : OddPart R x₁ x₂ x₃,
            ∃! α : BidoubleCover R x₁ x₂ x₃,
              toCube α * ((4 : R) • (y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃)) =
                oddToCube u ∧
              ∀ a : BidoubleCover R x₁ x₂ x₃, galoisTrace (α * a) = Φ u a)) := by
  intro R _ x₁ x₂ x₃
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [algebraMap_cube]; simp only [y₁, mkCube, quad_mul_mk, quad_add_mk]; apply cube_eq_iff <;> ring
    · rw [algebraMap_cube]; simp only [y₂, mkCube, quad_mul_mk, quad_add_mk]; apply cube_eq_iff <;> ring
    · rw [algebraMap_cube]; simp only [y₃, mkCube, quad_mul_mk, quad_add_mk]; apply cube_eq_iff <;> ring
    · refine ⟨algEquivσ₁, algEquivσ₂, algEquivσ₃, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [algEquivσ₁, AlgEquiv.coe_mk, Equiv.coe_fn_mk, σ₁, y₁, mkCube, quad_neg_mk]
        apply cube_eq_iff <;> ring
      · simp only [algEquivσ₁, AlgEquiv.coe_mk, Equiv.coe_fn_mk, σ₁, y₂, mkCube]
        apply cube_eq_iff <;> ring
      · simp only [algEquivσ₁, AlgEquiv.coe_mk, Equiv.coe_fn_mk, σ₁, y₃, mkCube]
        apply cube_eq_iff <;> ring
      · simp only [algEquivσ₂, AlgEquiv.coe_mk, Equiv.coe_fn_mk, σ₂, y₁, mkCube]
        apply cube_eq_iff <;> ring
      · simp only [algEquivσ₂, AlgEquiv.coe_mk, Equiv.coe_fn_mk, σ₂, y₂, mkCube, quad_neg_mk]
        apply cube_eq_iff <;> ring
      · simp only [algEquivσ₂, AlgEquiv.coe_mk, Equiv.coe_fn_mk, σ₂, y₃, mkCube]
        apply cube_eq_iff <;> ring
      · simp only [algEquivσ₃, AlgEquiv.coe_mk, Equiv.coe_fn_mk, σ₃, y₁, mkCube]
        apply cube_eq_iff <;> ring
      · simp only [algEquivσ₃, AlgEquiv.coe_mk, Equiv.coe_fn_mk, σ₃, y₂, mkCube]
        apply cube_eq_iff <;> ring
      · simp only [algEquivσ₃, AlgEquiv.coe_mk, Equiv.coe_fn_mk, σ₃, y₃, mkCube, quad_neg_mk]
        apply cube_eq_iff <;> ring
  · -- Part 2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      rcases a with ⟨a0, a1, a2, a3⟩
      rcases b with ⟨b0, b1, b2, b3⟩
      have h0 : a0 = b0 := congrArg (fun z => z.re.re.re) hab
      have h1 : a1 = b1 := congrArg (fun z => z.im.im.re) hab
      have h2 : a2 = b2 := congrArg (fun z => z.im.re.im) hab
      have h3 : a3 = b3 := congrArg (fun z => z.re.im.im) hab
      rw [h0, h1, h2, h3]
    · intro a b
      cases a; cases b
      simp only [toCube, bid_mul_mk, mkCube, quad_mul_mk, quad_add_mk]
      apply cube_eq_iff <;> ring
    · simp only [toCube, w₁, y₂, y₃, mkCube, quad_mul_mk, quad_add_mk]; apply cube_eq_iff <;> ring
    · simp only [toCube, w₂, y₃, y₁, mkCube, quad_mul_mk, quad_add_mk]; apply cube_eq_iff <;> ring
    · simp only [toCube, w₃, y₁, y₂, mkCube, quad_mul_mk, quad_add_mk]; apply cube_eq_iff <;> ring
    · rw [algebraMap_bid]; simp only [w₁, bid_mul_mk]; congr 1 <;> ring
    · rw [algebraMap_bid]; simp only [w₂, bid_mul_mk]; congr 1 <;> ring
    · rw [algebraMap_bid]; simp only [w₃, bid_mul_mk]; congr 1 <;> ring
    · simp only [w₁, w₂, w₃, bid_mul_mk, bid_smul_mk]; congr 1 <;> ring
    · simp only [w₁, w₂, w₃, bid_mul_mk, bid_smul_mk]; congr 1 <;> ring
    · simp only [w₁, w₂, w₃, bid_mul_mk, bid_smul_mk]; congr 1 <;> ring
    · intro a u
      cases a; cases u
      simp only [oddToCube, toCube, odd_smul_mk, mkCube, quad_mul_mk, quad_add_mk]
      apply cube_eq_iff <;> ring
    · intro h2
      constructor
      · intro z
        rcases z with ⟨⟨⟨c0, c1⟩, ⟨c2, c12⟩⟩, ⟨⟨c3, c31⟩, ⟨c23, c123⟩⟩⟩
        constructor
        · intro hτ
          have h1 : -c1 = c1 := congrArg (fun w => w.re.re.im) hτ
          have h2' : -c2 = c2 := congrArg (fun w => w.re.im.re) hτ
          have h3 : -c3 = c3 := congrArg (fun w => w.im.re.re) hτ
          have h123 : - - -c123 = c123 := congrArg (fun w => w.im.im.im) hτ
          have hc1 : c1 = 0 := eq_zero_of_neg_eq_self h2 h1
          have hc2 : c2 = 0 := eq_zero_of_neg_eq_self h2 h2'
          have hc3 : c3 = 0 := eq_zero_of_neg_eq_self h2 h3
          have hc123 : c123 = 0 := eq_zero_of_neg_eq_self h2 (by simpa [neg_neg] using h123)
          exact ⟨⟨c0, c23, c31, c12⟩, by simp only [toCube, mkCube, hc1, hc2, hc3, hc123]⟩
        · rintro ⟨a, ha⟩
          cases a
          rw [← ha]
          apply cube_eq_iff <;> dsimp only [τ, σ₁, σ₂, σ₃, toCube, mkCube] <;> ring
      · intro z
        rcases z with ⟨⟨⟨c0, c1⟩, ⟨c2, c12⟩⟩, ⟨⟨c3, c31⟩, ⟨c23, c123⟩⟩⟩
        constructor
        · intro hτ
          have h0 : c0 = -c0 := congrArg (fun w => w.re.re.re) hτ
          have h23 : - -c23 = -c23 := congrArg (fun w => w.im.im.re) hτ
          have h31 : - -c31 = -c31 := congrArg (fun w => w.im.re.im) hτ
          have h12 : - -c12 = -c12 := congrArg (fun w => w.re.im.im) hτ
          have hc0 : c0 = 0 := eq_zero_of_neg_eq_self h2 h0.symm
          have hc23 : c23 = 0 := eq_zero_of_neg_eq_self h2 (by simpa [neg_neg] using h23.symm)
          have hc31 : c31 = 0 := eq_zero_of_neg_eq_self h2 (by simpa [neg_neg] using h31.symm)
          have hc12 : c12 = 0 := eq_zero_of_neg_eq_self h2 (by simpa [neg_neg] using h12.symm)
          exact ⟨⟨c123, c1, c2, c3⟩, by simp only [oddToCube, mkCube, hc0, hc23, hc31, hc12]⟩
        · rintro ⟨u, hu⟩
          cases u
          rw [← hu]
          simp only [τ, σ₁, σ₂, σ₃, oddToCube, mkCube, quad_neg_mk]
          apply cube_eq_iff <;> ring
  · -- Parts 3, 4, 5
    refine ⟨dualEquiv, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (change coeff123 (oddToCube _ * toCube _) = _; rw [coeff123_odd_mul_toCube];
         simp only [bid_one_eq, w₁, w₂, w₃]; ring)
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (change coeff123 (oddToCube _ * toCube _) = _; rw [coeff123_odd_mul_toCube];
         simp only [bid_one_eq, w₁, w₂, w₃]; ring)
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (change coeff123 (oddToCube _ * toCube _) = _; rw [coeff123_odd_mul_toCube];
         simp only [bid_one_eq, w₁, w₂, w₃]; ring)
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (change coeff123 (oddToCube _ * toCube _) = _; rw [coeff123_odd_mul_toCube];
         simp only [bid_one_eq, w₁, w₂, w₃]; ring)
    · intro u a; cases u; cases a
      change coeff123 (oddToCube (-oddσ₁ _) * toCube _) = coeff123 (oddToCube _ * toCube (barσ₁ _))
      rw [coeff123_odd_mul_toCube, coeff123_odd_mul_toCube]
      simp only [oddσ₁, barσ₁, odd_neg_mk]
      ring
    · intro u a; cases u; cases a
      change coeff123 (oddToCube (-oddσ₂ _) * toCube _) = coeff123 (oddToCube _ * toCube (barσ₂ _))
      rw [coeff123_odd_mul_toCube, coeff123_odd_mul_toCube]
      simp only [oddσ₂, barσ₂, odd_neg_mk]
      ring
    · intro u a; cases u; cases a
      change coeff123 (oddToCube (-oddσ₃ _) * toCube _) = coeff123 (oddToCube _ * toCube (barσ₃ _))
      rw [coeff123_odd_mul_toCube, coeff123_odd_mul_toCube]
      simp only [oddσ₃, barσ₃, odd_neg_mk]
      ring
    · refine ⟨?_, ?_, ?_⟩ <;> (simp only [oddσ₁, oddσ₂, oddσ₃, odd_neg_mk]; congr 1 <;> ring)
    · refine ⟨?_, ?_, ?_⟩ <;> (simp only [oddσ₁, oddσ₂, oddσ₃, odd_neg_mk]; congr 1 <;> ring)
    · refine ⟨?_, ?_, ?_⟩ <;> (simp only [oddσ₁, oddσ₂, oddσ₃, odd_neg_mk]; congr 1 <;> ring)
    · refine ⟨?_, ?_, ?_⟩ <;> (simp only [oddσ₁, oddσ₂, oddσ₃, odd_neg_mk]; congr 1 <;> ring)
    · intro h2 hx1 hx2 hx3 u
      obtain ⟨u2, hu2⟩ := h2
      obtain ⟨v1, hv1⟩ := hx1
      obtain ⟨v2, hv2⟩ := hx2
      obtain ⟨v3, hv3⟩ := hx3
      let i2 : R := (u2⁻¹ : Rˣ)
      let i4 : R := i2 * i2
      let iv1 : R := (v1⁻¹ : Rˣ)
      let iv2 : R := (v2⁻¹ : Rˣ)
      let iv3 : R := (v3⁻¹ : Rˣ)
      have h4i4 : (4 : R) * i4 = 1 := by
        have h2i2 : (2 : R) * i2 = 1 := by
          change (2 : R) * ((u2⁻¹ : Rˣ) : R) = 1
          rw [← hu2, Units.mul_inv]
        calc
          (4 : R) * i4 = ((2 : R) * i2) * ((2 : R) * i2) := by ring
          _ = 1 * 1 := by rw [h2i2]
          _ = 1 := one_mul 1
      have hx1i : x₁ * iv1 = 1 := by
        change x₁ * ((v1⁻¹ : Rˣ) : R) = 1
        rw [← hv1, Units.mul_inv]
      have hx2i : x₂ * iv2 = 1 := by
        change x₂ * ((v2⁻¹ : Rˣ) : R) = 1
        rw [← hv2, Units.mul_inv]
      have hx3i : x₃ * iv3 = 1 := by
        change x₃ * ((v3⁻¹ : Rˣ) : R) = 1
        rw [← hv3, Units.mul_inv]
      have h4y : (4 : R) • (y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃) =
          mkCube 0 0 0 0 0 0 0 4 := by
        have hy : y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃ = mkCube 0 0 0 0 0 0 0 1 := by
          simp only [y₁, y₂, y₃, mkCube, quad_mul_mk, quad_add_mk]
          apply cube_eq_iff <;> ring
        rw [hy, cube_smul_mk]
        apply cube_eq_iff <;> dsimp only [mkCube] <;> ring
      let α : BidoubleCover R x₁ x₂ x₃ :=
        ⟨i4 * u.u0, i4 * iv2 * iv3 * u.u1, i4 * iv3 * iv1 * u.u2, i4 * iv1 * iv2 * u.u3⟩
      refine ⟨α, ⟨?_, ?_⟩, ?_⟩
      · rw [h4y]
        rcases u with ⟨u0, u1, u2', u3⟩
        simp only [α, toCube, oddToCube, mkCube, quad_mul_mk, quad_add_mk]
        apply cube_eq_iff
        · ring
        · calc
            _ = (4 * i4) * (x₂ * iv2) * (x₃ * iv3) * u1 := by ring
            _ = u1 := by rw [h4i4, hx2i, hx3i]; ring
        · calc
            _ = (4 * i4) * (x₃ * iv3) * (x₁ * iv1) * u2' := by ring
            _ = u2' := by rw [h4i4, hx3i, hx1i]; ring
        · ring
        · calc
            _ = (4 * i4) * (x₁ * iv1) * (x₂ * iv2) * u3 := by ring
            _ = u3 := by rw [h4i4, hx1i, hx2i]; ring
        · ring
        · ring
        · calc
            _ = (4 * i4) * u0 := by ring
            _ = u0 := by rw [h4i4]; ring
      · intro a
        change galoisTrace (α * a) = coeff123 (oddToCube u * toCube a)
        rw [coeff123_odd_mul_toCube]
        rcases u with ⟨u0, u1, u2', u3⟩
        rcases a with ⟨a0, a1, a2, a3⟩
        simp only [α, galoisTrace, barσ₁, barσ₂, barσ₃, bid_mul_mk, bid_add_mk]
        calc
          _ = (4 * i4) * (u0 * a0) + (4 * i4) * (x₂ * iv2) * (x₃ * iv3) * (u1 * a1) +
              (4 * i4) * (x₃ * iv3) * (x₁ * iv1) * (u2' * a2) +
              (4 * i4) * (x₁ * iv1) * (x₂ * iv2) * (u3 * a3) := by ring
          _ = u0 * a0 + u1 * a1 + u2' * a2 + u3 * a3 := by rw [h4i4, hx1i, hx2i, hx3i]; ring
      · intro β ⟨hβ, _⟩
        rw [h4y] at hβ
        rcases β with ⟨b0, b1, b2, b3⟩
        rcases u with ⟨u0, u1, u2', u3⟩
        have hb0 : (4 : R) * b0 = u0 := by
          have h := congrArg (fun z => z.im.im.im) hβ
          simp only [toCube, oddToCube, mkCube, quad_mul_mk, quad_add_mk] at h
          rw [← h]; ring
        have hb1 : (4 : R) * x₂ * x₃ * b1 = u1 := by
          have h := congrArg (fun z => z.re.re.im) hβ
          simp only [toCube, oddToCube, mkCube, quad_mul_mk, quad_add_mk] at h
          rw [← h]; ring
        have hb2 : (4 : R) * x₃ * x₁ * b2 = u2' := by
          have h := congrArg (fun z => z.re.im.re) hβ
          simp only [toCube, oddToCube, mkCube, quad_mul_mk, quad_add_mk] at h
          rw [← h]; ring
        have hb3 : (4 : R) * x₁ * x₂ * b3 = u3 := by
          have h := congrArg (fun z => z.im.re.re) hβ
          simp only [toCube, oddToCube, mkCube, quad_mul_mk, quad_add_mk] at h
          rw [← h]; ring
        dsimp only [α]
        congr 1
        · calc
            b0 = (4 * i4) * b0 := by rw [h4i4, one_mul]
            _ = i4 * ((4 : R) * b0) := by ring
            _ = i4 * u0 := by rw [hb0]
        · calc
            b1 = (4 * i4) * (x₂ * iv2) * (x₃ * iv3) * b1 := by rw [h4i4, hx2i, hx3i]; ring
            _ = i4 * iv2 * iv3 * ((4 : R) * x₂ * x₃ * b1) := by ring
            _ = i4 * iv2 * iv3 * u1 := by rw [hb1]
        · calc
            b2 = (4 * i4) * (x₃ * iv3) * (x₁ * iv1) * b2 := by rw [h4i4, hx3i, hx1i]; ring
            _ = i4 * iv3 * iv1 * ((4 : R) * x₃ * x₁ * b2) := by ring
            _ = i4 * iv3 * iv1 * u2' := by rw [hb2]
        · calc
            b3 = (4 * i4) * (x₁ * iv1) * (x₂ * iv2) * b3 := by rw [h4i4, hx1i, hx2i]; ring
            _ = i4 * iv1 * iv2 * ((4 : R) * x₁ * x₂ * b3) := by ring
            _ = i4 * iv1 * iv2 * u3 := by rw [hb3]

end Proofs

end OMA.S_mo_267415

theorem OMA.solution : type_of% @OMA.S_mo_267415.main :=
  @OMA.S_mo_267415.main_proof
