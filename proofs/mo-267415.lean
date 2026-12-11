import OMAStatements.S_mo_267415
import Mathlib

-- Problem: mo-267415
-- Upstream: https://mathoverflow.net/questions/267415
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMAaux
open OMA.S_mo_267415

theorem qext {S : Type*} {x : S} (a b : QuadExt S x) (h1 : a.re = b.re) (h2 : a.im = b.im) :
    a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

section Q
variable {S : Type*} [CommRing S] {x : S}
theorem re_mul (a b : QuadExt S x) : (a * b).re = a.re * b.re + x * a.im * b.im := rfl
theorem im_mul (a b : QuadExt S x) : (a * b).im = a.re * b.im + a.im * b.re := rfl
theorem re_add (a b : QuadExt S x) : (a + b).re = a.re + b.re := rfl
theorem im_add (a b : QuadExt S x) : (a + b).im = a.im + b.im := rfl
theorem re_neg (a : QuadExt S x) : (-a).re = -a.re := rfl
theorem im_neg (a : QuadExt S x) : (-a).im = -a.im := rfl
theorem re_zero : (0 : QuadExt S x).re = 0 := rfl
theorem im_zero : (0 : QuadExt S x).im = 0 := rfl
theorem re_one : (1 : QuadExt S x).re = 1 := rfl
theorem im_one : (1 : QuadExt S x).im = 0 := rfl
end Q

variable {R : Type*} [CommRing R] {x₁ x₂ x₃ : R}

theorem cext (z w : CubeCover R x₁ x₂ x₃)
    (h1 : z.re.re.re = w.re.re.re) (h2 : z.re.re.im = w.re.re.im)
    (h3 : z.re.im.re = w.re.im.re) (h4 : z.re.im.im = w.re.im.im)
    (h5 : z.im.re.re = w.im.re.re) (h6 : z.im.re.im = w.im.re.im)
    (h7 : z.im.im.re = w.im.im.re) (h8 : z.im.im.im = w.im.im.im) : z = w :=
  qext _ _ (qext _ _ (qext _ _ h1 h2) (qext _ _ h3 h4)) (qext _ _ (qext _ _ h5 h6) (qext _ _ h7 h8))

theorem cube_smul (r : R) (z : CubeCover R x₁ x₂ x₃) :
    r • z = mkCube (r * z.re.re.re) (r * z.re.re.im) (r * z.re.im.re) (r * z.im.re.re)
      (r * z.im.im.re) (r * z.im.re.im) (r * z.re.im.im) (r * z.im.im.im) := rfl
theorem cube_alg (r : R) :
    algebraMap R (CubeCover R x₁ x₂ x₃) r = mkCube r 0 0 0 0 0 0 0 := rfl

theorem bext (a b : BidoubleCover R x₁ x₂ x₃) (h0 : a.a0 = b.a0) (h1 : a.a1 = b.a1)
    (h2 : a.a2 = b.a2) (h3 : a.a3 = b.a3) : a = b := by
  cases a; cases b; simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl
theorem oext (a b : OddPart R x₁ x₂ x₃) (h0 : a.u0 = b.u0) (h1 : a.u1 = b.u1)
    (h2 : a.u2 = b.u2) (h3 : a.u3 = b.u3) : a = b := by
  cases a; cases b; simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

theorem bmul (a b : BidoubleCover R x₁ x₂ x₃) : a * b =
  ⟨a.a0 * b.a0 + x₂ * x₃ * a.a1 * b.a1 + x₃ * x₁ * a.a2 * b.a2 + x₁ * x₂ * a.a3 * b.a3,
   a.a0 * b.a1 + a.a1 * b.a0 + x₁ * (a.a2 * b.a3 + a.a3 * b.a2),
   a.a0 * b.a2 + a.a2 * b.a0 + x₂ * (a.a3 * b.a1 + a.a1 * b.a3),
   a.a0 * b.a3 + a.a3 * b.a0 + x₃ * (a.a1 * b.a2 + a.a2 * b.a1)⟩ := rfl
theorem badd (a b : BidoubleCover R x₁ x₂ x₃) : a + b =
  ⟨a.a0 + b.a0, a.a1 + b.a1, a.a2 + b.a2, a.a3 + b.a3⟩ := rfl
theorem bsmul (r : R) (a : BidoubleCover R x₁ x₂ x₃) : r • a =
  ⟨r * a.a0, r * a.a1, r * a.a2, r * a.a3⟩ := rfl
theorem balg (r : R) : algebraMap R (BidoubleCover R x₁ x₂ x₃) r = ⟨r, 0, 0, 0⟩ := rfl
theorem bone : (1 : BidoubleCover R x₁ x₂ x₃) = ⟨1, 0, 0, 0⟩ := rfl

theorem osmul (a : BidoubleCover R x₁ x₂ x₃) (u : OddPart R x₁ x₂ x₃) : a • u =
  ⟨a.a0 * u.u0 + a.a1 * u.u1 + a.a2 * u.u2 + a.a3 * u.u3,
   a.a0 * u.u1 + x₂ * x₃ * a.a1 * u.u0 + x₃ * a.a2 * u.u3 + x₂ * a.a3 * u.u2,
   a.a0 * u.u2 + x₃ * x₁ * a.a2 * u.u0 + x₁ * a.a3 * u.u1 + x₃ * a.a1 * u.u3,
   a.a0 * u.u3 + x₁ * x₂ * a.a3 * u.u0 + x₂ * a.a1 * u.u2 + x₁ * a.a2 * u.u1⟩ := rfl
theorem oadd (u v : OddPart R x₁ x₂ x₃) : u + v =
  ⟨u.u0 + v.u0, u.u1 + v.u1, u.u2 + v.u2, u.u3 + v.u3⟩ := rfl
theorem oneg (u : OddPart R x₁ x₂ x₃) : -u = ⟨-u.u0, -u.u1, -u.u2, -u.u3⟩ := rfl

def F (u : OddPart R x₁ x₂ x₃) (a : BidoubleCover R x₁ x₂ x₃) : R :=
  u.u0 * a.a0 + u.u1 * a.a1 + u.u2 * a.a2 + u.u3 * a.a3

def FL (u : OddPart R x₁ x₂ x₃) : BidoubleCover R x₁ x₂ x₃ →ₗ[R] R where
  toFun a := F u a
  map_add' a b := by simp only [F, badd]; ring
  map_smul' r a := by simp only [F, bsmul, RingHom.id_apply, smul_eq_mul]; ring

theorem key (ψ : BidoubleCover R x₁ x₂ x₃ →ₗ[R] R) (a : BidoubleCover R x₁ x₂ x₃) :
    F ⟨ψ 1, ψ (w₁ R x₁ x₂ x₃), ψ (w₂ R x₁ x₂ x₃), ψ (w₃ R x₁ x₂ x₃)⟩ a = ψ a := by
  have ha : a = a.a0 • (1 : BidoubleCover R x₁ x₂ x₃) + a.a1 • w₁ R x₁ x₂ x₃
      + a.a2 • w₂ R x₁ x₂ x₃ + a.a3 • w₃ R x₁ x₂ x₃ := by
    apply bext <;> simp only [badd, bsmul, bone, w₁, w₂, w₃] <;> ring
  conv_rhs => rw [ha]
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [F, smul_eq_mul]; ring

def Phi : OddPart R x₁ x₂ x₃ ≃ₗ[BidoubleCover R x₁ x₂ x₃] DualModule R x₁ x₂ x₃ where
  toFun u := FL u
  map_add' u v := by
    apply LinearMap.ext; intro a
    change F (u + v) a = F u a + F v a
    simp only [F, oadd]; ring
  map_smul' c u := by
    apply LinearMap.ext; intro a
    change F (c • u) a = F u (c * a)
    simp only [F, osmul, bmul]; ring
  invFun φ :=
    let ψ : BidoubleCover R x₁ x₂ x₃ →ₗ[R] R := φ
    ⟨ψ 1, ψ (w₁ R x₁ x₂ x₃), ψ (w₂ R x₁ x₂ x₃), ψ (w₃ R x₁ x₂ x₃)⟩
  left_inv u := by
    change (⟨F u 1, F u (w₁ R x₁ x₂ x₃), F u (w₂ R x₁ x₂ x₃), F u (w₃ R x₁ x₂ x₃)⟩ :
      OddPart R x₁ x₂ x₃) = u
    apply oext <;> simp only [F, bone, w₁, w₂, w₃] <;> ring
  right_inv φ := LinearMap.ext (fun a => key φ a)

theorem Phi_apply (u : OddPart R x₁ x₂ x₃) (a : BidoubleCover R x₁ x₂ x₃) :
    (Phi u) a = F u a := rfl

def e1 : CubeCover R x₁ x₂ x₃ ≃ₐ[R] CubeCover R x₁ x₂ x₃ where
  toFun := σ₁
  invFun := σ₁
  left_inv z := by apply cext <;> simp only [σ₁, mkCube, neg_neg]
  right_inv z := by apply cext <;> simp only [σ₁, mkCube, neg_neg]
  map_mul' a b := by
    apply cext <;> simp only [σ₁, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero] <;> ring
  map_add' a b := by
    apply cext <;> simp only [σ₁, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero] <;> ring
  commutes' r := by
    apply cext <;> simp only [σ₁, mkCube, cube_alg, neg_zero]

def e2 : CubeCover R x₁ x₂ x₃ ≃ₐ[R] CubeCover R x₁ x₂ x₃ where
  toFun := σ₂
  invFun := σ₂
  left_inv z := by apply cext <;> simp only [σ₂, mkCube, neg_neg]
  right_inv z := by apply cext <;> simp only [σ₂, mkCube, neg_neg]
  map_mul' a b := by
    apply cext <;> simp only [σ₂, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero] <;> ring
  map_add' a b := by
    apply cext <;> simp only [σ₂, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero] <;> ring
  commutes' r := by
    apply cext <;> simp only [σ₂, mkCube, cube_alg, neg_zero]

def e3 : CubeCover R x₁ x₂ x₃ ≃ₐ[R] CubeCover R x₁ x₂ x₃ where
  toFun := σ₃
  invFun := σ₃
  left_inv z := by apply cext <;> simp only [σ₃, mkCube, neg_neg]
  right_inv z := by apply cext <;> simp only [σ₃, mkCube, neg_neg]
  map_mul' a b := by
    apply cext <;> simp only [σ₃, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero] <;> ring
  map_add' a b := by
    apply cext <;> simp only [σ₃, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero] <;> ring
  commutes' r := by
    apply cext <;> simp only [σ₃, mkCube, cube_alg, neg_zero]

theorem aux0 (t u : R) (ht : 2 * t = 1) : 4 * (t * t * u) = u := by
  linear_combination u * (2 * t + 1) * ht

theorem aux (t i j u x y : R) (ht : 2 * t = 1) (hx : x * i = 1) (hy : y * j = 1) :
    4 * (x * y * (t * t * i * j * u)) = u := by
  linear_combination u * ((2 * t + 1) * x * i * y * j) * ht + u * (y * j) * hx + u * hy

theorem zneg (c : R) (h2 : IsUnit (2 : R)) (h : -c = c) : c = 0 := by
  apply h2.mul_left_cancel
  linear_combination (-1 : R) * h

theorem tau_part (h2 : IsUnit (2 : R)) :
    (∀ z : CubeCover R x₁ x₂ x₃, τ z = z ↔ ∃ a, toCube a = z) ∧
    (∀ z : CubeCover R x₁ x₂ x₃, τ z = -z ↔ ∃ u, oddToCube u = z) := by
  refine ⟨fun z => ⟨fun h => ?_, ?_⟩, fun z => ⟨fun h => ?_, ?_⟩⟩
  · rcases z with ⟨⟨⟨c0, c1⟩, ⟨c2, c12⟩⟩, ⟨⟨c3, c31⟩, ⟨c23, c123⟩⟩⟩
    have e1 := congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.re.re.im) h
    have e2 := congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.re.im.re) h
    have e3 := congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.im.re.re) h
    have e4 := congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.im.im.im) h
    simp only [τ, σ₁, σ₂, σ₃, mkCube, neg_neg] at e1 e2 e3 e4
    have f1 := zneg _ h2 e1
    have f2 := zneg _ h2 e2
    have f3 := zneg _ h2 e3
    have f4 := zneg _ h2 e4
    subst f1; subst f2; subst f3; subst f4
    exact ⟨⟨c0, c23, c31, c12⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    apply cext <;> (try simp only [τ, σ₁, σ₂, σ₃, toCube, mkCube, neg_neg, neg_zero])
  · rcases z with ⟨⟨⟨c0, c1⟩, ⟨c2, c12⟩⟩, ⟨⟨c3, c31⟩, ⟨c23, c123⟩⟩⟩
    have e1 := congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.re.re.re) h
    have e2 := congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.re.im.im) h
    have e3 := congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.im.re.im) h
    have e4 := congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.im.im.re) h
    simp only [τ, σ₁, σ₂, σ₃, mkCube, neg_neg, re_neg, im_neg] at e1 e2 e3 e4
    have f1 := zneg _ h2 e1.symm
    have f2 := zneg _ h2 e2.symm
    have f3 := zneg _ h2 e3.symm
    have f4 := zneg _ h2 e4.symm
    subst f1; subst f2; subst f3; subst f4
    exact ⟨⟨c123, c1, c2, c3⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    apply cext <;> (try simp only [τ, σ₁, σ₂, σ₃, oddToCube, mkCube, neg_neg, neg_zero, re_neg, im_neg])

theorem toCube_mul (a b : BidoubleCover R x₁ x₂ x₃) : toCube (a * b) = toCube a * toCube b := by
  apply cext <;> (try simp only [toCube, bmul, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;> (try ring)

theorem odd_mul (a : BidoubleCover R x₁ x₂ x₃) (u : OddPart R x₁ x₂ x₃) :
    oddToCube (a • u) = toCube a * oddToCube u := by
  apply cext <;> (try simp only [toCube, oddToCube, osmul, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;> (try ring)

theorem y123 : y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃ = mkCube 0 0 0 0 0 0 0 1 := by
  apply cext <;> (try simp only [y₁, y₂, y₃, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;> (try ring)

theorem trace_ex (t i1 i2 i3 u0 u1 u2 u3 : R) (ht : 2 * t = 1) (hi1 : x₁ * i1 = 1)
    (hi2 : x₂ * i2 = 1) (hi3 : x₃ * i3 = 1) :
    toCube (⟨t * t * u0, t * t * i2 * i3 * u1, t * t * i3 * i1 * u2, t * t * i1 * i2 * u3⟩ :
        BidoubleCover R x₁ x₂ x₃) *
      ((4 : R) • (y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃)) =
      oddToCube ⟨u0, u1, u2, u3⟩ := by
  rw [y123]
  apply cext <;> (try simp only [toCube, oddToCube, cube_smul, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;>
    first
    | ring1
    | linear_combination aux0 t u0 ht
    | linear_combination aux t i2 i3 u1 x₂ x₃ ht hi2 hi3
    | linear_combination aux t i3 i1 u2 x₃ x₁ ht hi3 hi1
    | linear_combination aux t i1 i2 u3 x₁ x₂ ht hi1 hi2

theorem trace_eq (t i1 i2 i3 u0 u1 u2 u3 : R) (ht : 2 * t = 1) (hi1 : x₁ * i1 = 1)
    (hi2 : x₂ * i2 = 1) (hi3 : x₃ * i3 = 1) (a : BidoubleCover R x₁ x₂ x₃) :
    galoisTrace ((⟨t * t * u0, t * t * i2 * i3 * u1, t * t * i3 * i1 * u2, t * t * i1 * i2 * u3⟩ :
        BidoubleCover R x₁ x₂ x₃) * a) = F ⟨u0, u1, u2, u3⟩ a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  simp only [galoisTrace, F, badd, barσ₁, barσ₂, barσ₃, bmul]
  linear_combination a0 * aux0 t u0 ht + a1 * aux t i2 i3 u1 x₂ x₃ ht hi2 hi3
    + a2 * aux t i3 i1 u2 x₃ x₁ ht hi3 hi1 + a3 * aux t i1 i2 u3 x₁ x₂ ht hi1 hi2

theorem trace_uniq (t i1 i2 i3 u0 u1 u2 u3 b0 b1 b2 b3 : R) (ht : 2 * t = 1) (hi1 : x₁ * i1 = 1)
    (hi2 : x₂ * i2 = 1) (hi3 : x₃ * i3 = 1)
    (hb : ∀ a : BidoubleCover R x₁ x₂ x₃,
      galoisTrace ((⟨b0, b1, b2, b3⟩ : BidoubleCover R x₁ x₂ x₃) * a) = F ⟨u0, u1, u2, u3⟩ a) :
    (⟨b0, b1, b2, b3⟩ : BidoubleCover R x₁ x₂ x₃) =
      ⟨t * t * u0, t * t * i2 * i3 * u1, t * t * i3 * i1 * u2, t * t * i1 * i2 * u3⟩ := by
  have E0 := hb 1
  have E1 := hb (w₁ R x₁ x₂ x₃)
  have E2 := hb (w₂ R x₁ x₂ x₃)
  have E3 := hb (w₃ R x₁ x₂ x₃)
  simp only [galoisTrace, F, badd, barσ₁, barσ₂, barσ₃, bmul, bone, w₁, w₂, w₃] at E0 E1 E2 E3
  apply bext
  · show b0 = t * t * u0
    linear_combination (t * t) * E0 - aux0 t b0 ht
  · show b1 = t * t * i2 * i3 * u1
    linear_combination (t * t * i2 * i3) * E1 - aux t i2 i3 b1 x₂ x₃ ht hi2 hi3
  · show b2 = t * t * i3 * i1 * u2
    linear_combination (t * t * i3 * i1) * E2 - aux t i3 i1 b2 x₃ x₁ ht hi3 hi1
  · show b3 = t * t * i1 * i2 * u3
    linear_combination (t * t * i1 * i2) * E3 - aux t i1 i2 b3 x₁ x₂ ht hi1 hi2

theorem trace_part (h2 : IsUnit (2 : R)) (h1 : IsUnit x₁) (hx2 : IsUnit x₂) (hx3 : IsUnit x₃)
    (u : OddPart R x₁ x₂ x₃) :
    ∃! α : BidoubleCover R x₁ x₂ x₃,
      toCube α * ((4 : R) • (y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃)) =
        oddToCube u ∧
      ∀ a : BidoubleCover R x₁ x₂ x₃, galoisTrace (α * a) = Phi u a := by
  obtain ⟨t, ht⟩ := h2.exists_right_inv
  obtain ⟨i1, hi1⟩ := h1.exists_right_inv
  obtain ⟨i2, hi2⟩ := hx2.exists_right_inv
  obtain ⟨i3, hi3⟩ := hx3.exists_right_inv
  rcases u with ⟨u0, u1, u2, u3⟩
  refine ⟨⟨t * t * u0, t * t * i2 * i3 * u1, t * t * i3 * i1 * u2, t * t * i1 * i2 * u3⟩,
    ⟨trace_ex t i1 i2 i3 u0 u1 u2 u3 ht hi1 hi2 hi3,
     fun a => trace_eq t i1 i2 i3 u0 u1 u2 u3 ht hi1 hi2 hi3 a⟩, ?_⟩
  rintro ⟨b0, b1, b2, b3⟩ ⟨-, hb⟩
  exact trace_uniq t i1 i2 i3 u0 u1 u2 u3 b0 b1 b2 b3 ht hi1 hi2 hi3 hb

end OMAaux

open OMA.S_mo_267415 OMAaux in
theorem OMA.solution : type_of% @OMA.S_mo_267415.main := by
  intro R _ x₁ x₂ x₃
  refine ⟨⟨?_, ?_, ?_, e1, e2, e3, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply cext <;> (try simp only [y₁, y₂, y₃, mkCube, cube_alg, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;> (try ring)
  · apply cext <;> (try simp only [y₁, y₂, y₃, mkCube, cube_alg, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;> (try ring)
  · apply cext <;> (try simp only [y₁, y₂, y₃, mkCube, cube_alg, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;> (try ring)
  · show σ₁ _ = _
    apply cext <;> (try simp only [σ₁, y₁, y₂, y₃, mkCube, re_neg, im_neg, neg_zero])
  · show σ₁ _ = _
    apply cext <;> (try simp only [σ₁, y₁, y₂, y₃, mkCube, re_neg, im_neg, neg_zero])
  · show σ₁ _ = _
    apply cext <;> (try simp only [σ₁, y₁, y₂, y₃, mkCube, re_neg, im_neg, neg_zero])
  · show σ₂ _ = _
    apply cext <;> (try simp only [σ₂, y₁, y₂, y₃, mkCube, re_neg, im_neg, neg_zero])
  · show σ₂ _ = _
    apply cext <;> (try simp only [σ₂, y₁, y₂, y₃, mkCube, re_neg, im_neg, neg_zero])
  · show σ₂ _ = _
    apply cext <;> (try simp only [σ₂, y₁, y₂, y₃, mkCube, re_neg, im_neg, neg_zero])
  · show σ₃ _ = _
    apply cext <;> (try simp only [σ₃, y₁, y₂, y₃, mkCube, re_neg, im_neg, neg_zero])
  · show σ₃ _ = _
    apply cext <;> (try simp only [σ₃, y₁, y₂, y₃, mkCube, re_neg, im_neg, neg_zero])
  · show σ₃ _ = _
    apply cext <;> (try simp only [σ₃, y₁, y₂, y₃, mkCube, re_neg, im_neg, neg_zero])
  · intro a b h
    apply bext
    · exact congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.re.re.re) h
    · exact congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.im.im.re) h
    · exact congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.im.re.im) h
    · exact congrArg (fun w : CubeCover R x₁ x₂ x₃ => w.re.im.im) h
  · exact fun a b => toCube_mul a b
  · apply cext <;> (try simp only [toCube, w₁, w₂, w₃, y₁, y₂, y₃, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;> (try ring)
  · apply cext <;> (try simp only [toCube, w₁, w₂, w₃, y₁, y₂, y₃, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;> (try ring)
  · apply cext <;> (try simp only [toCube, w₁, w₂, w₃, y₁, y₂, y₃, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero]) <;> (try ring)
  · apply bext <;> (try simp only [w₁, w₂, w₃, bmul, balg, bsmul]) <;> (try ring)
  · apply bext <;> (try simp only [w₁, w₂, w₃, bmul, balg, bsmul]) <;> (try ring)
  · apply bext <;> (try simp only [w₁, w₂, w₃, bmul, balg, bsmul]) <;> (try ring)
  · apply bext <;> (try simp only [w₁, w₂, w₃, bmul, balg, bsmul]) <;> (try ring)
  · apply bext <;> (try simp only [w₁, w₂, w₃, bmul, balg, bsmul]) <;> (try ring)
  · apply bext <;> (try simp only [w₁, w₂, w₃, bmul, balg, bsmul]) <;> (try ring)
  · exact fun a u => odd_mul a u
  · exact fun h2 => tau_part h2
  · refine ⟨Phi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u a
      simp only [Phi_apply, F, coeff123, toCube, oddToCube, mkCube, re_mul, im_mul, re_add, im_add, re_zero, im_zero]
      ring
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Phi_apply, F, w₁, w₂, w₃, bone]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Phi_apply, F, w₁, w₂, w₃, bone]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Phi_apply, F, w₁, w₂, w₃, bone]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Phi_apply, F, w₁, w₂, w₃, bone]
    · intro u a
      simp only [Phi_apply, F, oneg, oddσ₁, barσ₁]; ring
    · intro u a
      simp only [Phi_apply, F, oneg, oddσ₂, barσ₂]; ring
    · intro u a
      simp only [Phi_apply, F, oneg, oddσ₃, barσ₃]; ring
    · refine ⟨?_, ?_, ?_⟩ <;> apply oext <;> simp [oneg, oddσ₁, oddσ₂, oddσ₃]
    · refine ⟨?_, ?_, ?_⟩ <;> apply oext <;> simp [oneg, oddσ₁, oddσ₂, oddσ₃]
    · refine ⟨?_, ?_, ?_⟩ <;> apply oext <;> simp [oneg, oddσ₁, oddσ₂, oddσ₃]
    · refine ⟨?_, ?_, ?_⟩ <;> apply oext <;> simp [oneg, oddσ₁, oddσ₂, oddσ₃]
    · exact fun h2 h1 hx2 hx3 u => trace_part h2 h1 hx2 hx3 u
