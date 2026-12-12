import OMAStatements.S_mo_457256
import Mathlib

set_option maxHeartbeats 4000000 in
open OMA.S_mo_457256 in
/-- Weighted homogeneity by rescaling the linear and quadratic forms; the Weierstrass equation, the inverse map and the Bertini involution are rational identities in the forms P_i, R_i, verified with field_simp and ring modulo the conic equation (explicit multipliers). -/
theorem OMA.solution : type_of% @OMA.S_mo_457256.main := by
  intro K _ h2 h3 D
  have hn : ∀ a b : ℕ, ((2 : K) ^ a * 3 ^ b) ≠ 0 := fun a b =>
    mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h4 : (4 : K) ≠ 0 := by have := hn 2 0; norm_num at this; exact this
  have h6 : (6 : K) ≠ 0 := by have := hn 1 1; norm_num at this; exact this
  have h8 : (8 : K) ≠ 0 := by have := hn 3 0; norm_num at this; exact this
  have h9 : (9 : K) ≠ 0 := by have := hn 0 2; norm_num at this; exact this
  have h12 : (12 : K) ≠ 0 := by have := hn 2 1; norm_num at this; exact this
  have h16 : (16 : K) ≠ 0 := by have := hn 4 0; norm_num at this; exact this
  have h18 : (18 : K) ≠ 0 := by have := hn 1 2; norm_num at this; exact this
  have h24 : (24 : K) ≠ 0 := by have := hn 3 1; norm_num at this; exact this
  have h27 : (27 : K) ≠ 0 := by have := hn 0 3; norm_num at this; exact this
  have h32 : (32 : K) ≠ 0 := by have := hn 5 0; norm_num at this; exact this
  have h36 : (36 : K) ≠ 0 := by have := hn 2 2; norm_num at this; exact this
  have h48 : (48 : K) ≠ 0 := by have := hn 4 1; norm_num at this; exact this
  have h54 : (54 : K) ≠ 0 := by have := hn 1 3; norm_num at this; exact this
  have h64 : (64 : K) ≠ 0 := by have := hn 6 0; norm_num at this; exact this
  have h72 : (72 : K) ≠ 0 := by have := hn 3 2; norm_num at this; exact this
  have h81 : (81 : K) ≠ 0 := by have := hn 0 4; norm_num at this; exact this
  have h96 : (96 : K) ≠ 0 := by have := hn 5 1; norm_num at this; exact this
  have h108 : (108 : K) ≠ 0 := by have := hn 2 3; norm_num at this; exact this
  have h144 : (144 : K) ≠ 0 := by have := hn 4 2; norm_num at this; exact this
  have h162 : (162 : K) ≠ 0 := by have := hn 1 4; norm_num at this; exact this
  have h192 : (192 : K) ≠ 0 := by have := hn 6 1; norm_num at this; exact this
  have h216 : (216 : K) ≠ 0 := by have := hn 3 3; norm_num at this; exact this
  have h243 : (243 : K) ≠ 0 := by have := hn 0 5; norm_num at this; exact this
  have h288 : (288 : K) ≠ 0 := by have := hn 5 2; norm_num at this; exact this
  have h324 : (324 : K) ≠ 0 := by have := hn 2 4; norm_num at this; exact this
  have h432 : (432 : K) ≠ 0 := by have := hn 4 3; norm_num at this; exact this
  have h486 : (486 : K) ≠ 0 := by have := hn 1 5; norm_num at this; exact this
  have h576 : (576 : K) ≠ 0 := by have := hn 6 2; norm_num at this; exact this
  have h648 : (648 : K) ≠ 0 := by have := hn 3 4; norm_num at this; exact this
  have h729 : (729 : K) ≠ 0 := by have := hn 0 6; norm_num at this; exact this
  have h864 : (864 : K) ≠ 0 := by have := hn 5 3; norm_num at this; exact this
  have h972 : (972 : K) ≠ 0 := by have := hn 2 5; norm_num at this; exact this
  have h1296 : (1296 : K) ≠ 0 := by have := hn 4 4; norm_num at this; exact this
  have h1458 : (1458 : K) ≠ 0 := by have := hn 1 6; norm_num at this; exact this
  have h1728 : (1728 : K) ≠ 0 := by have := hn 6 3; norm_num at this; exact this
  have h1944 : (1944 : K) ≠ 0 := by have := hn 3 5; norm_num at this; exact this
  have h2592 : (2592 : K) ≠ 0 := by have := hn 5 4; norm_num at this; exact this
  have h2916 : (2916 : K) ≠ 0 := by have := hn 2 6; norm_num at this; exact this
  have h3888 : (3888 : K) ≠ 0 := by have := hn 4 5; norm_num at this; exact this
  have h5184 : (5184 : K) ≠ 0 := by have := hn 6 4; norm_num at this; exact this
  have h5832 : (5832 : K) ≠ 0 := by have := hn 3 6; norm_num at this; exact this
  have h7776 : (7776 : K) ≠ 0 := by have := hn 5 5; norm_num at this; exact this
  have h11664 : (11664 : K) ≠ 0 := by have := hn 4 6; norm_num at this; exact this
  have h15552 : (15552 : K) ≠ 0 := by have := hn 6 5; norm_num at this; exact this
  have h23328 : (23328 : K) ≠ 0 := by have := hn 5 6; norm_num at this; exact this
  have h46656 : (46656 : K) ≠ 0 := by have := hn 6 6; norm_num at this; exact this
  have sP0 : ∀ c x y : K, P0 D (c * x) (c * y) = c * P0 D x y := by intros; simp only [P0]; ring
  have sP1 : ∀ c x y : K, P1 D (c * x) (c * y) = c * P1 D x y := by intros; simp only [P1]; ring
  have sP2 : ∀ c x y : K, P2 D (c * x) (c * y) = c * P2 D x y := by intros; simp only [P2]; ring
  have sR0 : ∀ c x y : K, R0 D (c * x) (c * y) = c ^ 2 * R0 D x y := by intros; simp only [R0]; ring
  have sR1 : ∀ c x y : K, R1 D (c * x) (c * y) = c ^ 2 * R1 D x y := by intros; simp only [R1]; ring
  have sR2 : ∀ c x y : K, R2 D (c * x) (c * y) = c ^ 2 * R2 D x y := by intros; simp only [R2]; ring
  have sR3 : ∀ c x y : K, R3 D (c * x) (c * y) = c ^ 2 * R3 D x y := by intros; simp only [R3]; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s t x0 x y lam mu hl
    simp only [conicEq, sP0, sP1, sP2, sR0, sR1, sR2, sR3]
    field_simp
    try ring
  · intro s t x0 hx0
    simp [conicEq, P0, P1, P2, R0, R1, R2, R3, hx0]
  · intro s t x0 x y lam mu hl ht
    simp only [zSec, wSec, wNum, z0Sec, a2Poly, sP0, sP1, sP2, sR0, sR1, sR2, sR3]
    constructor
    · field_simp
      try ring
    · field_simp
      try ring
  · intro x y c
    simp only [gPoly, hPoly, a2Poly, a4Poly, a6Poly, sP0, sP1, sP2, sR0, sR1, sR2, sR3]
    constructor
    · field_simp
      try ring
    · field_simp
      try ring
  · intro s t x0 x y ht hC
    simp only [conicEq] at hC
    simp only [wSec, wNum, zSec, z0Sec, gPoly, hPoly, a2Poly, a4Poly, a6Poly]
    generalize P0 D x y = p0 at *
    generalize P1 D x y = p1 at *
    generalize P2 D x y = p2 at *
    generalize R0 D x y = r0 at *
    generalize R1 D x y = r1 at *
    generalize R2 D x y = r2 at *
    generalize R3 D x y = r3 at *
    linear_combination (norm := skip) ((p0^3*x0 + p0^2*r0*s + p0^2*r1*t - p0*p1*r0*t + r0^2*t)/t^4) * hC
    field_simp
    try ring
  · intro x y z w hE
    try dsimp only
    simp only [invMap]
    try dsimp only
    simp only [gPoly, hPoly, a2Poly, a4Poly, a6Poly] at hE
    obtain ⟨A, hA⟩ : ∃ A, alphaCoeff D x y (-z + a2Poly D x y / 3) = A := ⟨_, rfl⟩
    refine ⟨?_, fun ht => ⟨?_, ?_⟩⟩
    · simp only [conicEq, alphaCoeff, betaCoeff, a2Poly]
      generalize P0 D x y = p0 at *
      generalize P1 D x y = p1 at *
      generalize P2 D x y = p2 at *
      generalize R0 D x y = r0 at *
      generalize R1 D x y = r1 at *
      generalize R2 D x y = r2 at *
      generalize R3 D x y = r3 at *
      linear_combination (norm := skip) ((4*p0^3*p2 - p0^2*p1^2 - 8*p0^2*r1 + 12*p0^2*z + 12*p0*p1*r0 - 12*r0^2)^2/18) * hE
      field_simp
      try ring
    · rw [hA] at ht ⊢
      have hA0 : A ≠ 0 := fun h => ht (by rw [h, mul_zero])
      simp only [zSec, wSec, wNum, z0Sec, alphaCoeff, betaCoeff, a2Poly] at hA ⊢
      generalize P0 D x y = p0 at *
      generalize P1 D x y = p1 at *
      generalize P2 D x y = p2 at *
      generalize R0 D x y = r0 at *
      generalize R1 D x y = r1 at *
      generalize R2 D x y = r2 at *
      generalize R3 D x y = r3 at *
      linear_combination (norm := skip) (-((-4*p0*p2 + p1^2 - 4*r1 - 12*z)/(12*A))) * hA
      field_simp
      try ring
    · rw [hA] at ht ⊢
      have hA0 : A ≠ 0 := fun h => ht (by rw [h, mul_zero])
      simp only [zSec, wSec, wNum, z0Sec, alphaCoeff, betaCoeff, a2Poly] at hA ⊢
      generalize P0 D x y = p0 at *
      generalize P1 D x y = p1 at *
      generalize P2 D x y = p2 at *
      generalize R0 D x y = r0 at *
      generalize R1 D x y = r1 at *
      generalize R2 D x y = r2 at *
      generalize R3 D x y = r3 at *
      linear_combination (norm := skip) (-((144*A*p0*r2 - 144*A*p2*r0 - 288*A*w + 16*p0^4*p1*p2^2 - 48*p0^4*p2*r2 - 8*p0^3*p1^3*p2 + 12*p0^3*p1^2*r2 + 32*p0^3*p1*p2*r1 + 96*p0^3*p1*p2*z + 16*p0^3*p2^2*r0 + 96*p0^3*p2*w - 48*p0^3*r1*r2 - 144*p0^3*r2*z + p0^2*p1^5 - 8*p0^2*p1^3*r1 - 24*p0^2*p1^3*z + 4*p0^2*p1^2*p2*r0 - 24*p0^2*p1^2*w + 16*p0^2*p1*r1^2 + 96*p0^2*p1*r1*z + 144*p0^2*p1*z^2 - 16*p0^2*p2*r0*r1 - 48*p0^2*p2*r0*z + 96*p0^2*r1*w + 288*p0^2*w*z - 2*p0*p1^4*r0 + 16*p0*p1^2*r0*r1 + 48*p0*p1^2*r0*z - 32*p0*r0*r1^2 - 192*p0*r0*r1*z - 288*p0*r0*z^2)/(288*A^2))) * hA
      field_simp
      try ring
  · intro s t x0 x y ht hC
    try dsimp only
    intro hα
    obtain ⟨A, hA⟩ : ∃ A, alphaCoeff D x y (z0Sec D s t x0 x y) = A := ⟨_, rfl⟩
    simp only [bertiniMap]
    try dsimp only
    rw [hA] at hα ⊢
    simp only [conicEq] at hC
    simp only [conicEq, zSec, wSec, wNum, z0Sec, alphaCoeff, betaCoeff, a2Poly, Prod.mk.injEq] at hA ⊢
    generalize P0 D x y = p0 at *
    generalize P1 D x y = p1 at *
    generalize P2 D x y = p2 at *
    generalize R0 D x y = r0 at *
    generalize R1 D x y = r1 at *
    generalize R2 D x y = r2 at *
    generalize R3 D x y = r3 at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (norm := skip) (-(-2*A^2*p1*s*t*x0 - 2*A^2*r0*s^3 - 2*A^2*r2*s*t^2 - A*p0^2*p1^2*t*x0^2 - 4*A*p0^2*p1*r0*s^2*x0 - 2*A*p0^2*p1*r2*t^2*x0 - 4*A*p0^2*r0*r2*s^2*t - A*p0^2*r2^2*t^3 + 2*A*p0*p1*p2*r0*t^2*x0 - 4*A*p0*p1*r0^2*s^3 + 4*A*p0*p1*r0*t*x0^2 + 4*A*p0*p2*r0^2*s^2*t + 2*A*p0*p2*r0*r2*t^3 + 4*A*p0*r0^2*s^2*x0 + 4*A*p0*r0*r2*t^2*x0 + A*p1^2*r0^2*s^2*t - A*p2^2*r0^2*t^3 - 4*A*p2*r0^2*t^2*x0 + 4*A*r0^3*s^3 - 4*A*r0^2*r1*s^2*t - 4*A*r0^2*t*x0^2 - 2*p0^4*p1^2*r0*s*x0^2 - 4*p0^4*p1*r0*r2*s*t*x0 - 2*p0^4*r0*r2^2*s*t^2 - 4*p0^3*p1^2*r0^2*s^2*x0 + 4*p0^3*p1*p2*r0^2*s*t*x0 - 4*p0^3*p1*r0^2*r2*s^2*t + 8*p0^3*p1*r0^2*s*x0^2 + 4*p0^3*p2*r0^2*r2*s*t^2 + 8*p0^3*r0^2*r2*s*t*x0 - 2*p0^2*p1^2*r0^3*s^3 + 4*p0^2*p1*p2*r0^3*s^2*t + 16*p0^2*p1*r0^3*s^2*x0 - 2*p0^2*p2^2*r0^3*s*t^2 - 8*p0^2*p2*r0^3*s*t*x0 + 8*p0^2*r0^3*r2*s^2*t - 8*p0^2*r0^3*s*x0^2 + 8*p0*p1*r0^4*s^3 - 8*p0*p2*r0^4*s^2*t - 16*p0*r0^4*s^2*x0 - 8*r0^5*s^3)) * hA + A^3 * hC
      field_simp
      try ring
    · linear_combination (norm := skip) (-(2*r0*s/(A*t))) * hA
      field_simp
      try ring
    · linear_combination (norm := skip) (-((A*p0*p1*t*x0 + 2*A*p0*r0*s^2 + A*p0*r2*t^2 - A*p2*r0*t^2 - 2*A*r0*t*x0 + 2*p0^3*p1*r0*s*x0 + 2*p0^3*r0*r2*s*t + 2*p0^2*p1*r0^2*s^2 - 2*p0^2*p2*r0^2*s*t - 4*p0^2*r0^2*s*x0 - 4*p0*r0^3*s^2)/(A^2*t^2))) * hA
      field_simp
      try ring
    · linear_combination (norm := skip) (-((-A^2*s*t - A*p0^2*p1*t*x0 - 2*A*p0^2*r0*s^2 - A*p0^2*r2*t^2 + A*p0*p1*r0*s*t + A*p0*p2*r0*t^2 + 2*A*p0*r0*t*x0 - 2*A*r0^2*s*t - 2*p0^4*p1*r0*s*x0 - 2*p0^4*r0*r2*s*t - 2*p0^3*p1*r0^2*s^2 + 2*p0^3*p2*r0^2*s*t + 4*p0^3*r0^2*s*x0 + 4*p0^2*r0^3*s^2)/(A*t))) * hA
      field_simp
      try ring
    · linear_combination (norm := skip) (-(-A*t - 2*p0^2*r0*s)) * hA
      field_simp
      try ring
    · linear_combination (norm := skip) (-((-A^2*t^2*x0 - 4*A*p0^2*r0*s*t*x0 + A*p0*p1*r0*t^2*x0 + 2*A*p0*r0^2*s^2*t - 2*A*p0*r0*r1*s*t^2 + A*p0*r0*r2*t^3 + A*p1*r0^2*s*t^2 - A*p2*r0^2*t^3 - 2*A*r0^2*t^2*x0 - 4*p0^4*r0^2*s^2*x0 + 2*p0^3*p1*r0^2*s*t*x0 - 4*p0^3*r0^3*s^3 - 4*p0^3*r0^2*r1*s^2*t + 2*p0^3*r0^2*r2*s*t^2 + 6*p0^2*p1*r0^3*s^2*t - 2*p0^2*p2*r0^3*s*t^2 - 4*p0^2*r0^3*s*t*x0 - 8*p0*r0^4*s^2*t)/(A*t^2))) * hA
      field_simp
      try ring
