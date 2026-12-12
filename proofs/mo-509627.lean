import OMAStatements.S_mo_509627

namespace OMA

open OMA.S_mo_509627

private lemma four_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h : (4 : K) = 2 * 2 := by ring
  rw [h]
  exact mul_ne_zero h2 h2

private lemma algMul_comm {K : Type*} [Field K] (x y : K) (u v : CubicAlg K) :
    algMul x y u v = algMul x y v u := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  simp only [algMul, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algMul_assoc {K : Type*} [Field K] (x y : K) (u v w : CubicAlg K) :
    algMul x y (algMul x y u v) w = algMul x y u (algMul x y v w) := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  rcases w with ⟨w0, w1, w2⟩
  simp only [algMul, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algAdd_assoc {K : Type*} [CommRing K] (u v w : CubicAlg K) :
    algAdd (algAdd u v) w = algAdd u (algAdd v w) := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  rcases w with ⟨w0, w1, w2⟩
  simp only [algAdd, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algAdd_comm {K : Type*} [CommRing K] (u v : CubicAlg K) :
    algAdd u v = algAdd v u := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  simp only [algAdd, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algMul_add {K : Type*} [Field K] (x y : K) (u v w : CubicAlg K) :
    algMul x y u (algAdd v w) = algAdd (algMul x y u v) (algMul x y u w) := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  rcases w with ⟨w0, w1, w2⟩
  simp only [algMul, algAdd, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algAdd_mul {K : Type*} [Field K] (x y : K) (u v w : CubicAlg K) :
    algMul x y (algAdd u v) w = algAdd (algMul x y u w) (algMul x y v w) := by
  rw [algMul_comm, algMul_add, algMul_comm x y w u, algMul_comm x y w v]

private lemma algMul_one_left {K : Type*} [Field K] (x y : K) (u : CubicAlg K) :
    algMul x y (algScalar 1) u = u := by
  rcases u with ⟨u0, u1, u2⟩
  simp only [algMul, algScalar, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algMul_scalar_scalar {K : Type*} [Field K] (x y c d : K) :
    algMul x y (algScalar c) (algScalar d) = algScalar (c * d) := by
  simp only [algMul, algScalar, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algSigma_add {K : Type*} [Field K] (x y : K) (u v : CubicAlg K) :
    algSigma x y (algAdd u v) = algAdd (algSigma x y u) (algSigma x y v) := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  simp only [algSigma, algAdd, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algSigma_scalar {K : Type*} [Field K] (x y c : K) :
    algSigma x y (algScalar c) = algScalar c := by
  simp only [algSigma, algScalar, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algSigma_scalar_mul {K : Type*} [Field K] (x y c : K) (u : CubicAlg K) :
    algSigma x y (algMul x y (algScalar c) u) = algMul x y (algScalar c) (algSigma x y u) := by
  rcases u with ⟨u0, u1, u2⟩
  simp only [algSigma, algMul, algScalar, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algGen_sq {K : Type*} [Field K] (x y : K) :
    algMul x y algGen algGen = ⟨0, 0, 1⟩ := by
  simp only [algMul, algGen, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algGen_cube {K : Type*} [Field K] (x y : K) :
    algMul x y algGen ⟨0, 0, 1⟩ = ⟨normForm x y * x / 4, 3 * normForm x y / 4, 0⟩ := by
  simp only [algMul, algGen, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma alg_decomp {K : Type*} [Field K] (x y : K) (u : CubicAlg K) :
    u = algAdd (algScalar u.a0)
          (algAdd (algMul x y (algScalar u.a1) algGen)
            (algMul x y (algScalar u.a2) (algMul x y algGen algGen))) := by
  rcases u with ⟨u0, u1, u2⟩
  simp only [algAdd, algMul, algScalar, algGen, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma eq_of_mul_clear {K : Type*} [Field K] {d : K} (hd : d ≠ 0) {a b : K}
    (h : a * d = b * d) : a = b :=
  mul_right_cancel₀ hd h

private lemma algSigma_gen_sq {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    algSigma x y (algMul x y algGen algGen) =
      algMul x y (algSigma x y algGen) (algSigma x y algGen) := by
  rw [algGen_sq]
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4y : 4 * y ≠ 0 := mul_ne_zero h4 hy
  have hd : (4 * y) * (4 * y) ≠ 0 := mul_ne_zero h4y h4y
  have h_inv_y : y⁻¹ * (4 * y) = 4 := by
    calc y⁻¹ * (4 * y) = 4 * (y⁻¹ * y) := by ring
      _ = 4 * 1 := by rw [inv_mul_cancel₀ hy]
      _ = 4 := mul_one 4
  have h_inv_2y : (2 * y)⁻¹ * (4 * y) = 2 := by
    calc (2 * y)⁻¹ * (4 * y) = 2 * ((2 * y)⁻¹ * (2 * y)) := by ring
      _ = 2 * 1 := by rw [inv_mul_cancel₀ h2y]
      _ = 2 := mul_one 2
  have h_inv_4y : (4 * y)⁻¹ * (4 * y) = 1 := inv_mul_cancel₀ h4y
  have h_inv_4 : (4 : K)⁻¹ * 4 = 1 := inv_mul_cancel₀ h4
  simp only [algSigma, algMul, algGen, normForm, CubicAlg.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply eq_of_mul_clear (mul_ne_zero hd h4)
    simp only [div_eq_mul_inv]
    calc
      (0 - 0 * (x ^ 2 + 3 * y ^ 2) * (2 * y)⁻¹ + 1 * (x ^ 2 + 3 * y ^ 2) * (3 * y - x) * (4 * y)⁻¹) *
        (4 * y * (4 * y) * 4)
          = (x ^ 2 + 3 * y ^ 2) * (3 * y - x) * ((4 * y)⁻¹ * (4 * y)) * (4 * y * 4) := by ring
      _ = (x ^ 2 + 3 * y ^ 2) * (3 * y - x) * 1 * (4 * y * 4) := by rw [h_inv_4y]
      _ = (-(x ^ 2 + 3 * y ^ 2) * 2) ^ 2 * 4 +
            2 * (-(x + y) * 2 * 4) * ((x ^ 2 + 3 * y ^ 2) * x * 1) := by ring
      _ = (-(x ^ 2 + 3 * y ^ 2) * ((2 * y)⁻¹ * (4 * y))) ^ 2 * 4 +
            2 * (-(x + y) * ((2 * y)⁻¹ * (4 * y)) * (y⁻¹ * (4 * y))) *
              ((x ^ 2 + 3 * y ^ 2) * x * ((4 : K)⁻¹ * 4)) := by
            rw [h_inv_2y, h_inv_y, h_inv_4]
      _ = ((0 - 1 * (x ^ 2 + 3 * y ^ 2) * (2 * y)⁻¹ + 0 * (x ^ 2 + 3 * y ^ 2) * (3 * y - x) * (4 * y)⁻¹) *
            (0 - 1 * (x ^ 2 + 3 * y ^ 2) * (2 * y)⁻¹ + 0 * (x ^ 2 + 3 * y ^ 2) * (3 * y - x) * (4 * y)⁻¹) +
            ((-1 * (x + y) * (2 * y)⁻¹ - 0 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹) *
              (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) *
              (-1 * (x + y) * (2 * y)⁻¹ - 0 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹)) *
            ((x ^ 2 + 3 * y ^ 2) * x * (4 : K)⁻¹)) * (4 * y * (4 * y) * 4) := by ring
  · apply eq_of_mul_clear (mul_ne_zero hd h4)
    simp only [div_eq_mul_inv]
    calc
      (-0 * (x + y) * (2 * y)⁻¹ - 1 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹) * (4 * y * (4 * y) * 4)
          = -(x ^ 2 + 3 * y ^ 2) * ((4 * y)⁻¹ * (4 * y)) * (4 * y * 4) := by ring
      _ = -(x ^ 2 + 3 * y ^ 2) * 1 * (4 * y * 4) := by rw [h_inv_4y]
      _ = 2 * (-(x ^ 2 + 3 * y ^ 2) * 2) * (-(x + y) * 2) * 4 +
            2 * (-(x + y) * 2 * 4) * (3 * (x ^ 2 + 3 * y ^ 2) * 1) +
            4 ^ 2 * ((x ^ 2 + 3 * y ^ 2) * x * 1) := by ring
      _ = 2 * (-(x ^ 2 + 3 * y ^ 2) * ((2 * y)⁻¹ * (4 * y))) * (-(x + y) * ((2 * y)⁻¹ * (4 * y))) * 4 +
            2 * (-(x + y) * ((2 * y)⁻¹ * (4 * y)) * (y⁻¹ * (4 * y))) * (3 * (x ^ 2 + 3 * y ^ 2) * ((4 : K)⁻¹ * 4)) +
            (y⁻¹ * (4 * y)) ^ 2 * ((x ^ 2 + 3 * y ^ 2) * x * ((4 : K)⁻¹ * 4)) := by
            rw [h_inv_2y, h_inv_y, h_inv_4]
      _ = ((0 - 1 * (x ^ 2 + 3 * y ^ 2) * (2 * y)⁻¹ + 0 * (x ^ 2 + 3 * y ^ 2) * (3 * y - x) * (4 * y)⁻¹) *
            (-1 * (x + y) * (2 * y)⁻¹ - 0 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹) +
            (-1 * (x + y) * (2 * y)⁻¹ - 0 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹) *
            (0 - 1 * (x ^ 2 + 3 * y ^ 2) * (2 * y)⁻¹ + 0 * (x ^ 2 + 3 * y ^ 2) * (3 * y - x) * (4 * y)⁻¹) +
            ((-1 * (x + y) * (2 * y)⁻¹ - 0 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹) *
              (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) *
              (-1 * (x + y) * (2 * y)⁻¹ - 0 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹)) *
            (3 * (x ^ 2 + 3 * y ^ 2) * (4 : K)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) *
            ((x ^ 2 + 3 * y ^ 2) * x * (4 : K)⁻¹)) * (4 * y * (4 * y) * 4) := by ring
  · apply eq_of_mul_clear (mul_ne_zero hd h4)
    simp only [div_eq_mul_inv]
    calc
      (0 * y⁻¹ + 1 * (x - y) * (2 * y)⁻¹) * (4 * y * (4 * y) * 4)
          = (x - y) * ((2 * y)⁻¹ * (4 * y)) * (4 * y * 4) := by ring
      _ = (x - y) * 2 * (4 * y * 4) := by rw [h_inv_2y]
      _ = 2 * (-(x ^ 2 + 3 * y ^ 2) * 2) * 4 * 4 + (-(x + y) * 2) ^ 2 * 4 +
            4 ^ 2 * (3 * (x ^ 2 + 3 * y ^ 2) * 1) := by ring
      _ = 2 * (-(x ^ 2 + 3 * y ^ 2) * ((2 * y)⁻¹ * (4 * y))) * (y⁻¹ * (4 * y)) * 4 +
            (-(x + y) * ((2 * y)⁻¹ * (4 * y))) ^ 2 * 4 +
            (y⁻¹ * (4 * y)) ^ 2 * (3 * (x ^ 2 + 3 * y ^ 2) * ((4 : K)⁻¹ * 4)) := by
            rw [h_inv_2y, h_inv_y, h_inv_4]
      _ = ((0 - 1 * (x ^ 2 + 3 * y ^ 2) * (2 * y)⁻¹ + 0 * (x ^ 2 + 3 * y ^ 2) * (3 * y - x) * (4 * y)⁻¹) *
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) +
            (-1 * (x + y) * (2 * y)⁻¹ - 0 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹) *
            (-1 * (x + y) * (2 * y)⁻¹ - 0 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) *
            (0 - 1 * (x ^ 2 + 3 * y ^ 2) * (2 * y)⁻¹ + 0 * (x ^ 2 + 3 * y ^ 2) * (3 * y - x) * (4 * y)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) *
            (3 * (x ^ 2 + 3 * y ^ 2) * (4 : K)⁻¹)) * (4 * y * (4 * y) * 4) := by ring

private lemma algSigma_gen_cube {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    algSigma x y (algMul x y algGen (algMul x y algGen algGen)) =
      algMul x y (algSigma x y algGen) (algSigma x y (algMul x y algGen algGen)) := by
  rw [algGen_sq, algGen_cube]
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4y : 4 * y ≠ 0 := mul_ne_zero h4 hy
  have hd : (4 * y) * (4 * y) ≠ 0 := mul_ne_zero h4y h4y
  have h_inv_y : y⁻¹ * (4 * y) = 4 := by
    calc y⁻¹ * (4 * y) = 4 * (y⁻¹ * y) := by ring
      _ = 4 * 1 := by rw [inv_mul_cancel₀ hy]
      _ = 4 := mul_one 4
  have h_inv_2y : (2 * y)⁻¹ * (4 * y) = 2 := by
    calc (2 * y)⁻¹ * (4 * y) = 2 * ((2 * y)⁻¹ * (2 * y)) := by ring
      _ = 2 * 1 := by rw [inv_mul_cancel₀ h2y]
      _ = 2 := mul_one 2
  have h_inv_4y : (4 * y)⁻¹ * (4 * y) = 1 := inv_mul_cancel₀ h4y
  have h_inv_4 : (4 : K)⁻¹ * 4 = 1 := inv_mul_cancel₀ h4
  set N : K := x ^ 2 + 3 * y ^ 2
  simp only [algSigma, algMul, algGen, normForm, CubicAlg.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply eq_of_mul_clear (mul_ne_zero hd h4)
    simp only [div_eq_mul_inv]
    calc
      (N * x * (4 : K)⁻¹ - 3 * N * (4 : K)⁻¹ * N * (2 * y)⁻¹ +
        0 * N * (3 * y - x) * (4 * y)⁻¹) * (4 * y * (4 * y) * 4)
          = N * x * ((4 : K)⁻¹ * 4) * (4 * y * (4 * y)) -
            3 * N * ((4 : K)⁻¹ * 4) * N * ((2 * y)⁻¹ * (4 * y)) * (4 * y) := by ring
      _ = N * x * 1 * (4 * y * (4 * y)) - 3 * N * 1 * N * 2 * (4 * y) := by
            rw [h_inv_4, h_inv_2y]
      _ = (-(N * 2)) * (N * (3 * y - x) * 1) * 4 +
            (-(x + y) * 2 * ((x - y) * 2) + 4 * (-N * 1)) * (N * x * 1) := by
            simp only [N]; ring
      _ = (-(N * ((2 * y)⁻¹ * (4 * y)))) * (N * (3 * y - x) * ((4 * y)⁻¹ * (4 * y))) * 4 +
            (-(x + y) * ((2 * y)⁻¹ * (4 * y)) * ((x - y) * ((2 * y)⁻¹ * (4 * y))) +
              (y⁻¹ * (4 * y)) * (-N * ((4 * y)⁻¹ * (4 * y)))) * (N * x * ((4 : K)⁻¹ * 4)) := by
            rw [h_inv_2y, h_inv_4y, h_inv_y, h_inv_4]
      _ = ((0 - 1 * N * (2 * y)⁻¹ + 0 * N * (3 * y - x) * (4 * y)⁻¹) *
            (0 - 0 * N * (2 * y)⁻¹ + 1 * N * (3 * y - x) * (4 * y)⁻¹) +
            ((-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) *
              (0 * y⁻¹ + 1 * (x - y) * (2 * y)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) *
              (-0 * (x + y) * (2 * y)⁻¹ - 1 * N * (4 * y)⁻¹)) *
            (N * x * (4 : K)⁻¹)) * (4 * y * (4 * y) * 4) := by ring
  · apply eq_of_mul_clear (mul_ne_zero hd h4)
    simp only [div_eq_mul_inv]
    calc
      (-(3 * N * (4 : K)⁻¹) * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) * (4 * y * (4 * y) * 4)
          = -(3 * N * ((4 : K)⁻¹ * 4)) * (x + y) * ((2 * y)⁻¹ * (4 * y)) * (4 * y) := by ring
      _ = -(3 * N * 1) * (x + y) * 2 * (4 * y) := by rw [h_inv_4, h_inv_2y]
      _ = (-(N * 2) * (-N * 1) + (-(x + y) * 2) * (N * (3 * y - x) * 1)) * 4 +
            ((-(x + y) * 2) * ((x - y) * 2) + 4 * (-N * 1)) * (3 * N * 1) +
            4 * ((x - y) * 2) * (N * x * 1) := by
            simp only [N]; ring
      _ = (-(N * ((2 * y)⁻¹ * (4 * y))) * (-N * ((4 * y)⁻¹ * (4 * y))) +
            (-(x + y) * ((2 * y)⁻¹ * (4 * y))) * (N * (3 * y - x) * ((4 * y)⁻¹ * (4 * y)))) * 4 +
            ((-(x + y) * ((2 * y)⁻¹ * (4 * y))) * ((x - y) * ((2 * y)⁻¹ * (4 * y))) +
              (y⁻¹ * (4 * y)) * (-N * ((4 * y)⁻¹ * (4 * y)))) * (3 * N * ((4 : K)⁻¹ * 4)) +
            (y⁻¹ * (4 * y)) * ((x - y) * ((2 * y)⁻¹ * (4 * y))) * (N * x * ((4 : K)⁻¹ * 4)) := by
            rw [h_inv_2y, h_inv_4y, h_inv_y, h_inv_4]
      _ = ((0 - 1 * N * (2 * y)⁻¹ + 0 * N * (3 * y - x) * (4 * y)⁻¹) *
            (-0 * (x + y) * (2 * y)⁻¹ - 1 * N * (4 * y)⁻¹) +
            (-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) *
            (0 - 0 * N * (2 * y)⁻¹ + 1 * N * (3 * y - x) * (4 * y)⁻¹) +
            ((-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) *
              (0 * y⁻¹ + 1 * (x - y) * (2 * y)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) *
              (-0 * (x + y) * (2 * y)⁻¹ - 1 * N * (4 * y)⁻¹)) *
            (3 * N * (4 : K)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * (0 * y⁻¹ + 1 * (x - y) * (2 * y)⁻¹) *
            (N * x * (4 : K)⁻¹)) * (4 * y * (4 * y) * 4) := by ring
  · apply eq_of_mul_clear (mul_ne_zero hd h4)
    simp only [div_eq_mul_inv]
    calc
      (3 * N * (4 : K)⁻¹ * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * (4 * y * (4 * y) * 4)
          = 3 * N * ((4 : K)⁻¹ * 4) * (y⁻¹ * (4 * y)) * (4 * y) := by ring
      _ = 3 * N * 1 * 4 * (4 * y) := by rw [h_inv_4, h_inv_y]
      _ = (-(N * 2) * ((x - y) * 2) + (-(x + y) * 2) * (-N * 1) + 4 * (N * (3 * y - x) * 1)) * 4 +
            4 * ((x - y) * 2) * (3 * N * 1) := by
            simp only [N]; ring
      _ = (-(N * ((2 * y)⁻¹ * (4 * y))) * ((x - y) * ((2 * y)⁻¹ * (4 * y))) +
            (-(x + y) * ((2 * y)⁻¹ * (4 * y))) * (-N * ((4 * y)⁻¹ * (4 * y))) +
            (y⁻¹ * (4 * y)) * (N * (3 * y - x) * ((4 * y)⁻¹ * (4 * y)))) * 4 +
            (y⁻¹ * (4 * y)) * ((x - y) * ((2 * y)⁻¹ * (4 * y))) * (3 * N * ((4 : K)⁻¹ * 4)) := by
            rw [h_inv_2y, h_inv_4y, h_inv_y, h_inv_4]
      _ = ((0 - 1 * N * (2 * y)⁻¹ + 0 * N * (3 * y - x) * (4 * y)⁻¹) *
            (0 * y⁻¹ + 1 * (x - y) * (2 * y)⁻¹) +
            (-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) *
            (-0 * (x + y) * (2 * y)⁻¹ - 1 * N * (4 * y)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) *
            (0 - 0 * N * (2 * y)⁻¹ + 1 * N * (3 * y - x) * (4 * y)⁻¹) +
            (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * (0 * y⁻¹ + 1 * (x - y) * (2 * y)⁻¹) *
            (3 * N * (4 : K)⁻¹)) * (4 * y * (4 * y) * 4) := by ring

private lemma algSigma_mul {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u v : CubicAlg K) :
    algSigma x y (algMul x y u v) = algMul x y (algSigma x y u) (algSigma x y v) := by
  have hsq := algSigma_gen_sq x y h2 hy
  have hcub := algSigma_gen_cube x y h2 hy
  have hmul_t : ∀ w : CubicAlg K,
      algSigma x y (algMul x y algGen w) = algMul x y (algSigma x y algGen) (algSigma x y w) := by
    intro w
    conv_lhs => rw [alg_decomp x y w]
    conv_rhs => rw [alg_decomp x y w]
    simp only [algMul_add, algSigma_add, algSigma_scalar, algSigma_scalar_mul]
    have h0 : algSigma x y (algMul x y algGen (algScalar w.a0)) =
        algMul x y (algSigma x y algGen) (algScalar w.a0) := by
      rw [algMul_comm x y algGen (algScalar w.a0), algSigma_scalar_mul,
        algMul_comm x y (algScalar w.a0) (algSigma x y algGen)]
    have h1 : algSigma x y (algMul x y algGen (algMul x y (algScalar w.a1) algGen)) =
        algMul x y (algSigma x y algGen) (algMul x y (algScalar w.a1) (algSigma x y algGen)) := by
      rw [← algMul_assoc, algMul_comm x y algGen (algScalar w.a1), algMul_assoc,
        algSigma_scalar_mul, hsq, ← algMul_assoc,
        algMul_comm x y (algMul x y (algScalar w.a1) (algSigma x y algGen)) (algSigma x y algGen)]
    have h2' : algSigma x y (algMul x y algGen (algMul x y (algScalar w.a2) (algMul x y algGen algGen))) =
        algMul x y (algSigma x y algGen)
          (algMul x y (algScalar w.a2) (algMul x y (algSigma x y algGen) (algSigma x y algGen))) := by
      rw [← algMul_assoc, algMul_comm x y algGen (algScalar w.a2), algMul_assoc,
        algSigma_scalar_mul, hcub, hsq, ← algMul_assoc,
        algMul_comm x y (algScalar w.a2), algMul_assoc]
    rw [h0, h1, h2', hsq]
  conv_lhs => rw [alg_decomp x y u]
  conv_rhs => rw [alg_decomp x y u]
  simp only [algAdd_mul, algSigma_add, algSigma_scalar, algSigma_scalar_mul, algMul_assoc, hmul_t]

private lemma algSigma_sq_gen {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    algSigma x y (algSigma x y algGen) =
      ⟨normForm x y / (2 * y), (x - y) / (2 * y), -1 / y⟩ := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4y : 4 * y ≠ 0 := mul_ne_zero h4 hy
  have hd : (4 * y) * (4 * y) ≠ 0 := mul_ne_zero h4y h4y
  have h_inv_y : y⁻¹ * (4 * y) = 4 := by
    calc y⁻¹ * (4 * y) = 4 * (y⁻¹ * y) := by ring
      _ = 4 * 1 := by rw [inv_mul_cancel₀ hy]
      _ = 4 := mul_one 4
  have h_inv_2y : (2 * y)⁻¹ * (4 * y) = 2 := by
    calc (2 * y)⁻¹ * (4 * y) = 2 * ((2 * y)⁻¹ * (2 * y)) := by ring
      _ = 2 * 1 := by rw [inv_mul_cancel₀ h2y]
      _ = 2 := mul_one 2
  have h_inv_4y : (4 * y)⁻¹ * (4 * y) = 1 := inv_mul_cancel₀ h4y
  set N : K := x ^ 2 + 3 * y ^ 2
  simp only [algSigma, algGen, normForm, CubicAlg.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply eq_of_mul_clear hd
    simp only [div_eq_mul_inv]
    calc
      (0 - 1 * N * (2 * y)⁻¹ + 0 * N * (3 * y - x) * (4 * y)⁻¹ -
        (-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) * N * (2 * y)⁻¹ +
        (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * N * (3 * y - x) * (4 * y)⁻¹) * (4 * y * (4 * y))
          = -N * ((2 * y)⁻¹ * (4 * y)) * (4 * y) +
            (x + y) * ((2 * y)⁻¹ * (4 * y)) * N * ((2 * y)⁻¹ * (4 * y)) +
            (y⁻¹ * (4 * y)) * N * (3 * y - x) * ((4 * y)⁻¹ * (4 * y)) := by ring
      _ = -N * 2 * (4 * y) + (x + y) * 2 * N * 2 + 4 * N * (3 * y - x) * 1 := by
            rw [h_inv_2y, h_inv_y, h_inv_4y]
      _ = N * 2 * (4 * y) := by ring
      _ = N * ((2 * y)⁻¹ * (4 * y)) * (4 * y) := by rw [h_inv_2y]
      _ = N * (2 * y)⁻¹ * (4 * y * (4 * y)) := by ring
  · apply eq_of_mul_clear hd
    simp only [div_eq_mul_inv]
    calc
      (-(-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) * (x + y) * (2 * y)⁻¹ -
        (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * N * (4 * y)⁻¹) * (4 * y * (4 * y))
          = (x + y) * ((2 * y)⁻¹ * (4 * y)) * (x + y) * ((2 * y)⁻¹ * (4 * y)) -
            (y⁻¹ * (4 * y)) * N * ((4 * y)⁻¹ * (4 * y)) := by ring
      _ = (x + y) * 2 * (x + y) * 2 - 4 * N * 1 := by rw [h_inv_2y, h_inv_y, h_inv_4y]
      _ = (x - y) * 2 * (4 * y) := by simp only [N]; ring
      _ = (x - y) * ((2 * y)⁻¹ * (4 * y)) * (4 * y) := by rw [h_inv_2y]
      _ = (x - y) * (2 * y)⁻¹ * (4 * y * (4 * y)) := by ring
  · apply eq_of_mul_clear hd
    simp only [div_eq_mul_inv]
    calc
      ((-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) * y⁻¹ +
        (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * (x - y) * (2 * y)⁻¹) * (4 * y * (4 * y))
          = -(x + y) * ((2 * y)⁻¹ * (4 * y)) * (y⁻¹ * (4 * y)) +
            (y⁻¹ * (4 * y)) * (x - y) * ((2 * y)⁻¹ * (4 * y)) := by ring
      _ = -(x + y) * 2 * 4 + 4 * (x - y) * 2 := by rw [h_inv_2y, h_inv_y]
      _ = -4 * (4 * y) := by ring
      _ = -(y⁻¹ * (4 * y)) * (4 * y) := by rw [h_inv_y]
      _ = -1 * y⁻¹ * (4 * y * (4 * y)) := by ring

private lemma algSigma_cubed_gen {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    algSigma x y (algSigma x y (algSigma x y algGen)) = algGen := by
  rw [algSigma_sq_gen x y h2 hy]
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4y : 4 * y ≠ 0 := mul_ne_zero h4 hy
  have hd : (4 * y) * (4 * y) ≠ 0 := mul_ne_zero h4y h4y
  have h_inv_y : y⁻¹ * (4 * y) = 4 := by
    calc y⁻¹ * (4 * y) = 4 * (y⁻¹ * y) := by ring
      _ = 4 * 1 := by rw [inv_mul_cancel₀ hy]
      _ = 4 := mul_one 4
  have h_inv_2y : (2 * y)⁻¹ * (4 * y) = 2 := by
    calc (2 * y)⁻¹ * (4 * y) = 2 * ((2 * y)⁻¹ * (2 * y)) := by ring
      _ = 2 * 1 := by rw [inv_mul_cancel₀ h2y]
      _ = 2 := mul_one 2
  have h_inv_4y : (4 * y)⁻¹ * (4 * y) = 1 := inv_mul_cancel₀ h4y
  set N : K := x ^ 2 + 3 * y ^ 2
  simp only [algSigma, algGen, normForm, CubicAlg.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply eq_of_mul_clear hd
    simp only [div_eq_mul_inv]
    calc
      (N * (2 * y)⁻¹ - (x - y) * (2 * y)⁻¹ * N * (2 * y)⁻¹ +
        -1 * y⁻¹ * N * (3 * y - x) * (4 * y)⁻¹) * (4 * y * (4 * y))
          = N * ((2 * y)⁻¹ * (4 * y)) * (4 * y) -
            (x - y) * ((2 * y)⁻¹ * (4 * y)) * N * ((2 * y)⁻¹ * (4 * y)) -
            (y⁻¹ * (4 * y)) * N * (3 * y - x) * ((4 * y)⁻¹ * (4 * y)) := by ring
      _ = N * 2 * (4 * y) - (x - y) * 2 * N * 2 - 4 * N * (3 * y - x) * 1 := by
            rw [h_inv_2y, h_inv_y, h_inv_4y]
      _ = 0 * (4 * y * (4 * y)) := by ring
  · apply eq_of_mul_clear hd
    simp only [div_eq_mul_inv]
    calc
      (-((x - y) * (2 * y)⁻¹) * (x + y) * (2 * y)⁻¹ - -1 * y⁻¹ * N * (4 * y)⁻¹) * (4 * y * (4 * y))
          = -(x - y) * ((2 * y)⁻¹ * (4 * y)) * (x + y) * ((2 * y)⁻¹ * (4 * y)) +
            (y⁻¹ * (4 * y)) * N * ((4 * y)⁻¹ * (4 * y)) := by ring
      _ = -(x - y) * 2 * (x + y) * 2 + 4 * N * 1 := by rw [h_inv_2y, h_inv_y, h_inv_4y]
      _ = 1 * (4 * y * (4 * y)) := by simp only [N]; ring
  · apply eq_of_mul_clear hd
    simp only [div_eq_mul_inv]
    calc
      ((x - y) * (2 * y)⁻¹ * y⁻¹ + -1 * y⁻¹ * (x - y) * (2 * y)⁻¹) * (4 * y * (4 * y))
          = 0 * (4 * y * (4 * y)) := by ring

private lemma algSigma_cubed {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y (algSigma x y (algSigma x y u)) = u := by
  have hm := algSigma_mul x y h2 hy
  have hg := algSigma_cubed_gen x y h2 hy
  conv_lhs => rw [alg_decomp x y u]
  conv_rhs => rw [alg_decomp x y u]
  simp only [algSigma_add, hm, algSigma_scalar, hg]

private lemma algTrace_algGen {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    algTrace x y algGen = algScalar 0 := by
  unfold algTrace
  rw [algSigma_sq_gen x y h2 hy]
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  simp only [algAdd, algSigma, algGen, algScalar, normForm, CubicAlg.mk.injEq]
  refine ⟨by ring, ?_, by ring⟩
  apply eq_of_mul_clear h2y
  simp only [div_eq_mul_inv]
  calc
    (1 + (-1 * (x + y) * (2 * y)⁻¹ - 0 * (x ^ 2 + 3 * y ^ 2) * (4 * y)⁻¹ +
      (x - y) * (2 * y)⁻¹)) * (2 * y)
        = 2 * y + (-2 * y) * ((2 * y)⁻¹ * (2 * y)) := by ring
    _ = 2 * y + (-2 * y) * 1 := by rw [inv_mul_cancel₀ h2y]
    _ = 0 * (2 * y) := by ring

private lemma algNorm_algGen {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    algNorm x y algGen = algScalar (normForm x y * x / 4) := by
  unfold algNorm
  rw [algSigma_sq_gen x y h2 hy]
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4y : 4 * y ≠ 0 := mul_ne_zero h4 hy
  have hd : (4 * y) * (4 * y) ≠ 0 := mul_ne_zero h4y h4y
  have h_inv_y : y⁻¹ * (4 * y) = 4 := by
    calc y⁻¹ * (4 * y) = 4 * (y⁻¹ * y) := by ring
      _ = 4 * 1 := by rw [inv_mul_cancel₀ hy]
      _ = 4 := mul_one 4
  have h_inv_2y : (2 * y)⁻¹ * (4 * y) = 2 := by
    calc (2 * y)⁻¹ * (4 * y) = 2 * ((2 * y)⁻¹ * (2 * y)) := by ring
      _ = 2 * 1 := by rw [inv_mul_cancel₀ h2y]
      _ = 2 := mul_one 2
  have h_inv_4 : (4 : K)⁻¹ * 4 = 1 := inv_mul_cancel₀ h4
  set N : K := x ^ 2 + 3 * y ^ 2
  have hprod : algMul x y (algSigma x y algGen)
      ⟨normForm x y / (2 * y), (x - y) / (2 * y), -1 / y⟩ =
      ⟨-3 * N / 4, -x * 0, 1⟩ := by
    simp only [algMul, algSigma, algGen, normForm, CubicAlg.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · apply eq_of_mul_clear (mul_ne_zero hd h4)
      simp only [div_eq_mul_inv]
      calc
        ((0 - 1 * N * (2 * y)⁻¹ + 0 * N * (3 * y - x) * (4 * y)⁻¹) * (N * (2 * y)⁻¹) +
          ((-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) * (-1 * y⁻¹) +
          (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * ((x - y) * (2 * y)⁻¹)) * (N * x * (4 : K)⁻¹)) *
          (4 * y * (4 * y) * 4)
            = -(N * ((2 * y)⁻¹ * (4 * y))) * (N * ((2 * y)⁻¹ * (4 * y))) * 4 +
              ((x + y) * ((2 * y)⁻¹ * (4 * y)) * (y⁻¹ * (4 * y)) +
                (y⁻¹ * (4 * y)) * ((x - y) * ((2 * y)⁻¹ * (4 * y)))) * (N * x * ((4 : K)⁻¹ * 4)) := by ring
        _ = -(N * 2) * (N * 2) * 4 + ((x + y) * 2 * 4 + 4 * ((x - y) * 2)) * (N * x * 1) := by
              rw [h_inv_2y, h_inv_y, h_inv_4]
        _ = -3 * N * (4 * y * (4 * y)) := by simp only [N]; ring
        _ = -3 * N * ((4 : K)⁻¹ * 4) * (4 * y * (4 * y)) := by rw [h_inv_4, mul_one]
        _ = -3 * N * (4 : K)⁻¹ * (4 * y * (4 * y) * 4) := by ring
    · apply eq_of_mul_clear (mul_ne_zero hd h4)
      simp only [div_eq_mul_inv]
      calc
        ((0 - 1 * N * (2 * y)⁻¹ + 0 * N * (3 * y - x) * (4 * y)⁻¹) * ((x - y) * (2 * y)⁻¹) +
          (-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) * (N * (2 * y)⁻¹) +
          ((-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) * (-1 * y⁻¹) +
          (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * ((x - y) * (2 * y)⁻¹)) * (3 * N * (4 : K)⁻¹) +
          (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * (-1 * y⁻¹) * (N * x * (4 : K)⁻¹)) *
          (4 * y * (4 * y) * 4)
            = (-(N * ((2 * y)⁻¹ * (4 * y))) * ((x - y) * ((2 * y)⁻¹ * (4 * y))) -
                (x + y) * ((2 * y)⁻¹ * (4 * y)) * (N * ((2 * y)⁻¹ * (4 * y)))) * 4 +
              ((x + y) * ((2 * y)⁻¹ * (4 * y)) * (y⁻¹ * (4 * y)) +
                (y⁻¹ * (4 * y)) * ((x - y) * ((2 * y)⁻¹ * (4 * y)))) * (3 * N * ((4 : K)⁻¹ * 4)) -
              (y⁻¹ * (4 * y)) * (y⁻¹ * (4 * y)) * (N * x * ((4 : K)⁻¹ * 4)) := by ring
        _ = (-(N * 2) * ((x - y) * 2) - (x + y) * 2 * (N * 2)) * 4 +
              ((x + y) * 2 * 4 + 4 * ((x - y) * 2)) * (3 * N * 1) - 4 * 4 * (N * x * 1) := by
              rw [h_inv_2y, h_inv_y, h_inv_4]
        _ = -x * 0 * (4 * y * (4 * y) * 4) := by ring
    · apply eq_of_mul_clear (mul_ne_zero hd h4)
      simp only [div_eq_mul_inv]
      calc
        ((0 - 1 * N * (2 * y)⁻¹ + 0 * N * (3 * y - x) * (4 * y)⁻¹) * (-1 * y⁻¹) +
          (-1 * (x + y) * (2 * y)⁻¹ - 0 * N * (4 * y)⁻¹) * ((x - y) * (2 * y)⁻¹) +
          (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * (N * (2 * y)⁻¹) +
          (1 * y⁻¹ + 0 * (x - y) * (2 * y)⁻¹) * (-1 * y⁻¹) * (3 * N * (4 : K)⁻¹)) *
          (4 * y * (4 * y) * 4)
            = (N * ((2 * y)⁻¹ * (4 * y)) * (y⁻¹ * (4 * y)) -
                (x + y) * ((2 * y)⁻¹ * (4 * y)) * ((x - y) * ((2 * y)⁻¹ * (4 * y))) +
                (y⁻¹ * (4 * y)) * (N * ((2 * y)⁻¹ * (4 * y)))) * 4 -
              (y⁻¹ * (4 * y)) * (y⁻¹ * (4 * y)) * (3 * N * ((4 : K)⁻¹ * 4)) := by ring
        _ = (N * 2 * 4 - (x + y) * 2 * ((x - y) * 2) + 4 * (N * 2)) * 4 - 4 * 4 * (3 * N * 1) := by
              rw [h_inv_2y, h_inv_y, h_inv_4]
        _ = 1 * (4 * y * (4 * y) * 4) := by simp only [N]; ring
  rw [hprod]
  simp only [algMul, algGen, algScalar, normForm, N, CubicAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma algSigma_fixed_iff {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y u = u ↔ ∃ c : K, u = algScalar c := by
  constructor
  · intro h
    rcases u with ⟨u0, u1, u2⟩
    have h4 : (4 : K) ≠ 0 := four_ne_zero h2
    have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
    have h4y : 4 * y ≠ 0 := mul_ne_zero h4 hy
    simp only [algSigma, normForm, CubicAlg.mk.injEq] at h
    rcases h with ⟨_, h1, h2eq⟩
    have e2 : 2 * u1 + u2 * (x - 3 * y) = 0 := by
      have hm := congrArg (· * (2 * y)) h2eq
      simp only [add_mul] at hm
      have hsub : u1 / y * (2 * y) = 2 * u1 := by
        calc u1 / y * (2 * y) = 2 * (u1 / y * y) := by ring
          _ = 2 * u1 := by rw [div_mul_cancel₀ _ hy]
      rw [hsub, div_mul_cancel₀ _ h2y] at hm
      calc 2 * u1 + u2 * (x - 3 * y) = (2 * u1 + u2 * (x - y)) - u2 * (2 * y) := by ring
        _ = u2 * (2 * y) - u2 * (2 * y) := by rw [hm]
        _ = 0 := sub_self _
    have e1 : 2 * u1 * (x + 3 * y) + u2 * (x ^ 2 + 3 * y ^ 2) = 0 := by
      have hm := congrArg (· * (4 * y)) h1
      simp only [sub_mul] at hm
      have hsub : -u1 * (x + y) / (2 * y) * (4 * y) = -2 * u1 * (x + y) := by
        calc -u1 * (x + y) / (2 * y) * (4 * y) = 2 * (-u1 * (x + y) / (2 * y) * (2 * y)) := by ring
          _ = 2 * (-u1 * (x + y)) := by rw [div_mul_cancel₀ _ h2y]
          _ = -2 * u1 * (x + y) := by ring
      rw [hsub, div_mul_cancel₀ _ h4y] at hm
      calc 2 * u1 * (x + 3 * y) + u2 * (x ^ 2 + 3 * y ^ 2)
          = u1 * (4 * y) - (-2 * u1 * (x + y) - u2 * (x ^ 2 + 3 * y ^ 2)) := by ring
        _ = u1 * (4 * y) - u1 * (4 * y) := by rw [hm]
        _ = 0 := sub_self _
    have hu2 : u2 = 0 := by
      have h12 : (12 : K) * y ^ 2 * u2 = 0 := by
        calc (12 : K) * y ^ 2 * u2
            = (2 * u1 * (x + 3 * y) + u2 * (x ^ 2 + 3 * y ^ 2)) -
              (x + 3 * y) * (2 * u1 + u2 * (x - 3 * y)) := by ring
          _ = 0 - (x + 3 * y) * 0 := by rw [e1, e2]
          _ = 0 := by ring
      have h12ne : (12 : K) * y ^ 2 ≠ 0 := by
        have : (12 : K) = 4 * 3 := by ring
        rw [this]
        exact mul_ne_zero (mul_ne_zero h4 h3) (pow_ne_zero 2 hy)
      exact (mul_eq_zero.mp h12).resolve_left h12ne
    have hu1 : u1 = 0 := by
      rw [hu2, zero_mul, add_zero] at e2
      exact (mul_eq_zero.mp e2).resolve_left h2
    exact ⟨u0, by simp [algScalar, hu1, hu2]⟩
  · rintro ⟨c, rfl⟩
    exact algSigma_scalar x y c

private lemma ht90_cocycle {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u w : CubicAlg K)
    (hnorm : algNorm x y u = algScalar 1) :
    ht90Resolvent x y u w = algMul x y u (algSigma x y (ht90Resolvent x y u w)) := by
  have hm := algSigma_mul x y h2 hy
  have h3 := algSigma_cubed x y h2 hy
  unfold ht90Resolvent
  dsimp only
  simp only [algSigma_add, hm, h3, algMul_add]
  set su := algSigma x y u
  set s2u := algSigma x y su
  set sw := algSigma x y w
  set s2w := algSigma x y sw
  have t1 : algMul x y u (algMul x y su sw) = algMul x y (algMul x y u su) sw := by
    rw [algMul_assoc]
  have t2 : algMul x y u (algMul x y (algMul x y su s2u) s2w) =
      algMul x y (algMul x y (algMul x y u su) s2u) s2w := by
    rw [← algMul_assoc, ← algMul_assoc]
  have t3 : algMul x y u (algMul x y (algMul x y (algMul x y su s2u) u) w) = algMul x y u w := by
    have hrot : algMul x y (algMul x y su s2u) u = algScalar 1 := by
      rw [algMul_comm]
      exact hnorm
    rw [hrot, algMul_one_left]
  rw [t1, t2, t3]
  rw [algAdd_comm (algMul x y u w),
    algAdd_comm (algMul x y (algMul x y (algMul x y u su) s2u) s2w), algAdd_assoc,
    algAdd_comm (algMul x y (algMul x y (algMul x y u su) s2u) s2w) (algMul x y u w)]

private lemma algNorm_mul {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u v : CubicAlg K) :
    algNorm x y (algMul x y u v) = algMul x y (algNorm x y u) (algNorm x y v) := by
  have hm := algSigma_mul x y h2 hy
  unfold algNorm
  simp only [hm]
  set su := algSigma x y u
  set sv := algSigma x y v
  set s2u := algSigma x y su
  set s2v := algSigma x y sv
  calc
    algMul x y (algMul x y u v) (algMul x y (algMul x y su sv) (algMul x y s2u s2v))
        = algMul x y u (algMul x y v (algMul x y su (algMul x y sv (algMul x y s2u s2v)))) := by
          simp only [algMul_assoc]
    _ = algMul x y u (algMul x y su (algMul x y s2u (algMul x y v (algMul x y sv s2v)))) := by
          congr 1
          rw [algMul_comm x y v, algMul_assoc]
          congr 1
          calc algMul x y (algMul x y sv (algMul x y s2u s2v)) v
              = algMul x y v (algMul x y sv (algMul x y s2u s2v)) := algMul_comm x y _ v
            _ = algMul x y v (algMul x y sv (algMul x y s2v s2u)) := by rw [algMul_comm x y s2u s2v]
            _ = algMul x y (algMul x y v (algMul x y sv s2v)) s2u := by simp only [algMul_assoc]
            _ = algMul x y s2u (algMul x y v (algMul x y sv s2v)) := algMul_comm x y _ s2u
    _ = algMul x y (algMul x y u (algMul x y su s2u)) (algMul x y v (algMul x y sv s2v)) := by
          simp only [algMul_assoc]

private lemma coboundary_failure {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hy : y ≠ 0)
    (v vInv u w : CubicAlg K)
    (hinv : algMul x y v vInv = algScalar 1)
    (hu : u = algMul x y v (algSigma x y vInv)) :
    ∃ q : K,
      ht90Resolvent x y u w = algMul x y (algScalar q) v ∧
      algNorm x y (ht90Resolvent x y u w) =
        algMul x y (algScalar (q ^ 3)) (algNorm x y v) := by
  have hm := algSigma_mul x y h2 hy
  have hc := algSigma_cubed x y h2 hy
  set sv := algSigma x y v
  set s2v := algSigma x y sv
  set svI := algSigma x y vInv
  set s2vI := algSigma x y svI
  have hinv_s : algMul x y sv svI = algScalar 1 := by
    rw [← hm, hinv, algSigma_scalar]
  have hinv_s2 : algMul x y s2v s2vI = algScalar 1 := by
    rw [← hm, hinv_s, algSigma_scalar]
  set z := algTrace x y (algMul x y vInv (algSigma x y (algSigma x y w)))
  have hz_fix : algSigma x y z = z := by
    unfold z algTrace
    rw [algSigma_add, algSigma_add, hc]
    rw [algAdd_comm (algMul x y vInv (algSigma x y (algSigma x y w))), algAdd_assoc,
      algAdd_comm (algSigma x y (algMul x y vInv (algSigma x y (algSigma x y w))))]
  rcases (algSigma_fixed_iff x y h2 h3 hy z).mp hz_fix with ⟨q, hq⟩
  have hzv : ht90Resolvent x y u w = algMul x y (algScalar q) v := by
    rw [← hq]
    unfold ht90Resolvent z algTrace
    dsimp only
    have hsu : algSigma x y u = algMul x y sv s2vI := by rw [hu, hm]
    have hs2u : algSigma x y (algSigma x y u) = algMul x y s2v vInv := by
      rw [hsu, hm, hc vInv]
    have husu : algMul x y u (algSigma x y u) = algMul x y v s2vI := by
      rw [hsu, hu, algMul_assoc, ← algMul_assoc x y svI sv, algMul_comm x y svI sv, hinv_s,
        algMul_one_left]
    have hN : algMul x y (algMul x y u (algSigma x y u)) (algSigma x y (algSigma x y u)) =
        algScalar 1 := by
      rw [husu, hs2u, algMul_assoc, ← algMul_assoc x y s2vI s2v, algMul_comm x y s2vI s2v, hinv_s2,
        algMul_one_left, hinv]
    rw [hN, husu, algMul_one_left]
    simp only [algAdd_mul, hm, hc]
    have t1 : algMul x y (algMul x y vInv (algSigma x y (algSigma x y w))) v =
        algSigma x y (algSigma x y w) := by
      rw [algMul_comm, ← algMul_assoc, hinv, algMul_one_left]
    have t2 : algMul x y (algMul x y svI w) v = algMul x y u w := by
      rw [hu, algMul_comm x y (algMul x y svI w) v, ← algMul_assoc]
    have t3 : algMul x y (algMul x y s2vI (algSigma x y w)) v =
        algMul x y (algMul x y v s2vI) (algSigma x y w) := by
      rw [algMul_comm x y (algMul x y s2vI (algSigma x y w)) v, ← algMul_assoc]
    rw [t1, t2, t3, algAdd_comm (algSigma x y (algSigma x y w)), algAdd_assoc]
  refine ⟨q, hzv, ?_⟩
  rw [hzv, algNorm_mul x y h2 hy]
  have hNq : algNorm x y (algScalar q) = algScalar (q ^ 3) := by
    unfold algNorm
    rw [algSigma_scalar, algSigma_scalar, algMul_scalar_scalar, algMul_scalar_scalar]
    congr 1
    ring
  rw [hNq]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_509627.main :=
  ⟨fun _ _ x y => by simp only [OMA.S_mo_509627.cubicDisc, OMA.S_mo_509627.normForm]; ring,
   fun _ _ x y h2 hy =>
     ⟨OMA.algSigma_mul x y h2 hy,
      OMA.algSigma_cubed x y h2 hy,
      OMA.algSigma_scalar x y,
      OMA.algTrace_algGen x y h2 hy,
      OMA.algNorm_algGen x y h2 hy⟩,
   fun _ _ x y h2 h3 hy =>
     ⟨OMA.algSigma_fixed_iff x y h2 h3 hy,
      OMA.ht90_cocycle x y h2 hy⟩,
   fun _ _ x y h2 h3 hy v vInv u w hinv hu =>
     OMA.coboundary_failure x y h2 h3 hy v vInv u w hinv hu,
   fun _ _ a b x y =>
     ⟨by simp only [OMA.S_mo_509627.normForm]; ring,
      by simp only [OMA.S_mo_509627.normForm]; ring,
      by simp only [OMA.S_mo_509627.normForm]; ring,
      by simp only [OMA.S_mo_509627.normForm]; ring⟩,
   fun _ _ a b x y h2 ha hb hx hy => by
     by_cases h : a * y + b * x = 0
     · right
       intro h'
       have hsum : (2 : _) * (a * y) = 0 := by
         calc (2 : _) * (a * y) = (a * y + b * x) + (a * y - b * x) := by ring
           _ = 0 + 0 := by rw [h, h']
           _ = 0 := add_zero 0
       exact mul_ne_zero h2 (mul_ne_zero ha hy) hsum
     · exact Or.inl h⟩
