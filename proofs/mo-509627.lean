import OMAStatements.S_mo_509627
import Mathlib

open OMA.S_mo_509627

namespace OMA.P_mo_509627

theorem coords {K : Type*} {u v : CubicAlg K}
    (h0 : u.a0 = v.a0) (h1 : u.a1 = v.a1) (h2 : u.a2 = v.a2) : u = v := by
  cases u
  cases v
  congr

variable {K : Type*} [Field K] (x y : K)

theorem four_ne (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  convert mul_ne_zero h2 h2 using 1 <;> ring

theorem assoc (u v w : CubicAlg K) :
    algMul x y (algMul x y u v) w = algMul x y u (algMul x y v w) := by
  apply coords <;> simp only [algMul] <;> ring

theorem comm (u v : CubicAlg K) : algMul x y u v = algMul x y v u := by
  apply coords <;> simp only [algMul] <;> ring

instance : Std.Associative (algMul x y) := ⟨assoc x y⟩
instance : Std.Commutative (algMul x y) := ⟨comm x y⟩

theorem one_mul (u : CubicAlg K) : algMul x y (algScalar 1) u = u := by
  apply coords <;> simp [algMul, algScalar]

theorem scalar_mul (p q : K) : algMul x y (algScalar p) (algScalar q) = algScalar (p * q) := by
  apply coords <;> simp [algMul, algScalar]

theorem mul_add (u v w : CubicAlg K) :
    algMul x y u (algAdd v w) = algAdd (algMul x y u v) (algMul x y u w) := by
  apply coords <;> simp only [algMul, algAdd] <;> ring

theorem add_cycle (u v w : CubicAlg K) :
    algAdd u (algAdd v w) = algAdd v (algAdd w u) := by
  apply coords <;> simp only [algAdd] <;> ring

theorem sigma_scalar (p : K) : algSigma x y (algScalar p) = algScalar p := by
  apply coords <;> simp [algSigma, algScalar]

theorem sigma_add (u v : CubicAlg K) :
    algSigma x y (algAdd u v) = algAdd (algSigma x y u) (algSigma x y v) := by
  apply coords <;> simp only [algSigma, algAdd, div_eq_mul_inv] <;> ring

set_option maxHeartbeats 2000000 in
theorem sigma_mul (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u v : CubicAlg K) :
    algSigma x y (algMul x y u v) = algMul x y (algSigma x y u) (algSigma x y v) := by
  apply coords <;> simp only [algMul, algSigma, normForm]
    <;> field_simp [h2, hy, four_ne h2] <;> ring

theorem sigma_three (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y (algSigma x y (algSigma x y u)) = u := by
  apply coords <;> simp only [algSigma, normForm]
    <;> field_simp [h2, hy, four_ne h2] <;> ring

theorem fixed (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y u = u ↔ ∃ c : K, u = algScalar c := by
  constructor
  · intro h
    have h1 := congrArg CubicAlg.a1 h
    have h2' := congrArg CubicAlg.a2 h
    simp only [algSigma, normForm] at h1 h2'
    have e1 : 4 * y * u.a1 + 2 * (x + y) * u.a1 + (x ^ 2 + 3 * y ^ 2) * u.a2 = 0 := by
      linear_combination (norm := skip) (-4 * y) * h1
      field_simp [h2, hy, four_ne h2] <;> ring
    have e2 : 2 * u.a1 + (x - 3 * y) * u.a2 = 0 := by
      linear_combination (norm := skip) (2 * y) * h2'
      field_simp [h2, hy] <;> ring
    have e3 : (4 * 3 * y ^ 2) * u.a2 = 0 := by
      linear_combination e1 - (x + 3 * y) * e2
    have z2 := (mul_eq_zero.mp e3).resolve_left (mul_ne_zero (mul_ne_zero (four_ne h2) h3) (pow_ne_zero _ hy))
    have z1 := (mul_eq_zero.mp (show 2 * u.a1 = 0 by simpa [z2] using e2)).resolve_left h2
    exact ⟨u.a0, coords rfl z1 z2⟩
  · rintro ⟨p, rfl⟩
    exact sigma_scalar x y p

theorem cocycle (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u w : CubicAlg K)
    (hu : algNorm x y u = algScalar 1) :
    ht90Resolvent x y u w = algMul x y u (algSigma x y (ht90Resolvent x y u w)) := by
  rw [algNorm] at hu
  simp only [ht90Resolvent, sigma_add, sigma_mul x y h2 hy, sigma_three x y h2 hy, mul_add, ← assoc]
  rw [← assoc] at hu
  simp only [hu, one_mul]
  apply add_cycle

theorem norm_mul (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u v : CubicAlg K) :
    algNorm x y (algMul x y u v) = algMul x y (algNorm x y u) (algNorm x y v) := by
  simp only [algNorm, sigma_mul x y h2 hy]
  ac_rfl

theorem norm_sigma (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algNorm x y (algSigma x y u) = algNorm x y u := by
  simp only [algNorm, sigma_three x y h2 hy]
  ac_rfl

theorem coboundary (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hy : y ≠ 0)
    (v vi u w : CubicAlg K) (hv : algMul x y v vi = algScalar 1)
    (hu : u = algMul x y v (algSigma x y vi)) :
    ∃ q : K, ht90Resolvent x y u w = algMul x y (algScalar q) v ∧
      algNorm x y (ht90Resolvent x y u w) =
        algMul x y (algScalar (q ^ 3)) (algNorm x y v) := by
  have hn : algNorm x y u = algScalar 1 := by
    rw [hu, norm_mul x y h2 hy, norm_sigma x y h2 hy, ← norm_mul x y h2 hy, hv]
    simp [algNorm, sigma_scalar, scalar_mul]
  let c := ht90Resolvent x y u w
  have hc : c = algMul x y u (algSigma x y c) := cocycle x y h2 hy u w hn
  have hf : algSigma x y (algMul x y vi c) = algMul x y vi c := by
    rw [sigma_mul x y h2 hy]
    conv_rhs => rw [hc, hu]
    rw [← assoc, ← assoc, comm x y vi v, hv, one_mul]
  obtain ⟨q, hq⟩ := (fixed x y h2 h3 hy _).mp hf
  have he : c = algMul x y (algScalar q) v := by
    have hh := congrArg (algMul x y v) hq
    rw [← assoc, hv, one_mul, comm x y v] at hh
    exact hh
  refine ⟨q, he, ?_⟩
  change algNorm x y c = _
  rw [he, norm_mul x y h2 hy]
  simp [algNorm, sigma_scalar, scalar_mul, pow_succ, mul_assoc]

end OMA.P_mo_509627

open OMA.P_mo_509627

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_509627.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros
    simp only [cubicDisc, normForm]
    ring
  · intro K _ x y h2 hy
    refine ⟨sigma_mul x y h2 hy, sigma_three x y h2 hy, sigma_scalar x y, ?_, ?_⟩
    all_goals
      apply coords <;> simp only [algTrace, algNorm, algAdd, algMul, algSigma, algGen, algScalar, normForm]
        <;> field_simp [h2, hy, four_ne h2] <;> ring
  · intro K _ x y h2 h3 hy
    exact ⟨fixed x y h2 h3 hy, cocycle x y h2 hy⟩
  · intro K _ x y h2 h3 hy
    exact coboundary x y h2 h3 hy
  · intros
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [normForm] <;> ring
  · intro K _ a b x y h2 ha hb hx hy
    by_contra! h
    have hh : 2 * (a * y) = 0 := by linear_combination h.1 + h.2
    exact (mul_ne_zero h2 (mul_ne_zero ha hy)) hh
