import OMAStatements.S_mo_509627
import Mathlib

-- Problem: mo-509627
-- Upstream: https://mathoverflow.net/questions/509627
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_509627

open OMA.S_mo_509627

private theorem coordinates {K : Type*} {u v : CubicAlg K}
    (h0 : u.a0 = v.a0) (h1 : u.a1 = v.a1) (h2 : u.a2 = v.a2) : u = v := by
  cases u
  cases v
  simp_all

private abbrev cubicSemiring {K : Type*} [Field K] (x y : K) :
    CommSemiring (CubicAlg K) := by
  letI : Zero (CubicAlg K) := ⟨algScalar 0⟩
  letI : One (CubicAlg K) := ⟨algScalar 1⟩
  letI : Add (CubicAlg K) := ⟨algAdd⟩
  letI : Mul (CubicAlg K) := ⟨algMul x y⟩
  exact
    { zero := 0
      one := 1
      add := (· + ·)
      mul := (· * ·)
      natCast n := algScalar (n : K)
      nsmul := nsmulRec
      add_assoc a b c := by
        change algAdd (algAdd a b) c = algAdd a (algAdd b c)
        apply coordinates <;> dsimp [algAdd] <;> ring
      zero_add a := by
        change algAdd (algScalar 0) a = a
        apply coordinates <;> simp [algScalar, algAdd]
      add_zero a := by
        change algAdd a (algScalar 0) = a
        apply coordinates <;> simp [algScalar, algAdd]
      add_comm a b := by
        change algAdd a b = algAdd b a
        apply coordinates <;> dsimp [algAdd] <;> ring
      mul_assoc a b c := by
        change algMul x y (algMul x y a b) c = algMul x y a (algMul x y b c)
        apply coordinates <;> dsimp [algMul] <;> ring
      mul_comm a b := by
        change algMul x y a b = algMul x y b a
        apply coordinates <;> dsimp [algMul] <;> ring
      one_mul a := by
        change algMul x y (algScalar 1) a = a
        apply coordinates <;> simp [algScalar, algMul]
      mul_one a := by
        change algMul x y a (algScalar 1) = a
        apply coordinates <;> simp [algScalar, algMul]
      zero_mul a := by
        change algMul x y (algScalar 0) a = algScalar 0
        apply coordinates <;> simp [algScalar, algMul]
      mul_zero a := by
        change algMul x y a (algScalar 0) = algScalar 0
        apply coordinates <;> simp [algScalar, algMul]
      left_distrib a b c := by
        change algMul x y a (algAdd b c) = algAdd (algMul x y a b) (algMul x y a c)
        apply coordinates <;> dsimp [algAdd, algMul] <;> ring
      right_distrib a b c := by
        change algMul x y (algAdd a b) c = algAdd (algMul x y a c) (algMul x y b c)
        apply coordinates <;> dsimp [algAdd, algMul] <;> ring
      natCast_zero := by
        change algScalar (↑(0 : ℕ) : K) = algScalar 0
        rw [Nat.cast_zero]
      natCast_succ n := by
        change algScalar (↑(n + 1) : K) = algAdd (algScalar (n : K)) (algScalar 1)
        apply coordinates <;> simp [algScalar, algAdd] }

private theorem four_ne {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by ring]
  exact mul_ne_zero h2 h2

private theorem sigma_mul {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u v : CubicAlg K) :
    algSigma x y (algMul x y u v) = algMul x y (algSigma x y u) (algSigma x y v) := by
  have h4 := four_ne h2
  apply coordinates <;> dsimp [algSigma, algMul, normForm] <;>
    field_simp [h2, h4, hy] <;> ring

private theorem sigma_cube {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y (algSigma x y (algSigma x y u)) = u := by
  have h4 := four_ne h2
  apply coordinates <;> dsimp [algSigma, normForm] <;>
    field_simp [h2, h4, hy] <;> ring

private theorem sigma_scalar {K : Type*} [Field K] (x y c : K) :
    algSigma x y (algScalar c) = algScalar c := by
  apply coordinates <;> simp [algSigma, algScalar]

private theorem sigma_add {K : Type*} [Field K] (x y : K) (u v : CubicAlg K) :
    algSigma x y (algAdd u v) = algAdd (algSigma x y u) (algSigma x y v) := by
  apply coordinates <;> dsimp [algSigma, algAdd] <;> ring

private theorem trace_scalar {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algTrace x y u = algScalar (3 * u.a0 + 3 * normForm x y * u.a2 / 2) := by
  have h4 := four_ne h2
  apply coordinates <;> dsimp [algTrace, algAdd, algSigma, algScalar, normForm] <;>
    field_simp [h2, h4, hy] <;> ring

private theorem norm_gen {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    algNorm x y algGen = algScalar (normForm x y * x / 4) := by
  have h4 := four_ne h2
  apply coordinates <;>
    dsimp [algNorm, algMul, algSigma, algGen, algScalar, normForm] <;>
    simp only [zero_mul, one_mul, zero_add, add_zero, zero_div,
      sub_zero, zero_sub] <;> field_simp [h2, h4, hy] <;> ring

private theorem fixed_iff {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hy : y ≠ 0) (u : CubicAlg K) :
    algSigma x y u = u ↔ ∃ c : K, u = algScalar c := by
  constructor
  · intro hu
    have ht := trace_scalar x y h2 hy u
    rw [algTrace, hu, hu] at ht
    have h1 := congrArg CubicAlg.a1 ht
    have h2' := congrArg CubicAlg.a2 ht
    change u.a1 + (u.a1 + u.a1) = 0 at h1
    change u.a2 + (u.a2 + u.a2) = 0 at h2'
    refine ⟨u.a0, coordinates rfl ?_ ?_⟩
    · exact (mul_eq_zero.mp (show (3 : K) * u.a1 = 0 by linear_combination h1)).resolve_left h3
    · exact (mul_eq_zero.mp (show (3 : K) * u.a2 = 0 by linear_combination h2')).resolve_left h3
  · rintro ⟨c, rfl⟩
    exact sigma_scalar x y c

private theorem resolvent_identity {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (u w : CubicAlg K)
    (hn : algNorm x y u = algScalar 1) :
    ht90Resolvent x y u w = algMul x y u (algSigma x y (ht90Resolvent x y u w)) := by
  let _ := cubicSemiring x y
  let s := algSigma x y
  have ha (a b : CubicAlg K) : s (a + b) = s a + s b := sigma_add x y a b
  have hm (a b : CubicAlg K) : s (a * b) = s a * s b := sigma_mul x y h2 hy a b
  have hc (a : CubicAlg K) : s (s (s a)) = a := sigma_cube x y h2 hy a
  change u * (s u * s (s u)) = 1 at hn
  change u * w + ((u * s u) * s w + ((u * s u) * s (s u)) * s (s w)) =
    u * s (u * w + ((u * s u) * s w + ((u * s u) * s (s u)) * s (s w)))
  simp only [ha, hm, hc, mul_add]
  calc
    _ = (u * s u) * s w + (((u * s u) * s (s u)) * s (s w) +
        (u * (s u * s (s u))) * (u * w)) := by
      rw [hn, one_mul]
      ac_rfl
    _ = _ := by ac_rfl

private theorem coboundary_resolvent {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (v vInv u w : CubicAlg K)
    (hv : algMul x y v vInv = algScalar 1)
    (hu : u = algMul x y v (algSigma x y vInv)) :
    ht90Resolvent x y u w =
      algMul x y v (algTrace x y (algMul x y (algSigma x y vInv) w)) := by
  let _ := cubicSemiring x y
  let s := algSigma x y
  have ha (a b : CubicAlg K) : s (a + b) = s a + s b := sigma_add x y a b
  have hm (a b : CubicAlg K) : s (a * b) = s a * s b := sigma_mul x y h2 hy a b
  have hc (a : CubicAlg K) : s (s (s a)) = a := sigma_cube x y h2 hy a
  have hs : s 1 = 1 := sigma_scalar x y 1
  change v * vInv = 1 at hv
  change u = v * s vInv at hu
  have hv₁ : s v * s vInv = 1 := by rw [← hm, hv, hs]
  have hv₂ : s (s v) * s (s vInv) = 1 := by rw [← hm, hv₁, hs]
  have hp : u * s u = v * s (s vInv) := by
    calc
      _ = (s v * s vInv) * (v * s (s vInv)) := by rw [hu, hm]; ac_rfl
      _ = _ := by rw [hv₁, one_mul]
  have hn : (u * s u) * s (s u) = 1 := by
    calc
      _ = (v * vInv) * (s (s v) * s (s vInv)) := by
        rw [hp, hu, hm, hm, hc]
        ac_rfl
      _ = _ := by rw [hv, hv₂, one_mul]
  change u * w + ((u * s u) * s w + ((u * s u) * s (s u)) * s (s w)) =
    v * (s vInv * w + (s (s vInv * w) + s (s (s vInv * w))))
  rw [hn, hp, hu, one_mul]
  simp only [hm, hc, mul_add]
  rw [← mul_assoc v vInv, hv, one_mul]
  ac_rfl

private theorem scalar_norm_mul {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (q : K) (v : CubicAlg K) :
    algNorm x y (algMul x y (algScalar q) v) =
      algMul x y (algScalar (q ^ 3)) (algNorm x y v) := by
  let _ := cubicSemiring x y
  let s := algSigma x y
  let a := (algScalar q : CubicAlg K)
  have hm (b c : CubicAlg K) : s (b * c) = s b * s c := sigma_mul x y h2 hy b c
  have hs : s a = a := sigma_scalar x y q
  have hscalar : a * (a * a) = algScalar (q ^ 3) := by
    change algMul x y (algScalar q) (algMul x y (algScalar q) (algScalar q)) = _
    apply coordinates <;> simp [algMul, algScalar, pow_succ, mul_assoc]
  change (a * v) * (s (a * v) * s (s (a * v))) =
    algScalar (q ^ 3) * (v * (s v * s (s v)))
  simp only [hm, hs, ← hscalar]
  ac_rfl

private theorem coboundary {K : Type*} [Field K] (x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (v vInv u w : CubicAlg K)
    (hv : algMul x y v vInv = algScalar 1)
    (hu : u = algMul x y v (algSigma x y vInv)) :
    ∃ q : K,
      ht90Resolvent x y u w = algMul x y (algScalar q) v ∧
      algNorm x y (ht90Resolvent x y u w) =
        algMul x y (algScalar (q ^ 3)) (algNorm x y v) := by
  let z := algMul x y (algSigma x y vInv) w
  let q := 3 * z.a0 + 3 * normForm x y * z.a2 / 2
  have ht : algTrace x y z = algScalar q := trace_scalar x y h2 hy z
  have hr := coboundary_resolvent x y h2 hy v vInv u w hv hu
  change ht90Resolvent x y u w = algMul x y v (algTrace x y z) at hr
  rw [ht] at hr
  let _ := cubicSemiring x y
  change ht90Resolvent x y u w = v * algScalar q at hr
  rw [mul_comm] at hr
  refine ⟨q, hr, ?_⟩
  rw [hr]
  exact scalar_norm_mul x y h2 hy q v

end OMA.Aux_mo_509627

open OMA.S_mo_509627 OMA.Aux_mo_509627 in
theorem OMA.solution : type_of% @OMA.S_mo_509627.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ x y
    unfold cubicDisc normForm
    ring
  · intro K _ x y h2 hy
    refine ⟨sigma_mul x y h2 hy, sigma_cube x y h2 hy, sigma_scalar x y, ?_,
      norm_gen x y h2 hy⟩
    simpa [algGen, algScalar] using trace_scalar x y h2 hy (algGen : CubicAlg K)
  · intro K _ x y h2 h3 hy
    exact ⟨fixed_iff x y h2 h3 hy, resolvent_identity x y h2 hy⟩
  · intro K _ x y h2 _ hy
    exact coboundary x y h2 hy
  · intro R _ a b x y
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold normForm <;> ring
  · intro K _ a b x y h2 ha _ _ hy
    by_cases h : a * y + b * x = 0
    · right
      intro h'
      have hz : (2 : K) * (a * y) = 0 := by linear_combination h + h'
      exact (mul_ne_zero h2 (mul_ne_zero ha hy)) hz
    · exact Or.inl h
