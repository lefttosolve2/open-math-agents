import OMAStatements.S_mo_440330
import Mathlib
-- Credit: @pankajarm

namespace OMA.X178w8B

open OMA.S_mo_440330

section
variable {K : Type} (F : FieldData K)

theorem fd_add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem fd_add_neg (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm]; exact F.add_left_neg a

theorem fd_mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem fd_right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem fd_add_cancel (a b : K) (h : F.add a b = b) : a = F.zero := by
  have h2 := congrArg (fun z => F.add z (F.neg b)) h
  simp only [F.add_assoc, fd_add_neg, fd_add_zero] at h2
  exact h2

theorem fd_mul_zero (a : K) : F.mul a F.zero = F.zero := by
  apply fd_add_cancel F _ (F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add]

theorem fd_zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact fd_mul_zero F a

open Classical in
/-- The field structure induced by `FieldData`. -/
noncomputable def toField : Field K :=
  letI : Zero K := ⟨F.zero⟩
  letI : Add K := ⟨F.add⟩
  letI : Neg K := ⟨F.neg⟩
  { mul := F.mul
    one := F.one
    inv := fun a => if a = F.zero then F.zero else F.inv a
    add_assoc := F.add_assoc
    zero_add := F.zero_add
    add_zero := fd_add_zero F
    add_comm := F.add_comm
    neg_add_cancel := F.add_left_neg
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc := F.mul_assoc
    one_mul := F.one_mul
    mul_one := fd_mul_one F
    mul_comm := F.mul_comm
    left_distrib := F.left_distrib
    right_distrib := fd_right_distrib F
    zero_mul := fd_zero_mul F
    mul_zero := fd_mul_zero F
    exists_pair_ne := ⟨F.zero, F.one, fun h => F.one_ne_zero h.symm⟩
    mul_inv_cancel := fun a ha => by
      show F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
      rw [if_neg (show ¬ a = F.zero from ha)]; exact F.mul_inv_cancel a ha
    inv_zero := by
      show (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
      rw [if_pos rfl]
    nnqsmul := _
    qsmul := _ }

end

/-- Compatibility of `FieldData` operations with a field structure. -/
structure Compat {K : Type} [Field K] (F : FieldData K) : Prop where
  add : ∀ a b : K, F.add a b = a + b
  mul : ∀ a b : K, F.mul a b = a * b
  neg : ∀ a : K, F.neg a = -a
  zero : F.zero = 0
  one : F.one = 1

theorem compat_toField {K : Type} (F : FieldData K) : @Compat K (toField F) F :=
  @Compat.mk K (toField F) F (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl rfl

section
variable {K : Type} [Field K] {F : FieldData K}

theorem c_sub (hc : Compat F) (a b : K) : subK F a b = a - b := by
  rw [subK, hc.add, hc.neg, sub_eq_add_neg]

theorem c_pow (hc : Compat F) (x : K) (n : ℕ) : powK F x n = x ^ n := by
  induction n with
  | zero => rw [powK, hc.one, pow_zero]
  | succ n ih => rw [powK, hc.mul, ih, pow_succ']

theorem c_sum (hc : Compat F) : ∀ (n : ℕ) (g : Fin n → K), sumFin F g = ∑ i, g i := by
  intro n
  induction n with
  | zero => intro g; rw [sumFin, hc.zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih => intro g; rw [sumFin, hc.add, ih, Fin.sum_univ_castSucc]

/-- Extension of a coefficient vector by zero. -/
def ext {m : ℕ} (f : Fin m → K) (k : ℕ) : K := if h : k < m then f ⟨k, h⟩ else 0

/-- Shifted extension. -/
def prv {m : ℕ} (f : Fin m → K) : ℕ → K
  | 0 => 0
  | k + 1 => ext f k

theorem ext_fin {m : ℕ} (f : Fin m → K) (i : Fin m) : ext f i.val = f i := by
  simp [ext]

theorem ext_lt {m : ℕ} (f : Fin m → K) (k : ℕ) (hk : k < m) : ext f k = f ⟨k, hk⟩ := by
  simp [ext, hk]

theorem ext_ge {m : ℕ} (f : Fin m → K) (k : ℕ) (hk : m ≤ k) : ext f k = 0 := by
  simp [ext]; omega

theorem c_eval (hc : Compat F) {n : ℕ} (f : Fin (n + 1) → K) (x y : K) :
    evalForm F f x y = ∑ k ∈ Finset.range (n + 1), ext f k * (x ^ (n - k) * y ^ k) := by
  rw [evalForm, c_sum hc]
  rw [← Fin.sum_univ_eq_sum_range (fun k => ext f k * (x ^ (n - k) * y ^ k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ext_fin, hc.mul, hc.mul, c_pow hc, c_pow hc]

theorem c_eval2 (hc : Compat F) (f : Fin 3 → K) (x y : K) :
    evalForm F f x y = f 0 * x ^ 2 + f 1 * x * y + f 2 * y ^ 2 := by
  rw [evalForm, c_sum hc, Fin.sum_univ_three]
  simp only [hc.mul, c_pow hc]
  simp
  ring

theorem c_eval1 (hc : Compat F) (f : Fin 2 → K) (x y : K) :
    evalForm F f x y = f 0 * x + f 1 * y := by
  rw [evalForm, c_sum hc, Fin.sum_univ_two]
  simp only [hc.mul, c_pow hc]
  simp

theorem ml_ext (hc : Compat F) {d : ℕ} (x0 y0 : K) (q : Fin (d + 1) → K) (k : ℕ) :
    ext (mulLinear F x0 y0 q) k = y0 * ext q k - x0 * prv q k := by
  rcases k with _ | j
  · simp [ext, prv, mulLinear, hc.mul]
  · by_cases hj : j + 1 < d + 2
    · by_cases hjd : j + 1 = d + 1
      · obtain rfl : j = d := by omega
        simp [ext, prv, mulLinear, hc.mul, hc.neg]
      · have h1 : j + 1 < d + 1 := by omega
        have h2 : j < d + 1 := by omega
        have h3 : j ≠ d := by omega
        have h4 : j ≤ d := by omega
        simp [ext, prv, mulLinear, hc.mul, c_sub hc, h1, h2, h3, h4]
    · have h1 : ¬ j + 1 < d + 1 := by omega
      have h2 : ¬ j < d + 1 := by omega
      simp [ext, prv, h1, h2, hj]

theorem p1a (hc : Compat F) {d : ℕ} (x0 y0 : K) (q : Fin (d + 1) → K) :
    evalForm F (mulLinear F x0 y0 q) x0 y0 = F.zero := by
  rw [c_eval hc, hc.zero]
  simp only [ml_ext hc, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => x0 * prv q k * _)]
  rw [ext_ge q (d + 1) le_rfl]
  simp only [prv, mul_zero, zero_mul, add_zero]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < d + 1 := Finset.mem_range.mp hj
  have e1 : d + 1 - j = (d - j) + 1 := by omega
  have e2 : d + 1 - (j + 1) = d - j := by omega
  rw [e1, e2]
  ring

theorem p1b (hc : Compat F) {d : ℕ} (x0 y0 : K) (hxy : x0 ≠ F.zero ∨ y0 ≠ F.zero)
    (q1 q2 : Fin (d + 1) → K)
    (h : ∀ i, mulLinear F x0 y0 q1 i = mulLinear F x0 y0 q2 i) : ∀ j, q1 j = q2 j := by
  rw [hc.zero] at hxy
  have hk : ∀ k, y0 * (ext q1 k - ext q2 k) = x0 * (prv q1 k - prv q2 k) := by
    intro k
    have : ext (mulLinear F x0 y0 q1) k = ext (mulLinear F x0 y0 q2) k := by
      unfold ext; split_ifs with hh
      · exact h _
      · rfl
    rw [ml_ext hc, ml_ext hc] at this
    linear_combination this
  suffices hs : ∀ k, ext q1 k - ext q2 k = 0 by
    intro j
    have := hs j.val
    rw [ext_fin, ext_fin] at this
    exact sub_eq_zero.mp this
  rcases hxy with hx | hy
  · have hm : ∀ m k, d + 1 ≤ k + m → ext q1 k - ext q2 k = 0 := by
      intro m
      induction m with
      | zero => intro k hk'; rw [ext_ge q1 k (by omega), ext_ge q2 k (by omega), sub_self]
      | succ m ih =>
        intro k hk'
        have h1 := ih (k + 1) (by omega)
        have h2 := hk (k + 1)
        rw [h1, mul_zero] at h2
        simp only [prv] at h2
        exact (mul_eq_zero.mp h2.symm).resolve_left hx
    intro k
    exact hm (d + 1) k (by omega)
  · intro k
    induction k with
    | zero =>
      have h2 := hk 0
      simp only [prv, sub_self, mul_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left hy
    | succ k ih =>
      have h2 := hk (k + 1)
      simp only [prv] at h2
      rw [ih, mul_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left hy

/-- Horner accumulator. -/
def gacc (t : K) (Fv : ℕ → K) : ℕ → K
  | 0 => Fv 0
  | n + 1 => t * gacc t Fv n + Fv (n + 1)

theorem gacc_sum (t : K) (Fv : ℕ → K) (n : ℕ) :
    gacc t Fv n = ∑ j ∈ Finset.range (n + 1), Fv j * t ^ (n - j) := by
  induction n with
  | zero => simp [gacc]
  | succ n ih =>
    rw [gacc, ih, Finset.sum_range_succ _ (n + 1), Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
    ring

theorem p1c (hc : Compat F) {d : ℕ} (x0 y0 : K) (hxy : x0 ≠ F.zero ∨ y0 ≠ F.zero)
    (f : Fin (d + 2) → K) (hf : evalForm F f x0 y0 = F.zero) :
    ∃ q : Fin (d + 1) → K, ∀ i, f i = mulLinear F x0 y0 q i := by
  rw [hc.zero] at hxy hf
  rw [c_eval hc] at hf
  suffices hs : ∃ q : Fin (d + 1) → K, ∀ k, k < d + 2 → ext f k = y0 * ext q k - x0 * prv q k by
    obtain ⟨q, hq⟩ := hs
    refine ⟨q, fun i => ?_⟩
    have := hq i.val i.isLt
    rw [ext_fin, ← ml_ext hc, ext_fin] at this
    exact this
  by_cases hy : y0 = 0
  · have hx : x0 ≠ 0 := hxy.resolve_right (fun h => h hy)
    subst hy
    rw [Finset.sum_range_succ'] at hf
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero, pow_zero, Nat.sub_zero, mul_one,
      zero_add] at hf
    have hf0 : ext f 0 = 0 := (mul_eq_zero.mp hf).resolve_right (pow_ne_zero _ hx)
    set Q : Fin (d + 1) → K := fun j => -(ext f (j.val + 1)) / x0 with hQ
    refine ⟨Q, fun k hk => ?_⟩
    rcases k with _ | j
    · simp [prv, hf0]
    · simp only [prv, zero_mul, zero_sub]
      rw [ext_lt Q j (by omega), hQ]
      field_simp
  · obtain ⟨t, rfl⟩ : ∃ t, x0 = t * y0 := ⟨x0 / y0, by field_simp⟩
    have hG : y0 ^ (d + 1) * gacc t (ext f) (d + 1) = 0 := by
      rw [gacc_sum, Finset.mul_sum, ← hf]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < d + 2 := Finset.mem_range.mp hj
      rw [mul_pow]
      have : y0 ^ (d + 1) = y0 ^ (d + 1 - j) * y0 ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hG0 : gacc t (ext f) (d + 1) = 0 :=
      (mul_eq_zero.mp hG).resolve_left (pow_ne_zero _ hy)
    set Q : Fin (d + 1) → K := fun j => gacc t (ext f) j.val / y0 with hQ
    refine ⟨Q, fun k hk => ?_⟩
    rcases k with _ | j
    · simp only [prv, mul_zero, sub_zero]
      rw [ext_lt Q 0 (by omega), hQ]
      simp only [gacc]
      field_simp
    · simp only [prv]
      rw [ext_lt Q j (by omega)]
      by_cases hjd : j = d
      · subst hjd
        rw [ext_ge Q (j + 1) le_rfl, hQ]
        rw [gacc] at hG0
        simp only
        field_simp
        linear_combination hG0
      · rw [ext_lt Q (j + 1) (by omega), hQ]
        simp only
        rw [gacc]
        field_simp
        ring

theorem c_m0 (hc : Compat F) (f g : Fin 3 → K) : minor0 F f g = f 1 * g 2 - f 2 * g 1 := by
  rw [minor0, c_sub hc, hc.mul, hc.mul]

theorem c_m1 (hc : Compat F) (f g : Fin 3 → K) : minor1 F f g = f 2 * g 0 - f 0 * g 2 := by
  rw [minor1, c_sub hc, hc.mul, hc.mul]

theorem c_m2 (hc : Compat F) (f g : Fin 3 → K) : minor2 F f g = f 0 * g 1 - f 1 * g 0 := by
  rw [minor2, c_sub hc, hc.mul, hc.mul]

theorem c_res (hc : Compat F) (f g : Fin 3 → K) :
    res22 F f g = minor1 F f g * minor1 F f g - minor0 F f g * minor2 F f g := by
  rw [res22, c_sub hc, hc.mul, hc.mul]

theorem c_gz (hc : Compat F) (f g : Fin 3 → K) :
    res22GradZero F f g ↔
      (-(2 * minor1 F f g * g 2) - minor0 F f g * g 1 = 0 ∧
       minor0 F f g * g 0 - minor2 F f g * g 2 = 0 ∧
       2 * minor1 F f g * g 0 + minor2 F f g * g 1 = 0 ∧
       2 * minor1 F f g * f 2 + minor0 F f g * f 1 = 0 ∧
       minor2 F f g * f 2 - minor0 F f g * f 0 = 0 ∧
       -(2 * minor1 F f g * f 0) - minor2 F f g * f 1 = 0) := by
  simp only [res22GradZero, c_sub hc, hc.add, hc.mul, hc.neg, hc.zero, hc.one, one_add_one_eq_two]

theorem p3a (hc : Compat F) (f g : Fin 3 → K) (x0 y0 : K)
    (hf : evalForm F f x0 y0 = F.zero) (hg : evalForm F g x0 y0 = F.zero) :
    syl22Apply F f g
        (powK F x0 3) (F.mul (powK F x0 2) y0)
        (F.mul x0 (powK F y0 2)) (powK F y0 3) = (F.zero, F.zero, F.zero, F.zero) := by
  rw [c_eval2 hc, hc.zero] at hf hg
  simp only [syl22Apply, hc.add, hc.mul, c_pow hc, hc.zero]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show _ = (0 : K); linear_combination x0 * hf
  · show _ = (0 : K); linear_combination y0 * hf
  · show _ = (0 : K); linear_combination x0 * hg
  · show _ = (0 : K); linear_combination y0 * hg

theorem roots3 (f g : Fin 3 → K) (x y : K)
    (hf : f 0 * x ^ 2 + f 1 * x * y + f 2 * y ^ 2 = 0)
    (hg : g 0 * x ^ 2 + g 1 * x * y + g 2 * y ^ 2 = 0) :
    x * ((f 1 * g 2 - f 2 * g 1) * y - (f 2 * g 0 - f 0 * g 2) * x) = 0 ∧
    y * ((f 2 * g 0 - f 0 * g 2) * y - (f 0 * g 1 - f 1 * g 0) * x) = 0 ∧
    (f 1 * g 2 - f 2 * g 1) * y ^ 2 - (f 0 * g 1 - f 1 * g 0) * x ^ 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination g 2 * hf - f 2 * hg
  · linear_combination g 0 * hf - f 0 * hg
  · linear_combination -(g 1) * hf + f 1 * hg

theorem p3b (hc : Compat F) (f g : Fin 3 → K) (x0 y0 : K) (hxy : x0 ≠ F.zero ∨ y0 ≠ F.zero)
    (hf : evalForm F f x0 y0 = F.zero) (hg : evalForm F g x0 y0 = F.zero) :
    res22 F f g = F.zero := by
  rw [c_eval2 hc, hc.zero] at hf hg
  rw [hc.zero] at hxy ⊢
  rw [c_res hc, c_m0 hc, c_m1 hc, c_m2 hc]
  obtain ⟨r1, r2, r3⟩ := roots3 f g x0 y0 hf hg
  rcases hxy with hx | hy
  · have h1 := (mul_eq_zero.mp r1).resolve_left hx
    have : x0 ^ 2 * ((f 2 * g 0 - f 0 * g 2) * (f 2 * g 0 - f 0 * g 2) -
        (f 1 * g 2 - f 2 * g 1) * (f 0 * g 1 - f 1 * g 0)) = 0 := by
      linear_combination -((f 2 * g 0 - f 0 * g 2) * x0 + (f 1 * g 2 - f 2 * g 1) * y0) * h1
        + (f 1 * g 2 - f 2 * g 1) * r3
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hx)
  · have h2 := (mul_eq_zero.mp r2).resolve_left hy
    have : y0 ^ 2 * ((f 2 * g 0 - f 0 * g 2) * (f 2 * g 0 - f 0 * g 2) -
        (f 1 * g 2 - f 2 * g 1) * (f 0 * g 1 - f 1 * g 0)) = 0 := by
      linear_combination ((f 2 * g 0 - f 0 * g 2) * y0 + (f 0 * g 1 - f 1 * g 0) * x0) * h2
        - (f 0 * g 1 - f 1 * g 0) * r3
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hy)

theorem p3c (hc : Compat F) (x0 y0 : K) (u v : Fin 2 → K) :
    let f := mulLinear F x0 y0 u
    let g := mulLinear F x0 y0 v
    let delta := subK F (F.mul (u 0) (v 1)) (F.mul (u 1) (v 0))
    minor0 F f g = F.mul delta (F.mul x0 x0) ∧
    minor1 F f g = F.mul delta (F.mul x0 y0) ∧
    minor2 F f g = F.mul delta (F.mul y0 y0) := by
  intro f g delta
  have e : ∀ w : Fin 2 → K, mulLinear F x0 y0 w 0 = y0 * w 0 ∧
      mulLinear F x0 y0 w 1 = y0 * w 1 - x0 * w 0 ∧ mulLinear F x0 y0 w 2 = -(x0 * w 1) := by
    intro w
    refine ⟨?_, ?_, ?_⟩
    · simp [mulLinear, hc.mul]
    · simp [mulLinear, hc.mul, c_sub hc]
    · simp [mulLinear, hc.mul, hc.neg]
  obtain ⟨u0, u1, u2⟩ := e u
  obtain ⟨v0, v1, v2⟩ := e v
  simp only [f, g, delta, c_m0 hc, c_m1 hc, c_m2 hc, c_sub hc, hc.mul, u0, u1, u2, v0, v1, v2]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem sumNat_eq (n : ℕ) (g : ℕ → ℕ) : sumNat n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat, ih, Finset.sum_range_succ]

theorem p2 (d e q : ℕ) :
    cellWeightPoly d e q = (1 + q) * geomSum q d * geomSum q e ∧
      cellWeightPoly d e 1 = 2 * d * e := by
  have key : ∀ q, cellWeightPoly d e q = (1 + q) * geomSum q d * geomSum q e := by
    intro q
    simp only [cellWeightPoly, geomSum, sumNat_eq]
    rw [Finset.sum_range_succ, Finset.sum_range_one, mul_assoc, Finset.sum_mul_sum, add_mul,
      one_mul, Finset.mul_sum, ← Finset.sum_add_distrib, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro c _ <;>
      simp only [Nat.sub_zero, Nat.sub_self, pow_add] <;> ring
  refine ⟨key q, ?_⟩
  rw [key]
  simp [geomSum, sumNat_eq]

theorem nz3 (hc : Compat F) (f : Fin 3 → K) (h : NonzeroForm F f) :
    f 0 ≠ 0 ∨ f 1 ≠ 0 ∨ f 2 ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  rw [hc.zero] at hi
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

theorem gz_minors (hc : Compat F) (f g : Fin 3 → K) (hr : res22 F f g = F.zero)
    (h : res22GradZero F f g) :
    f 1 * g 2 - f 2 * g 1 = 0 ∧ f 2 * g 0 - f 0 * g 2 = 0 ∧ f 0 * g 1 - f 1 * g 0 = 0 := by
  rw [c_gz hc, c_m0 hc, c_m1 hc, c_m2 hc] at h
  rw [c_res hc, c_m0 hc, c_m1 hc, c_m2 hc, hc.zero] at hr
  obtain ⟨a, _, c, d, _, f'⟩ := h
  have h0 : (f 1 * g 2 - f 2 * g 1) * (f 1 * g 2 - f 2 * g 1) = 0 := by
    linear_combination g 2 * d + f 2 * a
  have h2 : (f 0 * g 1 - f 1 * g 0) * (f 0 * g 1 - f 1 * g 0) = 0 := by
    linear_combination f 0 * c + g 0 * f'
  have h0' := mul_self_eq_zero.mp h0
  have h2' := mul_self_eq_zero.mp h2
  rw [h0', h2', mul_zero, sub_zero] at hr
  exact ⟨h0', mul_self_eq_zero.mp hr, h2'⟩

theorem minors_gz (hc : Compat F) (f g : Fin 3 → K)
    (h : f 1 * g 2 - f 2 * g 1 = 0 ∧ f 2 * g 0 - f 0 * g 2 = 0 ∧ f 0 * g 1 - f 1 * g 0 = 0) :
    res22GradZero F f g := by
  rw [c_gz hc, c_m0 hc, c_m1 hc, c_m2 hc, h.1, h.2.1, h.2.2]
  simp

theorem p4 (hc : Compat F) (f g : Fin 3 → K) (hfn : NonzeroForm F f) (hgn : NonzeroForm F g)
    (hr : res22 F f g = F.zero) :
      (res22GradZero F f g ↔
        (minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero)) ∧
      ((minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero) ↔
        ProjEqForm F f g) := by
  rw [c_m0 hc, c_m1 hc, c_m2 hc, hc.zero]
  refine ⟨⟨gz_minors hc f g hr, minors_gz hc f g⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h0, h1, h2⟩ := h
    have key : ∀ i j : Fin 3, g j * f i = g i * f j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;>
        first
        | ring1
        | linear_combination h0 | linear_combination -h0
        | linear_combination h1 | linear_combination -h1
        | linear_combination h2 | linear_combination -h2
    obtain ⟨i, hi⟩ := hfn
    rw [hc.zero] at hi
    obtain ⟨k, hk⟩ := hgn
    rw [hc.zero] at hk
    have hall : ∀ j, g j = g i / f i * f j := by
      intro j
      field_simp
      exact key i j
    refine ⟨g i / f i, ?_, fun j => by rw [hc.mul]; exact hall j⟩
    rw [hc.zero]
    intro h0'
    apply hk
    rw [hall k, h0', zero_mul]
  · obtain ⟨c, _, hg⟩ := h
    simp only [hg, hc.mul]
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem p5a (hc : Compat F) (f g : Fin 3 → K) (hr : res22 F f g = F.zero)
    (hng : ¬ res22GradZero F f g) :
      ∃ x0 y0 : K, (x0 ≠ F.zero ∨ y0 ≠ F.zero) ∧
        evalForm F f x0 y0 = F.zero ∧ evalForm F g x0 y0 = F.zero ∧
        ∀ x1 y1 : K, (x1 ≠ F.zero ∨ y1 ≠ F.zero) →
          evalForm F f x1 y1 = F.zero → evalForm F g x1 y1 = F.zero →
          ProjEqP1 F x0 y0 x1 y1 := by
  have hm : ¬ (f 1 * g 2 - f 2 * g 1 = 0 ∧ f 2 * g 0 - f 0 * g 2 = 0 ∧
      f 0 * g 1 - f 1 * g 0 = 0) := fun h => hng (minors_gz hc f g h)
  rw [c_res hc, c_m0 hc, c_m1 hc, c_m2 hc, hc.zero] at hr
  simp only [ProjEqP1, hc.mul, c_eval2 hc, hc.zero]
  by_cases h0 : f 1 * g 2 - f 2 * g 1 = 0
  · have h1 : f 2 * g 0 - f 0 * g 2 = 0 := by
      rw [h0, zero_mul, sub_zero] at hr
      exact mul_self_eq_zero.mp hr
    have h2 : f 0 * g 1 - f 1 * g 0 ≠ 0 := fun h2 => hm ⟨h0, h1, h2⟩
    refine ⟨0, f 0 * g 1 - f 1 * g 0, Or.inr h2, ?_, ?_, ?_⟩
    · linear_combination (-(f 0 * g 1 - f 1 * g 0) * f 0) * h0
        + (-(f 0 * g 1 - f 1 * g 0) * f 1) * h1
    · linear_combination (-(f 0 * g 1 - f 1 * g 0) * g 0) * h0
        + (-(f 0 * g 1 - f 1 * g 0) * g 1) * h1
    · intro x1 y1 _ ef eg
      obtain ⟨_, _, r3⟩ := roots3 f g x1 y1 ef eg
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at r3
      have hx : x1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp r3).resolve_left h2)
      rw [hx]; ring
  · refine ⟨f 1 * g 2 - f 2 * g 1, f 2 * g 0 - f 0 * g 2, Or.inl h0, ?_, ?_, ?_⟩
    · linear_combination f 2 * hr
    · linear_combination g 2 * hr
    · intro x1 y1 hxy ef eg
      obtain ⟨r1, _, r3⟩ := roots3 f g x1 y1 ef eg
      by_cases hx : x1 = 0
      · have hy : y1 ≠ 0 := hxy.resolve_left (fun h => h hx)
        rw [hx] at r3
        exfalso
        have : (f 1 * g 2 - f 2 * g 1) * y1 ^ 2 = 0 := by linear_combination r3
        exact (mul_ne_zero h0 (pow_ne_zero 2 hy)) this
      · have := (mul_eq_zero.mp r1).resolve_left hx
        linear_combination this

theorem p5b (hc : Compat F) :
      NonzeroForm F (formXY F) ∧
      res22 F (formXY F) (formXY F) = F.zero ∧
      res22GradZero F (formXY F) (formXY F) ∧
      evalForm F (formXY F) F.one F.zero = F.zero ∧
      evalForm F (formXY F) F.zero F.one = F.zero ∧
      ¬ ProjEqP1 F F.one F.zero F.zero F.one := by
  have e0 : formXY F 0 = 0 := by simp [formXY, hc.zero]
  have e1 : formXY F 1 = 1 := by simp [formXY, hc.one]
  have e2 : formXY F 2 = 0 := by simp [formXY, hc.zero]
  refine ⟨⟨1, by rw [e1, hc.zero]; exact one_ne_zero⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c_res hc, c_m0 hc, c_m1 hc, c_m2 hc, hc.zero, e0, e1, e2]; ring
  · apply minors_gz hc
    rw [e0, e1, e2]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rw [c_eval2 hc, e0, e1, e2, hc.zero, hc.one]; ring
  · rw [c_eval2 hc, e0, e1, e2, hc.zero, hc.one]; ring
  · simp only [ProjEqP1, hc.mul, hc.one, hc.zero]
    simp

theorem p6 (hc : Compat F) (r : Nat) (fs : Fin r → Fin 2 → K)
    (hn : ∀ i, NonzeroForm F (fs i)) :
      ((∃ i j : Fin r, i ≠ j ∧
          ∃ x y : K, (x ≠ F.zero ∨ y ≠ F.zero) ∧
            evalForm F (fs i) x y = F.zero ∧ evalForm F (fs j) x y = F.zero) ↔
        (∃ i j : Fin r, i ≠ j ∧
          ProjEqP1 F (F.neg (fs i 1)) (fs i 0) (F.neg (fs j 1)) (fs j 0))) := by
  simp only [ProjEqP1, hc.mul, hc.neg, c_eval1 hc, hc.zero]
  constructor
  · rintro ⟨i, j, hij, x, y, hxy, ei, ej⟩
    refine ⟨i, j, hij, ?_⟩
    rcases hxy with hx | hy
    · have : x * (fs i 0 * fs j 1 - fs j 0 * fs i 1) = 0 := by
        linear_combination fs j 1 * ei - fs i 1 * ej
      have := (mul_eq_zero.mp this).resolve_left hx
      linear_combination this
    · have : y * (fs i 0 * fs j 1 - fs j 0 * fs i 1) = 0 := by
        linear_combination -(fs j 0) * ei + fs i 0 * ej
      have := (mul_eq_zero.mp this).resolve_left hy
      linear_combination this
  · rintro ⟨i, j, hij, h⟩
    refine ⟨i, j, hij, -(fs i 1), fs i 0, ?_, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hn i
      rw [hc.zero] at hk
      fin_cases k
      · exact Or.inr hk
      · exact Or.inl (neg_ne_zero.mpr hk)
    · ring
    · linear_combination h

end

end OMA.X178w8B

theorem OMA.solution : type_of% @OMA.S_mo_440330.main := by
  refine ⟨?_, OMA.X178w8B.p2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K F d x0 y0 hxy
    exact ⟨fun q => @OMA.X178w8B.p1a K (OMA.X178w8B.toField F) F
        (OMA.X178w8B.compat_toField F) d x0 y0 q,
      fun q1 q2 h => @OMA.X178w8B.p1b K (OMA.X178w8B.toField F) F
        (OMA.X178w8B.compat_toField F) d x0 y0 hxy q1 q2 h,
      fun f hf => @OMA.X178w8B.p1c K (OMA.X178w8B.toField F) F
        (OMA.X178w8B.compat_toField F) d x0 y0 hxy f hf⟩
  · intro K F f g x0 y0 hxy hf hg
    exact ⟨@OMA.X178w8B.p3a K (OMA.X178w8B.toField F) F
        (OMA.X178w8B.compat_toField F) f g x0 y0 hf hg,
      @OMA.X178w8B.p3b K (OMA.X178w8B.toField F) F
        (OMA.X178w8B.compat_toField F) f g x0 y0 hxy hf hg⟩
  · intro K F x0 y0 u v
    exact @OMA.X178w8B.p3c K (OMA.X178w8B.toField F) F (OMA.X178w8B.compat_toField F) x0 y0 u v
  · intro K F f g hfn hgn hr
    exact @OMA.X178w8B.p4 K (OMA.X178w8B.toField F) F (OMA.X178w8B.compat_toField F)
      f g hfn hgn hr
  · intro K F f g _ _ hr hng
    exact @OMA.X178w8B.p5a K (OMA.X178w8B.toField F) F (OMA.X178w8B.compat_toField F)
      f g hr hng
  · intro K F
    exact @OMA.X178w8B.p5b K (OMA.X178w8B.toField F) F (OMA.X178w8B.compat_toField F)
  · intro K F r fs hn
    exact @OMA.X178w8B.p6 K (OMA.X178w8B.toField F) F (OMA.X178w8B.compat_toField F) r fs hn
