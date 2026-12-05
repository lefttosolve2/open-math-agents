import OMAReductions.R_oeis_a376562_R1
import Mathlib

/-!
# Fermat's theorem on 26: `x ^ 2 + 2 = y ^ 3` only for `(x, y) = (5, 3)`

Proof in `ℤ[√-2]` (Mathlib's `ℤ√(-2)`).

* `a376562_div`: division with remainder for the norm `a ^ 2 + 2 * b ^ 2` (round the two
  coordinates of `a * star b / N(b)`; the remainder has norm at most `3/4 * N(b)`).
* `a376562_cube`: hence `ℤ√(-2)` is a Euclidean domain, and a coprime pair whose product is a
  cube consists of associates of cubes.
* `x` is odd (mod 8), so `x + √-2` and `x - √-2` are coprime (explicit Bezout identity from
  `(x + √-2) - (x - √-2) = 2√-2`, `(√-2) * (2√-2) = -4` and `x ^ 2 + 2 ≡ 3 mod 4`).
* The units are `±1`, so `x + √-2 = ±(a + b√-2) ^ 3`; comparing coordinates gives
  `b * (3 * a ^ 2 - 2 * b ^ 2) = ±1`, so `b = ±1`, `a ^ 2 = 1`, and `x = 5`, `y = 3`.
-/

/-- Division with remainder in `ℤ[√-2]`. -/
theorem a376562_div (a b : ℤ√(-2)) (hb : b ≠ 0) :
    ∃ q : ℤ√(-2), (a - b * q).norm.natAbs < b.norm.natAbs := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  set N : ℤ := b1 * b1 + 2 * (b2 * b2) with hN
  have hNpos : 0 < N := by
    have h : b1 ≠ 0 ∨ b2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hb (by rw [hcon.1, hcon.2]; rfl)
    rcases h with h | h
    · have := mul_self_pos.mpr h
      nlinarith [mul_self_nonneg b2]
    · have := mul_self_pos.mpr h
      nlinarith [mul_self_nonneg b1]
  set n1 : ℤ := a1 * b1 + 2 * (a2 * b2) with hn1
  set n2 : ℤ := a2 * b1 - a1 * b2 with hn2
  set q1 : ℤ := (2 * n1 + N) / (2 * N) with hq1
  set q2 : ℤ := (2 * n2 + N) / (2 * N) with hq2
  have h2N : (0 : ℤ) < 2 * N := by linarith
  have e1 := Int.emod_add_mul_ediv (2 * n1 + N) (2 * N)
  have e1a := Int.emod_nonneg (2 * n1 + N) (ne_of_gt h2N)
  have e1b := Int.emod_lt_of_pos (2 * n1 + N) h2N
  have e2 := Int.emod_add_mul_ediv (2 * n2 + N) (2 * N)
  have e2a := Int.emod_nonneg (2 * n2 + N) (ne_of_gt h2N)
  have e2b := Int.emod_lt_of_pos (2 * n2 + N) h2N
  rw [← hq1] at e1
  rw [← hq2] at e2
  set s : ℤ := n1 - N * q1 with hs
  set t : ℤ := n2 - N * q2 with ht
  have hs1 : -N ≤ 2 * s := by rw [hs]; linarith
  have hs2 : 2 * s ≤ N := by rw [hs]; linarith
  have ht1 : -N ≤ 2 * t := by rw [ht]; linarith
  have ht2 : 2 * t ≤ N := by rw [ht]; linarith
  have hs3 : 4 * (s * s) ≤ N * N := by nlinarith
  have ht3 : 4 * (t * t) ≤ N * N := by nlinarith
  refine ⟨⟨q1, q2⟩, ?_⟩
  set r1 : ℤ := a1 - (b1 * q1 - 2 * (b2 * q2)) with hr1
  set r2 : ℤ := a2 - (b1 * q2 + b2 * q1) with hr2
  have hnorm : ((⟨a1, a2⟩ : ℤ√(-2)) - ⟨b1, b2⟩ * ⟨q1, q2⟩).norm = r1 * r1 + 2 * (r2 * r2) := by
    simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, hr1, hr2]
    ring
  have hnormb : (⟨b1, b2⟩ : ℤ√(-2)).norm = N := by
    simp only [Zsqrtd.norm_def, hN]
    ring
  rw [hnorm, hnormb]
  have hid : (r1 * r1 + 2 * (r2 * r2)) * N = s * s + 2 * (t * t) := by
    simp only [hr1, hr2, hs, ht, hn1, hn2, hN]
    ring
  have hlt : r1 * r1 + 2 * (r2 * r2) < N := by
    by_contra hcon
    push Not at hcon
    have : N * N ≤ (r1 * r1 + 2 * (r2 * r2)) * N := mul_le_mul_of_nonneg_right hcon hNpos.le
    nlinarith
  have hnn : 0 ≤ r1 * r1 + 2 * (r2 * r2) := by nlinarith [mul_self_nonneg r1, mul_self_nonneg r2]
  omega

/-- In `ℤ[√-2]`, coprime factors of a cube are associated to cubes. -/
theorem a376562_cube (a b c : ℤ√(-2)) (hab : IsCoprime a b) (h : a * b = c ^ 3) :
    ∃ d : ℤ√(-2), Associated (d ^ 3) a := by
  classical
  have hmul : ∀ a b : ℤ√(-2), b ≠ 0 → a.norm.natAbs ≤ (a * b).norm.natAbs := by
    intro a b hb
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]
    refine Nat.le_mul_of_pos_right _ ?_
    rw [Int.natAbs_pos]
    intro h0
    exact hb ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp h0)
  let _ : EuclideanDomain (ℤ√(-2)) :=
    { (inferInstance : CommRing (ℤ√(-2))), (inferInstance : Nontrivial (ℤ√(-2))) with
      quotient := fun a b => if hb : b = 0 then 0 else (a376562_div a b hb).choose
      remainder := fun a b => a - b * (if hb : b = 0 then 0 else (a376562_div a b hb).choose)
      quotient_zero := fun a => by simp
      quotient_mul_add_remainder_eq := fun a b => by ring
      r := fun a b => a.norm.natAbs < b.norm.natAbs
      r_wellFounded := (measure (fun a : ℤ√(-2) => a.norm.natAbs)).wf
      remainder_lt := fun a b hb => by
        simp only [dif_neg hb]
        exact (a376562_div a b hb).choose_spec
      mul_left_not_lt := fun a b hb => not_lt_of_ge (hmul a b hb) }
  exact exists_associated_pow_of_mul_eq_pow' hab h

theorem OMA.solution : OMA.R_oeis_a376562_R1.H1 := by
  intro x y hxy
  -- x is odd
  have hodd : x % 2 = 1 := by
    have h8 : ((x % 8) ^ 2 % 8 + 2 % 8) % 8 = (y % 8) ^ 3 % 8 := by
      rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, hxy]
    have hx8 : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hy8 : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hx2 : x % 2 = (x % 8) % 2 := by omega
    rw [hx2]
    generalize x % 8 = r at h8 hx8
    generalize y % 8 = w at h8 hy8
    interval_cases r <;> interval_cases w <;> simp_all
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (x : ℤ) = 2 * k + 1 := ⟨(x : ℤ) / 2, by omega⟩
  have hxyZ : (x : ℤ) ^ 2 + 2 = (y : ℤ) ^ 3 := by exact_mod_cast hxy
  set A : ℤ√(-2) := ⟨x, 1⟩ with hA
  set B : ℤ√(-2) := ⟨x, -1⟩ with hB
  have hprod : A * B = (y : ℤ√(-2)) ^ 3 := by
    have : ((y : ℤ√(-2))) ^ 3 = (((y : ℤ) ^ 3 : ℤ) : ℤ√(-2)) := by push_cast; rfl
    rw [this, ← hxyZ]
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, hA, hB]; ring
    · simp only [Zsqrtd.im_mul, Zsqrtd.im_intCast, hA, hB]; ring
  have hcop : IsCoprime A B := by
    refine ⟨⟨-(x : ℤ), -(k ^ 2 + k)⟩, ⟨0, k ^ 2 + k + 1⟩, ?_⟩
    apply Zsqrtd.ext
    · simp [hA, hB, hk]; ring
    · simp [hA, hB, hk]; ring
  obtain ⟨d, u, hu⟩ := a376562_cube A B y hcop hprod
  obtain ⟨a, b⟩ := d
  have hun : (u : ℤ√(-2)).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
  generalize (u : ℤ√(-2)) = v at hu hun
  obtain ⟨p, q⟩ := v
  rw [Zsqrtd.norm_def] at hun
  simp only at hun
  have hq : q = 0 := by
    by_contra hq0
    have := mul_self_pos.mpr hq0
    nlinarith [mul_self_nonneg p]
  subst hq
  have hp : p = 1 ∨ p = -1 := by
    have : p * p = 1 := by linarith
    exact Int.eq_one_or_neg_one_of_mul_eq_one this |>.imp id id
  have hre := congrArg Zsqrtd.re hu
  have him := congrArg Zsqrtd.im hu
  simp only [hA, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
  ring_nf at hre him
  -- hre : x = p * (a^3 - 6 a b^2), him : 1 = p * (3 a^2 b - 2 b^3)
  have hre' : (x : ℤ) = p * (a ^ 3 - 6 * a * b ^ 2) := by linarith
  have him' : (p * b) * (3 * a ^ 2 - 2 * b ^ 2) = 1 := by linarith
  have hx5 : x = 5 := by
    have hb := Int.eq_one_or_neg_one_of_mul_eq_one him'
    have hpp : p * p = 1 := by rcases hp with rfl | rfl <;> norm_num
    rcases hb with hb | hb
    · -- p * b = 1, so b = p
      have hbp : b = p := by
        have : p * (p * b) = p := by rw [hb, mul_one]
        nlinarith
      rw [hb, hbp] at him'
      have ha2 : a ^ 2 = 1 := by nlinarith
      have ha : a = 1 ∨ a = -1 := by
        have : a * a = 1 := by nlinarith
        exact Int.eq_one_or_neg_one_of_mul_eq_one this |>.imp id id
      rw [hbp] at hre'
      rcases ha with rfl | rfl <;> rcases hp with rfl | rfl <;> norm_num at hre' <;> omega
    · have hbp : b = -p := by
        have : p * (p * b) = -p := by rw [hb, mul_neg, mul_one]
        nlinarith
      rw [hb, hbp] at him'
      have h3 : 3 * a ^ 2 = 1 := by nlinarith
      generalize a ^ 2 = c at h3
      omega
  subst hx5
  refine ⟨rfl, ?_⟩
  have hy3 : y ≤ 3 := by
    by_contra hcon
    have : 4 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  interval_cases y <;> omega
