import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-
Credit: @para1lel.

The binary cubic is a special case of Mordell, Diophantine Equations,
Ch. 23, Thm. 5. We follow the cubic unit approach sketched at
https://math.stackexchange.com/a/691327. The integral triple model also
follows @zepedroc's Mordell82.Cubic in proofs/oeis-a075788.R1.H3.R1.H2.lean
(PR #227635), with a different multiplication law and norm.
Here t³ = 2. We prove generation by t - 1 using a real fundamental interval,
then lift the two nonconstant coefficients of (t - 1)^(3n) together at 3.
-/

namespace CubicTwo

private structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ

private def times (x y : Triple) : Triple :=
  ⟨x.a*y.a + 2*(x.b*y.c + x.c*y.b),
   x.a*y.b + x.b*y.a + 2*x.c*y.c, x.a*y.c + x.b*y.b + x.c*y.a⟩

private instance : CommMonoid Triple where
  one := ⟨1,0,0⟩
  mul := times
  mul_one x := by
    change times x ⟨1,0,0⟩ = x
    cases x
    simp [times]
  one_mul x := by
    change times ⟨1,0,0⟩ x = x
    cases x
    simp [times]
  mul_assoc x y z := by
    change times (times x y) z = times x (times y z)
    simp only [times, Triple.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  mul_comm x y := by
    change times x y = times y x
    simp only [times, Triple.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

private lemma mul_def (x y : Triple) : x*y = times x y := rfl
private lemma one_def : (1 : Triple) = ⟨1,0,0⟩ := rfl

private def small : Triple := ⟨-1,1,0⟩
private def large : Triple := ⟨1,1,1⟩
private lemma inverse : small * large = 1 := rfl

private def norm (x : Triple) := x.a^3 + 2*x.b^3 + 4*x.c^3 - 6*x.a*x.b*x.c
private def val (t : ℝ) (x : Triple) : ℝ := x.a + t*x.b + t^2*x.c

private lemma norm_mul (x y : Triple) : norm (x*y) = norm x * norm y := by
  simp only [norm, mul_def, times]
  ring

private lemma val_mul {t : ℝ} (ht : t^3 = 2) (x y : Triple) :
    val t (x*y) = val t x * val t y := by
  simp only [val, mul_def, times]
  push_cast
  linear_combination -(x.b*y.c + x.c*y.b + t*x.c*y.c)*ht

private lemma basic_pow {t : ℝ} (ht : t^3 = 2) (x : Triple) (hx : norm x = 1) (n : ℕ) :
    norm (x^n) = 1 ∧ val t (x^n) = val t x ^ n := by
  induction n with
  | zero => simp [norm, val, one_def]
  | succ n ih => rw [pow_succ, norm_mul, val_mul ht, ih.1, ih.2, hx, pow_succ]; simp

private def quad (a b c : ℝ) := a^2+b^2+c^2-a*b-a*c-b*c

private lemma norm_real {t : ℝ} (ht : t^3 = 2) (x : Triple) (hx : norm x = 1) :
    val t x * quad x.a (t*x.b) (t^2*x.c) = 1 := by
  have h := congrArg (Int.cast : ℤ → ℝ) hx
  unfold norm at h
  push_cast at h
  unfold val quad
  linear_combination h + (x.b^3 + (t^3+2)*x.c^3 - 3*x.a*x.b*x.c)*ht

private lemma positive {t : ℝ} (ht : t^3 = 2) (x : Triple) (hx : norm x = 1) :
    0 < val t x := by
  have hq : 0 ≤ quad x.a (t*x.b) (t^2*x.c) := by
    unfold quad
    nlinarith only [sq_nonneg (x.a - t*x.b), sq_nonneg (x.a - t^2*x.c),
      sq_nonneg (t*x.b-t^2*x.c)]
  by_contra! he
  linarith [mul_nonpos_of_nonpos_of_nonneg he hq, norm_real ht x hx]

-- Four times the quadratic factor is (3*r*m - val)² + 3*(b-c)².
private lemma coefficient (m : ℤ) (r b c : ℝ) (hr : 1 ≤ r)
    (lo : 1 ≤ r*m + b + c) (hi : r*m+b+c < 4) (hq : quad (r*m) b c ≤ 1) :
    m = 0 ∨ m = 1 := by
  have sq : (3*(r*m) - (r*m + b + c))^2 ≤ 4 := by
    unfold quad at hq
    nlinarith only [hq, sq_nonneg (b-c)]
  have w : -1 < (m : ℝ) ∧ (m : ℝ) < 2 := by
    constructor
    · by_contra! h
      have := mul_le_mul_of_nonpos_right hr (show (m:ℝ) ≤ 0 by linarith)
      nlinarith
    · by_contra! h
      have := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ m by linarith)
      nlinarith
  norm_cast at w
  omega

private lemma normalized {t : ℝ} (ht : t^3 = 2) (ht₁ : 1 < t) (ht₂ : t < 13/10)
    (x : Triple) (hx : norm x = 1) (lo : 1 ≤ val t x) (hi : val t x < val t large) :
    x = 1 := by
  have bound : val t x < 4 := by
    apply hi.trans
    simp only [val, large, Int.cast_one, mul_one]
    nlinarith
  have hq : quad x.a (t*x.b) (t^2*x.c) ≤ 1 := by
    by_contra! h
    nlinarith only [lo,h,norm_real ht x hx]
  unfold val at lo bound
  have ha := coefficient x.a 1 (t*x.b) (t^2*x.c) le_rfl (by simpa) (by simpa)
    (by simpa)
  have hb := coefficient x.b t x.a (t^2*x.c) ht₁.le (by linarith) (by linarith)
    (by unfold quad at *; linarith)
  have hc := coefficient x.c (t^2) x.a (t*x.b) (by nlinarith) (by linarith) (by linarith)
    (by unfold quad at *; linarith)
  have hne : x ≠ large := fun e => (ne_of_lt hi) (congrArg (val t) e)
  obtain ⟨a,b,c⟩ := x
  simp only [norm, large, one_def, Triple.mk.injEq] at ha hb hc hx hne ⊢
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num at *

private lemma units (x : Triple) (hx : norm x = 1) : ∃ n : ℕ, x = small^n ∨ x = large^n := by
  let t : ℝ := (2:ℝ) ^ (1/3:ℝ)
  have ht : t^3 = 2 := by
    unfold t
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have ht₁ : 1 < t := by
    apply (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
    norm_num [ht]
  have ht₂ : t < 13/10 := by
    apply (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
    norm_num [ht]
  have hL : 1 < val t large := by simp [val, large]; nlinarith
  have hLp : 0 < val t large := by linarith
  have hS : val t small = (val t large)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← val_mul ht, inverse]
    simp [val, one_def]
  obtain ⟨k,lo,hi⟩ := exists_mem_Ico_zpow (positive ht x hx) hL
  rw [zpow_add₀ hLp.ne', zpow_one] at hi
  have reduce (y z : Triple) (hy : norm y = 1) (hinv : y*z = 1)
      (hv : val t y = (val t large ^ k)⁻¹) : x = z := by
    have hp : 0 < val t large ^ k := zpow_pos hLp _
    have hxy : x*y = 1 := by
      apply normalized ht ht₁ ht₂ _ (by rw [norm_mul,hx,hy,one_mul])
      · rw [val_mul ht, hv, ← div_eq_mul_inv]
        exact (one_le_div hp).mpr lo
      · rw [val_mul ht, hv, ← div_eq_mul_inv]
        exact (div_lt_iff₀ hp).mpr (by rwa [mul_comm])
    calc x = x*(y*z) := by rw [hinv,mul_one]
         _ = z := by rw [← mul_assoc,hxy,one_mul]
  cases k with
  | ofNat n =>
    exact ⟨n, Or.inr (reduce (small^n) (large^n) (basic_pow ht small (by decide) n).1
      (by rw [← mul_pow,inverse,one_pow])
      (by rw [(basic_pow ht small (by decide) n).2, hS, inv_pow]; simp))⟩
  | negSucc n =>
    exact ⟨n+1, Or.inl (reduce (large^(n+1)) (small^(n+1)) (basic_pow ht large (by decide) _).1
      (by rw [← mul_pow, mul_comm, inverse, one_pow])
      (by rw [(basic_pow ht large (by decide) _).2]; simp [zpow_negSucc]))⟩

private lemma large_pos (n : ℕ) : 0 < (large^(n+1)).a ∧ 0 < (large^(n+1)).b ∧
    0 < (large^(n+1)).c := by
  induction n with
  | zero => rw [zero_add,pow_one]; decide
  | succ n ih =>
    rw [pow_succ (n := n+1)]
    obtain ⟨ha,hb,hc⟩ := ih
    simp only [mul_def, times, large] at *
    omega

private def perturb (d : ℤ) (h : Triple) : Triple := ⟨1+d*h.a, d*h.b, d*h.c⟩

private lemma initial (n : ℕ) : ∃ h : Triple, (small^3)^n = perturb 3 h ∧
    h.b % 3 = (n:ℤ) % 3 ∧ (h.b+h.c) % 3 = 0 := by
  induction n with
  | zero => exact ⟨⟨0,0,0⟩, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h,eq,hb,hc⟩ := ih
    refine ⟨⟨h.a + 6*(h.c-h.b), h.b+1+3*(h.a-2*h.c), h.c-1+3*(h.b-h.a)⟩, ?_,
      by dsimp; omega, by dsimp; omega⟩
    rw [pow_succ, eq, show small^3 = (⟨1,3,-3⟩ : Triple) by rfl]
    simp only [mul_def, times, perturb, Triple.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

-- The quotient ((1+3*d*h)³-1)/(9*d) equals h+3*(d*h²+d²*h³).
-- Hence cubing preserves the two residues after removing one further factor of 3.
private lemma lift_cube (d : ℤ) (h : Triple) :
    ∃ g : Triple, (perturb (3*d) h)^3 = perturb (3*(3*d)) g ∧
      g.b % 3 = h.b % 3 ∧ (g.b+g.c) % 3 = (h.b+h.c) % 3 := by
  let f := fun a b c : ℤ => a + 3*(d*b + d^2*c)
  refine ⟨⟨f h.a (h*h).a (h^3).a, f h.b (h*h).b (h^3).b,
    f h.c (h*h).c (h^3).c⟩, ?_, by dsimp [f]; omega, by dsimp [f]; omega⟩
  simp only [f, pow_succ, pow_zero, one_mul, mul_def, times, perturb, Triple.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private lemma lifted (n : ℕ) (hn : n ≠ 0) : ∃ (d : ℤ) (h : Triple),
    d ≠ 0 ∧ (small^3)^n = perturb (3*d) h ∧ h.b % 3 ≠ 0 ∧ (h.b+h.c) % 3 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : 3 ∣ n
    · obtain ⟨k,rfl⟩ := h3
      obtain ⟨d,h,hd,e,hb,hc⟩ := ih k (by omega) (by omega)
      obtain ⟨g,eq,gb,gc⟩ := lift_cube d h
      refine ⟨3*d,g,by omega,?_,by omega,by omega⟩
      rw [mul_comm 3 k, pow_mul, e, eq]
    · obtain ⟨h,e,hb,hc⟩ := initial n
      exact ⟨1,h,by decide,e,by omega,hc⟩

-- For exponents 3k and 3k+1 the last coefficient is proportional to c and
-- b-c, respectively. For 3k+2 it is 1 modulo 3.
private lemma small_zero (n : ℕ) (hc : (small^n).c = 0) : n = 0 ∨ n = 1 := by
  by_cases h : n/3 = 0
  · have : n ≤ 2 := by omega
    interval_cases n <;> simp_all [show small^2 = (⟨1,-2,1⟩ : Triple) by rfl]
  obtain ⟨d,x,hd,eq,hb,hx⟩ := lifted (n/3) h
  have hq : small^n = perturb (3*d) x * small^(n%3) := by
    rw [← eq, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hq] at hc
  have re : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases re with e|e|e <;> rw [e] at hc
  · rw [pow_zero,mul_one] at hc
    have : x.c = 0 := (mul_eq_zero.mp (show 3*d*x.c = 0 from hc)).resolve_left (by aesop)
    omega
  · rw [pow_one] at hc
    have h' : 3*d * (x.b-x.c) = 0 := by
      simp only [mul_def,times,perturb,small] at hc
      linear_combination hc
    have := (mul_eq_zero.mp h').resolve_left (by aesop)
    omega
  · rw [show small^2 = (⟨1,-2,1⟩ : Triple) by rfl] at hc
    simp only [mul_def,times,perturb] at hc
    ring_nf at hc
    omega

end CubicTwo

open CubicTwo

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro u v _ hv eq
  obtain ⟨n,h|h⟩ := units ⟨u,v,0⟩ (by simpa [CubicTwo.norm] using eq)
  · have hc : (small^n).c = 0 := by rw [← h]
    rcases small_zero n hc with rfl|rfl
    · simp [one_def] at h; omega
    · simp [small] at h
      simp [h.1,h.2]
  · cases n with
    | zero => simp [one_def] at h; omega
    | succ n =>
      have := (large_pos n).2.2
      rw [← h] at this
      simp at this
