import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H4: hypothesis H4 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1
-- Credit: @rpinho
-- H4 := ∀ n : ℕ, n ≠ 0 → ∀ r s w : ℤ, 0 < s → s < r → Odd (r-s) →     r*s*(r-s)*(r+s) = (n : ℤ)*w^2 →     {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite

namespace OMA.CongruentH4

def dbl (n : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  ((p.1 ^ 2 + n ^ 2) ^ 2 / (4 * p.2 ^ 2),
   (p.1 ^ 2 + n ^ 2) * (p.1 ^ 2 - 2 * n * p.1 - n ^ 2) * (p.1 ^ 2 + 2 * n * p.1 - n ^ 2)
     / (8 * p.2 ^ 3))

lemma dbl_on (n x y : ℚ) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    (dbl n (x, y)).2 ^ 2 = (dbl n (x, y)).1 ^ 3 - n ^ 2 * (dbl n (x, y)).1 := by
  have hD : x ^ 3 - n ^ 2 * x ≠ 0 := h ▸ pow_ne_zero 2 hy
  simp only [dbl, div_pow, mul_pow]
  rw [show (y ^ 3) ^ 2 = (y ^ 2) ^ 3 by ring, h]
  field_simp
  ring

lemma v_nonneg_nat (n : ℕ) : 0 ≤ padicValRat 2 (n : ℚ) := by
  rw [padicValRat.of_nat]; exact Int.natCast_nonneg _

lemma dbl_val (n : ℕ) (hn : n ≠ 0) (x y : ℚ) (hx : x ≠ 0) (hv : padicValRat 2 x < 0)
    (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    y ≠ 0 ∧ padicValRat 2 (dbl n (x, y)).1 = padicValRat 2 x - 2 := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hvn := v_nonneg_nat n
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hn2 : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hn'
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hnx : (n : ℚ) ^ 2 * x ≠ 0 := mul_ne_zero hn2 hx
  have vx2 : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by
    rw [padicValRat.pow]; push_cast; ring
  have vx3 : padicValRat 2 (x ^ 3) = 3 * padicValRat 2 x := by
    rw [padicValRat.pow]; push_cast; ring
  have vn2 : padicValRat 2 ((n : ℚ) ^ 2) = 2 * padicValRat 2 (n : ℚ) := by
    rw [padicValRat.pow]; push_cast; ring
  have vnx : padicValRat 2 ((n : ℚ) ^ 2 * x) = 2 * padicValRat 2 (n : ℚ) + padicValRat 2 x := by
    rw [padicValRat.mul hn2 hx, vn2]
  -- x^2 + n^2
  have hA : x ^ 2 + (n : ℚ) ^ 2 ≠ 0 := by positivity
  have vA : padicValRat 2 (x ^ 2 + (n : ℚ) ^ 2) = 2 * padicValRat 2 x := by
    rw [padicValRat.add_eq_of_lt hA hx2 hn2 (by rw [vx2, vn2]; linarith), vx2]
  -- x^3 - n^2 x
  have hlt : padicValRat 2 (x ^ 3) < padicValRat 2 (-((n : ℚ) ^ 2 * x)) := by
    rw [padicValRat.neg, vx3, vnx]; linarith
  have hD : x ^ 3 - (n : ℚ) ^ 2 * x ≠ 0 := by
    intro h0
    have : x ^ 3 = (n : ℚ) ^ 2 * x := by linarith
    rw [padicValRat.neg, ← this] at hlt
    exact lt_irrefl _ hlt
  have vD : padicValRat 2 (x ^ 3 - (n : ℚ) ^ 2 * x) = 3 * padicValRat 2 x := by
    rw [sub_eq_add_neg, padicValRat.add_eq_of_lt (by rwa [← sub_eq_add_neg]) hx3
      (neg_ne_zero.mpr hnx) hlt, vx3]
  have hy : y ≠ 0 := by
    intro h0; rw [h0] at h; exact hD (by simpa using h.symm)
  refine ⟨hy, ?_⟩
  have h4 : (4 : ℚ) ≠ 0 := by norm_num
  have v2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by norm_num)
  have v4 : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, v2]; norm_num
  simp only [dbl]
  rw [h, padicValRat.div (pow_ne_zero 2 hA) (mul_ne_zero h4 hD), padicValRat.pow,
    padicValRat.mul h4 hD, vA, vD, v4]
  push_cast; ring

/-- The iterates. -/
def seq (n : ℚ) (p : ℚ × ℚ) (k : ℕ) : ℚ × ℚ := (dbl n)^[k] p

lemma seq_spec (n : ℕ) (hn : n ≠ 0) (p : ℚ × ℚ) (hp : p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1)
    (hx : p.1 ≠ 0) (hv : padicValRat 2 p.1 < 0) (k : ℕ) :
    (seq n p k).2 ^ 2 = (seq n p k).1 ^ 3 - (n : ℚ) ^ 2 * (seq n p k).1 ∧
    (seq n p k).1 ≠ 0 ∧ padicValRat 2 (seq n p k).1 = padicValRat 2 p.1 - 2 * k := by
  induction k with
  | zero => simp [seq, hp, hx]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hv' : padicValRat 2 (seq n p k).1 < 0 := by rw [h3]; push_cast; linarith
    obtain ⟨hy, hval⟩ := dbl_val n hn _ _ h2 hv' h1
    have hs : seq n p (k + 1) = dbl n (seq n p k) := by
      simp only [seq]; rw [Function.iterate_succ_apply']
    rw [hs]
    refine ⟨dbl_on _ _ _ hy h1, ?_, ?_⟩
    · intro h0
      rw [h0] at hval
      simp at hval
      rw [h3] at hval; push_cast at hval; linarith
    · rw [hval, h3]; push_cast; ring

end OMA.CongruentH4

theorem OMA.CongruentH4.core : ∀ n : ℕ, n ≠ 0 → ∀ r s w : ℤ, 0 < s → s < r → Odd (r-s) →
    r*s*(r-s)*(r+s) = (n : ℤ)*w^2 →
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite := by
  intro n hn r s w hs hrs hodd hP
  have hw : w ≠ 0 := by
    rintro rfl
    have : 0 < r * s * (r - s) * (r + s) := by
      apply mul_pos (mul_pos (mul_pos (by linarith) hs) (by linarith)) (by linarith)
    simp at hP; omega
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hPq : ((r : ℚ) * s * (r - s) * (r + s)) = (n : ℚ) * (w : ℚ) ^ 2 := by exact_mod_cast hP
  have hnq : (n : ℚ) = (r : ℚ) * s * (r - s) * (r + s) / (w : ℚ) ^ 2 := by
    rw [hPq]; field_simp
  set A : ℚ := (r : ℚ) ^ 2 + (s : ℚ) ^ 2 with hAdef
  let p0 : ℚ × ℚ := ((A / (2 * w)) ^ 2,
    A * ((r : ℚ) ^ 2 - 2 * r * s - (s : ℚ) ^ 2) * ((r : ℚ) ^ 2 + 2 * r * s - (s : ℚ) ^ 2)
      / (8 * (w : ℚ) ^ 3))
  have hA0 : A ≠ 0 := by
    have : (0 : ℚ) < (s : ℚ) ^ 2 := by positivity
    positivity
  have hp0 : p0.2 ^ 2 = p0.1 ^ 3 - (n : ℚ) ^ 2 * p0.1 := by
    simp only [p0]; rw [hnq, hAdef]; field_simp; ring
  have hx0 : p0.1 ≠ 0 := by simp only [p0]; positivity
  have hAodd : ¬ (2 : ℤ) ∣ (r ^ 2 + s ^ 2) := by
    obtain ⟨k, hk⟩ := hodd
    have : r ^ 2 + s ^ 2 = 2 * (s ^ 2 + 2 * k * s + s + 2 * k ^ 2 + 2 * k) + 1 := by
      have hr : r = s + 2 * k + 1 := by linarith
      subst hr; ring
    omega
  have hv0 : padicValRat 2 p0.1 < 0 := by
    have hAint : A = ((r ^ 2 + s ^ 2 : ℤ) : ℚ) := by rw [hAdef]; push_cast; ring
    have vA : padicValRat 2 A = 0 := by
      rw [hAint, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by exact_mod_cast hAodd)]
      rfl
    have vw : 0 ≤ padicValRat 2 (w : ℚ) := by
      rw [padicValRat.of_int]; exact Int.natCast_nonneg _
    have v2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by norm_num)
    simp only [p0]
    rw [padicValRat.pow, padicValRat.div hA0 (mul_ne_zero two_ne_zero hwq),
      padicValRat.mul two_ne_zero hwq, vA, v2]
    push_cast; linarith
  refine Set.infinite_of_injective_forall_mem (f := seq n p0) ?_ ?_
  · intro i j hij
    have hi := (seq_spec n hn p0 hp0 hx0 hv0 i).2.2
    have hj := (seq_spec n hn p0 hp0 hx0 hv0 j).2.2
    rw [hij] at hi
    have : (i : ℤ) = j := by linarith
    exact_mod_cast this
  · intro k
    exact (seq_spec n hn p0 hp0 hx0 hv0 k).1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H4 :=
  OMA.CongruentH4.core
