import OMAStatements.S_oeis_a065129
import Mathlib

/-!
Proof idea. Let x_k be the complete quotients of sqrt m and a_k their integer parts. If the
a_k have period l from index 1 on, then x_(1+l) = x_1 (two reals with the same integer parts a_k
are equal: their difference is bounded by 1/n for every n, by the Moebius form of the expansion).
Hence x_1 is a fixed point of an integer Moebius map of determinant (-1)^l. Rewriting this for
sqrt m = a_0 + 1/x_1 and using that sqrt m is irrational gives integers X, Y with
X^2 - m Y^2 = (-1)^l. If l is odd, -1 is a square modulo every prime q dividing m, so no such q
is 3 mod 4. The period p divides m, so its prime factors divide m; they are odd when p is odd.
-/

namespace OMA.S_oeis_a065129

def cA (a : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (a n * (cA a n).1 + (cA a n).2, (cA a n).1)

def cC (a : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => (a n * (cC a n).1 + (cC a n).2, (cC a n).1)

lemma mob (x : ℕ → ℝ) (a : ℕ → ℤ) (h : ∀ n, (x n - a n) * x (n + 1) = 1) (n : ℕ) :
    x 0 * (((cC a n).1 : ℝ) * x n + ((cC a n).2 : ℝ)) =
      ((cA a n).1 : ℝ) * x n + ((cA a n).2 : ℝ) := by
  induction n with
  | zero => simp [cA, cC]
  | succ n ih =>
    have hn := h n
    simp only [cA, cC]
    push_cast
    linear_combination x (n + 1) * ih - (x 0 * ((cC a n).1 : ℝ) - ((cA a n).1 : ℝ)) * hn

lemma det (a : ℕ → ℤ) (n : ℕ) :
    (cA a n).1 * (cC a n).2 - (cA a n).2 * (cC a n).1 = (-1) ^ n := by
  induction n with
  | zero => simp [cA, cC]
  | succ n ih =>
    simp only [cA, cC, pow_succ]
    linear_combination -ih

lemma growth (a : ℕ → ℤ) (ha : ∀ n, 1 ≤ a n) (n : ℕ) :
    0 ≤ (cC a n).1 ∧ 0 ≤ (cC a n).2 ∧ (n : ℤ) ≤ (cC a n).1 + (cC a n).2 ∧
      (1 ≤ n → 1 ≤ (cC a n).1) := by
  induction n with
  | zero => simp [cC]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have han := ha n
    have hmul : (cC a n).1 ≤ a n * (cC a n).1 := le_mul_of_one_le_left h1 han
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [cC]
    · have h5 := h4 hpos
      simp only [cC]
      refine ⟨by linarith, h1, by push_cast; linarith, fun _ => by linarith⟩

lemma uniq (x y : ℕ → ℝ) (a : ℕ → ℤ) (ha : ∀ n, 1 ≤ a n)
    (hx : ∀ n, (x n - a n) * x (n + 1) = 1) (hy : ∀ n, (y n - a n) * y (n + 1) = 1)
    (hxa : ∀ n, (a n : ℝ) ≤ x n ∧ x n < a n + 1)
    (hya : ∀ n, (a n : ℝ) ≤ y n ∧ y n < a n + 1) :
    x 0 = y 0 := by
  by_contra hne
  have hpos : 0 < |x 0 - y 0| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x 0 - y 0|)
  have hn1 : 1 < |x 0 - y 0| * n := by
    have := (div_lt_iff₀ hpos).mp hn
    linarith
  have hnpos : (1 : ℝ) ≤ n := by
    have h0 : n ≠ 0 := by
      rintro rfl
      simp at hn1
      linarith
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  obtain ⟨g1, g2, g3, -⟩ := growth a ha n
  have mx := mob x a hx n
  have my := mob y a hy n
  have hd := det a n
  have hdR : ((cA a n).1 : ℝ) * ((cC a n).2 : ℝ) - ((cA a n).2 : ℝ) * ((cC a n).1 : ℝ) = (-1) ^ n := by
    exact_mod_cast hd
  have g1R : (0 : ℝ) ≤ ((cC a n).1 : ℝ) := by exact_mod_cast g1
  have g3R : (n : ℝ) ≤ ((cC a n).1 : ℝ) + ((cC a n).2 : ℝ) := by exact_mod_cast g3
  have han : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha n
  obtain ⟨hx1, hx2⟩ := hxa n
  obtain ⟨hy1, hy2⟩ := hya n
  generalize ((cA a n).1 : ℝ) = A at *
  generalize ((cA a n).2 : ℝ) = B at *
  generalize ((cC a n).1 : ℝ) = C at *
  generalize ((cC a n).2 : ℝ) = D at *
  have key : (x 0 - y 0) * ((C * x n + D) * (C * y n + D)) = (-1) ^ n * (x n - y n) := by
    rw [← hdR]
    linear_combination (C * y n + D) * mx - (C * x n + D) * my
  have hX : (n : ℝ) ≤ C * x n + D := by
    have : C * 1 ≤ C * x n := mul_le_mul_of_nonneg_left (by linarith) g1R
    linarith
  have hY : (n : ℝ) ≤ C * y n + D := by
    have : C * 1 ≤ C * y n := mul_le_mul_of_nonneg_left (by linarith) g1R
    linarith
  have habs : |x 0 - y 0| * ((C * x n + D) * (C * y n + D)) = |x n - y n| := by
    have hnn : (0 : ℝ) ≤ (C * x n + D) * (C * y n + D) := by nlinarith
    have h1 : |(x 0 - y 0) * ((C * x n + D) * (C * y n + D))| = |(-1) ^ n * (x n - y n)| :=
      congrArg abs key
    rw [abs_mul, abs_of_nonneg hnn, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
    exact h1
  have hlt : |x n - y n| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hge : |x 0 - y 0| * (n : ℝ) ≤ |x 0 - y 0| * ((C * x n + D) * (C * y n + D)) := by
    apply mul_le_mul_of_nonneg_left _ hpos.le
    nlinarith
  linarith

lemma cq_irr (m : ℕ) (hm : ¬ IsSquare m) (k : ℕ) : Irrational (cfRem (Real.sqrt m) k) := by
  induction k with
  | zero =>
    simp only [cfRem]
    exact irrational_sqrt_natCast_iff.mpr hm
  | succ k ih =>
    simp only [cfRem]
    exact (ih.sub_intCast _).inv

lemma cq_sub_pos (m : ℕ) (hm : ¬ IsSquare m) (k : ℕ) :
    0 < cfRem (Real.sqrt m) k - (⌊cfRem (Real.sqrt m) k⌋ : ℝ) ∧
      cfRem (Real.sqrt m) k - (⌊cfRem (Real.sqrt m) k⌋ : ℝ) < 1 := by
  have hirr := cq_irr m hm k
  have hne : cfRem (Real.sqrt m) k - (⌊cfRem (Real.sqrt m) k⌋ : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (hirr.ne_int _)
  refine ⟨lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _)) (Ne.symm hne), ?_⟩
  linarith [Int.lt_floor_add_one (cfRem (Real.sqrt m) k)]

lemma cq_rel (m : ℕ) (hm : ¬ IsSquare m) (k : ℕ) :
    (cfRem (Real.sqrt m) k - (cfTerm (Real.sqrt m) k : ℝ)) * cfRem (Real.sqrt m) (k + 1) = 1 := by
  obtain ⟨h0, -⟩ := cq_sub_pos m hm k
  simp only [cfRem, cfTerm]
  exact mul_inv_cancel₀ h0.ne'

lemma cq_gt_one (m : ℕ) (hm : ¬ IsSquare m) (k : ℕ) : 1 < cfRem (Real.sqrt m) (k + 1) := by
  obtain ⟨h0, h1⟩ := cq_sub_pos m hm k
  simp only [cfRem]
  exact (one_lt_inv₀ h0).mpr h1

lemma pq_ge_one (m : ℕ) (hm : ¬ IsSquare m) (k : ℕ) : 1 ≤ cfTerm (Real.sqrt m) (k + 1) := by
  unfold cfTerm
  apply Int.le_floor.mpr
  push_cast
  exact (cq_gt_one m hm k).le

lemma periodic_cq (m : ℕ) (hm : ¬ IsSquare m) (l : ℕ)
    (hper : ∀ k : ℕ, 1 ≤ k → cfTerm (Real.sqrt m) (k + l) = cfTerm (Real.sqrt m) k) :
    cfRem (Real.sqrt m) (1 + l) = cfRem (Real.sqrt m) 1 := by
  have hx : ∀ n, (cfRem (Real.sqrt m) (n + 1 + l) - (cfTerm (Real.sqrt m) (n + 1) : ℝ)) * cfRem (Real.sqrt m) (n + 1 + 1 + l) = 1 := by
    intro n
    have h := cq_rel m hm (n + 1 + l)
    rw [hper (n + 1) (by omega)] at h
    have e : n + 1 + 1 + l = n + 1 + l + 1 := by omega
    rw [e]
    exact h
  have hy : ∀ n, (cfRem (Real.sqrt m) (n + 1) - (cfTerm (Real.sqrt m) (n + 1) : ℝ)) * cfRem (Real.sqrt m) (n + 1 + 1) = 1 :=
    fun n => cq_rel m hm (n + 1)
  have hxa : ∀ n, ((cfTerm (Real.sqrt m) (n + 1) : ℤ) : ℝ) ≤ cfRem (Real.sqrt m) (n + 1 + l) ∧
      cfRem (Real.sqrt m) (n + 1 + l) < ((cfTerm (Real.sqrt m) (n + 1) : ℤ) : ℝ) + 1 := by
    intro n
    rw [← hper (n + 1) (by omega)]
    unfold cfTerm
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hya : ∀ n, ((cfTerm (Real.sqrt m) (n + 1) : ℤ) : ℝ) ≤ cfRem (Real.sqrt m) (n + 1) ∧
      cfRem (Real.sqrt m) (n + 1) < ((cfTerm (Real.sqrt m) (n + 1) : ℤ) : ℝ) + 1 := by
    intro n
    unfold cfTerm
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have h := uniq (fun n => cfRem (Real.sqrt m) (n + 1 + l)) (fun n => cfRem (Real.sqrt m) (n + 1)) (fun n => cfTerm (Real.sqrt m) (n + 1))
    (fun n => pq_ge_one m hm n) hx hy hxa hya
  simpa using h

lemma irr_lin (s : ℝ) (hs : Irrational s) (p q : ℤ) (h : (p : ℝ) * s + q = 0) :
    p = 0 ∧ q = 0 := by
  by_cases hp : p = 0
  · subst hp
    simp at h
    exact ⟨rfl, h⟩
  · exfalso
    apply hs
    refine ⟨(-q / p : ℚ), ?_⟩
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    push_cast
    field_simp
    linarith [mul_comm (p : ℝ) s]

lemma negpell (m : ℕ) (hm : ¬ IsSquare m) (l : ℕ)
    (hper : ∀ k : ℕ, 1 ≤ k → cfTerm (Real.sqrt m) (k + l) = cfTerm (Real.sqrt m) k) :
    ∃ X Y : ℤ, X ^ 2 - m * Y ^ 2 = (-1) ^ l := by
  have hz := periodic_cq m hm l hper
  have hmob := mob (fun n => cfRem (Real.sqrt m) (n + 1)) (fun n => cfTerm (Real.sqrt m) (n + 1))
    (fun n => cq_rel m hm (n + 1)) l
  have hdet := det (fun n => cfTerm (Real.sqrt m) (n + 1)) l
  have h0 := cq_rel m hm 0
  have hs2 : cfRem (Real.sqrt m) 0 ^ 2 = (m : ℝ) := by
    simp only [cfRem]
    exact Real.sq_sqrt (Nat.cast_nonneg m)
  have hirr : Irrational (cfRem (Real.sqrt m) 0) := cq_irr m hm 0
  have e : l + 1 = 1 + l := by omega
  simp only [zero_add] at hmob h0
  rw [e, hz] at hmob
  generalize (cA (fun n => cfTerm (Real.sqrt m) (n + 1)) l).1 = A at *
  generalize (cA (fun n => cfTerm (Real.sqrt m) (n + 1)) l).2 = B at *
  generalize (cC (fun n => cfTerm (Real.sqrt m) (n + 1)) l).1 = C at *
  generalize (cC (fun n => cfTerm (Real.sqrt m) (n + 1)) l).2 = D at *
  generalize cfRem (Real.sqrt m) 1 = z at *
  generalize cfTerm (Real.sqrt m) 0 = a0 at *
  generalize cfRem (Real.sqrt m) 0 = s at *
  have h1 : (C : ℝ) + D * (s - a0) = A * (s - a0) + B * (s - a0) ^ 2 := by
    linear_combination (s - a0) ^ 2 * hmob
      - ((C : ℝ) * ((s - a0) * z + 1) + ((D : ℝ) - A) * (s - a0)) * h0
  have hlin : ((D - A + 2 * a0 * B : ℤ) : ℝ) * s +
      ((C - D * a0 + A * a0 - B * m - B * a0 ^ 2 : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination h1 + (B : ℝ) * hs2
  obtain ⟨hp, hq⟩ := irr_lin s hirr _ _ hlin
  refine ⟨A - a0 * B, B, ?_⟩
  linear_combination hdet - (A - a0 * B) * hp + B * hq

lemma prime_mod (m : ℕ) (hm : ¬ IsSquare m) (l : ℕ) (hodd : Odd l)
    (hper : ∀ k : ℕ, 1 ≤ k → cfTerm (Real.sqrt m) (k + l) = cfTerm (Real.sqrt m) k) (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) :
    p % 4 ≠ 3 := by
  obtain ⟨X, Y, h⟩ := negpell m hm l hper
  rw [hodd.neg_one_pow] at h
  have hfact : Fact p.Prime := ⟨hp⟩
  have hm0 : ((m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpm
  have hc : ((X ^ 2 - m * Y ^ 2 : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by rw [h]
  push_cast at hc
  rw [hm0] at hc
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (X : ZMod p))
  linear_combination hc

end OMA.S_oeis_a065129

open OMA.S_oeis_a065129 in
theorem OMA.solution : type_of% @OMA.S_oeis_a065129.main := by
  intro m p hm hper hdvd
  rcases hper with ⟨_, rfl⟩ | ⟨hsq, hleast⟩
  · exact absurd (Nat.eq_zero_of_zero_dvd hdvd) hm.ne'
  · have hmem := hleast.1
    have key : Odd p → ∀ q : ℕ, q.Prime → q ∣ m → q % 4 ≠ 3 :=
      fun ho q hq hqm => prime_mod m hsq p ho hmem.2 q hq hqm
    constructor
    · by_cases hev : Even p
      · exact Or.inl hev
      · right
        have ho : Odd p := Nat.not_even_iff_odd.mp hev
        refine ⟨hmem.1, fun q hq hqp => ?_⟩
        have h3 := key ho q hq (hqp.trans hdvd)
        have h2 : q % 2 = 1 := Nat.odd_iff.mp (ho.of_dvd_nat hqp)
        omega
    · intro hmo
      have ho : Odd p := hmo.of_dvd_nat hdvd
      refine ⟨hm, fun q hq hqm => ?_⟩
      have h3 := key ho q hq hqm
      have h2 : q % 2 = 1 := Nat.odd_iff.mp (hmo.of_dvd_nat hqm)
      omega
