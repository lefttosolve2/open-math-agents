import OMAStatements.S_mo_505998
import Mathlib

/-!
Every clause is elementary. Writing d = s - 3x, the square equation becomes
k p = d^2 + 6xd + 12x^2 - 4n^2 and the two congruences become divisibilities of the two
defects; this gives the first five clauses. The explicit solutions are checked by
evaluation, the family with p = 2 uses s = 3x + 2 and k = 6x^2 + 6x + 2 - 2n^2, and the
final table is a bounded search: p at most 5000 forces |s| < 3500, and for every such s the
kernel checks that the divisor condition leaves only the listed pairs, a quotient at most 1,
or a quotient with a proper factor below 72.
-/

open OMA.S_mo_505998 in
theorem OMA.solution : type_of% @OMA.S_mo_505998.main := by
  have P1 : ∀ (n x k d : ℤ) (p : ℕ),
      Solves n x k (d + 3*x) p ↔
        Admissible n x ∧ p.Prime ∧
        (p : ℤ) ∣ cubicDefect n x k ∧ d ∣ quadraticDefect n x k ∧
        k*(p : ℤ) = primeNumerator n x d := by
    intro n x k d p
    constructor
    · rintro ⟨ha, hp, h1, h2, h3⟩
      refine ⟨ha, hp, ?_, ?_, ?_⟩
      · exact Int.modEq_iff_dvd.mp h1.symm
      · have h4 := (abs_dvd _ _).mp (Int.modEq_iff_dvd.mp h3.symm)
        rw [add_sub_cancel_right] at h4
        exact h4
      · show k * (p : ℤ) = d^2 + 6*x*d + 12*x^2 - 4*n^2
        linear_combination (-1 : ℤ) * h2
    · rintro ⟨ha, hp, h1, h3, h2⟩
      have h1' : (p : ℤ) ∣ k^2 - 64*cubic n x := h1
      have h2' : k * (p : ℤ) = d^2 + 6*x*d + 12*x^2 - 4*n^2 := h2
      have h3' : d ∣ k^2 - 64*(x^2 - n^2*x) := h3
      refine ⟨ha, hp, ?_, ?_, ?_⟩
      · exact (Int.modEq_iff_dvd.mpr h1').symm
      · linear_combination (-1 : ℤ) * h2'
      · rw [add_sub_cancel_right]
        exact (Int.modEq_iff_dvd.mpr ((abs_dvd _ _).mpr h3')).symm
  have P5 : ∀ (n x y s : ℤ) (p : ℕ), IntegralPoint n x y →
      (Solves n x (8*y) s p ↔
        Admissible n x ∧ p.Prime ∧
        s^2 = (8*y)*(p : ℤ) + 4*n^2 - 3*x^2 ∧ (s - 3*x) ∣ 64*x^2*(x - 1)) := by
    intro n x y s p hpt
    have hpt' : y^2 = x^3 - n^2*x := hpt
    have e : (8*y)^2 - 64*(x^2 - n^2*x) = 64*x^2*(x - 1) := by linear_combination 64*hpt'
    constructor
    · rintro ⟨ha, hp, -, h2, h3⟩
      refine ⟨ha, hp, h2, ?_⟩
      have hd := (abs_dvd _ _).mp (Int.modEq_iff_dvd.mp h3.symm)
      rw [e] at hd
      exact hd
    · rintro ⟨ha, hp, h2, hd⟩
      refine ⟨ha, hp, ?_, h2, ?_⟩
      · refine Int.modEq_iff_dvd.mpr (Dvd.intro 0 ?_)
        show (p : ℤ) * 0 = 64*(x^3 - n^2*x) - (8*y)^2
        linear_combination (64 : ℤ) * hpt'
      · have hd' : s - 3*x ∣ (8*y)^2 - 64*(x^2 - n^2*x) := by
          rw [e]
          exact hd
        exact (Int.modEq_iff_dvd.mpr ((abs_dvd _ _).mpr hd')).symm
  have mk : ∀ (n x k d s : ℤ) (p : ℕ), s = d + 3*x → p.Prime →
      (Admissible n x ∧ (p : ℤ) ∣ cubicDefect n x k ∧ d ∣ quadraticDefect n x k ∧
        k*(p : ℤ) = primeNumerator n x d) → Solves n x k s p :=
    fun n x k d s p hs hp h =>
      hs ▸ (P1 n x k d p).mpr ⟨h.1, hp, h.2.1, h.2.2.1, h.2.2.2⟩
  have F1 : ∀ row ∈ observations,
      row.k = 8*row.y ∧ 0 < row.y ∧ IntegralPoint row.n row.x row.y ∧
      Admissible row.n row.x ∧ 8*row.y*5000 + 4*row.n^2 - 3*row.x^2 < 3500^2 ∧
      ∀ ps ∈ row.solutions, ps.1 ≤ 5000 ∧ 2 ≤ ps.1 ∧
        (∀ m < 72, 2 ≤ m → m ∣ ps.1 → m = ps.1) ∧
        ps.2^2 = 8*row.y*(ps.1 : ℤ) + 4*row.n^2 - 3*row.x^2 ∧
        (ps.2 - 3*row.x) ∣ 64*row.x^2*(row.x - 1) := by
    decide +kernel
  have F2 : ∀ row ∈ observations, ∀ a < 20, ∀ b < 20, ∀ e < 20,
      decide (((((400*a + 20*b + e : ℕ) : ℤ) - 3500) - 3*row.x) ∣ 64*row.x^2*(row.x - 1) ∧
        (8*row.y) ∣ ((((400*a + 20*b + e : ℕ) : ℤ) - 3500)^2 - (4*row.n^2 - 3*row.x^2)) ∧
        (((400*a + 20*b + e : ℕ) : ℤ) - 3500)^2 - (4*row.n^2 - 3*row.x^2) ≤ 5000*(8*row.y)) = true →
      (decide (∃ ps ∈ row.solutions, ps.1 = (((((400*a + 20*b + e : ℕ) : ℤ) - 3500)^2 - (4*row.n^2 - 3*row.x^2)) / (8*row.y)).toNat ∧ ps.2 = (((400*a + 20*b + e : ℕ) : ℤ) - 3500)) ||
        decide ((((((400*a + 20*b + e : ℕ) : ℤ) - 3500)^2 - (4*row.n^2 - 3*row.x^2)) / (8*row.y)) ≤ 1) ||
        decide (∃ m : ℕ, m < 72 ∧ 2 ≤ m ∧ (m : ℤ) < (((((400*a + 20*b + e : ℕ) : ℤ) - 3500)^2 - (4*row.n^2 - 3*row.x^2)) / (8*row.y)) ∧ (m : ℤ) ∣ (((((400*a + 20*b + e : ℕ) : ℤ) - 3500)^2 - (4*row.n^2 - 3*row.x^2)) / (8*row.y)))) = true := by
    decide +kernel
  refine ⟨P1, ?_, ?_, ?_, P5, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x k p hk
    constructor
    · rintro ⟨s, hs⟩
      have hs' : Solves n x k (s - 3*x + 3*x) p := by rwa [sub_add_cancel]
      obtain ⟨ha, hp, h1, h3, h2⟩ := (P1 n x k (s - 3*x) p).mp hs'
      refine ⟨ha, hp, h1, s - 3*x, h3, Dvd.intro _ h2, ?_⟩
      rw [← h2]
      exact (Int.mul_ediv_cancel_left _ hk).symm
    · rintro ⟨ha, hp, h1, d, h3, hkd, hpe⟩
      refine ⟨d + 3*x, (P1 n x k d p).mpr ⟨ha, hp, h1, h3, ?_⟩⟩
      rw [hpe]
      exact Int.mul_ediv_cancel' hkd
  · intro n x k
    constructor
    · intro h
      have h0 : k^2 - 64*cubic n x = 0 := h
      have h' : k^2 = 64*cubic n x := by linarith
      have h64 : (8 : ℤ)^2 ∣ k^2 := Dvd.intro (cubic n x) (by rw [h']; norm_num)
      obtain ⟨y, hy⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp h64
      refine ⟨y, hy, ?_⟩
      rw [hy] at h'
      have h3 : 64 * y^2 = 64 * cubic n x := by linear_combination h'
      exact mul_left_cancel₀ (by norm_num) h3
    · rintro ⟨y, hk, hy⟩
      have hy' : y^2 = cubic n x := hy
      show k^2 - 64*cubic n x = 0
      rw [hk, ← hy']
      ring
  · rintro n x k s p ⟨-, -, h1, -, h3⟩
    constructor
    · intro hne
      have hd : (p : ℤ) ∣ cubicDefect n x k := Int.modEq_iff_dvd.mp h1.symm
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hd)
    · intro hne
      have hd : s - 3*x ∣ quadraticDefect n x k :=
        (abs_dvd _ _).mp (Int.modEq_iff_dvd.mp h3.symm)
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hd)
  · refine ⟨⟨6, show (6 : ℤ)^2 = (-4)^3 - 5^2*(-4) by norm_num⟩, ?_,
      mk 5 (-7) 24 20 (-1) 2 (by norm_num) (by norm_num) (by decide +kernel),
      mk 5 (-7) 24 16 (-5) 3 (by norm_num) (by norm_num) (by decide +kernel),
      mk 5 (-7) 24 (-16) (-37) 59 (by norm_num) (by norm_num) (by decide +kernel)⟩
    rintro ⟨y, hy⟩
    have hy' : y^2 = (-7)^3 - 5^2*(-7) := hy
    have h2 : y^2 = -168 := by rw [hy']; norm_num
    linarith [sq_nonneg y]
  · refine ⟨⟨48, show (48 : ℤ)^2 = (-2)^3 - 34^2*(-2) by norm_num⟩, ?_,
      mk 34 (-12) 528 112 76 3 (by norm_num) (by norm_num) (by decide +kernel),
      mk 34 (-12) 528 224 188 59 (by norm_num) (by norm_num) (by decide +kernel)⟩
    rintro ⟨y, hy⟩
    have hy' : y^2 = (-12)^3 - 34^2*(-12) := hy
    have h2 : y^2 = 12144 := by rw [hy']; norm_num
    rcases le_or_gt y (-111) with h3 | h3
    · have h4 := mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 111) (by linarith : (111 : ℤ) ≤ -y)
      linarith
    · rcases le_or_gt 111 y with h5 | h5
      · have h4 := mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 111) h5
        linarith
      · have h4 := sq_le_sq' (by linarith : -110 ≤ y) (by linarith : y ≤ 110)
        linarith
  · refine ⟨?_, mk 17 10 84 2 32 2 (by norm_num) (by norm_num) (by decide +kernel),
      mk 17 10 84 8 38 7 (by norm_num) (by norm_num) (by decide +kernel)⟩
    rintro ⟨y, hy⟩
    have hy' : y^2 = 10^3 - 17^2*10 := hy
    have h2 : y^2 = -1890 := by rw [hy']; norm_num
    linarith [sq_nonneg y]
  · intro n bound
    obtain ⟨x, hxb, hxn⟩ : ∃ x : ℤ, bound < x ∧ |n| < x :=
      ⟨|bound| + |n| + 1, by linarith [le_abs_self bound, abs_nonneg n],
        by linarith [abs_nonneg bound]⟩
    have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg n) hxn
    have hn2 : n^2 < x^2 :=
      sq_lt_sq' (by linarith [neg_abs_le n]) (lt_of_le_of_lt (le_abs_self n) hxn)
    refine ⟨x, 6*x^2 + 6*x + 2 - 2*n^2, 2 + 3*x, hxb, by linarith [sq_nonneg x], by linarith, ?_⟩
    refine (P1 n x (6*x^2 + 6*x + 2 - 2*n^2) 2 2).mpr
      ⟨⟨hx0.ne', (lt_of_le_of_lt (le_abs_self n) hxn).ne',
        (lt_of_le_of_lt (neg_le_abs n) hxn).ne'⟩, Nat.prime_two,
        Dvd.intro (2*(3*x^2 + 3*x + 1 - n^2)^2 - 32*(x^3 - n^2*x)) ?_,
        Dvd.intro (2*(3*x^2 + 3*x + 1 - n^2)^2 - 32*(x^2 - n^2*x)) ?_, ?_⟩
    · simp only [cubicDefect, cubic]
      push_cast
      ring
    · simp only [quadraticDefect]
      ring
    · simp only [primeNumerator]
      push_cast
      ring
  · intro row hrow
    obtain ⟨hk, hy, hpt, hadm, hbound, hsol⟩ := F1 row hrow
    refine ⟨hk, hpt, ?_⟩
    intro p s
    rw [hk, P5 row.n row.x row.y s p hpt]
    constructor
    · rintro ⟨hp5, -, hpr, hs2, hdvd⟩
      have hpz : (p : ℤ) ≤ 5000 := by exact_mod_cast hp5
      have hmul : 8*row.y*(p : ℤ) ≤ 8*row.y*5000 :=
        mul_le_mul_of_nonneg_left hpz (by linarith)
      have hslt : s^2 < 3500^2 := by linarith
      obtain ⟨hs1, hs3⟩ := abs_lt_of_sq_lt_sq' hslt (by norm_num)
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = s + 3500 :=
        ⟨(s + 3500).toNat, Int.toNat_of_nonneg (by linarith)⟩
      have ht8 : t < 8000 := by omega
      have h := F2 row hrow (t / 400) (by omega) (t % 400 / 20) (by omega) (t % 20) (by omega)
      have hts : ((400 * (t / 400) + 20 * (t % 400 / 20) + t % 20 : ℕ) : ℤ) - 3500 = s := by
        have h400 : 400 * (t / 400) + 20 * (t % 400 / 20) + t % 20 = t := by omega
        rw [h400]
        omega
      rw [hts] at h
      have hq : s^2 - (4*row.n^2 - 3*row.x^2) = 8*row.y*(p : ℤ) := by linarith
      have hy8 : 8*row.y ≠ 0 := by linarith
      have hdiv : (s^2 - (4*row.n^2 - 3*row.x^2)) / (8*row.y) = (p : ℤ) := by
        rw [hq]
        exact Int.mul_ediv_cancel_left _ hy8
      have h1 := h (decide_eq_true ⟨hdvd, Dvd.intro _ hq.symm, by rw [hq]; linarith⟩)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      rw [hdiv] at h1
      rcases h1 with (⟨ps, hps, hps1, hps2⟩ | h1) | ⟨m, -, hm2, hmp, hmd⟩
      · rw [Int.toNat_natCast] at hps1
        have hpe : ps = (p, s) := Prod.ext hps1 hps2
        rw [hpe] at hps
        exact hps
      · exfalso
        have h2 := hpr.two_le
        omega
      · exfalso
        have hmd' : m ∣ p := Int.natCast_dvd_natCast.mp hmd
        rcases (Nat.dvd_prime hpr).mp hmd' with h2 | h2
        · omega
        · omega
    · intro hmem
      obtain ⟨h5, h2, hnd, heq, hdv⟩ : p ≤ 5000 ∧ 2 ≤ p ∧
          (∀ m < 72, 2 ≤ m → m ∣ p → m = p) ∧
          s^2 = 8*row.y*(p : ℤ) + 4*row.n^2 - 3*row.x^2 ∧
          (s - 3*row.x) ∣ 64*row.x^2*(row.x - 1) := hsol (p, s) hmem
      refine ⟨h5, hadm, ?_, heq, hdv⟩
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
      have hmf := Nat.minFac_prime (by omega : p ≠ 1)
      have hlt : p.minFac < 72 := by
        by_contra hge
        have h72 : 72 ≤ p.minFac := by omega
        nlinarith
      have hmp := hnd p.minFac hlt hmf.two_le (Nat.minFac_dvd p)
      rw [hmp] at hmf
      exact hnp hmf
