import OMAStatements.S_mo_131371
import Mathlib

namespace OMA.MO131371
open OMA.S_mo_131371

lemma cos_facts : 0 < Real.cos (Real.pi / 5) ∧
    4 * Real.cos (Real.pi / 5) ^ 2 - 2 * Real.cos (Real.pi / 5) - 1 = 0 := by
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  exact Real.quadratic_root_cos_pi_div_five

lemma a_lo : (610:ℝ) / 233 ≤ a := by
  obtain ⟨hc, hq⟩ := cos_facts
  set c := Real.cos (Real.pi / 5)
  have ha : a = 2 * c + 1 := by unfold a; linarith
  rw [ha]
  by_contra hlt
  push Not at hlt
  have hle : c ≤ 377 / 466 := by linarith
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hle)]

lemma a_hi : a ≤ (987:ℝ) / 377 := by
  obtain ⟨hc, hq⟩ := cos_facts
  set c := Real.cos (Real.pi / 5)
  have ha : a = 2 * c + 1 := by unfold a; linarith
  rw [ha]
  by_contra hlt
  push Not at hlt
  have hge : 305 / 377 ≤ c := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hge) (by linarith : (0:ℝ) ≤ c + 305 / 377 - 1 / 2)]

lemma le_rpow_of_pow {L y : ℝ} {p q : ℕ} (hq : q ≠ 0) (hy : 0 ≤ y) (hL : L ^ q ≤ y ^ p) :
    L ≤ y ^ ((p:ℝ) / q) := by
  by_contra h
  push Not at h
  have h2 := pow_lt_pow_left₀ h (Real.rpow_nonneg hy _) hq
  rw [← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy, div_mul_cancel₀ (p:ℝ) (by exact_mod_cast hq),
    Real.rpow_natCast] at h2
  linarith

lemma rpow_le_of_pow {U y : ℝ} {p q : ℕ} (hq : q ≠ 0) (hy : 0 ≤ y) (hU : 0 ≤ U)
    (h : y ^ p ≤ U ^ q) : y ^ ((p:ℝ) / q) ≤ U := by
  by_contra h'
  push Not at h'
  have h2 := pow_lt_pow_left₀ h' hU hq
  rw [← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy, div_mul_cancel₀ (p:ℝ) (by exact_mod_cast hq),
    Real.rpow_natCast] at h2
  linarith

lemma pow_ge1 {lo hi L U x : ℝ} (hlo : 1 ≤ lo) (h1 : lo ≤ x) (h2 : x ≤ hi) (hL : 0 ≤ L)
    (hU : 0 ≤ U) (hLq : L ^ 233 ≤ lo ^ 610) (hUq : hi ^ 987 ≤ U ^ 377) :
    L ≤ x ^ a ∧ x ^ a ≤ U := by
  have hx1 : 1 ≤ x := le_trans hlo h1
  constructor
  · have s1 : L ≤ lo ^ (((610:ℕ):ℝ) / ((233:ℕ):ℝ)) := le_rpow_of_pow (by norm_num) (by linarith) hLq
    have s2 : lo ^ (((610:ℕ):ℝ) / ((233:ℕ):ℝ)) ≤ x ^ (((610:ℕ):ℝ) / ((233:ℕ):ℝ)) :=
      Real.rpow_le_rpow (by linarith) h1 (by norm_num)
    have s3 : x ^ (((610:ℕ):ℝ) / ((233:ℕ):ℝ)) ≤ x ^ a :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by have := a_lo; push_cast; linarith)
    linarith
  · have s1 : hi ^ (((987:ℕ):ℝ) / ((377:ℕ):ℝ)) ≤ U := rpow_le_of_pow (by norm_num) (by linarith) hU hUq
    have s2 : x ^ (((987:ℕ):ℝ) / ((377:ℕ):ℝ)) ≤ hi ^ (((987:ℕ):ℝ) / ((377:ℕ):ℝ)) :=
      Real.rpow_le_rpow (by linarith) h2 (by norm_num)
    have s3 : x ^ a ≤ x ^ (((987:ℕ):ℝ) / ((377:ℕ):ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by have := a_hi; push_cast; linarith)
    linarith

lemma pow_le1 {lo hi L U x : ℝ} (hlo : 0 < lo) (hhi : hi ≤ 1) (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hLq : L ^ 377 ≤ lo ^ 987) (hUq : hi ^ 610 ≤ U ^ 233) :
    L ≤ x ^ a ∧ x ^ a ≤ U := by
  have hx0 : 0 < x := lt_of_lt_of_le hlo h1
  have hx1 : x ≤ 1 := le_trans h2 hhi
  constructor
  · have s1 : L ≤ lo ^ (((987:ℕ):ℝ) / ((377:ℕ):ℝ)) := le_rpow_of_pow (by norm_num) hlo.le hLq
    have s2 : lo ^ (((987:ℕ):ℝ) / ((377:ℕ):ℝ)) ≤ x ^ (((987:ℕ):ℝ) / ((377:ℕ):ℝ)) :=
      Real.rpow_le_rpow hlo.le h1 (by norm_num)
    have s3 : x ^ (((987:ℕ):ℝ) / ((377:ℕ):ℝ)) ≤ x ^ a :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by have := a_hi; push_cast; linarith)
    linarith
  · have s1 : hi ^ (((610:ℕ):ℝ) / ((233:ℕ):ℝ)) ≤ U :=
      rpow_le_of_pow (by norm_num) (by linarith) hU hUq
    have s2 : x ^ (((610:ℕ):ℝ) / ((233:ℕ):ℝ)) ≤ hi ^ (((610:ℕ):ℝ) / ((233:ℕ):ℝ)) :=
      Real.rpow_le_rpow hx0.le h2 (by norm_num)
    have s3 : x ^ a ≤ x ^ (((610:ℕ):ℝ) / ((233:ℕ):ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by have := a_lo; push_cast; linarith)
    linarith

lemma qle (A B C D n m : ℕ) (hB : 0 < B) (hD : 0 < D) (h : A ^ n * D ^ m ≤ C ^ m * B ^ n) :
    ((A:ℝ) / B) ^ n ≤ ((C:ℝ) / D) ^ m := by
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma qle2 (A B C D n1 n2 m1 m2 : ℕ) (hB : 0 < B) (hD : 0 < D)
    (h : (A ^ n1) ^ n2 * (D ^ m1) ^ m2 ≤ (C ^ m1) ^ m2 * (B ^ n1) ^ n2) :
    ((A:ℝ) / B) ^ (n1 * n2) ≤ ((C:ℝ) / D) ^ (m1 * m2) := by
  rw [pow_mul, pow_mul, div_pow, div_pow, div_pow, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma step_bound {z P y Lp Up l h nlo nhi : ℝ} (hz : z = (P + 1) / y) (hP1 : Lp ≤ P)
    (hP2 : P ≤ Up) (hy1 : l ≤ y) (hy2 : y ≤ h) (hl : 0 < l) (hLp : 0 ≤ Lp + 1)
    (h1 : nlo * h ≤ Lp + 1) (h2 : Up + 1 ≤ nhi * l) : nlo ≤ z ∧ z ≤ nhi := by
  have hy : 0 < y := lt_of_lt_of_le hl hy1
  have hh : 0 < h := lt_of_lt_of_le hy hy2
  rw [hz]
  constructor
  · rw [le_div_iff₀ hy]
    rcases le_or_gt 0 nlo with hn | hn
    · nlinarith
    · nlinarith
  · rw [div_le_iff₀ hy]
    nlinarith

noncomputable def xs : ℕ → ℝ
  | 0 => 13 / 5
  | 1 => 19 / 20
  | (n + 2) => ((if Even (n + 1) then xs (n + 1) ^ a else xs (n + 1) ^ (1:ℝ)) + 1) / xs n

lemma xs_rec (n : ℕ) :
    xs (n + 2) = ((if Even (n + 1) then xs (n + 1) ^ a else xs (n + 1) ^ (1:ℝ)) + 1) / xs n := by
  rw [xs]

lemma xs_pos : ∀ n, 0 < xs n := by
  have : ∀ n, 0 < xs n ∧ 0 < xs (n + 1) := by
    intro n
    induction n with
    | zero => constructor <;> norm_num [xs]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [xs_rec]
      have hnn : 0 ≤ (if Even (n + 1) then xs (n + 1) ^ a else xs (n + 1) ^ (1:ℝ)) := by
        split_ifs <;> exact Real.rpow_nonneg ih.2.le _
      exact div_pos (by linarith) ih.1
  exact fun n => (this n).1

lemma xs_recur : ∀ i, 1 ≤ i →
    xs (i - 1) * xs (i + 1) = (if Even i then xs i ^ a else xs i ^ (1:ℝ)) + 1 := by
  intro i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show n + 1 + 1 = n + 2 by ring, xs_rec]
  have := xs_pos n
  field_simp

lemma chain : (19/20 : ℝ) < xs 15 := by
  have b0 : (13/5 : ℝ) ≤ xs 0 ∧ xs 0 ≤ (13/5 : ℝ) := by norm_num [xs]
  have b1 : (19/20 : ℝ) ≤ xs 1 ∧ xs 1 ≤ (19/20 : ℝ) := by norm_num [xs]
  have e2 : xs 2 = (xs 1 + 1) / xs 0 := by
    have h := xs_rec 0; rw [if_neg (by decide), Real.rpow_one] at h; exact h
  have p1 : (19/20 : ℝ) ≤ xs 1 ∧ xs 1 ≤ (19/20 : ℝ) := b1
  have b2 : (3/4 : ℝ) ≤ xs 2 ∧ xs 2 ≤ (3/4 : ℝ) :=
    step_bound e2 p1.1 p1.2 b0.1 b0.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : xs 3 = (xs 2 ^ a + 1) / xs 1 := by
    have h := xs_rec 1; rw [if_pos (by decide)] at h; exact h
  have p2 := pow_le1 (lo := (3/4 : ℝ)) (hi := (3/4 : ℝ)) (L := (4708751/10000000 : ℝ)) (U := (4708767/10000000 : ℝ))
    (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 4708751 10000000 3 4 13 29 21 47 (by norm_num) (by norm_num) (by decide))
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 3 4 4708767 10000000 10 61 233 1 (by norm_num) (by norm_num) (by decide))
  have b3 : (3096579/2000000 : ℝ) ≤ xs 3 ∧ xs 3 ≤ (15482913/10000000 : ℝ) :=
    step_bound e3 p2.1 p2.2 b1.1 b1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : xs 4 = (xs 3 + 1) / xs 2 := by
    have h := xs_rec 2; rw [if_neg (by decide), Real.rpow_one] at h; exact h
  have p3 : (3096579/2000000 : ℝ) ≤ xs 3 ∧ xs 3 ≤ (15482913/10000000 : ℝ) := b3
  have b4 : (33977193/10000000 : ℝ) ≤ xs 4 ∧ xs 4 ≤ (16988609/5000000 : ℝ) :=
    step_bound e4 p3.1 p3.2 b2.1 b2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e5 : xs 5 = (xs 4 ^ a + 1) / xs 3 := by
    have h := xs_rec 3; rw [if_pos (by decide)] at h; exact h
  have p4 := pow_ge1 (lo := (33977193/10000000 : ℝ)) (hi := (16988609/5000000 : ℝ)) (L := (245845659/10000000 : ℝ)) (U := (122924779/5000000 : ℝ))
    (by norm_num) b4.1 b4.2 (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 245845659 10000000 33977193 10000000 233 1 10 61 (by norm_num) (by norm_num) (by decide))
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 16988609 5000000 122924779 5000000 21 47 13 29 (by norm_num) (by norm_num) (by decide))
  have b5 : (82621939/5000000 : ℝ) ≤ xs 5 ∧ xs 5 ≤ (165246589/10000000 : ℝ) :=
    step_bound e5 p4.1 p4.2 b3.1 b3.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e6 : xs 6 = (xs 5 + 1) / xs 4 := by
    have h := xs_rec 4; rw [if_neg (by decide), Real.rpow_one] at h; exact h
  have p5 : (82621939/5000000 : ℝ) ≤ xs 5 ∧ xs 5 ≤ (165246589/10000000 : ℝ) := b5
  have b6 : (12894219/2500000 : ℝ) ≤ xs 6 ∧ xs 6 ≤ (51577713/10000000 : ℝ) :=
    step_bound e6 p5.1 p5.2 b4.1 b4.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e7 : xs 7 = (xs 6 ^ a + 1) / xs 5 := by
    have h := xs_rec 5; rw [if_pos (by decide)] at h; exact h
  have p6 := pow_ge1 (lo := (12894219/2500000 : ℝ)) (hi := (51577713/10000000 : ℝ)) (L := (733205347/10000000 : ℝ)) (U := (146650039/2000000 : ℝ))
    (by norm_num) b6.1 b6.2 (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 733205347 10000000 12894219 2500000 233 1 10 61 (by norm_num) (by norm_num) (by decide))
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 51577713 10000000 146650039 2000000 21 47 13 29 (by norm_num) (by norm_num) (by decide))
  have b7 : (44975533/10000000 : ℝ) ≤ xs 7 ∧ xs 7 ≤ (22489493/5000000 : ℝ) :=
    step_bound e7 p6.1 p6.2 b5.1 b5.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e8 : xs 8 = (xs 7 + 1) / xs 6 := by
    have h := xs_rec 6; rw [if_neg (by decide), Real.rpow_one] at h; exact h
  have p7 : (44975533/10000000 : ℝ) ≤ xs 7 ∧ xs 7 ≤ (22489493/5000000 : ℝ) := b7
  have b8 : (1332347/1250000 : ℝ) ≤ xs 8 ∧ xs 8 ≤ (532981/500000 : ℝ) :=
    step_bound e8 p7.1 p7.2 b6.1 b6.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e9 : xs 9 = (xs 8 ^ a + 1) / xs 7 := by
    have h := xs_rec 7; rw [if_pos (by decide)] at h; exact h
  have p8 := pow_ge1 (lo := (1332347/1250000 : ℝ)) (hi := (532981/500000 : ℝ)) (L := (11817851/10000000 : ℝ)) (U := (1182031/1000000 : ℝ))
    (by norm_num) b8.1 b8.2 (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 11817851 10000000 1332347 1250000 233 1 10 61 (by norm_num) (by norm_num) (by decide))
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 532981 500000 1182031 1000000 21 47 13 29 (by norm_num) (by norm_num) (by decide))
  have b9 : (1212669/2500000 : ℝ) ≤ xs 9 ∧ xs 9 ≤ (1212899/2500000 : ℝ) :=
    step_bound e9 p8.1 p8.2 b7.1 b7.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e10 : xs 10 = (xs 9 + 1) / xs 8 := by
    have h := xs_rec 8; rw [if_neg (by decide), Real.rpow_one] at h; exact h
  have p9 : (1212669/2500000 : ℝ) ≤ xs 9 ∧ xs 9 ≤ (1212899/2500000 : ℝ) := b9
  have b10 : (217683/156250 : ℝ) ≤ xs 10 ∧ xs 10 ≤ (13933679/10000000 : ℝ) :=
    step_bound e10 p9.1 p9.2 b8.1 b8.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e11 : xs 11 = (xs 10 ^ a + 1) / xs 9 := by
    have h := xs_rec 9; rw [if_pos (by decide)] at h; exact h
  have p10 := pow_ge1 (lo := (217683/156250 : ℝ)) (hi := (13933679/10000000 : ℝ)) (L := (23823603/10000000 : ℝ)) (U := (23832501/10000000 : ℝ))
    (by norm_num) b10.1 b10.2 (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 23823603 10000000 217683 156250 233 1 10 61 (by norm_num) (by norm_num) (by decide))
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 13933679 10000000 23832501 10000000 21 47 13 29 (by norm_num) (by norm_num) (by decide))
  have b11 : (13943289/2000000 : ℝ) ≤ xs 11 ∧ xs 11 ≤ (69748013/10000000 : ℝ) :=
    step_bound e11 p10.1 p10.2 b9.1 b9.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e12 : xs 12 = (xs 11 + 1) / xs 10 := by
    have h := xs_rec 10; rw [if_neg (by decide), Real.rpow_one] at h; exact h
  have p11 : (13943289/2000000 : ℝ) ≤ xs 11 ∧ xs 11 ≤ (69748013/10000000 : ℝ) := b11
  have b12 : (2860567/500000 : ℝ) ≤ xs 12 ∧ xs 12 ≤ (57242077/10000000 : ℝ) :=
    step_bound e12 p11.1 p11.2 b10.1 b10.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e13 : xs 13 = (xs 12 ^ a + 1) / xs 11 := by
    have h := xs_rec 11; rw [if_pos (by decide)] at h; exact h
  have p12 := pow_ge1 (lo := (2860567/500000 : ℝ)) (hi := (57242077/10000000 : ℝ)) (L := (480925383/5000000 : ℝ)) (U := (481611687/5000000 : ℝ))
    (by norm_num) b12.1 b12.2 (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 480925383 5000000 2860567 500000 233 1 10 61 (by norm_num) (by norm_num) (by decide))
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 57242077 10000000 481611687 5000000 21 47 13 29 (by norm_num) (by norm_num) (by decide))
  have b13 : (34834353/2500000 : ℝ) ≤ xs 13 ∧ xs 13 ≤ (13959739/1000000 : ℝ) :=
    step_bound e13 p12.1 p12.2 b11.1 b11.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e14 : xs 14 = (xs 13 + 1) / xs 12 := by
    have h := xs_rec 12; rw [if_neg (by decide), Real.rpow_one] at h; exact h
  have p13 : (34834353/2500000 : ℝ) ≤ xs 13 ∧ xs 13 ≤ (13959739/1000000 : ℝ) := b13
  have b14 : (26088747/10000000 : ℝ) ≤ xs 14 ∧ xs 14 ≤ (13074103/5000000 : ℝ) :=
    step_bound e14 p13.1 p13.2 b12.1 b12.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e15 : xs 15 = (xs 14 ^ a + 1) / xs 13 := by
    have h := xs_rec 13; rw [if_pos (by decide)] at h; exact h
  have p14 := pow_ge1 (lo := (26088747/10000000 : ℝ)) (hi := (13074103/5000000 : ℝ)) (L := (123107711/10000000 : ℝ)) (U := (7740311/625000 : ℝ))
    (by norm_num) b14.1 b14.2 (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 123107711 10000000 26088747 10000000 233 1 10 61 (by norm_num) (by norm_num) (by decide))
    (by simpa only [Nat.cast_ofNat, Nat.reduceMul] using qle2 13074103 5000000 7740311 625000 21 47 13 29 (by norm_num) (by norm_num) (by decide))
  have b15 : (4767557/5000000 : ℝ) ≤ xs 15 ∧ xs 15 ≤ (4802909/5000000 : ℝ) :=
    step_bound e15 p14.1 p14.2 b13.1 b13.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := b15.1
  linarith [show (19/20 : ℝ) < 4767557/5000000 by norm_num]

end OMA.MO131371

open OMA.MO131371 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131371.main) := by
  intro h
  have h15 := h xs xs_pos xs_recur 1
  have e1 : xs 1 = 19 / 20 := by norm_num [xs]
  have := chain
  rw [show (1 + 14 : ℕ) = 15 from rfl, e1] at h15
  linarith
