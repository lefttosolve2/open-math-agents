import OMAReductions.R_OeisA238568_conjecture_3_R2
import Mathlib

/-
# A prime with rank offset below π(x)

We prove a uniform version of the interval step, with no square assumption.
For 10000 ≤ x < 4000000 a short list of certified primes covers every
integer x. Above that range the two one-sided theta estimates below suffice.
The elementary lower bound on π(x) leaves room for the shift by one as
well as the strict inequality in the original rank constraint.

Both remaining estimates are weaker than the two sides of Dusart’s
bound |θ(x) - x| ≤ x / (5 log² x) for x ≥ 3594641
(Estimates of some functions over primes without R.H., arXiv:1002.0442).
-/

namespace OMA.R_OeisA238568_conjecture_3_R2_H2_R1

open Chebyshev Real Finset Nat
open scoped Chebyshev

/-- An upper estimate at the left endpoint. -/
def H1 : Prop := ∀ x : ℝ, 4000000 ≤ x → (theta x - x) * Real.log x ≤ x / 5

/-- A lower estimate at the right endpoint. -/
def H2 : Prop := ∀ y : ℝ, 4000000 ≤ y → (y - theta y) * Real.log y ≤ y / 5

lemma rank_margin (x : ℕ) (hx : 10000 ≤ x) :
    (x : ℝ) / 2 + 2 * Real.log x < (primeCounting x : ℝ) * Real.log x := by
  have hx' : (10000 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog : 0 < Real.log x := log_pos (by linarith)
  have hcheb := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge x)
  -- Bound log (x + 1) by the tangent line at 1024.
  have hscale := log_le_sub_one_of_pos
    (show 0 < ((x : ℝ) + 1) / 2 ^ 10 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hscale
  norm_num at hscale
  have hmono := Real.log_le_log (show 0 < (x : ℝ) by positivity)
    (show (x : ℝ) ≤ x + 1 by linarith)
  have hprod := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg x)
  linarith only [hx', hscale, Real.log_two_lt_d9, hmono, hprod, hcheb]

/-- Every composite in the range has a prime divisor at most 2010.
A single gcd with 2010! therefore tests the product of the witnesses. -/
lemma certified_prime {q : ℕ} (hq : 2 ≤ q) (hb : q < 2011 * 2011)
    (hg : Nat.Coprime q (Nat.factorial 2010)) : q.Prime := by
  have hm := (Nat.coprime_factorial_iff (by omega : q ≠ 1)).mp hg
  refine Nat.prime_def_le_sqrt.mpr ⟨hq, ?_⟩
  intro m hm2 hms hdiv
  have hsmall := Nat.sqrt_lt.mpr hb
  have hmin := Nat.minFac_le_of_dvd hm2 hdiv
  omega

/-- Take the first entry strictly above x. Its predecessor is at most x. -/
lemma cover_chain (x a b : ℕ) (mid : List ℕ) (ha : a ≤ x) (hb : x < b)
    (hc : (a :: (mid ++ [b])).IsChain
      (fun u v => 2 ≤ v ∧ v < 2011 * 2011 ∧ 32 * v ≤ 33 * u))
    (hg : Nat.Coprime (mid ++ [b]).prod (Nat.factorial 2010)) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ 32 * (q - x) ≤ x := by
  induction mid generalizing a with
  | nil =>
    obtain ⟨hb2, hsmall, hclose⟩ := (List.isChain_cons_cons.mp hc).1
    simp only [List.nil_append, List.prod_cons, List.prod_nil, mul_one] at hg
    exact ⟨b, certified_prime hb2 hsmall hg, hb, by omega⟩
  | cons c mid ih =>
    obtain ⟨⟨hc2, hsmall, hclose⟩, htail⟩ := List.isChain_cons_cons.mp hc
    rw [List.cons_append, List.prod_cons, Nat.coprime_mul_iff_left] at hg
    by_cases h : x < c
    · exact ⟨c, certified_prime hc2 hsmall hg.1, h, by omega⟩
    · exact ih c (by omega) htail hg.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma finite_cover (x : ℕ) (hx : 10000 ≤ x) (h : x < 4000000) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ 32 * (q - x) ≤ x := by
  refine cover_chain x 10000 4039447
    [10303, 10613, 10939, 11279, 11621, 11981, 12347, 12721, 13109,
     13513, 13933, 14347, 14783, 15241, 15683, 16141, 16633, 17137,
     17669, 18217, 18773, 19333, 19937, 20551, 21193, 21851, 22531,
     23227, 23929, 24671, 25439, 26227, 27043, 27883, 28753, 29641,
     30559, 31513, 32497, 33503, 34549, 35617, 36721, 37861, 39043,
     40253, 41507, 42797, 44131, 45503, 46919, 48383, 49891, 51449,
     53051, 54679, 56383, 58129, 59929, 61781, 63709, 65699, 67751,
     69859, 72031, 74279, 76597, 78989, 81457, 83987, 86599, 89303,
     92083, 94951, 97883, 100937, 104089, 107339, 110681, 114113, 117679,
     121351, 125141, 129049, 133073, 137219, 141499, 145903, 150439, 155137,
     159979, 164963, 170111, 175411, 180883, 186481, 192307, 198313, 204509,
     210869, 217457, 224251, 231241, 238463, 245911, 253573, 261467, 269623,
     278041, 286721, 295663, 304901, 314423, 324239, 334363, 344807, 355573,
     366683, 378137, 389953, 402139, 414703, 427621, 440983, 454763, 468973,
     483619, 498691, 514271, 530339, 546893, 563971, 581573, 599741, 618463,
     637787, 657707, 678253, 699443, 721291, 743819, 767051, 791017, 815729,
     841219, 867487, 894589, 922531, 951343, 981067, 1011719, 1043323, 1075909,
     1109531, 1144193, 1179947, 1216807, 1254823, 1294031, 1334467, 1376161, 1419163,
     1463509, 1509229, 1556371, 1605001, 1655153, 1706869, 1760203, 1815199, 1871923,
     1930417, 1990693, 2052899, 2117051, 2183201, 2251423, 2321773, 2394319, 2469067,
     2546213, 2625761, 2707801, 2792401, 2879651, 2969627, 3062407, 3158087, 3256739,
     3358507, 3463433, 3571661, 3683263, 3798349, 3917047] hx (by omega) ?_ ?_ <;> decide +kernel

lemma theta_gap (upper : H1) (lower : H2) {x : ℝ} (hx : 4000000 ≤ x) :
    theta x < theta (x + x / (2 * log x)) := by
  have hx0 : 0 < x := by linarith
  have hl : 1 < log x := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) (show (2 : ℝ) ^ 2 ≤ x by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hl0 : 0 < log x := by linarith
  let y := x + x / (2 * log x)
  have hxy : x ≤ y := le_add_of_nonneg_right (by positivity)
  have hprod : (y - x) * log x = x / 2 := by
    dsimp [y]
    rw [add_sub_cancel_left]
    field_simp
  have hy : y < 3 * x / 2 := by
    have : x / (2 * log x) < x / 2 := by
      exact div_lt_div_of_pos_left hx0 (by norm_num) (by linarith)
    dsimp [y]
    linarith
  have hlow : (y - theta y) * log x ≤ y / 5 := by
    rcases le_total (theta y) y with h | h
    · exact (mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hxy) (sub_nonneg.mpr h)).trans
        (lower y (hx.trans hxy))
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hl0.le).trans
        (by linarith)
  change theta x < theta y
  apply lt_of_mul_lt_mul_right _ hl0.le
  linarith only [upper x hx, hlow, hy, hprod]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/erdos-558.R3.H3.lean#L950-L966 (via LTS Wiki)
theorem exists_prime_of_theta_lt {a b} (hab : θ a < θ b) :
    ∃ p : ℕ, p.Prime ∧ ↑p ∈ Set.Ioc a b := by
  have : ⌊a⌋₊ ≤ ⌊b⌋₊ := by
    rw [theta_eq_theta_coe_floor a, theta_eq_theta_coe_floor b] at hab
    contrapose! hab
    exact theta_mono (mod_cast hab.le)
  have : θ b = ∑ p ∈ primesLE ⌊b⌋₊ \ primesLE ⌊a⌋₊, log (p : ℝ) + θ a := by
    simp_rw [theta_eq_sum_primesLE, sum_sdiff (primesLE_mono this)]
  obtain ⟨p, hp⟩ : ∃ p, p ∈ ⌊b⌋₊.primesLE \ ⌊a⌋₊.primesLE :=
    nonempty_of_sum_ne_zero <| by simpa [this] using hab.ne'
  simp_rw [Finset.mem_sdiff, mem_primesLE] at hp
  obtain ⟨⟨hpb, hpp⟩, _⟩ := hp
  refine ⟨p, hpp, ?_, ?_⟩
  · grw [lt_floor_add_one a]
    norm_cast
    grind
  · grind [le_floor_iff, one_le_floor_iff]

lemma rank_of_gap {x q : ℕ} (hx : 10000 ≤ x) (hq : x < q)
    (hbound : ((q : ℝ) - x) * Real.log x ≤ (x : ℝ) / 2) :
    q - x + 1 < primeCounting x := by
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hj : (↑(q - x + 1) : ℝ) < (primeCounting x : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hq.le]
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [hbound, rank_margin x hx, hl]
  exact_mod_cast hj

/-- The finite range needs no hypotheses on theta. -/
lemma prime_near_finite (x : ℕ) (hx : 10000 ≤ x) (h : x < 4000000) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q - x + 1 < primeCounting x := by
  obtain ⟨q, hp, hq, hgap⟩ := finite_cover x hx h
  refine ⟨q, hp, hq, rank_of_gap hx hq ?_⟩
  have hlog : Real.log x ≤ 16 := by
    have hpow : (x : ℝ) ≤ (2 : ℝ) ^ 22 := by exact_mod_cast (by omega : x ≤ 2 ^ 22)
    have hle := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hle
    norm_num at hle
    linarith [Real.log_two_lt_d9]
  have hgap' : 32 * (↑(q - x) : ℝ) ≤ x := by exact_mod_cast hgap
  rw [← Nat.cast_sub hq.le]
  exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans (by linarith)

/-- A prime in the required rank interval for every integer base x ≥ 10000. -/
lemma prime_near (upper : H1) (lower : H2) (x : ℕ) (hx : 10000 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q - x + 1 < primeCounting x := by
  by_cases h : x < 4000000
  · exact prime_near_finite x hx h
  have hlarg : (4000000 : ℝ) ≤ x := by exact_mod_cast le_of_not_gt h
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨q, hp, lo, hi⟩ := exists_prime_of_theta_lt (theta_gap upper lower hlarg)
  have hq : x < q := by exact_mod_cast lo
  refine ⟨q, hp, hq, rank_of_gap hx hq ?_⟩
  have hm := (le_div_iff₀ (by positivity : 0 < 2 * Real.log x)).mp
    (sub_le_iff_le_add'.mpr hi)
  linarith

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_3_R2.H2 := by
  intro upper lower n hn
  obtain ⟨q, hp, hq, hcount⟩ :=
    prime_near upper lower (n ^ 2) (by nlinarith)
  exact ⟨q - n ^ 2 + 1, by omega, hcount, by rwa [show n ^ 2 + (q - n ^ 2 + 1) - 1 = q by omega]⟩

end OMA.R_OeisA238568_conjecture_3_R2_H2_R1
