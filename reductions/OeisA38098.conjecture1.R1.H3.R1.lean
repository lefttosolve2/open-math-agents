import OMAReductions.R_OeisA38098_conjecture1_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite prime-density comparisons at powers

There are 2,718 pairs with k ≥ 3, n ≥ 2 and nᵏ < 10¹⁰. For 2,543 pairs,
the two explicit finite-range estimates of Büthe imply the strict comparison.
The remaining 175 comparisons require exact prime counts at 175 distinct
endpoints, all at most 4,657,463. A kernel computation checks the exhaustive
split and the rational inequalities, including the bound on each right endpoint.

For the analytic test, bounds for log(2) and the binary logarithm give lower
and upper rational bounds for log(x). Integer square root provides an upper
bound for √x. Clearing denominators gives the natural number test in main.

Büthe, An analytic method for bounding ψ(x), Theorem 2 (1.9) and (1.10).
https://doi.org/10.1090/mcom/3264

Credit: @rongou
-/

namespace OMA.R_OeisA38098_conjecture1_R1_H3_R1
open Real

/-- The lower bound of Büthe, Theorem 2 (1.9), on the smaller finite range. -/
def H1 : Prop := ∀ x : ℕ, 2 ≤ x → x ≤ 10^10 →
    logIntegral x - √(x:ℝ) / log x * (1.95 + 3.9/log x + 19.5/(log x)^2)
      ≤ (x.primeCounting:ℝ)

/-- Büthe, Theorem 2 (1.10). -/
def H2 : Prop := ∀ x : ℕ, 2 ≤ x → x ≤ 10^19 → (x.primeCounting:ℝ) ≤ logIntegral x

/-- Exact prime counts at the endpoints of the 175 remaining comparisons. -/
def H3 : Prop := ∀ z ∈ ((([0, 0, 4, 9, 18, 30, 47, 68, 97, 129, 168, 217, 269, 327, 400,
      476, 564, 656, 765, 882, 1007, 1147, 1298, 1457, 1633, 1821, 2020, 2227, 2460, 2707,
      2961, 3228, 3512, 3817, 4137, 4483, 4821, 5194, 5579, 5995, 6413, 6850, 7308, 7789, 8293,
      8810, 9361, 9916, 10499, 11098, 11734, 12382, 13060, 13746, 14479, 15202, 15955, 16765, 17583, 18411,
      19287, 20179, 21087, 22050, 23000, 24004, 25030, 26062, 27154, 28287, 29420, 30597, 31770, 32984, 34238,
      35531, 36863, 38201, 39583, 40991, 42445, 43934, 45428, 46959, 48547, 50167, 51799, 53452, 55175, 56924,
      58714, 60500, 62370, 64269, 66207, 68156, 70169, 72217, 74276, 76374, 78498, 80725, 82915, 85182, 87511,
      89859, 92295, 94695, 97165, 99669, 102211, 104800, 107454, 110127, 112858, 115648, 118436, 121248, 124148, 127095,
      130079, 133083, 136180, 139313, 142474, 145713, 148961, 152280, 155611, 159031, 162482, 165951, 169511, 173055, 176709,
      180392, 184131, 187910, 191752, 195660, 199600, 203581, 207663, 211737, 215880, 220046, 224307, 228623, 233036, 237427,
      241867, 246434, 250923, 255492, 260196, 264974, 269738, 274614, 279536, 284446, 289511, 294552, 299688, 304840, 310043,
      315444, 320761, 326162] : List ℕ).zipIdx.map (fun p => (p.2^3,p.1)) ++
    [(16,6), (32,11), (81,22), (128,31), (243,53), (256,54), (625,114),
      (1024,172), (1296,210), (2187,327), (2401,357), (3125,445), (6561,847)]) : List (ℕ × ℕ)), z.1.primeCounting = z.2

theorem ratio_one_side {x y P Q E : ℝ} (hx : 2 ≤ x) (hy : x < y)
    (lower : logIntegral x - E ≤ P) (upper : Q ≤ logIntegral y)
    (gap : E < (1-x/y) * (logIntegral x - x / log x)) : Q / y < P / x := by
  have xpos : 0 < x := by linarith
  have ypos : 0 < y := by linarith
  have hsub := OMA.R_OeisA38098_conjecture1_R1.logIntegral_sub_le hx hy.le
  let A := logIntegral x - x / log x
  have ux : x / log x + A - E ≤ P := by dsimp [A]; linarith
  have uy : Q ≤ y / log x + A := by
    dsimp [A]
    rw [sub_div] at hsub
    linarith
  have gm : y*E < (y-x)*A := by
    have h := mul_lt_mul_of_pos_left gap ypos
    change y*E < y*((1-x/y)*A) at h
    convert h using 1 <;> field_simp <;> ring
  rw [div_lt_div_iff₀ ypos xpos]
  calc
    _ ≤ (y / log x + A) * x := mul_le_mul_of_nonneg_right uy xpos.le
    _ < (x / log x + A - E) * y := by linear_combination gm
    _ ≤ _ := mul_le_mul_of_nonneg_right ux ypos.le

theorem binary_log_bounds (x : ℕ) (hx : 2 ≤ x) :
    (693 * (x.log2:ℝ))/1000 ≤ log (x:ℝ) ∧
    log (x:ℝ) ≤ (694*((x.log2:ℝ)+1))/1000 := by
  have xp : (0:ℝ) < x := by exact_mod_cast (by omega : 0<x)
  have lo : (2:ℝ)^x.log2 ≤ x := by exact_mod_cast (Nat.log2_self_le (by omega : x ≠ 0))
  have hi : (x:ℝ) ≤ 2^(x.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=x)).le
  have l := Real.log_le_log (by positivity) lo
  have u := Real.log_le_log xp hi
  rw [Real.log_pow] at l u
  push_cast at u
  have t : 0 ≤ (x.log2:ℝ) := by positivity
  constructor
  · nlinarith [mul_nonneg t (by linarith [Real.log_two_gt_d9] : 0 ≤ log 2 - 0.693)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ (x.log2:ℝ)+1) (by linarith [Real.log_two_lt_d9] : 0 ≤ 0.694 - log 2)]

theorem explicit_margin {X Y L A B R : ℝ} (hx : 2 ≤ X) (hy : X < Y)
    (ha : 0 < A) (hb : 0 < B) (lo : A/1000 ≤ L) (hi : L ≤ B/1000)
    (sr : √X ≤ R)
    (test : 10000*Y*R*(195*A^2+390000*A+1950000000)*B^2 +
       (Y-X)*2886*B^2*A^3 < (Y-X)*(X-2)*1000000000*A^3) :
    √X / L * (1.95+3.9/L+19.5/L^2) <
      (1-X/Y)*((X-2)/L^2-2.886) := by
  have yp : 0 < Y := by linarith
  have lp : 0 < L := by linarith
  have ap : 0 < A/1000 := by positivity
  have bp : 0 < B/1000 := by positivity
  have rp : 0 ≤ R := (Real.sqrt_nonneg X).trans sr
  have nr : 0 ≤ X-2 := by linarith
  have frac : 0 ≤ 1-X/Y := by
    rw [sub_nonneg,div_le_one yp]
    exact hy.le
  have err : √X/L * (1.95+3.9/L+19.5/L^2) ≤
      R/(A/1000) * (1.95+3.9/(A/1000)+19.5/(A/1000)^2) := by
    gcongr
  have d : (X-2)/(B/1000)^2-2.886 ≤ (X-2)/L^2-2.886 := by gcongr
  apply lt_of_le_of_lt err
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left d frac)
  field_simp
  linarith only [test]

theorem analytic_pair (h1 : H1) (h2 : H2) (x y : ℕ) (hx : 2 ≤ x)
    (hy : x<y) (xc : x ≤ 10^10) (yc : y ≤ 10^19)
    (test :
      let a := 693*x.log2
      let b := 694*(x.log2+1)
      let r := x.sqrt+1
      let w := 195*a^2+390000*a+1950000000
      10000*y*r*w*b^2+(y-x)*2886*b^2*a^3 < (y-x)*(x-2)*1000000000*a^3) :
    (y.primeCounting:ℚ)/y < (x.primeCounting:ℚ)/x := by
  rw [← Rat.cast_lt (K:=ℝ)]
  push_cast
  have xr : (2:ℝ) ≤ x := by exact_mod_cast hx
  have yr : (x:ℝ)<y := by exact_mod_cast hy
  have sr : √(x:ℝ) ≤ (x.sqrt:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' x).le⟩
  have lp : 1 ≤ x.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hx)
  have lpr : (0:ℝ) < x.log2 := by exact_mod_cast (by omega : 0<x.log2)
  obtain ⟨lo,hi⟩ := binary_log_bounds x hx
  have nt := test
  dsimp only at nt
  have rt := (Nat.cast_lt (α:=ℝ)).mpr nt
  push_cast [Nat.cast_sub hy.le, Nat.cast_sub hx] at rt
  have m := explicit_margin xr yr (by positivity : (0:ℝ)<693*x.log2)
    (by positivity : (0:ℝ)<694*((x.log2:ℝ)+1)) lo hi sr rt
  have frac : (0:ℝ) ≤ 1-(x:ℝ)/y := by
    rw [sub_nonneg,div_le_one (by linarith : (0:ℝ)<y)]
    exact yr.le
  apply ratio_one_side xr yr (h1 x hx xc) (h2 y (by omega) yc)
  exact m.trans_le (mul_le_mul_of_nonneg_left
    (OMA.R_OeisA38098_conjecture1_R1.logIntegral_sub_ge xr) frac)

theorem entry_of_lookup : ∀ (t : List (ℕ × ℕ)) (a b : ℕ), t.lookup a = some b → (a,b) ∈ t
  | [], a, b, h => by simp [List.lookup] at h
  | (k,v)::t, a, b, h => by
    by_cases eq : a = k
    · subst eq
      simp [List.lookup] at h
      subst h
      exact List.mem_cons_self
    · have neq : (a == k) = false := by simpa using eq
      simp only [List.lookup,neq] at h
      exact List.mem_cons_of_mem _ (entry_of_lookup t a b h)

theorem direct_pair (table : List (ℕ × ℕ))
    (pc : ∀ z ∈ table, z.1.primeCounting = z.2) (x y : ℕ) (xp : 0 < x) (yp : 0 < y)
    (h : (match table.lookup x, table.lookup y with
      | some a, some b => decide (b*x<a*y)
      | _,_ => false) = true) :
    (y.primeCounting:ℚ)/y < (x.primeCounting:ℚ)/x := by
  cases a : table.lookup x with
  | none => simp [a] at h
  | some v =>
    cases b : table.lookup y with
    | none => simp [a,b] at h
    | some w =>
      simp [a,b] at h
      have px := pc (x,v) (entry_of_lookup table x v a)
      have py := pc (y,w) (entry_of_lookup table y w b)
      change x.primeCounting = v at px
      change y.primeCounting = w at py
      rw [px,py,div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA38098_conjecture1_R1.H3 := by
  intro h1 h2 h3 k hk n hn cap
  let table : List (ℕ × ℕ) := (([0, 0, 4, 9, 18, 30, 47, 68, 97, 129, 168, 217, 269, 327, 400,
      476, 564, 656, 765, 882, 1007, 1147, 1298, 1457, 1633, 1821, 2020, 2227, 2460, 2707,
      2961, 3228, 3512, 3817, 4137, 4483, 4821, 5194, 5579, 5995, 6413, 6850, 7308, 7789, 8293,
      8810, 9361, 9916, 10499, 11098, 11734, 12382, 13060, 13746, 14479, 15202, 15955, 16765, 17583, 18411,
      19287, 20179, 21087, 22050, 23000, 24004, 25030, 26062, 27154, 28287, 29420, 30597, 31770, 32984, 34238,
      35531, 36863, 38201, 39583, 40991, 42445, 43934, 45428, 46959, 48547, 50167, 51799, 53452, 55175, 56924,
      58714, 60500, 62370, 64269, 66207, 68156, 70169, 72217, 74276, 76374, 78498, 80725, 82915, 85182, 87511,
      89859, 92295, 94695, 97165, 99669, 102211, 104800, 107454, 110127, 112858, 115648, 118436, 121248, 124148, 127095,
      130079, 133083, 136180, 139313, 142474, 145713, 148961, 152280, 155611, 159031, 162482, 165951, 169511, 173055, 176709,
      180392, 184131, 187910, 191752, 195660, 199600, 203581, 207663, 211737, 215880, 220046, 224307, 228623, 233036, 237427,
      241867, 246434, 250923, 255492, 260196, 264974, 269738, 274614, 279536, 284446, 289511, 294552, 299688, 304840, 310043,
      315444, 320761, 326162] : List ℕ).zipIdx.map (fun p => (p.2^3,p.1)) ++
    [(16,6), (32,11), (81,22), (128,31), (243,53), (256,54), (625,114),
      (1024,172), (1296,210), (2187,327), (2401,357), (3125,445), (6561,847)])
  let check (x y : ℕ) :=
    let a := 693*x.log2
    let b := 694*(x.log2+1)
    let r := x.sqrt+1
    let w := 195*a^2+390000*a+1950000000
    decide (10000*y*r*w*b^2+(y-x)*2886*b^2*a^3 < (y-x)*(x-2)*1000000000*a^3)
  let direct (x y : ℕ) := match table.lookup x, table.lookup y with
    | some a, some b => decide (b*x<a*y)
    | _,_ => false
  let work (K N : ℕ) :=
    let x := N^K
    let y := (N+1)^K
    decide (y ≤ 10^19) && (check x y || direct x y)
  let last : ℕ → ℕ
    | 3 => 2154
    | 4 => 316
    | 5 => 99
    | 6 => 46
    | 7 => 26
    | 8 => 17
    | 9 => 12
    | 10 => 9
    | 11 => 8
    | 12 => 6
    | 13 => 5
    | 14 => 5
    | 15 => 4
    | 16 => 4
    | 17 => 3
    | 18 => 3
    | 19 => 3
    | 20 => 3
    | 21 => 2
    | 22 => 2
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | 32 => 2
    | 33 => 2
    | _ => 1
  have bound : ∀ i : Fin 34, 2 < i.val → 10^10 ≤ (last i.val+1)^i.val := by
    decide +kernel
  have covered : ∀ i : Fin 34, ∀ j : Fin (last i.val+1),
      (decide (i.val<3 ∨ j.val<2) || work i.val j.val) = true := by
    decide +kernel
  have smallK : k<34 := by
    by_contra! big
    have q := (Nat.pow_le_pow_right (by decide : 0<2) big).trans (Nat.pow_le_pow_left hn k)
    omega
  have smallN : n<last k+1 := by
    by_contra! large
    exact (not_le_of_gt cap) ((bound ⟨k,smallK⟩ hk).trans (Nat.pow_le_pow_left large k))
  have c := covered ⟨k,smallK⟩ ⟨n,smallN⟩
  change (decide (k<3 ∨ n<2) || work k n) = true at c
  have condition : ¬ (k<3 ∨ n<2) := by omega
  simp only [decide_eq_false condition,Bool.false_or] at c
  obtain ⟨top,how⟩ := Bool.and_eq_true_iff.mp c
  have top' : (n+1)^k ≤ 10^19 := of_decide_eq_true top
  have x0 : 2 ≤ n^k := calc
    2 = 2^1 := by decide
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ n^k := Nat.pow_le_pow_left hn k
  have order : n^k<(n+1)^k := Nat.pow_lt_pow_left (by omega) (by omega)
  change (((n+1)^k).primeCounting:ℚ)/((n:ℚ)+1)^k <
    ((n^k).primeCounting:ℚ)/(n:ℚ)^k
  rw [show ((n:ℚ)+1)^k = (((n+1)^k:ℕ):ℚ) by push_cast; rfl,
      show (n:ℚ)^k = ((n^k:ℕ):ℚ) by push_cast; rfl]
  rcases Bool.or_eq_true_iff.mp how with good | small
  · exact analytic_pair h1 h2 _ _ x0 order cap.le top' (of_decide_eq_true good)
  · exact direct_pair table h3 _ _ (by omega) (by omega) small

end OMA.R_OeisA38098_conjecture1_R1_H3_R1
