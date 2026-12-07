import OMAStatements.S_oeis_a001387
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace B
open OMA.S_oeis_a001387 Filter Topology

def atm : Fin 10 → List Bool
  | 0 => [true] | 1 => [true, true] | 2 => [true, false] | 3 => [true, true, false]
  | 4 => [true, true, true, false] | 5 => [true, true, true, true, false] | 6 => [true, false, false]
  | 7 => [true, true, false, false] | 8 => [true, true, true, false, false] | 9 => [true, true, true, true, false, false]
def rl : Fin 10 → List (Fin 10)
  | 0 => [1] | 1 => [2, 0] | 2 => [4] | 3 => [2, 3] | 4 => [5]
  | 5 => [6, 3] | 6 => [8] | 7 => [2, 7] | 8 => [9] | 9 => [6, 7]
def dec (l : List (Fin 10)) := l.flatMap atm
def ev (l : List (Fin 10)) := l.flatMap rl
def sq (n : ℕ) := ev^[n] [0]

inductive G : List (Fin 10) → Prop
  | t0 : G [0]
  | t1 : G [1]
  | cons {a l} : 2 ≤ a.val → G l → G (a :: l)

lemma dec_st {l} (hl : G l) : ∃ r, dec l = true :: r := by
  cases hl with
  | t0 => exact ⟨[], rfl⟩
  | t1 => exact ⟨[true], rfl⟩
  | @cons a l _ _ =>
    obtain ⟨r, hr⟩ : ∃ r, atm a = true :: r := by fin_cases a <;> simp [atm]
    exact ⟨r ++ dec l, by simp [dec, hr]⟩

lemma runs_st {w} (hw : ∃ r, w = true :: r) : ∃ k r, runs w = (k, true) :: r := by
  obtain ⟨l, rfl⟩ := hw
  cases he : runs l with | nil => simp [runs, he] | cons p r => obtain ⟨k, b⟩ := p; cases b <;> simp [runs, he]

lemma st_app {a : Fin 10} (ha : 2 ≤ a.val) {w} (hw : ∃ r, w = true :: r) : step (atm a ++ w) = step (atm a) ++ step w := by
  have hr : runs (atm a ++ w) = runs (atm a) ++ runs w := by obtain ⟨k, r, hr⟩ := runs_st hw; fin_cases a <;> simp_all [atm, runs]
  simp only [step, hr, List.flatMap_append]

lemma at_ev (a : Fin 10) : step (atm a) = dec (rl a) := by fin_cases a <;> decide

lemma g_app {xs l} (hx : ∀ a ∈ xs, 2 ≤ a.val) (hl : G l) : G (xs ++ l) := by
  induction xs with | nil => exact hl | cons a xs ih => exact .cons (hx a (by simp)) (ih fun b hb => hx b (by simp [hb]))

lemma g_ev {l} (hl : G l) : G (ev l) := by
  induction hl with
  | t0 => exact .t1
  | t1 => exact .cons (by decide) .t0
  | @cons a l ha _ ih => exact g_app (by fin_cases a <;> simp_all [rl]) ih

lemma dec_ev {l} (hl : G l) : step (dec l) = dec (ev l) := by
  induction hl with
  | t0 => exact at_ev 0
  | t1 => exact at_ev 1
  | @cons a l ha hl ih =>
    change step (atm a ++ dec l) = dec (rl a ++ ev l)
    rw [st_app ha (dec_st hl), at_ev, ih]; simp [dec]

lemma sq_g n : G (sq n) := by
  induction n with | zero => exact .t0 | succ n ih => simpa only [sq, Function.iterate_succ_apply'] using g_ev ih

lemma dec_tm n : dec (sq n) = term n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show sq (n + 1) = ev (sq n) by simp only [sq, Function.iterate_succ_apply'], ← dec_ev (sq_g n)]
    simpa only [term, Function.iterate_succ_apply'] using congrArg step ih

def ms (w : Fin 10 → ℤ) (l : List (Fin 10)) : ℤ := (l.map w).sum
def pl (w : Fin 10 → ℤ) (a : Fin 10) : ℤ := ms w (rl a)
def mr (n : ℕ) (w : Fin 10 → ℤ) : ℤ := ms w (sq n)
def w1 (a : Fin 10) : ℤ := (atm a).count true
def w0 (a : Fin 10) : ℤ := (atm a).count false
def o1 n := mr n w1
def z0 n := mr n w0

lemma ms_add (w z : Fin 10 → ℤ) l : ms (fun a => w a + z a) l = ms w l + ms z l := by
  induction l with | nil => simp [ms] | cons a l ih => simp only [ms, List.map_cons, List.sum_cons] at ih ⊢; omega

lemma ms_ev (w : Fin 10 → ℤ) l : ms w (ev l) = ms (pl w) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [ev, List.flatMap_cons, ms, List.map_append, List.sum_append] at ih ⊢
    simpa only [List.map_cons, List.sum_cons, pl, ms] using congrArg (ms w (rl a) + ·) ih

lemma mr_succ n w : mr (n + 1) w = mr n (pl w) := by simp only [mr, sq, Function.iterate_succ_apply', ms_ev]

lemma mr_pl w k n : mr n (pl^[k] w) = mr (n + k) w := by
  induction k generalizing n with | zero => simp | succ k ih => rw [Function.iterate_succ_apply', ← mr_succ, ih]; congr 1; omega

lemma mr_rec (w : Fin 10 → ℤ) (hw : ∀ a, pl^[6] w a + pl w a = pl^[5] w a + pl^[4] w a) n :
    mr (n + 6) w + mr (n + 1) w = mr (n + 5) w + mr (n + 4) w := by
  have h := congrArg (mr n) (funext hw)
  simp only [mr, ms_add] at h
  change mr n (pl^[6] w) + mr n (pl w) = mr n (pl^[5] w) + mr n (pl^[4] w) at h
  rwa [mr_pl w 6 n, ← mr_succ, mr_pl w 5 n, mr_pl w 4 n] at h

lemma tm_cnt (b : Bool) n : ((term n).count b : ℤ) = mr n fun a => (atm a).count b := by
  rw [← dec_tm n]; unfold mr; generalize sq n = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [dec, List.flatMap_cons, List.count_append, Nat.cast_add] at ih ⊢
    simpa only [ms, List.map_cons, List.sum_cons] using congrArg (((atm a).count b : ℤ) + ·) ih

def cw3 : ℕ → ℤ × ℤ × ℤ | 0 => (1, 1, 1) | n + 1 => let (a, b, c) := cw3 n; (b, c, c + a)
def cw (n : ℕ) : ℤ := (cw3 n).1
def f1 (n : ℕ) : ℤ := 16 * cw (n + 2) - 8 * cw (n + 1) + 2 * cw n + 3 - (-1) ^ n
def f0 (n : ℕ) : ℤ := cw (n + 1) + cw n - 1

lemma rec5 (f g : ℕ → ℤ) (hf : ∀ n, f (n + 5) + f n = f (n + 4) + f (n + 3))
    (hg : ∀ n, g (n + 5) + g n = g (n + 4) + g (n + 3)) (hs : ∀ n < 5, f n = g n) n : f n = g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5; · exact hs n hn
    have h0 := ih (n - 5) (by omega); have h3 := ih (n - 5 + 3) (by omega); have h4 := ih (n - 5 + 4) (by omega)
    have := hf (n - 5); have := hg (n - 5); rw [show n = n - 5 + 5 by omega]; omega

lemma o1_eq n : 6 * o1 (n + 2) = f1 n := by
  have hcw k : cw (k + 5) + cw k = cw (k + 4) + cw (k + 3) := by
    change cw (k + 4) + cw (k + 2) + cw k = cw (k + 4) + (cw (k + 2) + cw k); ring
  exact rec5 (fun k => 6 * o1 (k + 2)) f1
    (fun k => by
      have h := mr_rec w1 (by decide +kernel) (k + 1)
      simp only [o1]
      rw [show k + 5 + 2 = k + 1 + 6 by omega, show k + 4 + 2 = k + 1 + 5 by omega,
        show k + 3 + 2 = k + 1 + 4 by omega, show k + 2 = k + 1 + 1 by omega]; linarith)
    (fun k => by
      unfold f1
      have hp : (-1 : ℤ) ^ (k + 5) + (-1) ^ k = (-1) ^ (k + 4) + (-1) ^ (k + 3) := by rw [pow_add, pow_add, pow_add]; ring
      have h2 := hcw (k + 2); have h1 := hcw (k + 1); have h0 := hcw k
      rw [show k + 5 + 2 = k + 2 + 5 by omega, show k + 4 + 2 = k + 2 + 4 by omega, show k + 3 + 2 = k + 2 + 3 by omega,
        show k + 5 + 1 = k + 1 + 5 by omega, show k + 4 + 1 = k + 1 + 4 by omega, show k + 3 + 1 = k + 1 + 3 by omega]
      linarith)
    (fun k hk => by interval_cases k <;> decide +kernel) n

lemma z0_eq n : z0 (n + 2) = f0 n := by
  have hcw k : cw (k + 5) + cw k = cw (k + 4) + cw (k + 3) := by
    change cw (k + 4) + cw (k + 2) + cw k = cw (k + 4) + (cw (k + 2) + cw k); ring
  exact rec5 (fun k => z0 (k + 2)) f0
    (fun k => by
      have h := mr_rec w0 (by decide +kernel) (k + 1)
      simp only [z0]
      rw [show k + 5 + 2 = k + 1 + 6 by omega, show k + 4 + 2 = k + 1 + 5 by omega,
        show k + 3 + 2 = k + 1 + 4 by omega, show k + 2 = k + 1 + 1 by omega]; linarith)
    (fun k => by
      unfold f0; have h1 := hcw (k + 1); have h0 := hcw k
      rw [show k + 5 + 1 = k + 1 + 5 by omega, show k + 4 + 1 = k + 1 + 4 by omega, show k + 3 + 1 = k + 1 + 3 by omega]
      linarith)
    (fun k hk => by interval_cases k <;> decide +kernel) n

def dl (v : ℕ → ℝ) n := v (n + 1) - v n
def en (b : ℝ) (v : ℕ → ℝ) n := b * (dl v n) ^ 2 + b * dl v n * dl v (n + 1) + (dl v (n + 1)) ^ 2

lemma rec_lim {v : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (hv : ∀ n, v (n + 3) = (1 - b) * v (n + 2) + b * v n) :
    Tendsto v atTop (𝓝 ((b * v 0 + b * v 1 + v 2) / (1 + 2 * b))) := by
  have hdl n : dl v (n + 2) = -b * (dl v n + dl v (n + 1)) := by dsimp [dl]; rw [show n + 2 + 1 = n + 3 by omega, hv n]; ring
  have heq n : en b v n = b ^ n * en b v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : en b v (n + 1) = b * en b v n := by dsimp only [en]; rw [show n + 1 + 1 = n + 2 by omega, hdl n]; ring
      rw [this, ih, pow_succ]; ring
  have hco n : b * v n + b * v (n + 1) + v (n + 2) = b * v 0 + b * v 1 + v 2 := by
    induction n with | zero => rfl | succ n ih => rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega, hv n]; linarith
  have he : Tendsto (en b v) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, ← heq] using (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1).mul_const (en b v 0)
  have hs : Tendsto (fun n => (dl v n) ^ 2) atTop (𝓝 0) := squeeze_zero (fun _ => sq_nonneg _) (fun n => by
    have hbd : b / 2 * (dl v n) ^ 2 ≤ en b v n := by
      dsimp only [en]
      nlinarith [mul_nonneg (by linarith : 0 ≤ b / 2) (sq_nonneg (dl v n + dl v (n + 1))),
        mul_nonneg (by linarith : 0 ≤ 1 - b / 2) (sq_nonneg (dl v (n + 1)))]
    calc (dl v n) ^ 2 = (2 / b) * (b / 2 * (dl v n) ^ 2) := by field_simp <;> ring
      _ ≤ (2 / b) * en b v n := mul_le_mul_of_nonneg_left hbd (div_pos (by norm_num) hb).le) (by simpa using he.const_mul (2 / b))
  have hd : Tendsto (dl v) atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).2 <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hs
  have ht := (((tendsto_const_nhds (x := b * v 0 + b * v 1 + v 2)).sub (hd.const_mul (1 + b))).sub (hd.comp (tendsto_add_atTop_nat 1))).div_const (1 + 2 * b)
  have hid n : (b * v 0 + b * v 1 + v 2 - (1 + b) * dl v n - dl v (n + 1)) / (1 + 2 * b) = v n :=
    (div_eq_iff (by linarith)).2 (by have := hco n; dsimp [dl]; rw [show n + 1 + 1 = n + 2 by omega]; nlinarith)
  simpa only [Function.comp_def, zero_mul, mul_zero, sub_zero, hid] using ht

noncomputable def cL (r : ℝ) := ((r ^ 3)⁻¹ + (r ^ 3)⁻¹ / r + 1 / r ^ 2) / (1 + 2 * (r ^ 3)⁻¹)

lemma ratio {r : ℝ} (hr : 1 < r) (hc : r ^ 3 = r ^ 2 + 1) :
    Tendsto (fun n => (o1 n : ℝ) / (z0 n : ℝ)) atTop (𝓝 ((8 * r ^ 2 - 4 * r + 1) / (3 * (r + 1)))) := by
  have hr0 : 0 < r := by linarith
  have hcw : Tendsto (fun n => (cw n : ℝ) / r ^ n) atTop (𝓝 (cL r)) := by
    have hrec n : (cw (n + 3) : ℝ) / r ^ (n + 3) = (1 - (r ^ 3)⁻¹) * ((cw (n + 2) : ℝ) / r ^ (n + 2)) + (r ^ 3)⁻¹ * ((cw n : ℝ) / r ^ n) := by
      have hi : 1 - (r ^ 3)⁻¹ = r⁻¹ := by field_simp; nlinarith [hc]
      have hcr : (cw (n + 3) : ℝ) = (cw (n + 2) : ℝ) + (cw n : ℝ) := by exact_mod_cast (rfl : cw (n + 3) = cw (n + 2) + cw n)
      rw [hi, hcr]; simp only [pow_add]; field_simp <;> ring
    have h1 : 1 < r ^ 3 := by nlinarith [sq_nonneg r]
    have hl := rec_lim (v := fun n => (cw n : ℝ) / r ^ n) (b := (r ^ 3)⁻¹) (inv_pos.2 (pow_pos hr0 3)) ((inv_lt_one₀ (pow_pos hr0 3)).2 h1) hrec
    convert hl using 2
    simp only [cL, cw, cw3, pow_zero, pow_one, div_one, Int.cast_one, mul_one]; ring
  have hsh k : Tendsto (fun n => (cw (n + k) : ℝ) / r ^ n) atTop (𝓝 (r ^ k * cL r)) := by
    convert ((hcw.comp (tendsto_add_atTop_nat k)).const_mul (r ^ k)) using 1
    funext n; simp only [Function.comp_apply, pow_add]; field_simp
  have h0 := hsh 0; have h1 := hsh 1; have h2 := hsh 2
  simp only [Nat.add_zero, pow_zero, one_mul] at h0; simp only [pow_one] at h1
  have hinv : Tendsto (fun n : ℕ => 1 / r ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hr0).le ((inv_lt_one₀ hr0).2 hr)
  have hpar : Tendsto (fun n : ℕ => (3 - (-1 : ℝ) ^ n) / r ^ n) atTop (𝓝 0) := by
    have hb n : -1 ≤ (-1 : ℝ) ^ n ∧ (-1 : ℝ) ^ n ≤ 1 := abs_le.1 (by simp)
    exact squeeze_zero (fun n => div_nonneg (by linarith [(hb n).2]) (pow_pos hr0 n).le)
      (fun n => (div_le_div_of_nonneg_right (by linarith [(hb n).1]) (pow_pos hr0 n).le).trans_eq (mul_one_div 4 (r ^ n)).symm)
      (by simpa only [mul_zero] using hinv.const_mul 4)
  have hn : Tendsto (fun n => (o1 (n + 2) : ℝ) / r ^ n) atTop (𝓝 ((16 * (r ^ 2 * cL r) - 8 * (r * cL r) + 2 * cL r) / 6)) := by
    have ho n : (o1 (n + 2) : ℝ) / r ^ n = (16 * ((cw (n + 2) : ℝ) / r ^ n) - 8 * ((cw (n + 1) : ℝ) / r ^ n) + 2 * ((cw n : ℝ) / r ^ n) + (3 - (-1 : ℝ) ^ n) / r ^ n) / 6 := by
      have hh : 6 * (o1 (n + 2) : ℝ) = 16 * (cw (n + 2) : ℝ) - 8 * (cw (n + 1) : ℝ) + 2 * (cw n : ℝ) + 3 - (-1 : ℝ) ^ n := by exact_mod_cast o1_eq n
      have := congrArg (· / r ^ n) hh; simp only [add_div, sub_div, mul_div_assoc] at this; rw [sub_div]; linarith
    simp_rw [ho]; simpa only [add_zero] using ((((h2.const_mul 16).sub (h1.const_mul 8)).add (h0.const_mul 2)).add hpar).div_const 6
  have hz : Tendsto (fun n => (z0 (n + 2) : ℝ) / r ^ n) atTop (𝓝 (r * cL r + cL r)) := by
    have hz' n : (z0 (n + 2) : ℝ) / r ^ n = (cw (n + 1) : ℝ) / r ^ n + (cw n : ℝ) / r ^ n - 1 / r ^ n := by
      have hh : (z0 (n + 2) : ℝ) = (cw (n + 1) : ℝ) + (cw n : ℝ) - 1 := by exact_mod_cast z0_eq n
      rw [hh, sub_div, add_div]
    simp_rw [hz']; simpa only [sub_zero] using (h1.add h0).sub hinv
  have hL : 0 < cL r := by dsimp [cL]; positivity
  have ht := hn.div hz (by positivity : r * cL r + cL r ≠ 0)
  rw [show ((16 * (r ^ 2 * cL r) - 8 * (r * cL r) + 2 * cL r) / 6) / (r * cL r + cL r) = (8 * r ^ 2 - 4 * r + 1) / (3 * (r + 1)) by field_simp; ring] at ht
  exact (tendsto_add_atTop_iff_nat 2).1 (ht.congr fun n => div_div_div_cancel_right₀ (pow_ne_zero _ hr0.ne') _ _)

noncomputable def rd : ℝ := (116 + 12 * Real.sqrt 93) ^ ((1 : ℝ) / 3)
noncomputable def rt : ℝ := (2 + rd + 4 / rd) / 6

lemma rd_cube : rd ^ 3 = 116 + 12 * Real.sqrt 93 := by
  simpa only [rd, one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (x := 116 + 12 * Real.sqrt 93) (n := 3) (by positivity) (by decide)

lemma rt_cube : rt ^ 3 = rt ^ 2 + 1 := by
  have ha := rd_cube; have hs : Real.sqrt 93 ^ 2 = 93 := Real.sq_sqrt (by norm_num)
  have hp : rd ^ 6 - 232 * rd ^ 3 + 64 = 0 := by linear_combination (rd ^ 3 - 116 + 12 * Real.sqrt 93) * ha + 144 * hs
  have ha0 : rd ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  dsimp [rt]; field_simp; nlinarith [hp]

lemma main_lim : Tendsto (fun n => ((term n).count true : ℝ) / ((term n).count false : ℝ)) atTop (𝓝 limitValue) := by
  have hrt : 1 < rt := by by_contra h; nlinarith [rt_cube, mul_le_mul_of_nonneg_right (le_of_not_gt h) (sq_nonneg rt)]
  have hval : (8 * rt ^ 2 - 4 * rt + 1) / (3 * (rt + 1)) = limitValue := by
    have ha := rd_cube; have hs : Real.sqrt 93 ^ 2 = 93 := Real.sq_sqrt (by norm_num)
    have hp : 30 * rd ^ 5 * Real.sqrt 93 - 303 * rd ^ 5 + 279 * rd ^ 4 * Real.sqrt 93 - 2697 * rd ^ 4 +
        432 * rd ^ 3 * Real.sqrt 93 - 4176 * rd ^ 3 + 156 * rd ^ 2 * Real.sqrt 93 + 1668 * rd ^ 2 + 1488 * rd + 2304 = 0 := by
      linear_combination (30 * rd ^ 2 * Real.sqrt 93 - 303 * rd ^ 2 + 279 * rd * Real.sqrt 93 - 2697 * rd + 432 * Real.sqrt 93 - 4176) * ha +
        (360 * rd ^ 2 + 3348 * rd + 5184) * hs
    have ha0 : rd ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hden : 3 * (rt + 1) ≠ 0 := by linarith
    change _ = ((101 - 10 * Real.sqrt 93) * rd ^ 2 + (139 - 13 * Real.sqrt 93) * rd - 76) / 108
    rw [div_eq_div_iff hden (by norm_num)]; dsimp [rt]; field_simp; nlinarith [hp]
  refine (hval ▸ ratio hrt rt_cube).congr fun n => ?_
  have h1 : ((term n).count true : ℝ) = (o1 n : ℝ) := by exact_mod_cast tm_cnt true n
  have h0 : ((term n).count false : ℝ) = (z0 n : ℝ) := by exact_mod_cast tm_cnt false n
  rw [h1, h0]

end B

theorem OMA.solution : type_of% @OMA.S_oeis_a001387.main := B.main_lim
