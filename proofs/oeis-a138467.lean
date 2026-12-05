import OMAStatements.S_oeis_a138467
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

open OMA.S_oeis_a138467

private lemma sp (p : ℕ) (hp : 2 < p) : 0 < slope p ∧ slope p < 1 ∧ (slope p) ^ 2 + p * slope p = p ∧ Irrational (slope p) := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hs := Real.sq_sqrt (show 0 ≤ (p : ℝ) * ((p : ℝ) + 4) by positivity)
  have lo : (p : ℝ) < Real.sqrt ((p : ℝ) * ((p : ℝ) + 4)) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hi : Real.sqrt ((p : ℝ) * ((p : ℝ) + 4)) < (p : ℝ) + 2 := (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
  have ns : ¬IsSquare (p * (p + 4)) := fun ⟨k, he⟩ => by
    by_cases h : k ≤ p + 1
    · have := Nat.mul_le_mul h h; nlinarith
    · have := Nat.mul_le_mul (show p + 2 ≤ k by omega) (show p + 2 ≤ k by omega); nlinarith
  have irr : Irrational (Real.sqrt ((p : ℝ) * ((p : ℝ) + 4))) := by simpa using irrational_sqrt_natCast_iff.mpr ns
  refine ⟨?_, ?_, ?_, (irr.sub_natCast p).div_natCast (by decide : (2 : ℕ) ≠ 0)⟩ <;> unfold slope <;> nlinarith

private noncomputable def F (c : ℝ) (n : ℕ) : ℕ := ⌊c * ((n : ℝ) + 1)⌋₊

private lemma cm (p N : ℕ) (hp : 2 < p) (hN : 0 < N) (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (eqn : c ^ 2 + (p : ℝ) * c = p) (irr : Irrational c) :
    ⌊c * ((N : ℝ) + 1)⌋₊ + ⌊c * ((⌊c * (N : ℝ)⌋₊ : ℝ) + 1) / (p : ℝ)⌋₊ = N := by
  let k := ⌊c * (N : ℝ)⌋₊; let t := c * (N : ℝ) - (k : ℝ); let v := c * ((k : ℝ) + 1) / (p : ℝ)
  have hp2 : (2 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hx : 0 ≤ c * ((N : ℝ) + 1) := by positivity
  have hk0 : (k : ℝ) ≤ c * N := Nat.floor_le (by positivity)
  have hk1 : c * N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkN : k < N := by exact_mod_cast hk0.trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hc1) hn0] : c * N < N)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hk0
  have ht1 : t < 1 := by dsimp [t]; linarith
  have sh : v - ((N : ℝ) - k) = (c * (1 - t) - (p : ℝ) * t) / (p : ℝ) := by
    dsimp [v, t]; field_simp [hp0.ne']; linear_combination (N : ℝ) * eqn
  have th : c * (1 - t) - (p : ℝ) * t = ((p : ℝ) + c) * (1 - c - t) := by nlinarith only [eqn]
  have cut : t + c ≠ 1 := fun h => (irr.mul_natCast (Nat.succ_ne_zero N)).ne_nat (k + 1) (by
    simp only [Nat.cast_succ]; dsimp [t] at h; linarith)
  change ⌊c * ((N : ℝ) + 1)⌋₊ + ⌊v⌋₊ = N
  rcases lt_or_gt_of_ne cut with lo | hi
  · have pos : 0 < v - ((N : ℝ) - k) := by rw [sh, th]; exact div_pos (mul_pos (by linarith) (by linarith)) hp0
    have up : v - ((N : ℝ) - k) < 1 := by rw [sh]; apply (div_lt_iff₀ hp0).2; nlinarith only [hp2, hc1, mul_nonneg hc.le ht0, mul_nonneg hp0.le ht0]
    have f1 : ⌊c * ((N : ℝ) + 1)⌋₊ = k := (Nat.floor_eq_iff hx).2 (by dsimp [t] at lo; constructor <;> linarith)
    have f2 : ⌊v⌋₊ = N - k := (Nat.floor_eq_iff hv).2 (by rw [Nat.cast_sub hkN.le]; constructor <;> linarith)
    omega
  · have lo' : -1 < v - ((N : ℝ) - k) := by rw [sh]; apply (lt_div_iff₀ hp0).2; nlinarith only [mul_pos hp0 (sub_pos.mpr ht1), mul_nonneg hc.le (sub_nonneg.mpr ht1.le)]
    have neg : v - ((N : ℝ) - k) < 0 := by rw [sh, th]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hp0
    have f1 : ⌊c * ((N : ℝ) + 1)⌋₊ = k + 1 := (Nat.floor_eq_iff hx).2 (by dsimp [t] at hi; push_cast; constructor <;> linarith)
    have f2 : ⌊v⌋₊ = N - k - 1 := (Nat.floor_eq_iff hv).2 (by rw [Nat.cast_sub (by omega : 1 ≤ N - k), Nat.cast_sub hkN.le, Nat.cast_one]; constructor <;> linarith)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a138467.main := fun p hp n _ => by
  obtain ⟨hc, hu, he, hi⟩ := sp p hp
  have rf (m : ℕ) : F (slope p) (m + 1) = m + 1 - F (slope p) (F (slope p) m) / p := by
    have h := cm p (m + 1) hp (by omega) _ hc hu he hi
    rw [Nat.floor_div_natCast] at h; simp only [Nat.cast_add, Nat.cast_one] at h
    simp only [F, Nat.cast_add, Nat.cast_one]; omega
  suffices h : ∀ m, a p m = F (slope p) m from h n
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [a, bounded, F, Nat.floor_eq_zero.mpr hu]
    | succ m => rw [show a p (m + 1) = m + 1 - a p (a p m) / p by unfold a; rw [bounded],
        ih (a p m) (bounded p m).isLt, ih m (Nat.lt_succ_self _), rf m]
