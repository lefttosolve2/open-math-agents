import OMAStatements.S_mo_514729
import Mathlib

-- Credit: @sunidhiashtekar
-- Clearing the common denominator turns a rational-bias entropy comparison into
-- an integer product inequality. Continuity recovers every real bias.
namespace OMA.R_mo_514729_R4
open OMA.S_mo_514729 Set Filter Topology

/-- Entropy at rational bias in terms of integer outcome counts. -/
def H1 : Prop := ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 →
  let C (D t : ℕ) : ℕ → ℕ → ℕ := Nat.rec
    (fun i => if i = 0 then t else if i = 1 then D-t else 0)
    (fun n prev i =>
      t * (if i < a n then prev i else 0) +
      (D-t) * (if a (n+1)-a n ≤ i ∧ i < a (n+1) then prev (i-(a (n+1)-a n)) else 0))
  let P (n D t : ℕ) := ∏ i ∈ Finset.range (a n), (C D t n i)^(C D t n i)
  ∀ n D t : ℕ, 0 < D → t ≤ D →
    Real.log (P n D t : ℝ) = (D:ℝ)^(n+1) *
      (Real.log ((D:ℝ)^(n+1)) - entropy a n ((t:ℝ)/D))

/-- Natural-number inequalities at integer grid indices. -/
def H2 : Prop := ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 →
  let C (D t : ℕ) : ℕ → ℕ → ℕ := Nat.rec
    (fun i => if i = 0 then t else if i = 1 then D-t else 0)
    (fun n prev i =>
      t * (if i < a n then prev i else 0) +
      (D-t) * (if a (n+1)-a n ≤ i ∧ i < a (n+1) then prev (i-(a (n+1)-a n)) else 0))
  let P (n D t : ℕ) := ∏ i ∈ Finset.range (a n), (C D t n i)^(C D t n i)
  ∀ n D i j k : ℕ, 0 < D → i ≤ j → j ≤ k → k ≤ D →
    P n D j ^ (k-i) ≤ P n D i ^ (k-j) * P n D k ^ (j-i)

lemma product_pos (c : ℕ → ℕ) (b : ℕ) : 0 < ∏ i ∈ Finset.range b, c i ^ c i := by
  apply Finset.prod_pos
  intro i _
  by_cases h : c i = 0
  · simp [h]
  · exact pow_pos (Nat.pos_of_ne_zero h) _

private lemma mass_continuous (a : ℕ → ℕ) (n i : ℕ) :
    Continuous (fun p => mass a p n i) := by
  induction n generalizing i with
  | zero => simp only [mass]; split <;> first | fun_prop | (split <;> fun_prop)
  | succ n ih =>
    simp only [mass]
    split <;> split <;> fun_prop (disch := apply ih)

private lemma entropy_continuous (a : ℕ → ℕ) (n : ℕ) : Continuous (entropy a n) := by
  unfold entropy
  exact (continuous_finsetSum _ (fun i _ => Real.continuous_mul_log.comp
    (mass_continuous a n i))).neg

private lemma grid_inequality (one : H1) (two : H2) (a : ℕ → ℕ) (ha : StrictMono a)
    (start : a 0=2) (n D i j k : ℕ) (hD : 0 < D) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ D) :
    ((k:ℝ)/D-(j:ℝ)/D) * entropy a n ((i:ℝ)/D) +
      ((j:ℝ)/D-(i:ℝ)/D) * entropy a n ((k:ℝ)/D) ≤
      ((k:ℝ)/D-(i:ℝ)/D) * entropy a n ((j:ℝ)/D) := by
  let C (D t : ℕ) : ℕ → ℕ → ℕ := Nat.rec
    (fun i => if i = 0 then t else if i = 1 then D-t else 0)
    (fun n prev i =>
      t * (if i < a n then prev i else 0) +
      (D-t) * (if a (n+1)-a n ≤ i ∧ i < a (n+1) then prev (i-(a (n+1)-a n)) else 0))
  let P (n D t : ℕ) := ∏ i ∈ Finset.range (a n), (C D t n i)^(C D t n i)
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have pos (u : ℕ) : (0:ℝ) < P n D u := by exact_mod_cast product_pos (C D u n) (a n)
  have h := two a ha start n D i j k hD hij hjk hk
  have hcast : (P n D j : ℝ)^(k-i) ≤
    (P n D i : ℝ)^(k-j) * (P n D k : ℝ)^(j-i) := by exact_mod_cast h
  have e (t : ℕ) (ht : t ≤ D) : Real.log (P n D t : ℝ) = (D:ℝ)^(n+1) *
      (Real.log ((D:ℝ)^(n+1)) - entropy a n ((t:ℝ)/D)) := one a ha start n D t hD ht
  have logs : Real.log ((P n D j : ℝ)^(k-i)) ≤
    Real.log ((P n D i : ℝ)^(k-j) * (P n D k : ℝ)^(j-i)) := Real.log_le_log (pow_pos (pos j) _) hcast
  rw [Real.log_mul (pow_pos (pos i) _).ne' (pow_pos (pos k) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow,
    e j (hjk.trans hk), e i (hij.trans (hjk.trans hk)),
    e k hk,
    Nat.cast_sub (hij.trans hjk), Nat.cast_sub hjk, Nat.cast_sub hij] at logs
  field_simp [hd.ne']
  apply le_of_mul_le_mul_left (a := (D:ℝ)^(n+1)) _ (pow_pos hd _)
  nlinarith only [logs]

private lemma grid_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun D : ℕ => (⌊x * D⌋₊ : ℝ)/D) atTop (𝓝 x) :=
  (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop

theorem main : H1 → H2 → type_of% @OMA.S_mo_514729.main := by
  intro one two a ha start n
  apply concaveOn_of_slope_anti_adjacent (convex_Icc (0:ℝ) 1)
  intro x y z hx hz hxy hyz
  have tx := grid_limit hx.1
  have ty := grid_limit (hx.1.trans hxy.le)
  have tz := grid_limit hz.1
  have cont := entropy_continuous a n
  have bound : (z-y)*entropy a n x + (y-x)*entropy a n z ≤ (z-x)*entropy a n y := by
    apply le_of_tendsto_of_tendsto
      (((tz.sub ty).mul ((cont.tendsto x).comp tx)).add
        ((ty.sub tx).mul ((cont.tendsto z).comp tz)))
      ((tz.sub tx).mul ((cont.tendsto y).comp ty))
    filter_upwards [eventually_ge_atTop 1] with D hD
    apply grid_inequality one two a ha start n D ⌊x * D⌋₊ ⌊y * D⌋₊ ⌊z * D⌋₊ hD
    · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hxy.le (Nat.cast_nonneg D))
    · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hyz.le (Nat.cast_nonneg D))
    · apply Nat.floor_le_of_le
      simpa using mul_le_mul_of_nonneg_right hz.2 (Nat.cast_nonneg D)
  rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)]
  linarith only [bound]

end OMA.R_mo_514729_R4
