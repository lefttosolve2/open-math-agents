import OMAReductions.R_mo_107534_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Van de Lune's power-sum problem, large n and -1 ≤ x ≤ 5.
The endpoint statistic below is half the trapezoid ratio in fedja's answer
to https://mathoverflow.net/questions/107534. We establish the exact update
and show that monotonicity of this statistic is needed only beyond the
starting index, provided its initial comparison is checked.
-/

namespace OMA.R_mo_107534_R1_H3_R1
open OMA.S_mo_107534 Finset

private theorem centered_second (n : ℕ) (x L : ℝ) :
    (∑ k ∈ Icc 1 n, (k : ℝ)^x * (L - Real.log k)^2) =
    L^2 * powerSum n x - (2*L)*(∑ k ∈ Icc 1 n, (k : ℝ)^x * Real.log k) +
      (∑ k ∈ Icc 1 n, (k : ℝ)^x * Real.log k ^ 2) := by
  unfold powerSum
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The new value is between the old variance and the endpoint statistic.
The variance increases precisely when the endpoint statistic exceeds it. -/
theorem weighted_update {a b u v e : ℝ} (ha : 0<a) (hb : 0<b)
    (update : (a+b)*v = a*u+b*e) :
    (u ≤ v ↔ u ≤ e) ∧ (u ≤ e → v ≤ e) := by
  have hd : (a+b)*(v-u) = b*(e-u) := by linear_combination update
  have he : (a+b)*(e-v) = a*(e-u) := by linear_combination -update
  constructor
  · calc
      u ≤ v ↔ 0 ≤ (a+b)*(v-u) := by rw [mul_nonneg_iff_of_pos_left (add_pos ha hb),sub_nonneg]
      _ ↔ 0 ≤ b*(e-u) := by rw [hd]
      _ ↔ u ≤ e := by rw [mul_nonneg_iff_of_pos_left hb,sub_nonneg]
  · intro h
    have hn : 0 ≤ (a+b)*(e-v) := he ▸ mul_nonneg ha.le (sub_nonneg.mpr h)
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (add_pos ha hb)).mp hn)

theorem endpoint_update (n : ℕ) (hn : 1≤n) (x : ℝ) :
  let V (m : ℕ) := ((∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k ^ 2) * powerSum m x -
    (∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k)^2) / (powerSum m x)^2
  let E (m : ℕ) := (∑ k ∈ Icc 1 m, (k : ℝ)^x * (Real.log (m+1 : ℕ) - Real.log k)^2) /
    (2 * powerSum m x + ((m+1 : ℕ) : ℝ)^x)
  (V n ≤ V (n+1) ↔ V n ≤ E n) ∧ (V n ≤ E n → V (n+1) ≤ E n) := by
  intro V E
  let S := powerSum n x
  let w := ((n+1 : ℕ) : ℝ)^x
  let L := Real.log (n+1 : ℕ)
  let A := ∑ k ∈ Icc 1 n, (k : ℝ)^x * Real.log k
  let B := ∑ k ∈ Icc 1 n, (k : ℝ)^x * Real.log k ^ 2
  have hs : 0<S := OMA.R_mo_107534_R1.powerSum_pos n hn x
  have hw : 0<w := Real.rpow_pos_of_pos (by positivity) x
  have total : powerSum (n+1) x = S+w :=
    Finset.sum_Icc_succ_top (by omega) (fun k : ℕ => (k : ℝ)^x)
  have first : (∑ k ∈ Icc 1 (n+1), (k : ℝ)^x * Real.log k) = A+w*L :=
    Finset.sum_Icc_succ_top (by omega) (fun k : ℕ => (k : ℝ)^x * Real.log k)
  have second : (∑ k ∈ Icc 1 (n+1), (k : ℝ)^x * Real.log k ^ 2) = B+w*L^2 :=
    Finset.sum_Icc_succ_top (by omega) (fun k : ℕ => (k : ℝ)^x * Real.log k ^ 2)
  have newV : V (n+1) = ((B+w*L^2)*(S+w)-(A+w*L)^2)/(S+w)^2 := by
    dsimp only [V]
    rw [total,first,second]
  have endE : E n = (L^2*S-(2*L)*A+B)/(2*S+w) := by
    exact congrArg (fun z : ℝ => z/(2*S+w)) (centered_second n x L)
  have ht : 0<2*S+w := by linarith
  apply weighted_update (a:=S^2) (b:=w*(2*S+w)) (sq_pos_of_pos hs) (mul_pos hw ht)
  rw [newV,endE]
  change (S^2+w*(2*S+w))*(((B+w*L^2)*(S+w)-(A+w*L)^2)/(S+w)^2) =
    S^2*((B*S-A^2)/S^2)+w*(2*S+w)*((L^2*S-(2*L)*A+B)/(2*S+w))
  field_simp [hs.ne',ht.ne',(add_pos hs hw).ne']
  ring

/-- A single sign determines the increment. Here A and B are the first and
second unnormalized moments of the distance from the newly added endpoint. -/
theorem moment_sign {S w A B : ℝ} (hs : 0<S) (hw : 0<w) :
    (B*S-A^2)/S^2 ≤ B/(2*S+w) ↔
    0 ≤ (2*S+w)*A^2-S*(S+w)*B := by
  have ht : 0<2*S+w := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hs) ht]
  constructor <;> intro h <;> linarith only [h]

/-- The polynomial for a Newton or interval calculation can use weights
divided by the new endpoint weight. Such scaling preserves its sign. -/
theorem normalized_sign {S w A B : ℝ} (hw : 0<w) :
    0 ≤ (2*S+w)*A^2-S*(S+w)*B ↔
    0 ≤ (2*(S/w)+1)*(A/w)^2-(S/w)*(S/w+1)*(B/w) := by
  have h : ((2*(S/w)+1)*(A/w)^2-(S/w)*(S/w+1)*(B/w))*w^3 =
      (2*S+w)*A^2-S*(S+w)*B := by field_simp [hw.ne']
  rw [← h,mul_nonneg_iff_of_pos_right (pow_pos hw 3)]

theorem variance_sign (n : ℕ) (hn : 1≤n) (x : ℝ) :
  let V (m : ℕ) := ((∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k ^ 2) * powerSum m x -
    (∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k)^2) / (powerSum m x)^2
  let S := powerSum n x
  let w := ((n+1 : ℕ) : ℝ)^x
  let L := Real.log (n+1 : ℕ)
  let A := ∑ k ∈ Icc 1 n, (k : ℝ)^x*(L-Real.log k)
  let B := ∑ k ∈ Icc 1 n, (k : ℝ)^x*(L-Real.log k)^2
  V n ≤ V (n+1) ↔ 0 ≤ (2*(S/w)+1)*(A/w)^2-(S/w)*(S/w+1)*(B/w) := by
  intro V S w L A B
  let first := ∑ k ∈ Icc 1 n, (k : ℝ)^x * Real.log k
  let second := ∑ k ∈ Icc 1 n, (k : ℝ)^x * Real.log k^2
  have hs : 0<S := OMA.R_mo_107534_R1.powerSum_pos n hn x
  have hw : 0<w := Real.rpow_pos_of_pos (by positivity) x
  have aeq : A = L*S-first := by
    dsimp only [A,S,first,powerSum]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have beq : B = L^2*S-(2*L)*first+second := centered_second n x L
  have veq : V n = (B*S-A^2)/S^2 := by
    rw [aeq,beq]
    change (second*S-first^2)/S^2 = _
    ring
  have step : (V n ≤ V (n+1)) ↔ V n ≤ B/(2*S+w) := (endpoint_update n hn x).1
  rw [step,veq,moment_sign hs hw,normalized_sign hw]

/-- Exact one-point update for every positive starting index and real exponent. -/
def H1 : Prop := ∀ n : ℕ, 1≤n → ∀ x : ℝ,
  let V (m : ℕ) := ((∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k ^ 2) * powerSum m x -
    (∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k)^2) / (powerSum m x)^2
  let E (m : ℕ) := (∑ k ∈ Icc 1 m, (k : ℝ)^x * (Real.log (m+1 : ℕ) - Real.log k)^2) /
    (2 * powerSum m x + ((m+1 : ℕ) : ℝ)^x)
  (V n ≤ V (n+1) ↔ V n ≤ E n) ∧ (V n ≤ E n → V (n+1) ≤ E n)

theorem H1_holds : H1 := endpoint_update

/-- A single starting index; the exponent still ranges over the whole interval. -/
def H2 : Prop := ∀ x : ℝ, -1≤x → x≤5 →
  let V (m : ℕ) := ((∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k ^ 2) * powerSum m x -
    (∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k)^2) / (powerSum m x)^2
  let E (m : ℕ) := (∑ k ∈ Icc 1 m, (k : ℝ)^x * (Real.log (m+1 : ℕ) - Real.log k)^2) /
    (2 * powerSum m x + ((m+1 : ℕ) : ℝ)^x)
  V 1201 ≤ E 1201

/-- Only the normalized endpoint second moment needs to be compared on the tail. -/
def H3 : Prop := ∀ n : ℕ, 1201≤n → ∀ x : ℝ, -1≤x → x≤5 →
  let E (m : ℕ) := (∑ k ∈ Icc 1 m, (k : ℝ)^x * (Real.log (m+1 : ℕ) - Real.log k)^2) /
    (2 * powerSum m x + ((m+1 : ℕ) : ℝ)^x)
  E n ≤ E (n+1)

theorem main : H1 → H2 → H3 → OMA.R_mo_107534_R1.H3 := by
  intro update initial tail n hn x hx hx'
  let V (m : ℕ) := ((∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k ^ 2) * powerSum m x -
    (∑ k ∈ Icc 1 m, (k : ℝ)^x * Real.log k)^2) / (powerSum m x)^2
  let E (m : ℕ) := (∑ k ∈ Icc 1 m, (k : ℝ)^x * (Real.log (m+1 : ℕ) - Real.log k)^2) /
    (2 * powerSum m x + ((m+1 : ℕ) : ℝ)^x)
  have step (m : ℕ) (hm : 1≤m) :
      (V m ≤ V (m+1) ↔ V m ≤ E m) ∧ (V m ≤ E m → V (m+1) ≤ E m) := update m hm x
  have bound : ∀ m : ℕ, 1201≤m → V m ≤ E m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact initial x hx hx'
    | succ j hj ih => exact ((step j (by omega)).2 ih).trans (tail j hj x hx hx')
  exact (step n (by omega)).1.mpr (bound n hn)

end OMA.R_mo_107534_R1_H3_R1
