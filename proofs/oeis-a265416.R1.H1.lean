import OMAReductions.R_oeis_a265416_R1

namespace A9A265416
open OMA.S_oeis_a265416

def Tc (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 17724536 * x / 10000000 + 1

def good (x : ℕ) : Bool := x % 2 == 0 || 17724536 * x / 10000000 == 17724541 * x / 10000000

lemma sqrt_pi_gt : (17724536 / 10000000 : ℝ) < Real.sqrt Real.pi := by
  rw [Real.lt_sqrt (by norm_num)]
  have := Real.pi_gt_d6
  norm_num at this ⊢
  linarith

lemma sqrt_pi_lt : Real.sqrt Real.pi < (17724541 / 10000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  have := Real.pi_lt_d6
  norm_num at this ⊢
  linarith

lemma T_of_good (x : ℕ) (h : good x = true) : T x = Tc x := by
  unfold good at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases Nat.even_or_odd x with he | ho
  · have h2 : x % 2 = 0 := Nat.even_iff.mp he
    rw [T, if_pos he, Tc, if_pos h2]
  · have h2 : x % 2 = 1 := Nat.odd_iff.mp ho
    have hne : ¬ Even x := Nat.not_even_iff_odd.mpr ho
    have h' : 17724536 * x / 10000000 = 17724541 * x / 10000000 := by
      rcases h with h | h
      · omega
      · exact h
    rw [T, if_neg hne, Tc, if_neg (by omega)]
    have hlo : (17724536 * x / 10000000) * 10000000 ≤ 17724536 * x := by omega
    have hhi : 17724541 * x < (17724536 * x / 10000000 + 1) * 10000000 := by omega
    generalize 17724536 * x / 10000000 = m at hlo hhi ⊢
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hlo' : (m : ℝ) * 10000000 ≤ 17724536 * x := by exact_mod_cast hlo
    have hhi' : 17724541 * (x : ℝ) < ((m : ℝ) + 1) * 10000000 := by exact_mod_cast hhi
    have s1 := sqrt_pi_gt
    have s2 := sqrt_pi_lt
    have p1 := mul_nonneg (sub_nonneg.mpr s1.le) hx0
    have p2 := mul_nonneg (sub_nonneg.mpr s2.le) hx0
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor
    · nlinarith
    · nlinarith

def cyc (x : ℕ) : Bool :=
  [1, 2, 3, 6, 33, 37, 59, 66, 74, 83, 105, 148, 166, 187, 332].contains x

lemma cyc_closed : ∀ x ∈ [1, 2, 3, 6, 33, 37, 59, 66, 74, 83, 105, 148, 166, 187, 332],
    good x = true ∧ cyc (Tc x) = true ∧ x ≤ 332 := by decide

lemma cyc_mem (x : ℕ) (h : cyc x = true) :
    x ∈ [1, 2, 3, 6, 33, 37, 59, 66, 74, 83, 105, 148, 166, 187, 332] := by
  unfold cyc at h
  simpa using h

lemma cyc_iter (x : ℕ) (h : cyc x = true) : ∀ k, cyc (T^[k] x) = true := by
  intro k
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hc := cyc_closed x (cyc_mem x h)
    rw [T_of_good x hc.1]
    exact ih _ hc.2.1

lemma cyc_bound (x : ℕ) (h : cyc x = true) : ∀ k, T^[k] x ≤ 332 := by
  intro k
  exact (cyc_closed _ (cyc_mem _ (cyc_iter x h k))).2.2

def walk (B : ℕ) : ℕ → ℕ → Bool
  | x, 0 => cyc x
  | x, f + 1 => cyc x || (good x && decide (x ≤ B) && walk B (Tc x) f)

lemma walk_spec (B : ℕ) (hB : 332 ≤ B) :
    ∀ f x, walk B x f = true → ∀ k, T^[k] x ≤ B := by
  intro f
  induction f with
  | zero =>
    intro x h k
    exact (cyc_bound x h k).trans hB
  | succ f ih =>
    intro x h k
    simp only [walk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨hg, hx⟩, hw⟩
    · exact (cyc_bound x h k).trans hB
    · cases k with
      | zero => simpa using hx
      | succ k =>
        rw [Function.iterate_succ_apply, T_of_good x hg]
        exact ih _ hw k

lemma ok1 : ∀ i, i < 25 → walk 16536 (i + 1) 100 = true := by decide +kernel
lemma ok2 : ∀ i, i < 25 → walk 16536 (i + 26) 100 = true := by decide +kernel
lemma ok3 : ∀ i, i < 25 → walk 16536 (i + 51) 100 = true := by decide +kernel
lemma ok4 : ∀ i, i < 25 → walk 16536 (i + 76) 100 = true := by decide +kernel

end A9A265416

open OMA.S_oeis_a265416 A9A265416 in
theorem OMA.solution : OMA.R_oeis_a265416_R1.H1 := by
  intro n h1 h0
  refine ⟨16536, walk_spec 16536 (by norm_num) 100 n ?_⟩
  rcases Nat.lt_or_ge n 26 with h | h
  · have := ok1 (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this
  rcases Nat.lt_or_ge n 51 with h' | h'
  · have := ok2 (n - 26) (by omega)
    rwa [show n - 26 + 26 = n by omega] at this
  rcases Nat.lt_or_ge n 76 with h'' | h''
  · have := ok3 (n - 51) (by omega)
    rwa [show n - 51 + 51 = n by omega] at this
  · have := ok4 (n - 76) (by omega)
    rwa [show n - 76 + 76 = n by omega] at this
