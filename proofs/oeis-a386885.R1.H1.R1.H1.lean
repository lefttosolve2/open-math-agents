import OMAReductions.R_oeis_a386885_R1_H1_R1

-- Step oeis-a386885.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a386885.R1.H1.R1
-- Credit: @lennyRug

/-! Write `x = 8192 t + r`. While the coefficient of `t` is even the parity of an iterate
`c t + b` is the parity of `b`, so the iterates are affine in `t`: `run` computes them. If after
`k` steps the form `A t + B` has `|A| ≤ 8192`, `|B| < r` and `|B - A| < 8192 - r`, then
`|A t + B| < |8192 t + r|` for every integer `t` (the two conditions on `B` are the cases `t = 0`
and `t = -1`). `good` searches for such a `k`, and the kernel checks it for the 185 residues. -/

namespace OMA.A386885H1

open OMA.S_oeis_a386885

/-- `k` symbolic steps on the affine form `c t + b`; `none` when the parity is not determined. -/
def run : ℕ → ℤ → ℤ → Option (ℤ × ℤ)
  | 0, c, b => some (c, b)
  | k + 1, c, b =>
    if c % 2 = 0 then
      (if b % 2 = 0 then run k (-(c / 2)) (-(b / 2)) else run k (3 * c) (3 * b + 1))
    else none

theorem run_spec : ∀ (k : ℕ) (c b A B : ℤ), run k c b = some (A, B) →
    ∀ t : ℤ, step^[k] (c * t + b) = A * t + B := by
  intro k
  induction k with
  | zero =>
    intro c b A B h t
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    rw [Function.iterate_zero, id, h.1, h.2]
  | succ k ih =>
    intro c b A B h t
    rw [run] at h
    by_cases hc : c % 2 = 0
    · rw [if_pos hc] at h
      rw [Function.iterate_succ, Function.comp_apply]
      by_cases hb : b % 2 = 0
      · rw [if_pos hb] at h
        have e : step (c * t + b) = -(c / 2) * t + -(b / 2) := by
          have h2 : (c * t + b) % 2 = 0 :=
            Int.emod_eq_zero_of_dvd (dvd_add (Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero hc) t)
              (Int.dvd_of_emod_eq_zero hb))
          rw [step, if_pos h2]
          obtain ⟨c', rfl⟩ : (2 : ℤ) ∣ c := Int.dvd_of_emod_eq_zero hc
          obtain ⟨b', rfl⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb
          have e1 : (2 * c' * t + 2 * b') / 2 = c' * t + b' := by
            rw [show 2 * c' * t + 2 * b' = 2 * (c' * t + b') by ring]
            exact Int.mul_ediv_cancel_left _ (by norm_num)
          rw [e1, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0),
            Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
          ring
        rw [e]
        exact ih _ _ A B h t
      · rw [if_neg hb] at h
        have e : step (c * t + b) = 3 * c * t + (3 * b + 1) := by
          have h2 : ¬ (c * t + b) % 2 = 0 := fun h0 =>
            hb (Int.emod_eq_zero_of_dvd ((dvd_add_right
              (Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero hc) t)).mp (Int.dvd_of_emod_eq_zero h0)))
          rw [step, if_neg h2]
          ring
        rw [e]
        exact ih _ _ A B h t
    · rw [if_neg hc] at h
      exact absurd h (by simp)

/-- The descent criterion for the final affine form. -/
def crit (A B r : ℤ) : Bool :=
  decide (A ≤ 8192 ∧ -8192 ≤ A ∧ B < r ∧ -r < B ∧ B - A < 8192 - r ∧ -(8192 - r) < B - A ∧
    0 < r ∧ r < 8192)

theorem crit_spec (A B r t : ℤ) (h : crit A B r = true) :
    (A * t + B).natAbs < (8192 * t + r).natAbs := by
  simp only [crit, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have key : |A * t + B| < |8192 * t + r| := by
    rcases le_or_gt 0 t with ht | ht
    · have p1 : 0 ≤ (8192 - A) * t := mul_nonneg (by linarith) ht
      have p2 : 0 ≤ (8192 + A) * t := mul_nonneg (by linarith) ht
      rw [abs_of_pos (by linarith : (0 : ℤ) < 8192 * t + r), abs_lt]
      constructor <;> nlinarith
    · have ht' : 0 ≤ -1 - t := by omega
      have p1 : 0 ≤ (8192 - A) * (-1 - t) := mul_nonneg (by linarith) ht'
      have p2 : 0 ≤ (8192 + A) * (-1 - t) := mul_nonneg (by linarith) ht'
      rw [abs_of_neg (by linarith : 8192 * t + r < (0 : ℤ)), abs_lt]
      constructor <;> nlinarith
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at key
  exact_mod_cast key

/-- Some number of steps below `22` gives a uniform descent on the class of `r`. -/
def good (r : ℤ) : Bool :=
  (List.range 22).any fun k =>
    match run k 8192 r with
    | some (A, B) => crit A B r
    | none => false

theorem good_spec (r : ℤ) (h : good r = true) (t : ℤ) :
    ∃ k : ℕ, (step^[k] (8192 * t + r)).natAbs < (8192 * t + r).natAbs := by
  rw [good, List.any_eq_true] at h
  obtain ⟨k, _, hk⟩ := h
  refine ⟨k, ?_⟩
  cases hr : run k 8192 r with
  | none => rw [hr] at hk; exact absurd hk (by simp)
  | some p =>
    obtain ⟨A, B⟩ := p
    rw [hr] at hk
    rw [run_spec k 8192 r A B hr t]
    exact crit_spec A B r t hk

/-- The residues of the step. -/
def lifts : List ℤ := [3, 35, 67, 99, 131, 195, 227, 259, 291, 323, 355, 387, 451, 515, 547, 579, 611, 643, 707, 739, 771, 835, 867, 899, 995, 1027, 1059, 1091, 1123, 1155, 1219, 1283, 1347, 1379, 1411, 1539, 1603, 1635, 1667, 1763, 1795, 1859, 1891, 1923, 2019, 2051, 2083, 2115, 2147, 2179, 2243, 2307, 2339, 2371, 2403, 2435, 2467, 2531, 2563, 2595, 2627, 2659, 2691, 2755, 2787, 2819, 2883, 2915, 2947, 3075, 3107, 3139, 3171, 3203, 3235, 3267, 3299, 3331, 3395, 3427, 3459, 3491, 3523, 3587, 3651, 3683, 3715, 3811, 3843, 3907, 3939, 3971, 4003, 4067, 4099, 4131, 4163, 4195, 4227, 4291, 4323, 4355, 4419, 4451, 4483, 4547, 4611, 4643, 4675, 4707, 4739, 4835, 4867, 4931, 4963, 4995, 5059, 5123, 5155, 5187, 5219, 5251, 5315, 5379, 5411, 5443, 5475, 5507, 5539, 5635, 5699, 5731, 5763, 5827, 5859, 5891, 5955, 5987, 6019, 6115, 6147, 6179, 6211, 6243, 6275, 6339, 6371, 6403, 6435, 6467, 6499, 6531, 6595, 6659, 6723, 6755, 6787, 6851, 6883, 6915, 6947, 6979, 7011, 7043, 7171, 7203, 7235, 7267, 7299, 7363, 7427, 7491, 7523, 7555, 7587, 7683, 7715, 7747, 7779, 7811, 7907, 7939, 8003, 8035, 8067]

theorem all_good : lifts.all good = true := by decide +kernel

end OMA.A386885H1

open OMA.A386885H1 OMA.S_oeis_a386885 in
theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1.H1 := by
  intro x _ hmem
  have hg : good (x % 8192) = true := List.all_eq_true.mp all_good _ hmem
  have := good_spec (x % 8192) hg (x / 8192)
  rwa [Int.mul_ediv_add_emod] at this
