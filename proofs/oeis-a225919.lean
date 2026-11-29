import OMAStatements.S_oeis_a225919

/-!
# Proof of OEIS A225919

We prove that the greedy harmonic block sequence with shift `4` satisfies the order-4
linear recurrence `x (n + 4) = 4 * x (n + 3) - 4 * x (n + 2) + 3 * x (n + 1) - 2 * x n`
with initial values `1, 11, 40, 124`.

The proof has four parts:
1. Establish an elementary `O(1 / a^2)` harmonic-logarithm sandwich by telescoping
   `log ((2*k + 1) / (2*k - 1)) - 1 / (8 * k^3) ≤ 1 / k ≤ log ((2*k + 1) / (2*k - 1))`.
2. Show that `z n = x n + 13 / 3` satisfies the homogeneous cubic recurrence
   `z (n + 3) - 3 * z (n + 2) + z (n + 1) - 2 * z n = 0`, extract its unique real root
   `r ∈ [2.893, 2.894]`, and prove geometric decay of the residual `e n = z (n + 1) - r * z n`
   using the exact Lyapunov identity `V (n + 1) = (2 / r) * V n`.
3. Verify the greedy block inequalities
   `mass 4 (x n) (x (n + 1) - 1) ≤ mass 4 (x (n - 1)) (x n) < mass 4 (x n) (x (n + 1))`
   directly for `n = 0, 1`, via the rationalized harmonic-logarithm sandwich for `2 ≤ n ≤ 9`,
   and asymptotically for `n ≥ 10`.
4. Conclude by induction that `(blocks 4 n).1 = x n` for all `n : ℕ`, giving
   `linearlyRecurrent 4`.
-/

namespace OMA.S_oeis_a225919.Proof

open OMA.S_oeis_a225919

/-! ### Part 1: Elementary logarithm and harmonic bounds -/

private lemma log_one_add_ge_sub_sq {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      have hpos : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.mp ht]
      have h1 : ContinuousAt (fun s : ℝ => Real.log (1 + s)) t :=
        (Real.continuousAt_log (ne_of_gt hpos)).comp (continuousAt_const.add continuousAt_id)
      have h2 : ContinuousAt (fun s : ℝ => s - s ^ 2) t :=
        continuousAt_id.sub (continuousAt_id.pow 2)
      exact (h1.sub h2).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hpos : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa [one_div] using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (ne_of_gt hpos)
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2) (1 - 2 * t) t :=
        (hasDerivAt_id' t).sub hpow
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : (0 : ℝ) < t := Set.mem_Ioi.mp ht
      have hpos : (0 : ℝ) < 1 + t := by linarith
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa [one_div] using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (ne_of_gt hpos)
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2) (1 - 2 * t) t :=
        (hasDerivAt_id' t).sub hpow
      have hd : HasDerivAt f (1 / (1 + t) - (1 - 2 * t)) t := hd1.sub hd2
      rw [hd.deriv]
      have hnum : (0 : ℝ) ≤ t * (1 + 2 * t) := by positivity
      have heq : 1 / (1 + t) - (1 - 2 * t) = t * (1 + 2 * t) / (1 + t) := by
        field_simp [ne_of_gt hpos]
        ring
      rw [heq]
      exact div_nonneg hnum (le_of_lt hpos)
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp [f] at h0
  simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_self] at h0
  linarith

private lemma log_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u := by
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
  linarith

private lemma log_ratio_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ Real.log (1 + u) - Real.log (1 - u) ∧
      Real.log (1 + u) - Real.log (1 - u) ≤ 2 * u + u ^ 3 := by
  have hlo : 2 * u ≤ Real.log (1 + u) - Real.log (1 - u) := by
    let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · intro t ht
        have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have hm : (0 : ℝ) < 1 - t := by linarith [ht.2]
        have h1 : ContinuousAt (fun s : ℝ => Real.log (1 + s)) t :=
          (Real.continuousAt_log (ne_of_gt hp)).comp (continuousAt_const.add continuousAt_id)
        have h2 : ContinuousAt (fun s : ℝ => Real.log (1 - s)) t :=
          (Real.continuousAt_log (ne_of_gt hm)).comp (continuousAt_const.sub continuousAt_id)
        have h3 : ContinuousAt (fun s : ℝ => 2 * s) t := continuousAt_const.mul continuousAt_id
        exact ((h1.sub h2).sub h3).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have hm : (0 : ℝ) < 1 - t := by linarith [ht.2]
        have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
          simpa [one_div] using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (ne_of_gt hp)
        have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
          simpa [neg_div] using ((hasDerivAt_id' t).const_sub (1 : ℝ)).log (ne_of_gt hm)
        have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
        exact ((hd1.sub hd2).sub hd3).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have hm : (0 : ℝ) < 1 - t := by linarith [ht.2]
        have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
          simpa [one_div] using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (ne_of_gt hp)
        have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
          simpa [neg_div] using ((hasDerivAt_id' t).const_sub (1 : ℝ)).log (ne_of_gt hm)
        have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
        have hd : HasDerivAt f (1 / (1 + t) - -1 / (1 - t) - 2) t := (hd1.sub hd2).sub hd3
        rw [hd.deriv]
        have heq : 1 / (1 + t) - -1 / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
          field_simp [ne_of_gt hp, ne_of_gt hm]
          ring
        rw [heq]
        positivity
    have h0 : f 0 ≤ f u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    dsimp [f] at h0
    simp only [add_zero, sub_zero, Real.log_one, mul_zero, sub_self] at h0
    linarith
  have hhi : Real.log (1 + u) - Real.log (1 - u) ≤ 2 * u + u ^ 3 := by
    let g : ℝ → ℝ := fun t => 2 * t + t ^ 3 - (Real.log (1 + t) - Real.log (1 - t))
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · intro t ht
        have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have hm : (0 : ℝ) < 1 - t := by linarith [ht.2]
        have h1 : ContinuousAt (fun s : ℝ => 2 * s + s ^ 3) t :=
          (continuousAt_const.mul continuousAt_id).add (continuousAt_id.pow 3)
        have h2 : ContinuousAt (fun s : ℝ => Real.log (1 + s)) t :=
          (Real.continuousAt_log (ne_of_gt hp)).comp (continuousAt_const.add continuousAt_id)
        have h3 : ContinuousAt (fun s : ℝ => Real.log (1 - s)) t :=
          (Real.continuousAt_log (ne_of_gt hm)).comp (continuousAt_const.sub continuousAt_id)
        exact (h1.sub (h2.sub h3)).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have hm : (0 : ℝ) < 1 - t := by linarith [ht.2]
        have hpow : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
        have hd1 : HasDerivAt (fun s : ℝ => 2 * s + s ^ 3) (2 + 3 * t ^ 2) t :=
          hlin.add hpow
        have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
          simpa [one_div] using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (ne_of_gt hp)
        have hd3 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
          simpa [neg_div] using ((hasDerivAt_id' t).const_sub (1 : ℝ)).log (ne_of_gt hm)
        exact (hd1.sub (hd2.sub hd3)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have hm : (0 : ℝ) < 1 - t := by linarith [ht.2]
        have hpow : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
        have hd1 : HasDerivAt (fun s : ℝ => 2 * s + s ^ 3) (2 + 3 * t ^ 2) t :=
          hlin.add hpow
        have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
          simpa [one_div] using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (ne_of_gt hp)
        have hd3 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
          simpa [neg_div] using ((hasDerivAt_id' t).const_sub (1 : ℝ)).log (ne_of_gt hm)
        have hd : HasDerivAt g (2 + 3 * t ^ 2 - (1 / (1 + t) - -1 / (1 - t))) t :=
          hd1.sub (hd2.sub hd3)
        rw [hd.deriv]
        have heq : 2 + 3 * t ^ 2 - (1 / (1 + t) - -1 / (1 - t)) =
            t ^ 2 * (1 - 3 * t ^ 2) / ((1 + t) * (1 - t)) := by
          field_simp [ne_of_gt hp, ne_of_gt hm]
          ring
        rw [heq]
        have h13 : (0 : ℝ) ≤ 1 - 3 * t ^ 2 := by nlinarith [ht.1, ht.2]
        exact div_nonneg (mul_nonneg (sq_nonneg t) h13) (mul_nonneg (le_of_lt hp) (le_of_lt hm))
    have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    dsimp [g] at h0
    simp only [mul_zero, add_zero, sub_zero, Real.log_one, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    linarith
  exact ⟨hlo, hhi⟩

private lemma one_div_step_bounds (k : ℕ) (hk : 2 ≤ k) :
    Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) -
        (1 / (8 * ((k : ℝ) - 1) ^ 2) - 1 / (8 * (k : ℝ) ^ 2)) ≤
      1 / (k : ℝ) ∧
    1 / (k : ℝ) ≤ Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let u : ℝ := 1 / (2 * (k : ℝ))
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog := log_ratio_bounds hu0 hu1
  have h2u : 2 * u = 1 / (k : ℝ) := by
    dsimp [u]
    field_simp [ne_of_gt hkpos]
  have hu3 : u ^ 3 = 1 / (8 * (k : ℝ) ^ 3) := by
    dsimp [u]
    field_simp [ne_of_gt hkpos]
    ring
  have hdiff : Real.log (1 + u) - Real.log (1 - u) =
      Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) := by
    have hp1 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
    have hm1 : (0 : ℝ) < (k : ℝ) - 1 / 2 := by linarith
    have h1 : 1 + u = ((k : ℝ) + 1 / 2) / (k : ℝ) := by
      dsimp [u]
      field_simp [ne_of_gt hkpos]
    have h2 : 1 - u = ((k : ℝ) - 1 / 2) / (k : ℝ) := by
      dsimp [u]
      field_simp [ne_of_gt hkpos]
    rw [h1, h2, Real.log_div (ne_of_gt hp1) (ne_of_gt hkpos),
      Real.log_div (ne_of_gt hm1) (ne_of_gt hkpos)]
    ring
  have htele : 1 / (8 * (k : ℝ) ^ 3) ≤ 1 / (8 * ((k : ℝ) - 1) ^ 2) - 1 / (8 * (k : ℝ) ^ 2) := by
    have hsub : 1 / (8 * ((k : ℝ) - 1) ^ 2) - 1 / (8 * (k : ℝ) ^ 2) - 1 / (8 * (k : ℝ) ^ 3) =
        ((k : ℝ) ^ 2 + (k : ℝ) - 1) / (8 * ((k : ℝ) - 1) ^ 2 * (k : ℝ) ^ 3) := by
      field_simp [ne_of_gt hkm1, ne_of_gt hkpos]
      ring
    have hnum : (0 : ℝ) ≤ (k : ℝ) ^ 2 + (k : ℝ) - 1 := by nlinarith
    have hden : (0 : ℝ) < 8 * ((k : ℝ) - 1) ^ 2 * (k : ℝ) ^ 3 := by positivity
    linarith [div_nonneg hnum (le_of_lt hden)]
  constructor <;> linarith

private lemma harmonic_diff_bounds_aux (a d : ℕ) (ha : 1 ≤ a) :
    Real.log (((a + d : ℕ) : ℝ) + 1 / 2) - Real.log ((a : ℝ) + 1 / 2) -
        (1 / (8 * (a : ℝ) ^ 2) - 1 / (8 * ((a + d : ℕ) : ℝ) ^ 2)) ≤
      ((harmonic (a + d) : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) ∧
    ((harmonic (a + d) : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) ≤
      Real.log (((a + d : ℕ) : ℝ) + 1 / 2) - Real.log ((a : ℝ) + 1 / 2) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hstep : ((harmonic (a + (d + 1)) : ℚ) : ℝ) =
        ((harmonic (a + d) : ℚ) : ℝ) + 1 / (((a + d + 1 : ℕ) : ℝ)) := by
      have hq : harmonic (a + d + 1) = harmonic (a + d) + (↑(a + d + 1) : ℚ)⁻¹ :=
        harmonic_succ (a + d)
      rw [show a + (d + 1) = a + d + 1 by omega, hq]
      push_cast
      rw [one_div]
    have hbound := one_div_step_bounds (a + d + 1) (by omega)
    have hcast1 : (((a + d + 1 : ℕ) : ℝ) - 1 / 2) = (((a + d : ℕ) : ℝ) + 1 / 2) := by
      push_cast
      ring
    have hcast2 : (((a + d + 1 : ℕ) : ℝ) - 1) = ((a + d : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast1, hcast2] at hbound
    rw [hstep, show a + (d + 1) = a + d + 1 by omega]
    constructor <;> linarith

private lemma harmonic_diff_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) + 1 / 2) - Real.log ((a : ℝ) + 1 / 2) - 1 / (8 * (a : ℝ) ^ 2) ≤
      ((harmonic b : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) ∧
    ((harmonic b : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) ≤
      Real.log ((b : ℝ) + 1 / 2) - Real.log ((a : ℝ) + 1 / 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h := harmonic_diff_bounds_aux a d ha
  have hnonneg : (0 : ℝ) ≤ 1 / (8 * ((a + d : ℕ) : ℝ) ^ 2) := by positivity
  exact ⟨by linarith, h.2⟩

/-! ### Part 2: The order-4 recurrence, cubic root, and Lyapunov contraction -/

private def x : ℕ → ℤ
  | 0 => 1
  | 1 => 11
  | 2 => 40
  | 3 => 124
  | n + 4 => 4 * x (n + 3) - 4 * x (n + 2) + 3 * x (n + 1) - 2 * x n

private lemma x_order3 (n : ℕ) :
    x (n + 3) - 3 * x (n + 2) + x (n + 1) - 2 * x n = 13 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h4 : x (n + 4) = 4 * x (n + 3) - 4 * x (n + 2) + 3 * x (n + 1) - 2 * x n := rfl
    linarith

private noncomputable def z (n : ℕ) : ℝ := (x n : ℝ) + 13 / 3

private lemma z_order3 (n : ℕ) :
    z (n + 3) - 3 * z (n + 2) + z (n + 1) - 2 * z n = 0 := by
  have hx : ((x (n + 3) : ℝ) - 3 * (x (n + 2) : ℝ) + (x (n + 1) : ℝ) - 2 * (x n : ℝ)) = 13 := by
    exact_mod_cast x_order3 n
  dsimp [z]
  linarith

private lemma exists_cubic_root :
    ∃ r : ℝ, 2.893 ≤ r ∧ r ≤ 2.894 ∧ r ^ 3 - 3 * r ^ 2 + r - 2 = 0 := by
  let P : ℝ → ℝ := fun t => t ^ 3 - 3 * t ^ 2 + t - 2
  have hcont : ContinuousOn P (Set.Icc 2.893 2.894) := by
    dsimp [P]
    fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (P 2.893) (P 2.894) := by
    dsimp [P]
    constructor <;> norm_num
  obtain ⟨r, hr, hPr⟩ := intermediate_value_Icc (by norm_num : (2.893 : ℝ) ≤ 2.894) hcont h0
  exact ⟨r, hr.1, hr.2, hPr⟩

private noncomputable def r0 : ℝ := Classical.choose exists_cubic_root

private lemma r0_lo : (2.893 : ℝ) ≤ r0 := (Classical.choose_spec exists_cubic_root).1
private lemma r0_hi : r0 ≤ (2.894 : ℝ) := (Classical.choose_spec exists_cubic_root).2.1
private lemma r0_root : r0 ^ 3 - 3 * r0 ^ 2 + r0 - 2 = 0 :=
  (Classical.choose_spec exists_cubic_root).2.2

private lemma r0_pos : (0 : ℝ) < r0 := by linarith [r0_lo]

private noncomputable def alpha : ℝ := 3 - r0
private noncomputable def beta : ℝ := 2 / r0
private noncomputable def e (n : ℕ) : ℝ := z (n + 1) - r0 * z n
private noncomputable def V (n : ℕ) : ℝ :=
  e (n + 1) ^ 2 - alpha * e (n + 1) * e n + beta * e n ^ 2

private lemma e_rec (n : ℕ) : e (n + 2) = alpha * e (n + 1) - beta * e n := by
  have hr : r0 ≠ 0 := ne_of_gt r0_pos
  have hz := z_order3 n
  have hroot := r0_root
  dsimp [e, alpha, beta]
  field_simp [hr]
  linear_combination r0 * hz - z (n + 1) * hroot

private lemma V_succ (n : ℕ) : V (n + 1) = beta * V n := by
  dsimp [V]
  rw [e_rec n]
  ring

private lemma V_eq (n : ℕ) : V n = beta ^ n * V 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [V_succ, ih, pow_succ']
    ring

private lemma beta_bounds : (0.691 : ℝ) ≤ beta ∧ beta ≤ (0.692 : ℝ) := by
  dsimp [beta]
  have hpos := r0_pos
  constructor
  · rw [le_div_iff₀ hpos]
    linarith [r0_hi]
  · rw [div_le_iff₀ hpos]
    linarith [r0_lo]

private lemma V_zero_le : V 0 ≤ 0.01 := by
  have hz0 : z 0 = 16 / 3 := by dsimp [z, x]; norm_num
  have hz1 : z 1 = 46 / 3 := by dsimp [z, x]; norm_num
  have hz2 : z 2 = 133 / 3 := by dsimp [z, x]; norm_num
  have he0 : e 0 = 46 / 3 - r0 * (16 / 3) := by dsimp [e]; rw [hz1, hz0]
  have he1 : e 1 = 133 / 3 - r0 * (46 / 3) := by dsimp [e]; rw [hz2, hz1]
  have hal : (0.106 : ℝ) ≤ alpha ∧ alpha ≤ (0.107 : ℝ) := by
    dsimp [alpha]
    constructor <;> linarith [r0_lo, r0_hi]
  have hbe := beta_bounds
  have he0_lo : (-0.102 : ℝ) ≤ e 0 := by rw [he0]; linarith [r0_hi]
  have he0_hi : e 0 ≤ (-0.095 : ℝ) := by rw [he0]; linarith [r0_lo]
  have he1_lo : (-0.042 : ℝ) ≤ e 1 := by rw [he1]; linarith [r0_hi]
  have he1_hi : e 1 ≤ (-0.025 : ℝ) := by rw [he1]; linarith [r0_lo]
  have h1 : e 1 ^ 2 ≤ 0.042 ^ 2 := by nlinarith
  have h2 : (0 : ℝ) ≤ alpha * e 1 * e 0 := by
    have hprod : (0 : ℝ) ≤ e 1 * e 0 := by nlinarith
    have hmul : (0 : ℝ) ≤ alpha * (e 1 * e 0) := mul_nonneg (by linarith [hal.1]) hprod
    linarith
  have h3 : beta * e 0 ^ 2 ≤ 0.692 * 0.102 ^ 2 := by
    have he0sq : e 0 ^ 2 ≤ 0.102 ^ 2 := by nlinarith
    exact mul_le_mul hbe.2 he0sq (sq_nonneg _) (by norm_num)
  dsimp [V]
  linarith

private lemma V_ge_sq (n : ℕ) : (0.68 : ℝ) * e n ^ 2 ≤ V n := by
  have hal : (0.106 : ℝ) ≤ alpha ∧ alpha ≤ (0.107 : ℝ) := by
    dsimp [alpha]
    constructor <;> linarith [r0_lo, r0_hi]
  have hbe := beta_bounds
  have hba : (0.68 : ℝ) ≤ beta - alpha ^ 2 / 4 := by nlinarith
  have hmul : (0.68 : ℝ) * e n ^ 2 ≤ (beta - alpha ^ 2 / 4) * e n ^ 2 :=
    mul_le_mul_of_nonneg_right hba (sq_nonneg _)
  have hsq : (0 : ℝ) ≤ (e (n + 1) - alpha / 2 * e n) ^ 2 := sq_nonneg _
  dsimp [V]
  linarith

private lemma e_abs_bound (n : ℕ) : |e n| ≤ 0.13 * (0.84 : ℝ) ^ n := by
  have hbe := beta_bounds
  have hVlo : (0.68 : ℝ) * e n ^ 2 ≤ V n := V_ge_sq n
  have hbe_sq : beta ≤ (0.84 : ℝ) ^ 2 := by linarith [hbe.2]
  have hpow : beta ^ n ≤ ((0.84 : ℝ) ^ 2) ^ n :=
    pow_le_pow_left₀ (by linarith [hbe.1]) hbe_sq n
  have hVhi : V n ≤ ((0.84 : ℝ) ^ n) ^ 2 * 0.01 := by
    rw [V_eq]
    have hV0_nonneg : (0 : ℝ) ≤ V 0 := by linarith [V_ge_sq 0, sq_nonneg (e 0)]
    have hpow' : ((0.84 : ℝ) ^ 2) ^ n = ((0.84 : ℝ) ^ n) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    calc
      beta ^ n * V 0 ≤ ((0.84 : ℝ) ^ 2) ^ n * 0.01 :=
        mul_le_mul hpow V_zero_le hV0_nonneg (by positivity)
      _ = ((0.84 : ℝ) ^ n) ^ 2 * 0.01 := by rw [hpow']
  have hsq_le : e n ^ 2 ≤ (0.13 * (0.84 : ℝ) ^ n) ^ 2 := by
    have hpos : (0 : ℝ) ≤ ((0.84 : ℝ) ^ n) ^ 2 := sq_nonneg _
    nlinarith
  have hnonneg : (0 : ℝ) ≤ 0.13 * (0.84 : ℝ) ^ n := by positivity
  rw [← sq_abs] at hsq_le
  exact (sq_le_sq₀ (abs_nonneg _) hnonneg).mp hsq_le

private lemma e_abs_le_const (n : ℕ) : |e n| ≤ 0.13 := by
  have h := e_abs_bound n
  have hpow : (0.84 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma z_growth (n : ℕ) : 5 * (2.8 : ℝ) ^ n ≤ z n := by
  induction n with
  | zero =>
    dsimp [z, x]
    norm_num
  | succ n ih =>
    have he : -0.13 ≤ e n := (abs_le.mp (e_abs_le_const n)).1
    have hzn1 : z (n + 1) = r0 * z n + e n := by dsimp [e]; ring
    have hpow : (1 : ℝ) ≤ (2.8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [hzn1, pow_succ]
    nlinarith [r0_lo]

private lemma x_pos_and_strictMono (n : ℕ) : 1 ≤ x n ∧ x n < x (n + 1) := by
  have hz : 5 * (2.8 : ℝ) ^ n ≤ (x n : ℝ) + 13 / 3 := z_growth n
  have hpow : (1 : ℝ) ≤ (2.8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hx1R : (0 : ℝ) < (x n : ℝ) := by linarith
  have hx1 : 1 ≤ x n := by
    have : (0 : ℤ) < x n := by exact_mod_cast hx1R
    omega
  have he : -0.13 ≤ e n := (abs_le.mp (e_abs_le_const n)).1
  have hzn1 : z (n + 1) = r0 * z n + e n := by dsimp [e]; ring
  have hgtR : (x n : ℝ) < (x (n + 1) : ℝ) := by
    dsimp [z] at hzn1 hz
    nlinarith [r0_lo]
  have hgt : x n < x (n + 1) := by exact_mod_cast hgtR
  exact ⟨hx1, hgt⟩

private def xNat (n : ℕ) : ℕ := (x n).toNat

private lemma xNat_cast (n : ℕ) : (xNat n : ℤ) = x n := by
  dsimp [xNat]
  exact Int.toNat_of_nonneg (by linarith [(x_pos_and_strictMono n).1])

private lemma xNat_cast_real (n : ℕ) : (xNat n : ℝ) = (x n : ℝ) := by
  exact_mod_cast xNat_cast n

private lemma xNat_pos (n : ℕ) : 1 ≤ xNat n := by
  have h := (x_pos_and_strictMono n).1
  rw [← xNat_cast n] at h
  omega

private lemma xNat_lt_succ (n : ℕ) : xNat n < xNat (n + 1) := by
  have h := (x_pos_and_strictMono n).2
  rw [← xNat_cast n, ← xNat_cast (n + 1)] at h
  omega

/-! ### Part 3: Greedy block inequalities for all `n` -/

private lemma mass_real (a b : ℕ) :
    (mass 4 a b : ℝ) = ((harmonic (b + 4) : ℚ) : ℝ) - ((harmonic (a + 4) : ℚ) : ℝ) := by
  dsimp [mass]
  push_cast
  rfl

private lemma step_from_rational_sandwich {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hu0 : (0 : ℝ) < (((c : ℝ) + 9 / 2) * ((a : ℝ) + 9 / 2)) / (((b : ℝ) + 9 / 2) ^ 2) - 1)
    (hlo : (0 : ℝ) <
      ((((c : ℝ) + 9 / 2) * ((a : ℝ) + 9 / 2)) / (((b : ℝ) + 9 / 2) ^ 2) - 1) -
      ((((c : ℝ) + 9 / 2) * ((a : ℝ) + 9 / 2)) / (((b : ℝ) + 9 / 2) ^ 2) - 1) ^ 2 -
      1 / (8 * ((b : ℝ) + 4) ^ 2))
    (hhi :
      ((((c : ℝ) + 9 / 2) * ((a : ℝ) + 9 / 2)) / (((b : ℝ) + 9 / 2) ^ 2) - 1) +
      1 / (8 * ((a : ℝ) + 4) ^ 2) < 1 / ((c : ℝ) + 4)) :
    mass 4 b (c - 1) ≤ mass 4 a b ∧ mass 4 a b < mass 4 b c := by
  set wa : ℝ := (a : ℝ) + 9 / 2
  set wb : ℝ := (b : ℝ) + 9 / 2
  set wc : ℝ := (c : ℝ) + 9 / 2
  set u : ℝ := (wc * wa) / (wb ^ 2) - 1
  have hwa : (0 : ℝ) < wa := by positivity
  have hwb : (0 : ℝ) < wb := by positivity
  have hwc : (0 : ℝ) < wc := by positivity
  have h1u : 1 + u = (wc * wa) / (wb ^ 2) := by dsimp [u]; ring
  have hlog_eq :
      (Real.log wc - Real.log wb) - (Real.log wb - Real.log wa) = Real.log (1 + u) := by
    rw [h1u, Real.log_div (ne_of_gt (mul_pos hwc hwa)) (ne_of_gt (pow_pos hwb 2)),
      Real.log_mul (ne_of_gt hwc) (ne_of_gt hwa), Real.log_pow]
    push_cast
    ring
  have hlog_lo : u - u ^ 2 ≤ Real.log (1 + u) := log_one_add_ge_sub_sq (le_of_lt hu0)
  have hlog_hi : Real.log (1 + u) ≤ u := log_one_add_le (le_of_lt hu0)
  have hbc_sand := harmonic_diff_bounds (a := b + 4) (b := c + 4) (by omega) (by omega)
  have hab_sand := harmonic_diff_bounds (a := a + 4) (b := b + 4) (by omega) (by omega)
  have hca : ((a + 4 : ℕ) : ℝ) + 1 / 2 = wa := by push_cast; dsimp [wa]; ring
  have hcb : ((b + 4 : ℕ) : ℝ) + 1 / 2 = wb := by push_cast; dsimp [wb]; ring
  have hcc : ((c + 4 : ℕ) : ℝ) + 1 / 2 = wc := by push_cast; dsimp [wc]; ring
  have hda : ((a + 4 : ℕ) : ℝ) = (a : ℝ) + 4 := by push_cast; rfl
  have hdb : ((b + 4 : ℕ) : ℝ) = (b : ℝ) + 4 := by push_cast; rfl
  rw [hcb, hcc, hdb] at hbc_sand
  rw [hca, hcb, hda] at hab_sand
  have hdiff_gt : (0 : ℝ) < (mass 4 b c : ℝ) - (mass 4 a b : ℝ) := by
    rw [mass_real, mass_real]
    linarith
  have hdiff_lt : (mass 4 b c : ℝ) - (mass 4 a b : ℝ) < 1 / ((c : ℝ) + 4) := by
    rw [mass_real, mass_real]
    linarith
  have hstep_c : (mass 4 b c : ℝ) - (mass 4 b (c - 1) : ℝ) = 1 / ((c : ℝ) + 4) := by
    rw [mass_real, mass_real]
    have hc1 : c + 4 = (c - 1 + 4) + 1 := by omega
    rw [hc1, harmonic_succ]
    push_cast
    rw [one_div]
    have hc2 : ((c - 1 : ℕ) : ℝ) + 4 + 1 = (c : ℝ) + 4 := by
      have : (c - 1 : ℕ) + 1 = c := by omega
      exact_mod_cast (by omega : (c - 1) + 4 + 1 = c + 4)
    rw [hc2]
    ring
  have h1R : (mass 4 b (c - 1) : ℝ) ≤ (mass 4 a b : ℝ) := by linarith
  have h2R : (mass 4 a b : ℝ) < (mass 4 b c : ℝ) := by linarith
  exact ⟨by exact_mod_cast h1R, by exact_mod_cast h2R⟩

private lemma base_n0 : mass 4 1 10 ≤ 1 ∧ (1 : ℚ) < mass 4 1 11 := by
  constructor <;> norm_num [mass, harmonic, Finset.sum_Icc_succ_top]

private lemma base_n1 : mass 4 11 39 ≤ mass 4 1 11 ∧ mass 4 1 11 < mass 4 11 40 := by
  constructor <;> norm_num [mass, harmonic, Finset.sum_Icc_succ_top]

private lemma xNat_vals :
    xNat 0 = 1 ∧ xNat 1 = 11 ∧ xNat 2 = 40 ∧ xNat 3 = 124 ∧ xNat 4 = 367 ∧
    xNat 5 = 1070 ∧ xNat 6 = 3104 ∧ xNat 7 = 8989 ∧ xNat 8 = 26016 ∧
    xNat 9 = 75280 ∧ xNat 10 = 217815 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma step_small (n : ℕ) (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    mass 4 (xNat n) (xNat (n + 1) - 1) ≤ mass 4 (xNat (n - 1)) (xNat n) ∧
    mass 4 (xNat (n - 1)) (xNat n) < mass 4 (xNat n) (xNat (n + 1)) := by
  have hv := xNat_vals
  interval_cases n
  · simpa [hv.1, hv.2.1, hv.2.2.1] using base_n1
  · rw [hv.2.1, hv.2.2.1, hv.2.2.2.1]
    exact step_from_rational_sandwich (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1]
    exact step_from_rational_sandwich (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1]
    exact step_from_rational_sandwich (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    exact step_from_rational_sandwich (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1]
    exact step_from_rational_sandwich (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1]
    exact step_from_rational_sandwich (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1]
    exact step_from_rational_sandwich (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2]
    exact step_from_rational_sandwich (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

private lemma step_large (n : ℕ) (hn : 10 ≤ n) :
    mass 4 (xNat n) (xNat (n + 1) - 1) ≤ mass 4 (xNat (n - 1)) (xNat n) ∧
    mass 4 (xNat (n - 1)) (xNat n) < mass 4 (xNat n) (xNat (n + 1)) := by
  have hm_eq : n - 1 + 1 = n := by omega
  set m := n - 1
  have hm9 : 9 ≤ m := by omega
  have ha : 1 ≤ xNat m := xNat_pos m
  have hab : xNat m < xNat n := by rw [← hm_eq]; exact xNat_lt_succ m
  have hbc : xNat n < xNat (n + 1) := xNat_lt_succ n
  set wa : ℝ := (xNat m : ℝ) + 9 / 2
  set wb : ℝ := (xNat n : ℝ) + 9 / 2
  set wc : ℝ := (xNat (n + 1) : ℝ) + 9 / 2
  set c0 : ℝ := (r0 - 1) / 6
  have hwa_z : wa = z m + 1 / 6 := by
    dsimp [wa, z]; rw [xNat_cast_real]; ring
  have hwb_z : wb = z n + 1 / 6 := by
    dsimp [wb, z]; rw [xNat_cast_real]; ring
  have hwc_z : wc = z (n + 1) + 1 / 6 := by
    dsimp [wc, z]; rw [xNat_cast_real]; ring
  have hrec_b : wb = r0 * wa + e m - c0 := by
    rw [hwb_z, hwa_z, ← hm_eq]
    dsimp [e, c0]
    ring
  have hrec_c : wc = r0 * wb + e n - c0 := by
    rw [hwc_z, hwb_z]
    dsimp [e, c0]
    ring
  have hwa_big : (50000 : ℝ) ≤ wa := by
    have hz := z_growth m
    have hpow : (2.8 : ℝ) ^ 9 ≤ (2.8 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) hm9
    have h9 : (50000 : ℝ) ≤ 5 * (2.8 : ℝ) ^ 9 := by norm_num
    linarith
  have hem : |e m| ≤ 0.028 := by
    have h := e_abs_bound m
    have hpow : (0.84 : ℝ) ^ m ≤ (0.84 : ℝ) ^ 9 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm9
    have h9 : 0.13 * (0.84 : ℝ) ^ 9 ≤ (0.028 : ℝ) := by norm_num
    linarith
  have hen : |e n| ≤ 0.028 := by
    have h := e_abs_bound n
    have hpow : (0.84 : ℝ) ^ n ≤ (0.84 : ℝ) ^ 9 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h9 : 0.13 * (0.84 : ℝ) ^ 9 ≤ (0.028 : ℝ) := by norm_num
    linarith
  have hem_b := abs_le.mp hem
  have hen_b := abs_le.mp hen
  have hc0_lo : (0.315 : ℝ) ≤ c0 := by dsimp [c0]; linarith [r0_lo]
  have hc0_hi : c0 ≤ (0.316 : ℝ) := by dsimp [c0]; linarith [r0_hi]
  have hwb_ratio_lo : 2.89 * wa ≤ wb := by
    nlinarith only [hrec_b, r0_lo, hwa_big, hem_b.1, hc0_hi]
  have hwb_ratio_hi : wb ≤ 2.90 * wa := by
    nlinarith only [hrec_b, r0_hi, hwa_big, hem_b.2, hc0_lo]
  have hwb_big : (100000 : ℝ) ≤ wb := by linarith
  have hwc_ratio_hi : wc ≤ 2.90 * wb := by
    nlinarith only [hrec_c, r0_hi, hwb_big, hen_b.2, hc0_lo]
  have hnum_eq : wc * wa - wb ^ 2 = c0 * (wb - wa) + e n * wa - e m * wb := by
    linear_combination hrec_c * wa - hrec_b * wb
  have hwa_pos : (0 : ℝ) < wa := by linarith
  have hwb_pos : (0 : ℝ) < wb := by linarith
  have hnum_lo : 0.14 * wb ≤ wc * wa - wb ^ 2 := by
    rw [hnum_eq]
    have h1 : 0.315 * (wb - wa) ≤ c0 * (wb - wa) :=
      mul_le_mul_of_nonneg_right hc0_lo (by linarith)
    have h2 : -0.028 * wa ≤ e n * wa :=
      mul_le_mul_of_nonneg_right hen_b.1 (le_of_lt hwa_pos)
    have h3 : e m * wb ≤ 0.028 * wb :=
      mul_le_mul_of_nonneg_right hem_b.2 (le_of_lt hwb_pos)
    linarith
  have hnum_hi : wc * wa - wb ^ 2 ≤ 0.27 * wb := by
    rw [hnum_eq]
    have h1 : c0 * (wb - wa) ≤ 0.316 * (wb - wa) :=
      mul_le_mul_of_nonneg_right hc0_hi (by linarith)
    have h2 : e n * wa ≤ 0.028 * wa :=
      mul_le_mul_of_nonneg_right hen_b.2 (le_of_lt hwa_pos)
    have h3 : -0.028 * wb ≤ e m * wb :=
      mul_le_mul_of_nonneg_right hem_b.1 (le_of_lt hwb_pos)
    linarith
  set u : ℝ := (wc * wa) / (wb ^ 2) - 1
  have hu_eq : u = (wc * wa - wb ^ 2) / wb ^ 2 := by
    dsimp [u]
    field_simp [ne_of_gt hwb_pos]
  have hu_lo : 0.14 / wb ≤ u := by
    rw [hu_eq, div_le_div_iff₀ hwb_pos (pow_pos hwb_pos 2)]
    nlinarith only [hnum_lo, hwb_pos]
  have hu_hi : u ≤ 0.27 / wb := by
    rw [hu_eq, div_le_div_iff₀ (pow_pos hwb_pos 2) hwb_pos]
    nlinarith only [hnum_hi, hwb_pos]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hlo : 0 < u - u ^ 2 - 1 / (8 * ((xNat n : ℝ) + 4) ^ 2) := by
    have hu2 : u ^ 2 ≤ 0.01 / wb := by
      have h1 : u ^ 2 ≤ (0.27 / wb) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hu0) hu_hi 2
      have h2 : (0.27 / wb) ^ 2 ≤ 0.01 / wb := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hwb_pos 2) hwb_pos]
        nlinarith only [hwb_big]
      linarith
    have hb4 : wb / 2 ≤ (xNat n : ℝ) + 4 := by dsimp [wb]; linarith
    have herr : 1 / (8 * ((xNat n : ℝ) + 4) ^ 2) ≤ 0.01 / wb := by
      rw [div_le_div_iff₀ (by positivity) hwb_pos]
      nlinarith only [hb4, hwb_big]
    have hgap : (0 : ℝ) < 0.14 / wb - 0.01 / wb - 0.01 / wb := by
      rw [← sub_div, ← sub_div]
      positivity
    linarith
  have hhi : u + 1 / (8 * ((xNat m : ℝ) + 4) ^ 2) < 1 / ((xNat (n + 1) : ℝ) + 4) := by
    have ha4 : wa / 2 ≤ (xNat m : ℝ) + 4 := by dsimp [wa]; linarith
    have herr : 1 / (8 * ((xNat m : ℝ) + 4) ^ 2) ≤ 0.01 / wb := by
      rw [div_le_div_iff₀ (by positivity) hwb_pos]
      nlinarith only [ha4, hwa_big, hwb_ratio_hi]
    have hc4_pos : (0 : ℝ) < (xNat (n + 1) : ℝ) + 4 := by positivity
    have hc4_le : (xNat (n + 1) : ℝ) + 4 < 3 * wb := by
      dsimp [wc] at hwc_ratio_hi
      linarith
    have hrhs : 0.30 / wb < 1 / ((xNat (n + 1) : ℝ) + 4) := by
      rw [div_lt_div_iff₀ hwb_pos hc4_pos]
      linarith
    have hgap : 0.27 / wb + 0.01 / wb < 0.30 / wb := by
      rw [← add_div, div_lt_div_iff_of_pos_right hwb_pos]
      norm_num
    linarith
  exact step_from_rational_sandwich ha hab hbc hu0 hlo hhi

private lemma step_all (n : ℕ) (hn : 1 ≤ n) :
    mass 4 (xNat n) (xNat (n + 1) - 1) ≤ mass 4 (xNat (n - 1)) (xNat n) ∧
    mass 4 (xNat (n - 1)) (xNat n) < mass 4 (xNat n) (xNat (n + 1)) := by
  by_cases h9 : n ≤ 9
  · exact step_small n hn h9
  · exact step_large n (by omega)

/-! ### Part 4: Identification of `blocks 4 n` and linear recurrence -/

private lemma mass_mono_right (h x : ℕ) : Monotone (fun k : ℕ => mass h x k) := by
  intro a b hab
  dsimp [mass]
  have hharm : harmonic (a + h) ≤ harmonic (b + h) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a + (d + 1) + h = (a + d + h) + 1 by omega, harmonic_succ]
      have hpos : (0 : ℚ) ≤ ((↑(a + d + h + 1) : ℚ)⁻¹) := by positivity
      linarith [ih (Nat.le_add_right a d)]
  linarith

private lemma sInf_mass_eq {x y : ℕ} {t : ℚ} (hy : 1 ≤ y)
    (hlo : mass 4 x (y - 1) ≤ t) (hhi : t < mass 4 x y) :
    sInf {k : ℕ | t < mass 4 x k} = y := by
  apply le_antisymm
  · exact Nat.sInf_le hhi
  · apply le_csInf ⟨y, hhi⟩
    intro k hk
    have hk' : t < mass 4 x k := hk
    by_contra hlt
    have hk_le : k ≤ y - 1 := by omega
    have hmk : mass 4 x k ≤ mass 4 x (y - 1) := mass_mono_right 4 x hk_le
    linarith

private lemma blocks_eq (n : ℕ) :
    (blocks 4 n).1 = xNat n ∧
    (∀ m : ℕ, n = m + 1 → (blocks 4 n).2 = mass 4 (xNat m) (xNat (m + 1))) := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro m hm
    omega
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hblocks :
        blocks 4 (n + 1) =
          (sInf {k : ℕ | (blocks 4 n).2 < mass 4 (blocks 4 n).1 k},
            mass 4 (blocks 4 n).1 (sInf {k : ℕ | (blocks 4 n).2 < mass 4 (blocks 4 n).1 k})) := by
      simp [blocks]
    have hsInf : sInf {k : ℕ | (blocks 4 n).2 < mass 4 (blocks 4 n).1 k} = xNat (n + 1) := by
      rw [ih1]
      cases n with
      | zero =>
        have hv0 : xNat 0 = 1 := rfl
        have hv1 : xNat 1 = 11 := rfl
        have ht0 : (blocks 4 0).2 = 1 := rfl
        rw [hv0, hv1, ht0]
        exact sInf_mass_eq (by omega) base_n0.1 base_n0.2
      | succ m =>
        have ht : (blocks 4 (m + 1)).2 = mass 4 (xNat m) (xNat (m + 1)) := ih2 m rfl
        rw [ht]
        have hstep := step_all (m + 1) (by omega)
        exact sInf_mass_eq (xNat_pos (m + 2)) hstep.1 hstep.2
    rw [hblocks, hsInf, ih1]
    refine ⟨rfl, ?_⟩
    intro m hm
    have hmn : m = n := by omega
    subst hmn
    rfl

private lemma a_eq_x (n : ℕ) : a 4 n = x n := by
  dsimp [a]
  rw [(blocks_eq n).1, xNat_cast]

end OMA.S_oeis_a225919.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a225919.main := by
  refine ⟨4, by omega, ![-2, 3, -4, 4], ?_⟩
  intro n
  have hx : ∀ k, (OMA.S_oeis_a225919.a 4 k : ℚ) = (OMA.S_oeis_a225919.Proof.x k : ℚ) := by
    intro k
    exact_mod_cast OMA.S_oeis_a225919.Proof.a_eq_x k
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, add_zero]
  change (OMA.S_oeis_a225919.a 4 (n + 4) : ℚ) =
    -2 * (OMA.S_oeis_a225919.a 4 n : ℚ) +
    3 * (OMA.S_oeis_a225919.a 4 (n + 1) : ℚ) +
    -4 * (OMA.S_oeis_a225919.a 4 (n + 2) : ℚ) +
    4 * (OMA.S_oeis_a225919.a 4 (n + 3) : ℚ)
  rw [hx, hx, hx, hx, hx]
  have hrec : OMA.S_oeis_a225919.Proof.x (n + 4) =
      4 * OMA.S_oeis_a225919.Proof.x (n + 3) -
      4 * OMA.S_oeis_a225919.Proof.x (n + 2) +
      3 * OMA.S_oeis_a225919.Proof.x (n + 1) -
      2 * OMA.S_oeis_a225919.Proof.x n := rfl
  rw [hrec]
  push_cast
  ring
