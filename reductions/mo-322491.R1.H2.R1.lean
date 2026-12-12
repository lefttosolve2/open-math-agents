import OMAReductions.R_mo_322491_R1

/-!
On every dyadic block, split the signed gaps into their mean and a centered sequence.
Abel summation bounds the weighted centered prefixes, and the linear lower bound
for the prime denominators controls the mean terms and scales the discrepancy.

Credit: @para1lel. The signed gaps are from @AndrewG179 (PR #119922).
The dyadic discrepancy direction was proposed by @joce in desk note #1033231.
-/

open Filter Finset OMA.S_mo_322491
open scoped Topology

namespace OMA.R_mo_322491_R1_H2_R1

private def width (j : ℕ) : ℕ := 2^j

private noncomputable def gap (k : ℕ) : ℝ :=
  (if Even k then -1 else 1) * (q (2*k+1) - q (2*k))

private noncomputable def mean (j : ℕ) : ℝ :=
  (∑ k ∈ range (width j), gap (width j + k)) / (width j : ℝ)

private noncomputable def weight (k : ℕ) : ℝ := (q (2*k))⁻¹

private theorem width_pos (j : ℕ) : 0 < width j := by simp [width]

private theorem weight_nonneg (k : ℕ) : 0 ≤ weight k := by
  apply inv_nonneg.mpr
  exact Nat.cast_nonneg _

private theorem weight_anti : Antitone weight := by
  intro i j hij
  apply inv_anti₀
  · dsimp [q]
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2*i)).pos
  · dsimp [q]
    exact_mod_cast (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (show 2*i ≤ 2*j by omega)

private theorem weight_start (j : ℕ) : weight (width j) ≤ (width j : ℝ)⁻¹ := by
  apply inv_anti₀ (by exact_mod_cast width_pos j)
  dsimp [q]
  have h : 2 * width j ≤ Nat.nth Nat.Prime (2 * width j) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
  exact_mod_cast (show width j ≤ Nat.nth Nat.Prime (2 * width j) by omega)

private theorem abel_bound (a b : ℕ → ℝ) (hb : Antitone b) (hb₀ : ∀ n, 0 ≤ b n)
    {n : ℕ} {D : ℝ} (bounded : ∀ k ≤ n, |∑ i ∈ range k, a i| ≤ D) :
    |∑ k ∈ range n, b k * a k| ≤ D * b 0 := by
  let A (k : ℕ) := ∑ i ∈ range k, a i
  have abel (k : ℕ) : (∑ i ∈ range k, b i * a i) =
      b k * A k + ∑ i ∈ range k, (b i - b (i+1)) * A (i+1) := by
    induction k with
    | zero => simp [A]
    | succ k ih =>
      rw [sum_range_succ (fun i => b i * a i), ih,
        sum_range_succ (fun i => (b i - b (i+1)) * A (i+1))]
      have succA : A (k+1) = A k + a k := sum_range_succ a k
      rw [succA]
      ring
  have telescope (k : ℕ) : (∑ i ∈ range k, (b i - b (i+1))) = b 0 - b k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  rw [abel]
  calc
    _ ≤ |b n * A n| + |∑ i ∈ range n, (b i - b (i+1)) * A (i+1)| := abs_add_le _ _
    _ ≤ b n * D + ∑ i ∈ range n, |(b i - b (i+1)) * A (i+1)| := by
      apply add_le_add _ (abs_sum_le_sum_abs _ _)
      rw [abs_mul, abs_of_nonneg (hb₀ _)]
      exact mul_le_mul_of_nonneg_left (bounded n le_rfl) (hb₀ _)
    _ ≤ b n * D + ∑ i ∈ range n, (b i - b (i+1)) * D := by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro i hi
      have hp := sub_nonneg.mpr (hb (Nat.le_succ i))
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (bounded (i+1) (mem_range.mp hi)) hp
    _ = _ := by rw [← sum_mul, telescope]; ring

private noncomputable def signedSum (n : ℕ) : ℝ := ∑ k ∈ range n, weight k * gap k

private theorem prefix_bound (j r : ℕ) (hr : r ≤ width j) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ s ≤ width j,
      |∑ i ∈ range s, (gap (width j + i) - mean j)| ≤ (width j : ℝ) * D) :
    |signedSum (width j + r) - signedSum (width j)| ≤ D + |mean j| := by
  let a (i : ℕ) := gap (width j + i) - mean j
  let b (i : ℕ) := weight (width j + i)
  have bnonneg (i : ℕ) : 0 ≤ b i := weight_nonneg _
  have banti : Antitone b := fun _ _ h => weight_anti (Nat.add_le_add_left h _)
  have bmax : b 0 ≤ (width j : ℝ)⁻¹ := by simpa [b] using weight_start j
  have hp : 0 < (width j : ℝ) := by exact_mod_cast width_pos j
  have centered : |∑ i ∈ range r, b i * a i| ≤ D := by
    refine (abel_bound a b banti bnonneg (fun s hs => hd s (hs.trans hr))).trans ?_
    calc
      _ ≤ ((width j : ℝ) * D) * (width j : ℝ)⁻¹ := mul_le_mul_of_nonneg_left bmax (by positivity)
      _ = D := by field_simp
  have mass : (∑ i ∈ range r, b i) ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ range r, (width j : ℝ)⁻¹ :=
        sum_le_sum fun i _ => (banti (Nat.zero_le i)).trans bmax
      _ = (r : ℝ) * (width j : ℝ)⁻¹ := by simp
      _ ≤ (width j : ℝ) * (width j : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
      _ = 1 := mul_inv_cancel₀ hp.ne'
  have constant : |∑ i ∈ range r, b i * mean j| ≤ |mean j| := by
    rw [← sum_mul, abs_mul, abs_of_nonneg (sum_nonneg fun i _ => bnonneg i)]
    simpa using mul_le_mul_of_nonneg_right mass (abs_nonneg (mean j))
  have split : signedSum (width j + r) - signedSum (width j) =
      (∑ i ∈ range r, b i * a i) + (∑ i ∈ range r, b i * mean j) := by
    simp only [signedSum, sum_range_add, add_sub_cancel_left, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [a, b]
    ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add centered constant)

private theorem width_succ (j : ℕ) : width (j+1) = width j + width j := by simp [width, pow_succ, Nat.mul_two]

private theorem block_convergence (B : ℕ → ℝ) (hB : Summable B)
    (bound : ∀ j r, r ≤ width j → |signedSum (width j + r) - signedSum (width j)| ≤ B j) :
    ∃ s : ℝ, Tendsto signedSum atTop (𝓝 s) := by
  let step (j : ℕ) := signedSum (width (j+1)) - signedSum (width j)
  have step_summable : Summable step := hB.of_norm_bounded fun j => by
    simpa only [step, Real.norm_eq_abs, width_succ] using bound j (width j) le_rfl
  have telescope (j : ℕ) : signedSum (width j) = signedSum (width 0) + ∑ k ∈ range j, step k := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ← add_assoc, ← ih]; simp [step]
  let s := signedSum (width 0) + ∑' j, step j
  have hsub : Tendsto (fun j => signedSum (width j)) atTop (𝓝 s) := by
    exact (tendsto_const_nhds.add step_summable.hasSum.tendsto_sum_nat).congr (fun j => (telescope j).symm)
  have hlog : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun j => ⟨width j, fun n hn => ?_⟩
    exact (Nat.log_pow (by decide : 1 < 2) j).symm.le.trans (Nat.log_mono_right hn)
  have hclose : Tendsto (fun n => |signedSum n - signedSum (width (Nat.log 2 n))|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB.tendsto_atTop_zero.comp hlog)
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let j := Nat.log 2 n
    have hlo : width j ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hhi : n < width (j+1) := Nat.lt_pow_succ_log_self (by decide) n
    rw [width_succ] at hhi
    have hr : n - width j ≤ width j := by omega
    change |signedSum n - signedSum (width j)| ≤ B j
    simpa only [Nat.add_sub_of_le hlo] using bound j (n - width j) hr
  have hd : Tendsto (fun n => signedSum n - signedSum (width (Nat.log 2 n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hclose.neg) hclose
      (fun _ => neg_abs_le _) (fun _ => le_abs_self _)
  refine ⟨s, ?_⟩
  convert hd.add (hsub.comp hlog) using 1
  · funext n
    dsimp
    ring
  · simp

/-- Absolute summability of the block means of the signed ordinary gaps. -/
def H1 : Prop := Summable (fun j : ℕ => |mean j|)

/-- The centered prefix discrepancies, scaled by the block lengths,
admit an absolutely summable majorant. -/
def H2 : Prop := ∃ D : ℕ → ℝ, Summable D ∧ (∀ j, 0 ≤ D j) ∧
  ∀ j r, r ≤ width j →
    |∑ i ∈ range r, (gap (width j + i) - mean j)| ≤ (width j : ℝ) * D j

theorem main : H1 → H2 → OMA.R_mo_322491_R1.H2 := by
  intro means ⟨D, hD, hn, bound⟩
  obtain ⟨s, hs⟩ := block_convergence (fun j => D j + |mean j|) (hD.add means)
    (fun j r hr => prefix_bound j r hr (hn j) (bound j))
  refine ⟨s, hs.congr fun n => ?_⟩
  apply sum_congr rfl
  intro k _
  simp only [weight, gap, div_eq_mul_inv]
  ring

end OMA.R_mo_322491_R1_H2_R1
