import OMAStatements.S_mo_492126
import Mathlib

open OMA.S_mo_492126 Filter

private lemma summable_weighted {x c : ℕ → ℝ} (hx : MemL1 x)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) : Summable (fun n => c n * x n) := by
  apply Summable.of_norm_bounded (g := fun n => |x n|) hx
  intro n
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc n).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc n).2

private lemma norm_bound {x y t : ℕ → ℝ} (hx : MemL1 x) (hy : MemL1 y)
    (ht : ∀ n, 0 < t n ∧ t n < 1) :
    outputNorm (applyKernel t x y) ≤ inputNorm x y := by
  let a := fun n => (1 - t n) * x n + t n * y n
  let b := fun n => t n * x n + (1 - t n) * y n
  have h₁ n : 0 ≤ t n ∧ t n ≤ 1 := ⟨(ht n).1.le, (ht n).2.le⟩
  have h₂ n : 0 ≤ 1 - t n ∧ 1 - t n ≤ 1 := ⟨by linarith [(ht n).2], by linarith [(ht n).1]⟩
  have hs₁ : Summable a := (summable_weighted hx h₂).add (summable_weighted hy h₁)
  have hs₂ : Summable b := (summable_weighted hx h₁).add (summable_weighted hy h₂)
  have hx' : MemL1 (fun n => |x n|) := by simpa [MemL1, abs_abs] using hx
  have hy' : MemL1 (fun n => |y n|) := by simpa [MemL1, abs_abs] using hy
  let A := fun n => (1 - t n) * |x n| + t n * |y n|
  let B := fun n => t n * |x n| + (1 - t n) * |y n|
  have hA : Summable A := (summable_weighted hx' h₂).add (summable_weighted hy' h₁)
  have hB : Summable B := (summable_weighted hx' h₁).add (summable_weighted hy' h₂)
  have h_abs₁ (n : ℕ) : |a n| ≤ A n := by
    simpa [a, A, abs_mul, abs_of_nonneg (h₂ n).1, abs_of_nonneg (h₁ n).1]
      using abs_add_le ((1 - t n) * x n) (t n * y n)
  have h_abs₂ (n : ℕ) : |b n| ≤ B n := by
    simpa [b, B, abs_mul, abs_of_nonneg (h₂ n).1, abs_of_nonneg (h₁ n).1]
      using abs_add_le (t n * x n) ((1 - t n) * y n)
  have h_sum₁ : |∑' n, a n| ≤ ∑' n, A n := by
    rw [abs_le]
    exact ⟨by rw [← tsum_neg]; exact (hA.neg).tsum_le_tsum (fun i => by have := abs_le.mp (h_abs₁ i); linarith) hs₁,
      hs₁.tsum_le_tsum (fun i => (abs_le.mp (h_abs₁ i)).2) hA⟩
  have h_sum₂ : |∑' n, b n| ≤ ∑' n, B n := by
    rw [abs_le]
    exact ⟨by rw [← tsum_neg]; exact (hB.neg).tsum_le_tsum (fun i => by have := abs_le.mp (h_abs₂ i); linarith) hs₂,
      hs₂.tsum_le_tsum (fun i => (abs_le.mp (h_abs₂ i)).2) hB⟩
  change |∑' n, a n| + |∑' n, b n| ≤ inputNorm x y
  apply (add_le_add h_sum₁ h_sum₂).trans
  rw [← hA.tsum_add hB, inputNorm, ← hx.tsum_add hy]
  apply le_of_eq
  congr 1
  funext i
  dsimp [A, B]
  ring

private lemma no_exact {x y t : ℕ → ℝ} (hx : MemL1 x) (hy : MemL1 y)
    (ht : ∀ n, 0 < t n ∧ t n < 1) (hxy : applyKernel t x y = (1, 0)) :
    inputNorm x y ≠ 1 := by
  intro hn
  have h₁ n : 0 ≤ t n ∧ t n ≤ 1 := ⟨(ht n).1.le, (ht n).2.le⟩
  have h₂ n : 0 ≤ 1 - t n ∧ 1 - t n ≤ 1 := ⟨by linarith [(ht n).2], by linarith [(ht n).1]⟩
  have hxs := summable_weighted hx (c := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hys := summable_weighted hy (c := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  simp only [one_mul] at hxs hys
  let a := fun n => (1 - t n) * x n + t n * y n
  let b := fun n => t n * x n + (1 - t n) * y n
  have hs₁ : Summable a := (summable_weighted hx h₂).add (summable_weighted hy h₁)
  have hs₂ : Summable b := (summable_weighted hx h₁).add (summable_weighted hy h₂)
  have ha : ∑' n, a n = 1 := congrArg Prod.fst hxy
  have hb : ∑' n, b n = 0 := congrArg Prod.snd hxy
  have hab : (fun n => a n + b n) = fun n => x n + y n := by
    funext n
    dsimp [a, b]
    ring
  have hmass : (∑' n, x n) + ∑' n, y n = 1 := by
    rw [← hxs.tsum_add hys, ← hab, hs₁.tsum_add hs₂, ha, hb, add_zero]
  let d := fun n => (|x n| - x n) + (|y n| - y n)
  have hds : Summable d := (hx.sub hxs).add (hy.sub hys)
  have hd0 : ∑' n, d n = 0 := by
    dsimp only [d]
    rw [(hx.sub hxs).tsum_add (hy.sub hys), hx.tsum_sub hxs, hy.tsum_sub hys]
    unfold inputNorm at hn
    linarith
  have hdn n : 0 ≤ d n := by
    dsimp [d]
    linarith [le_abs_self (x n), le_abs_self (y n)]
  have hdx n : d n = 0 := by
    have hn' := hds.le_tsum n (fun i _ => hdn i)
    linarith [hdn n]
  have hposX (n : ℕ) : 0 ≤ x n := by
    by_contra! h
    have h' := hdx n
    dsimp [d] at h'
    rw [abs_of_neg h] at h'
    linarith [le_abs_self (y n)]
  have hposY (n : ℕ) : 0 ≤ y n := by
    by_contra! h
    have h' := hdx n
    dsimp [d] at h'
    rw [abs_of_neg h] at h'
    linarith [le_abs_self (x n)]
  have hbn n : 0 ≤ b n := add_nonneg (mul_nonneg (h₁ n).1 (hposX n))
    (mul_nonneg (h₂ n).1 (hposY n))
  have hzero (n : ℕ) : x n = 0 ∧ y n = 0 := by
    have hbn' : b n = 0 := by
      have := hs₂.le_tsum n (fun i _ => hbn i)
      linarith [hbn n]
    dsimp [b] at hbn'
    have hpx := mul_nonneg (h₁ n).1 (hposX n)
    have hpy := mul_nonneg (h₂ n).1 (hposY n)
    exact ⟨(mul_eq_zero.mp (by linarith : t n * x n = 0)).resolve_left (ht n).1.ne',
      (mul_eq_zero.mp (by linarith : (1 - t n) * y n = 0)).resolve_left (sub_pos.mpr (ht n).2).ne'⟩
  simp [funext (fun n => (hzero n).1), funext (fun n => (hzero n).2)] at hmass

theorem OMA.solution : type_of% @OMA.S_mo_492126.main := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  have ht (n : ℕ) : 0 < t n ∧ t n < 1 := by
    have h : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have ht0 : Tendsto t atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 2)
    convert h using 1
    funext n
    simp only [t, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
  refine ⟨t, ht, ?_, ?_, (1, 0), ?_⟩
  · have h (n : ℕ) : (1 - t n) * atom n + t n * atom n = atom n := by ring
    have h' (n : ℕ) : t n * atom n + (1 - t n) * atom n = atom n := by ring
    have ha : ∑' n, atom n = 1 / 2 := by
      convert tsum_geometric_two' (1 / 2) using 2 with n
      simp [atom, pow_succ, div_div, mul_comm]
    simp [applyKernel, h, h', ha]
  · ext z
    constructor
    · rintro ⟨x, y, hx, hy, hn, rfl⟩
      exact (norm_bound hx hy ht).trans_lt hn
    · intro hz
      change outputNorm z < 1 at hz
      let p : ℝ → ℝ := fun s => ((1 - s) * z.1 - s * z.2) / (1 - 2 * s)
      let q : ℝ → ℝ := fun s => ((1 - s) * z.2 - s * z.1) / (1 - 2 * s)
      have hp : ContinuousAt p 0 := by apply ContinuousAt.div <;> first | fun_prop | norm_num
      have hq : ContinuousAt q 0 := by apply ContinuousAt.div <;> first | fun_prop | norm_num
      have hnorm : Tendsto (fun n => |p (t n)| + |q (t n)|) atTop (nhds (outputNorm z)) := by
        simpa [p, q, outputNorm] using
          ((continuous_abs.continuousAt.comp hp).tendsto.comp ht0).add
            ((continuous_abs.continuousAt.comp hq).tendsto.comp ht0)
      obtain ⟨N, hN⟩ := (hnorm.eventually_lt_const hz).exists
      let x : ℕ → ℝ := Pi.single N (p (t N))
      let y : ℕ → ℝ := Pi.single N (q (t N))
      have hx (i : ℕ) (hi : i ≠ N) : x i = 0 := Pi.single_eq_of_ne hi _
      have hy (i : ℕ) (hi : i ≠ N) : y i = 0 := Pi.single_eq_of_ne hi _
      have hn : 1 - 2 * t N ≠ 0 := by
        have he : (3 : ℝ) ≤ (N : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have ht' : t N ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) he
        linarith
      refine ⟨x, y, ?_, ?_, ?_, ?_⟩
      · exact summable_of_ne_finset_zero (s := {N}) (by simpa [hx])
      · exact summable_of_ne_finset_zero (s := {N}) (by simpa [hy])
      · unfold inputNorm
        rw [tsum_eq_single N (fun i hi => by simp [hx i hi]),
          tsum_eq_single N (fun i hi => by simp [hy i hi])]
        simpa [x, y] using hN
      · unfold applyKernel
        rw [tsum_eq_single N (fun i hi => by simp [hx i hi, hy i hi]),
          tsum_eq_single N (fun i hi => by simp [hx i hi, hy i hi])]
        rcases z with ⟨z₁, z₂⟩
        simp only [x, y, Pi.single_eq_same, Prod.mk.injEq]
        constructor <;> dsimp [p, q] <;>
          simp_rw [← mul_div_assoc] <;>
          rw [← add_div, div_eq_iff hn] <;> ring
  · intro x y hx hy hxy
    simpa [outputNorm] using no_exact hx hy ht hxy
