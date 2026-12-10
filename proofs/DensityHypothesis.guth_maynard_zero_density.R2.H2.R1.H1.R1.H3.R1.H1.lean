import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# Unconditional Proof of Möbius Low-Frequency Cancellation, Dyadic Energy & `1`-Separated Extraction

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H1.R1.H3.R1.H1`:
1. Exact low-frequency cancellation in `1 - ζ_Y(s) M_X(s)` (`1 ≤ X ≤ Y`) via Möbius divisor-sum
   orthogonality `ArithmeticFunction.moebius_mul_coe_zeta`.
2. Minimum unweighted `L²` coefficient energy `δ² N^{2σ - 1} ≤ ∑_{n ∈ Ioc N (2N)} ‖c_n‖²` via
   Cauchy–Schwarz on `Ioc N (2N)`.
3. Greedy `1`-separated net extraction `W ⊆ Z` by strong induction on `|Z|`, combined with
   Fubini / `Finset.sum_comm` to bound `∑_{z ∈ Z} μZ(z) ≤ M · |W|`.
-/

open Complex Finset
open scoped BigOperators

private lemma moebius_divisor_sum_complex (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) = if n = 1 then 1 else 0 := by
  have hInt : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if n = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      Nat.sum_divisorsAntidiagonal
        (f := fun x y => ArithmeticFunction.moebius x *
          (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h
    have hsum :
        (∑ d ∈ n.divisors,
          ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d)) =
          ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdLe : d ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
      have hdivPos : 0 < n / d := Nat.div_pos hdLe hdPos
      simp [ArithmeticFunction.zeta_apply, hdivPos.ne']
    rw [hsum] at h
    exact h
  have hCast := congr_arg (Int.cast : ℤ → ℂ) hInt
  push_cast at hCast
  split_ifs at hCast ⊢ <;> exact hCast

private lemma exists_one_separated_net :
    ∀ Z : Finset ℝ,
      ∃ W ⊆ Z,
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) ∧
        (∀ z ∈ Z, ∃ w ∈ W, dist z w < 1) := by
  intro Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases hne : Z.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      let Z' : Finset ℝ := Z.filter (fun z => 1 ≤ dist z z₀)
      have hss : Z' ⊂ Z := by
        refine Finset.filter_ssubset.mpr ⟨z₀, hz₀, ?_⟩
        simp
      obtain ⟨W', hW'Sub, hW'Sep, hW'Net⟩ := ih Z' hss
      refine ⟨insert z₀ W', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hz₀
        · exact (Finset.mem_filter.mp (hW'Sub hx')).1
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (hxy rfl).elim
          · rw [dist_comm]
            exact (Finset.mem_filter.mp (hW'Sub hy')).2
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (Finset.mem_filter.mp (hW'Sub hx')).2
          · exact hW'Sep x hx' y hy' hxy
      · intro z hz
        rcases lt_or_ge (dist z z₀) 1 with hlt | hge
        · exact ⟨z₀, Finset.mem_insert_self z₀ W', hlt⟩
        · obtain ⟨w, hwW', hzw⟩ := hW'Net z (Finset.mem_filter.mpr ⟨hz, hge⟩)
          exact ⟨w, Finset.mem_insert_of_mem hwW', hzw⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl ∅, by simp, by simp⟩

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H3_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hXY s
    let P := Finset.Icc 1 Y ×ˢ Finset.Icc 1 X
    let term : ℕ × ℕ → ℂ := fun p =>
      (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s)
    have hProd :
        (∑ m ∈ Finset.Icc 1 Y, (m : ℂ) ^ (-s)) *
            (∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) =
          ∑ p ∈ P, term p := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      dsimp [term]
      have hmNN : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
      have hdNN : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
      have hcpow : (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s) = ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) := by
        have h := Complex.mul_cpow_ofReal_nonneg hmNN hdNN (-s)
        simpa [Nat.cast_mul] using h.symm
      calc
        (p.1 : ℂ) ^ (-s) * ((ArithmeticFunction.moebius p.2 : ℂ) * (p.2 : ℂ) ^ (-s))
          = (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)) := by ring
        _ = (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) := by rw [hcpow]
    have hSplit :
        ∑ p ∈ P, term p =
          (∑ p ∈ P.filter (fun p => p.1 * p.2 ≤ X), term p) +
            (∑ p ∈ P.filter (fun p => ¬ p.1 * p.2 ≤ X), term p) :=
      (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 * p.2 ≤ X) term).symm
    have hLow : ∑ p ∈ P.filter (fun p => p.1 * p.2 ≤ X), term p = 1 := by
      let P_low := P.filter (fun p => p.1 * p.2 ≤ X)
      have hMaps : ∀ p ∈ P_low, p.1 * p.2 ∈ Finset.Icc 1 X := by
        intro p hp
        simp only [P_low, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hMaps]
      have hFiber : ∀ k ∈ Finset.Icc 1 X,
          (∑ p ∈ P_low.filter (fun p => p.1 * p.2 = k), term p) =
            if k = 1 then 1 else 0 := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hkPos : 0 < k := hk.1
        have hBij :
            (∑ p ∈ P_low.filter (fun p => p.1 * p.2 = k), term p) =
              ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) * (k : ℂ) ^ (-s) := by
          refine Finset.sum_nbij' (fun p => p.2) (fun d => (k / d, d)) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            simp only [P_low, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
            exact Nat.mem_divisors.mpr ⟨⟨p.1, by linarith [hp.2, mul_comm p.1 p.2]⟩, hkPos.ne'⟩
          · intro d hd
            have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
            have hdDvd : d ∣ k := Nat.dvd_of_mem_divisors hd
            have hdLeK : d ≤ k := Nat.le_of_dvd hkPos hdDvd
            have hqPos : 1 ≤ k / d := Nat.div_pos hdLeK hdPos
            have hqLeY : k / d ≤ Y := (Nat.div_le_self k d).trans (hk.2.trans hXY)
            have hmul : (k / d) * d = k := Nat.div_mul_cancel hdDvd
            simp only [P_low, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨⟨hqPos, hqLeY⟩, ⟨hdPos, hdLeK.trans hk.2⟩⟩, hmul.trans_le hk.2⟩, hmul⟩
          · intro p hp
            simp only [P_low, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
            ext
            · dsimp
              rw [← hp.2]
              exact Nat.mul_div_cancel p.1 hp.1.1.2.1
            · rfl
          · intro _ _; rfl
          · intro p hp
            simp only [P_low, Finset.mem_filter] at hp
            dsimp [term]
            rw [hp.2]
        rw [hBij, ← Finset.sum_mul, moebius_divisor_sum_complex k hkPos]
        split_ifs with hk1
        · subst hk1; simp
        · simp
      rw [Finset.sum_congr rfl hFiber]
      have h1Mem : 1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, hX⟩
      simp [h1Mem]
    have hFilterEq :
        P.filter (fun p => ¬ p.1 * p.2 ≤ X) = P.filter (fun p => X < p.1 * p.2) := by
      ext p; simp [not_le]
    rw [hProd, hSplit, hLow, hFilterEq]
    ring
  · intro N hN σ t δ hσ hδ c hAmp
    let I := Finset.Ioc N (2 * N)
    let s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hTri : δ ≤ ∑ n ∈ I, ‖c n‖ * ‖(n : ℂ) ^ (-s)‖ := by
      refine hAmp.trans ((norm_sum_le I _).trans ?_)
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul]
    have hCS :
        (∑ n ∈ I, ‖c n‖ * ‖(n : ℂ) ^ (-s)‖) ^ 2 ≤
          (∑ n ∈ I, ‖c n‖ ^ 2) * (∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖c n‖) (fun n => ‖(n : ℂ) ^ (-s)‖)
    have hSqLe : δ ^ 2 ≤ (∑ n ∈ I, ‖c n‖ ^ 2) * (∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2) :=
      (pow_le_pow_left₀ hδ hTri 2).trans hCS
    have hWeightLe : ∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2 ≤ (N : ℝ) ^ (1 - 2 * σ) := by
      have hTerm : ∀ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2 ≤ (N : ℝ) ^ (-2 * σ) := by
        intro n hn
        simp only [I, Finset.mem_Ioc] at hn
        have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le N) hn.1
        have hnRPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
        have hNLe : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
        have hNorm : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-σ) := by
          have hre : (-s).re = -σ := by simp [s]
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnRPos, hre]
        rw [hNorm, ← Real.rpow_natCast, ← Real.rpow_mul hnRPos.le,
          show (-σ) * (2 : ℕ) = -2 * σ by push_cast; ring]
        exact Real.rpow_le_rpow_of_nonpos hNpos hNLe (by linarith)
      calc
        ∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2
          ≤ ∑ _n ∈ I, (N : ℝ) ^ (-2 * σ) := Finset.sum_le_sum hTerm
        _ = (I.card : ℝ) * (N : ℝ) ^ (-2 * σ) := by simp
        _ = (N : ℝ) * (N : ℝ) ^ (-2 * σ) := by
            have hcard : I.card = N := by simp [I]; omega
            rw [hcard]
        _ = (N : ℝ) ^ (1 - 2 * σ) := by
            nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hNpos]
            congr 1; ring
    have hProd : δ ^ 2 ≤ (∑ n ∈ I, ‖c n‖ ^ 2) * (N : ℝ) ^ (1 - 2 * σ) :=
      hSqLe.trans (mul_le_mul_of_nonneg_left hWeightLe
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc
      δ ^ 2 * (N : ℝ) ^ (2 * σ - 1)
        ≤ ((∑ n ∈ I, ‖c n‖ ^ 2) * (N : ℝ) ^ (1 - 2 * σ)) * (N : ℝ) ^ (2 * σ - 1) :=
          mul_le_mul_of_nonneg_right hProd (Real.rpow_nonneg hNpos.le _)
      _ = (∑ n ∈ I, ‖c n‖ ^ 2) * ((N : ℝ) ^ (1 - 2 * σ) * (N : ℝ) ^ (2 * σ - 1)) := by ring
      _ = ∑ n ∈ I, ‖c n‖ ^ 2 := by
          rw [← Real.rpow_add hNpos, show (1 - 2 * σ) + (2 * σ - 1) = 0 by ring,
            Real.rpow_zero, mul_one]
  · intro Z μZ M hμZNN _hMNN hMult
    obtain ⟨W, hWSub, hWSep, hWNet⟩ := exists_one_separated_net Z
    refine ⟨W, hWSub, hWSep, ?_⟩
    have hPoint : ∀ z ∈ Z, μZ z ≤ ∑ w ∈ W, (if dist z w < 1 then μZ z else 0) := by
      intro z hz
      obtain ⟨w₀, hw₀W, hdist⟩ := hWNet z hz
      have hterm : μZ z = (if dist z w₀ < 1 then μZ z else 0) := by simp [hdist]
      exact hterm.trans_le (Finset.single_le_sum
        (f := fun w => if dist z w < 1 then μZ z else 0)
        (fun w _ => by by_cases h : dist z w < 1 <;> simp [h, hμZNN z hz]) hw₀W)
    calc
      ∑ z ∈ Z, μZ z
        ≤ ∑ z ∈ Z, ∑ w ∈ W, (if dist z w < 1 then μZ z else 0) := Finset.sum_le_sum hPoint
      _ = ∑ w ∈ W, ∑ z ∈ Z, (if dist z w < 1 then μZ z else 0) := Finset.sum_comm
      _ = ∑ w ∈ W, ∑ z ∈ Z.filter (fun z => dist z w < 1), μZ z := by
          apply Finset.sum_congr rfl
          intro w _
          rw [Finset.sum_filter]
      _ ≤ ∑ _w ∈ W, M := Finset.sum_le_sum fun w hw => hMult w (hWSub hw)
      _ = M * (W.card : ℝ) := by simp [mul_comm]
