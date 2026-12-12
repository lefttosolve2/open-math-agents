import OMAReductions.R_mo_338377_R1_H2_R1

/-!
Tao's comparison with weighted prime-counting parity (arXiv:2308.07205, §2) admits
an exact discrete kernel. On the interval from pₖ to pₖ₊₁ the prime count is k+1,
and summing 1/(m(m+1)) telescopes to 1/pₖ - 1/pₖ₊₁. This separates the
nonoscillatory prime-counting approximation error from the weighted parity series.
-/

namespace OMA.R_mo_338377_R1_H2_R1_H2_R1

open Filter Finset Topology

private noncomputable def p (k : ℕ) : ℕ := Nat.nth Nat.Prime k

private theorem p_mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem p_two_le (k : ℕ) : 2 ≤ p k := (Nat.prime_nth_prime k).two_le

private theorem p_tendsto : Tendsto p atTop atTop := p_mono.tendsto_atTop

-- The interval counting identity also appears in MO 313999's first reduction.
private theorem count_on_block {k m : ℕ} (hm : m ∈ Ico (p k) (p (k + 1))) :
    Nat.primeCounting m = k + 1 := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hm
  have hlo' : p k + 1 ≤ m + 1 := Nat.succ_le_succ hlo
  have hhi' : m + 1 ≤ p (k + 1) := hhi
  have hcount : Nat.primeCounting' (p k + 1) = k + 1 := by
    have hprime : Nat.Prime (p k) := Nat.prime_nth_prime k
    have hindex : Nat.count Nat.Prime (p k) = k := Nat.primeCounting'_nth_eq k
    unfold Nat.primeCounting'
    rw [Nat.count_succ, if_pos hprime, hindex]
  have hlow := Nat.monotone_primeCounting' hlo'
  have hhigh := Nat.monotone_primeCounting' hhi'
  rw [hcount] at hlow
  rw [show Nat.primeCounting' (p (k + 1)) = k + 1 from Nat.primeCounting'_nth_eq _] at hhigh
  exact le_antisymm hhigh hlow

private noncomputable def primeRatio (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) / p k

private noncomputable def reciprocal (k : ℕ) : ℝ := 1 / (p k : ℝ)

private noncomputable def weight (m : ℕ) : ℝ := 1 / ((m : ℝ) * Real.log m)

private noncomputable def exactWeight (m : ℕ) : ℝ :=
  (Nat.primeCounting m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))

private def paritySign (m : ℕ) : ℝ := (-1 : ℝ) ^ (Nat.primeCounting m + 1)

private noncomputable def gap (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * (reciprocal k - reciprocal (k + 1))

private theorem sign_shift (k : ℕ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [pow_succ, mul_neg_one]

private theorem block_sum (k : ℕ) :
    (∑ m ∈ Ico (p k) (p (k + 1)), paritySign m * exactWeight m) = (-1 : ℝ) ^ k * gap k := by
  let r : ℕ → ℝ := fun m => 1 / (m : ℝ)
  have hs (m : ℕ) (hm : m ∈ Ico (p k) (p (k + 1))) :
      paritySign m * exactWeight m = (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (r m - r (m + 1)) := by
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) ((p_two_le k).trans (mem_Ico.mp hm).1))
    simp only [paritySign, exactWeight, count_on_block hm, sign_shift, neg_neg, r, Nat.cast_add,
      Nat.cast_one]
    field_simp [hmpos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
    ring
  rw [Finset.sum_congr rfl hs, ← mul_sum]
  have htel : (∑ m ∈ Ico (p k) (p (k + 1)), (r m - r (m + 1))) = r (p k) - r (p (k + 1)) := by
    rw [sum_Ico_eq_sub _ (p_mono (Nat.lt_succ_self k)).le]
    simp only [sum_range_sub', Nat.succ_eq_add_one]
    ring
  rw [htel]
  simp only [gap, reciprocal, r, mul_assoc]

private theorem endpoints (N : ℕ) :
    (∑ m ∈ range (p N), paritySign m * exactWeight m) =
      ∑ k ∈ range N, (-1 : ℝ) ^ k * gap k := by
  induction N with
  | zero =>
    simp [p, Nat.nth_prime_zero_eq_two, Finset.sum_range_succ, paritySign, exactWeight]
  | succ N ih =>
    rw [← sum_range_add_sum_Ico _ (p_mono (Nat.lt_succ_self N)).le, ih, block_sum, sum_range_succ]

private theorem gap_relation (k : ℕ) :
    gap k = primeRatio k - primeRatio (k + 1) + reciprocal (k + 1) := by
  simp only [gap, primeRatio, reciprocal, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul]
  ring

private theorem signed_difference (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range N, (-1 : ℝ) ^ k * (f k - f (k + 1))) =
      2 * (∑ k ∈ range N, (-1 : ℝ) ^ k * f k) - f 0 + (-1 : ℝ) ^ N * f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih, sign_shift]
    ring

-- Reuse the Chebyshev argument of the merged proof of mo-338377.R1.H2.R1.H1.
private theorem ratio_tendsto : Tendsto primeRatio atTop (𝓝 0) := by
  have hp : Tendsto (fun k => (p k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp p_tendsto
  have hlog := Real.tendsto_log_atTop.comp hp
  have hu : Tendsto (fun k => (Real.log 4 + 1) / Real.log (p k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hev := hp.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun k => by unfold primeRatio; positivity
  · filter_upwards [hev] with k hk
    have hk' : 1 < (p k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (p_two_le k))
    have hcount : Nat.primeCounting (p k) = k + 1 :=
      count_on_block (mem_Ico.mpr ⟨le_rfl, p_mono (Nat.lt_succ_self k)⟩)
    simp only [Nat.floor_natCast, hcount] at hk
    unfold primeRatio
    rw [le_div_iff₀ (Real.log_pos hk')] at hk
    rw [div_le_div_iff₀ (by linarith) (Real.log_pos hk')]
    simpa only [mul_div_cancel_left₀ _ (by linarith : (p k : ℝ) ≠ 0)] using hk

private theorem shift_reciprocal_converges : ∃ c : ℝ, Tendsto
    (fun N : ℕ => ∑ k ∈ range N, (-1 : ℝ) ^ k * reciprocal (k + 1)) atTop (𝓝 c) := by
  have hsucc : StrictMono (fun k : ℕ => k + 1) := fun _ _ h => Nat.add_lt_add_right h 1
  have hp : Tendsto (fun k => (p (k + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (p_tendsto.comp hsucc.tendsto_atTop)
  have hz : Tendsto (fun k => reciprocal (k + 1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  have hm : Antitone (fun k => reciprocal (k + 1)) := by
    intro i j hij
    have hpi : 0 < (p (i + 1) : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (p_two_le _))
    exact one_div_le_one_div_of_le hpi (by exact_mod_cast p_mono.monotone (Nat.add_le_add_right hij 1))
  simpa only [smul_eq_mul] using hm.tendsto_alternating_series_of_tendsto_zero hz

/-- The approximation of the discrete kernel by `1/(m log m)` has summable absolute error. -/
def H1 : Prop := Summable (fun m : ℕ => |exactWeight m - weight m|)

/-- The weighted prime-counting parity series has a limit. -/
def H2 : Prop := ∃ q : ℝ, Tendsto
    (fun N : ℕ => ∑ m ∈ range N, paritySign m * weight m) atTop (𝓝 q)

theorem main : H1 → H2 → OMA.R_mo_338377_R1_H2_R1.H2 := by
  intro happrox ⟨s, hparity⟩
  have herr : Summable (fun m => paritySign m * (exactWeight m - weight m)) :=
    Summable.of_norm_bounded happrox (fun m => by simp [paritySign, Real.norm_eq_abs])
  have hw := hparity.add herr.hasSum.tendsto_sum_nat
  have hexact : Tendsto (fun N : ℕ => ∑ m ∈ range N, paritySign m * exactWeight m) atTop
      (𝓝 (s + ∑' m, paritySign m * (exactWeight m - weight m))) := by
    refine hw.congr fun N => ?_
    rw [← sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  have hgap := (hexact.comp p_tendsto).congr endpoints
  obtain ⟨c, hc⟩ := shift_reciprocal_converges
  have hdiff := hgap.sub hc
  have hdiff' : Tendsto
      (fun N : ℕ => ∑ k ∈ range N, (-1 : ℝ) ^ k * (primeRatio k - primeRatio (k + 1))) atTop
      (𝓝 (s + (∑' m, paritySign m * (exactWeight m - weight m)) - c)) := by
    refine hdiff.congr fun N => ?_
    rw [← sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by rw [gap_relation]; ring)
  have hmono : StrictMono (fun m : ℕ => 2 * m) := fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
  have htwo : Tendsto (fun m : ℕ => 2 * m) atTop atTop := hmono.tendsto_atTop
  have hlim := (((hdiff'.comp htwo).add_const (primeRatio 0)).sub (ratio_tendsto.comp htwo)).div_const 2
  refine ⟨_, hlim.congr fun m => ?_⟩
  change ((∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * (primeRatio k - primeRatio (k + 1))) +
    primeRatio 0 - primeRatio (2 * m)) / 2 = _
  rw [signed_difference, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num,
    OMA.R_mo_338377_R1_H2_R1.paired_even_sum]
  change (2 * (∑ k ∈ range m, (primeRatio (2 * k) - primeRatio (2 * k + 1))) - primeRatio 0 +
    1 * primeRatio (2 * m) + primeRatio 0 - primeRatio (2 * m)) / 2 =
    ∑ k ∈ range m, (primeRatio (2 * k) - primeRatio (2 * k + 1))
  ring

end OMA.R_mo_338377_R1_H2_R1_H2_R1
