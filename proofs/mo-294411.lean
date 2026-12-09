import OMAStatements.S_mo_294411

open OMA.S_mo_294411
open MeasureTheory Module
open scoped Pointwise

namespace OMA.P_mo_294411

lemma packing {m : ℕ} (b : Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (h : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → 2 ≤ ‖v‖) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≤
      volume (ZSpan.fundamentalDomain b) := by
  by_contra! hvol
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨x, y, hxy, hd⟩ :=
    exists_pair_mem_lattice_not_disjoint_vadd (ZSpan.isAddFundamentalDomain' b volume)
      (Metric.isOpen_ball.measurableSet.nullMeasurableSet) hvol
  obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, hvw⟩ := Set.not_disjoint_iff.mp hd
  change (y : EuclideanSpace ℝ (Fin m)) + w = (x : EuclideanSpace ℝ (Fin m)) + v at hvw
  symm at hvw
  have heq : (x : EuclideanSpace ℝ (Fin m)) - (y : EuclideanSpace ℝ (Fin m)) = w - v := by
    calc
      _ = ((x : EuclideanSpace ℝ (Fin m)) + v) - ((y : EuclideanSpace ℝ (Fin m)) + v) := by abel
      _ = _ := by rw [hvw]; abel
  have hn : (x : EuclideanSpace ℝ (Fin m)) - (y : EuclideanSpace ℝ (Fin m)) ≠ 0 :=
    sub_ne_zero.mpr (fun e => hxy (Subtype.ext e))
  have hmin := h _ (Submodule.sub_mem _ x.property y.property) hn
  rw [heq] at hmin
  rw [Metric.mem_ball, dist_zero_right] at hv hw
  have htri := norm_sub_le w v
  linarith

end OMA.P_mo_294411

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_294411.main := by
  intro lam b h0 hgram hmin hrec
  have hstep (n m : ℕ) (hm : m = n + 24) : lam m = lam n / 2 ^ n := by
    rw [hm]
    exact hrec n
  have h216 : lam 216 = (1 : ℝ) / 2 ^ 864 := by
    rw [hstep 192 216 rfl, hstep 168 192 rfl, hstep 144 168 rfl,
      hstep 120 144 rfl, hstep 96 120 rfl, hstep 72 96 rfl,
      hstep 48 72 rfl, hstep 24 48 rfl, hstep 0 24 rfl, h0]
    rw [show (864 : ℕ) = 216 * 4 by decide, pow_mul]
    norm_num
  have hp := OMA.P_mo_294411.packing (b 192) (hmin 192)
  have hfinite : volume (ZSpan.fundamentalDomain (b 192)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (b 192)).measure_lt_top.ne
  have hp' := ENNReal.toReal_mono hfinite hp
  have hv :
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (192 + 24))) 1) =
        ENNReal.ofReal (Real.pi ^ 108 / (Nat.factorial 108 : ℝ)) := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 108) (by simp)]
    simp
  rw [hv, ENNReal.toReal_ofReal (by positivity)] at hp'
  have hpi : (3 : ℝ) ^ 108 ≤ Real.pi ^ 108 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le _
  have hlower : (1 : ℝ) / 2 ^ 432 < Real.pi ^ 108 / (Nat.factorial 108 : ℝ) := by
    calc
      _ < (3 : ℝ) ^ 108 / (Nat.factorial 108 : ℝ) := by
        rw [show (432 : ℕ) = 216 * 2 by decide, pow_mul]
        norm_num [Nat.factorial]
      _ ≤ _ := div_le_div_of_nonneg_right hpi (by positivity)
  have hlt := hlower.trans_le hp'
  have hgram192 := hgram 192
  change lam 216 = _ at hgram192
  rw [h216] at hgram192
  have hsq := pow_lt_pow_left₀ hlt (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [← hgram192] at hsq
  rw [div_pow, one_pow, ← pow_mul] at hsq
  exact (lt_irrefl ((1 : ℝ) / 2 ^ 864)) hsq
