import OMAStatements.S_oeis_a005669

-- Reduction oeis-a005669.R1 of A005669: Indices of primes where largest gap occurs.
-- Credit: @para1lel
-- Compare the same record gap on the record-number and prime-index scales.

namespace OMA.R_oeis_a005669_R1

open Filter Topology
open OMA.S_oeis_a005669 (primeGap IsRecordGap a)

/-- The quadratic record-height law suggested by Kourbatov's model. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (primeGap (Nat.nth IsRecordGap n) : ℝ) / ((n : ℝ) / 2) ^ 2)
    atTop (𝓝 1)

/-- The Cramér–Shanks asymptotic in the index of the running maximum. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => (((Finset.range (k + 1)).sup primeGap : ℕ) : ℝ) /
    Real.log ((k : ℝ) + 1) ^ 2) atTop (𝓝 1)

theorem record_gap_is_maximum {k : ℕ} (h : IsRecordGap k) :
    (Finset.range (k + 1)).sup primeGap = primeGap k := by
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases hjk.lt_or_eq with hjk | rfl
    · exact (h j hjk).le
    · exact le_rfl
  · exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self k))

theorem square_root_ratio {g : ℕ → ℕ} {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (h : Tendsto (fun n => (g n : ℝ) / d n ^ 2) atTop (𝓝 1)) :
    Tendsto (fun n => Real.sqrt (g n) / d n) atTop (𝓝 1) := by
  have h' := h.sqrt
  rw [Real.sqrt_one] at h'
  refine h'.congr fun n => ?_
  rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (hd n)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005669.main := by
  intro hheight hmax
  let r : ℕ → ℕ := Nat.nth IsRecordGap
  have hh : Tendsto (fun n : ℕ => Real.sqrt (primeGap (r n)) / ((n : ℝ) / 2)) atTop (𝓝 1) :=
    square_root_ratio (fun _ => by positivity) hheight
  have hinf : (Set.ofPred IsRecordGap).Infinite := by
    intro hfin
    have hz : Tendsto (fun n : ℕ => Real.sqrt (primeGap (r n)) / ((n : ℝ) / 2)) atTop (𝓝 0) := by
      refine (tendsto_const_div_atTop_nhds_zero_nat (Real.sqrt (primeGap 0) * 2)).congr' ?_
      filter_upwards [eventually_ge_atTop hfin.toFinset.card] with n hn
      change Real.sqrt (primeGap 0) * 2 / n = Real.sqrt (primeGap (r n)) / ((n : ℝ) / 2)
      rw [show r n = 0 from Nat.nth_of_card_le hfin hn, div_div_eq_mul_div]
    exact zero_ne_one (tendsto_nhds_unique hz hh)
  have hr : Tendsto r atTop atTop := (Nat.nth_strictMono hinf).tendsto_atTop
  have hm : Tendsto (fun k : ℕ =>
      Real.sqrt (((Finset.range (k + 1)).sup primeGap : ℕ) : ℝ) /
        Real.log ((k : ℝ) + 1)) atTop (𝓝 1) :=
    square_root_ratio (fun k => Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))) hmax
  have hs : Tendsto (fun n : ℕ => Real.sqrt (primeGap (r n)) / Real.log (a n : ℝ)) atTop (𝓝 1) := by
    refine (hm.comp hr).congr fun n => ?_
    change Real.sqrt (((Finset.range (r n + 1)).sup primeGap : ℕ) : ℝ) /
      Real.log ((r n : ℝ) + 1) = _
    rw [record_gap_is_maximum (Nat.nth_mem_of_infinite hinf n)]
    simp [a, r]
  have hd := hh.div hs one_ne_zero
  rw [div_self one_ne_zero] at hd
  refine hd.congr fun n => ?_
  change (Real.sqrt (primeGap (r n)) / ((n : ℝ) / 2)) /
      (Real.sqrt (primeGap (r n)) / Real.log (a n : ℝ)) = _
  have hgap : 0 < primeGap (r n) :=
    Nat.sub_pos_of_lt (Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self _))
  have hsqrt : Real.sqrt (primeGap (r n) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast hgap)).ne'
  exact div_div_div_cancel_left' _ _ hsqrt

end OMA.R_oeis_a005669_R1
