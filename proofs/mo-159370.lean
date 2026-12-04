import OMAStatements.S_mo_159370

open Filter Asymptotics

namespace OMA.S_mo_159370

def paritySeq (r : ℕ) : Seq :=
  ⟨fun n => if n % 2 = r then n ^ 2 else n, by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    split
    · simpa only [id_eq, pow_two] using Nat.le_mul_self n
    · exact le_rfl⟩

lemma paritySeq_not_leO {r s : ℕ} (hr : r < 2) (hrs : r ≠ s) :
    ¬ leO (paritySeq r) (paritySeq s) := by
  intro h
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨M, hM⟩ := exists_nat_gt (max C 0)
  let n := 2 * max N M + r
  have hmax : max N M ≤ n := by
    dsimp [n]
    omega
  have hparity : n % 2 = r := by
    dsimp [n]
    omega
  have hnNonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hbound : (n : ℝ) ^ 2 ≤ C * (n : ℝ) := by
    simpa only [paritySeq, hparity, if_true, if_neg hrs, Nat.cast_pow, Real.norm_eq_abs,
      abs_of_nonneg hnNonneg, abs_of_nonneg (sq_nonneg (n : ℝ))] using
      hN n ((le_max_left N M).trans hmax)
  have hMn : (M : ℝ) ≤ n := by
    exact_mod_cast (le_max_right N M).trans hmax
  have hCn := (le_max_left C 0).trans_lt (hM.trans_le hMn)
  have hnPos := (le_max_right C 0).trans_lt (hM.trans_le hMn)
  exact (not_lt_of_ge hbound) (by
    simpa only [pow_two] using mul_lt_mul_of_pos_right hCn hnPos)

end OMA.S_mo_159370

open OMA.S_mo_159370

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, order, wf, φ, _, hφ⟩
  rcases le_total (φ (paritySeq 0)) (φ (paritySeq 1)) with h | h
  · exact paritySeq_not_leO (by decide) (by decide) ((hφ _ _).mpr h)
  · exact paritySeq_not_leO (by decide) (by decide) ((hφ _ _).mpr h)
