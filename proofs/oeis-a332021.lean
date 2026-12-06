import OMAStatements.S_oeis_a332021
import Mathlib

namespace OMA.A332021P

open OMA.S_oeis_a332021 Filter Topology

theorem lt_primeAt (m : ℕ) (hm : 1 ≤ m) : m < primeAt m := by
  unfold primeAt
  have := Nat.add_two_le_nth_prime (m - 1)
  omega

theorem nonres_iff (m : ℕ) (hm : 1 ≤ m) : nonresidue m ↔ ¬ residue m := by
  unfold nonresidue
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 := Nat.le_of_dvd (by omega) h0
    have h2 := lt_primeAt m hm
    omega

theorem count_add (x : ℝ) : nonresidueCount x + residueCount x = ⌊x⌋₊ := by
  classical
  unfold nonresidueCount residueCount
  have : (Finset.Icc 1 ⌊x⌋₊).filter nonresidue = (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ residue m) := by
    apply Finset.filter_congr
    intro m hm
    exact nonres_iff m (Finset.mem_Icc.mp hm).1
  convert Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 ⌊x⌋₊) (fun m => residue m) using 1
  · rw [add_comm]
    congr 1
    convert congrArg Finset.card this using 2
  · simp

theorem solved : Filter.Tendsto (fun x : ℝ => (residueCount x : ℝ) / x) Filter.atTop (nhds (1 / 2 : ℝ)) →
    Filter.Tendsto (fun x : ℝ => (nonresidueCount x : ℝ) / x) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  intro h
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have := hf.sub h
  norm_num at this
  refine this.congr' (Eventually.of_forall fun x => ?_)
  have hc := count_add x
  have : (nonresidueCount x : ℝ) = (⌊x⌋₊ : ℝ) - (residueCount x : ℝ) := by
    rw [← hc]; push_cast; ring
  simp only [this, sub_div]

end OMA.A332021P

theorem OMA.solution : type_of% @OMA.S_oeis_a332021.main := OMA.A332021P.solved
