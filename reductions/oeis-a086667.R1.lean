import OMAStatements.S_oeis_a086667

-- Reduction oeis-a086667.R1 of A086667: Triangular array, read by rows: T(n,k) = greatest decimal number of length k contained as a string in the first n positions of the
-- Credit: @para1lel
-- Reflection transfers recurrence near zero to windows composed of nines.

namespace OMA.R_oeis_a086667_R1

open Filter Topology
open OMA.S_oeis_a086667 (window T)

/-- The decimal fractional parts of π approach zero arbitrarily closely. -/
def H1 : Prop := (0 : ℝ) ∈ closure (Set.range fun j : ℕ => Int.fract (Real.pi * 10 ^ j))

/-- The closure of the decimal orbit is invariant under reflection about one half. -/
def H2 : Prop :=
  let S := closure (Set.range fun j : ℕ => Int.fract (Real.pi * 10 ^ j))
  Set.MapsTo (fun x : ℝ => 1 - x) S S

theorem floor_mul_mod_eq_fract (x : ℝ) (hx : 0 ≤ x) (b : ℕ) (hb : 0 < b) :
    ⌊x * (b : ℝ)⌋₊ % b = ⌊Int.fract x * (b : ℝ)⌋₊ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hnonneg : 0 ≤ Int.fract x * (b : ℝ) := mul_nonneg (Int.fract_nonneg _) hb'.le
  have hdecomp : x * (b : ℝ) = Int.fract x * (b : ℝ) + ((⌊x⌋₊ * b : ℕ) : ℝ) := by
    rw [Nat.cast_mul, natCast_floor_eq_intCast_floor hx, Int.fract]
    ring
  have hlt : ⌊Int.fract x * (b : ℝ)⌋₊ < b := (Nat.floor_lt hnonneg).2 (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (Int.fract_lt_one x) hb')
  rw [hdecomp, Nat.floor_add_natCast hnonneg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem decimal_window_eq_fract (j k : ℕ) :
    window (j + 1) k = ⌊Int.fract (Real.pi * 10 ^ j) * (10 : ℝ) ^ k⌋₊ := by
  rw [window, show j + 1 + k - 1 = j + k by omega, pow_add, ← mul_assoc]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    floor_mul_mod_eq_fract (Real.pi * 10 ^ j) (by positivity) (10 ^ k) (by positivity)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086667.main := by
  intro hzero hreflect k _
  have hone : (1 : ℝ) ∈ closure (Set.range fun j : ℕ => Int.fract (Real.pi * 10 ^ j)) := by
    have hm : (1 - (0 : ℝ)) ∈ closure (Set.range fun j : ℕ => Int.fract (Real.pi * 10 ^ j)) :=
      hreflect hzero
    simpa only [sub_zero] using hm
  let B : ℕ := 10 ^ k
  have hB : 0 < B := by dsimp [B]; positivity
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp hone (1 / (B : ℝ)) (by positivity)
  let z := Real.pi * (10 : ℝ) ^ j
  change dist (1 : ℝ) (Int.fract z) < 1 / (B : ℝ) at hj
  rw [Real.dist_eq, abs_lt] at hj
  have hlow := (lt_div_iff₀ hB').mp hj.2
  have hu := mul_lt_mul_of_pos_right (Int.fract_lt_one z) hB'
  have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hfloor : ⌊Int.fract z * (B : ℝ)⌋₊ = B - 1 := by
    apply (Nat.floor_eq_iff (mul_nonneg (Int.fract_nonneg _) hB'.le)).2
    rw [hcast]
    exact ⟨by linarith, by linarith⟩
  have hwindow : window (j + 1) k = B - 1 := by
    rw [decimal_window_eq_fract]
    simpa only [B, z, Nat.cast_pow, Nat.cast_ofNat] using hfloor
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1 + k)] with n hn
  change B - 1 = (Finset.range (n - k + 1)).sup (fun i => window i k)
  symm
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun i _ => ?_
    have hi : window i k < B := Nat.mod_lt _ hB
    omega
  · rw [← hwindow]
    exact Finset.le_sup (f := fun i : ℕ => window i k) (b := j + 1)
      (Finset.mem_range.mpr (by omega))

end OMA.R_oeis_a086667_R1
