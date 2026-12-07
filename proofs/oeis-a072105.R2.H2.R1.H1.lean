import OMAReductions.R_oeis_a072105_R2_H2_R1
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.IntervalCases


-- Credit: @thesky1231
/-!
At time 2k subtract the affine solution 4k - 4. Until the next division by
four the resulting update is affine. Its residue and k modulo four suffice
to determine the number of remaining steps. The table below is verified
at each of its transitions.
-/

open OMA.S_oeis_a072105

namespace A072105Return

private def shifted (x : ℤ) (n : ℕ) : ℤ := cSeq x n - (2 * (n : ℤ) - 4)

private theorem seq_succ (x : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    cSeq x (n + 1) =
      if Even (cSeq x n) then cSeq x n / 2 + (n : ℤ)
      else 2 * cSeq x n - (n : ℤ) := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem shifted_succ (x : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    shifted x (n + 1) =
      if shifted x n % 2 = 0 then shifted x n / 2
      else 2 * shifted x n + (n : ℤ) - 6 := by
  unfold shifted
  rw [seq_succ x n hn]
  simp only [Int.even_iff, Nat.cast_add, Nat.cast_one]
  split_ifs <;> omega

private def folded (x : ℤ) (k : ℕ) : ℤ := shifted x (2 * k)

private theorem folded_succ (x : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    folded x (k + 1) =
      if folded x k % 4 = 0 then folded x k / 4
      else if folded x k % 4 = 2 then folded x k + 2 * (k : ℤ) - 5
      else folded x k + (k : ℤ) - 3 := by
  unfold folded
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    shifted_succ x (2 * k + 1) (by omega), shifted_succ x (2 * k) (by omega)]
  push_cast
  split_ifs <;> omega

/-- Number of folded steps to the next division, from the two residues modulo four. -/
private def divisionDistance : ℤ → ℤ → ℕ
  | 0, 1 => 5
  | 0, 2 => 5
  | 0, 3 => 1
  | 1, 1 => 4
  | 1, 2 => 4
  | 1, 3 => 2
  | 2, 1 => 1
  | 2, 2 => 7
  | 2, 3 => 3
  | 3, 1 => 6
  | 3, 2 => 2
  | 3, 3 => 2
  | _, _ => 0

private theorem divisionDistance_le (k r : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < 4)
    (hr₀ : 0 ≤ r) (hr₁ : r < 4) : divisionDistance k r ≤ 7 := by
  interval_cases k <;> interval_cases r <;> decide

private theorem divisionDistance_step (k r : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < 4)
    (hr₀ : 1 ≤ r) (hr₁ : r < 4) :
    divisionDistance ((k + 1) % 4) ((r + if r = 2 then 2 * k - 5 else k - 3) % 4) + 1 =
      divisionDistance k r := by
  interval_cases k <;> interval_cases r <;> decide

private theorem residue_step (x : ℤ) (k : ℕ) (hk : 1 ≤ k) (h : folded x k % 4 ≠ 0) :
    let u := (k : ℤ) % 4
    let r := folded x k % 4
    folded x (k + 1) % 4 = (r + if r = 2 then 2 * u - 5 else u - 3) % 4 := by
  dsimp
  rw [folded_succ x k hk, if_neg h]
  split_ifs <;> omega

private theorem reach_division (x : ℤ) (budget : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      divisionDistance ((k : ℤ) % 4) (folded x k % 4) ≤ budget →
      ∃ j ≤ budget, folded x (k + j) % 4 = 0 := by
  induction budget with
  | zero =>
    intro k hk bound
    by_cases cut : folded x k % 4 = 0
    · exact ⟨0, by omega, by simpa using cut⟩
    · have step := divisionDistance_step ((k : ℤ) % 4) (folded x k % 4)
        (by omega) (by omega) (by omega) (by omega)
      omega
  | succ budget ih =>
    intro k hk bound
    by_cases cut : folded x k % 4 = 0
    · exact ⟨0, by omega, by simpa using cut⟩
    · have step := divisionDistance_step ((k : ℤ) % 4) (folded x k % 4)
        (by omega) (by omega) (by omega) (by omega)
      have nextK : ((k + 1 : ℕ) : ℤ) % 4 = (((k : ℤ) % 4) + 1) % 4 := by
        push_cast
        omega
      have nextBudget : divisionDistance (((k + 1 : ℕ) : ℤ) % 4)
          (folded x (k + 1) % 4) ≤ budget := by
        rw [nextK, residue_step x k hk cut]
        omega
      obtain ⟨j, jle, hit⟩ := ih (k + 1) (by omega) nextBudget
      exact ⟨j + 1, by omega, by rwa [show k + (j + 1) = k + 1 + j by omega]⟩

/-- Among any eight consecutive terms with positive even indices, at least one is
divisible by four, uniformly over the starting value. -/
theorem return_in_eight (x : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ j ≤ 7, cSeq x (2 * (k + j)) % 4 = 0 := by
  obtain ⟨j, hj, reset⟩ := reach_division x 7 k hk
    (divisionDistance_le _ _ (by omega) (by omega) (by omega) (by omega))
  unfold folded shifted at reset
  push_cast at reset
  exact ⟨j, hj, by omega⟩

/- The table is expressed in forty-eighths and is the shifted form of the
   cap table in minimumnz's PR #130863. The positive-part error measured
   against it decreases by a factor of four at each division. -/
end A072105Return




namespace A072105Subsequence

open OMA.S_oeis_a072105 Filter Topology

theorem sampled_subsequence (x : ℕ) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ (∀ k, 0 < T k) ∧
      (∀ k, Even (T k) ∧ cSeq (x : ℤ) (T k) % 4 = 0) ∧
      Tendsto (fun k => (T (k + 1) : ℝ) / (T k : ℝ)) atTop (nhds 1) := by
  let j (k : ℕ) : ℕ := Nat.find (A072105Return.return_in_eight x (k+1) (by omega))
  have hj (k : ℕ) : j k ≤ 7 ∧ cSeq (x : ℤ) (2 * (k+1+j k)) % 4 = 0 :=
    Nat.find_spec (A072105Return.return_in_eight x (k+1) (by omega))
  let next (k : ℕ) := k+1+j k
  let u (k : ℕ) := next^[k+1] 0
  let T (k : ℕ) := 2*u k
  have hu (k : ℕ) : u (k+1) = next (u k) :=
    Function.iterate_succ_apply' next (k+1) 0
  have hm : StrictMono T := by
    apply strictMono_nat_of_lt_succ
    intro k
    change 2*u k < 2*u (k+1)
    rw [hu]
    dsimp [next]
    omega
  have hzero : 0 < T 0 := by
    change 0 < 2*(next^[1] 0)
    rw [Function.iterate_one]
    dsimp [next]
    omega
  have hp (k : ℕ) : 0 < T k := hzero.trans_le (hm.monotone (Nat.zero_le k))
  have hcap (k : ℕ) : T (k+1) ≤ T k+16 := by
    change 2*u (k+1) ≤ 2*u k+16
    rw [hu]
    dsimp [next]
    have h := (hj (u k)).1
    omega
  have htimes (k : ℕ) : Even (T k) ∧ cSeq (x : ℤ) (T k)%4 = 0 := by
    refine ⟨⟨u k, by simp only [T,two_mul]⟩, ?_⟩
    change cSeq (x : ℤ) (2*(next^[k+1] 0))%4 = 0
    rw [Function.iterate_succ_apply']
    exact (hj _).2
  refine ⟨T,hm,hp,htimes,?_⟩
  have hT : Tendsto (fun k => (T k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
  have hInv : Tendsto (fun k => (T k : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hT
  have hc : Tendsto (fun _ : ℕ => (16 : ℝ)) atTop (nhds 16) := tendsto_const_nhds
  have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hUpper : Tendsto (fun k => (1 : ℝ)+16/(T k : ℝ)) atTop (nhds 1) := by
    simpa [div_eq_mul_inv] using hc1.add (hc.mul hInv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hc1 hUpper
  · intro k
    have hTk : 0 < (T k : ℝ) := by exact_mod_cast hp k
    apply (le_div_iff₀ hTk).2
    rw [one_mul]
    exact_mod_cast (hm.monotone (Nat.le_succ k))
  · intro k
    have hTk : 0 < (T k : ℝ) := by exact_mod_cast hp k
    apply (div_le_iff₀ hTk).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ hTk.ne']
    exact_mod_cast hcap k

end A072105Subsequence

theorem OMA.solution : OMA.R_oeis_a072105_R2_H2_R1.H1 := by
  intro x _
  exact A072105Subsequence.sampled_subsequence x
