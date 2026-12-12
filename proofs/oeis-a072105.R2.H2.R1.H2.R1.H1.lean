import OMAReductions.R_oeis_a072105_R2_H2_R1_H2_R1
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

namespace A072105UniversalCap

open OMA.S_oeis_a072105

-- Cap table and transition proof adapted from minimumnz, upstream reduction R1.

theorem next_step (x : ℤ) (n : ℕ) (hn : 0<n) :
    cSeq x (n+1) = if cSeq x n % 2 = 0 then cSeq x n / 2+n else 2*cSeq x n-n := by
  cases n with
  | zero => omega
  | succ n => simp [cSeq,Int.even_iff,Nat.cast_add,Nat.cast_one]

private def cap (t r : ℤ) : ℤ :=
  if t=0 then (if r=0 then 244 else if r=1 then 496 else if r=2 then 244 else 784)
  else if t=1 then (if r=0 then 832 else if r=1 then 340 else if r=2 then 544 else 205)
  else if t=2 then (if r=0 then 352 else if r=1 then 352 else if r=2 then 352 else 640)
  else (if r=0 then 400 else if r=1 then 448 else if r=2 then 688 else 232)

private def jump (k z : ℤ) : ℤ :=
  if z%4=0 then z/4+3*k+1 else if z%4=2 then z+2*k-1 else z+k+1

private theorem pair_step (x : ℤ) (k : ℕ) (hk : 0<k) :
    cSeq x (2*(k+1)) = jump k (cSeq x (2*k)) := by
  rw [show 2*(k+1)=(2*k+1)+1 by omega,next_step _ _ (by omega),next_step _ _ (by omega)]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,jump]
  split_ifs <;> omega

set_option maxHeartbeats 5000000 in
private theorem cap_step (k z e : ℤ) (hk : 0≤k) (_he : 0≤e)
    (h : 48*z≤cap (k%4) (z%4)*k+e) :
    48*jump k z ≤ cap ((k+1)%4) (jump k z%4)*(k+1)+(if z%4=0 then e/4 else e) := by
  have ht0 : 0≤k%4 := Int.emod_nonneg _ (by decide)
  have ht4 : k%4<4 := Int.emod_lt_of_pos _ (by decide)
  have hr0 : 0≤z%4 := Int.emod_nonneg _ (by decide)
  have hr4 : z%4<4 := Int.emod_lt_of_pos _ (by decide)
  have tk := (Int.mod_modEq k 4).symm
  have zr := (Int.mod_modEq z 4).symm
  have tnext : (k+1)%4=(k%4+1)%4 := tk.add (Int.ModEq.refl 1)
  have rOdd : (z+k+1)%4=(z%4+k%4+1)%4 := (zr.add tk).add (Int.ModEq.refl 1)
  have rTwo : (z+2*k-1)%4=(z%4+2*(k%4)-1)%4 :=
    (zr.add ((Int.ModEq.refl 2).mul tk)).sub (Int.ModEq.refl 1)
  rw [tnext]
  generalize ht : k%4=t at h ht0 ht4 rOdd rTwo ⊢
  generalize hr : z%4=r at h hr0 hr4 rOdd rTwo
  interval_cases t <;> interval_cases r <;>
    simp only [cap,jump,hr,Int.reduceAdd,Int.reduceMul,Int.reduceSub,Int.reduceMod,Int.reduceEq,
      if_true,if_false] at h rOdd rTwo ⊢ <;>
    simp (config := { failIfUnchanged := false }) only [rOdd,rTwo,Int.reduceEq,if_true,if_false] <;>
    first | omega | split_ifs <;> omega

private def excess (x : ℤ) (k : ℕ) : ℤ :=
  let z := cSeq x (2 * k)
  max 0 (48 * z - cap ((k : ℤ) % 4) (z % 4) * k)

private theorem excess_nonneg (x : ℤ) (k : ℕ) : 0 ≤ excess x k := le_max_left _ _

private theorem excess_step (x : ℤ) (k : ℕ) (hk : 0 < k) :
    excess x (k + 1) ≤
      if cSeq x (2 * k) % 4 = 0 then excess x k / 4 else excess x k := by
  let z := cSeq x (2 * k)
  let e := excess x k
  have he : 0 ≤ e := excess_nonneg x k
  have hbound : 48 * z ≤ cap ((k : ℤ) % 4) (z % 4) * k + e := by
    have h := le_max_right 0 (48 * z - cap ((k : ℤ) % 4) (z % 4) * k)
    change 48 * z - cap ((k : ℤ) % 4) (z % 4) * k ≤ e at h
    omega
  have h := cap_step k z e (by positivity) he hbound
  change 48 * jump k (cSeq x (2 * k)) ≤ _ at h
  have hs := pair_step x k hk
  dsimp only [z] at h
  rw [← hs] at h
  unfold excess
  change max 0 (48 * cSeq x (2 * (k + 1)) -
    cap (((k + 1 : ℕ) : ℤ) % 4) (cSeq x (2 * (k + 1)) % 4) * (k + 1 : ℕ)) ≤
      if cSeq x (2 * k) % 4 = 0 then e / 4 else e
  push_cast
  apply max_le
  · split_ifs <;> omega
  · omega

private theorem excess_decreases (x : ℤ) (k : ℕ) (hk : 0 < k) :
    excess x (k + 1) ≤ excess x k := by
  apply (excess_step x k hk).trans
  have h := excess_nonneg x k
  split_ifs <;> omega

private theorem excess_antitone (x : ℤ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    excess x b ≤ excess x a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (excess_decreases x k (ha.trans_le hk)).trans ih

private theorem excess_eight (x : ℤ) (k : ℕ) (hk : 0 < k) :
    excess x (k + 8) ≤ excess x k / 4 := by
  obtain ⟨j, hj, hz⟩ := A072105Return.return_in_eight x k (by omega)
  have hstep := excess_step x (k + j) (by omega)
  rw [if_pos hz] at hstep
  have hbefore := excess_antitone x hk (show k ≤ k + j by omega)
  have hafter := excess_antitone x (show 0 < k + j + 1 by omega)
    (show k + j + 1 ≤ k + 8 by omega)
  omega

private theorem excess_eventually_zero (x : ℤ) : ∃ t : ℕ, 0 < t ∧ excess x t = 0 := by
  have result (m : ℕ) : ∀ k, 0 < k → (excess x k).toNat = m →
      ∃ t : ℕ, k ≤ t ∧ excess x t = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k hk hm
      by_cases hz : excess x k = 0
      · exact ⟨k, le_rfl, hz⟩
      · have hk0 := excess_nonneg x k
        have hn0 := excess_nonneg x (k + 8)
        have h := excess_eight x k hk
        have hlt : (excess x (k + 8)).toNat < m := by omega
        obtain ⟨t, ht, he⟩ := ih _ hlt _ (by omega) rfl
        exact ⟨t, by omega, he⟩
  obtain ⟨t, ht, he⟩ := result (excess x 1).toNat 1 (by decide) rfl
  exact ⟨t, by omega, he⟩

/-- Every integer seed eventually satisfies the cap previously obtained at seed 3. -/
theorem eventual_upper (x : ℤ) : ∃ N : ℕ, ∀ n ≥ N, 3 * cSeq x n ≤ 46 * (n : ℤ) := by
  obtain ⟨t, ht, he⟩ := excess_eventually_zero x
  refine ⟨2 * t, ?_⟩
  intro n hn
  let k := n / 2
  have tk : t ≤ k := by omega
  have kp : 0 < k := ht.trans_le tk
  have en := excess_antitone x ht tk
  have hmax := le_max_right 0
    (48 * cSeq x (2 * k) - cap ((k : ℤ) % 4) (cSeq x (2 * k) % 4) * k)
  change _ ≤ excess x k at hmax
  have h : 48 * cSeq x (2 * k) ≤ cap ((k : ℤ) % 4) (cSeq x (2 * k) % 4) * k := by
    omega
  have hr0 : 0 ≤ cSeq x (2 * k) % 4 := Int.emod_nonneg _ (by decide)
  have hr4 : cSeq x (2 * k) % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  by_cases evenN : n = 2 * k
  · rw [evenN]
    push_cast
    unfold cap at h
    split_ifs at h <;> omega
  · have oddN : n = 2 * k + 1 := by omega
    rw [oddN, next_step _ _ (by omega)]
    push_cast
    unfold cap at h
    split_ifs at * <;> omega

end A072105UniversalCap

theorem OMA.solution : OMA.R_oeis_a072105_R2_H2_R1_H2_R1.H1 := A072105UniversalCap.eventual_upper
