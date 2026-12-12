import OMAStatements.S_oeis_a399307

/-!
The Lucas shift and the doubling step both multiply the residue by two modulo five.
Every nonzero residue therefore reaches residue one, where the four-step map acts.
The remaining questions are whether a trajectory can escape every finite interval
and whether a cycle can have its residue-one minimum beyond the small basin.
The residue-one approach was noted by @XSY-28 in the A399307 brief.
-/

namespace OMA.R_oeis_a399307_R1

open OMA.S_oeis_a399307 Function Filter

/-- From each residue-one start the return orbit visits a bounded interval
arbitrarily late. No common bound or bound on the time of a visit is required. -/
def H1 : Prop := ∀ n : ℕ, n % 5 = 1 →
  ∃ B : ℕ, ∀ K : ℕ, ∃ k ≥ K, ((step^[4])^[k]) n ≤ B

/-- A cyclic residue-one start above 46 cannot be the least point of its
return orbit. This concerns only periodic points, including the known cycle. -/
def H2 : Prop := ∀ n p : ℕ, n % 5 = 1 → 46 < n → 0 < p →
  ((step^[4])^[p]) n = n → ∃ k < p, ((step^[4])^[k]) n < n

/-- Small residue-one points reach one of two representatives within five
applications of the four-step return map. -/
def H3 : Prop := ∀ n : Fin 47, n.val % 5 = 1 → ∃ k : Fin 6,
  ((step^[4])^[k.val]) n.val = 1 ∨ ((step^[4])^[k.val]) n.val = 46

section

private theorem weight_rec (i : ℕ) :
    lucasWeight (i + 2) = lucasWeight (i + 1) + lucasWeight i := by
  cases i with
  | zero => decide
  | succ i =>
    change Nat.fib (i + 4) + Nat.fib (i + 2) =
      Nat.fib (i + 3) + Nat.fib (i + 1) + (Nat.fib (i + 2) + Nat.fib i)
    have ha := @Nat.fib_add_two (i + 2)
    change Nat.fib (i + 4) = Nat.fib (i + 2) + Nat.fib (i + 3) at ha
    have hb := @Nat.fib_add_two i
    omega

private theorem weight_mod (i : ℕ) : lucasWeight i % 5 = (2 * lucasWeight (i + 1)) % 5 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain _ | _ | i := i
    · decide
    · decide
    · have h₀ : Nat.ModEq 5 (lucasWeight i) (2 * lucasWeight (i + 1)) := ih i (by omega)
      have h₁ : Nat.ModEq 5 (lucasWeight (i + 1)) (2 * lucasWeight (i + 2)) := ih (i + 1) (by omega)
      change Nat.ModEq 5 (lucasWeight (i + 2)) (2 * lucasWeight ((i + 1) + 2))
      rw [weight_rec i, weight_rec (i + 1), mul_add]
      exact h₁.add h₀

private theorem descending_fold (bound fuel i previous current : ℕ) (ws : List (ℕ × ℕ))
    (hp : 0 < previous) (hle : previous ≤ current) (hi : current = lucasWeight i)
    (hip : current + previous = lucasWeight (i + 1)) (hf : bound < current + fuel) :
    let greed : (ℕ × List ℕ) → (ℕ × ℕ) → (ℕ × List ℕ) := fun (r, js) (j, w) =>
      if w ≤ r then (r - w, j :: js) else (r, js)
    (∀ r (js : List ℕ), r < current →
      let t := ws.foldl greed (r, js)
      t.1 < 3 ∧ (t.2.map lucasWeight).sum + t.1 = (js.map lucasWeight).sum + r) →
    let t := (descendingWeights bound fuel i previous current ws).foldl greed (bound, [])
    t.1 < 3 ∧ (t.2.map lucasWeight).sum + t.1 = bound := by
  dsimp only
  intro hws
  induction fuel generalizing i previous current ws with
  | zero =>
    simpa only [descendingWeights, List.map_nil, List.sum_nil, zero_add] using hws bound [] (by omega)
  | succ fuel ih =>
    rw [descendingWeights]
    split
    next h =>
      apply ih (i + 1) current (previous + current) ((i, current) :: ws)
      · omega
      · omega
      · omega
      · rw [weight_rec i]
        omega
      · omega
      · intro r js hr
        rw [List.foldl_cons]
        dsimp only
        split
        next hr' =>
          obtain ⟨small, eq⟩ := hws (r - current) (i :: js) (by omega)
          exact ⟨small, by simp only [List.map_cons, List.sum_cons] at eq; omega⟩
        next hr' => exact hws r js (by omega)
    next h => simpa only [List.map_nil, List.sum_nil, zero_add] using hws bound [] (by omega)

/-- The code's greedy list, including the remainder convention, represents its input. -/
theorem lucas_value (n : ℕ) : ((lucasIndices n).map lucasWeight).sum = n := by
  have t := descending_fold n n 2 1 3 [] (by decide) (by decide) (by decide)
    (by decide) (by omega) (by intro r js hr; exact ⟨hr, rfl⟩)
  generalize h : (descendingWeights n n 2 1 3 []).foldl
      (fun (r, js) (j, w) => if w ≤ r then (r - w, j :: js) else (r, js)) (n, []) = state at t
  rcases state with ⟨r, js⟩
  obtain ⟨small, eq⟩ := t
  simp only [Prod.fst, Prod.snd] at small eq
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  unfold lucasIndices
  dsimp only
  rw [h]
  rcases hr with rfl | rfl | rfl
  · exact eq
  · change 1 + (js.map lucasWeight).sum = n
    omega
  · change 2 + (js.map lucasWeight).sum = n
    omega

private theorem shift_sum_mod (js : List ℕ) (hz : 0 ∉ js) :
    ((js.map (fun i => lucasWeight (i - 1))).sum) % 5 =
      (2 * (js.map lucasWeight).sum) % 5 := by
  induction js with
  | nil => decide
  | cons i js ih =>
    have hi : 0 < i := by
      by_contra! h
      exact hz (by simp [show i = 0 by omega])
    have hw := weight_mod (i - 1)
    rw [show i - 1 + 1 = i by omega] at hw
    have ht := ih (fun h => hz (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons] at *
    omega

/-- Both branches of the exact transition induce the same map modulo five. -/
theorem step_mod (n : ℕ) : step n % 5 = (2 * n) % 5 := by
  unfold step
  dsimp only
  split
  · rename_i h
    rw [List.map_map]
    change ((lucasIndices n).map (fun i => lucasWeight (i - 1))).sum % 5 = (2 * n) % 5
    rw [shift_sum_mod _ h.1, lucas_value]
  · rfl

private theorem iterate_residue (n k : ℕ) :
    (step^[k]) n % 5 = (2^k * (n % 5)) % 5 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (step_mod _).trans ((show Nat.ModEq 5 _ _ from ih).mul_left 2)

private theorem return_mod (n : ℕ) : (step^[4]) n % 5 = n % 5 := by
  rw [iterate_residue]
  norm_num
  omega

private theorem iter_return_mod (n k : ℕ) : ((step^[4])^[k]) n % 5 = n % 5 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', return_mod, ih]

private theorem reach_one (n : ℕ) (hn : ¬ 5 ∣ n) : ∃ j : ℕ, (step^[j]) n % 5 = 1 := by
  have hpos : n % 5 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  by_cases h1 : n % 5 = 1
  · exact ⟨0, h1⟩
  by_cases h2 : n % 5 = 2
  · exact ⟨3, by rw [iterate_residue, h2]; decide⟩
  by_cases h3 : n % 5 = 3
  · exact ⟨1, by rw [iterate_residue, h3]; decide⟩
  · have h4 : n % 5 = 4 := by omega
    exact ⟨2, by rw [iterate_residue, h4]; decide⟩

private theorem periodic_from_visits {f : ℕ → ℕ} {n B : ℕ}
    (h : ∀ K : ℕ, ∃ k ≥ K, (f^[k]) n ≤ B) :
    ∃ i p : ℕ, 0 < p ∧ IsPeriodicPt f p ((f^[i]) n) := by
  classical
  have visits : ∃ᶠ k : ℕ in atTop, ∃ v ∈ Finset.range (B + 1), (f^[k]) n = v := by
    apply frequently_atTop.mpr
    intro K
    obtain ⟨k, hk, hb⟩ := h K
    exact ⟨k, hk, (f^[k]) n, Finset.mem_range.mpr (by omega), rfl⟩
  obtain ⟨v, _, many⟩ := (Finset.range (B + 1)).frequently_exists.mp visits
  obtain ⟨i, _, hi⟩ := frequently_atTop.mp many 0
  obtain ⟨j, hj, hjv⟩ := frequently_atTop.mp many (i + 1)
  refine ⟨i, j - i, by omega, ?_⟩
  change (f^[j - i]) ((f^[i]) n) = (f^[i]) n
  rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), hjv, hi]

private theorem basin_of_periodic (hcycle : H2) (hsmall : H3) {n p : ℕ}
    (hn : n % 5 = 1) (hp : 0 < p) (hper : IsPeriodicPt (step^[4]) p n) :
    ∃ k : ℕ, ((step^[4])^[k]) n = 1 ∨ ((step^[4])^[k]) n = 46 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 46
    · obtain ⟨k, hk⟩ := hsmall ⟨n, by omega⟩ hn
      exact ⟨k.val, hk⟩
    · obtain ⟨j, _, hj⟩ := hcycle n p hn (by omega) hp hper.eq
      have mod := (iter_return_mod n j).trans hn
      obtain ⟨k, hk⟩ := ih _ hj mod (hper.apply_iterate j)
      exact ⟨k + j, by simpa only [iterate_add_apply] using hk⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a399307.main := by
  intro hvisits hcycle hsmall n _ hn
  obtain ⟨j, hj⟩ := reach_one n hn
  let x := (step^[j]) n
  obtain ⟨B, hB⟩ := hvisits x hj
  obtain ⟨i, p, hp, cyclic⟩ := periodic_from_visits hB
  obtain ⟨k, hk⟩ := basin_of_periodic hcycle hsmall ((iter_return_mod x i).trans hj) hp cyclic
  have hx : ((step^[4])^[k+i]) x = 1 ∨ ((step^[4])^[k+i]) x = 46 := by
    simpa only [iterate_add_apply] using hk
  have eval : (step^[4*(k+i)+j]) n = ((step^[4])^[k+i]) x := by
    rw [iterate_add_apply, iterate_mul]
  refine ⟨4*(k+i)+j, ?_⟩
  rcases hx with h | h
  · right
    rw [eval, h]
    decide
  · left
    exact ⟨1, by decide, (eval.trans h).trans (show a 1 = 46 by decide).symm⟩

end OMA.R_oeis_a399307_R1
