import OMAStatements.S_mo_441780

/-!
# Proof of MathOverflow 441780: Explicit round counts in the overdog and underdog tournaments

Attribution:
* Problem posed on MathOverflow 441780; upstream Lean statement in `statements/mo-441780.lean`
  (Credit: `@strickvl`).
* Elementary self-contained proof identifying the supremum table `cell k r j` with the greedy
  parallel chip-firing odometer `od k r j`, proving stabilization at `cap k j = tri (k - j)` by
  round `cutoff k`, establishing exact telescoping cumulative formulas for `under M r w` and
  `overdog (M + 1) r w` over `ℤ`, and matching differences to `row (chips M r) r w`.
-/

namespace OMA.P_mo_441780

open OMA.S_mo_441780

/-- Greedy parallel chip-firing odometer `od k r j`. -/
private def od (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, 0 => k + od k r 1
  | r + 1, j + 1 => (od k r j + od k r (j + 2)) / 2

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := rfl

private lemma cap_zero_eq (k : ℕ) : k + cap k 1 = cap k 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [cap, Nat.sub_zero, Nat.add_sub_cancel, tri_succ]
    omega

private lemma cap_avg_eq (k j : ℕ) : (cap k j + cap k (j + 2)) / 2 = cap k (j + 1) := by
  by_cases h1 : j + 2 ≤ k
  · obtain ⟨m, hm⟩ : ∃ m, k = j + 2 + m := ⟨k - (j + 2), by omega⟩
    subst hm
    have hs1 : j + 2 + m - j = m + 2 := by omega
    have hs2 : j + 2 + m - (j + 2) = m := by omega
    have hs3 : j + 2 + m - (j + 1) = m + 1 := by omega
    simp only [cap, hs1, hs2, hs3, tri_succ]
    omega
  · by_cases h2 : j + 1 = k
    · subst h2
      have hs1 : j + 1 - j = 1 := by omega
      have hs2 : j + 1 - (j + 2) = 0 := by omega
      simp [cap, hs1, hs2, tri]
    · have hs1 : k - j = 0 := by omega
      have hs2 : k - (j + 2) = 0 := by omega
      have hs3 : k - (j + 1) = 0 := by omega
      simp [cap, hs1, hs2, hs3, tri]

private lemma od_le_cap (k : ℕ) : ∀ r j, od k r j ≤ cap k j
  | 0, _ => Nat.zero_le _
  | r + 1, 0 => by
    change k + od k r 1 ≤ cap k 0
    have h := od_le_cap k r 1
    have hc := cap_zero_eq k
    omega
  | r + 1, j + 1 => by
    change (od k r j + od k r (j + 2)) / 2 ≤ cap k (j + 1)
    have h1 := od_le_cap k r j
    have h2 := od_le_cap k r (j + 2)
    have hc := cap_avg_eq k j
    omega

private lemma od_eq_zero_of_ge {k r j : ℕ} (hj : k ≤ j) : od k r j = 0 := by
  have h := od_le_cap k r j
  have hc : cap k j = 0 := by
    have : k - j = 0 := by omega
    simp [cap, this, tri]
  omega

private lemma od_valid (k T : ℕ) : valid k T (od k) := by
  refine ⟨fun _ => rfl, fun r j _ => od_le_cap k r j, fun r _ => le_rfl, fun r _ j _ => ?_⟩
  change 2 * ((od k r j + od k r (j + 2)) / 2) ≤ od k r j + od k r (j + 2)
  omega

private lemma valid_le_od {k T : ℕ} {F : ℕ → ℕ → ℕ} (hF : valid k T F) :
    ∀ r, r ≤ T → ∀ j, F r j ≤ od k r j
  | 0, _, j => by rw [hF.1 j]; exact Nat.zero_le _
  | r + 1, hr, 0 => by
    have h1 := hF.2.2.1 r (by omega)
    have ih := valid_le_od hF r (by omega) 1
    change F (r + 1) 0 ≤ k + od k r 1
    omega
  | r + 1, hr, j + 1 => by
    by_cases hj : j < k
    · have h2 := hF.2.2.2 r (by omega) j hj
      have ih1 := valid_le_od hF r (by omega) j
      have ih2 := valid_le_od hF r (by omega) (j + 2)
      change F (r + 1) (j + 1) ≤ (od k r j + od k r (j + 2)) / 2
      omega
    · have hc : F (r + 1) (j + 1) ≤ cap k (j + 1) := hF.2.1 (r + 1) (j + 1) hr
      have h0 : cap k (j + 1) = 0 := by
        have : k - (j + 1) = 0 := by omega
        simp [cap, this, tri]
      omega

private lemma cell_eq_od_min (k r j : ℕ) : cell k r j = od k (min r (cutoff k)) j := by
  unfold cell
  set T := min r (cutoff k)
  apply IsGreatest.csSup_eq
  refine ⟨⟨od k, od_valid k T, rfl⟩, ?_⟩
  rintro a ⟨F, hF, rfl⟩
  exact valid_le_od hF T le_rfl j

private lemma od_mono (k : ℕ) : ∀ r j, od k r j ≤ od k (r + 1) j
  | 0, _ => Nat.zero_le _
  | r + 1, 0 => by
    change k + od k r 1 ≤ k + od k (r + 1) 1
    have h := od_mono k r 1
    omega
  | r + 1, j + 1 => by
    change (od k r j + od k r (j + 2)) / 2 ≤ (od k (r + 1) j + od k (r + 1) (j + 2)) / 2
    have h1 := od_mono k r j
    have h2 := od_mono k r (j + 2)
    omega

private lemma od_eq_cap_of_fixed (k r : ℕ) (hfix : ∀ j, od k (r + 1) j = od k r j) :
    ∀ j, od k r j = cap k j := by
  have hstep : ∀ j ≤ k, od k r (j + 1) + (k - j) ≤ od k r j := by
    intro j hj
    induction j with
    | zero =>
      have h0 := hfix 0
      change k + od k r 1 = od k r 0 at h0
      simp only [zero_add, Nat.sub_zero]
      omega
    | succ j ih =>
      have ih' := ih (by omega)
      have hj1 := hfix (j + 1)
      change (od k r j + od k r (j + 2)) / 2 = od k r (j + 1) at hj1
      change od k r (j + 2) + (k - (j + 1)) ≤ od k r (j + 1)
      omega
  have hge : ∀ m ≤ k, tri m ≤ od k r (k - m) := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have ih' := ih (by omega)
      have hs := hstep (k - (m + 1)) (by omega)
      have hidx : k - (m + 1) + 1 = k - m := by omega
      have hsub : k - (k - (m + 1)) = m + 1 := by omega
      rw [hidx, hsub] at hs
      rw [tri_succ]
      omega
  intro j
  by_cases hj : j ≤ k
  · have h1 := hge (k - j) (by omega)
    have hkj : k - (k - j) = j := by omega
    rw [hkj] at h1
    exact le_antisymm (od_le_cap k r j) h1
  · have h0 : od k r j = 0 := od_eq_zero_of_ge (by omega)
    have hc : cap k j = 0 := by
      have : k - j = 0 := by omega
      simp [cap, this, tri]
    rw [h0, hc]

private lemma sum_od_ge_min (k : ℕ) :
    ∀ r, min r (cutoff k) ≤ ∑ j ∈ Finset.range (k + 1), od k r j
  | 0 => by simp
  | r + 1 => by
    by_cases hfix : ∀ j, od k (r + 1) j = od k r j
    · have hcap := od_eq_cap_of_fixed k r hfix
      have hsum : ∑ j ∈ Finset.range (k + 1), od k (r + 1) j = cutoff k := by
        unfold cutoff
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfix j, hcap j]
      rw [hsum]
      exact Nat.min_le_right _ _
    · push Not at hfix
      obtain ⟨j₀, hj₀⟩ := hfix
      have hj₀_lt : j₀ < k + 1 := by
        by_contra hge
        have h1 : od k r j₀ = 0 := od_eq_zero_of_ge (by omega)
        have h2 : od k (r + 1) j₀ = 0 := od_eq_zero_of_ge (by omega)
        exact hj₀ (h2.trans h1.symm)
      have hlt : od k r j₀ < od k (r + 1) j₀ :=
        lt_of_le_of_ne (od_mono k r j₀) hj₀.symm
      have hsum_lt :
          ∑ j ∈ Finset.range (k + 1), od k r j < ∑ j ∈ Finset.range (k + 1), od k (r + 1) j :=
        Finset.sum_lt_sum (fun j _ => od_mono k r j) ⟨j₀, Finset.mem_range.mpr hj₀_lt, hlt⟩
      have ih := sum_od_ge_min k r
      omega

private lemma od_eq_cap_of_ge_cutoff (k r : ℕ) (hr : cutoff k ≤ r) (j : ℕ) :
    od k r j = cap k j := by
  by_cases hj : j < k + 1
  · have hge := sum_od_ge_min k r
    have hmin : min r (cutoff k) = cutoff k := Nat.min_eq_right hr
    rw [hmin] at hge
    have hle : ∑ i ∈ Finset.range (k + 1), od k r i ≤ cutoff k := by
      unfold cutoff
      exact Finset.sum_le_sum fun i _ => od_le_cap k r i
    have heq : ∑ i ∈ Finset.range (k + 1), od k r i = ∑ i ∈ Finset.range (k + 1), cap k i :=
      le_antisymm hle hge
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ => od_le_cap k r i)).mp heq j
      (Finset.mem_range.mpr hj)
  · have h1 : od k r j = 0 := od_eq_zero_of_ge (by omega)
    have h2 : cap k j = 0 := by
      have : k - j = 0 := by omega
      simp [cap, this, tri]
    rw [h1, h2]

private lemma cell_eq_od (k r j : ℕ) : cell k r j = od k r j := by
  rw [cell_eq_od_min]
  by_cases hr : r ≤ cutoff k
  · rw [Nat.min_eq_left hr]
  · rw [Nat.min_eq_right (by omega),
      od_eq_cap_of_ge_cutoff k (cutoff k) le_rfl j,
      od_eq_cap_of_ge_cutoff k r (by omega) j]

/-- `od (M / 2)` satisfies the chip-firing nonnegativity inequality, so `chips` has no `ℕ` underflow. -/
private lemma two_mul_od_le (M r : ℕ) (j : ℤ) :
    2 * od (M / 2) r j.natAbs ≤
      (if j = 0 then M else 0) + (od (M / 2) r (j - 1).natAbs + od (M / 2) r (j + 1).natAbs) := by
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, Int.natAbs_zero, zero_sub, Int.natAbs_neg, Int.natAbs_one, zero_add]
    have hm := od_mono (M / 2) r 0
    change od (M / 2) r 0 ≤ M / 2 + od (M / 2) r 1 at hm
    omega
  · simp only [hj, ↓reduceIte, zero_add]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j.natAbs = m + 1 := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hj)
    have hstep := od_mono (M / 2) r (m + 1)
    change od (M / 2) r (m + 1) ≤ (od (M / 2) r m + od (M / 2) r (m + 2)) / 2 at hstep
    have hpair : ((j - 1).natAbs = m ∧ (j + 1).natAbs = m + 2) ∨
        ((j - 1).natAbs = m + 2 ∧ (j + 1).natAbs = m) := by omega
    rw [hm]
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega

private lemma chips_int (M r : ℕ) (j : ℤ) :
    (chips M r j : ℤ) =
      (if j = 0 then (M : ℤ) else 0) +
        (od (M / 2) r (j - 1).natAbs : ℤ) + (od (M / 2) r (j + 1).natAbs : ℤ) -
        2 * (od (M / 2) r j.natAbs : ℤ) := by
  unfold chips
  simp only [cell_eq_od]
  have hle := two_mul_od_le M r j
  split_ifs at hle ⊢ <;> omega

/-- Key recurrence identity for `od` indexed by `ℤ` via `natAbs`. -/
private lemma od_succ_natAbs (k r : ℕ) (x : ℤ) (hx : x ≠ 0) :
    od k (r + 1) x.natAbs = (od k r (x - 1).natAbs + od k r (x + 1).natAbs) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x.natAbs = m + 1 := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  have hpair : ((x - 1).natAbs = m ∧ (x + 1).natAbs = m + 2) ∨
      ((x - 1).natAbs = m + 2 ∧ (x + 1).natAbs = m) := by omega
  rw [hm]
  change (od k r m + od k r (m + 2)) / 2 = _
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

private lemma under_zero (M : ℕ) (w : ℤ) : under M 0 w = if 0 ≤ w then 2 * M else 0 := rfl
private lemma under_succ (M r : ℕ) (w : ℤ) :
    under M (r + 1) w = under M r w / 2 + (under M r (w - 1) + 1) / 2 := rfl
private lemma overdog_zero (M : ℕ) (w : ℤ) : overdog M 0 w = if 0 ≤ w then 2 * M else 0 := rfl
private lemma overdog_succ (M r : ℕ) (w : ℤ) :
    overdog M (r + 1) w = (overdog M r w + 1) / 2 + overdog M r (w - 1) / 2 := rfl

private lemma under_mono_w (M : ℕ) : ∀ r (w : ℤ), under M r (w - 1) ≤ under M r w
  | 0, w => by simp only [under_zero]; split_ifs <;> omega
  | r + 1, w => by
    simp only [under_succ]
    have h1 := under_mono_w M r w
    have h2 := under_mono_w M r (w - 1)
    omega

private lemma under_eq_zero_of_neg (M : ℕ) : ∀ r (w : ℤ), w < 0 → under M r w = 0
  | 0, w, hw => by rw [under_zero, if_neg (by omega)]
  | r + 1, w, hw => by
    rw [under_succ, under_eq_zero_of_neg M r w hw, under_eq_zero_of_neg M r (w - 1) (by omega)]

private lemma under_eq_two_mul_of_ge (M : ℕ) : ∀ (r : ℕ) (w : ℤ), (r : ℤ) ≤ w → under M r w = 2 * M
  | 0, w, hw => by rw [under_zero, if_pos (by omega)]
  | r + 1, w, hw => by
    rw [under_succ, under_eq_two_mul_of_ge M r w (by omega),
      under_eq_two_mul_of_ge M r (w - 1) (by omega)]
    omega

/-- Exact closed-form cumulative formula for `under M r w` in terms of `od (M / 2)`. -/
private lemma under_eq_int (M : ℕ) :
    ∀ r (w : ℤ),
      (under M r w : ℤ) =
        (if 0 ≤ 2 * w - (r : ℤ) + 1 then (M : ℤ) else 0) +
        (if 0 ≤ 2 * w - (r : ℤ) then (M : ℤ) else 0) +
        (od (M / 2) r (2 * w - (r : ℤ) + 2).natAbs : ℤ) -
        (od (M / 2) r (2 * w - (r : ℤ)).natAbs : ℤ)
  | 0, w => by
    rw [under_zero]
    simp only [od, Nat.cast_zero, sub_zero]
    split_ifs <;> omega
  | r + 1, w => by
    have hdef : (under M (r + 1) w : ℤ) =
        (under M r w : ℤ) / 2 + ((under M r (w - 1) : ℤ) + 1) / 2 := by
      rw [under_succ]
      push_cast
      rfl
    rw [hdef, under_eq_int M r w, under_eq_int M r (w - 1)]
    set x : ℤ := 2 * w - ((r + 1 : ℕ) : ℤ)
    have hx1 : 2 * w - (r : ℤ) = x + 1 := by omega
    have hx2 : 2 * (w - 1) - (r : ℤ) = x - 1 := by omega
    rw [hx1, hx2]
    have h1a : x + 1 + 1 = x + 2 := by ring
    have h1b : x + 1 + 2 = x + 3 := by ring
    have h2a : x - 1 + 1 = x := by ring
    have h2b : x - 1 + 2 = x + 1 := by ring
    rw [h1a, h1b, h2a, h2b]
    by_cases hm2 : x = -2
    · rw [hm2]
      have h0 : od (M / 2) (r + 1) 0 = M / 2 + od (M / 2) r 1 := rfl
      have h2 := od_succ_natAbs (M / 2) r (-2) (by omega)
      norm_num at h2 ⊢
      omega
    · by_cases h0 : x = 0
      · rw [h0]
        have h0' : od (M / 2) (r + 1) 0 = M / 2 + od (M / 2) r 1 := rfl
        have h2 := od_succ_natAbs (M / 2) r 2 (by omega)
        norm_num at h2 ⊢
        omega
      · have hA := od_succ_natAbs (M / 2) r (x + 2) (by omega)
        have hB := od_succ_natAbs (M / 2) r x h0
        have ha1 : x + 2 - 1 = x + 1 := by ring
        have ha2 : x + 2 + 1 = x + 3 := by ring
        rw [ha1, ha2] at hA
        split_ifs <;> omega

/-- First main identity: `teams (under M r) w = row (chips M r) r w`. -/
private lemma teams_under_eq_row_chips (M r : ℕ) (w : ℤ) :
    teams (under M r) w = row (chips M r) r w := by
  zify [teams, under_mono_w M r w]
  rw [under_eq_int M r w, under_eq_int M r (w - 1)]
  unfold row
  push_cast
  set x : ℤ := 2 * w - (r : ℤ)
  rw [chips_int M r (x - 1), chips_int M r x, chips_int M r (x + 1)]
  have h1 : 2 * (w - 1) - (r : ℤ) = x - 2 := by omega
  have h2 : x - 2 + 1 = x - 1 := by ring
  have h3 : x - 2 + 2 = x := by ring
  have h4 : x - 1 - 1 = x - 2 := by ring
  have h5 : x - 1 + 1 = x := by ring
  have h6 : x + 1 - 1 = x := by ring
  have h7 : x + 1 + 1 = x + 2 := by ring
  rw [h1, h2, h3, h4, h5, h6, h7]
  split_ifs <;> omega

/-- Exact cumulative relation between `overdog (M + 1)` and `under M`. -/
private lemma overdog_eq_under (M : ℕ) :
    ∀ r (w : ℤ),
      overdog (M + 1) r w =
        under M r w + (if 0 ≤ w then 1 else 0) + (if (r : ℤ) ≤ w then 1 else 0)
  | 0, w => by
    rw [overdog_zero, under_zero]
    split_ifs <;> omega
  | r + 1, w => by
    rw [overdog_succ, under_succ, overdog_eq_under M r w, overdog_eq_under M r (w - 1)]
    by_cases hw0 : w < 0
    · have hu1 := under_eq_zero_of_neg M r w hw0
      have hu2 := under_eq_zero_of_neg M r (w - 1) (by omega)
      rw [hu1, hu2]
      split_ifs <;> omega
    · by_cases hwr : (r : ℤ) ≤ w
      · have hu1 := under_eq_two_mul_of_ge M r w hwr
        by_cases hwr1 : ((r + 1 : ℕ) : ℤ) ≤ w
        · have hu2 := under_eq_two_mul_of_ge M r (w - 1) (by omega)
          rw [hu1, hu2]
          split_ifs <;> omega
        · by_cases hwz : w = 0
          · subst hwz
            have hu2 := under_eq_zero_of_neg M r (0 - 1) (by omega)
            rw [hu1, hu2]
            split_ifs <;> omega
          · rw [hu1]
            split_ifs <;> omega
      · by_cases hwz : w = 0
        · subst hwz
          have hu2 := under_eq_zero_of_neg M r (0 - 1) (by omega)
          rw [hu2]
          split_ifs <;> omega
        · split_ifs <;> omega

/-- Second main identity: `teams (overdog (M + 1) r) w` in terms of `row (chips M r) r w`. -/
private lemma teams_overdog_eq (M r : ℕ) (w : ℤ) :
    teams (overdog (M + 1) r) w =
      row (chips M r) r w + (if w = 0 then 1 else 0) + (if w = (r : ℤ) then 1 else 0) := by
  rw [← teams_under_eq_row_chips M r w]
  unfold teams
  rw [overdog_eq_under M r w, overdog_eq_under M r (w - 1)]
  have hmono := under_mono_w M r w
  split_ifs <;> omega

/-- Stabilization of `chips M r` to `profile M` once `cutoff (M / 2) ≤ r`. -/
private lemma chips_eq_profile_of_ge_cutoff (M r : ℕ) (hr : cutoff (M / 2) ≤ r) (j : ℤ) :
    chips M r j = profile M j := by
  unfold chips profile
  simp only [cell_eq_od, od_eq_cap_of_ge_cutoff (M / 2) r hr]
  set k := M / 2
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, Int.natAbs_zero, zero_sub, Int.natAbs_neg, Int.natAbs_one, zero_add]
    have hc := cap_zero_eq k
    omega
  · simp only [hj, ↓reduceIte, zero_add]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j.natAbs = m + 1 := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hj)
    have hpair : ((j - 1).natAbs = m ∧ (j + 1).natAbs = m + 2) ∨
        ((j - 1).natAbs = m + 2 ∧ (j + 1).natAbs = m) := by omega
    rw [hm]
    have hsum : cap k (j - 1).natAbs + cap k (j + 1).natAbs = cap k m + cap k (m + 2) := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    rw [hsum]
    by_cases hmk : m + 1 ≤ k
    · rw [if_pos hmk]
      by_cases hm2 : m + 2 ≤ k
      · obtain ⟨d, hd⟩ : ∃ d, k = m + 2 + d := ⟨k - (m + 2), by omega⟩
        have hs1 : k - m = d + 2 := by omega
        have hs2 : k - (m + 2) = d := by omega
        have hs3 : k - (m + 1) = d + 1 := by omega
        simp only [cap, hs1, hs2, hs3, tri_succ]
        omega
      · have hkm : k = m + 1 := by omega
        have hs1 : k - m = 1 := by omega
        have hs2 : k - (m + 2) = 0 := by omega
        have hs3 : k - (m + 1) = 0 := by omega
        simp [cap, hs1, hs2, hs3, tri]
    · rw [if_neg hmk]
      have hs1 : k - m = 0 := by omega
      have hs2 : k - (m + 2) = 0 := by omega
      have hs3 : k - (m + 1) = 0 := by omega
      simp [cap, hs1, hs2, hs3, tri]

private lemma main_proof : ∀ (M r : ℕ) (w : ℤ),
    teams (under M r) w = row (chips M r) r w ∧
    teams (overdog (M + 1) r) w =
      row (chips M r) r w + (if w = 0 then 1 else 0) + (if w = (r : ℤ) then 1 else 0) ∧
    (cutoff (M / 2) ≤ r → teams (under M r) w = row (profile M) r w) := by
  intro M r w
  refine ⟨teams_under_eq_row_chips M r w, teams_overdog_eq M r w, fun hr => ?_⟩
  rw [teams_under_eq_row_chips M r w]
  unfold row
  simp only [chips_eq_profile_of_ge_cutoff M r hr]

end OMA.P_mo_441780

theorem OMA.solution : type_of% @OMA.S_mo_441780.main :=
  OMA.P_mo_441780.main_proof
