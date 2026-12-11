import OMAStatements.S_oeis_a397740

/-!
The city height search always finds the least fixed point of the visibility
count, and lowering a chosen roof by one floor does not remove any views.
The conjecture follows from bounding the density of edges at each fixed
backward distance cutoff and showing the density beyond the cutoff vanishes.
-/

namespace OMA.R_oeis_a397740_R1

open OMA.S_oeis_a397740 Filter

/-- Earlier building indices visible from a trial height at the end of a skyline. -/
private def visibleFrom (buildings : List ℕ) (h : ℕ) : Finset ℕ :=
  (Finset.range buildings.length).filter fun i =>
    ∀ k ∈ Finset.Ioo i buildings.length,
      (buildings.length - i) * buildings[k]! ≤
        (buildings.length - k) * buildings[i]! + (k - i) * h

private theorem visibleFrom_mono (buildings : List ℕ) : Monotone (visibleFrom buildings) := by
  intro x y hxy i hi
  rw [visibleFrom, Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, fun k hk => ?_⟩
  exact (hi.2 k hk).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hxy) _)

private theorem visibleCount_mono (buildings : List ℕ) : Monotone (visibleCount buildings) := by
  intro x y hxy
  exact Finset.card_le_card (visibleFrom_mono buildings hxy)

private theorem visibleCount_le_length (buildings : List ℕ) (h : ℕ) :
    visibleCount buildings h ≤ buildings.length := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- The bounded list search always finds the first height at which the count
can be at most the trial height, and the count equals that height there. -/
theorem nextHeight_spec (buildings : List ℕ) :
    visibleCount buildings (nextHeight buildings) = nextHeight buildings ∧
      ∀ h < nextHeight buildings, h < visibleCount buildings h := by
  have hex : ∃ h, visibleCount buildings h ≤ h :=
    ⟨buildings.length, visibleCount_le_length buildings _⟩
  let h := Nat.find hex
  have hle : visibleCount buildings h ≤ h := Nat.find_spec hex
  have hmin (j : ℕ) (hj : j < h) : j < visibleCount buildings j :=
    lt_of_not_ge (Nat.find_min hex hj)
  have hfix : visibleCount buildings h = h := by
    by_cases hzero : h = 0
    · omega
    · have hpred := hmin (h - 1) (by omega)
      have hmono := visibleCount_mono buildings (show h - 1 ≤ h by omega)
      omega
  have hlen : h ≤ buildings.length := by
    simpa only [hfix] using visibleCount_le_length buildings h
  have hfind : (List.range (buildings.length + 1)).find?
      (fun j => decide (visibleCount buildings j = j)) = some h := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨by simpa using hfix, h, by simpa using Nat.lt_succ_of_le hlen, by simp, ?_⟩
    intro j hj
    simpa using (hmin j hj).ne'
  have hnext : nextHeight buildings = h := by simp [nextHeight, hfind]
  rw [hnext]
  exact ⟨hfix, hmin⟩

private theorem visibleCount_lowered (buildings : List ℕ) :
    visibleCount buildings (nextHeight buildings - 1) = nextHeight buildings := by
  obtain ⟨hfix, hmin⟩ := nextHeight_spec buildings
  by_cases hzero : nextHeight buildings = 0
  · simpa only [hzero, Nat.zero_sub] using hfix
  · have hpred := hmin (nextHeight buildings - 1) (by omega)
    have hmono := visibleCount_mono buildings (show nextHeight buildings - 1 ≤ nextHeight buildings by omega)
    omega

/-- Every visible edge also clears every intervening roof with the later
endpoint lowered by one floor. -/
theorem visibleFrom_lowered (buildings : List ℕ) :
    visibleFrom buildings (nextHeight buildings - 1) = visibleFrom buildings (nextHeight buildings) := by
  apply Finset.eq_of_subset_of_card_le (visibleFrom_mono buildings (Nat.sub_le _ _))
  change visibleCount buildings (nextHeight buildings) ≤
    visibleCount buildings (nextHeight buildings - 1)
  rw [(nextHeight_spec buildings).1, visibleCount_lowered]

private theorem cityPrefix_length (n : ℕ) : (cityPrefix n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cityPrefix, ih]

private def viewsAt (j : ℕ) : Finset ℕ :=
  visibleFrom (cityPrefix j) (nextHeight (cityPrefix j) - 1)

/-- Count backward visibility edges of length at most `d` in the prefix. -/
private def nearCount (d n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, ((viewsAt j).filter fun i => j - i ≤ d).card

/-- Count backward visibility edges longer than `d` in the prefix. -/
private def farCount (d n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, ((viewsAt j).filter fun i => ¬ j - i ≤ d).card

/-- The sum of heights is the edge count, with each edge assigned to its later building. -/
theorem sum_views (n : ℕ) : a n = ∑ j ∈ Finset.range n, (viewsAt j).card := by
  induction n with
  | zero => simp [a, cityPrefix]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hcard : (viewsAt n).card = nextHeight (cityPrefix n) :=
        visibleCount_lowered (cityPrefix n)
      simp [a, cityPrefix, hcard]

/-- The edge census splits exactly into short and long edges at any cutoff. -/
theorem near_add_far (d n : ℕ) : nearCount d n + farCount d n = a n := by
  rw [nearCount, farCount, ← Finset.sum_add_distrib, sum_views]
  exact Finset.sum_congr rfl (fun j _ => Finset.card_filter_add_card_filter_not (fun i => j - i ≤ d))

/-- In a window of length `d`, each building has at most `d` possible predecessors. -/
theorem nearCount_le (d n : ℕ) : nearCount d n ≤ n * d := by
  unfold nearCount
  calc
    _ ≤ ∑ _j ∈ Finset.range n, d := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hsub : (viewsAt j).filter (fun i => j - i ≤ d) ⊆ Finset.Ico (j - d) j := by
        intro i hi
        obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
        have hij : i < j := by
          unfold viewsAt visibleFrom at hi
          exact cityPrefix_length j ▸ Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact Finset.mem_Ico.mpr ⟨by omega, hij⟩
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    _ = n * d := by simp [Nat.mul_comm]

/-- For each fixed backward window, its edge density is eventually at most
`3 + ε` for every positive `ε`. Windows through length three already satisfy
this bound by `nearCount_le`. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 < d → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (nearCount d n : ℝ) ≤ (3 + ε) * (n : ℝ)

/-- By taking a large enough fixed cutoff, the density of edges beyond that
cutoff can be made arbitrarily small, uniformly over sufficiently long prefixes. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 3 < d ∧
    ∀ᶠ n : ℕ in atTop, (farCount d n : ℝ) ≤ ε * (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397740.main := by
  intro hnear hfar
  change limsup (fun n : ℕ => (((a n : ℝ) / (n : ℝ)) : EReal)) atTop ≤ (3 : EReal)
  by_contra! hlt
  obtain ⟨b, hb₁, hb₂⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  change (((3 : ℝ) : EReal) < (b : EReal)) at hb₁
  have hb : 3 < b := EReal.coe_lt_coe_iff.mp hb₁
  let ε : ℝ := (b - 3) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨d, hd, hlong⟩ := hfar ε hε
  have hshort := hnear d hd ε hε
  have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hbound : ∀ᶠ n : ℕ in atTop, (((a n : ℝ) / (n : ℝ)) : EReal) ≤ (b : EReal) := by
    filter_upwards [hshort, hlong, hpos] with n hs hl hn
    apply EReal.coe_le_coe_iff.mpr
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ hn').mpr
    have hsum : (a n : ℝ) = (nearCount d n : ℝ) + (farCount d n : ℝ) := by
      exact_mod_cast (near_add_far d n).symm
    calc
      (a n : ℝ) = (nearCount d n : ℝ) + (farCount d n : ℝ) := hsum
      _ ≤ (3 + ε) * (n : ℝ) + ε * (n : ℝ) := add_le_add hs hl
      _ = b * (n : ℝ) := by dsimp [ε]; ring
  exact hb₂.not_ge (limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := (⊥ : EReal))
    (fun _ => bot_le)) hbound)

end OMA.R_oeis_a397740_R1
