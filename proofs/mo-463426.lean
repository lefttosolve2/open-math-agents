import OMAStatements.S_mo_463426
import Mathlib

/-! MO-463426. Finite open TASEP at a tagged entrance. Credit: @SimonkingCat. -/

-- Source module OMAReductions.R_mo_463426_R1
section
/-!
Reduction of MO-463426. Credit: @SimonkingCat.

The two comparison lemmas isolate the issue raised in the original post,
namely transferring information on late particles to every tagged entrant.
H1 compares different rates using the same exponential tape. H2 compares
successive tags in the initially empty chain. H3 concerns only unit rate and
arbitrarily late tags, the regime accessible from the inlet-Palm equilibrium
of each fixed finite chain. Its distance cutoff is uniform in the chain size.
-/

open OMA.S_mo_463426 MeasureTheory
namespace TasepBundledReduction

def H1 : Prop :=
  ∀ (N K j : ℕ) (α β : ℝ), 0 < α → α ≤ β →
    ∀ ω : Tape N K, transit α j ω ≤ transit β j ω

def H2 : Prop :=
  ∀ (N K j : ℕ) (x : ℝ),
    tapeLaw N K {ω | x < transit 1 j ω} ≤ tapeLaw N (K+1) {ω | x < transit 1 j ω}

def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
    ∀ (N j : ℕ), J ≤ j → j ≤ N → ∀ M : ℕ, ∃ L : ℕ, M ≤ L ∧
      tapeLaw N L {ω | C * (j : ℝ) < transit 1 j ω} ≤ ENNReal.ofReal ε

theorem assemble : H1 → H2 → H3 → type_of% @OMA.S_mo_463426.main := by
  rintro rates tags ⟨C, hC, hl⟩ α hα hα1
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨J, hJ⟩ := hl ε hε
  refine ⟨J, fun N K j _ hj hN => ?_⟩
  obtain ⟨L, hKL, hL⟩ := hJ N j hj hN K
  have monot : Monotone (fun n : ℕ => tapeLaw N n {ω | C * (j : ℝ) < transit 1 j ω}) :=
    monotone_nat_of_le_succ (fun n => tags N n j (C * (j : ℝ)))
  exact (measure_mono fun ω hω => lt_of_lt_of_le hω (rates N K j α 1 hα hα1 ω)).trans
    ((monot hKL).trans hL)

end TasepBundledReduction
end

-- Source module Clocks
section
/-! Pathwise cutting of the service clocks of the original open-TASEP recursion. -/

namespace OMA.TASEPClocks

open OMA.S_mo_463426

abbrev Service := ℕ → ℕ → ℝ

/-- The physical time when the jump of particle `k+1` across bond `j` is enabled. -/
noncomputable def ready (N : ℕ) (w : Service) (k : ℕ) : ℕ → ℝ
  | 0 => departure N w k 1
  | j + 1 => if j + 1 < N then
      max (departure N w (k+1) j) (departure N w k (j+2))
    else departure N w (k+1) j

theorem departure_eq_ready_add (N : ℕ) (w : Service) (k j : ℕ) :
    departure N w (k+1) j = ready N w k j + w k j := by
  cases j <;> rfl

/-- A completed event is placed at zero in the restarted time coordinates. -/
noncomputable def after (T x : ℝ) : ℝ := max 0 (x - T)

/-- Work left at the cut, after the service clock has run for as long as it was active. -/
noncomputable def remaining (T B W : ℝ) : ℝ := W - min W (max 0 (T - B))

theorem remaining_finished {T B W : ℝ} (h : B + W ≤ T) :
    remaining T B W = 0 := by
  simp only [remaining, min_def, max_def]
  split_ifs <;> linarith

theorem remaining_active {T B W : ℝ} (hs : B ≤ T) (hf : T ≤ B + W) :
    remaining T B W = B + W - T := by
  simp only [remaining, min_def, max_def]
  split_ifs <;> linarith

theorem remaining_unstarted {T B W : ℝ} (h : T ≤ B) (hw : 0 ≤ W) :
    remaining T B W = W := by
  simp [remaining, max_eq_left (sub_nonpos.mpr h), min_eq_right hw]

theorem remaining_nonneg (T B W : ℝ) : 0 ≤ remaining T B W :=
  sub_nonneg.mpr (min_le_left _ _)

theorem after_add_remaining (T B W : ℝ) (hw : 0 ≤ W) :
    after T B + remaining T B W = after T (B + W) := by
  simp only [after, remaining, min_def, max_def]
  split_ifs <;> linarith

theorem after_max (T a b : ℝ) : after T (max a b) = max (after T a) (after T b) := by
  have hm : Monotone (after T) := fun _ _ hab =>
    max_le_max_left 0 (sub_le_sub_right hab T)
  exact hm.map_max

noncomputable def residualService (N : ℕ) (w : Service) (T : ℝ) : Service :=
  fun k j => remaining T (ready N w k j) (w k j)

/-- At any cut, running the very same departure recursion with the remaining
services gives every future departure in time coordinates based at that cut. -/
theorem departure_at_cut (N : ℕ) (w : Service) (hw : ∀ k j, 0 ≤ w k j)
    (T : ℝ) (hT : 0 ≤ T) (k j : ℕ) :
    departure N (residualService N w T) k j = after T (departure N w k j) := by
  induction k generalizing j with
  | zero => simp [departure, after, max_eq_left (neg_nonpos.mpr hT)]
  | succ k ih =>
    have cell (b : ℕ) (hb : ready N (residualService N w T) k b = after T (ready N w k b)) :
        departure N (residualService N w T) (k+1) b = after T (departure N w (k+1) b) := by
      rw [departure_eq_ready_add, hb, departure_eq_ready_add]
      exact after_add_remaining T _ _ (hw k b)
    induction j with
    | zero => exact cell 0 (ih 1)
    | succ j hj =>
      apply cell
      by_cases h : j + 1 < N
      · simp only [ready, h, if_true, hj, ih, after_max]
      · simp only [ready, h, if_false, hj]

theorem departure_mono_bond (N : ℕ) (w : Service) (hw : ∀ k j, 0 ≤ w k j)
    (k : ℕ) : Monotone (departure N w k) := by
  apply monotone_nat_of_le_succ
  intro j
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [departure_eq_ready_add N w k (j+1)]
    have hh : departure N w (k+1) j ≤ ready N w k (j+1) := by
      by_cases h : j+1 < N
      · simp [ready, h]
      · simp [ready, h]
    exact hh.trans (le_add_of_nonneg_right (hw _ _))

theorem departure_nonneg (N : ℕ) (w : Service) (hw : ∀ k j, 0 ≤ w k j)
    (k j : ℕ) : 0 ≤ departure N w k j := by
  induction k generalizing j with
  | zero => exact le_rfl
  | succ k ih =>
    have hz : 0 ≤ departure N w (k+1) 0 := by
      rw [departure_eq_ready_add]
      exact add_nonneg (ih 1) (hw k 0)
    exact hz.trans (departure_mono_bond N w hw (k+1) (Nat.zero_le j))

theorem waitAt_nonneg {N K : ℕ} (α : ℝ) (hα : 0 < α) (ω : Tape N K) (k j : ℕ) :
    0 ≤ waitAt α ω k j := by
  unfold waitAt
  split_ifs <;> positivity

/-- The exact tagged transit of the root statement, read off the restarted table. -/
theorem transit_eq_restarted {N K : ℕ} (α : ℝ) (hα : 0 < α) (ω : Tape N K) (j : ℕ) :
    transit α j ω =
      departure N (residualService N (waitAt α ω) (departure N (waitAt α ω) K 0)) K j := by
  have hw := waitAt_nonneg α hα ω
  rw [departure_at_cut N _ hw _ (departure_nonneg N _ hw K 0)]
  exact (max_eq_right (sub_nonneg.mpr (departure_mono_bond N _ hw K (Nat.zero_le j)))).symm

/-- The older particle has crossed the next bond before the younger particle crosses this bond. -/
theorem no_overtaking (N : ℕ) (w : Service) (hw : ∀ k j, 0 ≤ w k j)
    (k i : ℕ) (hi : i < N) :
    departure N w k (i+1) ≤ departure N w (k+1) i := by
  rw [departure_eq_ready_add]
  apply le_trans _ (le_add_of_nonneg_right (hw k i))
  cases i with
  | zero => exact le_rfl
  | succ i => simp [ready, hi]

theorem labels_mono (N : ℕ) (w : Service) (hw : ∀ k j, 0 ≤ w k j)
    (i : ℕ) (hi : i < N) : Monotone (fun k => departure N w k i) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (departure_mono_bond N w hw k (Nat.le_succ i)).trans (no_overtaking N w hw k i hi)

/-- `i` is a zero-based site: site `i+1` has been entered, but has not yet been left. -/
def atSite (N : ℕ) (w : Service) (T : ℝ) (k i : ℕ) : Prop :=
  i < N ∧ departure N w k i ≤ T ∧ T < departure N w k (i+1)

private theorem bundled_Clocks_crossed {f : ℕ → ℝ} {T : ℝ} (he : f 0 ≤ T) (n : ℕ) (hx : T < f n) :
    ∃ i, i < n ∧ f i ≤ T ∧ T < f (i+1) := by
  induction n with
  | zero => exact False.elim (not_lt_of_ge he hx)
  | succ n ih =>
    by_cases h : T < f n
    · obtain ⟨i, hi, hin, hout⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hin, hout⟩
    · exact ⟨n, Nat.lt_succ_self n, le_of_not_gt h, hx⟩

theorem atSite_unique (N : ℕ) (w : Service) (hw : ∀ k j, 0 ≤ w k j)
    (T : ℝ) (k i j : ℕ) (hi : atSite N w T k i) (hj : atSite N w T k j) : i = j := by
  have hm := departure_mono_bond N w hw k
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge (le_trans (hm h) hj.2.1)) hi.2.2)
  · exact h
  · exact False.elim ((not_lt_of_ge (le_trans (hm h) hi.2.1)) hj.2.2)

theorem admitted_and_unexited_iff (N : ℕ) (w : Service)
    (hw : ∀ k j, 0 ≤ w k j) (T : ℝ) (k : ℕ) :
    (departure N w k 0 ≤ T ∧ T < departure N w k N) ↔ ∃! i, atSite N w T k i := by
  have hm := departure_mono_bond N w hw k
  constructor
  · rintro ⟨hen, hout⟩
    obtain ⟨i, hid⟩ := bundled_Clocks_crossed hen N hout
    exact ⟨i, hid, fun j hj => atSite_unique N w hw T k j i hj hid⟩
  · rintro ⟨i, hi, _⟩
    exact ⟨(hm (Nat.zero_le i)).trans hi.2.1, hi.2.2.trans_le (hm hi.1)⟩

theorem atSite_injective (N : ℕ) (w : Service) (hw : ∀ k j, 0 ≤ w k j)
    (T : ℝ) (i a b : ℕ) (ha : atSite N w T a i) (hb : atSite N w T b i) : a = b := by
  have excl (k l : ℕ) (hkl : k < l) :
      departure N w k (i+1) ≤ departure N w l i :=
    (no_overtaking N w hw k i ha.1).trans (labels_mono N w hw i ha.1 hkl)
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((not_lt_of_ge ((excl a b h).trans hb.2.1)) ha.2.2)
  · exact h
  · exact False.elim ((not_lt_of_ge ((excl b a h).trans ha.2.1)) hb.2.2)

/-- All previously admitted particles have vacated the inlet at the tagged arrival. -/
theorem older_vacated_inlet (N : ℕ) (hN : 0 < N) (w : Service) (hw : ∀ k j, 0 ≤ w k j)
    {k K : ℕ} (hk : k < K) : departure N w k 1 ≤ departure N w K 0 :=
  (no_overtaking N w hw k 0 hN).trans (labels_mono N w hw 0 hN hk)

/-- An older particle is still physically ahead iff it occupies a unique site strictly
downstream of the inlet at the tagged entry. The outlet is an open right endpoint. -/
theorem older_present_iff (N : ℕ) (hN : 0 < N) (w : Service) (hw : ∀ k j, 0 ≤ w k j)
    {k K : ℕ} (hk : k < K) :
    departure N w K 0 < departure N w k N ↔
      ∃! i, 0 < i ∧ atSite N w (departure N w K 0) k i := by
  have hv := older_vacated_inlet N hN w hw hk
  have hen : departure N w k 0 ≤ departure N w K 0 :=
    (departure_mono_bond N w hw k (by omega : 0 ≤ 1)).trans hv
  constructor
  · intro hout
    obtain ⟨i, hi, hu⟩ := (admitted_and_unexited_iff N w hw _ k).mp ⟨hen, hout⟩
    have hpos : 0 < i := by
      by_contra! h
      have hz : i = 0 := by omega
      subst i
      exact (not_lt_of_ge hv) hi.2.2
    exact ⟨i, ⟨hpos,hi⟩, fun j hj => hu j hj.2⟩
  · rintro ⟨i, ⟨_, hi⟩, _⟩
    exact hi.2.2.trans_le (departure_mono_bond N w hw k hi.1)

/-- The finite set of old particle labels whose exits are strictly after the tagged entry. -/
noncomputable def aheadLabels (N : ℕ) (w : Service) (K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range K).filter fun k => 0 < k ∧ departure N w K 0 < departure N w k N

/-- Actually occupied downstream sites, indexed by the bond used to enter them. -/
noncomputable def aheadSites (N : ℕ) (w : Service) (K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun i => 0 < i ∧
    ∃ k, 0 < k ∧ k < K ∧ atSite N w (departure N w K 0) k i

theorem card_ahead (N : ℕ) (hN : 0 < N) (w : Service) (hw : ∀ k j, 0 ≤ w k j) (K : ℕ) :
    (aheadLabels N w K).card = (aheadSites N w K).card := by
  classical
  have memLab {k} : k ∈ aheadLabels N w K ↔
      k < K ∧ 0 < k ∧ departure N w K 0 < departure N w k N := by
    simp [aheadLabels]
  have memSite {i} : i ∈ aheadSites N w K ↔
      i < N ∧ 0 < i ∧ ∃ k, 0 < k ∧ k < K ∧ atSite N w (departure N w K 0) k i := by
    simp [aheadSites]
  have occ (k) (hk : k ∈ aheadLabels N w K) :
      ∃! i, 0 < i ∧ atSite N w (departure N w K 0) k i :=
    (older_present_iff N hN w hw (memLab.mp hk).1).mp (memLab.mp hk).2.2
  let pos (k) (hk : k ∈ aheadLabels N w K) : ℕ := Classical.choose (occ k hk).exists
  have spec (k) (hk : k ∈ aheadLabels N w K) :
      0 < pos k hk ∧ atSite N w (departure N w K 0) k (pos k hk) :=
    Classical.choose_spec (occ k hk).exists
  refine Finset.card_bij pos ?_ ?_ ?_
  · intro k hk
    exact memSite.mpr ⟨(spec k hk).2.1, (spec k hk).1, k, (memLab.mp hk).2.1,
      (memLab.mp hk).1, (spec k hk).2⟩
  · intro a ha b hb he
    exact atSite_injective N w hw _ _ a b (he ▸ (spec a ha).2) (spec b hb).2
  · intro i hi
    obtain ⟨_, _, k, hpos, hK, hloc⟩ := memSite.mp hi
    have hlt := hloc.2.2.trans_le (departure_mono_bond N w hw k hloc.1)
    have hk : k ∈ aheadLabels N w K := memLab.mpr ⟨hK,hpos,hlt⟩
    exact ⟨k, hk, atSite_unique N w hw _ k _ _ (spec k hk).2 hloc⟩

/-- The target departure depends only on a triangular set of service keys. The result
is deterministic, with no positivity hypotheses on the services. -/
theorem departure_congr_cone (N M : ℕ) (w v : Service)
    (h : ∀ i b, i+b < M → w i b = v i b) (k j : ℕ) (hs : k+j ≤ M) :
    departure N w k j = departure N v k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    induction j with
    | zero =>
      rw [departure_eq_ready_add, departure_eq_ready_add]
      simp only [ready]
      rw [ih 1 (by omega), h k 0 (by omega)]
    | succ j hj =>
      rw [departure_eq_ready_add, departure_eq_ready_add, h k (j+1) (by omega)]
      congr 1
      by_cases hb : j + 1 < N
      · simp only [ready, hb, if_true, hj (by omega), ih (j+2) (by omega)]
      · simp only [ready, hb, if_false, hj (by omega)]

/-- Freezing all the untouched clocks outside this past does not change the
*actual* arrival time of particle K. -/
theorem entry_congr_cone (N K : ℕ) (w v : Service)
    (h : ∀ i b, i+b < K → w i b = v i b) :
    departure N w K 0 = departure N v K 0 :=
  departure_congr_cone N K w v h K 0 (by omega)

end OMA.TASEPClocks
end

-- Source module Strata
section
/-! Finite completed-event strata for the actual open-TASEP service-clock recursion. -/

namespace OMA.TASEPClocks

open OMA.S_mo_463426

abbrev Mask := ℕ → ℕ → Prop

/-- `known C row b` refers to physical row numbers. Row zero is the initial empty row. -/
def known (C : Mask) : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, b => C k b

/-- All prerequisites of service key (k,b) are in the proposed completed set. -/
def enabled (N : ℕ) (C : Mask) (k : ℕ) : ℕ → Prop
  | 0 => known C k 1
  | j+1 => known C (k+1) j ∧ (j+1 < N → known C k (j+2))

def isIdeal (N : ℕ) (C : Mask) : Prop := ∀ k b, C k b → enabled N C k b

/-- A finite completed-set stratum with a fixed cut T, using the root's actual departures. -/
def exactLayer (N K : ℕ) (C : Mask) (w : Service) (T : ℝ) : Prop :=
  ∀ k, k < K → ∀ b, b ≤ N → (C k b ↔ departure N w (k+1) b ≤ T)

/-- A service datum at a completed key can only use the data of its completed predecessors. -/
theorem departure_congr_known (N : ℕ) (C : Mask) (hc : isIdeal N C) (w v : Service)
    (hwv : ∀ k b, C k b → w k b = v k b) (k b : ℕ) (hb : known C k b) :
    departure N w k b = departure N v k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    induction b with
    | zero =>
      have hp : known C k 1 := hc k 0 hb
      rw [departure_eq_ready_add, departure_eq_ready_add, hwv k 0 hb]
      exact congrArg (fun x => x + v k 0) (ih 1 hp)
    | succ j hj =>
      have hp := hc k (j+1) hb
      rw [departure_eq_ready_add, departure_eq_ready_add, hwv k (j+1) hb]
      congr 1
      by_cases hl : j+1 < N
      · simp only [ready, hl, if_true, hj hp.1, ih (j+2) (hp.2 hl)]
      · simp only [ready, hl, if_false, hj hp.1]

theorem ready_congr_enabled (N : ℕ) (C : Mask) (hc : isIdeal N C) (w v : Service)
    (hwv : ∀ k b, C k b → w k b = v k b) (k b : ℕ) (he : enabled N C k b) :
    ready N w k b = ready N v k b := by
  have hh := departure_congr_known N C hc w v hwv
  cases b with
  | zero => exact hh k 1 he
  | succ j =>
    by_cases hl : j+1 < N
    · simp only [ready, hl, if_true, hh (k+1) j he.1, hh k (j+2) (he.2 hl)]
    · simp only [ready, hl, if_false, hh (k+1) j he.1]

/-- Each uncompleted key's age, computed from any extension `v` of completed data. -/
noncomputable def observedAge (N : ℕ) (C : Mask) (v : Service) (T : ℝ) (k b : ℕ) : ℝ := by
  classical
  exact if enabled N C k b then max 0 (T - ready N v k b) else 0

theorem observedAge_nonneg (N : ℕ) (C : Mask) (v : Service) (T : ℝ) (k b : ℕ) :
    0 ≤ observedAge N C v T k b := by
  classical
  unfold observedAge
  split <;> simp

private theorem bundled_Strata_known_iff_of_layer {N K : ℕ} {C : Mask} {w : Service} {T : ℝ}
    (hT : 0 ≤ T) (hL : exactLayer N K C w T) {k b : ℕ} (hk : k ≤ K) (hb : b ≤ N) :
    known C k b ↔ departure N w k b ≤ T := by
  cases k with
  | zero => exact iff_of_true trivial hT
  | succ k => exact hL k (by omega) b hb

theorem enabled_iff_ready_of_layer {N K : ℕ} (hN : 0 < N) {C : Mask} {w : Service} {T : ℝ}
    (hT : 0 ≤ T) (hL : exactLayer N K C w T) {k b : ℕ} (hk : k < K) (hb : b ≤ N) :
    enabled N C k b ↔ ready N w k b ≤ T := by
  cases b with
  | zero => exact bundled_Strata_known_iff_of_layer hT hL hk.le hN
  | succ j =>
    have hl := bundled_Strata_known_iff_of_layer hT hL (Nat.succ_le_of_lt hk) (by omega : j ≤ N)
    by_cases h : j+1 < N
    · have hu := bundled_Strata_known_iff_of_layer hT hL hk.le (by omega : j+2 ≤ N)
      simp only [enabled, ready, h, if_true, true_imp_iff, hl, hu, max_le_iff]
    · simp only [enabled, ready, h, if_false, false_implies, and_true, hl]

/-- Exactly which assignments of unobserved positive services give the proposed completed
set C: every completed time passes its test on C's data alone, and every remaining
coordinate independently exceeds an age determined by that same data. -/
theorem completion_fiber (N K : ℕ) (hN : 0 < N) (C : Mask) (hc : isIdeal N C)
    (w v : Service) (hwv : ∀ k b, C k b → w k b = v k b)
    (hw : ∀ k, k < K → ∀ b, b ≤ N → 0 < w k b) (T : ℝ) (hT : 0 ≤ T) :
    exactLayer N K C w T ↔
      (∀ k, k < K → ∀ b, b ≤ N → C k b → departure N v (k+1) b ≤ T) ∧
      (∀ k, k < K → ∀ b, b ≤ N → ¬ C k b → observedAge N C v T k b < w k b) := by
  classical
  have kd := departure_congr_known N C hc w v hwv
  have kr := ready_congr_enabled N C hc w v hwv
  constructor
  · intro hL
    constructor
    · intro k hk b hb hC
      rw [← kd (k+1) b hC]
      exact (hL k hk b hb).mp hC
    · intro k hk b hb hC
      by_cases he : enabled N C k b
      · have hlt : T < departure N w (k+1) b := lt_of_not_ge fun h => hC ((hL k hk b hb).mpr h)
        rw [departure_eq_ready_add, kr k b he] at hlt
        simp only [observedAge, he, if_true, max_lt_iff]
        exact ⟨hw k hk b hb, by linarith⟩
      · simpa only [observedAge, he, if_false] using hw k hk b hb
  · rintro ⟨hcompleted, hsurv⟩
    have cell (k : ℕ) (hk : k < K) (b : ℕ) (hb : b ≤ N)
        (he : enabled N C k b ↔ ready N w k b ≤ T) :
        known C (k+1) b ↔ departure N w (k+1) b ≤ T := by
      constructor
      · intro hC
        rw [kd (k+1) b hC]
        exact hcompleted k hk b hb hC
      · intro htime
        by_contra hC
        have hready : ready N w k b ≤ T := by
          rw [departure_eq_ready_add] at htime
          linarith [hw k hk b hb]
        have hena := he.mpr hready
        have hl := hsurv k hk b hb hC
        simp only [observedAge, hena, if_true, max_lt_iff] at hl
        rw [departure_eq_ready_add, kr k b hena] at htime
        linarith [hl.2]
    have allRows (k : ℕ) (hk : k ≤ K) (b : ℕ) (hb : b ≤ N) :
        known C k b ↔ departure N w k b ≤ T := by
      induction k generalizing b with
      | zero => exact iff_of_true trivial hT
      | succ k ih =>
        have hlt : k < K := by omega
        induction b with
        | zero => exact cell k hlt 0 (Nat.zero_le N) (ih hlt.le 1 hN)
        | succ j hj =>
          apply cell k hlt (j+1) hb
          have hl := hj (by omega : j ≤ N)
          by_cases h : j+1 < N
          · have hu := ih hlt.le (j+2) (by omega)
            simp only [enabled, ready, h, if_true, true_imp_iff, hl, hu, max_le_iff]
          · simp only [enabled, ready, h, if_false, false_implies, and_true, hl]
    exact fun k hk b hb => allRows (k+1) (by omega) b hb

/-- On a completed-set stratum the residual of every uncompleted service is its untouched
original service minus the age computed from completed keys. -/
theorem residual_on_layer (N K : ℕ) (hN : 0 < N) (C : Mask) (hc : isIdeal N C)
    (w v : Service) (hwv : ∀ k b, C k b → w k b = v k b) (T : ℝ) (hT : 0 ≤ T)
    (hL : exactLayer N K C w T) {k b : ℕ} (hk : k < K) (hb : b ≤ N)
    (hne : ¬ C k b) (hw : 0 ≤ w k b) :
    residualService N w T k b = w k b - observedAge N C v T k b := by
  classical
  have heq := enabled_iff_ready_of_layer hN hT hL hk hb
  have hdone : T < departure N w (k+1) b := lt_of_not_ge fun h => hne ((hL k hk b hb).mpr h)
  rw [departure_eq_ready_add] at hdone
  by_cases he : enabled N C k b
  · have hs := heq.mp he
    have hr := ready_congr_enabled N C hc w v hwv k b he
    rw [residualService, remaining_active hs hdone.le]
    simp only [observedAge, he, if_true, ← hr, max_eq_right (sub_nonneg.mpr hs)]
    ring
  · have hs : T ≤ ready N w k b := (lt_of_not_ge fun h => he (heq.mpr h)).le
    rw [residualService, remaining_unstarted hs hw]
    simp [observedAge, he]

/-- The true entry time agrees with the entry time reconstructed using just the clocks of
the proposed ideal containing the target event. -/
theorem entry_of_ideal (N K : ℕ) (C : Mask) (hc : isIdeal N C)
    (w v : Service) (hwv : ∀ k b, C k b → w k b = v k b) (htag : C K 0) :
    departure N w (K+1) 0 = departure N v (K+1) 0 :=
  departure_congr_known N C hc w v hwv (K+1) 0 htag

/-- The finite set of events actually completed when particle K has entered. -/
def actualMask (N K : ℕ) (w : Service) : Mask := fun k b =>
  k < K ∧ b ≤ N ∧ departure N w (k+1) b ≤ departure N w K 0

theorem actual_isIdeal (N K : ℕ) (hN : 0 < N) (w : Service) (hw : ∀ k b, 0 ≤ w k b) :
    isIdeal N (actualMask N K w) := by
  intro k b h
  obtain ⟨hk, hb, hD⟩ := h
  have hold := (le_add_of_nonneg_right (a := ready N w k b) (hw k b)).trans
    ((departure_eq_ready_add N w k b).ge.trans hD)
  have kin (a j : ℕ) (ha : a ≤ K) (hj : j ≤ N) (ht : departure N w a j ≤ departure N w K 0) :
      known (actualMask N K w) a j := by
    cases a with
    | zero => trivial
    | succ a => exact ⟨by omega,hj,ht⟩
  cases b with
  | zero => exact kin k 1 hk.le hN hold
  | succ j =>
    change known (actualMask N K w) (k+1) j ∧ (j+1 < N → known (actualMask N K w) k (j+2))
    by_cases hl : j+1 < N
    · simp only [ready, hl, if_true, max_le_iff] at hold
      exact ⟨kin (k+1) j (by omega) (by omega) hold.1,
        fun _ => kin k (j+2) hk.le (by omega) hold.2⟩
    · simp only [ready, hl, if_false] at hold
      exact ⟨kin (k+1) j (by omega) (by omega) hold, fun hh => False.elim (hl hh)⟩

theorem actual_exact (N K : ℕ) (w : Service) :
    exactLayer N K (actualMask N K w) w (departure N w K 0) := by
  intro k hk b hb
  simp [actualMask, hk, hb]

end OMA.TASEPClocks
end

-- Source module Race
section
/-! A finite exponential race: arbitrary joint Borel law of the residual clocks,
after learning the winner and any measurable information about the winning time. -/

namespace OMA.TASEPClocks

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

private theorem bundled_Race_exp_real_Iic {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (expMeasure r).real (Iic x) = if 0 ≤ x then 1 - Real.exp (-(r*x)) else 0 := by
  let := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real, cdf_expMeasure_eq hr]

/-- Survival probability for a physical, nonnegative elapsed clock time. -/
noncomputable def survival (r t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(r*t)))

theorem exp_Ioi {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Ioi t) = survival r t := by
  let := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_measureReal]
  congr 1
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, bundled_Race_exp_real_Iic hr, if_pos ht]
  ring

/-- Full one-clock memorylessness as an identity of measures. -/
theorem exp_shift_restrict {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ((expMeasure r).restrict (Ioi t)).map (fun x : ℝ => x-t) =
      survival r t • expMeasure r := by
  let := isProbabilityMeasure_expMeasure hr
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop : Measurable (fun y : ℝ => y-t))),
    Measure.smul_apply, smul_eq_mul]
  have hset : (fun y : ℝ => y-t) ⁻¹' Iic x ∩ Ioi t = Ioc t (t+x) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  rw [hset]
  by_cases hx : 0 ≤ x
  · have he : 0 ≤ t+x := add_nonneg ht hx
    have hm : (expMeasure r).real (Ioc t (t+x)) =
        Real.exp (-(r*t)) * (expMeasure r).real (Iic x) := by
      rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
        bundled_Race_exp_real_Iic hr, bundled_Race_exp_real_Iic hr t, bundled_Race_exp_real_Iic hr x, if_pos he, if_pos ht, if_pos hx]
      rw [show -(r*(t+x)) = -(r*t) + -(r*x) by ring, Real.exp_add]
      ring
    rw [← ofReal_measureReal (μ := expMeasure r) (s := Ioc t (t+x)),
      ← ofReal_measureReal (μ := expMeasure r) (s := Iic x), hm,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl
  · have he : t+x ≤ t := by linarith
    have hz : expMeasure r (Iic x) = 0 := by
      rw [← ofReal_measureReal, bundled_Race_exp_real_Iic hr, if_neg hx]
      simp
    simp [Ioc_eq_empty (not_lt_of_ge he), hz]

/-- Joint survival factor, with a potentially different rate for each active clock. -/
noncomputable def jointSurvival {ι : Type*} [Fintype ι] (r : ι → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∏ i, survival (r i) t

noncomputable def activeLaw {ι : Type*} [Fintype ι] (r : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => expMeasure (r i)

noncomputable def survivors {ι : Type*} (t : ℝ) : Set (ι → ℝ) := Set.univ.pi fun _ => Ioi t

/-- At fixed time the restricted joint law of unseen residuals is its original product law
multiplied by the probability all clocks survived until that time. -/
theorem joint_shift_restrict {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {t : ℝ} (ht : 0 ≤ t) :
    ((activeLaw r).restrict (survivors t)).map (fun x : ι → ℝ => fun i => x i - t) =
      jointSurvival r t • activeLaw r := by
  classical
  let (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  rw [activeLaw, survivors, Measure.restrict_pi_pi,
    Measure.pi_map_pi (f := fun _ y => y-t) (fun _ => (measurable_id.sub measurable_const).aemeasurable)]
  simp_rw [exp_shift_restrict (hr _) ht]
  let (i : ι) : IsFiniteMeasure (survival (r i) t • expMeasure (r i)) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro s hs
  simp [jointSurvival, Measure.smul_apply, Finset.prod_mul_distrib]


/-- The designated clock rings at time `p.1` in `A`, strictly before all competitors.
After subtracting that time the whole vector of competitors falls in `B`. -/
def winnerEvent {ι : Type*} (A : Set ℝ) (B : Set (ι → ℝ)) : Set (ℝ × (ι → ℝ)) :=
  {p | p.1 ∈ A ∧ 0 ≤ p.1 ∧ p.2 ∈ survivors p.1 ∧ (fun i => p.2 i - p.1) ∈ B}

theorem measurableSet_winnerEvent {ι : Type*} [Fintype ι]
    {A : Set ℝ} (hA : MeasurableSet A) {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (winnerEvent A B) := by
  have hsurv : MeasurableSet {p : ℝ × (ι → ℝ) | p.2 ∈ survivors p.1} := by
    have he : {p : ℝ × (ι → ℝ) | p.2 ∈ survivors p.1} =
        ⋂ i, {p : ℝ × (ι → ℝ) | p.1 < p.2 i} := by ext p; simp [survivors]
    rw [he]
    exact .iInter fun i => measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd)
  exact (hA.preimage measurable_fst).inter ((measurableSet_le measurable_const measurable_fst).inter
    (hsurv.inter (hB.preimage (by fun_prop : Measurable (fun p : ℝ × (ι → ℝ) => fun i => p.2 i-p.1)))))

/-- Full joint conditional law in integrated form: measurable information on the identity
of the first clock and its value multiplies every Borel residual event by the same scalar.
The designated clock's independent distribution may be arbitrary (it may have atoms). -/
theorem race_joint {ι : Type*} [Fintype ι] (μ : Measure ℝ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    μ.prod (activeLaw r) (winnerEvent A B) =
      μ.prod (activeLaw r) (winnerEvent A univ) * activeLaw r B := by
  let (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  let : IsProbabilityMeasure (activeLaw r) := by unfold activeLaw; infer_instance
  have hm := measurableSet_winnerEvent (ι := ι) hA (B := univ) MeasurableSet.univ
  rw [Measure.prod_apply (measurableSet_winnerEvent hA hB), Measure.prod_apply hm,
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hm)]
  apply lintegral_congr
  intro t
  by_cases h : t ∈ A ∧ 0 ≤ t
  · have H (C : Set (ι → ℝ)) (hC : MeasurableSet C) :
        activeLaw r (Prod.mk t ⁻¹' winnerEvent A C) =
          jointSurvival r t * activeLaw r C := by
      have he : Prod.mk t ⁻¹' winnerEvent A C =
          (fun x : ι → ℝ => fun i => x i - t) ⁻¹' C ∩ survivors t := by
        ext x
        simp [winnerEvent, h.1, h.2, and_comm]
      have hf : Measurable (fun x : ι → ℝ => fun i => x i - t) := by fun_prop
      rw [he, ← Measure.restrict_apply (hC.preimage hf), ← Measure.map_apply hf hC,
        joint_shift_restrict r hr h.2, Measure.smul_apply, smul_eq_mul]
    rw [H B hB, H univ MeasurableSet.univ, measure_univ, mul_one]
  · have he (C : Set (ι → ℝ)) : Prod.mk t ⁻¹' winnerEvent A C = ∅ := by
      ext x
      simp only [winnerEvent, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      tauto
    simp [he]

/-- Finite independent exponential race with any designated winning key and all
its surviving clocks retained, in their canonical order skipping that key. -/
theorem finite_race {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (q : Fin (n+1))
    {A : Set ℝ} (hA : MeasurableSet A) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    activeLaw r ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) q) ⁻¹' winnerEvent A B) =
      activeLaw r ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) q) ⁻¹'
        winnerEvent A univ) * activeLaw (fun i => r (q.succAbove i)) B := by
  let (i : Fin (n+1)) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  have hmp := measurePreserving_piFinSuccAbove (fun i => expMeasure (r i)) q
  unfold activeLaw
  rw [hmp.measure_preimage (measurableSet_winnerEvent hA hB).nullMeasurableSet,
    hmp.measure_preimage (measurableSet_winnerEvent hA MeasurableSet.univ).nullMeasurableSet]
  exact race_joint (expMeasure (r q)) (fun i => r (q.succAbove i)) (fun i => hr _) hA hB


/-- Fixed, coordinate-dependent clock ages, as obtained after freezing a completed history. -/
theorem joint_ages_restrict {ι : Type*} [Fintype ι] (r age : ι → ℝ)
    (hr : ∀ i, 0 < r i) (ha : ∀ i, 0 ≤ age i) :
    ((activeLaw r).restrict (Set.univ.pi fun i => Ioi (age i))).map
        (fun x : ι → ℝ => fun i => x i - age i) =
      (∏ i, survival (r i) (age i)) • activeLaw r := by
  classical
  let (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  rw [activeLaw, Measure.restrict_pi_pi,
    Measure.pi_map_pi (f := fun i y => y-age i) (fun _ => (measurable_id.sub measurable_const).aemeasurable)]
  simp_rw [exp_shift_restrict (hr _) (ha _)]
  let (i : ι) : IsFiniteMeasure (survival (r i) (age i) • expMeasure (r i)) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro s hs
  simp [Measure.smul_apply, Finset.prod_mul_distrib]

/-- A section of the event where the independent clocks have each survived the age
prescribed by the observed history, and their joint residual vector lies in `B`. -/
def historyEvent {H ι : Type*} (age : H → ι → ℝ) (A : Set H) (B : Set (ι → ℝ)) :
    Set (H × (ι → ℝ)) :=
  {p | p.1 ∈ A ∧ p.2 ∈ Set.univ.pi (fun i => Ioi (age p.1 i)) ∧
      (fun i => p.2 i - age p.1 i) ∈ B}

theorem measurableSet_historyEvent {H ι : Type*} [MeasurableSpace H] [Fintype ι]
    {age : H → ι → ℝ} (hm : ∀ i, Measurable (fun z => age z i))
    {A : Set H} (hA : MeasurableSet A) {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (historyEvent age A B) := by
  have hsurv : MeasurableSet {p : H × (ι → ℝ) | p.2 ∈ Set.univ.pi (fun i => Ioi (age p.1 i))} := by
    have he : {p : H × (ι → ℝ) | p.2 ∈ Set.univ.pi (fun i => Ioi (age p.1 i))} =
        ⋂ i, {p : H × (ι → ℝ) | age p.1 i < p.2 i} := by ext p; simp
    rw [he]
    exact .iInter fun i => measurableSet_lt ((hm i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  exact (hA.preimage measurable_fst).inter (hsurv.inter (hB.preimage
    (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd).sub ((hm i).comp measurable_fst))))

/-- Joint law after *history-dependent and coordinate-dependent* ages. The observed
history and the unconditioned clocks form independent factors before taking the section.
Any additional measurable restriction on that history is allowed in `A`. -/
theorem history_ages_joint {H ι : Type*} [MeasurableSpace H] [Fintype ι]
    (μ : Measure H) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (age : H → ι → ℝ)
    (hm : ∀ i, Measurable (fun z => age z i)) {A : Set H} (hA : MeasurableSet A)
    (ha : ∀ z ∈ A, ∀ i, 0 ≤ age z i) {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    μ.prod (activeLaw r) (historyEvent age A B) =
      μ.prod (activeLaw r) (historyEvent age A univ) * activeLaw r B := by
  let (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  let : IsProbabilityMeasure (activeLaw r) := by unfold activeLaw; infer_instance
  have hu := measurableSet_historyEvent hm hA (B := univ) MeasurableSet.univ
  rw [Measure.prod_apply (measurableSet_historyEvent hm hA hB), Measure.prod_apply hu,
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hu)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ A
  · have Hs (C : Set (ι → ℝ)) (hC : MeasurableSet C) :
        activeLaw r (Prod.mk z ⁻¹' historyEvent age A C) =
          (∏ i, survival (r i) (age z i)) * activeLaw r C := by
      have he : Prod.mk z ⁻¹' historyEvent age A C =
          (fun x : ι → ℝ => fun i => x i - age z i) ⁻¹' C ∩ Set.univ.pi (fun i => Ioi (age z i)) := by
        ext x
        simp [historyEvent, hz, and_comm]
      have hf : Measurable (fun x : ι → ℝ => fun i => x i - age z i) := by fun_prop
      rw [he, ← Measure.restrict_apply (hC.preimage hf), ← Measure.map_apply hf hC,
        joint_ages_restrict r (age z) hr (ha z hz), Measure.smul_apply, smul_eq_mul]
    rw [Hs B hB, Hs univ MeasurableSet.univ, measure_univ, mul_one]
  · have he (C : Set (ι → ℝ)) : Prod.mk z ⁻¹' historyEvent age A C = ∅ := by
      ext x
      simp [historyEvent, hz]
    simp [he]

end OMA.TASEPClocks
end

-- Source module TaggedLaw
section
/-! Conditional restart on a completed-event stratum under the original exponential tape law. -/

namespace OMA.TASEPClocks

open OMA.S_mo_463426 MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable local instance bundled_TaggedLaw_propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Key (N K : ℕ) := Fin K × Fin (N+1)
abbrev doneKey (N K : ℕ) (C : Mask) := {q : Key N K // C q.1 q.2}
abbrev todoKey (N K : ℕ) (C : Mask) := {q : Key N K // ¬ C q.1 q.2}

def bondRate (α : ℝ) (b : ℕ) : ℝ := if b = 0 then α else 1

theorem bondRate_pos {α : ℝ} (hα : 0 < α) (b : ℕ) : 0 < bondRate α b := by
  unfold bondRate
  split <;> positivity

theorem waitAt_key {N K : ℕ} (α : ℝ) (ω : Tape N K) (q : Key N K) (hq : 0 ≤ ω q) :
    waitAt α ω q.1 q.2 = ω q / bondRate α q.2 := by
  rcases q with ⟨⟨k,hk⟩,⟨b,hb⟩⟩
  by_cases h : b = 0
  · subst b
    have hz : (⟨0,hb⟩ : Fin (N+1)) = 0 := Fin.ext (by simp)
    rw [hz] at hq
    simp [waitAt, hk, max_eq_right hq, bondRate]
  · simp [waitAt, hk, hb, h, max_eq_right hq, bondRate]

theorem tape_ae_positive (N K : ℕ) : ∀ᵐ ω ∂tapeLaw N K, ∀ q, 0 < ω q := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let : IsProbabilityMeasure (tapeLaw N K) := by unfold tapeLaw; infer_instance
  have he : {ω : Tape N K | ∀ q, 0 < ω q} = univ.pi (fun _ => Ioi (0:ℝ)) := by
    ext ω
    simp
  change {ω : Tape N K | ∀ q, 0 < ω q} ∈ ae (tapeLaw N K)
  rw [he, mem_ae_iff_prob_eq_one (.univ_pi fun _ => measurableSet_Ioi), tapeLaw, Measure.pi_pi]
  simp [exp_Ioi (r := 1) (by norm_num) (le_refl 0), survival]

/-- An arbitrary extension of completed raw unit-exponential clocks by zero. -/
noncomputable def freezeTape {N K : ℕ} (C : Mask) (x : doneKey N K C → ℝ) : Tape N K :=
  fun q => if h : C q.1 q.2 then x ⟨q,h⟩ else 0

noncomputable def knownWait {N K : ℕ} (α : ℝ) (C : Mask) (x : doneKey N K C → ℝ) : Service :=
  waitAt α (freezeTape C x)

theorem knownWait_agrees {N K : ℕ} (α : ℝ) (C : Mask) (ω : Tape N K) {k b : ℕ} (hc : C k b) :
    waitAt α ω k b = knownWait α C (fun q : doneKey N K C => ω q.1) k b := by
  unfold knownWait waitAt
  by_cases hk : k < K
  · by_cases hb : b < N+1
    · simp [hk,hb,freezeTape,hc]
    · simp [hk,hb]
  · simp [hk]

noncomputable def reconstructedEntry {N K : ℕ} (α : ℝ) (C : Mask) (x : doneKey N K C → ℝ) : ℝ :=
  departure N (knownWait α C x) K 0

/-- Ages in coordinates of the original unit-exponential tape. The inlet is scaled by α. -/
noncomputable def rawAge {N K : ℕ} (α : ℝ) (C : Mask) (x : doneKey N K C → ℝ)
    (q : todoKey N K C) : ℝ :=
  bondRate α q.1.2 * observedAge N C (knownWait α C x) (reconstructedEntry α C x) q.1.1 q.1.2

/-- Which completed-coordinate histories satisfy all completed-time conditions at the tagged entry. -/
def goodHistory {N K : ℕ} (α : ℝ) (C : Mask) (A : Set (doneKey N K C → ℝ)) :
    Set (doneKey N K C → ℝ) :=
  {x | x ∈ A ∧ ∀ q : doneKey N K C,
    departure N (knownWait α C x) (q.1.1.val+1) q.1.2 ≤ reconstructedEntry α C x}

private theorem bundled_TaggedLaw_measurable_waitAt_family {H : Type*} [MeasurableSpace H] {N K : ℕ}
    (α : ℝ) (f : H → Tape N K) (hf : ∀ q, Measurable (fun x => f x q)) (k b : ℕ) :
    Measurable (fun x => waitAt α (f x) k b) := by
  unfold waitAt
  by_cases hk : k < K
  · simp only [dif_pos hk]
    by_cases hb : b < N+1
    · simp only [dif_pos hb]
      by_cases hz : b = 0
      · simp only [if_pos hz]
        exact (measurable_const.max (hf _)).div_const _
      · simp only [if_neg hz]
        exact measurable_const.max (hf _)
    · simpa only [dif_neg hb] using (measurable_const (a := (0:ℝ)))
  · simpa only [dif_neg hk] using (measurable_const (a := (0:ℝ)))

theorem measurable_knownWait {N K : ℕ} (α : ℝ) (C : Mask) (k b : ℕ) :
    Measurable (fun x : doneKey N K C → ℝ => knownWait α C x k b) := by
  apply bundled_TaggedLaw_measurable_waitAt_family
  intro q
  by_cases h : C q.1 q.2 <;> simp [freezeTape, h, measurable_pi_apply, measurable_const]

theorem measurable_departure_family {H : Type*} [MeasurableSpace H]
    (N : ℕ) (w : H → Service) (hw : ∀ k b, Measurable (fun z => w z k b)) (k b : ℕ) :
    Measurable (fun z => departure N (w z) k b) := by
  induction k generalizing b with
  | zero => exact measurable_const
  | succ k ih =>
    induction b with
    | zero =>
      simp_rw [departure_eq_ready_add, ready]
      exact (ih 1).add (hw k 0)
    | succ j hj =>
      simp_rw [departure_eq_ready_add, ready]
      by_cases h : j+1 < N
      · simp only [h, if_true]
        exact (hj.max (ih (j+2))).add (hw k _)
      · simp only [h, if_false]
        exact hj.add (hw k _)

theorem measurable_ready_family {H : Type*} [MeasurableSpace H]
    (N : ℕ) (w : H → Service) (hw : ∀ k b, Measurable (fun z => w z k b)) (k b : ℕ) :
    Measurable (fun z => ready N (w z) k b) := by
  have hd := measurable_departure_family N w hw
  cases b with
  | zero => exact hd k 1
  | succ j =>
    by_cases h : j+1 < N
    · simp only [ready, h, if_true]
      exact (hd (k+1) j).max (hd k (j+2))
    · simpa only [ready, h, if_false] using hd (k+1) j

theorem measurable_rawAge {N K : ℕ} (α : ℝ) (C : Mask) (q : todoKey N K C) :
    Measurable (fun x => rawAge α C x q) := by
  have hw := measurable_knownWait (N := N) (K := K) α C
  have ht := measurable_departure_family N (knownWait α C) hw K 0
  have hr := measurable_ready_family N (knownWait α C) hw q.1.1 q.1.2
  by_cases h : enabled N C q.1.1 q.1.2
  · simp only [rawAge, observedAge, h, if_true, reconstructedEntry]
    exact measurable_const.mul (measurable_const.max (ht.sub hr))
  · simp only [rawAge, observedAge, h, if_false, mul_zero]
    exact measurable_const

theorem measurableSet_goodHistory {N K : ℕ} (α : ℝ) (C : Mask)
    {A : Set (doneKey N K C → ℝ)} (hA : MeasurableSet A) : MeasurableSet (goodHistory α C A) := by
  have hw := measurable_knownWait (N := N) (K := K) α C
  have hd := measurable_departure_family N (knownWait α C) hw
  have he : goodHistory α C A = A ∩ ⋂ q : doneKey N K C,
      {x | departure N (knownWait α C x) (q.1.1.val+1) q.1.2 ≤ reconstructedEntry α C x} := by
    ext x
    simp [goodHistory]
  rw [he]
  exact hA.inter (.iInter fun q => measurableSet_le (hd _ _) (hd K 0))

noncomputable def standardizedResidual {N K : ℕ} (α : ℝ) (C : Mask) (ω : Tape N K)
    (q : todoKey N K C) : ℝ :=
  bondRate α q.1.2 * residualService N (waitAt α ω)
    (departure N (waitAt α ω) K 0) q.1.1 q.1.2

/-- The true completed-set stratum at the true tagged entry, the recorded completed data in
A, and the actual standardized residual coordinates in B. -/
def taggedEvent {N K : ℕ} (α : ℝ) (C : Mask) (A : Set (doneKey N K C → ℝ))
    (B : Set (todoKey N K C → ℝ)) : Set (Tape N K) :=
  {ω | (fun q => ω q.1) ∈ A ∧ exactLayer N K C (waitAt α ω) (departure N (waitAt α ω) K 0) ∧
    standardizedResidual α C ω ∈ B}

/-- The deterministic identification of a true tagged-entry event with a section
over the completed raw coordinates. Valid on every point of the positive support. -/
theorem taggedEvent_iff {N K : ℕ} (hN : 0 < N) (α : ℝ) (hα : 0 < α)
    (C : Mask) (hc : isIdeal N C) (htag : C K 0)
    (A : Set (doneKey N (K+1) C → ℝ)) (B : Set (todoKey N (K+1) C → ℝ))
    (ω : Tape N (K+1)) (hω : ∀ q, 0 < ω q) :
    ω ∈ taggedEvent α C A B ↔
      ((fun q : doneKey N (K+1) C => ω q.1), (fun q : todoKey N (K+1) C => ω q.1)) ∈
        historyEvent (rawAge α C) (goodHistory α C A) B := by
  let x : doneKey N (K+1) C → ℝ := fun q => ω q.1
  let w : Service := waitAt α ω
  let v : Service := knownWait α C x
  let t : ℝ := reconstructedEntry α C x
  have hwv (k b) (h : C k b) : w k b = v k b := knownWait_agrees α C ω h
  have ht : departure N w (K+1) 0 = t := entry_of_ideal N K C hc w v hwv htag
  have ht0 : 0 ≤ t := departure_nonneg N v (waitAt_nonneg α hα _) _ _
  have hs (q : Key N (K+1)) : bondRate α q.2 * w q.1 q.2 = ω q := by
    change bondRate α q.2 * waitAt α ω q.1 q.2 = ω q
    rw [waitAt_key α ω q (hω q).le]
    field_simp [(bondRate_pos hα q.2).ne']
  have hw (k : ℕ) (hk : k < K+1) (b : ℕ) (hb : b ≤ N) : 0 < w k b := by
    let q : Key N (K+1) := (⟨k,hk⟩,⟨b, by omega⟩)
    change 0 < waitAt α ω q.1 q.2
    rw [waitAt_key α ω q (hω q).le]
    exact div_pos (hω q) (bondRate_pos hα b)
  have hur (q : todoKey N (K+1) C) :
      rawAge α C x q < ω q.1 ↔ observedAge N C v t q.1.1 q.1.2 < w q.1.1 q.1.2 := by
    change bondRate α q.1.2 * observedAge N C v t q.1.1 q.1.2 < ω q.1 ↔ _
    rw [← hs q.1, mul_lt_mul_iff_right₀ (bondRate_pos hα _)]
  have hiff : exactLayer N (K+1) C w t ↔
      (∀ q : doneKey N (K+1) C, departure N v (q.1.1.val+1) q.1.2 ≤ t) ∧
      (∀ q : todoKey N (K+1) C, rawAge α C x q < ω q.1) := by
    rw [completion_fiber N (K+1) hN C hc w v hwv hw t ht0]
    constructor
    · rintro ⟨hi, hn⟩
      exact ⟨fun q => hi _ q.1.1.isLt _ (by omega) q.2,
        fun q => (hur q).mpr (hn _ q.1.1.isLt _ (by omega) q.2)⟩
    · rintro ⟨hi, hn⟩
      constructor
      · intro k hk b hb hC
        exact hi ⟨(⟨k,hk⟩, ⟨b, by omega⟩), hC⟩
      · intro k hk b hb hC
        let q : todoKey N (K+1) C := ⟨(⟨k,hk⟩, ⟨b, by omega⟩), hC⟩
        exact (hur q).mp (hn q)
  have hres (hL : exactLayer N (K+1) C w t) :
      standardizedResidual α C ω = fun q : todoKey N (K+1) C => ω q.1 - rawAge α C x q := by
    funext q
    change bondRate α q.1.2 * residualService N w (departure N w (K+1) 0) q.1.1 q.1.2 =
      ω q.1 - bondRate α q.1.2 * observedAge N C v t q.1.1 q.1.2
    rw [ht, residual_on_layer N (K+1) hN C hc w v hwv t ht0 hL q.1.1.isLt
      (Nat.le_of_lt_succ q.1.2.isLt) q.2 (hw _ q.1.1.isLt _ (Nat.le_of_lt_succ q.1.2.isLt)).le,
      mul_sub, hs q.1]
  change (x ∈ A ∧ exactLayer N (K+1) C w (departure N w (K+1) 0) ∧ standardizedResidual α C ω ∈ B) ↔
    ((x ∈ A ∧ (∀ q : doneKey N (K+1) C, departure N v (q.1.1.val+1) q.1.2 ≤ t)) ∧
    (fun q : todoKey N (K+1) C => ω q.1) ∈ univ.pi (fun q => Ioi (rawAge α C x q)) ∧
    (fun q : todoKey N (K+1) C => ω q.1 - rawAge α C x q) ∈ B)
  rw [ht]
  simp only [mem_univ_pi, mem_Ioi]
  constructor
  · rintro ⟨hA, hL, hB⟩
    exact ⟨⟨hA,(hiff.mp hL).1⟩, (hiff.mp hL).2, (hres hL) ▸ hB⟩
  · rintro ⟨⟨hA, hc'⟩, htodo, hB⟩
    have hL := hiff.mpr ⟨hc',htodo⟩
    exact ⟨hA, hL, (hres hL).symm ▸ hB⟩

/-- At the *actual* tagged entrance of the root statement, conditional on the completed
stratum and any measurable data about those completed tape coordinates, each uncompleted
clock has an independent fresh unit-exponential residual in raw coordinates. Multiply
physical inlet time by α to standardize it and leave internal/outlet times unchanged. -/
theorem tagged_entry_residual_law {N K : ℕ} (hN : 0 < N) (α : ℝ) (hα : 0 < α)
    (C : Mask) (hc : isIdeal N C) (htag : C K 0)
    {A : Set (doneKey N (K+1) C → ℝ)} (hA : MeasurableSet A)
    {B : Set (todoKey N (K+1) C → ℝ)} (hB : MeasurableSet B) :
    tapeLaw N (K+1) (taggedEvent α C A B) =
      tapeLaw N (K+1) (taggedEvent α C A univ) * activeLaw (fun _ : todoKey N (K+1) C => 1) B := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let p (q : Key N (K+1)) := C q.1 q.2
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Key N (K+1) => ℝ) p
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Key N (K+1) => expMeasure 1) p
  have hm := measurable_rawAge (N := N) (K := K+1) α C
  have hg := measurableSet_goodHistory α C hA
  have matchEvent (D : Set (todoKey N (K+1) C → ℝ)) (hD : MeasurableSet D) :
      tapeLaw N (K+1) (taggedEvent α C A D) =
        ((activeLaw fun _ : doneKey N (K+1) C => 1).prod (activeLaw fun _ : todoKey N (K+1) C => 1))
          (historyEvent (rawAge α C) (goodHistory α C A) D) := by
    have hsets : taggedEvent α C A D =ᵐ[tapeLaw N (K+1)]
        e ⁻¹' historyEvent (rawAge α C) (goodHistory α C A) D := by
      filter_upwards [tape_ae_positive N (K+1)] with ω hω
      exact propext (taggedEvent_iff hN α hα C hc htag A D ω hω)
    rw [measure_congr hsets]
    exact he.measure_preimage (measurableSet_historyEvent hm hg hD).nullMeasurableSet
  rw [matchEvent B hB, matchEvent univ MeasurableSet.univ]
  exact history_ages_joint _ _ (fun _ => by norm_num) _ hm hg
    (fun _ _ q => mul_nonneg (bondRate_pos hα q.1.2).le (observedAge_nonneg _ _ _ _ _ _)) hB


/-- The physical residual table constructed out of fresh standardized coordinates on all
uncompleted keys in the rectangle. All other entries are zero. -/
noncomputable def freshWait {N K : ℕ} (α : ℝ) (C : Mask) (z : todoKey N K C → ℝ) : Service :=
  fun k b => if hk : k < K then
    if hb : b < N+1 then if hC : C k b then 0 else z ⟨(⟨k,hk⟩,⟨b,hb⟩),hC⟩ / bondRate α b
    else 0
  else 0

theorem freshWait_standardized {N K : ℕ} (α : ℝ) (hα : 0 < α) (C : Mask) (ω : Tape N K)
    (hL : exactLayer N K C (waitAt α ω) (departure N (waitAt α ω) K 0)) :
    freshWait α C (standardizedResidual α C ω) =
      residualService N (waitAt α ω) (departure N (waitAt α ω) K 0) := by
  let w := waitAt α ω
  let t := departure N w K 0
  funext k b
  have nil (hh : w k b = 0) : residualService N w t k b = 0 := by
    simp [residualService, remaining, hh]
  change freshWait α C (standardizedResidual α C ω) k b = residualService N w t k b
  by_cases hk : k < K
  · by_cases hb : b < N+1
    · by_cases hc : C k b
      · have hdone := (hL k hk b (Nat.le_of_lt_succ hb)).mp hc
        change departure N w (k+1) b ≤ t at hdone
        rw [departure_eq_ready_add] at hdone
        simp only [freshWait, dif_pos hk, dif_pos hb, dif_pos hc]
        exact (remaining_finished hdone).symm
      · simp only [freshWait, dif_pos hk, dif_pos hb, dif_neg hc]
        change (bondRate α b * residualService N w t k b) / bondRate α b = _
        field_simp [(bondRate_pos hα b).ne']
    · simp only [freshWait, dif_pos hk, dif_neg hb]
      exact (nil (by simp [w,waitAt,hk,hb])).symm
  · simp only [freshWait, dif_neg hk]
    exact (nil (by simp [w,waitAt,hk])).symm

theorem measurable_freshWait {N K : ℕ} (α : ℝ) (C : Mask) (k b : ℕ) :
    Measurable (fun z : todoKey N K C → ℝ => freshWait α C z k b) := by
  unfold freshWait
  by_cases hk : k < K
  · simp only [dif_pos hk]
    by_cases hb : b < N+1
    · simp only [dif_pos hb]
      by_cases hc : C k b
      · simp only [dif_pos hc]
        exact measurable_const
      · simp only [dif_neg hc]
        exact (measurable_pi_apply _).div_const _
    · simp only [dif_neg hb]
      exact measurable_const
  · simp only [dif_neg hk]
    exact measurable_const

/-- The whole original trajectory of tagged transit times, on an actual completed stratum,
is exactly a deterministic function of the standardized residual vector. -/
theorem tagged_path_on_layer {N K : ℕ} (α : ℝ) (hα : 0 < α) (C : Mask) (ω : Tape N K)
    (hL : exactLayer N K C (waitAt α ω) (departure N (waitAt α ω) K 0)) :
    (fun j => transit α j ω) = departure N (freshWait α C (standardizedResidual α C ω)) K := by
  funext j
  rw [transit_eq_restarted α hα ω j, freshWait_standardized α hα C ω hL]

/-- Any measurable event of the entire future tagged path under the original tape law
factors on a completed stratum as the stratum mass times its independent fresh-clock
probability. The conditioning may keep any additional measurable completed-history data. -/
theorem tagged_path_law {N K : ℕ} (hN : 0 < N) (α : ℝ) (hα : 0 < α)
    (C : Mask) (hc : isIdeal N C) (htag : C K 0)
    {A : Set (doneKey N (K+1) C → ℝ)} (hA : MeasurableSet A)
    {P : Set (ℕ → ℝ)} (hP : MeasurableSet P) :
    tapeLaw N (K+1) {ω | (fun q : doneKey N (K+1) C => ω q.1) ∈ A ∧
      exactLayer N (K+1) C (waitAt α ω) (departure N (waitAt α ω) (K+1) 0) ∧
      (fun j => transit α j ω) ∈ P} =
      tapeLaw N (K+1) (taggedEvent α C A univ) * activeLaw (fun _ : todoKey N (K+1) C => 1)
        {z | departure N (freshWait α C z) (K+1) ∈ P} := by
  have hm : Measurable (fun z : todoKey N (K+1) C → ℝ => departure N (freshWait α C z) (K+1)) :=
    measurable_pi_lambda _ fun j => measurable_departure_family N (freshWait α C) (measurable_freshWait α C) _ j
  have hlaw := tagged_entry_residual_law hN α hα C hc htag hA (hP.preimage hm)
  refine Eq.trans ?_ hlaw
  apply congrArg (tapeLaw N (K+1))
  ext ω
  constructor
  · rintro ⟨hA', hL, hP'⟩
    refine ⟨hA',hL,?_⟩
    change departure N (freshWait α C (standardizedResidual α C ω)) (K+1) ∈ P
    rw [← tagged_path_on_layer α hα C ω hL]
    exact hP'
  · rintro ⟨hA', hL, hP'⟩
    refine ⟨hA',hL,?_⟩
    rw [tagged_path_on_layer α hα C ω hL]
    exact hP'

/-- Single bond version, featuring the precise `transit` occurring in the source theorem. -/
theorem tagged_transit_law {N K : ℕ} (hN : 0 < N) (α : ℝ) (hα : 0 < α)
    (C : Mask) (hc : isIdeal N C) (htag : C K 0)
    {A : Set (doneKey N (K+1) C → ℝ)} (hA : MeasurableSet A)
    (j : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    tapeLaw N (K+1) {ω | (fun q : doneKey N (K+1) C => ω q.1) ∈ A ∧
      exactLayer N (K+1) C (waitAt α ω) (departure N (waitAt α ω) (K+1) 0) ∧ transit α j ω ∈ S} =
      tapeLaw N (K+1) (taggedEvent α C A univ) * activeLaw (fun _ : todoKey N (K+1) C => 1)
        {z | departure N (freshWait α C z) (K+1) j ∈ S} :=
  tagged_path_law hN α hα C hc htag hA (hS.preimage (measurable_pi_apply j))

end OMA.TASEPClocks
end

-- Source module EventCut
section
/-! The same completed-history law after an arbitrary successful event in the original finite rectangle. -/

namespace OMA.TASEPClocks

open OMA.S_mo_463426 MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable local instance bundled_EventCut_propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def eventTime {N K : ℕ} (w : Service) (e : Key N K) : ℝ :=
  departure N w (e.1.val+1) e.2

noncomputable def knownTime {N K : ℕ} (α : ℝ) (C : Mask) (e : Key N K)
    (x : doneKey N K C → ℝ) : ℝ := eventTime (knownWait α C x) e

noncomputable def eventAge {N K : ℕ} (α : ℝ) (C : Mask) (e : Key N K)
    (x : doneKey N K C → ℝ) (q : todoKey N K C) : ℝ :=
  bondRate α q.1.2 * observedAge N C (knownWait α C x) (knownTime α C e x) q.1.1 q.1.2

def eventHistory {N K : ℕ} (α : ℝ) (C : Mask) (e : Key N K)
    (A : Set (doneKey N K C → ℝ)) : Set (doneKey N K C → ℝ) :=
  {x | x ∈ A ∧ ∀ q : doneKey N K C, eventTime (knownWait α C x) q.1 ≤ knownTime α C e x}

noncomputable def eventResidual {N K : ℕ} (α : ℝ) (C : Mask) (e : Key N K)
    (ω : Tape N K) (q : todoKey N K C) : ℝ :=
  bondRate α q.1.2 * residualService N (waitAt α ω) (eventTime (waitAt α ω) e) q.1.1 q.1.2

def completedHistory {N K : ℕ} (α : ℝ) (C : Mask) (e : Key N K)
    (A : Set (doneKey N K C → ℝ)) : Set (Tape N K) :=
  {ω | (fun q => ω q.1) ∈ A ∧ exactLayer N K C (waitAt α ω) (eventTime (waitAt α ω) e)}

def successEvent {N K : ℕ} (α : ℝ) (C : Mask) (e : Key N K)
    (A : Set (doneKey N K C → ℝ)) (B : Set (todoKey N K C → ℝ)) : Set (Tape N K) :=
  {ω | (fun q => ω q.1) ∈ A ∧ exactLayer N K C (waitAt α ω) (eventTime (waitAt α ω) e) ∧
    eventResidual α C e ω ∈ B}

private theorem bundled_EventCut_measurable_eventAge {N K : ℕ} (α : ℝ) (C : Mask) (e : Key N K) (q : todoKey N K C) :
    Measurable (fun x => eventAge α C e x q) := by
  have hw := measurable_knownWait (N := N) (K := K) α C
  have ht := measurable_departure_family N (knownWait α C) hw (e.1.val+1) e.2
  have hr := measurable_ready_family N (knownWait α C) hw q.1.1 q.1.2
  by_cases h : enabled N C q.1.1 q.1.2
  · simp only [eventAge, observedAge, h, if_true, knownTime, eventTime]
    exact measurable_const.mul (measurable_const.max (ht.sub hr))
  · simp only [eventAge, observedAge, h, if_false, mul_zero]
    exact measurable_const

private theorem bundled_EventCut_measurableSet_eventHistory {N K : ℕ} (α : ℝ) (C : Mask) (e : Key N K)
    {A : Set (doneKey N K C → ℝ)} (hA : MeasurableSet A) : MeasurableSet (eventHistory α C e A) := by
  have hw := measurable_knownWait (N := N) (K := K) α C
  have hd := measurable_departure_family N (knownWait α C) hw
  have he : eventHistory α C e A = A ∩ ⋂ q : doneKey N K C,
      {x | eventTime (knownWait α C x) q.1 ≤ knownTime α C e x} := by
    ext x
    simp [eventHistory]
  rw [he]
  exact hA.inter (.iInter fun q => measurableSet_le (hd _ _) (hd (e.1.val+1) e.2))

theorem successEvent_iff {N K : ℕ} (hN : 0 < N) (α : ℝ) (hα : 0 < α)
    (C : Mask) (hc : isIdeal N C) (e0 : Key N K) (htag : C e0.1 e0.2)
    (A : Set (doneKey N K C → ℝ)) (B : Set (todoKey N K C → ℝ))
    (ω : Tape N K) (hω : ∀ q, 0 < ω q) :
    ω ∈ successEvent α C e0 A B ↔
      ((fun q : doneKey N K C => ω q.1), (fun q : todoKey N K C => ω q.1)) ∈
        historyEvent (eventAge α C e0) (eventHistory α C e0 A) B := by
  let x : doneKey N K C → ℝ := fun q => ω q.1
  let w : Service := waitAt α ω
  let v : Service := knownWait α C x
  let t : ℝ := knownTime α C e0 x
  have hwv (k b) (h : C k b) : w k b = v k b := knownWait_agrees α C ω h
  have ht : departure N w (e0.1.val+1) e0.2 = t := departure_congr_known N C hc w v hwv (e0.1.val+1) e0.2 htag
  have ht0 : 0 ≤ t := departure_nonneg N v (waitAt_nonneg α hα _) _ _
  have hs (q : Key N K) : bondRate α q.2 * w q.1 q.2 = ω q := by
    change bondRate α q.2 * waitAt α ω q.1 q.2 = ω q
    rw [waitAt_key α ω q (hω q).le]
    field_simp [(bondRate_pos hα q.2).ne']
  have hw (k : ℕ) (hk : k < K) (b : ℕ) (hb : b ≤ N) : 0 < w k b := by
    let q : Key N K := (⟨k,hk⟩,⟨b, by omega⟩)
    change 0 < waitAt α ω q.1 q.2
    rw [waitAt_key α ω q (hω q).le]
    exact div_pos (hω q) (bondRate_pos hα b)
  have hur (q : todoKey N K C) :
      eventAge α C e0 x q < ω q.1 ↔ observedAge N C v t q.1.1 q.1.2 < w q.1.1 q.1.2 := by
    change bondRate α q.1.2 * observedAge N C v t q.1.1 q.1.2 < ω q.1 ↔ _
    rw [← hs q.1, mul_lt_mul_iff_right₀ (bondRate_pos hα _)]
  have hiff : exactLayer N K C w t ↔
      (∀ q : doneKey N K C, departure N v (q.1.1.val+1) q.1.2 ≤ t) ∧
      (∀ q : todoKey N K C, eventAge α C e0 x q < ω q.1) := by
    rw [completion_fiber N K hN C hc w v hwv hw t ht0]
    constructor
    · rintro ⟨hi, hn⟩
      exact ⟨fun q => hi _ q.1.1.isLt _ (by omega) q.2,
        fun q => (hur q).mpr (hn _ q.1.1.isLt _ (by omega) q.2)⟩
    · rintro ⟨hi, hn⟩
      constructor
      · intro k hk b hb hC
        exact hi ⟨(⟨k,hk⟩, ⟨b, by omega⟩), hC⟩
      · intro k hk b hb hC
        let q : todoKey N K C := ⟨(⟨k,hk⟩, ⟨b, by omega⟩), hC⟩
        exact (hur q).mp (hn q)
  have hres (hL : exactLayer N K C w t) :
      eventResidual α C e0 ω = fun q : todoKey N K C => ω q.1 - eventAge α C e0 x q := by
    funext q
    change bondRate α q.1.2 * residualService N w (departure N w (e0.1.val+1) e0.2) q.1.1 q.1.2 =
      ω q.1 - bondRate α q.1.2 * observedAge N C v t q.1.1 q.1.2
    rw [ht, residual_on_layer N K hN C hc w v hwv t ht0 hL q.1.1.isLt
      (Nat.le_of_lt_succ q.1.2.isLt) q.2 (hw _ q.1.1.isLt _ (Nat.le_of_lt_succ q.1.2.isLt)).le,
      mul_sub, hs q.1]
  change (x ∈ A ∧ exactLayer N K C w (departure N w (e0.1.val+1) e0.2) ∧ eventResidual α C e0 ω ∈ B) ↔
    ((x ∈ A ∧ (∀ q : doneKey N K C, departure N v (q.1.1.val+1) q.1.2 ≤ t)) ∧
    (fun q : todoKey N K C => ω q.1) ∈ univ.pi (fun q => Ioi (eventAge α C e0 x q)) ∧
    (fun q : todoKey N K C => ω q.1 - eventAge α C e0 x q) ∈ B)
  rw [ht]
  simp only [mem_univ_pi, mem_Ioi]
  constructor
  · rintro ⟨hA, hL, hB⟩
    exact ⟨⟨hA,(hiff.mp hL).1⟩, (hiff.mp hL).2, (hres hL) ▸ hB⟩
  · rintro ⟨⟨hA, hc'⟩, htodo, hB⟩
    have hL := hiff.mpr ⟨hc',htodo⟩
    exact ⟨hA, hL, (hres hL).symm ▸ hB⟩

theorem success_residual_law {N K : ℕ} (hN : 0 < N) (α : ℝ) (hα : 0 < α)
    (C : Mask) (hc : isIdeal N C) (e0 : Key N K) (htag : C e0.1 e0.2)
    {A : Set (doneKey N K C → ℝ)} (hA : MeasurableSet A)
    {B : Set (todoKey N K C → ℝ)} (hB : MeasurableSet B) :
    tapeLaw N K (successEvent α C e0 A B) =
      tapeLaw N K (successEvent α C e0 A univ) * activeLaw (fun _ : todoKey N K C => 1) B := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let p (q : Key N K) := C q.1 q.2
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Key N K => ℝ) p
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Key N K => expMeasure 1) p
  have hm := bundled_EventCut_measurable_eventAge α C e0
  have hg := bundled_EventCut_measurableSet_eventHistory α C e0 hA
  have matchEvent (D : Set (todoKey N K C → ℝ)) (hD : MeasurableSet D) :
      tapeLaw N K (successEvent α C e0 A D) =
        ((activeLaw fun _ : doneKey N K C => 1).prod (activeLaw fun _ : todoKey N K C => 1))
          (historyEvent (eventAge α C e0) (eventHistory α C e0 A) D) := by
    have hsets : successEvent α C e0 A D =ᵐ[tapeLaw N K]
        e ⁻¹' historyEvent (eventAge α C e0) (eventHistory α C e0 A) D := by
      filter_upwards [tape_ae_positive N K] with ω hω
      exact propext (successEvent_iff hN α hα C hc e0 htag A D ω hω)
    rw [measure_congr hsets]
    exact he.measure_preimage (measurableSet_historyEvent hm hg hD).nullMeasurableSet
  rw [matchEvent B hB, matchEvent univ MeasurableSet.univ]
  exact history_ages_joint _ _ (fun _ => by norm_num) _ hm hg
    (fun _ _ q => mul_nonneg (bondRate_pos hα q.1.2).le (observedAge_nonneg _ _ _ _ _ _)) hB


end OMA.TASEPClocks
end

-- Source module Chronology
section
/-! Strict chronological prefixes of the original finite service events.
Lists are stored with the most recent completion at the head. -/
noncomputable section
namespace TasepChronology

open OMA.S_mo_463426 OMA.TASEPClocks MeasureTheory Set

def inOrder {I : Type*} (d : I → ℝ) : List I → Prop
  | [] => True
  | p::l => (∀ q ∈ l, d q < d p) ∧ inOrder d l

def strictHistory {I : Type*} (d : I → ℝ) (l : List I) : Prop :=
  inOrder d l ∧ ∀ q ∈ l, ∀ r ∉ l, d q < d r

theorem prefix_nil {I : Type*} (d : I → ℝ) : strictHistory d [] := by simp [strictHistory,inOrder]

theorem next_prefix {I : Type*} (d : I → ℝ) (q : I) (l : List I) :
    strictHistory d (q::l) ↔ strictHistory d l ∧ q ∉ l ∧ ∀ r ∉ l, r ≠ q → d q < d r := by
  constructor
  · rintro ⟨⟨hq,ho⟩,hgap⟩
    have hnot : q ∉ l := fun h => (lt_irrefl _) (hq q h)
    refine ⟨⟨ho,?_⟩,hnot,?_⟩
    · intro x hx r hr
      by_cases h : r=q
      · simpa [h] using hq x hx
      · exact hgap x (List.mem_cons_of_mem _ hx) r (by simp [h,hr])
    · intro r hr hn
      exact hgap q (by simp) r (by simp [hn,hr])
  · rintro ⟨⟨ho,hgap⟩,hq,hr⟩
    refine ⟨⟨fun x hx => hgap x hx q hq,ho⟩,?_⟩
    intro x hx r hrl
    have hout : r ∉ l := fun h => hrl (List.mem_cons_of_mem _ h)
    have hne : r ≠ q := fun h => hrl (by simp [h])
    rcases List.mem_cons.mp hx with rfl | h
    · exact hr r hout hne
    · exact hgap x h r hout

theorem prefix_at_last {I : Type*} (d : I → ℝ) (p : I) (l : List I) :
    strictHistory d (p::l) ↔ inOrder d (p::l) ∧ ∀ q, (q ∈ p::l ↔ d q ≤ d p) := by
  constructor
  · rintro ⟨ho,hgap⟩
    refine ⟨ho, fun q => ⟨?_,?_⟩⟩
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact le_rfl
      · exact (ho.1 q h).le
    · intro h
      by_contra hn
      exact (not_lt_of_ge h) (hgap p (by simp) q hn)
  · rintro ⟨ho,hc⟩
    refine ⟨ho,?_⟩
    intro x hx y hy
    exact ((hc x).mp hx).trans_lt (lt_of_not_ge fun h => hy ((hc y).mpr h))

theorem order_congr {I : Type*} (d e : I → ℝ) (l : List I) (h : ∀ q ∈ l, d q = e q) :
    inOrder d l ↔ inOrder e l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := h p (by simp)
    have ht (q : I) (hq : q ∈ l) := h q (List.mem_cons_of_mem p hq)
    simp only [inOrder, ih ht, hp]
    constructor <;> rintro ⟨hh,ho⟩ <;> refine ⟨?_,ho⟩ <;> intro q hq
    · simpa [ht q hq] using hh q hq
    · simpa [ht q hq] using hh q hq

theorem measurable_order {I Y : Type*} [Countable I] [MeasurableSpace Y]
    (d : Y → I → ℝ) (hd : ∀ q, Measurable (fun y => d y q)) (l : List I) :
    MeasurableSet {y | inOrder (d y) l} := by
  induction l with
  | nil => simp [inOrder]
  | cons p l ih =>
    apply MeasurableSet.inter _ ih
    change MeasurableSet {y | ∀ q ∈ l, d y q < d y p}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hd q) (hd p)

theorem measurable_prefix {I Y : Type*} [Countable I] [MeasurableSpace Y]
    (d : Y → I → ℝ) (hd : ∀ q, Measurable (fun y => d y q)) (l : List I) :
    MeasurableSet {y | strictHistory (d y) l} := by
  apply (measurable_order d hd l).inter
  change MeasurableSet {y | ∀ q ∈ l, ∀ r ∉ l, d y q < d y r}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => measurableSet_lt (hd q) (hd r)

/-- Positivity of a control sample is sufficient for the induction, even if null exceptional
samples do not possess a strict order. -/
theorem order_nodup {I : Type*} (d : I → ℝ) (l : List I) (h : inOrder d l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons p l ih => exact List.nodup_cons.mpr ⟨fun hp => (lt_irrefl _) (h.1 p hp), ih h.2⟩

abbrev timeOf {N K : ℕ} (σ : Service) (q : Key N K) : ℝ := eventTime σ q

def event {N K : ℕ} (l : List (Key N K)) : Set (Tape N K) :=
  {ω | strictHistory (timeOf (waitAt 1 ω)) l}

theorem measurable_timeOf {N K : ℕ} (q : Key N K) :
    Measurable (fun ω : Tape N K => timeOf (waitAt 1 ω) q) := by
  apply measurable_departure_family
  intro k b
  unfold waitAt
  split_ifs <;> fun_prop

theorem measurable_event {N K : ℕ} (l : List (Key N K)) : MeasurableSet (event l) :=
  measurable_prefix _ measurable_timeOf l

theorem distinct_children {N K : ℕ} (l : List (Key N K)) (a b : Key N K) (h : a ≠ b) :
    Disjoint (event (a::l)) (event (b::l)) := by
  apply Set.disjoint_left.mpr
  intro ω ha hb
  obtain ⟨_,han,ha'⟩ := (next_prefix _ _ _).mp ha
  obtain ⟨_,hbn,hb'⟩ := (next_prefix _ _ _).mp hb
  exact (lt_asymm (ha' b hbn (Ne.symm h))) (hb' a han h)

end TasepChronology
end
end

-- Source module PathTail
section
open OMA.S_mo_463426 MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TasepPathTail

noncomputable def tilt (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (max 0 x / 2))

private theorem bundled_PathTail_tilt_meas : Measurable tilt := by unfold tilt; fun_prop

/-- Positive-part exponentials are used for the exact finite tape from the formal statement. -/
theorem exp_half : ∫⁻ x, tilt x ∂expMeasure 1 = 2 := by
  change ∫⁻ x, tilt x ∂volume.withDensity (exponentialPDF 1) = 2
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by unfold exponentialPDF; fun_prop) bundled_PathTail_tilt_meas.aemeasurable]
  have hg : (exponentialPDF 1 * tilt) = fun x => (2 : ℝ≥0∞) * exponentialPDF (1/2) x := by
    funext x
    change exponentialPDF 1 x * tilt x = 2 * exponentialPDF (1 / 2) x
    by_cases h : 0 ≤ x
    · rw [exponentialPDF_of_nonneg h, exponentialPDF_of_nonneg h]
      simp only [tilt, max_eq_right h, one_mul]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
      rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_add]
      congr 1
      ring_nf
    · simp [exponentialPDF_of_neg (lt_of_not_ge h)]
  rw [hg, lintegral_const_mul' _ _ (by norm_num), lintegral_exponentialPDF_eq_one (by norm_num)]
  simp

/-- Exact exponential moment along any set of *distinct* particle/bond clocks. -/
theorem setMoment {N K : ℕ} (s : Finset (Fin K × Fin (N+1))) :
    ∫⁻ ω : Tape N K, ∏ v ∈ s, tilt (ω v) ∂tapeLaw N K = 2 ^ s.card := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm (i : Fin K × Fin (N+1)) :
      (∫⁻ ω : Tape N K, tilt (ω i) ∂tapeLaw N K) = 2 := by
    have hp := measurePreserving_eval (fun _ : Fin K × Fin (N+1) => expMeasure 1) i
    exact (hp.lintegral_comp bundled_PathTail_tilt_meas).trans exp_half
  have hi := iIndepFun_pi (μ := fun _ : Fin K × Fin (N+1) => expMeasure 1)
    (X := fun _ x => tilt x) (fun _ => bundled_PathTail_tilt_meas.aemeasurable)
  calc
    _ = ∏ i ∈ s, ∫⁻ ω : Tape N K, tilt (ω i) ∂tapeLaw N K :=
      lintegral_prod_eq_prod_lintegral_of_indepFun s _ hi (fun _ => bundled_PathTail_tilt_meas.comp (measurable_pi_apply _))
    _ = _ := by simp [hm]

/-- A single admissible path of length ℓ has tail at most 2^ℓ exp(−t/2).
The multiplicative display keeps the exact extended-real arithmetic for the tape. -/
theorem path_markov {N K : ℕ} (s : Finset (Fin K × Fin (N+1))) (t : ℝ) :
    ENNReal.ofReal (Real.exp (t / 2)) *
      tapeLaw N K {ω | t ≤ ∑ i ∈ s, max 0 (ω i)} ≤ 2 ^ s.card := by
  have hm : Measurable (fun ω : Tape N K => ∏ v ∈ s, tilt (ω v)) := by
    exact Finset.measurable_prod s (fun v _ => bundled_PathTail_tilt_meas.comp (measurable_pi_apply v))
  have hsub : {ω : Tape N K | t ≤ ∑ i ∈ s, max 0 (ω i)} ⊆
      {ω | ENNReal.ofReal (Real.exp (t / 2)) ≤ ∏ i ∈ s, tilt (ω i)} := by
    intro ω hω
    change t ≤ ∑ i ∈ s, max 0 (ω i) at hω
    change ENNReal.ofReal (Real.exp (t/2)) ≤ ∏ i ∈ s, ENNReal.ofReal (Real.exp (max 0 (ω i)/2))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum, ← Finset.sum_div]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  exact (mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)).trans <|
    (mul_meas_ge_le_lintegral hm _).trans_eq (setMoment s)

/-- A family of at most B directed paths of length ≤ L has a uniform Chernoff bound. -/
theorem family_markov {N K : ℕ} (F : Finset (Finset (Fin K × Fin (N+1))))
    (L : ℕ) (hl : ∀ s ∈ F, s.card ≤ L) (t : ℝ) :
    ENNReal.ofReal (Real.exp (t/2)) *
      tapeLaw N K (⋃ s ∈ F, {ω | t ≤ ∑ i ∈ s, max 0 (ω i)}) ≤ F.card * (2:ℝ≥0∞)^L := by
  calc
    _ ≤ ENNReal.ofReal (Real.exp (t/2)) *
        ∑ s ∈ F, tapeLaw N K {ω | t ≤ ∑ i ∈ s, max 0 (ω i)} :=
      mul_le_mul_of_nonneg_left (measure_biUnion_finset_le _ _) (by positivity)
    _ = ∑ s ∈ F, ENNReal.ofReal (Real.exp (t/2)) *
        tapeLaw N K {ω | t ≤ ∑ i ∈ s, max 0 (ω i)} := Finset.mul_sum ..
    _ ≤ ∑ _s ∈ F, (2:ℝ≥0∞)^L := Finset.sum_le_sum fun s hs =>
      (path_markov s t).trans (pow_le_pow_right₀ (by norm_num) (hl s hs))
    _ = _ := by simp [nsmul_eq_mul]

end TasepPathTail
end

-- Source module RectangleTail
section
open OMA.S_mo_463426 MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TasepPathTail

/-- Vertex sets of up-right paths in a rectangle; both endpoints are counted. -/
def rectanglePaths : ℕ → ℕ → Finset (Finset (ℕ × ℕ))
  | 0, 0 => {{(0,0)}}
  | i+1, 0 => (rectanglePaths i 0).image (insert (i+1,0))
  | 0, j+1 => (rectanglePaths 0 j).image (insert (0,j+1))
  | i+1, j+1 => ((rectanglePaths i (j+1)) ∪ (rectanglePaths (i+1) j)).image (insert (i+1,j+1))
termination_by i j => i+j

/-- Counting every up/right choice separately gives this simple upper bound. -/
theorem rectangle_count (i j : ℕ) : (rectanglePaths i j).card ≤ 2^(i+j) := by
  induction i, j using rectanglePaths.induct with
  | case1 => simp [rectanglePaths]
  | case2 i hi =>
    rw [rectanglePaths]
    exact Finset.card_image_le.trans (hi.trans (by simp [pow_succ]))
  | case3 j hj =>
    rw [rectanglePaths]
    exact Finset.card_image_le.trans (hj.trans (by simp [pow_succ]))
  | case4 i j hi hj =>
    rw [rectanglePaths]
    apply Finset.card_image_le.trans
    apply (Finset.card_union_le _ _).trans
    refine (Nat.add_le_add hi hj).trans ?_
    have h : i+1+j = i+(j+1) := by omega
    rw [h, show (i+1)+(j+1) = (i+(j+1))+1 by omega, pow_succ]
    omega

/-- A path can include at most one vertex of each possible rank `i+j`. -/
theorem rectangle_length {i j : ℕ} {s : Finset (ℕ×ℕ)} (hs : s ∈ rectanglePaths i j) :
    s.card ≤ i+j+1 := by
  induction i, j using rectanglePaths.induct generalizing s with
  | case1 => simp [rectanglePaths] at hs; simp [hs]
  | case2 i hi =>
    rw [rectanglePaths, Finset.mem_image] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    exact (Finset.card_insert_le _ _).trans (by have := hi hu; omega)
  | case3 j hj =>
    rw [rectanglePaths, Finset.mem_image] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    exact (Finset.card_insert_le _ _).trans (by have := hj hu; omega)
  | case4 i j hi hj =>
    rw [rectanglePaths, Finset.mem_image] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    apply (Finset.card_insert_le _ _).trans
    rcases Finset.mem_union.mp hu with h | h
    · have := hi h; omega
    · have := hj h; omega

/-- Probability bound for all northeast path sums in a finite rectangle of
unit exponential clocks. Use an encoding injective on the rectangle when its
cells are identified with distinct particle/hole pairs. -/
theorem rectangular_tail {N K : ℕ} (i j : ℕ)
    (e : ℕ×ℕ → Fin K × Fin (N+1)) (t : ℝ) :
    ENNReal.ofReal (Real.exp (t/2)) *
      tapeLaw N K (⋃ s ∈ (rectanglePaths i j).image (fun r => r.image e),
          {ω | t ≤ ∑ v ∈ s, max 0 (ω v)}) ≤ (2:ℝ≥0∞)^(2*(i+j)+1) := by
  let F := (rectanglePaths i j).image (fun r => r.image e)
  have hl (s : Finset (Fin K × Fin (N+1))) (hs : s ∈ F) : s.card ≤ i+j+1 := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.card_image_le.trans (rectangle_length hr)
  have hc : F.card ≤ 2^(i+j) := Finset.card_image_le.trans (rectangle_count i j)
  have hcast : (F.card : ℝ≥0∞) ≤ (2:ℝ≥0∞)^(i+j) := by exact_mod_cast hc
  apply (family_markov F (i+j+1) hl t).trans
  calc
    _ ≤ (2:ℝ≥0∞)^(i+j)*(2:ℝ≥0∞)^(i+j+1) := mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

end TasepPathTail
end

-- Source module RectangleLPP
section
open OMA.S_mo_463426 MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TasepPathTail

/-- Standard corner-growth recursion for a rectangle of independent service clocks. -/
noncomputable def passage (w : ℕ × ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => w (0,0)
  | i+1, 0 => passage w i 0 + w (i+1,0)
  | 0, j+1 => passage w 0 j + w (0,j+1)
  | i+1, j+1 => max (passage w i (j+1)) (passage w (i+1) j) + w (i+1,j+1)
termination_by i j => i+j

private theorem bundled_RectangleLPP_within {i j : ℕ} {s : Finset (ℕ×ℕ)} (hs : s ∈ rectanglePaths i j)
    {v : ℕ × ℕ} (hv : v ∈ s) : v.1 ≤ i ∧ v.2 ≤ j := by
  induction i, j using rectanglePaths.induct generalizing s v with
  | case1 => simp [rectanglePaths] at hs; simp_all
  | case2 i hi =>
    rw [rectanglePaths, Finset.mem_image] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    rcases Finset.mem_insert.mp hv with rfl | h
    · simp
    · have := hi hu h; omega
  | case3 j hj =>
    rw [rectanglePaths, Finset.mem_image] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    rcases Finset.mem_insert.mp hv with rfl | h
    · simp
    · have := hj hu h; omega
  | case4 i j hi hj =>
    rw [rectanglePaths, Finset.mem_image] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    rcases Finset.mem_insert.mp hv with rfl | h
    · simp
    · rcases Finset.mem_union.mp hu with h₁ | h₂
      · have := hi h₁ h; omega
      · have := hj h₂ h; omega

/-- The value of the recursive last-passage time is realized by a simple up-right path. -/
theorem attains_passage (w : ℕ × ℕ → ℝ) (i j : ℕ) :
    ∃ s ∈ rectanglePaths i j, passage w i j = ∑ v ∈ s, w v := by
  induction i, j using rectanglePaths.induct with
  | case1 => exact ⟨{(0,0)}, by simp [rectanglePaths], by simp [passage]⟩
  | case2 i hi =>
    obtain ⟨s, hs, he⟩ := hi
    have hnew : (i+1,0) ∉ s := fun h => by have := (bundled_RectangleLPP_within hs h).1; omega
    exact ⟨insert (i+1,0) s, by rw [rectanglePaths]; exact Finset.mem_image_of_mem _ hs,
      by rw [passage, he, Finset.sum_insert hnew, add_comm]⟩
  | case3 j hj =>
    obtain ⟨s, hs, he⟩ := hj
    have hnew : (0,j+1) ∉ s := fun h => by have := (bundled_RectangleLPP_within hs h).2; omega
    exact ⟨insert (0,j+1) s, by rw [rectanglePaths]; exact Finset.mem_image_of_mem _ hs,
      by rw [passage, he, Finset.sum_insert hnew, add_comm]⟩
  | case4 i j hi hj =>
    by_cases h : passage w (i+1) j ≤ passage w i (j+1)
    · obtain ⟨s, hs, he⟩ := hi
      have hnew : (i+1,j+1) ∉ s := fun h => by have := (bundled_RectangleLPP_within hs h).1; omega
      exact ⟨insert (i+1,j+1) s, by rw [rectanglePaths]; exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hs),
        by rw [passage, max_eq_left h, he, Finset.sum_insert hnew, add_comm]⟩
    · obtain ⟨s, hs, he⟩ := hj
      have hnew : (i+1,j+1) ∉ s := fun h => by have := (bundled_RectangleLPP_within hs h).2; omega
      exact ⟨insert (i+1,j+1) s, by rw [rectanglePaths]; exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ hs),
        by rw [passage, max_eq_right (le_of_not_ge h), he, Finset.sum_insert hnew, add_comm]⟩

/-- For every injective placement of the rectangle in the physical exponential
tape, bound the last-passage recursion itself by a finite exponential tail. -/
theorem passage_tail {N K : ℕ} (i j : ℕ)
    (e : ℕ × ℕ → Fin K × Fin (N+1))
    (he : Set.InjOn e {v : ℕ×ℕ | v.1 ≤ i ∧ v.2 ≤ j}) (t : ℝ) :
    ENNReal.ofReal (Real.exp (t/2)) *
        tapeLaw N K {ω | t ≤ passage (fun v => max 0 (ω (e v))) i j} ≤
      (2:ℝ≥0∞)^(2*(i+j)+1) := by
  apply le_trans _ (rectangular_tail i j e t)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply measure_mono
  intro ω hω
  obtain ⟨s, hs, hmax⟩ := attains_passage (fun v => max 0 (ω (e v))) i j
  apply Set.mem_iUnion₂.mpr
  refine ⟨s.image e, Finset.mem_image_of_mem _ hs, ?_⟩
  change t ≤ ∑ v ∈ s.image e, max 0 (ω v)
  rw [Finset.sum_image (fun a ha b hb hab => he (bundled_RectangleLPP_within hs ha) (bundled_RectangleLPP_within hs hb) hab)]
  exact (show t ≤ passage (fun v => max 0 (ω (e v))) i j from hω).trans_eq hmax

end TasepPathTail
end

-- Source module StationaryBalance
section
/-! For the OPEN TASEP at unit entry and exit rates, the following finite-word
matrix-product weights really satisfy the exact master equation, configuration
by configuration. A `true` bit is occupied. No stochastic hypothesis is used. -/
namespace TasepStationary

/-- Coefficient of the basis vector at height h in X_word |0>, where
D = I+U and E = I+Uᵀ are the usual open TASEP matrices. -/
def coeff : List Bool → ℕ → ℤ
  | [], h => if h = 0 then 1 else 0
  | true :: vs, h => coeff vs h + coeff vs (h+1)
  | false :: vs, 0 => coeff vs 0
  | false :: vs, h+1 => coeff vs (h+1) + coeff vs h

def weight (vs : List Bool) : ℤ := coeff vs 0

theorem coeff_nonneg (vs : List Bool) (h : ℕ) : 0 ≤ coeff vs h := by
  induction vs generalizing h with
  | nil => simp only [coeff]; split <;> decide
  | cons a vs ih => cases a <;> cases h <;> simp only [coeff] <;> first | exact ih _ | exact add_nonneg (ih _) (ih _)

theorem weight_positive (vs : List Bool) : 0 < weight vs := by
  unfold weight
  induction vs with
  | nil => simp [coeff]
  | cons a vs ih => cases a <;> simp only [coeff] <;> linarith [coeff_nonneg vs 1]

private theorem bundled_StationaryBalance_prefix_linear (p u v w : List Bool)
    (he : ∀ k, coeff u k = coeff v k + coeff w k) (k : ℕ) :
    coeff (p++u) k = coeff (p++v) k + coeff (p++w) k := by
  induction p generalizing k with
  | nil => exact he k
  | cons a p ih =>
    cases a <;> cases k <;> simp only [List.cons_append, coeff] <;> simp_rw [ih] <;> ring

private theorem bundled_StationaryBalance_prefix_eq (p u v : List Bool)
    (he : ∀ k, coeff u k = coeff v k) (k : ℕ) : coeff (p++u) k = coeff (p++v) k := by
  induction p generalizing k with
  | nil => exact he k
  | cons a p ih => cases a <;> cases k <;> simp only [List.cons_append, coeff] <;> simp_rw [ih]

/-- An occupied–empty adjacent pair has total contraction D E = D+E. -/
theorem pair_contract (p s : List Bool) : weight (p++true::false::s) =
    weight (p++true::s) + weight (p++false::s) := by
  apply bundled_StationaryBalance_prefix_linear
  intro k
  cases k <;> simp only [coeff] <;> ring

@[simp] theorem inlet_weight (s : List Bool) : weight (false::s) = weight s := rfl

@[simp] theorem outlet_weight (p : List Bool) : weight (p++[true]) = weight p := by
  have h := bundled_StationaryBalance_prefix_eq p [true] [] (by intro k; simp [coeff]) 0
  simpa only [weight, List.append_nil] using h

def signBit (a : Bool) : ℤ := if a then -1 else 1

/-- Incoming minus outgoing master-equation current at an internal bond. -/
def bondFlux (p : List Bool) : Bool → Bool → List Bool → ℤ
  | false, true, s => weight (p++true::false::s)
  | true, false, s => -weight (p++true::false::s)
  | _, _, _ => 0

private theorem bundled_StationaryBalance_divergence (p : List Bool) (a b : Bool) (s : List Bool) :
    bondFlux p a b s = signBit a * weight (p++b::s) - signBit b * weight ((p++[a])++s) := by
  cases a <;> cases b <;> simp [bondFlux, signBit, pair_contract, List.append_assoc]
  ring

/-- Sum over all physical internal moves in the word. -/
def interior (p : List Bool) (a : Bool) : List Bool → ℤ
  | [] => 0
  | b::s => bondFlux p a b s + interior (p++[a]) b s

/-- The exit contribution, with the occupied predecessor used for inflow. -/
def outlet (p : List Bool) (a : Bool) : List Bool → ℤ
  | [] => if a then -weight (p++[true]) else weight (p++[true])
  | b::s => outlet (p++[a]) b s

def inlet (a : Bool) (s : List Bool) : ℤ :=
  if a then weight (false::s) else -weight (false::s)

private theorem bundled_StationaryBalance_telescopes (p : List Bool) (a : Bool) (s : List Bool) :
    interior p a s + outlet p a s = signBit a * weight (p++s) := by
  induction s generalizing p a with
  | nil => cases a <;> simp [interior, outlet, signBit]
  | cons b s ih => rw [interior, outlet, add_assoc, ih, bundled_StationaryBalance_divergence]; ring

/-- At every state, incoming total stationary weight equals outgoing total
weight for independently rate-one active inlet, internal and outlet clocks. -/
theorem master_balance (a : Bool) (s : List Bool) :
    inlet a s + interior [] a s + outlet [] a s = 0 := by
  rw [add_assoc, bundled_StationaryBalance_telescopes]
  cases a <;> simp [inlet, signBit]

end TasepStationary
end

-- Source module PrefixKernel
section
/- The transfer matrix in the unit-rate open TASEP is tridiagonal with
diagonal 2 and first off-diagonals 1. Heights are nonnegative integers. -/
namespace TASEPTransfer

def kernel : ℕ → ℕ → ℝ
  | 0, h => if h = 0 then 1 else 0
  | t+1, 0 => 2 * kernel t 0 + kernel t 1
  | t+1, h+1 => kernel t h + 2 * kernel t (h+1) + kernel t (h+2)

private noncomputable def bundled_PrefixKernel_down (h : ℕ) : ℝ := (h : ℝ) / ((h : ℝ)+1)

private lemma bundled_PrefixKernel_down_nonneg (h : ℕ) : 0 ≤ bundled_PrefixKernel_down h := by unfold bundled_PrefixKernel_down; positivity
private lemma bundled_PrefixKernel_down_le_one (h : ℕ) : bundled_PrefixKernel_down h ≤ 1 := by
  unfold bundled_PrefixKernel_down
  apply (div_le_one (by positivity)).mpr
  linarith

private noncomputable def bundled_PrefixKernel_step (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  4*f h + bundled_PrefixKernel_down h*(f (h-1)-f h) - (2-bundled_PrefixKernel_down h)*(f h-f (h+1))

private lemma bundled_PrefixKernel_antitone_step {f : ℕ → ℝ} (hf : Antitone f) : Antitone (bundled_PrefixKernel_step f) := by
  apply antitone_nat_of_succ_le
  intro h
  have hu : 0 ≤ 2 - bundled_PrefixKernel_down (h+1) := by linarith [bundled_PrefixKernel_down_le_one (h+1)]
  have hm : 0 ≤ 2 + bundled_PrefixKernel_down h - bundled_PrefixKernel_down (h+1) := by linarith [bundled_PrefixKernel_down_nonneg h, bundled_PrefixKernel_down_le_one (h+1)]
  have L := mul_nonneg (bundled_PrefixKernel_down_nonneg h) (sub_nonneg.mpr (hf (Nat.sub_le h 1)))
  have M := mul_nonneg hm (sub_nonneg.mpr (hf (Nat.le_succ h)))
  have U := mul_nonneg hu (sub_nonneg.mpr (hf (Nat.le_succ (h+1))))
  simp only [bundled_PrefixKernel_step, Nat.add_sub_cancel] 
  linarith

private noncomputable def bundled_PrefixKernel_normalized : ℕ → ℕ → ℝ
  | 0 => fun h => if h = 0 then 1 else 0
  | t+1 => bundled_PrefixKernel_step (bundled_PrefixKernel_normalized t)

private lemma bundled_PrefixKernel_normalized_antitone (t : ℕ) : Antitone (bundled_PrefixKernel_normalized t) := by
  induction t with
  | zero =>
    apply antitone_nat_of_succ_le
    intro h
    simp [bundled_PrefixKernel_normalized]
    split <;> norm_num
  | succ t ih => exact bundled_PrefixKernel_antitone_step ih

private lemma bundled_PrefixKernel_normalized_coefficient (t h : ℕ) :
    kernel t h = ((h : ℝ)+1)*bundled_PrefixKernel_normalized t h := by
  induction t generalizing h with
  | zero =>
    cases h <;> simp [kernel, bundled_PrefixKernel_normalized]
  | succ t ih =>
    cases h with
    | zero =>
      simp [kernel, bundled_PrefixKernel_normalized, bundled_PrefixKernel_step, bundled_PrefixKernel_down, ih]
      ring
    | succ h =>
      simp only [kernel, ih, bundled_PrefixKernel_normalized, bundled_PrefixKernel_step, bundled_PrefixKernel_down, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      field_simp
      ring

/-- Every half-line tridiagonal kernel coefficient is controlled by its
height-zero return coefficient, uniformly in the number of steps. -/
theorem kernel_bound (t h : ℕ) : kernel t h ≤ ((h : ℝ)+1)*kernel t 0 := by
  rw [bundled_PrefixKernel_normalized_coefficient t h, bundled_PrefixKernel_normalized_coefficient t 0]
  simp only [Nat.cast_zero, zero_add, one_mul]
  exact mul_le_mul_of_nonneg_left (bundled_PrefixKernel_normalized_antitone t (Nat.zero_le h)) (by positivity)

end TASEPTransfer
end

-- Source module StationaryPrefix
section
/-! Cylinder probabilities for the unit-rate open exclusion process. For any
front word the weight is summed over every possible continuation. -/
namespace TASEPStationaryPrefix

open TasepStationary TASEPTransfer

/-- Sum over all binary words of a specified length, once per configuration. -/
def sumWords : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => sumWords n (fun w => f (true::w)) + sumWords n (fun w => f (false::w))

theorem sumWords_add (n : ℕ) (f g : List Bool → ℝ) :
    sumWords n (fun w => f w + g w) = sumWords n f + sumWords n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords]
    rw [ih (fun w => f (true::w)) (fun w => g (true::w)),
      ih (fun w => f (false::w)) (fun w => g (false::w))]
    ring

theorem sumWords_nonneg (n : ℕ) {f : List Bool → ℝ} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ sumWords n f := by
  induction n generalizing f with
  | zero => exact hf []
  | succ n ih => exact add_nonneg (ih fun w => hf (true::w)) (ih fun w => hf (false::w))

theorem sum_coeff (t h : ℕ) :
    sumWords t (fun w => (coeff w h : ℝ)) = kernel t h := by
  induction t generalizing h with
  | zero => cases h <;> simp [sumWords, coeff, kernel]
  | succ t ih =>
    cases h with
    | zero =>
      simp only [sumWords, coeff, Int.cast_add, sumWords_add, ih, kernel]
      ring
    | succ h =>
      simp only [sumWords, coeff, Int.cast_add, sumWords_add, ih, kernel]
      ring

theorem kernel_nonneg (t h : ℕ) : 0 ≤ kernel t h := by
  rw [← sum_coeff]
  apply sumWords_nonneg
  intro w
  exact_mod_cast coeff_nonneg w h

theorem kernel_return_pos (t : ℕ) : 0 < kernel t 0 := by
  induction t with
  | zero => norm_num [kernel]
  | succ t ih => simpa only [kernel] using
      (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ) < 2) ih) (kernel_nonneg t 1))

/-- Entrywise comparison of two successive kernel columns. The base
comparison is at times three and four, after which the positive transfer
operator preserves it. -/
private theorem bundled_StationaryPrefix_kernel_growth_from_three (s h : ℕ) :
    3 * kernel (s+3) h ≤ kernel (s+4) h := by
  induction s generalizing h with
  | zero =>
    rcases h with _|_|_|_|_|h <;> norm_num [kernel]
  | succ s ih =>
    cases h with
    | zero =>
      change 3*(2*kernel (s+3) 0 + kernel (s+3) 1) ≤ 2*kernel (s+4) 0 + kernel (s+4) 1
      linarith [ih 0, ih 1]
    | succ h =>
      change 3*(kernel (s+3) h + 2*kernel (s+3) (h+1) + kernel (s+3) (h+2)) ≤
        kernel (s+4) h + 2*kernel (s+4) (h+1) + kernel (s+4) (h+2)
      linarith [ih h, ih (h+1), ih (h+2)]

theorem partition_growth (t m : ℕ) (ht : 3 ≤ t) :
    (3:ℝ)^m * kernel t 0 ≤ kernel (t+m) 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := bundled_StationaryPrefix_kernel_growth_from_three (t+m-3) 0
    have hs : t+m-3+3 = t+m := by omega
    have hs' : t+m-3+4 = t+m+1 := by omega
    rw [hs, hs'] at hstep
    calc
      _ = 3 * ((3:ℝ)^m * kernel t 0) := by rw [pow_succ]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 3)).trans hstep

/-- Sum of the true stationary weights with a prescribed word at the inlet
and any configuration on the remaining t sites. -/
def prefixWeight (w : List Bool) (t : ℕ) : ℝ :=
  sumWords t fun v => (weight (w++v) : ℝ)

private theorem bundled_StationaryPrefix_prefix_coeff_le (w : List Bool) (t h : ℕ) :
    sumWords t (fun v => (coeff (w++v) h : ℝ)) ≤
    (2:ℝ)^w.length * ((h : ℝ) + (w.length : ℝ) + 1) * kernel t 0 := by
  induction w generalizing h with
  | nil => simpa [sum_coeff] using kernel_bound t h
  | cons a w ih =>
    let M := (2:ℝ)^w.length * ((h:ℝ)+1+(w.length:ℝ)+1) * kernel t 0
    have hK := kernel_nonneg t 0
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have lift (k : ℕ) (hk : k ≤ h+1) :
        sumWords t (fun v => (coeff (w++v) k : ℝ)) ≤ M := by
      apply (ih k).trans
      dsimp [M]
      apply mul_le_mul_of_nonneg_right _ hK
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hkr : (k:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast hk
      linarith
    have hb : sumWords t (fun v => (coeff ((a::w)++v) h : ℝ)) ≤ M+M := by
      cases a with
      | true =>
        simp only [List.cons_append, coeff, Int.cast_add, sumWords_add]
        exact add_le_add (lift h (Nat.le_succ h)) (lift (h+1) le_rfl)
      | false =>
        cases h with
        | zero =>
          exact (lift 0 (by omega)).trans (le_add_of_nonneg_right hM)
        | succ h =>
          simp only [List.cons_append, coeff, Int.cast_add, sumWords_add]
          exact add_le_add (lift (h+1) (by omega)) (lift h (by omega))
    calc
      _ ≤ M+M := hb
      _ = _ := by dsimp [M]; push_cast; rw [pow_succ]; ring

theorem prefix_weight_bound (w : List Bool) (t : ℕ) (ht : 3 ≤ t) :
    (3:ℝ)^w.length * prefixWeight w t ≤
      (2:ℝ)^w.length * ((w.length : ℝ)+1) * kernel (t+w.length) 0 := by
  have h := bundled_StationaryPrefix_prefix_coeff_le w t 0
  simp only [Nat.cast_zero, zero_add] at h
  calc
    _ ≤ (3:ℝ)^w.length * ((2:ℝ)^w.length * ((w.length:ℝ)+1) * kernel t 0) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2:ℝ)^w.length * ((w.length:ℝ)+1) * ((3:ℝ)^w.length * kernel t 0) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (partition_growth t w.length ht) (by positivity)

/-- Conditioning on a vacant inlet removes its symbol exactly from each
stationary word. This is the finite-volume law sampled just before entry. -/
theorem vacant_prefix_weight (w : List Bool) (t : ℕ) :
    prefixWeight (false::w) t = prefixWeight w t := rfl

end TASEPStationaryPrefix
end

-- Source module FewHoles
section
/-! Uniform exponential suppression of too few holes in an entrance segment.
The condition on the vacant first site is exact for the finite stationary law
at unit inlet and outlet rates. -/
namespace TASEPStationaryPrefix

open TasepStationary TASEPTransfer Filter Topology

theorem sumWords_mono_length (m : ℕ) (f g : List Bool → ℝ)
    (hfg : ∀ w, w.length = m → f w ≤ g w) : sumWords m f ≤ sumWords m g := by
  induction m generalizing f g with
  | zero => exact hfg [] rfl
  | succ n ih =>
    apply add_le_add
    · exact ih _ _ (fun w hw => hfg (true::w) (by simpa using hw))
    · exact ih _ _ (fun w hw => hfg (false::w) (by simpa using hw))

theorem sumWords_scale (n : ℕ) (a : ℝ) (f : List Bool → ℝ) :
    sumWords n (fun w => a * f w) = a * sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords]
    rw [ih (fun w => f (true::w)), ih (fun w => f (false::w)), mul_add]

def holes : List Bool → ℕ
  | [] => 0
  | true::w => holes w
  | false::w => holes w + 1

theorem hole_generating_function (m : ℕ) (z : ℝ) :
    sumWords m (fun w => z^holes w) = (1+z)^m := by
  induction m with
  | zero => simp [sumWords, holes]
  | succ m ih =>
    change (sumWords m fun w => z ^ holes w) +
      (sumWords m fun w => z ^ (holes w+1)) = (1+z)^(m+1)
    simp_rw [pow_succ, mul_comm _ z]
    rw [sumWords_scale, ih]
    ring

theorem sumWords_concat (m t : ℕ) (f : List Bool → ℝ) :
    sumWords m (fun w => sumWords t (fun v => f (w++v))) = sumWords (m+t) f := by
  induction m generalizing f with
  | zero => simp [sumWords]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [sumWords, List.cons_append]
    rw [ih (fun v => f (true::v)), ih (fun v => f (false::v))]

theorem empty_weight (t : ℕ) : prefixWeight [] t = kernel t 0 := by
  simpa [prefixWeight, weight] using sum_coeff t 0

/-- Conditional probability of the next word w, given a vacant first site,
using the unnormalised configuration weights of the actual stationary chain. -/
noncomputable def conditionalVacantPrefix (w : List Bool) (t : ℕ) : ℝ :=
  prefixWeight (false :: w) t / prefixWeight [false] (t+w.length)

/-- The law used in the bound is normalized over every entrance cylinder. -/
theorem conditional_total_one (m t : ℕ) :
    sumWords m (fun w => conditionalVacantPrefix w t) = 1 := by
  have eqv (w : List Bool) (hw : w.length = m) :
      conditionalVacantPrefix w t = (kernel (t+m) 0)⁻¹ * prefixWeight w t := by
    rw [conditionalVacantPrefix, vacant_prefix_weight, vacant_prefix_weight, empty_weight,
      hw, div_eq_mul_inv, mul_comm]
  calc
    _ = sumWords m (fun w => (kernel (t+m) 0)⁻¹ * prefixWeight w t) := by
      apply le_antisymm
      · exact sumWords_mono_length _ _ _ (fun w hw => (eqv w hw).le)
      · exact sumWords_mono_length _ _ _ (fun w hw => (eqv w hw).ge)
    _ = (kernel (t+m) 0)⁻¹ * sumWords (m+t) (fun w => (weight w : ℝ)) := by
      rw [sumWords_scale]
      congr 1
      exact sumWords_concat m t (fun w => (weight w : ℝ))
    _ = 1 := by
      change (kernel (t+m) 0)⁻¹ * sumWords (m+t) (fun w => (coeff w 0 : ℝ)) = 1
      rw [sum_coeff, Nat.add_comm m t, inv_mul_cancel₀ (ne_of_gt (kernel_return_pos _))]

theorem conditional_cylinder_le (w : List Bool) (t : ℕ) (ht : 3 ≤ t) :
    conditionalVacantPrefix w t ≤ ((w.length : ℝ)+1) * (2/3:ℝ)^w.length := by
  rw [conditionalVacantPrefix, vacant_prefix_weight, vacant_prefix_weight, empty_weight,
    div_le_iff₀ (kernel_return_pos _)]
  have h := prefix_weight_bound w t ht
  calc
    _ ≤ (2:ℝ)^w.length * ((w.length:ℝ)+1) * kernel (t+w.length) 0 / (3:ℝ)^w.length :=
      (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (prefixWeight w t)] using h)
    _ = _ := by rw [div_pow]; ring

/-- Number of holes at most j in the m sites immediately after the vacant
inlet. There are t sites beyond the observed window. -/
noncomputable def fewHoles (m t j : ℕ) : ℝ :=
  sumWords m fun w => if holes w ≤ j then conditionalVacantPrefix w t else 0

theorem fewHoles_general (m t j : ℕ) (ht : 3 ≤ t) :
    fewHoles m t j ≤ ((m:ℝ)+1) * (4:ℝ)^j * (5/6:ℝ)^m := by
  let B := ((m:ℝ)+1) * (2/3:ℝ)^m
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have pointwise (w : List Bool) (hw : w.length = m) :
      (if holes w ≤ j then conditionalVacantPrefix w t else 0) ≤
        (B * 4^j) * (1/4:ℝ)^holes w := by
    split
    next hh =>
      have h₁ := conditional_cylinder_le w t ht
      rw [hw] at h₁
      have hpow : 1 ≤ (4:ℝ)^j * (1/4:ℝ)^holes w := by
        calc
          (1:ℝ) = (4:ℝ)^holes w * (1/4:ℝ)^holes w := by rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hh) (by positivity)
      exact h₁.trans (by simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hpow hB)
    next => positivity
  calc
    fewHoles m t j ≤ sumWords m (fun w => (B * 4^j) * (1/4:ℝ)^holes w) :=
      sumWords_mono_length _ _ _ pointwise
    _ = (B * 4^j) * (1+1/4:ℝ)^m := by rw [sumWords_scale, hole_generating_function]
    _ = _ := by
      have he : (5/6:ℝ) = (2/3) * (1+1/4) := by norm_num
      rw [he, mul_pow]
      dsimp [B]
      ring

/-- A length-10j entrance window with at most j holes has exponentially
small probability, uniformly in all remaining chain lengths t≥3. -/
theorem fewHoles_exponential (j t : ℕ) (ht : 3 ≤ t) :
    fewHoles (10*j) t j ≤ ((10*j:ℕ)+1 : ℝ) * (2/3:ℝ)^j := by
  refine (fewHoles_general (10*j) t j ht).trans ?_
  rw [pow_mul, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by norm_num) j

/-- The bound tends to zero uniformly in the unobserved part of the chain. -/
theorem fewHoles_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ t ≥ 3, fewHoles (10*j) t j < ε := by
  have hlin := tendsto_self_mul_const_pow_of_lt_one (r := (2/3:ℝ)) (by norm_num) (by norm_num)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2/3:ℝ)) (by norm_num) (by norm_num)
  have hten : Tendsto (fun _ : ℕ => (10:ℝ)) atTop (𝓝 10) := tendsto_const_nhds
  have hsum : Tendsto (fun j : ℕ => 10 * ((j:ℝ) * (2/3:ℝ)^j) + (2/3:ℝ)^j)
      atTop (𝓝 0) := by simpa using (hten.mul hlin).add hpow
  have lim : Tendsto (fun j : ℕ => ((10*j:ℕ)+1:ℝ) * (2/3:ℝ)^j) atTop (𝓝 0) := by
    apply hsum.congr'
    apply Filter.Eventually.of_forall
    intro j
    push_cast
    ring
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 lim).2 ε hε)
  exact ⟨J, fun j hj t ht => (fewHoles_exponential j t ht).trans_lt (hJ j hj)⟩

end TASEPStationaryPrefix
end

-- Source module WindowPassage
section
/-!
# A sealed exclusion window in physical bond coordinates

Sites start at zero and move only to the right. The tagged particle is at site
zero; the Boolean word to its right records occupied (true) and vacant (false)
sites. Particles are numbered from right to left. Bond b connects sites b and
b+1. An independent service time may be attached to each (particle, bond).
The deterministic statements below apply to every nonnegative service array.
-/
namespace TasepWindow
open TasepPathTail

def particles : List Bool → ℕ
  | [] => 0
  | true :: w => particles w + 1
  | false :: w => particles w

theorem particles_add_holes (w : List Bool) :
    particles w + TASEPStationaryPrefix.holes w = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp [particles, TASEPStationaryPrefix.holes] <;> omega

/-- The site of the k-th occupied letter, numbered from the left starting at
zero. Only values at k below the number of particles are used for a trajectory. -/
def leftSite : List Bool → ℕ → ℕ
  | [], k => k
  | true :: _, 0 => 0
  | true :: w, k+1 => leftSite w k + 1
  | false :: w, k => leftSite w k + 1

theorem index_le_leftSite (w : List Bool) (k : ℕ) : k ≤ leftSite w k := by
  induction w generalizing k with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | false => exact (ih k).trans (Nat.le_succ _)
    | true =>
      cases k with
      | zero => rfl
      | succ k => exact Nat.succ_le_succ (ih k)

theorem leftSite_occupied (w : List Bool) (k : ℕ) (hk : k < particles w) :
    w[leftSite w k]? = some true := by
  induction w generalizing k with
  | nil => simp [particles] at hk
  | cons c w ih =>
    cases c with
    | false => simpa [leftSite] using ih k hk
    | true =>
      cases k with
      | zero => rfl
      | succ k =>
        have ht : k < particles w := Nat.lt_of_succ_lt_succ hk
        simpa [leftSite] using ih k ht

/-- Right-indexed particle i may physically cross bond b exactly when it
still lies to the left of that bond and there is room for every particle to
its right after the move. The latter condition implements the sealed boundary. -/
def canCross (w : List Bool) (i b : ℕ) : Prop :=
  i ≤ particles w ∧ leftSite (true :: w) (particles w - i) ≤ b ∧ b+i < w.length

instance (w : List Bool) (i b : ℕ) : Decidable (canCross w i b) := by
  unfold canCross
  infer_instance

/-- A stopped row, initialized at the actual occupied site. Before a particle
crosses b, it must reach b and its immediate leader must clear b+1. Times outside
the set of real crossings are zero boundary data, and do not represent moves. -/
noncomputable def bondRow (w : List Bool) (i : ℕ) (lead delay : ℕ → ℝ) : ℕ → ℝ
  | 0 => if canCross w i 0 then max 0 (lead 1) + delay 0 else 0
  | b+1 => if canCross w i (b+1) then
        max (bondRow w i lead delay b) (lead (b+2)) + delay (b+1) else 0

noncomputable def clock (w : List Bool) (ξ : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => bondRow w 0 (fun _ => 0) (ξ 0)
  | i+1 => bondRow w (i+1) (clock w ξ i) (ξ (i+1))

/-- A genuine event is distinguished from the zero sentinels in the clock. -/
noncomputable def crossing (w : List Bool) (ξ : ℕ → ℕ → ℝ) (i b : ℕ) : Option ℝ :=
  if canCross w i b then some (clock w ξ i b) else none

theorem clock_eq_zero_of_not_canCross (w : List Bool) (ξ : ℕ → ℕ → ℝ) (i b : ℕ)
    (h : ¬ canCross w i b) : clock w ξ i b = 0 := by
  cases i <;> cases b <;> simp [clock, bondRow, h]

private theorem bundled_WindowPassage_passage_nonneg (z : ℕ × ℕ → ℝ) (hz : ∀ u, 0 ≤ z u) (i h : ℕ) :
    0 ≤ passage z i h := by
  induction i, h using rectanglePaths.induct with
  | case1 => simpa [passage] using hz (0,0)
  | case2 i ih => simpa only [passage] using add_nonneg ih (hz (i+1,0))
  | case3 h ih => simpa only [passage] using add_nonneg ih (hz (0,h+1))
  | case4 i h ih jh =>
    simpa only [passage] using add_nonneg (ih.trans (le_max_left _ _)) (hz (i+1,h+1))

/-- Packed coordinates for the same service array. The site changes by one
when either the hole index or the particle rank changes by one. -/
def coordinates (w : List Bool) (i h : ℕ) : ℕ := particles w - i + h

private theorem bundled_WindowPassage_base_previous (w : List Bool) (ξ : ℕ → ℕ → ℝ) (i b : ℕ)
    (hb : b < particles w - i) : clock w ξ i b = 0 := by
  apply clock_eq_zero_of_not_canCross
  intro h
  exact (Nat.not_lt_of_ge ((index_le_leftSite (true::w) _).trans h.2.1)) hb

/-- Separates the physical row recursion from the arithmetic of the rectangle. -/
private theorem bundled_WindowPassage_clock_step (w : List Bool) (ξ : ℕ → ℕ → ℝ) (i b : ℕ)
    (hc : canCross w i b) :
    clock w ξ i b =
      max (if b = 0 then 0 else clock w ξ i (b-1))
          (if i = 0 then 0 else clock w ξ (i-1) (b+1)) + ξ i b := by
  cases i <;> cases b <;> simp [clock, bondRow, hc]

/-- The physically stopped clock is dominated, cell by cell, by the completely
packed last-passage rectangle reading the same particle/bond waiting times. -/
theorem clock_le_passage (w : List Bool) (ξ : ℕ → ℕ → ℝ) (hξ : ∀ i b, 0 ≤ ξ i b)
    (i h : ℕ) (hi : i ≤ particles w) :
    clock w ξ i (coordinates w i h) ≤
      passage (fun u => ξ u.1 (coordinates w u.1 u.2)) i h := by
  let z : ℕ × ℕ → ℝ := fun u => ξ u.1 (coordinates w u.1 u.2)
  have hz : ∀ u, 0 ≤ z u := fun u => hξ _ _
  change clock w ξ i (coordinates w i h) ≤ passage z i h
  induction i, h using rectanglePaths.induct with
  | case1 =>
    by_cases hc : canCross w 0 (coordinates w 0 0)
    · rw [bundled_WindowPassage_clock_step w ξ 0 _ hc, passage]
      have hleft : (if coordinates w 0 0 = 0 then 0 else clock w ξ 0 (coordinates w 0 0 - 1)) = 0 := by
        split_ifs with he
        · rfl
        · apply bundled_WindowPassage_base_previous
          simp only [coordinates, Nat.sub_zero, Nat.add_zero] at he ⊢
          omega
      rw [hleft]
      simp [z]
    · rw [clock_eq_zero_of_not_canCross w ξ _ _ hc]
      exact bundled_WindowPassage_passage_nonneg z hz _ _
  | case2 i ih =>
    by_cases hc : canCross w (i+1) (coordinates w (i+1) 0)
    · rw [bundled_WindowPassage_clock_step w ξ _ _ hc, passage]
      have hleft : (if coordinates w (i+1) 0 = 0 then 0 else
          clock w ξ (i+1) (coordinates w (i+1) 0 - 1)) = 0 := by
        split_ifs with he
        · rfl
        · apply bundled_WindowPassage_base_previous
          simp only [coordinates, Nat.add_zero] at he ⊢
          omega
      rw [hleft]
      have hlead : coordinates w (i+1) 0 + 1 = coordinates w i 0 := by
        simp only [coordinates, Nat.add_zero]
        omega
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, hlead]
      apply add_le_add_left
      exact max_le (bundled_WindowPassage_passage_nonneg z hz _ _) (ih (by omega))
    · rw [clock_eq_zero_of_not_canCross w ξ _ _ hc]
      exact bundled_WindowPassage_passage_nonneg z hz _ _
  | case3 h ih =>
    by_cases hc : canCross w 0 (coordinates w 0 (h+1))
    · rw [bundled_WindowPassage_clock_step w ξ _ _ hc, passage]
      have hpred : coordinates w 0 (h+1)-1 = coordinates w 0 h := by
        simp [coordinates]
      have hp : coordinates w 0 (h+1) ≠ 0 := by simp [coordinates]
      simp only [hp, hpred, ↓reduceIte]
      apply add_le_add_left
      exact max_le (ih hi) (bundled_WindowPassage_passage_nonneg z hz _ _)
    · rw [clock_eq_zero_of_not_canCross w ξ _ _ hc]
      exact bundled_WindowPassage_passage_nonneg z hz _ _
  | case4 i h ih jh =>
    by_cases hc : canCross w (i+1) (coordinates w (i+1) (h+1))
    · rw [bundled_WindowPassage_clock_step w ξ _ _ hc, passage]
      have hpred : coordinates w (i+1) (h+1)-1 = coordinates w (i+1) h := by
        simp [coordinates]
      have hlead : coordinates w (i+1) (h+1)+1 = coordinates w i (h+1) := by
        simp only [coordinates]
        omega
      have hp : coordinates w (i+1) (h+1) ≠ 0 := by simp [coordinates]
      simp only [hp, if_false, Nat.add_one_ne_zero, Nat.add_sub_cancel, hpred, hlead]
      apply add_le_add_left
      exact max_le_max (jh hi) (ih (by omega)) |>.trans (le_of_eq (max_comm _ _))
    · rw [clock_eq_zero_of_not_canCross w ξ _ _ hc]
      exact bundled_WindowPassage_passage_nonneg z hz _ _

/-- The elapsed time until the leftmost particle has completed j moves. -/
noncomputable def tag (w : List Bool) (ξ : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else clock w ξ (particles w) (j-1)

theorem tagged_crossing (w : List Bool) (ξ : ℕ → ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hh : j ≤ TASEPStationaryPrefix.holes w) :
    crossing w ξ (particles w) (j-1) = some (tag w ξ j) := by
  have hc : canCross w (particles w) (j-1) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [leftSite]
    · have := particles_add_holes w
      omega
  simp [crossing, tag, hc, Nat.ne_of_gt hj]

theorem tag_le_passage (w : List Bool) (ξ : ℕ → ℕ → ℝ) (hξ : ∀ i b, 0 ≤ ξ i b)
    (j : ℕ) (hj : 0 < j) (_hh : j ≤ TASEPStationaryPrefix.holes w) :
    tag w ξ j ≤ passage (fun u => ξ u.1 (particles w - u.1 + u.2)) (particles w) (j-1) := by
  simpa [tag, Nat.ne_of_gt hj, coordinates] using
    clock_le_passage w ξ hξ (particles w) (j-1) (le_rfl)

end TasepWindow
end

-- Source module WindowPrefix
section
/-! The first j moves are determined by an entrance prefix containing j holes.
Extra particles at the far right shift particle labels, even though they do not
affect those moves. -/
namespace TasepWindow

theorem particles_append (w s : List Bool) : particles (w++s) = particles w + particles s := by
  induction w with
  | nil => simp [particles]
  | cons c w ih =>
    cases c <;> simp [particles, ih]
    omega

theorem leftSite_append_early (p s : List Bool) (k : ℕ) (hk : k < particles p) :
    leftSite (p++s) k = leftSite p k := by
  induction p generalizing k with
  | nil => simp [particles] at hk
  | cons c p ih =>
    cases c with
    | false => simp [leftSite, ih k hk]
    | true =>
      cases k with
      | zero => rfl
      | succ k =>
        have h : k < particles p := Nat.lt_of_succ_lt_succ hk
        simp [leftSite, ih k h]

theorem particles_replicate_false (t : ℕ) : particles (List.replicate t false) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [List.replicate_succ, particles] using ih

private theorem bundled_WindowPrefix_leftSite_append_late (p s : List Bool) (k : ℕ) (hk : particles p ≤ k) :
    p.length ≤ leftSite (p++s) k := by
  induction p generalizing k with
  | nil => simp
  | cons c p ih =>
    cases c with
    | false => exact Nat.succ_le_succ (ih k hk)
    | true =>
      cases k with
      | zero => simp [particles] at hk
      | succ k =>
        exact Nat.succ_le_succ (ih k (Nat.le_of_succ_le_succ hk))

private theorem bundled_WindowPrefix_canCross_append (w s : List Bool) (i b : ℕ)
    (hi : i ≤ particles w) (hb : b+i < w.length) :
    canCross (w++s) (particles s+i) b ↔ canCross w i b := by
  have hind : particles w + particles s - (particles s+i) = particles w-i := by omega
  have hstart := leftSite_append_early (true::w) s (particles w-i)
    (show particles w-i < particles (true::w) by simp [particles])
  have hps := particles_add_holes s
  simp only [canCross, particles_append, List.length_append, hind, List.cons_append] at hstart ⊢
  rw [hstart]
  omega

private theorem bundled_WindowPrefix_outside_leader (w s : List Bool) (ξ : ℕ → ℕ → ℝ) (b : ℕ)
    (hb : b < w.length) :
    (if particles s = 0 then 0 else clock (w++s) ξ (particles s-1) (b+1)) = 0 := by
  split_ifs with h
  · rfl
  · apply clock_eq_zero_of_not_canCross
    intro hcross
    have hsite := hcross.2.1
    have hidx : particles (w++s) - (particles s-1) = particles w+1 := by
      rw [particles_append]
      omega
    rw [hidx] at hsite
    have hfar := bundled_WindowPrefix_leftSite_append_late (true::w) s (particles w+1) (by rfl)
    change w.length+1 ≤ leftSite (true::(w++s)) (particles w+1) at hfar
    omega

theorem clock_of_canCross (w : List Bool) (ξ : ℕ → ℕ → ℝ) (i b : ℕ) (h : canCross w i b) :
    clock w ξ i b =
      max (if b = 0 then 0 else clock w ξ i (b-1))
          (if i = 0 then 0 else clock w ξ (i-1) (b+1)) + ξ i b := by
  cases i <;> cases b <;> simp [clock, bondRow, h]

/-- The complete space-time dependency cone of each indicated physical bond
lies in the finite prefix. The full and restricted clocks are pathwise equal. -/
theorem clock_append (w s : List Bool) (ξ : ℕ → ℕ → ℝ) (i b : ℕ)
    (hi : i ≤ particles w) (hb : b+i < w.length) :
    clock (w++s) ξ (particles s+i) b =
      clock w (fun r k => ξ (particles s+r) k) i b := by
  induction i using Nat.strong_induction_on generalizing b with
  | h i prior =>
    induction b using Nat.strong_induction_on with
    | h b same =>
      have hac := bundled_WindowPrefix_canCross_append w s i b hi hb
      by_cases hc : canCross w i b
      · rw [clock_of_canCross _ _ _ _ (hac.mpr hc), clock_of_canCross _ _ _ _ hc]
        have hself :
            (if b = 0 then 0 else clock (w++s) ξ (particles s+i) (b-1)) =
            (if b = 0 then 0 else clock w (fun r k => ξ (particles s+r) k) i (b-1)) := by
          by_cases h : b = 0
          · simp [h]
          · simp only [h, if_false]
            exact same (b-1) (by omega) (by omega)
        have hlead :
            (if particles s+i = 0 then 0 else clock (w++s) ξ (particles s+i-1) (b+1)) =
            (if i = 0 then 0 else clock w (fun r k => ξ (particles s+r) k) (i-1) (b+1)) := by
          by_cases h : i = 0
          · subst i
            simpa using bundled_WindowPrefix_outside_leader w s ξ b (by omega)
          · have hp : particles s+i ≠ 0 := by omega
            simp only [h, hp, if_false]
            rw [show particles s+i-1 = particles s+(i-1) by omega]
            exact prior (i-1) (by omega) (b+1) (by omega) (by omega)
        rw [hself, hlead]
      · rw [clock_eq_zero_of_not_canCross _ _ _ _ (fun h => hc (hac.mp h)),
            clock_eq_zero_of_not_canCross _ _ _ _ hc]

/-- The time for the newly admitted particle to make j true exclusion moves
does not change after attaching any occupied/vacant suffix. Waiting times on
the restricted prefix use the shifted right-to-left particle index. -/
theorem tag_append (w s : List Bool) (ξ : ℕ → ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hh : j ≤ TASEPStationaryPrefix.holes w) :
    tag (w++s) ξ j = tag w (fun r k => ξ (particles s+r) k) j := by
  simp only [tag, Nat.ne_of_gt hj, if_false, particles_append]
  rw [Nat.add_comm (particles w) (particles s)]
  apply clock_append w s ξ _ _ (le_rfl)
  have := particles_add_holes w
  omega

theorem holes_append_zeros (w : List Bool) (j : ℕ) :
    TASEPStationaryPrefix.holes (w ++ List.replicate j false) =
      TASEPStationaryPrefix.holes w+j := by
  induction w with
  | nil =>
    simp only [List.nil_append, TASEPStationaryPrefix.holes, Nat.zero_add]
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, TASEPStationaryPrefix.holes, ih]
  | cons c w ih =>
    cases c <;> simp [TASEPStationaryPrefix.holes, ih]
    omega

/-- Appending j actual empty sites makes the j-th move real for every starting
occupancy. This is the same sealed-window construction used for a short chain. -/
theorem tag_with_extra_holes (w : List Bool) (ξ : ℕ → ℕ → ℝ) (hξ : ∀ i b, 0 ≤ ξ i b)
    (j : ℕ) (hj : 0 < j) :
    let v := w ++ List.replicate j false
    crossing v ξ (particles v) (j-1) = some (tag v ξ j) ∧
      tag v ξ j ≤ TasepPathTail.passage
        (fun u => ξ u.1 (particles v - u.1 + u.2)) (particles v) (j-1) := by
  dsimp only
  have hh : j ≤ TASEPStationaryPrefix.holes (w ++ List.replicate j false) := by
    rw [holes_append_zeros]
    omega
  exact ⟨tagged_crossing _ _ _ hj hh, tag_le_passage _ _ hξ _ hj hh⟩

end TasepWindow
end

-- Source module OpenWindow
section
/-! The right boundary of an open finite segment permits unconstrained exit.
An extra row of empty sites implements a pathwise upper comparison, including
for the move across the actual outlet. -/
namespace TasepWindow

def openCanCross (w : List Bool) (i b : ℕ) : Prop :=
  i ≤ particles w ∧ leftSite (true::w) (particles w-i) ≤ b ∧ b ≤ w.length

instance (w : List Bool) (i b : ℕ) : Decidable (openCanCross w i b) := by
  unfold openCanCross
  infer_instance

noncomputable def openRow (w : List Bool) (i : ℕ) (lead delay : ℕ → ℝ) : ℕ → ℝ
  | 0 => if openCanCross w i 0 then
      max 0 (if 0 = w.length then 0 else lead 1) + delay 0 else 0
  | b+1 => if openCanCross w i (b+1) then
      max (openRow w i lead delay b) (if b+1 = w.length then 0 else lead (b+2)) +
        delay (b+1) else 0

noncomputable def openClock (w : List Bool) (ξ : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => openRow w 0 (fun _ => 0) (ξ 0)
  | i+1 => openRow w (i+1) (openClock w ξ i) (ξ (i+1))

noncomputable def openTag (w : List Bool) (ξ : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else openClock w ξ (particles w) (j-1)

private theorem bundled_OpenWindow_openClock_active (w : List Bool) (ξ : ℕ → ℕ → ℝ) (i b : ℕ)
    (h : openCanCross w i b) : openClock w ξ i b =
      max (if b = 0 then 0 else openClock w ξ i (b-1))
          (if b = w.length then 0 else if i = 0 then 0 else openClock w ξ (i-1) (b+1))
        + ξ i b := by
  cases i <;> cases b <;> simp [openClock, openRow, h]

private theorem bundled_OpenWindow_openClock_inactive (w : List Bool) (ξ : ℕ → ℕ → ℝ) (i b : ℕ)
    (h : ¬ openCanCross w i b) : openClock w ξ i b = 0 := by
  cases i <;> cases b <;> simp [openClock, openRow, h]

theorem clock_nonneg (w : List Bool) (ξ : ℕ → ℕ → ℝ) (hξ : ∀ i b, 0 ≤ ξ i b)
    (i b : ℕ) : 0 ≤ clock w ξ i b := by
  have hrow (i : ℕ) (lead : ℕ → ℝ) (k : ℕ) : 0 ≤ bondRow w i lead (ξ i) k := by
    induction k with
    | zero =>
      rw [bondRow]
      split
      · exact add_nonneg (le_max_left _ _) (hξ _ _)
      · exact le_rfl
    | succ k ih =>
      rw [bondRow]
      split
      · exact add_nonneg (ih.trans (le_max_left _ _)) (hξ _ _)
      · exact le_rfl
  cases i <;> exact hrow _ _ _

private theorem bundled_OpenWindow_physical_cone_induction (P : ℕ → ℕ → Prop)
    (step : ∀ i b, (0 < b → P i (b-1)) → (0 < i → P (i-1) (b+1)) → P i b)
    (i b : ℕ) : P i b := by
  induction i using Nat.strong_induction_on generalizing b with
  | h i prev =>
    induction b using Nat.strong_induction_on with
    | h b same =>
      exact step _ _ (fun hb => same _ (by omega)) (fun hi => prev _ (by omega) _)

private theorem bundled_OpenWindow_canCross_padding (w : List Bool) (q i b : ℕ) (hi : i ≤ particles w)
    (hb : b ≤ w.length) (hcone : b+i < w.length+q) :
    openCanCross w i b ↔ canCross (w ++ List.replicate q false) i b := by
  have hp : particles (w ++ List.replicate q false) = particles w := by
    simp [particles_append, particles_replicate_false]
  have hs := leftSite_append_early (true::w) (List.replicate q false) (particles w-i)
    (show particles w-i < particles (true::w) by simp [particles])
  simp only [List.cons_append] at hs
  simp only [openCanCross, canCross, hp, List.length_append, List.length_replicate, hs, hi, hb,
    hcone, and_true, true_and]

/-- Within the stated cone, a closed segment padded with q holes can only
delay a real open-boundary crossing. At the outlet the open particle has no
leader prerequisite, so its nonnegative comparison time may be discarded. -/
theorem openClock_le_padded (w : List Bool) (ξ : ℕ → ℕ → ℝ) (hξ : ∀ i b, 0 ≤ ξ i b)
    (q i b : ℕ) (hi : i ≤ particles w) (hb : b ≤ w.length) (hcone : b+i < w.length+q) :
    openClock w ξ i b ≤ clock (w ++ List.replicate q false) ξ i b := by
  revert hi hb hcone
  induction i, b using bundled_OpenWindow_physical_cone_induction with
  | step i b self leader =>
    intro hi hb hcone
    have hac := bundled_OpenWindow_canCross_padding w q i b hi hb hcone
    by_cases hc : openCanCross w i b
    · rw [bundled_OpenWindow_openClock_active _ _ _ _ hc, clock_of_canCross _ _ _ _ (hac.mp hc)]
      apply add_le_add_left
      apply max_le_max
      · by_cases h : b = 0
        · simp [h]
        · simp only [h, if_false]
          exact self (by omega) hi (by omega) (by omega)
      · by_cases hout : b = w.length
        · rw [if_pos hout]
          split_ifs
          · exact le_rfl
          · exact clock_nonneg _ _ hξ _ _
        · rw [if_neg hout]
          by_cases h : i = 0
          · simp [h]
          · simp only [h, if_false]
            exact leader (by omega) (by omega) (by omega) (by omega)
    · rw [bundled_OpenWindow_openClock_inactive _ _ _ _ hc,
          clock_eq_zero_of_not_canCross _ _ _ _ (fun x => hc (hac.mpr x))]

/-- If the dependency cone does not reach the outlet, opening it leaves the
entire physical crossing time equal to the closed-window time. -/
theorem openClock_eq_closed (w : List Bool) (ξ : ℕ → ℕ → ℝ) (i b : ℕ)
    (hi : i ≤ particles w) (hcone : b+i < w.length) :
    openClock w ξ i b = clock w ξ i b := by
  revert hi hcone
  induction i, b using bundled_OpenWindow_physical_cone_induction with
  | step i b self leader =>
    intro hi hcone
    have hac : openCanCross w i b ↔ canCross w i b := by
      simpa using bundled_OpenWindow_canCross_padding w 0 i b hi (by omega) (by omega)
    by_cases hc : openCanCross w i b
    · rw [bundled_OpenWindow_openClock_active _ _ _ _ hc, clock_of_canCross _ _ _ _ (hac.mp hc)]
      have hout : b ≠ w.length := by omega
      rw [if_neg hout]
      have hs : (if b = 0 then 0 else openClock w ξ i (b-1)) =
          (if b = 0 then 0 else clock w ξ i (b-1)) := by
        by_cases h : b = 0
        · simp [h]
        · simp only [h, if_false]
          exact self (by omega) hi (by omega)
      have hl : (if i = 0 then 0 else openClock w ξ (i-1) (b+1)) =
          (if i = 0 then 0 else clock w ξ (i-1) (b+1)) := by
        by_cases h : i = 0
        · simp [h]
        · simp only [h, if_false]
          exact leader (by omega) (by omega) (by omega)
      rw [hs, hl]
    · rw [bundled_OpenWindow_openClock_inactive _ _ _ _ hc,
          clock_eq_zero_of_not_canCross _ _ _ _ (fun x => hc (hac.mpr x))]

theorem holes_append (w s : List Bool) : TASEPStationaryPrefix.holes (w++s) =
    TASEPStationaryPrefix.holes w + TASEPStationaryPrefix.holes s := by
  have h := particles_add_holes (w++s)
  rw [particles_append, List.length_append] at h
  have := particles_add_holes w
  have := particles_add_holes s
  omega

/-- Long-chain good prefix: the actual open process equals the clock of the
closed prefix with its right-indexed labels shifted by the suffix population. -/
theorem open_tag_prefix (w s : List Bool) (ξ : ℕ → ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hh : j ≤ TASEPStationaryPrefix.holes w) :
    openTag (w++s) ξ j = tag w (fun i b => ξ (particles s+i) b) j := by
  calc
    _ = tag (w++s) ξ j := by
      simp only [openTag, tag, Nat.ne_of_gt hj, if_false]
      apply openClock_eq_closed _ _ _ _ le_rfl
      have h := particles_add_holes (w++s)
      rw [holes_append] at h
      omega
    _ = _ := tag_append w s ξ j hj hh

/-- Short-chain comparison, including j = length(w)+1, the true exit.
The extension has exactly j new holes and hence leaves particle labels unchanged. -/
theorem open_tag_le_padded (w : List Bool) (ξ : ℕ → ℕ → ℝ) (hξ : ∀ i b, 0 ≤ ξ i b)
    (j : ℕ) (hj : 0 < j) (hN : j ≤ w.length+1) :
    openTag w ξ j ≤ tag (w ++ List.replicate j false) ξ j := by
  simp only [openTag, tag, Nat.ne_of_gt hj, if_false, particles_append, particles_replicate_false,
    Nat.add_zero]
  apply openClock_le_padded w ξ hξ _ _ _ le_rfl (by omega)
  have := particles_add_holes w
  omega

end TasepWindow
end

-- Source module CutWord
section
/-! Exact deterministic restart of open TASEP in real site coordinates. -/
namespace TasepWindow
open OMA.S_mo_463426 OMA.TASEPClocks

private theorem bundled_CutWord_open_active (u : List Bool) (ξ : Service) (i b : ℕ)
    (h : openCanCross u i b) : openClock u ξ i b =
      max (if b = 0 then 0 else openClock u ξ i (b-1))
          (if b = u.length then 0 else if i = 0 then 0 else openClock u ξ (i-1) (b+1))
        + ξ i b := by
  cases i <;> cases b <;> simp [openClock, openRow, h]

private theorem bundled_CutWord_open_inactive (u : List Bool) (ξ : Service) (i b : ℕ)
    (h : ¬ openCanCross u i b) : openClock u ξ i b = 0 := by
  cases i <;> cases b <;> simp [openClock, openRow, h]

/-- Physical service on a surviving particle and physical zero-based bond.
The original array counts entry as bond zero and stores label k+1 in row k. -/
noncomputable def cutService (N : ℕ) (σ : Service) (T : ℝ) (e : ℕ) : Service :=
  fun i b => residualService N σ T (e+i) (b+1)

/-- If all earlier labels through e have exited and each retained particle has
reached its indicated initial site, then every physical open-window bond-clock
equals the original departure at the cut. Zero services and simultaneous events
are allowed. The last retained row can be the newly admitted particle. -/
theorem physical_cell_at_cut (N : ℕ) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (e : ℕ) (u : List Bool) (hN : u.length+1 = N)
    (hex : departure N σ e N ≤ T)
    (hpos : ∀ i, i ≤ particles u →
      departure N σ (e+i+1) (leftSite (true::u) (particles u-i)) ≤ T)
    (i b : ℕ) (hi : i ≤ particles u) (hb : b ≤ u.length) :
    departure N (residualService N σ T) (e+i+1) (b+1) =
      openClock u (cutService N σ T e) i b := by
  let R := residualService N σ T
  let ξ := cutService N σ T e
  change departure N R (e+i+1) (b+1) = openClock u ξ i b
  have rz {k q : ℕ} (hh : departure N σ k q ≤ T) : departure N R k q = 0 := by
    rw [show R = residualService N σ T from rfl, departure_at_cut N σ hσ T hT]
    exact max_eq_left (sub_nonpos.mpr hh)
  have hR (k q : ℕ) : 0 ≤ R k q := remaining_nonneg _ _ _
  induction i using Nat.strong_induction_on generalizing b with
  | h i prior =>
    induction b using Nat.strong_induction_on with
    | h b same =>
      by_cases hc : openCanCross u i b
      · rw [bundled_CutWord_open_active _ _ _ _ hc, departure_eq_ready_add]
        change ready N R (e+i) (b+1) + R (e+i) (b+1) = _ + R (e+i) (b+1)
        congr 1
        have hs : departure N R (e+i+1) b =
            (if b = 0 then 0 else openClock u ξ i (b-1)) := by
          by_cases h : b = 0
          · subst b
            simp only [↓reduceIte]
            exact rz ((departure_mono_bond N σ hσ _ (Nat.zero_le _)).trans (hpos i hi))
          · simp only [h, if_false]
            have hh := same (b-1) (by omega) (by omega)
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using hh
        by_cases hout : b = u.length
        · have hn : ¬ b+1 < N := by omega
          simp only [ready, if_neg hn, if_pos hout]
          rw [← hs, max_eq_left (departure_nonneg N R hR _ _)]
        · have hn : b+1 < N := by omega
          simp only [ready, hn, if_true, hout, if_false]
          rw [← hs]
          congr 1
          by_cases h : i = 0
          · subst i
            simp only [Nat.add_zero, ↓reduceIte]
            exact rz ((departure_mono_bond N σ hσ e (by omega : b+2 ≤ N)).trans hex)
          · simp only [h, if_false]
            have hh := prior (i-1) (by omega) (b+1) (by omega) (by omega)
            simpa only [show e+(i-1)+1 = e+i by omega, Nat.add_assoc] using hh
      · rw [bundled_CutWord_open_inactive _ _ _ _ hc]
        apply rz
        apply (departure_mono_bond N σ hσ _ _).trans (hpos i hi)
        have hlt : b < leftSite (true::u) (particles u-i) := by
          by_contra! hh
          exact hc ⟨hi,hh,hb⟩
        omega

/-- The restart equality for a tagged particle, under a physical occupation
certificate for the particles present at its original entry. -/
theorem transit_at_word (N K : ℕ) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (e : ℕ) (u : List Bool) (hN : u.length+1 = N) (hK : e+particles u+1 = K)
    (hex : departure N σ e N ≤ departure N σ K 0)
    (hocc : ∀ i, i < particles u →
      atSite N σ (departure N σ K 0) (e+i+1) (leftSite (true::u) (particles u-i)))
    (j : ℕ) (hj : 0 < j) (hbound : j ≤ N) :
    departure N σ K j - departure N σ K 0 =
      openTag u (cutService N σ (departure N σ K 0) e) j := by
  let T := departure N σ K 0
  have hT := departure_nonneg N σ hσ K 0
  have hpos (i : ℕ) (hi : i ≤ particles u) :
      departure N σ (e+i+1) (leftSite (true::u) (particles u-i)) ≤ T := by
    rcases eq_or_lt_of_le hi with rfl | h
    · simp [hK, leftSite, T]
    · exact (hocc i h).2.1
  have hc := physical_cell_at_cut N σ hσ T hT e u hN hex hpos (particles u) (j-1)
    le_rfl (by omega)
  rw [hK, Nat.sub_add_cancel (by omega : 1 ≤ j), departure_at_cut N σ hσ T hT] at hc
  have hm := departure_mono_bond N σ hσ K (Nat.zero_le j)
  simpa [openTag, Nat.ne_of_gt hj, after, max_eq_right (sub_nonneg.mpr hm), T] using hc

end TasepWindow
end

-- Source module PositionWord
section
namespace TasepWindow

/-- After all occupied letters of a prefix, ranks in its suffix start at the
length of the prefix. -/
theorem leftSite_append_offset (v s : List Bool) (k : ℕ) :
    leftSite (v++s) (particles v+k) = v.length + leftSite s k := by
  induction v with
  | nil => simp [particles]
  | cons c v ih =>
    cases c with
    | false =>
      simp [particles, leftSite, ih]
      omega
    | true =>
      rw [show particles (true::v) + k = (particles v+k)+1 by simp [particles]; omega]
      simp [leftSite, ih]
      omega

/-- Realize any strictly ordered list of occupied sites by a binary word of
the prescribed length, including its vacant gaps and trailing vacant sites. -/
theorem word_for_positions (p n : ℕ) (a : ℕ → ℕ)
    (hinc : ∀ i k, i < k → k < p → a i < a k)
    (hbound : ∀ i, i < p → a i < n) :
    ∃ u : List Bool, u.length = n ∧ particles u = p ∧ ∀ i, i < p → leftSite u i = a i := by
  induction p generalizing n with
  | zero =>
    refine ⟨List.replicate n false, by simp, particles_replicate_false _, ?_⟩
    omega
  | succ p ih =>
    obtain ⟨v, hv, hp, hsites⟩ := ih (a p)
      (fun i k hik hk => hinc i k hik (by omega)) (fun i hi => hinc i p hi (by omega))
    let tail := true :: List.replicate (n-(a p+1)) false
    have hn := hbound p (by omega)
    refine ⟨v++tail, ?_, ?_, ?_⟩
    · simp [tail, hv]
      omega
    · simp [particles_append, hp, tail, particles, particles_replicate_false]
    · intro i hi
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
      · have hh := leftSite_append_offset v tail 0
        simpa [hp, hv, tail, leftSite] using hh
      · rw [leftSite_append_early v tail i (by omega)]
        exact hsites i h

theorem letter_occupied_iff (u : List Bool) (b : ℕ) :
    u[b]? = some true ↔ ∃ r, r < particles u ∧ leftSite u r = b := by
  induction u generalizing b with
  | nil => simp [particles]
  | cons c u ih =>
    cases c with
    | false =>
      cases b with
      | zero => simp [particles, leftSite]
      | succ b => simpa [particles, leftSite] using ih b
    | true =>
      cases b with
      | zero => exact ⟨fun _ => ⟨0, by simp [particles], rfl⟩, fun _ => rfl⟩
      | succ b =>
        simp only [List.getElem?_cons_succ, ih b]
        constructor
        · rintro ⟨r, hr, h⟩
          exact ⟨r+1, Nat.succ_lt_succ hr, by simp [leftSite, h]⟩
        · rintro ⟨r, hr, h⟩
          cases r with
          | zero => simp [leftSite] at h
          | succ r => exact ⟨r, Nat.lt_of_succ_lt_succ hr, Nat.succ.inj h⟩

end TasepWindow
end

-- Source module CutOccupation
section
namespace TasepWindow
open OMA.S_mo_463426 OMA.TASEPClocks

/-- The true downstream occupancy at the arrival of the tagged label. The
first list letter describes site one in the zero-based physical convention. -/
noncomputable def entranceWord (N : ℕ) (σ : Service) (K : ℕ) : List Bool := by
  classical
  exact List.ofFn fun b : Fin (N-1) => decide (b.val+1 ∈ aheadSites N σ K)

def aliveOrTagged (N : ℕ) (σ : Service) (K k : ℕ) : Prop :=
  k = K ∨ (0 < k ∧ k < K ∧ departure N σ K 0 < departure N σ k N)

noncomputable def firstPresent (N : ℕ) (σ : Service) (K : ℕ) : ℕ := by
  classical
  exact Nat.find (p := aliveOrTagged N σ K) (show ∃ k, aliveOrTagged N σ K k from ⟨K, Or.inl rfl⟩)

private theorem bundled_CutOccupation_first_spec (N : ℕ) (σ : Service) (K : ℕ) :
    aliveOrTagged N σ K (firstPresent N σ K) := by
  classical
  exact Nat.find_spec (p := aliveOrTagged N σ K) _

private theorem bundled_CutOccupation_before_first (N : ℕ) (σ : Service) (K k : ℕ) (h : k < firstPresent N σ K) :
    ¬ aliveOrTagged N σ K k := by
  classical
  exact Nat.find_min (p := aliveOrTagged N σ K) _ h

theorem exits_mono (N : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k j, 0 ≤ σ k j) :
    Monotone (fun k => departure N σ k N) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  apply monotone_nat_of_le_succ
  intro k
  exact (no_overtaking (n+1) σ hσ k n (by omega)).trans
    (departure_mono_bond _ _ hσ (k+1) (Nat.le_succ n))

private theorem bundled_CutOccupation_order_at_site (N : ℕ) (σ : Service) (hσ : ∀ k j, 0 ≤ σ k j)
    (T : ℝ) {k l a b : ℕ} (hkl : k < l) (ha : atSite N σ T k a) (hb : atSite N σ T l b) :
    b < a := by
  by_contra! h
  have hc := (no_overtaking N σ hσ k b hb.1).trans
    (labels_mono N σ hσ b hb.1 (show k+1 ≤ l by omega))
  have hd := departure_mono_bond N σ hσ k (show a+1 ≤ b+1 by omega)
  exact (not_lt_of_ge ((hd.trans hc).trans hb.2.1)) ha.2.2

private noncomputable def bundled_CutOccupation_liveSite (N : ℕ) (σ : Service) (K k : ℕ) : ℕ := by
  classical
  exact if h : ∃ b, 0 < b ∧ atSite N σ (departure N σ K 0) k b then Classical.choose h else 0

private theorem bundled_CutOccupation_liveSite_spec (N : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k j, 0 ≤ σ k j)
    (K k : ℕ) (hk : k < K) (h : departure N σ K 0 < departure N σ k N) :
    0 < bundled_CutOccupation_liveSite N σ K k ∧ atSite N σ (departure N σ K 0) k (bundled_CutOccupation_liveSite N σ K k) := by
  classical
  have he := ((older_present_iff N hN σ hσ hk).mp h).exists
  simpa only [bundled_CutOccupation_liveSite, dif_pos he] using Classical.choose_spec he

theorem exists_aligned_word (N : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k j, 0 ≤ σ k j)
    (K : ℕ) (hK : 0 < K) :
    let e := firstPresent N σ K-1
    ∃ u : List Bool, u.length+1=N ∧ e+particles u+1=K ∧
      departure N σ e N ≤ departure N σ K 0 ∧
      ∀ i, i < particles u →
        atSite N σ (departure N σ K 0) (e+i+1) (leftSite (true::u) (particles u-i)) := by
  let f := firstPresent N σ K
  let p := K-f
  let T := departure N σ K 0
  have hf : f = K ∨ (0 < f ∧ f < K ∧ T < departure N σ f N) := bundled_CutOccupation_first_spec N σ K
  have hf0 : 0 < f := hf.elim (fun h => h ▸ hK) (fun h => h.1)
  have hfK : f ≤ K := hf.elim (fun h => h.le) (fun h => h.2.1.le)
  have hex : departure N σ (f-1) N ≤ T := by
    by_cases hz : f-1 = 0
    · rw [hz]
      exact departure_nonneg N σ hσ K 0
    · by_contra! hout
      apply bundled_CutOccupation_before_first N σ K (f-1) (show f-1 < f by omega)
      exact Or.inr ⟨by omega, by omega, hout⟩
  have live (k : ℕ) (hfk : f ≤ k) (hk : k < K) :
      0 < bundled_CutOccupation_liveSite N σ K k ∧ atSite N σ T k (bundled_CutOccupation_liveSite N σ K k) := by
    apply bundled_CutOccupation_liveSite_spec N hN σ hσ K k hk
    rcases hf with he | he
    · omega
    · exact he.2.2.trans_le (exits_mono N hN σ hσ hfk)
  let loc : ℕ → ℕ := fun r => bundled_CutOccupation_liveSite N σ K (K-1-r)
  let a : ℕ → ℕ := fun r => loc r-1
  have has (r : ℕ) (hr : r < p) :
      0 < loc r ∧ atSite N σ T (K-1-r) (loc r) := by
    apply live
    · dsimp [p] at hr
      omega
    · omega
  have inc (r t : ℕ) (hrt : r < t) (ht : t < p) : a r < a t := by
    have hr := has r (by omega)
    have hs := has t ht
    have hl : K-1-t < K-1-r := by dsimp [p] at ht; omega
    have hd := bundled_CutOccupation_order_at_site N σ hσ T hl hs.2 hr.2
    dsimp [a]
    omega
  have bound (r : ℕ) (hr : r < p) : a r < N-1 := by
    have hs := has r hr
    have hl := hs.2.1
    dsimp [a]
    omega
  obtain ⟨u, hu, hp, hsite⟩ := word_for_positions p (N-1) a inc bound
  have halign (i : ℕ) (hi : i < particles u) :
      atSite N σ T (f-1+i+1) (leftSite (true::u) (particles u-i)) := by
    let r := p-i-1
    have hr : r < p := by dsimp [r]; omega
    have hk : K-1-r = f-1+i+1 := by dsimp [r,p] at *; omega
    have hrp : particles u-i = r+1 := by dsimp [r]; omega
    rw [hrp, leftSite, hsite r hr]
    have hs := has r hr
    change atSite N σ T (f-1+i+1) (loc r - 1 + 1)
    rw [Nat.sub_add_cancel (show 1 ≤ loc r by omega), ← hk]
    exact hs.2
  exact ⟨u, by omega, by dsimp [p] at hp; omega, hex, halign⟩

/-- The aligned word has exactly the occupied sites of the original process. -/
private theorem bundled_CutOccupation_letter_agrees (N : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k j, 0 ≤ σ k j)
    (K e : ℕ) (u : List Bool) (_hu : u.length+1=N) (hk : e+particles u+1=K)
    (hex : departure N σ e N ≤ departure N σ K 0)
    (hocc : ∀ i, i < particles u →
      atSite N σ (departure N σ K 0) (e+i+1) (leftSite (true::u) (particles u-i)))
    (b : ℕ) : u[b]? = some true ↔ b+1 ∈ aheadSites N σ K := by
  classical
  rw [letter_occupied_iff]
  constructor
  · rintro ⟨r,hr,hpos⟩
    let i := particles u-r-1
    have hi : i < particles u := by dsimp [i]; omega
    have ha := hocc i hi
    rw [show particles u-i = r+1 by dsimp [i]; omega, leftSite, hpos] at ha
    have hb := ha.1
    simpa [aheadSites] using
      (show b+1 < N ∧ 0 < b+1 ∧ ∃ k, 0 < k ∧ k < K ∧
          atSite N σ (departure N σ K 0) k (b+1) from
        ⟨hb, by omega, e+i+1, by omega, by omega, ha⟩)
  · intro hm
    obtain ⟨_,_,k,_,hkK,ha⟩ : b+1<N ∧ 0<b+1 ∧ ∃ k, 0<k ∧ k<K ∧
        atSite N σ (departure N σ K 0) k (b+1) := by simpa [aheadSites] using hm
    have hke : e < k := by
      by_contra! h
      have he := (exits_mono N hN σ hσ h).trans hex
      have hd := (departure_mono_bond N σ hσ k ha.1).trans he
      exact (not_lt_of_ge hd) ha.2.2
    let i := k-e-1
    let r := particles u-i-1
    have hi : i < particles u := by dsimp [i]; omega
    have hr : r < particles u := by dsimp [r]; omega
    have hh := hocc i hi
    rw [show e+i+1 = k by dsimp [i]; omega,
        show particles u-i = r+1 by dsimp [r]; omega, leftSite] at hh
    exact ⟨r,hr,Nat.succ.inj (atSite_unique N σ hσ _ k _ _ hh ha)⟩


theorem entranceWord_length (N : ℕ) (σ : Service) (K : ℕ) :
    (entranceWord N σ K).length = N-1 := by simp [entranceWord]

/-- The actual bitmap of the original departures realizes the ordered list of
all surviving old labels, with an empty prefix of exited labels. -/
theorem entrance_alignment (N : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k j, 0 ≤ σ k j)
    (K : ℕ) (hK : 0 < K) :
    let e := firstPresent N σ K-1
    let u := entranceWord N σ K
    u.length+1=N ∧ e+particles u+1=K ∧
      departure N σ e N ≤ departure N σ K 0 ∧
      ∀ i, i < particles u →
        atSite N σ (departure N σ K 0) (e+i+1) (leftSite (true::u) (particles u-i)) := by
  classical
  obtain ⟨u,hu,hk,hex,hocc⟩ := exists_aligned_word N hN σ hσ K hK
  have heq : u = entranceWord N σ K := by
    apply List.ext_getElem
    · rw [entranceWord_length]
      omega
    · intro b hbu hbe
      have hh := bundled_CutOccupation_letter_agrees N hN σ hσ K _ u hu hk hex hocc b
      rw [List.getElem?_eq_getElem hbu] at hh
      rw [Bool.eq_iff_iff]
      simpa [entranceWord] using hh
  rw [← heq]
  exact ⟨hu,hk,hex,hocc⟩

/-- No auxiliary configuration or labeling hypotheses remain. At the original
K-th admission time the complete physical word is read from actual site
occupation, and the remaining service array is read from the original clocks. -/
theorem original_elapsed_eq_openTag (N : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k j, 0 ≤ σ k j)
    (K : ℕ) (hK : 0 < K) (j : ℕ) (hj : j ≤ N) :
    departure N σ K j - departure N σ K 0 =
      openTag (entranceWord N σ K) (cutService N σ (departure N σ K 0)
        (firstPresent N σ K-1)) j := by
  by_cases h : j = 0
  · simp [h,openTag]
  · obtain ⟨hn,hk,hex,hocc⟩ := entrance_alignment N hN σ hσ K hK
    exact transit_at_word N K σ hσ _ _ hn hk hex hocc j (by omega) hj

/-- Specialization to the tape, rates and precise transit observable in the
original Lean statement. This equality is pathwise, including zero waits. -/
theorem transit_eq_openTag {N K : ℕ} (α : ℝ) (hα : 0 < α) (ω : Tape N K)
    (hN : 0 < N) (hK : 0 < K) (j : ℕ) (hj : j ≤ N) :
    let σ := waitAt α ω
    let T := departure N σ K 0
    transit α j ω = openTag (entranceWord N σ K)
      (cutService N σ T (firstPresent N σ K-1)) j :=
  original_elapsed_eq_openTag N hN _ (waitAt_nonneg α hα ω) K hK j hj

end TasepWindow
end

-- Source module EventFlux
section
/-! The completed service array and the active bonds of the physical exclusion word. -/
namespace TasepWindow
open OMA.S_mo_463426 OMA.TASEPClocks

/-- Integrated flux: how many of the first K labels have crossed bond b by T. -/
noncomputable def flux (N K : ℕ) (σ : Service) (T : ℝ) (b : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => departure N σ k b ≤ T) K

private theorem bundled_EventFlux_bond_labels_mono (N : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (b : ℕ) (hb : b ≤ N) : Monotone (fun k => departure N σ k b) := by
  rcases eq_or_lt_of_le hb with rfl | hb
  · exact exits_mono _ hN σ hσ
  · exact labels_mono N σ hσ b hb

theorem flux_le_labels (N K : ℕ) (σ : Service) (T : ℝ) (b : ℕ) : flux N K σ T b ≤ K := by
  classical
  exact Nat.findGreatest_le _

theorem completed_iff_flux (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (k b : ℕ) (hk : k ≤ K) (hb : b ≤ N) :
    departure N σ k b ≤ T ↔ k ≤ flux N K σ T b := by
  classical
  constructor
  · exact Nat.le_findGreatest (P := fun l => departure N σ l b ≤ T) hk
  · intro h
    apply (bundled_EventFlux_bond_labels_mono N hN σ hσ b hb h).trans
    exact Nat.findGreatest_spec (P := fun l => departure N σ l b ≤ T)
      (Nat.zero_le K) (show departure N σ 0 b ≤ T from hT)

/-- Each physical site carries either zero or one particle: the incoming
flux equals the outgoing flux or exceeds it by exactly one unit. -/
theorem flux_slope (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (s : ℕ) (hs : s < N) :
    let f := flux N K σ T
    f (s+1) ≤ f s ∧ f s ≤ f (s+1)+1 := by
  let f := flux N K σ T
  have hf (b : ℕ) := flux_le_labels N K σ T b
  have hc := completed_iff_flux N K hN σ hσ T hT
  have hd (b : ℕ) (hb : b ≤ N) : departure N σ (f b) b ≤ T :=
    (hc _ _ (hf b) hb).mpr le_rfl
  constructor
  · apply (hc _ s (hf _) hs.le).mp
    exact (departure_mono_bond N σ hσ _ (Nat.le_succ s)).trans (hd _ hs)
  · by_cases hz : f s = 0
    · change f s ≤ f (s+1)+1
      omega
    · have hk : f s-1 ≤ K := (Nat.sub_le _ _).trans (hf _)
      have h := no_overtaking N σ hσ (f s-1) s hs
      rw [Nat.sub_add_cancel (by omega : 1 ≤ f s)] at h
      have hh := (hc _ _ hk hs).mp (h.trans (hd _ hs.le))
      change f s ≤ f (s+1)+1
      change f s-1 ≤ f (s+1) at hh
      omega

/-- Occupation read from two successive integrated bond currents. -/
def occupied (f : ℕ → ℕ) (s : ℕ) : Prop := f (s+1) < f s

theorem occupied_iff_atSite (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (s : ℕ) (hs : s < N) :
    occupied (flux N K σ T) s ↔ ∃ k, 0 < k ∧ k ≤ K ∧ atSite N σ T k s := by
  let f := flux N K σ T
  have hc := completed_iff_flux N K hN σ hσ T hT
  constructor
  · intro h
    change f (s+1) < f s at h
    have hK := flux_le_labels N K σ T s
    refine ⟨f s, by omega, hK, hs, (hc _ _ hK hs.le).mpr le_rfl, ?_⟩
    by_contra! he
    exact (not_lt_of_ge ((hc _ _ hK hs).mp he)) h
  · rintro ⟨k, _, hk, hp⟩
    have h₁ := (hc _ _ hk hs.le).mp hp.2.1
    have h₂ : ¬ k ≤ f (s+1) := fun h => (not_lt_of_ge ((hc k _ hk hs).mpr h)) hp.2.2
    exact lt_of_lt_of_le (lt_of_not_ge h₂) h₁

/-- The inlet fills a vacant first site, an internal physical bond exchanges
an occupied and a vacant site, and the outlet empties an occupied last site. -/
def bondActive (N : ℕ) (f : ℕ → ℕ) (b : ℕ) : Prop :=
  if b = 0 then ¬ occupied f 0 else
  if b = N then occupied f (b-1) else occupied f (b-1) ∧ ¬ occupied f b

/-- Exact uncompleted-and-enabled condition on a fixed service label. The
0-based service key is forced to equal the integrated flux of its physical bond. -/
theorem pending_iff (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (k b : ℕ) (hk : k < K) (hb : b ≤ N) :
    (ready N σ k b ≤ T ∧ T < departure N σ (k+1) b) ↔
      k = flux N K σ T b ∧ bondActive N (flux N K σ T) b := by
  let f := flux N K σ T
  have hc := completed_iff_flux N K hN σ hσ T hT
  have notdone (q : ℕ) (hq : q ≤ N) :
      T < departure N σ (k+1) q ↔ f q ≤ k := by
    rw [lt_iff_not_ge, hc _ _ hk hq]
    dsimp [f]
    omega
  change _ ↔ k = f b ∧ bondActive N f b
  cases b with
  | zero =>
    have hs := flux_slope N K hN σ hσ T hT 0 hN
    change f 1 ≤ f 0 ∧ f 0 ≤ f 1+1 at hs
    simp only [ready, hc k 1 hk.le hN, notdone 0 hb, bondActive, ↓reduceIte, occupied,
      Nat.zero_add]
    change (k ≤ f 1 ∧ f 0 ≤ k) ↔ k = f 0 ∧ ¬ f 1 < f 0
    omega
  | succ i =>
    have hs := flux_slope N K hN σ hσ T hT i (by omega)
    change f (i+1) ≤ f i ∧ f i ≤ f (i+1)+1 at hs
    by_cases hx : i+1 = N
    · have hn : ¬ i+1<N := by omega
      simp only [ready, if_neg hn, hc (k+1) i hk (by omega), notdone (i+1) hb,
        bondActive, Nat.add_one_ne_zero, if_false, if_pos hx, Nat.add_sub_cancel, occupied]
      change (k+1 ≤ f i ∧ f (i+1) ≤ k) ↔ k = f (i+1) ∧ f (i+1) < f i
      omega
    · have hi : i+1<N := by omega
      have hs₂ := flux_slope N K hN σ hσ T hT (i+1) hi
      change f (i+2) ≤ f (i+1) ∧ f (i+1) ≤ f (i+2)+1 at hs₂
      simp only [ready, if_pos hi, max_le_iff, hc (k+1) i hk (by omega), hc k (i+2) hk.le hi,
        notdone (i+1) hb, bondActive, Nat.add_one_ne_zero, if_false, if_neg hx,
        Nat.add_sub_cancel, occupied]
      change ((k+1 ≤ f i ∧ k ≤ f (i+2)) ∧ f (i+1) ≤ k) ↔
        k = f (i+1) ∧ (f (i+1) < f i ∧ ¬ f (i+2) < f (i+1))
      omega

theorem ideal_key_iff (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (C : Mask) (hL : exactLayer N K C σ T)
    (k b : ℕ) (hk : k < K) (hb : b ≤ N) :
    (enabled N C k b ∧ ¬ C k b) ↔ k = flux N K σ T b ∧ bondActive N (flux N K σ T) b := by
  rw [enabled_iff_ready_of_layer hN hT hL hk hb, hL k hk b hb]
  simp only [not_le]
  exact pending_iff N K hN σ hσ T hT k b hk hb

/-- There is exactly one pending executable service key on every active bond
before the finite label supply of that bond has been exhausted. -/
theorem active_iff_unique_key (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (C : Mask) (hL : exactLayer N K C σ T)
    (b : ℕ) (hb : b ≤ N) (hf : flux N K σ T b < K) :
    bondActive N (flux N K σ T) b ↔ ∃! k : Fin K, enabled N C k b ∧ ¬ C k b := by
  constructor
  · intro ha
    refine ⟨⟨_,hf⟩,(ideal_key_iff N K hN σ hσ T hT C hL _ b hf hb).mpr ⟨rfl,ha⟩,?_⟩
    intro k hk
    apply Fin.ext
    exact ((ideal_key_iff N K hN σ hσ T hT C hL k b k.isLt hb).mp hk).1
  · rintro ⟨k,hk,_⟩
    exact ((ideal_key_iff N K hN σ hσ T hT C hL k b k.isLt hb).mp hk).2

end TasepWindow
end

-- Source module PhysicalRing
section
/-! A specified clock ring on the actual finite occupation word. -/
namespace TasepWindow
open OMA.S_mo_463426 OMA.TASEPClocks

/-- Bond 0 is the inlet and bond length(w) is the outlet. At an internal
bond the operation is exactly the local sorting step of the uniformized chain. -/
def ringAt (w : List Bool) (b : ℕ) : List Bool :=
  if b = 0 then w.set 0 true
  else if b = w.length then w.set (b-1) false
  else
    let x := w.getD (b-1) false
    let y := w.getD b false
    (w.set (b-1) (x && y)).set b (x || y)

theorem ringAt_entry (a : Bool) (s : List Bool) : ringAt (a::s) 0 = true::s := by
  simp [ringAt]

theorem ringAt_exit (p : List Bool) (a : Bool) :
    ringAt (p++[a]) (p.length+1) = p++[false] := by
  simp [ringAt, List.set_append_right]

theorem ringAt_inner (p : List Bool) (a b : Bool) (s : List Bool) :
    ringAt (p++a::b::s) (p.length+1) = p++(a && b)::(a || b)::s := by
  simp [ringAt, List.set_append_right]

theorem ringAt_length (w : List Bool) (b : ℕ) : (ringAt w b).length = w.length := by
  unfold ringAt
  split_ifs <;> simp

/-- Complete word at a time cut, read from the particle currents. -/
def fluxWord (N : ℕ) (f : ℕ → ℕ) : List Bool :=
  List.ofFn fun s : Fin N => decide (f (s.val+1) < f s.val)

theorem fluxWord_leaf (N : ℕ) (f : ℕ → ℕ) (s : ℕ) (hs : s < N) :
    (fluxWord N f).getD s false = decide (f (s+1) < f s) := by
  simp [List.getD_eq_getElem?_getD, fluxWord, hs]

end TasepWindow
end

-- Source module EventHistory
section
namespace TasepWindow
open OMA.S_mo_463426 OMA.TASEPClocks

def historyMask {N K : ℕ} (l : List (Fin K × Fin (N+1))) (k b : ℕ) : Prop :=
  ∃ q ∈ l, q.1.val = k ∧ q.2.val = b

@[simp] theorem historyMask_key {N K : ℕ} (l : List (Fin K × Fin (N+1))) (q : Fin K × Fin (N+1)) :
    historyMask l q.1.val q.2.val ↔ q ∈ l := by
  constructor
  · rintro ⟨a,ha,hr,hb⟩
    have he : a=q := Prod.ext (Fin.ext hr) (Fin.ext hb)
    exact he ▸ ha
  · intro h
    exact ⟨q,h,rfl,rfl⟩

def historyFlux {N K : ℕ} (l : List (Fin K × Fin (N+1))) (b : ℕ) : ℕ :=
  (l.filter fun q => q.2.val == b).length

theorem historyFlux_cons {N K : ℕ} (l : List (Fin K × Fin (N+1))) (q : Fin K × Fin (N+1))
    (b : ℕ) : historyFlux (q::l) b = if q.2.val=b then historyFlux l b+1 else historyFlux l b := by
  by_cases h : q.2.val=b <;> simp [historyFlux,h]

theorem historyFlux_eq_flux (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (l : List (Fin K × Fin (N+1))) (hn : l.Nodup)
    (hL : exactLayer N K (historyMask l) σ T) (b : ℕ) (hb : b ≤ N) :
    historyFlux l b = flux N K σ T b := by
  classical
  let s := (l.filter fun q => q.2.val == b).toFinset
  have hs (q : Fin K × Fin (N+1)) : q ∈ s ↔ q ∈ l ∧ q.2.val = b := by simp [s]
  have hcard : s.card = historyFlux l b :=
    List.toFinset_card_of_nodup (hn.filter _)
  rw [← hcard, ← Finset.card_range (flux N K σ T b)]
  apply Finset.card_bij (fun q _ => q.1.val)
  · intro q hq
    obtain ⟨hql,hqb⟩ := (hs q).mp hq
    have hm := (historyMask_key l q).mpr hql
    rw [hqb] at hm
    have hd := (hL _ q.1.isLt _ hb).mp hm
    exact Finset.mem_range.mpr ((completed_iff_flux N K hN σ hσ T hT _ _ q.1.isLt hb).mp hd)
  · intro a ha z hz he
    exact Prod.ext (Fin.ext he) (Fin.ext (((hs a).mp ha).2.trans ((hs z).mp hz).2.symm))
  · intro i hi
    have hif := Finset.mem_range.mp hi
    have hik : i < K := hif.trans_le (flux_le_labels _ _ _ _ _)
    let q : Fin K × Fin (N+1) := (⟨i,hik⟩,⟨b,by omega⟩)
    have hd := (completed_iff_flux N K hN σ hσ T hT (i+1) b hik hb).mpr hif
    have hm := (hL i hik b hb).mpr hd
    exact ⟨q,(hs q).mpr ⟨(historyMask_key l q).mp hm,rfl⟩,rfl⟩

theorem historyWord_eq_fluxWord (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (l : List (Fin K × Fin (N+1))) (hn : l.Nodup)
    (hL : exactLayer N K (historyMask l) σ T) :
    fluxWord N (historyFlux l) = fluxWord N (flux N K σ T) := by
  apply List.ext_getElem
  · simp [fluxWord]
  · intro b hl hr
    have hb : b < N := by simpa [fluxWord] using hl
    simp only [fluxWord, List.getElem_ofFn]
    rw [historyFlux_eq_flux N K hN σ hσ T hT l hn hL _ hb,
        historyFlux_eq_flux N K hN σ hσ T hT l hn hL _ hb.le]

end TasepWindow
end

-- Source module OrderedCut
section
/-! The chronological history is a measurable event on the completed clocks alone,
once its completion layer at the last service event is specified. -/
noncomputable section
namespace TasepChronology
open OMA.S_mo_463426 OMA.TASEPClocks TasepWindow MeasureTheory Set

def historyData {N K : ℕ} (l : List (Key N K)) : Set (doneKey N K (historyMask l) → ℝ) :=
  {x | inOrder (timeOf (knownWait 1 (historyMask l) x)) l}

theorem measurable_historyData {N K : ℕ} (l : List (Key N K)) : MeasurableSet (historyData l) := by
  apply measurable_order
  intro q
  exact measurable_departure_family N _ (measurable_knownWait 1 _) _ _

theorem layer_iff {N K : ℕ} (l : List (Key N K)) (σ : Service) (T : ℝ) :
    exactLayer N K (historyMask l) σ T ↔ ∀ q : Key N K, (q ∈ l ↔ timeOf σ q ≤ T) := by
  constructor
  · intro h q
    rw [←historyMask_key]
    exact h _ q.1.isLt _ (Nat.le_of_lt_succ q.2.isLt)
  · intro h k hk b hb
    let q : Key N K := (⟨k,hk⟩,⟨b,by omega⟩)
    exact (historyMask_key l q).trans (h q)

theorem isIdeal_of_layer {N K : ℕ} (hN : 0 < N) (l : List (Key N K)) (σ : Service)
    (hw : ∀ k b, 0 ≤ σ k b) (T : ℝ) (hT : 0 ≤ T)
    (h : exactLayer N K (historyMask l) σ T) : isIdeal N (historyMask l) := by
  intro k b hm
  obtain ⟨q,hq,hk,hb⟩ := hm
  subst k b
  have hd := (h _ q.1.isLt _ (Nat.le_of_lt_succ q.2.isLt)).mp ((historyMask_key l q).mpr hq)
  apply (enabled_iff_ready_of_layer hN hT h q.1.isLt (Nat.le_of_lt_succ q.2.isLt)).mpr
  rw [departure_eq_ready_add] at hd
  linarith [hw q.1 q.2]

theorem order_on_completed {N K : ℕ} (l : List (Key N K)) (hc : isIdeal N (historyMask l))
    (ω : Tape N K) :
    inOrder (timeOf (waitAt 1 ω)) l ↔ (fun q : doneKey N K (historyMask l) => ω q.1) ∈ historyData l := by
  apply order_congr
  intro q hq
  exact departure_congr_known N (historyMask l) hc _ _
    (fun _ _ hm => knownWait_agrees _ _ _ hm) _ _ ((historyMask_key l q).mpr hq)

theorem event_eq_cut {N K : ℕ} (p : Key N K) (l : List (Key N K))
    (hc : isIdeal N (historyMask (p::l))) :
    event (p::l) = completedHistory 1 (historyMask (p::l)) p (historyData (p::l)) := by
  ext ω
  rw [show ω ∈ event (p::l) ↔ strictHistory (timeOf (waitAt 1 ω)) (p::l) by rfl,
    prefix_at_last, order_on_completed _ hc, ←layer_iff]
  exact Iff.rfl

end TasepChronology
end
end

-- Source module Hazard
section
/-! First successful ringing key and its holding time for independent finite exponential clocks. -/

namespace OMA.TASEPClocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

theorem jointSurvival_sum {ι : Type*} [Fintype ι] (r : ι → ℝ) (t : ℝ) :
    jointSurvival r t = survival (∑ i, r i) t := by
  unfold jointSurvival survival
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
  simp [Finset.sum_neg_distrib, Finset.sum_mul]

private noncomputable def bundled_Hazard_positiveWeight (s t : ℝ) : ℝ≥0∞ :=
  if 0 ≤ t then survival s t else 0

private theorem bundled_Hazard_measurable_weight (s : ℝ) : Measurable (bundled_Hazard_positiveWeight s) := by
  unfold bundled_Hazard_positiveWeight
  apply Measurable.ite (measurableSet_le measurable_const measurable_id)
  · unfold survival
    fun_prop
  · exact measurable_const

/-- Marginal law of a distinguished independent time when it beats every other active clock. -/
theorem winner_marginal {ι : Type*} [Fintype ι] (μ : Measure ℝ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) {A : Set ℝ} (hA : MeasurableSet A) :
    μ.prod (activeLaw r) (winnerEvent A univ) =
        μ.withDensity (bundled_Hazard_positiveWeight (∑ i, r i)) A := by
  let (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  let : IsProbabilityMeasure (activeLaw r) := by unfold activeLaw; infer_instance
  rw [Measure.prod_apply (measurableSet_winnerEvent hA MeasurableSet.univ),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  apply lintegral_congr
  intro t
  by_cases hz : t ∈ A ∧ 0 ≤ t
  · have he : Prod.mk t ⁻¹' winnerEvent (ι := ι) A univ = survivors t := by
      ext x
      simp [winnerEvent, hz.1, hz.2]
    rw [he, indicator_of_mem hz.1]
    simp only [bundled_Hazard_positiveWeight, hz.2, if_true, ← jointSurvival_sum, activeLaw, survivors,
      Measure.pi_pi, jointSurvival, exp_Ioi (hr _) hz.2]
  · have he : Prod.mk t ⁻¹' winnerEvent (ι := ι) A univ = ∅ := by
      ext x
      simp only [winnerEvent, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      tauto
    rw [he, measure_empty]
    by_cases h : t ∈ A
    · have ht : ¬ 0 ≤ t := fun hh => hz ⟨h,hh⟩
      simp [indicator_of_mem h, bundled_Hazard_positiveWeight, ht]
    · simp [indicator_of_notMem h]

private theorem bundled_Hazard_rate_weighted_measure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    (expMeasure r).withDensity (bundled_Hazard_positiveWeight s) =
      ENNReal.ofReal (r/(r+s)) • expMeasure (r+s) := by
  have hsum : 0 < r+s := by linarith
  change (volume.withDensity (exponentialPDF r)).withDensity (bundled_Hazard_positiveWeight s) =
    ENNReal.ofReal (r/(r+s)) • volume.withDensity (exponentialPDF (r+s))
  have hf : Measurable (exponentialPDF r) := by unfold exponentialPDF; fun_prop
  rw [← withDensity_mul volume hf (bundled_Hazard_measurable_weight s),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply congrArg (fun f : ℝ → ℝ≥0∞ => volume.withDensity f)
  funext t
  change exponentialPDF r t * bundled_Hazard_positiveWeight s t = ENNReal.ofReal (r/(r+s)) * exponentialPDF (r+s) t
  by_cases ht : 0 ≤ t
  · rw [exponentialPDF_of_nonneg ht, exponentialPDF_of_nonneg ht]
    simp only [bundled_Hazard_positiveWeight, ht, if_true, survival]
    rw [← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (div_nonneg hr.le hsum.le)]
    congr 1
    have he : Real.exp (-(r*t)) * Real.exp (-(s*t)) = Real.exp (-((r+s)*t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc, he]
    field_simp [hsum.ne']
  · simp [bundled_Hazard_positiveWeight, ht, exponentialPDF_of_neg (lt_of_not_ge ht)]

/-- For a distinguished key of rate `q`, its joint winning-time law is
`q/(q+sum r)` times an exponential of the total active rate. -/
theorem winning_key_time {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) {A : Set ℝ} (hA : MeasurableSet A) :
    (expMeasure q).prod (activeLaw r) (winnerEvent A univ) =
      ENNReal.ofReal (q/(q+∑ i, r i)) * (expMeasure (q+∑ i, r i)) A := by
  rw [winner_marginal _ r hr hA, bundled_Hazard_rate_weighted_measure hq (Finset.sum_nonneg fun i _ => (hr i).le),
    Measure.smul_apply, smul_eq_mul]

/-- The winning key, the exponential holding time, and the joint fresh coordinates of all
survivors have the factored law needed for one successful-event step. -/
theorem winning_key_time_residuals {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    (expMeasure q).prod (activeLaw r) (winnerEvent A B) =
      ENNReal.ofReal (q/(q+∑ i, r i)) * (expMeasure (q+∑ i, r i)) A * activeLaw r B := by
  rw [race_joint _ r hr hA hB, winning_key_time hq r hr hA]


/-- A designated key has nonnegative physical residual and strictly beats all other keys. -/
def firstSet {ι : Type*} (q : ι) : Set (ι → ℝ) :=
  {x | 0 ≤ x q ∧ ∀ i : {i : ι // i ≠ q}, x q < x i.1}

theorem measurableSet_firstSet {ι : Type*} [Fintype ι] (q : ι) : MeasurableSet (firstSet q) := by
  classical
  have he : firstSet q = {x : ι → ℝ | 0 ≤ x q} ∩
      ⋂ i : {i : ι // i ≠ q}, {x : ι → ℝ | x q < x i.1} := by
    ext x
    simp [firstSet]
  rw [he]
  exact (measurableSet_le measurable_const (measurable_pi_apply q)).inter
    (.iInter fun i => measurableSet_lt (measurable_pi_apply q) (measurable_pi_apply i.1))

theorem unit_first_law {ι : Type*} [Fintype ι] (q : ι) :
    activeLaw (fun _ : ι => 1) (firstSet q) = ENNReal.ofReal (1/(Fintype.card ι : ℝ)) := by
  classical
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let p : ι → Prop := fun i => i = q
  let : Fintype (Subtype p) := Subtype.fintype p
  have hpart := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => expMeasure 1) p
  have hfst := measurePreserving_eval (fun _ : Subtype p => expMeasure 1) (⟨q,rfl⟩ : Subtype p)
  have hId := MeasurePreserving.id (Measure.pi fun _ : {i : ι // i ≠ q} => expMeasure 1)
  have hboth := (hfst.prod hId).comp hpart
  have hevent := measurableSet_winnerEvent (ι := {i : ι // i ≠ q})
    (A := univ) MeasurableSet.univ (B := univ) MeasurableSet.univ
  have hpre := hboth.measure_preimage hevent.nullMeasurableSet
  have he : firstSet q =
      (fun x : ι → ℝ => (x q, fun i : {i : ι // i ≠ q} => x i.1)) ⁻¹' winnerEvent univ univ := by
    ext x
    simp [firstSet, winnerEvent, survivors]
  rw [he]
  refine Eq.trans hpre ?_
  change (expMeasure 1).prod (activeLaw fun _ : {i : ι // i ≠ q} => 1) (winnerEvent univ univ) = _
  rw [winning_key_time (q := 1) (by norm_num) (fun _ : {i : ι // i ≠ q} => 1)
    (fun _ => by norm_num) MeasurableSet.univ]
  have hcnt : 1 + Fintype.card {i : ι // i ≠ q} = Fintype.card ι := by
    rw [Fintype.card_subtype_compl (fun i : ι => i=q), Fintype.card_subtype_eq]
    have hp := Fintype.card_pos_iff.mpr (Nonempty.intro q)
    omega
  have hr : (1:ℝ) + (Fintype.card {i : ι // i ≠ q} : ℝ) = Fintype.card ι := by exact_mod_cast hcnt
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hr]
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro q)
  let : IsProbabilityMeasure (expMeasure (Fintype.card ι)) := isProbabilityMeasure_expMeasure hp
  rw [measure_univ, mul_one]

/-- Ignoring all clocks outside the fixed enabled set preserves the uniform winner law. -/
theorem unit_subtype_first {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (q : Subtype p) :
    activeLaw (fun _ : ι => 1) ((fun x : ι → ℝ => fun i : Subtype p => x i.1) ⁻¹' firstSet q) =
      ENNReal.ofReal (1/(Fintype.card (Subtype p) : ℝ)) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have hpart := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => expMeasure 1) p
  have hfst := measurePreserving_fst (μ := Measure.pi fun _ : Subtype p => expMeasure 1)
    (ν := Measure.pi fun _ : {i : ι // ¬ p i} => expMeasure 1)
  exact ((hfst.comp hpart).measure_preimage (measurableSet_firstSet q).nullMeasurableSet).trans
    (unit_first_law q)

end OMA.TASEPClocks
end

-- Source module SuccessfulStep
section
/-! The actual first enabled key after any successful event, conditional on its completed history. -/

namespace OMA.TASEPClocks

open OMA.S_mo_463426 MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable local instance bundled_SuccessfulStep_propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev activeKey (N K : ℕ) (C : Mask) := {q : todoKey N K C // enabled N C q.1.1 q.1.2}

def precedesOtherActive {N K : ℕ} (C : Mask) (q : activeKey N K C) (ω : Tape N K) : Prop :=
  ∀ a : activeKey N K C, a ≠ q → eventTime (waitAt 1 ω) q.1.1 < eventTime (waitAt 1 ω) a.1.1

theorem active_remaining_eq {N K : ℕ} (hN : 0 < N) (C : Mask) (e : Key N K) (ω : Tape N K)
    (hL : exactLayer N K C (waitAt 1 ω) (eventTime (waitAt 1 ω) e)) (q : activeKey N K C) :
    eventResidual 1 C e ω q.1 = eventTime (waitAt 1 ω) q.1.1 - eventTime (waitAt 1 ω) e := by
  let w := waitAt 1 ω
  let T := eventTime w e
  let a := q.1.1
  have ht : 0 ≤ T := departure_nonneg N w (waitAt_nonneg 1 (by norm_num) _) _ _
  have hr : ready N w a.1 a.2 ≤ T :=
    (enabled_iff_ready_of_layer hN ht hL a.1.isLt (Nat.le_of_lt_succ a.2.isLt)).mp q.2
  have hf : T < departure N w (a.1.val+1) a.2 :=
    lt_of_not_ge (fun hh => q.1.2 ((hL _ a.1.isLt _ (Nat.le_of_lt_succ a.2.isLt)).mpr hh))
  rw [departure_eq_ready_add] at hf
  have hone : bondRate 1 a.2 = 1 := by simp [bondRate]
  change bondRate 1 a.2 * remaining T (ready N w a.1 a.2) (w a.1 a.2) =
    departure N w (a.1.val+1) a.2 - T
  rw [hone, one_mul, remaining_active hr hf.le, departure_eq_ready_add]

/-- Unit-rate successful-event kernel of the original finite exponential tape, at an
arbitrary actual completed event. Histories of positive or zero mass are both allowed. -/
theorem unit_active_winner {N K : ℕ} (hN : 0 < N) (C : Mask) (hc : isIdeal N C)
    (e : Key N K) (he : C e.1 e.2) {A : Set (doneKey N K C → ℝ)} (hA : MeasurableSet A)
    (q : activeKey N K C) :
    tapeLaw N K {ω | ω ∈ completedHistory 1 C e A ∧ precedesOtherActive C q ω} =
      tapeLaw N K (completedHistory 1 C e A) * ENNReal.ofReal (1/(Fintype.card (activeKey N K C) : ℝ)) := by
  let enabledKey (a : todoKey N K C) := enabled N C a.1.1 a.1.2
  let D : Set (todoKey N K C → ℝ) := (fun z : todoKey N K C → ℝ => fun a : activeKey N K C => z a.1) ⁻¹' firstSet q
  have hm : MeasurableSet D := (measurableSet_firstSet q).preimage (measurable_pi_lambda _ fun i => measurable_pi_apply i.1)
  have hfull := success_residual_law hN 1 (by norm_num) C hc e he hA hm
  have huniv : successEvent 1 C e A univ = completedHistory 1 C e A := by
    ext ω
    simp [successEvent, completedHistory]
  have hmass : activeLaw (fun _ : todoKey N K C => 1) D = ENNReal.ofReal (1/(Fintype.card (activeKey N K C) : ℝ)) :=
    unit_subtype_first enabledKey q
  rw [huniv, hmass] at hfull
  refine Eq.trans ?_ hfull
  apply congrArg (tapeLaw N K)
  ext ω
  have hmain (hl : exactLayer N K C (waitAt 1 ω) (eventTime (waitAt 1 ω) e)) :
      precedesOtherActive C q ω ↔ eventResidual 1 C e ω ∈ D := by
    have hval := active_remaining_eq hN C e ω hl
    have hlow : 0 ≤ eventResidual 1 C e ω q.1 := by
      exact mul_nonneg (bondRate_pos (by norm_num : (0:ℝ) < 1) _).le
        (remaining_nonneg _ _ _)
    change (∀ a : activeKey N K C, a ≠ q → eventTime (waitAt 1 ω) q.1.1 < eventTime (waitAt 1 ω) a.1.1) ↔
      0 ≤ eventResidual 1 C e ω q.1 ∧ ∀ i : {a : activeKey N K C // a ≠ q},
        eventResidual 1 C e ω q.1 < eventResidual 1 C e ω i.1.1
    constructor
    · intro h
      refine ⟨hlow, fun i => ?_⟩
      rw [hval q, hval i.1]
      exact sub_lt_sub_right (h i.1 i.2) _
    · rintro ⟨_, hw⟩ a ha
      have hz := hw (⟨a,ha⟩ : {b : activeKey N K C // b ≠ q})
      simp only [hval, sub_lt_sub_iff_right] at hz
      exact hz
  change ((ω ∈ completedHistory 1 C e A) ∧ precedesOtherActive C q ω) ↔ (ω ∈ successEvent 1 C e A D)
  constructor
  · rintro ⟨⟨hA',hL⟩,hw⟩
    exact ⟨hA',hL,(hmain hL).mp hw⟩
  · rintro ⟨hA',hL,hw⟩
    exact ⟨⟨hA',hL⟩,(hmain hL).mpr hw⟩


end OMA.TASEPClocks
end

-- Source module FrontierTime
section
/-! Strict positivity separates every unfinished service from its unfinished
prerequisites. The first event of the finite tape can always be identified by
racing only the currently enabled unfinished services. -/
namespace TasepFrontier

open OMA.S_mo_463426 OMA.TASEPClocks

noncomputable def eventTime {N K : ℕ} (w : Service) (p : Key N K) : ℝ :=
  departure N w (p.1.val+1) p.2.val

abbrev FinitePositive (N K : ℕ) (w : Service) : Prop :=
  ∀ k, k<K → ∀ b, b≤N → 0 < w k b

/-- If an unfinished key is disabled, an actual unfinished predecessor
has a strictly earlier departure. Row zero encodes the initial empty row
and is never required as a finite physical predecessor. -/
theorem earlier_predecessor {N K : ℕ} (hN : 0<N) {w : Service} (hw : FinitePositive N K w)
    (C : Mask) (p : Key N K) (hn : ¬ enabled N C p.1.val p.2.val) :
    ∃ q : Key N K, ¬ C q.1.val q.2.val ∧ eventTime w q < eventTime w p := by
  rcases p with ⟨⟨k,hk⟩,⟨b,hb⟩⟩
  change ¬ enabled N C k b at hn
  have hpos := hw k hk b (by omega)
  cases b with
  | zero =>
    cases k with
    | zero => exact False.elim (hn trivial)
    | succ k =>
      refine ⟨(⟨k, by omega⟩, ⟨1, by omega⟩), hn, ?_⟩
      change departure N w (k+1) 1 < departure N w ((k+1)+1) 0
      rw [departure_eq_ready_add N w (k+1) 0]
      change _ < departure N w (k+1) 1 + w (k+1) 0
      linarith
  | succ b =>
    have hl : departure N w (k+1) b ≤ ready N w k (b+1) := by
      rw [ready]
      split <;> first | exact le_max_left .. | rfl
    by_cases hleft : C k b
    · have hu : b+1<N ∧ ¬ known C k (b+2) := by
        by_contra! h
        exact hn ⟨hleft, fun hlt => h hlt⟩
      cases k with
      | zero => exact False.elim (hu.2 trivial)
      | succ k =>
        refine ⟨(⟨k, by omega⟩, ⟨b+2, by omega⟩), hu.2, ?_⟩
        change departure N w (k+1) (b+2) < departure N w ((k+1)+1) (b+1)
        rw [departure_eq_ready_add N w (k+1) (b+1), ready, if_pos hu.1]
        exact (le_max_right ..).trans_lt (lt_add_of_pos_right _ hpos)
    · refine ⟨(⟨k,hk⟩, ⟨b,by omega⟩), hleft, ?_⟩
      change departure N w (k+1) b < departure N w (k+1) (b+1)
      rw [departure_eq_ready_add N w k (b+1)]
      exact hl.trans_lt (lt_add_of_pos_right _ hpos)

/-- The frontier contains a candidate preceding every supplied unfinished
target. For a disabled target that precedence is strict. No assumption on
whether times of unrelated keys tie is used. -/
theorem frontier_before {N K : ℕ} (hN : 0<N) {w : Service} (hw : FinitePositive N K w)
    (C : Mask) (p : Key N K) (hp : ¬ C p.1.val p.2.val) :
    ∃ q : Key N K, ¬ C q.1.val q.2.val ∧ enabled N C q.1.val q.2.val ∧
      (q=p ∨ eventTime w q < eventTime w p) := by
  classical
  by_cases he : enabled N C p.1.val p.2.val
  · exact ⟨p,hp,he,Or.inl rfl⟩
  let U := Finset.univ.filter (fun q : Key N K => ¬ C q.1.val q.2.val)
  have hmem (q : Key N K) : q ∈ U ↔ ¬ C q.1.val q.2.val := by simp [U]
  obtain ⟨q,hq,hm⟩ := U.exists_min_image (eventTime w) ⟨p,(hmem p).2 hp⟩
  have hqfront : enabled N C q.1.val q.2.val := by
    by_contra hn
    obtain ⟨r,hr,hrt⟩ := earlier_predecessor hN hw C q hn
    exact (not_lt_of_ge (hm r ((hmem r).2 hr))) hrt
  obtain ⟨r,hr,hrt⟩ := earlier_predecessor hN hw C p he
  exact ⟨q, (hmem q).1 hq, hqfront, Or.inr ((hm r ((hmem r).2 hr)).trans_lt hrt)⟩

/-- An enabled unfinished service that wins strictly against every other
enabled unfinished service wins strictly against all other unfinished keys. -/
theorem strict_winner_global {N K : ℕ} (hN : 0<N) {w : Service} (hw : FinitePositive N K w)
    (C : Mask) (q : Key N K) (_hq : ¬ C q.1.val q.2.val) (_he : enabled N C q.1.val q.2.val)
    (win : ∀ r : Key N K, ¬ C r.1.val r.2.val → enabled N C r.1.val r.2.val → r ≠ q →
      eventTime w q < eventTime w r) :
    ∀ p : Key N K, ¬ C p.1.val p.2.val → p ≠ q → eventTime w q < eventTime w p := by
  intro p hp hpq
  obtain ⟨r,hr,hen,heq | hlt⟩ := frontier_before hN hw C p hp
  · subst r
    exact win p hp hen hpq
  · by_cases hrq : r=q
    · simpa only [hrq] using hlt
    · exact (win r hr hen hrq).trans hlt

/-- Version at an actual physical time: an unfinished service has a ready
unfinished predecessor no later than itself, with strictness unless it can
already start. -/
theorem frontier_at_time {N K : ℕ} (hN : 0<N) {w : Service} (hw : FinitePositive N K w)
    (C : Mask) {T : ℝ} (hT : 0≤T) (hC : exactLayer N K C w T) (p : Key N K)
    (hp : T < eventTime w p) :
    ∃ q : Key N K, T < eventTime w q ∧ ready N w q.1.val q.2.val ≤ T ∧
      (q=p ∨ eventTime w q < eventTime w p) := by
  have eqv (r : Key N K) : C r.1.val r.2.val ↔ eventTime w r ≤ T :=
    hC r.1.val r.1.isLt r.2.val (by omega)
  obtain ⟨q,hq,he,hlt⟩ := frontier_before hN hw C p (fun h => hp.not_ge ((eqv p).1 h))
  exact ⟨q,lt_of_not_ge (fun h => hq ((eqv q).2 h)),
    (enabled_iff_ready_of_layer hN hT hC q.1.isLt (by omega)).1 he,hlt⟩

end TasepFrontier
end

-- Source module NoTies
section
/-! The original finite product exponential tape has pairwise distinct
departure times almost surely. Freeze all lexicographically earlier services.
The later key's own independent atomless exponential would have to equal a
measurable number computed entirely from the frozen services for a tie. -/
namespace TasepFrontier

open OMA.S_mo_463426 OMA.TASEPClocks MeasureTheory ProbabilityTheory Set
noncomputable local instance bundled_NoTies_propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

private def bundled_NoTies_before (a b : ℕ) : Mask := fun i j => i<a ∨ i=a ∧ j<b

private theorem bundled_NoTies_before_ideal (N a b : ℕ) : isIdeal N (bundled_NoTies_before a b) := by
  intro k j h
  unfold bundled_NoTies_before at h
  cases j with
  | zero =>
    cases k with
    | zero => trivial
    | succ k => change k<a ∨ k=a ∧ 1<b; omega
  | succ j =>
    constructor
    · change k<a ∨ k=a ∧ j<b
      omega
    · intro _
      cases k with
      | zero => trivial
      | succ k => change k<a ∨ k=a ∧ j+2<b; omega

private theorem bundled_NoTies_before_enabled (N a b : ℕ) : enabled N (bundled_NoTies_before a b) a b := by
  cases b with
  | zero =>
    cases a with
    | zero => trivial
    | succ k => exact Or.inl (by omega)
  | succ j =>
    constructor
    · exact Or.inr ⟨rfl, by omega⟩
    · intro _
      cases a with
      | zero => trivial
      | succ k => exact Or.inl (by omega)

/-- A real threshold measurable in a subcollection of the tape almost
surely differs from any other single tape coordinate outside the subcollection. -/
theorem unobserved_ae_ne {N K : ℕ} (C : Mask) (p : Key N K) (hp : ¬ C p.1.val p.2.val)
    (f : (doneKey N K C → ℝ) → ℝ) (hf : Measurable f) :
    ∀ᵐ ω ∂tapeLaw N K, ω p ≠ f (fun i => ω i.val) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let : NullSingletonClass (expMeasure 1) := by unfold expMeasure gammaMeasure; infer_instance
  let i : todoKey N K C := ⟨p,hp⟩
  let μ := Measure.pi (fun _ : doneKey N K C => expMeasure 1)
  let ν := Measure.pi (fun _ : todoKey N K C => expMeasure 1)
  let P (z : (doneKey N K C → ℝ) × (todoKey N K C → ℝ)) := z.2 i ≠ f z.1
  have hm : MeasurableSet {z | P z} :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) (hf.comp measurable_fst)).compl
  have hprod : ∀ᵐ z ∂μ.prod ν, P z := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    apply Filter.Eventually.of_forall
    intro x
    exact (measurePreserving_eval (fun _ : todoKey N K C => expMeasure 1) i).quasiMeasurePreserving.ae
      ((expMeasure 1).ae_ne (f x))
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Key N K => expMeasure 1)
    (fun r : Key N K => C r.1.val r.2.val)
  exact he.quasiMeasurePreserving.ae hprod

private theorem bundled_NoTies_earlier_ae_time_ne {N K : ℕ} (α : ℝ) (hα : 0<α) (p q : Key N K)
    (hq : bundled_NoTies_before p.1.val p.2.val q.1.val q.2.val) :
    ∀ᵐ ω ∂tapeLaw N K, eventTime (waitAt α ω) p ≠ eventTime (waitAt α ω) q := by
  let C := bundled_NoTies_before p.1.val p.2.val
  have hp : ¬ C p.1.val p.2.val := by simp [C,bundled_NoTies_before]
  have hi := bundled_NoTies_before_ideal N p.1.val p.2.val
  have he := bundled_NoTies_before_enabled N p.1.val p.2.val
  let F (x : doneKey N K C → ℝ) :=
    bondRate α p.2.val * (departure N (knownWait α C x) (q.1.val+1) q.2.val -
      ready N (knownWait α C x) p.1.val p.2.val)
  have hF : Measurable F := measurable_const.mul
    ((measurable_departure_family N _ (measurable_knownWait α C) _ _).sub
      (measurable_ready_family N _ (measurable_knownWait α C) _ _))
  filter_upwards [tape_ae_positive N K, unobserved_ae_ne C p hp F hF] with ω hω hz
  let x : doneKey N K C → ℝ := fun i => ω i.val
  have hrv := ready_congr_enabled N C hi (waitAt α ω) (knownWait α C x)
    (fun a b h => knownWait_agrees α C ω h) p.1.val p.2.val he
  have hdv := departure_congr_known N C hi (waitAt α ω) (knownWait α C x)
    (fun a b h => knownWait_agrees α C ω h) (q.1.val+1) q.2.val hq
  intro htime
  apply hz
  change ω p = bondRate α p.2.val * (departure N (knownWait α C x) (q.1.val+1) q.2.val -
      ready N (knownWait α C x) p.1.val p.2.val)
  rw [←hrv, ←hdv]
  change departure N (waitAt α ω) (p.1.val+1) p.2.val = departure N (waitAt α ω) (q.1.val+1) q.2.val at htime
  rw [departure_eq_ready_add, waitAt_key α ω p (hω p).le] at htime
  have hh : ω p / bondRate α p.2.val =
      departure N (waitAt α ω) (q.1.val+1) q.2.val - ready N (waitAt α ω) p.1.val p.2.val := by linarith
  rw [mul_comm]
  exact (div_eq_iff (bondRate_pos hα _).ne').1 hh

/-- No two distinct keys of the original clipped finite exponential tape
finish simultaneously, for every strictly positive inlet rate. -/
theorem tape_ae_distinct_times (N K : ℕ) (α : ℝ) (hα : 0<α) :
    ∀ᵐ ω ∂tapeLaw N K, Function.Injective (eventTime (N:=N) (K:=K) (waitAt α ω)) := by
  have h : ∀ p q : Key N K, ∀ᵐ ω ∂tapeLaw N K,
      p ≠ q → eventTime (waitAt α ω) p ≠ eventTime (waitAt α ω) q := by
    intro p q
    by_cases hpq : p=q
    · exact Filter.Eventually.of_forall (fun _ hne => False.elim (hne hpq))
    by_cases hlt : bundled_NoTies_before p.1.val p.2.val q.1.val q.2.val
    · filter_upwards [bundled_NoTies_earlier_ae_time_ne α hα p q hlt] with ω hh
      exact fun _ => hh
    · have hgt : bundled_NoTies_before q.1.val q.2.val p.1.val p.2.val := by
        have hne : ¬ (p.1.val=q.1.val ∧ p.2.val=q.2.val) := by
          rintro ⟨a,b⟩
          exact hpq (Prod.ext (Fin.ext a) (Fin.ext b))
        unfold bundled_NoTies_before at *
        omega
      filter_upwards [bundled_NoTies_earlier_ae_time_ne α hα q p hgt] with ω hh
      exact fun _ => Ne.symm hh
  have all := ae_all_iff.2 (fun p => ae_all_iff.2 (h p))
  filter_upwards [all] with ω hh
  intro p q hpq
  by_contra hn
  exact (hh p q hn) hpq

end TasepFrontier
end

-- Source module HistoryHazard
section
/-! The actual exponential tape branches uniformly over the enabled keys after
every prescribed strict history. Disjoint histories also disintegrate the mass of any terminal event. -/
noncomputable section
namespace TasepChronology
open OMA.S_mo_463426 OMA.TASEPClocks TasepFrontier TasepWindow MeasureTheory Set
open scoped ENNReal
noncomputable local instance bundled_HistoryHazard_propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Choices {N K : ℕ} (l : List (Key N K)) := activeKey N K (historyMask l)

theorem positive_wait {N K : ℕ} (ω : Tape N K) (hω : ∀ q, 0 < ω q) :
    FinitePositive N K (waitAt 1 ω) := by
  intro k hk b hb
  let q : Key N K := (⟨k,hk⟩,⟨b,by omega⟩)
  have hp := hω q
  have he := waitAt_key 1 ω q hp.le
  simp [bondRate] at he
  simpa only [←he] using hp

theorem choice_ne {N K : ℕ} {l : List (Key N K)} {a b : Choices l}
    (h : a ≠ b) : a.val.val ≠ b.val.val := by
  intro he
  exact h (Subtype.ext (Subtype.ext he))

theorem child_mass {N K : ℕ} (hN : 0 < N) (p : Key N K) (v : List (Key N K))
    (hc : isIdeal N (historyMask (p::v))) (q : Choices (p::v)) :
    tapeLaw N K (event (q.val.val::p::v)) = tapeLaw N K (event (p::v)) *
      ENNReal.ofReal (1/(Fintype.card (Choices (p::v)):ℝ)) := by
  let l := p::v
  let C := historyMask l
  have hq : q.val.val ∉ l := fun h => q.val.2 ((historyMask_key l _).mpr h)
  have he : C p.1 p.2 := (historyMask_key l _).mpr (by simp [l])
  have eqev := event_eq_cut p v hc
  have ae : event (q.val.val::l) =ᵐ[tapeLaw N K]
      {ω | ω ∈ completedHistory 1 C p (historyData l) ∧ precedesOtherActive C q ω} := by
    filter_upwards [tape_ae_positive N K] with ω hω
    apply propext
    change strictHistory (timeOf (waitAt 1 ω)) (q.val.val::l) ↔
      ω ∈ completedHistory 1 C p (historyData l) ∧ precedesOtherActive C q ω
    rw [next_prefix]
    rw [←show event l = completedHistory 1 C p (historyData l) from eqev]
    constructor
    · rintro ⟨hv,_,hw⟩
      refine ⟨hv, fun a ha => hw a.val.val (fun h => a.val.2 ((historyMask_key l _).mpr h))
        (choice_ne ha)⟩
    · rintro ⟨hv,hwin⟩
      refine ⟨hv,hq,?_⟩
      have hstrict := strict_winner_global hN (positive_wait ω hω) C q.val.val q.val.2 q.2
        (fun r hr hen hne => hwin ⟨⟨r,hr⟩,hen⟩ (fun h => hne (congrArg (fun a : Choices l => a.val.val) h)))
      intro r hr hn
      exact hstrict r (fun h => hr ((historyMask_key l _).mp h)) hn
  exact (measure_congr ae).trans <| (unit_active_winner hN C hc p he (measurable_historyData l) q).trans
    (by rw [eqev])

theorem children_cover {N K : ℕ} (hN : 0 < N) (l : List (Key N K))
    (hrem : ∃ r : Key N K, r ∉ l) :
    event l =ᵐ[tapeLaw N K] (⋃ q : Choices l, event (q.val.val::l)) := by
  classical
  filter_upwards [tape_ae_positive N K, tape_ae_distinct_times N K 1 (by norm_num)] with ω hω hn
  apply propext
  change ω ∈ event l ↔ ω ∈ (⋃ q : Choices l, event (q.val.val::l))
  rw [Set.mem_iUnion]
  constructor
  · intro hv
    let d : Key N K → ℝ := timeOf (waitAt 1 ω)
    let U := Finset.univ.filter (fun r : Key N K => r ∉ l)
    have hu (r : Key N K) : r ∈ U ↔ r ∉ l := by simp [U]
    obtain ⟨z,hz⟩ := hrem
    obtain ⟨r,hr,hmin⟩ := U.exists_min_image d ⟨z,(hu z).mpr hz⟩
    have hout := (hu r).mp hr
    have hC : ¬ historyMask l r.1 r.2 := fun h => hout ((historyMask_key l r).mp h)
    have hen : enabled N (historyMask l) r.1 r.2 := by
      obtain ⟨q,hq,heq,he | he⟩ := frontier_before hN (positive_wait ω hω) (historyMask l) r hC
      · simpa [he] using heq
      · exact False.elim ((not_lt_of_ge (hmin q ((hu q).mpr (fun h => hq ((historyMask_key l q).mpr h))))) he)
    refine ⟨⟨⟨r,hC⟩,hen⟩,(next_prefix d r l).mpr ⟨hv,hout,?_⟩⟩
    intro t ht hne
    exact lt_of_le_of_ne (hmin t ((hu t).mpr ht)) (fun h => hne (hn h).symm)
  · rintro ⟨q,hq⟩
    exact ((next_prefix _ _ _).mp hq).1

theorem children_sum {N K : ℕ} (hN : 0 < N) (l : List (Key N K))
    (hrem : ∃ r : Key N K, r ∉ l) (B : Set (Tape N K)) (hB : MeasurableSet B) :
    tapeLaw N K (event l ∩ B) = ∑ q : Choices l, tapeLaw N K (event (q.val.val::l) ∩ B) := by
  classical
  have ha := children_cover hN l hrem
  have he : (event l ∩ B : Set (Tape N K)) =ᵐ[tapeLaw N K] ⋃ q : Choices l, (event (q.val.val::l) ∩ B) := by
    filter_upwards [ha] with ω hω
    apply propext
    change (ω ∈ event l ∧ ω ∈ B) ↔ ω ∈ ⋃ q : Choices l, (event (q.val.val::l) ∩ B)
    have hi : (ω ∈ event l) ↔ (ω ∈ ⋃ q : Choices l, event (q.val.val::l)) := Iff.of_eq hω
    rw [hi, Set.mem_iUnion, Set.mem_iUnion]
    exact exists_and_right.symm
  rw [measure_congr he, measure_iUnion, tsum_fintype]
  · intro q r hqr
    exact (distinct_children l q.val.val r.val.val (choice_ne hqr)).mono Set.inter_subset_left Set.inter_subset_left
  · exact fun q => (measurable_event _).inter hB

end TasepChronology
end
end

-- Source module TransitEstimate
section
/-! Bounds for a tagged crossing with fresh unit-rate service clocks at entry. -/
noncomputable section

open TasepWindow TasepPathTail TASEPStationaryPrefix TasepStationary TASEPTransfer
open OMA.S_mo_463426 MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TasepEntrance

/-- Use a bounded coordinate outside the physical rectangle to make the tape map total. -/
def idx (B n : ℕ) : Fin (B+1) := ⟨min n B, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def encode (B off p : ℕ) (v : ℕ × ℕ) : Fin (B+1) × Fin (B+1) :=
  (idx B (off+v.1), idx B (p-v.1+v.2))

def service (B : ℕ) (ω : Tape B (B+1)) (i b : ℕ) : ℝ :=
  max 0 (ω (idx B i, idx B b))

theorem injective_rectangle (B off p h : ℕ) (h₁ : off+p ≤ B) (h₂ : p+h ≤ B) :
    Set.InjOn (encode B off p) {v : ℕ × ℕ | v.1 ≤ p ∧ v.2 ≤ h} := by
  rintro ⟨i,b⟩ ⟨hi,hb⟩ ⟨k,c⟩ ⟨hk,hc⟩ he
  change i ≤ p at hi
  change k ≤ p at hk
  change b ≤ h at hb
  change c ≤ h at hc
  have hrow := congrArg (fun z : Fin (B+1) × Fin (B+1) => z.1.val) he
  have hcol := congrArg (fun z : Fin (B+1) × Fin (B+1) => z.2.val) he
  change min (off+i) B = min (off+k) B at hrow
  change min (p-i+b) B = min (p-k+c) B at hcol
  rw [min_eq_left (by omega : off+i ≤ B), min_eq_left (by omega : off+k ≤ B)] at hrow
  rw [min_eq_left (by omega : p-i+b ≤ B), min_eq_left (by omega : p-k+c ≤ B)] at hcol
  congr 1 <;> omega

local instance (B : ℕ) : IsProbabilityMeasure (tapeLaw B (B+1)) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold tapeLaw
  infer_instance

def eventProb (B : ℕ) (E : Set (Tape B (B+1))) : ℝ := (tapeLaw B (B+1) E).toReal

theorem eventProb_mono (B : ℕ) {E F : Set (Tape B (B+1))} (h : E ⊆ F) :
    eventProb B E ≤ eventProb B F := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

theorem eventProb_le_one (B : ℕ) (E : Set (Tape B (B+1))) : eventProb B E ≤ 1 := by
  simpa [eventProb] using eventProb_mono B (Set.subset_univ E)

theorem decay_from_chernoff (x : ℝ≥0∞) (m j : ℕ) (hsize : m ≤ 39*j)
    (htail : ENNReal.ofReal (Real.exp (80*(j:ℝ)/2)) * x ≤ (2:ℝ≥0∞)^m) :
    x.toReal ≤ (1/2:ℝ)^j := by
  have hreal := ENNReal.toReal_mono (by finiteness : (2:ℝ≥0∞)^m ≠ ⊤) htail
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_pow] at hreal
  change Real.exp (80*(j:ℝ)/2) * x.toReal ≤ (2:ℝ)^m at hreal
  have htwo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hfac : (2:ℝ)^(40*j) ≤ Real.exp (80*(j:ℝ)/2) := calc
    _ ≤ (Real.exp 1)^(40*j) := pow_le_pow_left₀ (by norm_num) htwo _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hp := (mul_le_mul_of_nonneg_right hfac
    (ENNReal.toReal_nonneg : 0 ≤ x.toReal)).trans
      (hreal.trans (pow_le_pow_right₀ (by norm_num) hsize))
  apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^(40*j) by positivity)).mp
  calc
    _ ≤ (2:ℝ)^(39*j) := hp
    _ = 2^(40*j) * (1/2:ℝ)^j := by
      rw [show 40*j = 39*j+j by omega, pow_add, mul_assoc, ← mul_pow]
      norm_num

/-- An explicit exponential tail for a sheared rectangle of independent service times. -/
theorem rectangle_eighty (B off p h j : ℕ) (h₁ : off+p ≤ B) (h₂ : p+h ≤ B)
    (hsize : 2*(p+h)+1 ≤ 39*j) :
    eventProb B {ω | 80*(j:ℝ) ≤ passage (fun v => max 0 (ω (encode B off p v))) p h}
      ≤ (1/2:ℝ)^j :=
  decay_from_chernoff _ _ _ hsize
    (passage_tail p h (encode B off p) (injective_rectangle B off p h h₁ h₂) (80*(j:ℝ)))

/-- A realized tagged crossing in a window with j available holes, on the physical tape. -/
theorem tagged_eighty (w : List Bool) (B off j : ℕ) (hj : 0 < j) (hh : j ≤ holes w)
    (h₁ : off+particles w ≤ B) (h₂ : particles w+(j-1) ≤ B)
    (hsize : 2*(particles w+(j-1))+1 ≤ 39*j) :
    eventProb B {ω | 80*(j:ℝ) < tag w (fun i b => service B ω (off+i) b) j}
      ≤ (1/2:ℝ)^j := by
  apply (eventProb_mono B _).trans (rectangle_eighty B off (particles w) (j-1) j h₁ h₂ hsize)
  intro ω hω
  exact (le_of_lt hω).trans (tag_le_passage w _ (fun _ _ => le_max_left _ _) j hj hh)

theorem sumWords_congr_length (m : ℕ) (f g : List Bool → ℝ)
    (h : ∀ w, w.length = m → f w = g w) : sumWords m f = sumWords m g := by
  exact le_antisymm (sumWords_mono_length _ _ _ fun w hw => (h w hw).le)
    (sumWords_mono_length _ _ _ fun w hw => (h w hw).ge)

theorem conditionalVacantPrefix_nonneg (w : List Bool) (t : ℕ) :
    0 ≤ conditionalVacantPrefix w t := by
  rw [conditionalVacantPrefix, vacant_prefix_weight, vacant_prefix_weight, empty_weight]
  exact div_nonneg (sumWords_nonneg t fun v => by exact_mod_cast (weight_positive (w++v)).le)
    (kernel_nonneg _ _)

/-- The conditional stationary law of a prefix marginalizes over the entire suffix. -/
theorem sum_suffix (w : List Bool) (t : ℕ) :
    sumWords t (fun v => conditionalVacantPrefix (w++v) 0) = conditionalVacantPrefix w t := by
  let Z := kernel (t+w.length) 0
  calc
    _ = sumWords t (fun v => Z⁻¹ * (weight (w++v) : ℝ)) := by
      apply sumWords_congr_length
      intro v hv
      rw [conditionalVacantPrefix, vacant_prefix_weight, vacant_prefix_weight, empty_weight]
      simp only [zero_add, List.length_append, hv]
      change (weight ((w++v)++[]) : ℝ) / kernel (w.length+t) 0 = Z⁻¹ * (weight (w++v) : ℝ)
      rw [List.append_nil, Nat.add_comm w.length t, div_eq_mul_inv, mul_comm]
    _ = Z⁻¹ * prefixWeight w t := sumWords_scale t _ _
    _ = _ := by
      rw [conditionalVacantPrefix, vacant_prefix_weight, vacant_prefix_weight, empty_weight,
        div_eq_mul_inv, mul_comm]
      
/-- Sum over complete entry configurations and their conditional future failure probabilities. -/
def mixture (m t : ℕ) (failure : List Bool → ℝ) : ℝ :=
  sumWords (m+t) fun w => conditionalVacantPrefix w 0 * failure w

theorem mixture_le (m t j : ℕ) (failure : List Bool → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hOne : ∀ w, failure w ≤ 1)
    (hGood : ∀ u v : List Bool, u.length = m → v.length = t → j < holes u → failure (u++v) ≤ q) :
    mixture m t failure ≤ fewHoles m t j + q := by
  unfold mixture
  rw [← sumWords_concat]
  calc
    _ ≤ sumWords m (fun u => (if holes u ≤ j then conditionalVacantPrefix u t else 0) +
          q * conditionalVacantPrefix u t) := by
      apply sumWords_mono_length
      intro u hu
      have hs (c : ℝ) (hc : ∀ v : List Bool, v.length = t → failure (u++v) ≤ c) :
          (sumWords t fun v => conditionalVacantPrefix (u++v) 0 * failure (u++v))
            ≤ c * conditionalVacantPrefix u t := by
        calc
          _ ≤ sumWords t (fun v => c * conditionalVacantPrefix (u++v) 0) := by
            apply sumWords_mono_length
            intro v hv
            rw [mul_comm c]
            exact mul_le_mul_of_nonneg_left (hc v hv) (conditionalVacantPrefix_nonneg _ _)
          _ = _ := by rw [sumWords_scale, sum_suffix]
      by_cases h : holes u ≤ j
      · rw [if_pos h]
        have h₁ := hs 1 fun v _ => hOne _
        have h₂ := mul_nonneg hq (conditionalVacantPrefix_nonneg u t)
        linarith
      · simpa [h] using hs q (fun v hv => hGood u v hu hv (by omega))
    _ = _ := by rw [sumWords_add, sumWords_scale, conditional_total_one, mul_one, fewHoles]


end TasepEntrance
end
end

-- Source module EmptyRectangle
section
/-! Rectangles directly on the original particle/bond tape, starting at the
actual entry time. No resampling or assumption about the entrance state is used. -/
noncomputable section
namespace TasepEmpty

open OMA.S_mo_463426 OMA.TASEPClocks TasepPathTail TasepEntrance MeasureTheory
open scoped ENNReal

/-- Erase squares outside the real chain. Only the remaining cells require distinct clocks. -/
theorem masked_tail {N K : ℕ} (i h : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (e : ℕ × ℕ → Fin K × Fin (N+1)) (he : Set.InjOn e {v | P v}) (t : ℝ) :
    ENNReal.ofReal (Real.exp (t/2)) *
      tapeLaw N K {ω | t ≤ passage (fun v => if P v then max 0 (ω (e v)) else 0) i h}
        ≤ (2:ℝ≥0∞)^(2*(i+h)+1) := by
  let imagePath (s : Finset (ℕ×ℕ)) := (s.filter P).image e
  let F := (rectanglePaths i h).image imagePath
  have hl (s : Finset (Fin K × Fin (N+1))) (hs : s ∈ F) : s.card ≤ i+h+1 := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (rectangle_length hr))
  have hc : F.card ≤ 2^(i+h) := Finset.card_image_le.trans (rectangle_count i h)
  have hsub : {ω : Tape N K | t ≤ passage (fun v => if P v then max 0 (ω (e v)) else 0) i h} ⊆
      ⋃ s ∈ F, {ω | t ≤ ∑ v ∈ s, max 0 (ω v)} := by
    intro ω hω
    obtain ⟨r,hr,heq⟩ := attains_passage (fun v => if P v then max 0 (ω (e v)) else 0) i h
    apply Set.mem_iUnion₂.mpr
    refine ⟨imagePath r, Finset.mem_image_of_mem _ hr, ?_⟩
    change t ≤ ∑ v ∈ (r.filter P).image e, max 0 (ω v)
    have hinj (a : ℕ × ℕ) (ha : a ∈ r.filter P) (b : ℕ × ℕ) (hb : b ∈ r.filter P)
        (hab : e a = e b) : a = b :=
      he (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    rw [Finset.sum_image hinj, Finset.sum_filter]
    exact (show t ≤ _ from hω).trans_eq heq
  have hcast : (F.card : ℝ≥0∞) ≤ (2:ℝ≥0∞)^(i+h) := by exact_mod_cast hc
  apply (mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)).trans
  apply (family_markov F (i+h+1) hl t).trans
  calc
    _ ≤ (2:ℝ≥0∞)^(i+h)*2^(i+h+1) := mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = _ := by rw [←pow_add]; congr 1; omega

/-- If the last member of a diagonal has entered, every older member has passed
the corresponding bond. This includes completed exits. -/
theorem diagonal (N : ℕ) (w : Service) (hw : ∀ k b, 0 ≤ w k b) (k b : ℕ) (hb : b ≤ N) :
    departure N w k b ≤ departure N w (k+b) 0 := by
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    exact (no_overtaking N w hw k b (by omega)).trans
      (by simpa only [show k+(b+1) = (k+1)+b by omega] using ih (k+1) (by omega))

/-- The bond at row i and column h. The lower boundary h=-1 is the entry-time diagonal. -/
def bond (s i h : ℕ) : ℕ := s-i+h+1

def validCell (N s : ℕ) (v : ℕ×ℕ) : Prop := v.1 ≤ s ∧ bond s v.1 v.2 ≤ N

instance (N s : ℕ) : DecidablePred (validCell N s) := fun _ => instDecidableAnd

def readCell (N off s : ℕ) (v : ℕ×ℕ) : Fin (off+s+1) × Fin (N+1) :=
  (idx (off+s) (off+v.1), idx N (bond s v.1 v.2))

theorem readCell_injective (N off s : ℕ) :
    Set.InjOn (readCell N off s) {v | validCell N s v} := by
  rintro ⟨i,h⟩ ⟨hi,hb⟩ ⟨i',h'⟩ ⟨hi',hb'⟩ he
  change i ≤ s at hi
  change i' ≤ s at hi'
  change bond s i h ≤ N at hb
  change bond s i' h' ≤ N at hb'
  have h₁ := congrArg (fun z : Fin (off+s+1) × Fin (N+1) => z.1.val) he
  have h₂ := congrArg (fun z : Fin (off+s+1) × Fin (N+1) => z.2.val) he
  change min (off+i) (off+s) = min (off+i') (off+s) at h₁
  change min (bond s i h) N = min (bond s i' h') N at h₂
  rw [min_eq_left (by omega : off+i ≤ off+s), min_eq_left (by omega : off+i' ≤ off+s)] at h₁
  rw [min_eq_left hb, min_eq_left hb'] at h₂
  simp only [bond] at h₂
  congr 1 <;> omega

private theorem bundled_EmptyRectangle_rise_nonneg (z : ℕ×ℕ → ℝ) (hz : ∀ v, 0 ≤ z v) (i h : ℕ) :
    0 ≤ passage z i h := by
  induction i,h using rectanglePaths.induct with
  | case1 => simpa only [passage] using hz (0,0)
  | case2 i ih => simpa only [passage] using add_nonneg ih (hz (i+1,0))
  | case3 h ih => simpa only [passage] using add_nonneg ih (hz (0,h+1))
  | case4 i h ih _ =>
    simpa only [passage] using
      add_nonneg (ih.trans (le_max_left _ (passage z (i+1) h))) (hz (i+1,h+1))

private theorem bundled_EmptyRectangle_rise_eq (z : ℕ×ℕ → ℝ) (hz : ∀ v, 0 ≤ z v) (i h : ℕ) :
    passage z i h = max (if h = 0 then 0 else passage z i (h-1))
                         (if i = 0 then 0 else passage z (i-1) h) + z (i,h) := by
  cases i <;> cases h <;> simp [passage, max_comm, bundled_EmptyRectangle_rise_nonneg z hz]

/-- Once an older row has cleared the right edge of the indicated rectangle,
the original absolute times are dominated by its last-passage process. -/
theorem cut_le_rectangle (N off s H : ℕ) (w : Service) (hw : ∀ k b, 0 ≤ w k b)
    (z : ℕ×ℕ → ℝ) (hz : ∀ v, 0 ≤ z v)
    (hc : ∀ i h, i ≤ s → bond s i h ≤ N → w (off+i) (bond s i h) ≤ z (i,h))
    (hbase : departure N w off (min N (s+H+2)) ≤ departure N w (off+s+1) 0)
    (i h : ℕ) (hi : i ≤ s) (hh : h ≤ H) (hb : bond s i h ≤ N) :
    departure N w (off+i+1) (bond s i h) ≤ departure N w (off+s+1) 0 + passage z i h := by
  let T := departure N w (off+s+1) 0
  induction i using Nat.strong_induction_on generalizing h with
  | h i prev =>
    induction h using Nat.strong_induction_on with
    | h h left =>
      let a := if h = 0 then 0 else passage z i (h-1)
      let c := if i = 0 then 0 else passage z (i-1) h
      have ha : departure N w (off+i+1) (s-i+h) ≤ T+a := by
        by_cases hh0 : h = 0
        · subst h
          have hd := diagonal N w hw (off+i+1) (s-i) (by unfold bond at hb; omega)
          simpa [a, T, show off+i+1+(s-i) = off+s+1 by omega] using hd
        · have he : bond s i (h-1) = s-i+h := by unfold bond; omega
          simpa [a, hh0, he] using left (h-1) (by omega) (by omega)
            (by unfold bond at hb ⊢; omega)
      have hbnd : bond s i h < N → departure N w (off+i) (bond s i h+1) ≤ T+c := by
        intro hlt
        by_cases hi0 : i = 0
        · subst i
          have hp : bond s 0 h+1 ≤ min N (s+H+2) := by unfold bond at hlt ⊢; omega
          simpa [c, T] using (departure_mono_bond N w hw off hp).trans hbase
        · have he : bond s (i-1) h = bond s i h+1 := by unfold bond; omega
          have hk : off+(i-1)+1 = off+i := by omega
          simpa [c, hi0, he, hk] using prev (i-1) (by omega) h (by omega) hh (by omega)
      have hready : ready N w (off+i) (bond s i h) ≤ T+max a c := by
        change (if s-i+h+1 < N then max (departure N w (off+i+1) (s-i+h))
            (departure N w (off+i) (s-i+h+2)) else departure N w (off+i+1) (s-i+h)) ≤ _
        split_ifs with hlt
        · exact max_le (ha.trans (by gcongr; exact le_max_left _ _))
            ((hbnd hlt).trans (by gcongr; exact le_max_right _ _))
        · exact ha.trans (by gcongr; exact le_max_left _ _)
      rw [departure_eq_ready_add, bundled_EmptyRectangle_rise_eq z hz]
      change _ ≤ T + (max a c + z (i,h))
      linarith [hready, hc i h hi hb]

end TasepEmpty
end
end

-- Source module EmptyTransit
section
/-! Transit tails on the exact initially empty model and tape from MO-463426. -/
noncomputable section
namespace TasepEmpty

open OMA.S_mo_463426 OMA.TASEPClocks TasepPathTail TasepEntrance
open MeasureTheory ProbabilityTheory
open scoped ENNReal

local instance (N K : ℕ) : IsProbabilityMeasure (tapeLaw N K) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold tapeLaw
  infer_instance

/-- A checkable clearance condition by the time the tagged particle enters. The condition is
automatic if the older row is the empty initial row or is far enough ahead to have exited. -/
def cleared {N : ℕ} (off s j : ℕ) (α : ℝ) (ω : Tape N (off+s+1)) : Prop :=
  departure N (waitAt α ω) off (min N (s+j+1)) ≤ departure N (waitAt α ω) (off+s+1) 0

/-- The actual probability of simultaneous clearance and a slow tagged journey, on the
original tape. No independence between clearance at admission and service times is required. -/
theorem cleared_slow (N off s H : ℕ) (α : ℝ) (hα : 0 < α) (hj : H+1 ≤ N)
    (hsize : 2*(s+H)+1 ≤ 39*(H+1)) :
    tapeLaw N (off+s+1) {ω | cleared off s (H+1) α ω ∧ 80*((H+1:ℕ):ℝ) < transit α (H+1) ω}
      ≤ ENNReal.ofReal ((1/2:ℝ)^(H+1)) := by
  let t : ℝ := 80*((H+1:ℕ):ℝ)
  let e := readCell N off s
  let z (ω : Tape N (off+s+1)) (v : ℕ×ℕ) : ℝ :=
    if validCell N s v then max 0 (ω (e v)) else 0
  let F : Set (Tape N (off+s+1)) := {ω | t ≤ passage (z ω) s H}
  have hsub : {ω | cleared off s (H+1) α ω ∧ t < transit α (H+1) ω} ⊆ F := by
    intro ω ⟨hcl, hslow⟩
    have hw := waitAt_nonneg α hα ω
    have hz (v) : 0 ≤ z ω v := by dsimp [z]; split <;> positivity
    have hread (i h : ℕ) (hi : i ≤ s) (hb : bond s i h ≤ N) :
        waitAt α ω (off+i) (bond s i h) ≤ z ω (i,h) := by
      have hrow : off+i < off+s+1 := by omega
      have hcol : bond s i h < N+1 := by omega
      have hnz : bond s i h ≠ 0 := by simp [bond]
      have hv : validCell N s (i,h) := ⟨hi,hb⟩
      simp only [waitAt, hrow, hcol, dif_pos, hnz, if_false, z, hv, if_true, e, readCell,
        idx, min_eq_left (Nat.add_le_add_left hi off), min_eq_left hb, le_refl]
    have hbase : departure N (waitAt α ω) off (min N (s+H+2)) ≤
        departure N (waitAt α ω) (off+s+1) 0 := by
      simpa only [cleared, show s+(H+1)+1 = s+H+2 by omega] using hcl
    have hrect := cut_le_rectangle N off s H _ hw _ hz hread hbase s H le_rfl le_rfl
      (by simpa [bond] using hj)
    simp only [bond, Nat.sub_self, zero_add] at hrect
    change t < departure N _ (off+s+1) (H+1) - departure N _ (off+s+1) 0 at hslow
    change t ≤ passage (z ω) s H
    linarith
  have htail := masked_tail s H (validCell N s) e (readCell_injective N off s) t
  have hreal := decay_from_chernoff (tapeLaw N (off+s+1) F) _ (H+1) hsize htail
  apply (measure_mono hsub).trans
  calc
    _ = ENNReal.ofReal (tapeLaw N (off+s+1) F).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- In a rectangle reaching the empty row or the outlet, clearance is automatic at entry. -/
theorem cleared_at_boundary (N off s j : ℕ) (α : ℝ) (hα : 0 < α) (hN : 0 < N)
    (h : off = 0 ∨ N ≤ s+1) (ω : Tape N (off+s+1)) : cleared off s j α ω := by
  have hw := waitAt_nonneg α hα ω
  unfold cleared
  rcases h with rfl | h
  · exact (departure_nonneg N _ hw _ _)
  · apply (departure_mono_bond N _ hw off (Nat.min_le_left _ _)).trans
    apply (diagonal N _ hw off N le_rfl).trans
    exact labels_mono N _ hw 0 hN (by omega)

/-- For every positive inlet rate and every label and chain length with min(N,K)≤18j,
the original empty-chain tagged transit has an explicit exponential tail, with the exit included. -/
theorem empty_eighty (N K j : ℕ) (α : ℝ) (hα : 0 < α) (hK : 0 < K)
    (hj : 0 < j) (hN : j ≤ N) (hnear : min N K ≤ 18*j) :
    tapeLaw N K {ω | 80*(j:ℝ) < transit α j ω} ≤ ENNReal.ofReal ((1/2:ℝ)^j) := by
  let d := min N K
  let s := d-1
  let off := K-d
  have hd : 0 < d := by dsimp [d]; omega
  have hds : s+1 = d := by dsimp [s]; omega
  have hef : off+s+1 = K := by dsimp [off, s, d]; omega
  have hb : off = 0 ∨ N ≤ s+1 := by dsimp [off, s, d]; omega
  obtain ⟨H,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hsize : 2*(s+H)+1 ≤ 39*(H+1) := by change d ≤ 18*(H+1) at hnear; omega
  have result := cleared_slow N off s H α hα hN hsize
  have hall (ω : Tape N (off+s+1)) := cleared_at_boundary N off s (H+1) α hα (by omega) hb ω
  simp only [hall, true_and] at result
  let Q (k : ℕ) := tapeLaw N k {ω | 80*((H+1:ℕ):ℝ) < transit α (H+1) ω} ≤
    ENNReal.ofReal ((1/2:ℝ)^(H+1))
  exact (congrArg Q hef).mp result

end TasepEmpty
end
end

-- Source module EmptyPrefix
section
/-! A reduction on the original tape to the single entrance-configuration statistic.
The last-passage bound is unconditional, even though the entrance is a random time. -/
noncomputable section
namespace TasepEmpty

open OMA.S_mo_463426 OMA.TASEPClocks TasepWindow TASEPStationaryPrefix MeasureTheory
open scoped ENNReal

theorem prefix_before_rank (w : List Bool) (m k : ℕ) (hm : m ≤ w.length)
    (hk : particles (w.take m) ≤ k) : m ≤ leftSite w k := by
  have h := leftSite_append_offset (w.take m) (w.drop m) (k-particles (w.take m))
  rw [List.take_append_drop, Nat.add_sub_of_le hk, List.length_take, min_eq_left hm] at h
  omega

/-- If the first 10j downstream cells contain more than j holes, the 9j-th particle ahead
has either left already or has passed bond 10j when the tagged particle enters. -/
theorem holes_give_clearance (N off s j : ℕ) (α : ℝ) (hα : 0 < α) (_hj : 0 < j)
    (hN : 10*j+1 ≤ N) (hs : s+1 = 9*j) (ω : Tape N (off+s+1))
    (hh : j < holes ((entranceWord N (waitAt α ω) (off+s+1)).take (10*j))) :
    cleared off s j α ω := by
  let K := off+s+1
  let σ := waitAt α ω
  let T := departure N σ K 0
  let e := firstPresent N σ K-1
  let w := entranceWord N σ K
  have h₀ : 0 < N := by omega
  have hw := waitAt_nonneg α hα ω
  obtain ⟨hlen, count, hex, halign⟩ := entrance_alignment N h₀ σ hw K (by dsimp [K]; omega)
  change w.length+1 = N at hlen
  change e+particles w+1 = K at count
  change departure N σ e N ≤ T at hex
  have ha (i : ℕ) (hi : i < particles w) :
      atSite N σ T (e+i+1) (leftSite (true::w) (particles w-i)) := halign i hi
  have hm : 10*j ≤ w.length := by omega
  have key : s+j+1 = 10*j := by omega
  unfold cleared
  rw [key, min_eq_right (by omega : 10*j ≤ N)]
  change departure N σ off (10*j) ≤ T
  by_cases he : off ≤ e
  · exact (departure_mono_bond N σ hw off (by omega : 10*j ≤ N)).trans
      ((exits_mono N h₀ σ hw he).trans hex)
  · let i := off-e-1
    have hi : i < particles w := by dsimp [K] at count; dsimp [i]; omega
    have heq : e+i+1 = off := by dsimp [i]; omega
    have hq : particles w-i = s+1 := by dsimp [K] at count; dsimp [i]; omega
    have ha' := (ha i hi).2.1
    rw [heq, hq, leftSite] at ha'
    have hcount := particles_add_holes (w.take (10*j))
    rw [List.length_take, min_eq_left hm] at hcount
    change j < holes (w.take (10*j)) at hh
    have hsit := prefix_before_rank w (10*j) s hm (by omega)
    exact (departure_mono_bond N σ hw off (show 10*j ≤ leftSite w s+1 by omega)).trans ha'

def blockedPrefix {N K : ℕ} (α : ℝ) (j : ℕ) (ω : Tape N K) : Prop :=
  holes ((entranceWord N (waitAt α ω) K).take (10*j)) ≤ j

/-- For every actual tag, the only additional term is a probability of a static
occupancy event on the original tape at that tag's admission. -/
theorem original_tail_union (N K j : ℕ) (α : ℝ) (hα : 0 < α)
    (hK : 0 < K) (hj : 0 < j) (hN : j ≤ N) :
    tapeLaw N K {ω | 80*(j:ℝ) < transit α j ω} ≤
      tapeLaw N K {ω | blockedPrefix α j ω} + ENNReal.ofReal ((1/2:ℝ)^j) := by
  by_cases hearly : min N K ≤ 18*j
  · exact (empty_eighty N K j α hα hK hj hN hearly).trans (le_add_of_nonneg_left zero_le)
  · let off := K-9*j
    let s := 9*j-1
    have hs : s+1 = 9*j := by dsimp [s]; omega
    have hK' : off+s+1 = K := by dsimp [off,s]; omega
    have hn : 10*j+1 ≤ N := by omega
    obtain ⟨H,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    let K' := off+s+1
    let S : Set (Tape N K') := {ω | 80*((H+1:ℕ):ℝ) < transit α (H+1) ω}
    let B : Set (Tape N K') := {ω | blockedPrefix α (H+1) ω}
    let A : Set (Tape N K') := {ω | cleared off s (H+1) α ω ∧ ω ∈ S}
    have hsub : S ⊆ B ∪ A := by
      intro ω hω
      by_cases hb : ω ∈ B
      · exact Or.inl hb
      · apply Or.inr
        refine ⟨holes_give_clearance N off s (H+1) α hα hj hn hs ω ?_, hω⟩
        change ¬ holes ((entranceWord N (waitAt α ω) K').take (10*(H+1))) ≤ H+1 at hb
        exact Nat.lt_of_not_ge hb
    have ht := cleared_slow N off s H α hα hN (by omega)
    have h := (measure_mono (μ := tapeLaw N K') hsub).trans
      ((measure_union_le B A).trans (add_le_add le_rfl ht))
    let Q (k : ℕ) := tapeLaw N k {ω | 80*((H+1:ℕ):ℝ) < transit α (H+1) ω} ≤
      tapeLaw N k {ω | blockedPrefix α (H+1) ω} + ENNReal.ofReal ((1/2:ℝ)^(H+1))
    exact (congrArg Q hK').mp h

end TasepEmpty
end
end

-- Source module EntranceEvents
section
/-! Measurability of the true entry blockage and the unique first event on the original tape. -/

namespace OMA.TASEPClocks

open OMA.S_mo_463426 MeasureTheory Set TasepWindow
open scoped ENNReal

private theorem bundled_EntranceEvents_measurable_departure_tape {N K : ℕ} (α : ℝ) (k b : ℕ) :
    Measurable (fun ω : Tape N K => departure N (waitAt α ω) k b) := by
  apply measurable_departure_family
  intro i j
  unfold waitAt
  split_ifs <;> fun_prop

theorem measurableSet_aheadSite {N K : ℕ} (α : ℝ) (i : ℕ) :
    MeasurableSet {ω : Tape N K | i ∈ aheadSites N (waitAt α ω) K} := by
  classical
  have hd := bundled_EntranceEvents_measurable_departure_tape (N := N) (K := K) α
  let G (k : ℕ) : Set (Tape N K) := {ω | departure N (waitAt α ω) k i ≤ departure N (waitAt α ω) K 0 ∧
      departure N (waitAt α ω) K 0 < departure N (waitAt α ω) k (i+1)}
  have hG (k) : MeasurableSet (G k) :=
    (measurableSet_le (hd k i) (hd K 0)).inter (measurableSet_lt (hd K 0) (hd k (i+1)))
  have memSite (ω : Tape N K) : i ∈ aheadSites N (waitAt α ω) K ↔
      i < N ∧ 0 < i ∧ ∃ k, 0 < k ∧ k < K ∧ atSite N (waitAt α ω) (departure N (waitAt α ω) K 0) k i := by
    simp [aheadSites]
  by_cases hi : i < N ∧ 0 < i
  · have eq : {ω : Tape N K | i ∈ aheadSites N (waitAt α ω) K} =
        ⋃ k : {k : ℕ // 0 < k ∧ k < K}, G k.1 := by
      ext ω
      change i ∈ aheadSites N (waitAt α ω) K ↔ _
      rw [memSite ω, Set.mem_iUnion]
      constructor
      · rintro ⟨_,_,k,hpos,hk,hsite⟩
        exact ⟨⟨k,hpos,hk⟩,hsite.2⟩
      · rintro ⟨⟨k,hpos,hk⟩,hsite⟩
        exact ⟨hi.1,hi.2,k,hpos,hk,hi.1,hsite⟩
    rw [eq]
    exact .iUnion fun k => hG k.1
  · have eq : {ω : Tape N K | i ∈ aheadSites N (waitAt α ω) K} = ∅ := by
      ext ω
      change i ∈ aheadSites N (waitAt α ω) K ↔ False
      rw [memSite ω]
      exact iff_false_intro fun h => hi ⟨h.1,h.2.1⟩
    rw [eq]
    exact MeasurableSet.empty

/-- The entire downstream word read at the actual tagged entry is a measurable observable. -/
theorem measurableSet_entranceWord_preimage {N K : ℕ} (α : ℝ) (W : Set (List Bool)) :
    MeasurableSet {ω : Tape N K | entranceWord N (waitAt α ω) K ∈ W} := by
  classical
  let bits (ω : Tape N K) (b : Fin (N-1)) := decide (b.val+1 ∈ aheadSites N (waitAt α ω) K)
  have hm (b : Fin (N-1)) : Measurable (fun ω => bits ω b) := by
    let S := {ω : Tape N K | b.val+1 ∈ aheadSites N (waitAt α ω) K}
    have he : (fun ω => bits ω b) = S.piecewise (fun _ => true) (fun _ => false) := by
      funext ω
      by_cases h : b.val+1 ∈ aheadSites N (waitAt α ω) K <;> simp [bits, S, h]
    rw [he]
    exact Measurable.piecewise (measurableSet_aheadSite α _) measurable_const measurable_const
  have hb : Measurable bits := measurable_pi_lambda _ hm
  let S : Set (Fin (N-1) → Bool) := {v | List.ofFn v ∈ W}
  exact (Set.to_countable S).measurableSet.preimage hb

theorem measurableSet_blockedPrefix {N K : ℕ} (α : ℝ) (j : ℕ) :
    MeasurableSet {ω : Tape N K | TasepEmpty.blockedPrefix α j ω} := by
  let S : Set (List Bool) := {w | TASEPStationaryPrefix.holes (w.take (10*j)) ≤ j}
  exact measurableSet_entranceWord_preimage α S

/-- An initially empty chain's first inlet event precedes every other keyed success. -/
theorem first_inlet_precedes {N K : ℕ} (ω : Tape N (K+1)) (hω : ∀ q, 0 < ω q)
    (q : Key N (K+1)) (hne : q ≠ (0,0)) :
    eventTime (waitAt 1 ω) ((0,0) : Key N (K+1)) < eventTime (waitAt 1 ω) q := by
  let w : Service := waitAt 1 ω
  have hw := waitAt_nonneg (N := N) (K := K+1) 1 (by norm_num) ω
  have hpos (v : Key N (K+1)) : 0 < w v.1 v.2 := by
    change 0 < waitAt 1 ω v.1 v.2
    rw [waitAt_key 1 ω v (hω v).le]
    exact div_pos (hω v) (bondRate_pos (by norm_num) _)
  have hin : Monotone (fun n => departure N w n 0) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [departure_eq_ready_add]
    exact (departure_mono_bond N w hw n (by omega : 0 ≤ 1)).trans (le_add_of_nonneg_right (hw n 0))
  obtain ⟨⟨k,hk⟩,⟨b,hb⟩⟩ := q
  change departure N w 1 0 < departure N w (k+1) b
  cases k with
  | zero =>
    cases b with
    | zero => exact False.elim (hne (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))))
    | succ b =>
      have hr : departure N w 1 b ≤ ready N w 0 (b+1) := by
        by_cases h : b+1 < N <;> simp [ready,h]
      have hp : 0 < w 0 (b+1) := hpos (⟨0,hk⟩,⟨b+1,hb⟩)
      rw [departure_eq_ready_add N w 0 (b+1)]
      exact ((departure_mono_bond N w hw 1 (Nat.zero_le b)).trans hr).trans_lt (lt_add_of_pos_right _ hp)
  | succ k =>
    have hp : 0 < w (k+1) 0 := hpos (⟨k+1,hk⟩,⟨0, Nat.zero_lt_succ N⟩)
    have hprev : departure N w 1 0 ≤ departure N w (k+1) 1 :=
      (hin (by omega : 1 ≤ k+1)).trans (departure_mono_bond N w hw _ (by omega : 0 ≤ 1))
    have hs : departure N w 1 0 < departure N w (k+2) 0 := by
      rw [departure_eq_ready_add N w (k+1) 0]
      exact hprev.trans_lt (lt_add_of_pos_right _ hp)
    exact hs.trans_le (departure_mono_bond N w hw _ (Nat.zero_le b))

/-- Probability-one initial node for the finite successful-event chronology. -/
theorem first_entry_event (N K : ℕ) :
    tapeLaw N (K+1) (TasepChronology.event [((0,0) : Key N (K+1))]) = 1 := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let : IsProbabilityMeasure (tapeLaw N (K+1)) := by unfold tapeLaw; infer_instance
  apply (mem_ae_iff_prob_eq_one (TasepChronology.measurable_event _)).mp
  filter_upwards [tape_ae_positive N (K+1)] with ω hω
  change TasepChronology.strictHistory _ _
  constructor
  · simp [TasepChronology.inOrder]
  · intro p hp q hq
    have he : p = (0,0) := by simpa using hp
    subst p
    exact first_inlet_precedes ω hω q (by simpa using hq)

end OMA.TASEPClocks
end

-- Source module ServiceRing
section
/-! A unique completed physical service has exactly the Palm word transition. -/
namespace TasepWindow
open OMA.S_mo_463426 OMA.TASEPClocks

def raiseFlux (f : ℕ → ℕ) (b q : ℕ) : ℕ := if q = b then f q+1 else f q

theorem word_after_raise (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ) (b : ℕ) (hb : b ≤ N)
    (hsl : ∀ s, s < N → f (s+1) ≤ f s ∧ f s ≤ f (s+1)+1) (hact : bondActive N f b) :
    fluxWord N (raiseFlux f b) = ringAt (fluxWord N f) b := by
  apply List.ext_getElem
  · simp [ringAt_length, fluxWord]
  · intro q hl hr
    have hq : q < N := by simpa [fluxWord] using hl
    have hlocal := hsl q hq
    cases b with
    | zero =>
      simp only [ringAt, ↓reduceIte, List.getElem_set, fluxWord, List.getElem_ofFn, raiseFlux]
      by_cases h : q=0
      · subst q
        simpa using hlocal.1
      · simp [h, Ne.symm h]
    | succ a =>
      have ha : a < N := by omega
      have hlen : (fluxWord N f).length = N := by simp [fluxWord]
      by_cases hout : a+1=N
      · have rr : ringAt (fluxWord N f) (a+1) = (fluxWord N f).set a false := by
          rw [ringAt, if_neg (by omega), if_pos (hout.trans hlen.symm)]
          simp
        simp only [rr]
        simp only [List.getElem_set, fluxWord, List.getElem_ofFn, raiseFlux]
        by_cases h : q=a
        · subst q
          simp [show ¬f (a+1)+1 < f a by omega]
        · have hx : q ≠ a+1 := by omega
          simp [h, Ne.symm h, hx]
      · have hab : a+1<N := by omega
        have ha₁ : f (a+1)<f a ∧ ¬f (a+2)<f (a+1) := by
          simpa [bondActive, hout, occupied] using hact
        have read₁ : (fluxWord N f).getD a false = true := by
          rw [fluxWord_leaf _ _ _ ha]
          exact decide_eq_true ha₁.1
        have read₂ : (fluxWord N f).getD (a+1) false = false := by
          rw [fluxWord_leaf _ _ _ hab]
          exact decide_eq_false ha₁.2
        have rr : ringAt (fluxWord N f) (a+1) = ((fluxWord N f).set a false).set (a+1) true := by
          rw [ringAt, if_neg (by omega), if_neg (fun he => hout (he.trans hlen))]
          simp only [Nat.add_sub_cancel, read₁, read₂, Bool.true_and, Bool.true_or]
        simp only [rr]
        simp only [List.getElem_set, fluxWord, List.getElem_ofFn, raiseFlux]
        by_cases he : q=a
        · subst q
          simp [show ¬f (a+1)+1 < f a by omega]
        · by_cases hd : q=a+1
          · subst q
            simpa using hlocal.1
          · simp [he, Ne.symm he, hd, Ne.symm hd]

private theorem bundled_ServiceRing_counts_equal {K x y : ℕ} (hx : x ≤ K) (hy : y ≤ K)
    (h : ∀ l, l < K → (l < x ↔ l < y)) : x=y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have := (h x (by omega)).mpr hxy
    omega
  · exact hxy
  · have := (h y (by omega)).mp hxy
    omega

/-- When exactly one new key is inserted in the true finite completion table,
the entire word at the later cut is the uniform chain's single-bond move at
the earlier cut. No unrelated jump or independent waiting-time hypothesis is
hidden in this deterministic comparison. -/
theorem word_after_single_service (N K : ℕ) (hN : 0 < N) (σ : Service)
    (hσ : ∀ k b, 0 ≤ σ k b) (T U : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (k b : ℕ) (hk : k < K) (hb : b ≤ N)
    (hp : ready N σ k b ≤ T ∧ T < departure N σ (k+1) b)
    (one : ∀ l, l < K → ∀ q, q ≤ N →
        (departure N σ (l+1) q ≤ U ↔ departure N σ (l+1) q ≤ T ∨ (l=k ∧ q=b))) :
    fluxWord N (flux N K σ U) = ringAt (fluxWord N (flux N K σ T)) b := by
  obtain ⟨hkey,ha⟩ := (pending_iff N K hN σ hσ T hT k b hk hb).mp hp
  let f := flux N K σ T
  let g := flux N K σ U
  have fr (q : ℕ) (hq : q ≤ N) : g q = raiseFlux f b q := by
    apply bundled_ServiceRing_counts_equal (flux_le_labels N K σ U q)
    · by_cases h : q=b
      · subst q
        simp [raiseFlux, f, ← hkey]
        omega
      · exact (show raiseFlux f b q = f q by simp [raiseFlux,h]).le.trans (flux_le_labels _ _ _ _ _)
    · intro l hl
      have ho := one l hl q hq
      rw [completed_iff_flux N K hN σ hσ U hU (l+1) q hl hq,
          completed_iff_flux N K hN σ hσ T hT (l+1) q hl hq] at ho
      change (l+1 ≤ g q ↔ l+1 ≤ f q ∨ (l=k ∧ q=b)) at ho
      by_cases he : q=b
      · subst q
        change k = f b at hkey
        rw [show raiseFlux f b b = f b+1 by simp [raiseFlux]]
        change l < g b ↔ l < f b + 1
        omega
      · simp [raiseFlux,he] at ho ⊢
        exact ho
  calc
    _ = fluxWord N (raiseFlux f b) := by
      apply List.ext_getElem
      · simp [fluxWord]
      · intro q hl hr
        have hq : q < N := by simpa [fluxWord] using hl
        simp only [fluxWord, List.getElem_ofFn]
        change decide (g (q+1)<g q) = _
        rw [fr _ hq, fr _ hq.le]
    _ = _ := word_after_raise N hN f b hb (flux_slope N K hN σ hσ T hT) ha

end TasepWindow
end

-- Source module FirstEvent
section
namespace TasepWindow
open OMA.S_mo_463426 OMA.TASEPClocks

/-- For positive waiting times the strict winner among enabled unfinished
keys is the only new event completed by its finishing time. Keys whose clock
has not started require a strictly earlier unfinished prerequisite. -/
theorem winner_single_completion (N K : ℕ) (hN : 0 < N) (σ : Service)
    (hpos : ∀ l, l < K → ∀ q, q ≤ N → 0 < σ l q) (T : ℝ) (hT : 0 ≤ T)
    (k b : ℕ) (hp : T < departure N σ (k+1) b)
    (winner : ∀ l, l < K → ∀ q, q ≤ N →
      (ready N σ l q ≤ T ∧ T < departure N σ (l+1) q) →
      ¬ (l=k ∧ q=b) → departure N σ (k+1) b < departure N σ (l+1) q) :
    ∀ l, l < K → ∀ q, q ≤ N →
      (departure N σ (l+1) q ≤ departure N σ (k+1) b ↔
        departure N σ (l+1) q ≤ T ∨ (l=k ∧ q=b)) := by
  let U := departure N σ (k+1) b
  have identify : ∀ l, l < K → ∀ q, q ≤ N → T < departure N σ (l+1) q →
      departure N σ (l+1) q ≤ U → l=k ∧ q=b := by
    intro l
    induction l using Nat.strong_induction_on with
    | h l prior =>
      intro hl q
      induction q using Nat.strong_induction_on with
      | h q same =>
        intro hq hlate hby
        by_cases he : ready N σ l q ≤ T
        · by_contra hn
          exact (not_lt_of_ge hby) (winner l hl q hq ⟨he,hlate⟩ hn)
        · have waitpos : ready N σ l q < departure N σ (l+1) q := by
            rw [departure_eq_ready_add]
            exact lt_add_of_pos_right _ (hpos l hl q hq)
          have own (s : ℕ) (hs : s < q) (ha : T < departure N σ (l+1) s)
              (hd : departure N σ (l+1) s < departure N σ (l+1) q) : False := by
            obtain ⟨hl',hs'⟩ := same s hs (by omega) ha (hd.le.trans hby)
            have hh : U < departure N σ (l+1) q := by simpa [U,hl',hs'] using hd
            exact (not_lt_of_ge hby) hh
          have older (s : ℕ) (hs : s ≤ N) (ha : T < departure N σ l s)
              (hd : departure N σ l s < departure N σ (l+1) q) : False := by
            cases l with
            | zero => exact (not_lt_of_ge hT) ha
            | succ l =>
              obtain ⟨hl',hs'⟩ := prior l (by omega) (by omega) s hs ha (hd.le.trans hby)
              have hh : U < departure N σ (l+1+1) q := by simpa [U,hl',hs'] using hd
              exact (not_lt_of_ge hby) hh
          exfalso
          have hlateR := lt_of_not_ge he
          cases q with
          | zero => exact older 1 hN hlateR waitpos
          | succ r =>
            by_cases hinside : r+1 < N
            · simp only [ready, if_pos hinside] at hlateR waitpos
              rcases lt_max_iff.mp hlateR with hs | ho
              · exact own r (by omega) hs ((le_max_left _ _).trans_lt waitpos)
              · exact older (r+2) (by omega) ho ((le_max_right _ _).trans_lt waitpos)
            · simp only [ready, if_neg hinside] at hlateR waitpos
              exact own r (by omega) hlateR waitpos
  intro l hl q hq
  constructor
  · intro hby
    by_cases h : departure N σ (l+1) q ≤ T
    · exact Or.inl h
    · exact Or.inr (identify l hl q hq (lt_of_not_ge h) hby)
  · rintro (h | ⟨rfl,rfl⟩)
    · exact h.trans hp.le
    · exact le_rfl

end TasepWindow
end

-- Source module ActualScheduledRing
section
namespace TasepWindow
open OMA.S_mo_463426 OMA.TASEPClocks

def wordActive (w : List Bool) (b : ℕ) : Prop :=
  if b=0 then w.getD 0 false = false else
  if b=w.length then w.getD (b-1) false = true else
  w.getD (b-1) false = true ∧ w.getD b false = false

private theorem bundled_ActualScheduledRing_set_eq_iff (w : List Bool) (b : ℕ) (hb : b<w.length) (v : Bool) :
    w.set b v = w ↔ v = w.getD b false := by
  constructor
  · intro h
    have he := congrArg (fun a : List Bool => a.getD b false) h
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_set_self hb,Option.getD_some] using he
  · rintro rfl
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      using List.set_getElem_self hb

theorem ring_changed_iff_wordActive (w : List Bool) (hN : 0 < w.length) (b : ℕ) (hb : b ≤ w.length) :
    ringAt w b ≠ w ↔ wordActive w b := by
  cases b with
  | zero =>
    simp only [ringAt, wordActive, ↓reduceIte, ne_eq, bundled_ActualScheduledRing_set_eq_iff _ _ hN]
    cases w.getD 0 false <;> decide
  | succ a =>
    have ha : a < w.length := by omega
    by_cases he : a+1 = w.length
    · simp only [ringAt, wordActive, Nat.add_one_ne_zero, if_false, if_pos he, Nat.add_sub_cancel,
        ne_eq, bundled_ActualScheduledRing_set_eq_iff _ _ ha]
      cases w.getD a false <;> decide
    · have hb' : a+1 < w.length := by omega
      simp only [ringAt, wordActive, Nat.add_one_ne_zero, if_false, if_neg he, Nat.add_sub_cancel]
      let x := w.getD a false
      let y := w.getD (a+1) false
      change ((w.set a (x && y)).set (a+1) (x || y) ≠ w) ↔ x=true ∧ y=false
      by_cases h : x=true ∧ y=false
      · obtain ⟨hx,hy⟩ := h
        rw [hx,hy]
        simp only [Bool.true_and, Bool.true_or, and_self, iff_true]
        intro eq
        have hr := congrArg (fun v : List Bool => v.getD a false) eq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show a+1 ≠ a by omega),
          List.getElem?_set_self ha, Option.getD_some] at hr
        change false = x at hr
        simp [hx] at hr
      · have hx : (x && y) = x := by cases hxx : x <;> cases hyy : y <;> simp_all
        have hy : (x || y) = y := by cases hxx : x <;> cases hyy : y <;> simp_all
        rw [hx,hy,(bundled_ActualScheduledRing_set_eq_iff w a ha x).mpr rfl,(bundled_ActualScheduledRing_set_eq_iff w (a+1) hb' y).mpr rfl]
        simp [h]

theorem ring_changed_iff_active (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ) (b : ℕ) (hb : b ≤ N) :
    ringAt (fluxWord N f) b ≠ fluxWord N f ↔ bondActive N f b := by
  have hlen : (fluxWord N f).length=N := by simp [fluxWord]
  rw [ring_changed_iff_wordActive _ (by omega) _ (by omega)]
  cases b with
  | zero =>
    simp only [wordActive,bondActive,↓reduceIte]
    rw [fluxWord_leaf N f 0 hN]
    simp [occupied]
  | succ a =>
    have ha : a<N := by omega
    by_cases h : a+1=N
    · simp only [wordActive,bondActive,Nat.add_one_ne_zero,if_false,hlen,if_pos h,Nat.add_sub_cancel]
      rw [fluxWord_leaf N f a ha]
      simp [occupied]
    · have h₁ : a+1<N := by omega
      simp only [wordActive,bondActive,Nat.add_one_ne_zero,if_false,hlen,if_neg h,Nat.add_sub_cancel]
      rw [fluxWord_leaf N f a ha,fluxWord_leaf N f (a+1) h₁]
      simp [occupied]

/-- Current post-admission word agrees site by site with the actual occupied
downstream bitmap previously used to restart the tagged service clocks. -/
theorem entry_flux_word (N K : ℕ) (hN : 0 < N) (hK : 0 < K)
    (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (hstay : departure N σ K 0 < departure N σ K 1) :
    fluxWord N (flux N K σ (departure N σ K 0)) = true :: entranceWord N σ K := by
  classical
  let T := departure N σ K 0
  let f := flux N K σ T
  have ht : 0 ≤ T := departure_nonneg _ _ hσ _ _
  have h0 : occupied f 0 := (occupied_iff_atSite N K hN σ hσ T ht 0 hN).mpr
    ⟨K,hK,le_rfl,hN,le_rfl,hstay⟩
  apply List.ext_getElem
  · simp [fluxWord, entranceWord_length]
    omega
  · intro s hl hr
    have hs : s < N := by simpa [fluxWord] using hl
    cases s with
    | zero =>
      simp only [fluxWord, List.getElem_ofFn, List.getElem_cons_zero]
      exact decide_eq_true h0
    | succ s =>
      have heq : occupied f (s+1) ↔ s+1 ∈ aheadSites N σ K := by
        rw [occupied_iff_atSite N K hN σ hσ T ht _ hs]
        simp only [aheadSites, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨k,hk,hkK,hat⟩
          have hne : k ≠ K := by
            intro H
            subst k
            exact (not_lt_of_ge ((departure_mono_bond N σ hσ K (by omega : 1 ≤ s+1)).trans hat.2.1)) hstay
          exact ⟨hs,by omega,k,hk,by omega,hat⟩
        · rintro ⟨_,_,k,hk,hkK,hat⟩
          exact ⟨k,hk,hkK.le,hat⟩
      simp only [fluxWord, List.getElem_ofFn, List.getElem_cons_succ, entranceWord]
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq, occupied, f, T] using heq

/-- The next successful service is identified solely by competition among
currently legal bonds. Its one physical ring updates the entire original word. -/
theorem word_at_winner (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (hpos : ∀ l, l<K → ∀ q, q≤N → 0 < σ l q) (T : ℝ) (hT : 0 ≤ T)
    (k b : ℕ) (hk : k<K) (hb : b≤N) (hp : ready N σ k b ≤ T ∧ T < departure N σ (k+1) b)
    (winner : ∀ l, l<K → ∀ q, q≤N →
      (ready N σ l q ≤ T ∧ T < departure N σ (l+1) q) →
      ¬ (l=k ∧ q=b) → departure N σ (k+1) b < departure N σ (l+1) q) :
    fluxWord N (flux N K σ (departure N σ (k+1) b)) =
      ringAt (fluxWord N (flux N K σ T)) b :=
  word_after_single_service N K hN σ hσ T _ hT (hT.trans hp.2.le) k b hk hb hp
    (winner_single_completion N K hN σ hpos T hT k b hp.2 winner)


theorem flux_before_target (N K : ℕ) (hN : 0 < N) (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b)
    (T : ℝ) (hT : 0 ≤ T) (hbefore : T < departure N σ K 0) (b : ℕ) (hb : b ≤ N) :
    flux N K σ T b < K := by
  by_contra! h
  have hd := (completed_iff_flux N K hN σ hσ T hT K b le_rfl hb).mpr h
  exact (not_lt_of_ge ((departure_mono_bond N σ hσ K (Nat.zero_le b)).trans hd)) hbefore

/-- Direct interface for a finite list of actual distinct completed keys. -/
theorem history_ring_iff_unique_key (N K : ℕ) (hN : 0 < N)
    (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b) (T : ℝ) (hT : 0 ≤ T)
    (hbefore : T < departure N σ K 0) (l : List (Fin K × Fin (N+1))) (hn : l.Nodup)
    (hL : exactLayer N K (historyMask l) σ T) (b : ℕ) (hb : b ≤ N) :
    ringAt (fluxWord N (historyFlux l)) b ≠ fluxWord N (historyFlux l) ↔
      ∃! k : Fin K, enabled N (historyMask l) k b ∧ ¬ historyMask l k b := by
  rw [historyWord_eq_fluxWord N K hN σ hσ T hT l hn hL,
      ring_changed_iff_active N hN _ b hb]
  exact active_iff_unique_key N K hN σ hσ T hT _ hL b hb
    (flux_before_target N K hN σ hσ T hT hbefore b hb)

theorem tag_stays_at_entry (N K : ℕ) (hK : 0 < K) (σ : Service) (hp : 0 < σ (K-1) 1) :
    departure N σ K 0 < departure N σ K 1 := by
  cases K with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hp
    rw [departure_eq_ready_add N σ k 1]
    have hr : departure N σ (k+1) 0 ≤ ready N σ k 1 := by
      by_cases h : 1 < N <;> simp [ready,h]
    exact hr.trans_lt (lt_add_of_pos_right _ hp)

/-- A successful entry history read directly as an entrance tail. -/
theorem history_at_entry (N K : ℕ) (hN : 0 < N) (hK : 0 < K) (σ : Service)
    (hσ : ∀ k b, 0 ≤ σ k b) (hp : 0 < σ (K-1) 1)
    (l : List (Fin K × Fin (N+1))) (hn : l.Nodup)
    (hL : exactLayer N K (historyMask l) σ (departure N σ K 0)) :
    fluxWord N (historyFlux l) = true :: entranceWord N σ K := by
  rw [historyWord_eq_fluxWord N K hN σ hσ _ (departure_nonneg _ _ hσ _ _) _ hn hL]
  exact entry_flux_word N K hN hK σ hσ (tag_stays_at_entry N K hK σ hp)

end TasepWindow
end

-- Source module UniformStationary
section
/-! The generator and the uniformized Markov kernel of the finite unit-rate,
open exclusion chain, including all inactive-bond self-loops. A configuration
is read left to right; the empty list is given the harmless identity kernel. -/
namespace TasepPalm

open TasepStationary TASEPStationaryPrefix TASEPTransfer

abbrev Obs := List Bool → ℝ
abbrev W (w : List Bool) : ℝ := (weight w : ℝ)

/-- Unnormalized averages over the positive stationary weights of all words
on `n+1` sites. -/
def mass (n : ℕ) (f : Obs) : ℝ := sumWords (n+1) (fun w => W w * f w)

noncomputable def law (n : ℕ) (f : Obs) : ℝ := mass n f / kernel (n+1) 0

/-- All clocks other than the inlet. At a `10` bond the two symbols become
`01`; the same formula leaves each inactive bond unchanged. The final term
sets the rightmost symbol to zero, so an inactive exit also retains a self-loop. -/
def other (f : Obs) (p : List Bool) (a : Bool) : List Bool → ℝ
  | [] => f (p++[false])
  | b::s => f (p++(a && b)::(a || b)::s) + other f (p++[a]) b s

noncomputable def invRate (tail : List Bool) : ℝ := ((tail.length : ℝ) + 2)⁻¹

/-- Uniformized update at a uniformly chosen one of N+1 bond clocks. -/
noncomputable def step (f : Obs) : Obs
  | [] => f []
  | a::s => invRate s * (f (true::s) + other f [] a s)

/-- Subkernel for no successful entry on this ring. An occupied inlet
retains its self-loop when its clock rings. -/
noncomputable def miss (f : Obs) : Obs
  | [] => f []
  | a::s => invRate s * ((if a then f (true::s) else 0) + other f [] a s)

/-- Reward on the actual directed inlet transition, evaluated using both the
before and after configurations. -/
noncomputable def mark (g : List Bool → List Bool → ℝ) : Obs
  | false::s => invRate s * g (false::s) (true::s)
  | _ => 0

noncomputable def hit (f : Obs) : Obs := mark (fun _ post => f post)

private theorem bundled_UniformStationary_other_const (p : List Bool) (a : Bool) (s : List Bool) :
    other (fun _ => 1) p a s = (s.length : ℝ)+1 := by
  induction s generalizing p a with
  | nil => simp [other]
  | cons b s ih => simp only [other, ih, List.length_cons, Nat.cast_add, Nat.cast_one]; ring

theorem step_one (w : List Bool) : step (fun _ => 1) w = 1 := by
  cases w with
  | nil => rfl
  | cons a s => simp only [step, bundled_UniformStationary_other_const, invRate]; field_simp; ring

theorem split_step (f : Obs) (w : List Bool) : miss f w + hit f w = step f w := by
  cases w with
  | nil => simp [miss, hit, mark, step]
  | cons a s => cases a <;> simp [miss, hit, mark, step]; ring

private theorem bundled_UniformStationary_localWeak (f : Obs) (p s : List Bool) :
    (∑ a : Bool, ∑ b : Bool,
      (W (p++a::b::s) * (f (p++(a && b)::(a || b)::s) - f (p++a::b::s)) -
       (bondFlux p a b s : ℝ)*f (p++a::b::s))) = 0 := by
  simp [bondFlux]
  ring

private def bundled_UniformStationary_err (f : Obs) (p : List Bool) (a : Bool) (s : List Bool) : ℝ :=
  W (p++a::s)*(other f p a s - ((s.length:ℝ)+1)*f (p++a::s)) -
    ((interior p a s + outlet p a s : ℤ) : ℝ)*f (p++a::s)

private theorem bundled_UniformStationary_err_cons (f : Obs) (p : List Bool) (a b : Bool) (s : List Bool) :
    bundled_UniformStationary_err f p a (b::s) =
      (W (p++a::b::s) * (f (p++(a && b)::(a || b)::s) - f (p++a::b::s)) -
       (bondFlux p a b s : ℝ) * f (p++a::b::s)) + bundled_UniformStationary_err f (p++[a]) b s := by
  simp [bundled_UniformStationary_err, other, TasepStationary.interior, outlet, List.append_assoc]
  ring

private theorem bundled_UniformStationary_summed_err (f : Obs) (p : List Bool) (n : ℕ) :
    sumWords n (fun s => bundled_UniformStationary_err f p true s + bundled_UniformStationary_err f p false s) = 0 := by
  induction n generalizing p with
  | zero => simp [sumWords, bundled_UniformStationary_err, other, TasepStationary.interior, outlet, W]; ring
  | succ n ih =>
    simp only [sumWords]
    rw [← sumWords_add]
    calc
      _ = sumWords n (fun s => (bundled_UniformStationary_err f (p++[true]) true s + bundled_UniformStationary_err f (p++[true]) false s) +
        (bundled_UniformStationary_err f (p++[false]) true s + bundled_UniformStationary_err f (p++[false]) false s)) := by
        congr 1
        funext s
        simp only [bundled_UniformStationary_err_cons]
        have h := bundled_UniformStationary_localWeak f p s
        simp only [Fintype.sum_bool] at h
        linarith
      _ = 0 := by rw [sumWords_add, ih, ih, add_zero]

private theorem bundled_UniformStationary_inletWeak (f : Obs) (s : List Bool) :
    (W (true::s)*(f (true::s)-f (true::s)) -(inlet true s : ℝ)*f (true::s)) +
    (W (false::s)*(f (true::s)-f (false::s)) -(inlet false s : ℝ)*f (false::s)) = 0 := by
  simp [inlet, W]; ring

private theorem bundled_UniformStationary_weakError (f : Obs) (s : List Bool) :
    (W (true::s)*(f (true::s) + other f [] true s) +
      W (false::s)*(f (true::s) + other f [] false s)) =
    ((s.length:ℝ)+2)*(W (true::s)*f (true::s)+W (false::s)*f (false::s)) +
      (bundled_UniformStationary_err f [] true s + bundled_UniformStationary_err f [] false s) := by
  have ht : ((inlet true s + interior [] true s + outlet [] true s : ℤ) : ℝ) = 0 := by
    exact_mod_cast master_balance true s
  have hf : ((inlet false s + interior [] false s + outlet [] false s : ℤ) : ℝ) = 0 := by
    exact_mod_cast master_balance false s
  push_cast at ht hf
  have h := bundled_UniformStationary_inletWeak f s
  simp only [bundled_UniformStationary_err, List.nil_append, Int.cast_add]
  linear_combination h + f (true::s)*ht + f (false::s)*hf

theorem mass_stationary (n : ℕ) (f : Obs) : mass n (step f) = mass n f := by
  unfold mass
  simp only [sumWords]
  rw [← sumWords_add, ← sumWords_add]
  let c := ((n:ℝ)+2)⁻¹
  have hc : (n:ℝ)+2 ≠ 0 := by positivity
  have he (s : List Bool) (hs : s.length = n) :
      W (true::s)*step f (true::s) + W (false::s)*step f (false::s) =
      (W (true::s)*f (true::s)+W (false::s)*f (false::s)) + c*(bundled_UniformStationary_err f [] true s+bundled_UniformStationary_err f [] false s) := by
    simp only [step, invRate, hs, ← mul_assoc]
    have h := bundled_UniformStationary_weakError f s
    rw [hs] at h
    dsimp [c]
    field_simp
    linear_combination h
  calc
    _ = sumWords n (fun s => (W (true::s)*f (true::s)+W (false::s)*f (false::s)) +
        c*(bundled_UniformStationary_err f [] true s+bundled_UniformStationary_err f [] false s)) := by
      apply le_antisymm
      · exact sumWords_mono_length _ _ _ (fun w hw => (he w hw).le)
      · exact sumWords_mono_length _ _ _ (fun w hw => (he w hw).ge)
    _ = _ := by rw [sumWords_add, sumWords_scale, bundled_UniformStationary_summed_err, mul_zero, add_zero]

theorem law_stationary (n : ℕ) (f : Obs) : law n (step f) = law n f := by
  simp [law, mass_stationary]

end TasepPalm
end

-- Source module RingEntrance
section
/-! Sampling a uniform bond ring in the stationary finite open TASEP.
The reward records the entire pre/post pair on a successful inlet ring.
All conditional laws below are computed from the actual transition reward. -/
namespace TasepPalm

open TasepStationary TASEPStationaryPrefix TASEPTransfer

theorem words_congr_length (n : ℕ) {f g : Obs}
    (h : ∀ w, w.length = n → f w = g w) : sumWords n f = sumWords n g :=
  le_antisymm (sumWords_mono_length n f g (fun w hw => (h w hw).le))
    (sumWords_mono_length n g f (fun w hw => (h w hw).ge))

theorem words_zero (n : ℕ) : sumWords n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumWords, ih, add_zero]

theorem law_one (n : ℕ) : law n (fun _ => 1) = 1 := by
  simp only [law, mass, mul_one, W, weight, sum_coeff, div_self (kernel_return_pos _).ne']

theorem law_add (n : ℕ) (f g : Obs) :
    law n (fun w => f w+g w) = law n f + law n g := by
  simp only [law, mass, mul_add, sumWords_add, add_div]

theorem law_mono (n : ℕ) {f g : Obs} (h : ∀ w, f w ≤ g w) : law n f ≤ law n g := by
  apply div_le_div_of_nonneg_right _ (kernel_return_pos _).le
  apply sumWords_mono_length
  intro w _
  exact mul_le_mul_of_nonneg_left (h w) (by dsimp only [W]; exact_mod_cast (weight_positive w).le)

theorem law_nonneg (n : ℕ) {f : Obs} (h : ∀ w, 0 ≤ f w) : 0 ≤ law n f := by
  apply div_nonneg _ (kernel_return_pos _).le
  apply sumWords_nonneg
  intro w
  exact mul_nonneg (by dsimp only [W]; exact_mod_cast (weight_positive w).le) (h w)

abbrev Reward := List Bool → List Bool → ℝ

/-- Probability per bond ring of a successful entry, obtained below from
the finite Markov transition rather than assumed as its intensity. -/
noncomputable def intensity (n : ℕ) : ℝ :=
  ((n:ℝ)+2)⁻¹ * kernel n 0 / kernel (n+1) 0

theorem intensity_pos (n : ℕ) : 0 < intensity n := by
  apply div_pos _ (kernel_return_pos _)
  exact mul_pos (by positivity) (kernel_return_pos _)

/-- Unconditional marked reward at an ordinary stationary uniform ring. -/
theorem stationary_ring_reward (n : ℕ) (g : Reward) :
    law n (mark g) = (((n:ℝ)+2)⁻¹ *
       sumWords n (fun s => W s * g (false::s) (true::s))) / kernel (n+1) 0 := by
  unfold law mass
  simp only [sumWords, mark, mul_zero, words_zero, zero_add]
  congr 1
  rw [← sumWords_scale]
  apply words_congr_length
  intro s hs
  simp only [invRate, hs, W, inlet_weight]
  ring

theorem stationary_hit_one (n : ℕ) : law n (hit (fun _ => 1)) = intensity n := by
  unfold hit
  simpa only [mul_one, W, weight, sum_coeff, intensity] using
    stationary_ring_reward n (fun _ _ => 1)

/-- Conditional law of the whole entrance edge at a stationary successful
ring; equivalently, the inlet Palm law of one indexed edge. -/
noncomputable def edgeLaw (n : ℕ) (g : Reward) : ℝ := law n (mark g) / intensity n

/-- Given a successful ring, the vacant initial bit is filled and the
remaining n symbols have precisely the n-site stationary word weights. -/
theorem edgeLaw_formula (n : ℕ) (g : Reward) :
    edgeLaw n g =
      sumWords n (fun s => W s * g (false::s) (true::s)) / kernel n 0 := by
  rw [edgeLaw, stationary_ring_reward, intensity]
  have ha : (n:ℝ)+2 ≠ 0 := by positivity
  have hb := (kernel_return_pos n).ne'
  have hc := (kernel_return_pos (n+1)).ne'
  field_simp

/-- Full pre/post reward observed through the first m symbols beyond the
occupied inlet just after the entry (identical before and after). -/
theorem edge_prefix_reward (m t : ℕ) (F : Obs) :
    edgeLaw (m+t) (fun _ post => F (post.tail.take m)) =
      sumWords m (fun w => conditionalVacantPrefix w t * F w) := by
  rw [edgeLaw_formula]
  have split : sumWords (m+t) (fun s => W s * F (s.take m)) =
      sumWords m (fun w => F w * prefixWeight w t) := by
    rw [← sumWords_concat]
    apply words_congr_length
    intro w hw
    unfold prefixWeight
    rw [← sumWords_scale]
    apply words_congr_length
    intro v _
    rw [List.take_left' hw]
    ring
  change (sumWords (m+t) (fun s => W s * F (s.take m))) / kernel (m+t) 0 = _
  rw [split, div_eq_inv_mul, ← sumWords_scale]
  apply words_congr_length
  intro w hw
  simp only [conditionalVacantPrefix, vacant_prefix_weight, empty_weight, hw, Nat.add_comm t m,
    div_eq_mul_inv]
  ring

theorem edge_few_holes (m t j : ℕ) :
    edgeLaw (m+t) (fun _ post => if holes (post.tail.take m) ≤ j then 1 else 0) =
      fewHoles m t j := by
  rw [edge_prefix_reward m t (fun w => if holes w ≤ j then 1 else 0)]
  apply words_congr_length
  intro w _
  split <;> simp_all

end TasepPalm
end

-- Source module NextEntrance
section
/-! Search forward from the post-state of an entrance sampled under its
stationary Palm law. Each A^k B term locates the next successful real edge
after exactly k rings without an entry. -/
namespace TasepPalm

open Filter Topology

abbrev one : Obs := fun _ => 1

private theorem bundled_NextEntrance_other_mono {f g : Obs} (h : ∀ w, f w ≤ g w)
    (p : List Bool) (a : Bool) (s : List Bool) : other f p a s ≤ other g p a s := by
  induction s generalizing p a with
  | nil => exact h _
  | cons b s ih => exact add_le_add (h _) (ih _ _)

private theorem bundled_NextEntrance_other_nonneg {f : Obs} (h : ∀ w, 0 ≤ f w)
    (p : List Bool) (a : Bool) (s : List Bool) : 0 ≤ other f p a s := by
  induction s generalizing p a with
  | nil => exact h _
  | cons b s ih => exact add_nonneg (h _) (ih _ _)

private theorem bundled_NextEntrance_other_add (f g : Obs) (p : List Bool) (a : Bool) (s : List Bool) :
    other (fun w => f w + g w) p a s = other f p a s + other g p a s := by
  induction s generalizing p a with
  | nil => rfl
  | cons b s ih => simp only [other, ih]; ring

theorem invRate_nonneg (s : List Bool) : 0 ≤ invRate s := by unfold invRate; positivity

theorem miss_mono {f g : Obs} (h : ∀ w, f w ≤ g w) (w : List Bool) : miss f w ≤ miss g w := by
  cases w with
  | nil => exact h _
  | cons a s =>
    apply mul_le_mul_of_nonneg_left _ (invRate_nonneg _)
    exact add_le_add (by cases a <;> simp [h]) (bundled_NextEntrance_other_mono h _ _ _)

theorem miss_nonneg {f : Obs} (h : ∀ w, 0 ≤ f w) (w : List Bool) : 0 ≤ miss f w := by
  cases w with
  | nil => exact h _
  | cons a s =>
    apply mul_nonneg (invRate_nonneg _)
    exact add_nonneg (by cases a <;> simp [h]) (bundled_NextEntrance_other_nonneg h _ _ _)

theorem miss_add (f g : Obs) (w : List Bool) :
    miss (fun q => f q+g q) w = miss f w + miss g w := by
  cases w with
  | nil => rfl
  | cons a s => cases a <;> simp only [miss, bundled_NextEntrance_other_add, Bool.false_eq_true,
      if_false, if_true, zero_add] <;> ring

theorem mark_nonneg {g : Reward} (h : ∀ u v, 0 ≤ g u v) (w : List Bool) : 0 ≤ mark g w := by
  cases w with
  | nil => rfl
  | cons a s => cases a with
    | true => rfl
    | false => exact mul_nonneg (invRate_nonneg _) (h _ _)

theorem mark_mono {g h : Reward} (hl : ∀ u v, g u v ≤ h u v) (w : List Bool) :
    mark g w ≤ mark h w := by
  cases w with
  | nil => rfl
  | cons a s => cases a with
    | true => rfl
    | false => exact mul_le_mul_of_nonneg_left (hl _ _) (invRate_nonneg _)

/-- Exactly k consecutive rings with no successful entrance. -/
noncomputable def between : ℕ → Obs → Obs
  | 0, f => f
  | k+1, f => miss (between k f)

theorem between_add (k : ℕ) (f g : Obs) (w : List Bool) :
    between k (fun q => f q + g q) w = between k f w + between k g w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    simp only [between]
    have h : between k (fun q => f q + g q) = fun q => between k f q + between k g q :=
      funext ih
    rw [h, miss_add]

theorem between_mono (k : ℕ) {f g : Obs} (h : ∀ w, f w ≤ g w) (w : List Bool) :
    between k f w ≤ between k g w := by
  induction k generalizing w with
  | zero => exact h w
  | succ k ih => exact miss_mono ih w

theorem between_nonneg (k : ℕ) {f : Obs} (h : ∀ w, 0 ≤ f w) (w : List Bool) :
    0 ≤ between k f w := by
  induction k generalizing w with
  | zero => exact h w
  | succ k ih => exact miss_nonneg ih w

theorem between_comm (k : ℕ) (f : Obs) : between k (miss f) = between (k+1) f := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg miss ih

theorem survival_split (k : ℕ) (w : List Bool) :
    between (k+1) one w + between k (hit one) w = between k one w := by
  rw [← between_comm, ← between_add]
  have h : (fun q => miss one q + hit one q) = one := by
    funext q
    rw [split_step, step_one]
  rw [h]

/-- From every initial word, all possible first successful rings up to
m, together with surviving m misses, have total mass one. -/
theorem search_partition (m : ℕ) (w : List Bool) :
    (∑ k ∈ Finset.range m, between k (hit one) w) + between m one w = 1 := by
  induction m with
  | zero => simp [between, one]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [survival_split m w]

theorem stationary_split (n : ℕ) (f : Obs) :
    law n (miss f) + law n (hit f) = law n f := by
  rw [← law_add, ← law_stationary n f]
  exact congrArg (law n) (funext (split_step f))

/-- The chance of a particular bounded marked event remaining after m
unsuccessful attempts falls to zero in equilibrium. This is an unconditional
statement about the physical finite-state kernel. -/
theorem stationary_remainder_zero (n : ℕ) {g : Reward}
    (h₀ : ∀ u v, 0 ≤ g u v) (h₁ : ∀ u v, g u v ≤ 1) :
    Tendsto (fun m => law n (between m (mark g))) atTop (𝓝 0) := by
  let t : ℕ → ℝ := fun k => law n (between k (hit one))
  have tpos (k) : 0 ≤ t k :=
    law_nonneg n (between_nonneg k (mark_nonneg (fun _ _ => zero_le_one)))
  have telesc (m) : (∑ k ∈ Finset.range m, t k) + law n (between m one) = 1 := by
    induction m with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty, zero_add, between] using law_one n
    | succ m ih =>
      have h : law n (between (m+1) one) + t m = law n (between m one) := by
        unfold t
        rw [← law_add]
        exact congrArg (law n) (funext (survival_split m))
      rw [Finset.sum_range_succ]
      linarith
  have tlim : Tendsto t atTop (𝓝 0) := by
    apply Summable.tendsto_atTop_zero
    apply summable_of_sum_range_le (c:=1) tpos
    intro m
    have h := law_nonneg n (between_nonneg m (fun _ => zero_le_one))
    linarith [telesc m]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tlim
    (fun k => law_nonneg n (between_nonneg k (mark_nonneg h₀)))
    (fun k => law_mono n (between_mono k (mark_mono h₁)))

/-- The previous marked edge is sampled in equilibrium. It is followed
by exactly k unmarked rings and one further successful entrance with reward g. -/
noncomputable def successiveGap (n k : ℕ) (g : Reward) : ℝ :=
  law n (hit (between k (mark g))) / intensity n

theorem successive_gap_sum (n m : ℕ) (g : Reward) :
    (∑ k ∈ Finset.range m, successiveGap n k g) =
      (law n (mark g) - law n (between m (mark g))) / intensity n := by
  induction m with
  | zero => simp [between]
  | succ m ih =>
    have h := stationary_split n (between m (mark g))
    rw [Finset.sum_range_succ, ih, successiveGap, ← add_div]
    congr 1
    change _ = _ - law n (miss (between m (mark g)))
    linarith

/-- The *next* entrance has the same pre/post Palm distribution as the
original stationary successful ring. With reward one this also proves that
another successful entry occurs almost surely. -/
theorem next_entrance_law (n : ℕ) {g : Reward}
    (h₀ : ∀ u v, 0 ≤ g u v) (h₁ : ∀ u v, g u v ≤ 1) :
    Tendsto (fun m => ∑ k ∈ Finset.range m, successiveGap n k g) atTop (𝓝 (edgeLaw n g)) := by
  simp only [successive_gap_sum]
  have h := (tendsto_const_nhds (x:=law n (mark g))).sub (stationary_remainder_zero n h₀ h₁)
  simpa only [sub_zero, edgeLaw] using h.div_const (intensity n)

end TasepPalm
end

-- Source module IndexedEntrance
section
/-! The embedded sequence of physical successful inlet edges, started at a
stationary successful edge. Its finite-dimensional mark distributions are
invariant under every deterministic shift of the entrance number. -/
namespace TasepPalm

open TASEPStationaryPrefix TASEPTransfer Filter Topology

abbrev Valid (g : Reward) : Prop := (∀ u v, 0 ≤ g u v) ∧ (∀ u v, g u v ≤ 1)

/-- The expected reward of the first successful entrance found after the
given state. The k-th summand permits exactly k prior rings without success. -/
noncomputable def firstFrom (g : Reward) (w : List Bool) : ℝ :=
  ∑' k : ℕ, between k (mark g) w

theorem search_partial_le_one {g : Reward} (h : Valid g) (m : ℕ) (w : List Bool) :
    (∑ k ∈ Finset.range m, between k (mark g) w) ≤ 1 := by
  have hsum := Finset.sum_le_sum (s := Finset.range m)
    (fun k _ => between_mono k (mark_mono h.2) w)
  change (∑ k ∈ Finset.range m, between k (mark g) w) ≤ (∑ k ∈ Finset.range m, between k (hit one) w) at hsum
  have hn : 0 ≤ between m one w := between_nonneg m (fun _ => zero_le_one) w
  linarith [search_partition m w]

theorem firstFrom_bounds {g : Reward} (h : Valid g) (w : List Bool) :
    0 ≤ firstFrom g w ∧ firstFrom g w ≤ 1 := by
  constructor
  · exact tsum_nonneg (fun k => between_nonneg k (mark_nonneg h.1) w)
  · exact Real.tsum_le_of_sum_range_le (fun k => between_nonneg k (mark_nonneg h.1) w)
      (fun m => search_partial_le_one h m w)

theorem firstFrom_limit {g : Reward} (h : Valid g) (w : List Bool) :
    Tendsto (fun m => ∑ k ∈ Finset.range m, between k (mark g) w) atTop (𝓝 (firstFrom g w)) :=
  (summable_of_sum_range_le (c:=1) (fun k => between_nonneg k (mark_nonneg h.1) w)
    (fun m => search_partial_le_one h m w)).hasSum.tendsto_sum_nat

noncomputable def postLaw (n : ℕ) (f : Obs) : ℝ := edgeLaw n (fun _ v => f v)

theorem postLaw_formula (n : ℕ) (f : Obs) :
    postLaw n f = sumWords n (fun s => W s * f (true::s)) / kernel n 0 :=
  edgeLaw_formula _ _

private theorem bundled_IndexedEntrance_words_tendsto (n : ℕ) (f : ℕ → Obs) (g : Obs)
    (h : ∀ w, Tendsto (fun m => f m w) atTop (𝓝 (g w))) :
    Tendsto (fun m => sumWords n (f m)) atTop (𝓝 (sumWords n g)) := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    exact (ih (fun m w => f m (true::w)) _ (fun w => h (true::w))).add
      (ih (fun m w => f m (false::w)) _ (fun w => h (false::w)))

theorem postLaw_tendsto (n : ℕ) (f : ℕ → Obs) (g : Obs)
    (h : ∀ w, Tendsto (fun m => f m w) atTop (𝓝 (g w))) :
    Tendsto (fun m => postLaw n (f m)) atTop (𝓝 (postLaw n g)) := by
  simp only [postLaw_formula]
  exact (bundled_IndexedEntrance_words_tendsto n _ _ (fun w => (h (true::w)).const_mul (W w))).div_const _

private theorem bundled_IndexedEntrance_postLaw_sum (n m : ℕ) (f : ℕ → Obs) :
    postLaw n (fun w => ∑ k ∈ Finset.range m, f k w) =
      ∑ k ∈ Finset.range m, postLaw n (f k) := by
  induction m with
  | zero => simp [postLaw_formula, words_zero]
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    rw [← ih]
    simp only [postLaw_formula, mul_add, sumWords_add, add_div]

/-- The post-state Palm distribution is invariant for the true first-hit
kernel, with a joint pre/post reward at the new hit. -/
theorem embedded_invariance (n : ℕ) {g : Reward} (h : Valid g) :
    postLaw n (firstFrom g) = edgeLaw n g := by
  have hlim := postLaw_tendsto n _ _ (firstFrom_limit h)
  simp only [bundled_IndexedEntrance_postLaw_sum] at hlim
  exact tendsto_nhds_unique hlim (next_entrance_law n h.1 h.2)

/-- The zeroth marked edge is the current successful entrance. Each successor
advances to the first following real successful entrance, retaining all misses. -/
noncomputable def shiftedReward : ℕ → Reward → Reward
  | 0, g => g
  | k+1, g => fun _ post => firstFrom (shiftedReward k g) post

theorem shifted_valid (k : ℕ) {g : Reward} (hg : Valid g) : Valid (shiftedReward k g) := by
  induction k with
  | zero => exact hg
  | succ k ih => exact ⟨fun _ v => (firstFrom_bounds ih v).1, fun _ v => (firstFrom_bounds ih v).2⟩

theorem indexed_entrance_law (n k : ℕ) {g : Reward} (hg : Valid g) :
    edgeLaw n (shiftedReward k g) = edgeLaw n g := by
  induction k with
  | zero => rfl
  | succ k ih => exact (embedded_invariance n (shifted_valid k hg)).trans ih

theorem indexed_entrance_exists (n k : ℕ) :
    edgeLaw n (shiftedReward k (fun _ _ => 1)) = 1 := by
  rw [indexed_entrance_law n k ⟨fun _ _ => zero_le_one, fun _ _ => le_rfl⟩,
    edgeLaw, show law n (mark (fun _ _ => 1)) = intensity n from stationary_hit_one n,
    div_self (intensity_pos _).ne']

/-- Finite joint observables of consecutive successful edges. With zero-one
rewards this is the cylinder probability of all the specified mark events. -/
noncomputable def consecutive (last : Reward) : List Reward → Reward
  | [] => last
  | g::gs => fun u v => g u v * firstFrom (consecutive last gs) v

theorem consecutive_valid {last : Reward} (hl : Valid last) (gs : List Reward)
    (hg : ∀ g ∈ gs, Valid g) : Valid (consecutive last gs) := by
  induction gs with
  | nil => exact hl
  | cons g gs ih =>
    have h := hg g (by simp)
    have hs := ih (fun f hf => hg f (by simp [hf]))
    constructor
    · intro u v
      exact mul_nonneg (h.1 u v) (firstFrom_bounds hs v).1
    · intro u v
      exact mul_le_one₀ (h.2 u v) (firstFrom_bounds hs v).1 (firstFrom_bounds hs v).2

/-- All finite-dimensional entrance-edge laws are stationary in the
entrance index, not merely the one-point pre-state distribution. -/
theorem consecutive_stationary (n k : ℕ) {last : Reward} (hl : Valid last)
    (gs : List Reward) (hg : ∀ g ∈ gs, Valid g) :
    edgeLaw n (shiftedReward k (consecutive last gs)) = edgeLaw n (consecutive last gs) :=
  indexed_entrance_law n k (consecutive_valid hl gs hg)

theorem indexed_few_holes (m t j k : ℕ) :
    edgeLaw (m+t) (shiftedReward k (fun _ post => if holes (post.tail.take m) ≤ j then 1 else 0)) =
      fewHoles m t j := by
  rw [indexed_entrance_law, edge_few_holes]
  exact ⟨fun u v => by dsimp only; split <;> norm_num, fun u v => by dsimp only; split <;> norm_num⟩

/-- Concrete transport interface. At any deterministic future entrance number
in the stationary entrance sequence, an entrance segment has uniformly small
probability of too few holes, for every admissible tail length. -/
theorem indexed_few_holes_exponential (j t k : ℕ) (ht : 3 ≤ t) :
    edgeLaw (10*j+t) (shiftedReward k
      (fun _ post => if holes (post.tail.take (10*j)) ≤ j then 1 else 0)) ≤
      ((10*j : ℕ)+1 : ℝ) * (2/3:ℝ)^j := by
  rw [indexed_few_holes]
  exact fewHoles_exponential j t ht

end TasepPalm
end

-- Source module ClearAtom
section
/-! A deterministic choice of physical non-inlet rings clears any finite
open TASEP word. All initial words on the same N sites thus share a concrete
atom at the following successful entrance. -/
namespace TasepPalm

/-- One uniformly selected clock among the inlet, all inner bonds and the outlet. -/
noncomputable def ringProb (N : ℕ) : ℝ := ((N:ℝ)+1)⁻¹

theorem ringProb_pos (N : ℕ) : 0 < ringProb N := by unfold ringProb; positivity

private theorem bundled_ClearAtom_rate_length (a : Bool) (s : List Bool) : invRate s = ringProb (a::s).length := by
  simp only [invRate, ringProb, List.length_cons, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

/-- One specified non-inlet clock ring, including a legitimate inactive ring. -/
inductive Drift : List Bool → List Bool → Prop
  | inner (p : List Bool) (a b : Bool) (s : List Bool) :
      Drift (p++a::b::s) (p++(a && b)::(a || b)::s)
  | exit (p : List Bool) (a : Bool) : Drift (p++[a]) (p++[false])

theorem Drift.length_eq {w v : List Bool} (h : Drift w v) : w.length = v.length := by
  cases h <;> simp

private def bundled_ClearAtom_rest (f : Obs) (p : List Bool) : List Bool → ℝ
  | [] => 0
  | a::s => other f p a s

private theorem bundled_ClearAtom_rest_skip {f : Obs} (hf : ∀ w, 0 ≤ f w) (p q : List Bool)
    (a : Bool) (s : List Bool) :
    other f (p++q) a s ≤ bundled_ClearAtom_rest f p (q++a::s) := by
  induction q generalizing p with
  | nil => simp [bundled_ClearAtom_rest]
  | cons x q ih =>
    have h := ih (p++[x])
    simp only [List.append_assoc, List.singleton_append] at h
    refine h.trans ?_
    cases q with
    | nil => exact le_add_of_nonneg_left (hf _)
    | cons y q => exact le_add_of_nonneg_left (hf _)

private theorem bundled_ClearAtom_rest_le_miss {f : Obs} (hf : ∀ w, 0 ≤ f w) (a : Bool) (s : List Bool) :
    ringProb (a::s).length * bundled_ClearAtom_rest f [] (a::s) ≤ miss f (a::s) := by
  rw [← bundled_ClearAtom_rate_length]
  apply mul_le_mul_of_nonneg_left _ (invRate_nonneg _)
  exact le_add_of_nonneg_left (by cases a <;> simp [hf])

private theorem bundled_ClearAtom_rest_nonneg {f : Obs} (hf : ∀ w, 0 ≤ f w) (p : List Bool) (a : Bool) (s : List Bool) :
    0 ≤ other f p a s := by
  induction s generalizing p a with
  | nil => exact hf _
  | cons b s ih => exact add_nonneg (hf _) (ih _ _)

theorem Drift.bound {w v : List Bool} (h : Drift w v) {f : Obs} (hf : ∀ q, 0 ≤ f q) :
    ringProb w.length * f v ≤ miss f w := by
  have restBound (a : Bool) (s p : List Bool) (hf' : f v ≤ other f p a s) :
      ringProb (p++a::s).length * f v ≤ miss f (p++a::s) := by
    have hh := bundled_ClearAtom_rest_skip hf [] p a s
    simp only [List.nil_append] at hh
    have h₁ := mul_le_mul_of_nonneg_left (hf'.trans hh) (ringProb_pos (p++a::s).length).le
    apply h₁.trans
    generalize hx : p++a::s = x
    cases x with
    | nil => simp at hx
    | cons b t => exact bundled_ClearAtom_rest_le_miss hf b t
  cases h with
  | inner p a b s =>
    apply restBound a (b::s) p
    exact le_add_of_nonneg_right (bundled_ClearAtom_rest_nonneg hf _ _ _)
  | exit p a => exact restBound a [] p le_rfl

/-- A scheduled sequence of non-inlet rings of an exact length. -/
inductive DriftPath : ℕ → List Bool → List Bool → Prop
  | nil (w) : DriftPath 0 w w
  | cons {k w v z} : Drift w v → DriftPath k v z → DriftPath (k+1) w z

theorem DriftPath.append {k l : ℕ} {w v z : List Bool} (h : DriftPath k w v)
    (h' : DriftPath l v z) : DriftPath (k+l) w z := by
  induction h with
  | nil => simpa using h'
  | cons d _ ih => simpa [Nat.succ_add] using DriftPath.cons d (ih h')

theorem DriftPath.bound {k : ℕ} {w v : List Bool} (h : DriftPath k w v) {f : Obs}
    (hf : ∀ q, 0 ≤ f q) : (ringProb w.length)^k * f v ≤ between k f w := by
  induction h with
  | nil => simp [between]
  | @cons k w z v d _ ih =>
    have hd := d.bound (between_nonneg k hf)
    rw [← d.length_eq] at ih
    calc
      _ = ringProb w.length * ((ringProb w.length)^k * f v) := by ring
      _ ≤ ringProb w.length * between k f z := mul_le_mul_of_nonneg_left ih (ringProb_pos _).le
      _ ≤ _ := hd

/-- One complete left-to-right sweep. The carried bit is the furthest
particle moved so far. At the outlet the carry is discarded. -/
def swept (a : Bool) : List Bool → List Bool
  | [] => [false]
  | b::s => (a && b)::swept (a || b) s

def sweep : List Bool → List Bool
  | [] => []
  | a::s => swept a s

private theorem bundled_ClearAtom_swept_path (p : List Bool) (a : Bool) (s : List Bool) :
    DriftPath (s.length+1) (p++a::s) (p++swept a s) := by
  induction s generalizing p a with
  | nil => exact DriftPath.cons (Drift.exit p a) (DriftPath.nil _)
  | cons b s ih =>
    apply DriftPath.cons (Drift.inner p a b s)
    simpa only [swept, List.length_cons, List.append_assoc, List.singleton_append] using ih (p++[a && b]) (a || b)

theorem sweep_path (w : List Bool) : DriftPath w.length w (sweep w) := by
  cases w with
  | nil => exact DriftPath.nil []
  | cons a s => exact bundled_ClearAtom_swept_path [] a s

private theorem bundled_ClearAtom_swept_length (a : Bool) (s : List Bool) : (swept a s).length = s.length+1 := by
  induction s generalizing a with
  | nil => rfl
  | cons b s ih => simp [swept, ih]

theorem sweep_length (w : List Bool) : (sweep w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a s => exact bundled_ClearAtom_swept_length a s

private theorem bundled_ClearAtom_swept_true (s : List Bool) : swept true s = s++[false] := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [swept, ih]

theorem sweep_count (w : List Bool) : (sweep w).count true = w.count true - 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | true => simp [sweep, bundled_ClearAtom_swept_true]
    | false =>
      cases w with
      | nil => rfl
      | cons b s => simpa [sweep, swept, List.count_cons] using ih

def sweeps : ℕ → List Bool → List Bool
  | 0, w => w
  | k+1, w => sweeps k (sweep w)

theorem sweeps_path (k : ℕ) (w : List Bool) : DriftPath (k*w.length) w (sweeps k w) := by
  induction k generalizing w with
  | zero => simpa [sweeps] using DriftPath.nil w
  | succ k ih =>
    have h := (sweep_path w).append (ih (sweep w))
    simpa only [sweep_length, Nat.succ_mul, Nat.add_comm w.length, sweeps] using h

private theorem bundled_ClearAtom_sweeps_count (k : ℕ) (w : List Bool) :
    (sweeps k w).count true = w.count true - k := by
  induction k generalizing w with
  | zero => simp [sweeps]
  | succ k ih => rw [sweeps, ih, sweep_count]; omega

private theorem bundled_ClearAtom_sweeps_length (k : ℕ) (w : List Bool) : (sweeps k w).length = w.length := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [sweeps, ih, sweep_length]

private theorem bundled_ClearAtom_empty_of_count (w : List Bool) (h : w.count true = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | true => simp at h
    | false => simpa only [List.length_cons, List.replicate_succ, List.cons.injEq,
        true_and] using ih (by simpa [List.count_cons] using h)

/-- N left-to-right sweeps of N rings each clear any starting state.
The event only prescribes clock indices and therefore is uniform in the state. -/
theorem clear_schedule (w : List Bool) :
    DriftPath (w.length*w.length) w (List.replicate w.length false) := by
  have hc : (sweeps w.length w).count true = 0 := by
    rw [bundled_ClearAtom_sweeps_count]
    exact Nat.sub_eq_zero_of_le (List.count_le_length ..)
  have he := bundled_ClearAtom_empty_of_count _ hc
  rw [bundled_ClearAtom_sweeps_length] at he
  rw [← he]
  exact sweeps_path _ _

noncomputable def resetMass (n : ℕ) : ℝ := (ringProb (n+1))^((n+1)*(n+1)+1)
def fresh (n : ℕ) : List Bool := true::List.replicate n false

theorem resetMass_pos (n : ℕ) : 0 < resetMass n := pow_pos (ringProb_pos _) _

/-- The entire embedded post-state transition, from *any* physical state
with n+1 sites, has a common component of mass δ at the fresh configuration. -/
theorem common_fresh_atom (n : ℕ) (w : List Bool) (hw : w.length = n+1) {f : Obs}
    (hf : Valid (fun _ v => f v)) :
    resetMass n * f (fresh n) ≤ firstFrom (fun _ v => f v) w := by
  let g : Reward := fun _ v => f v
  let k := (n+1)*(n+1)
  have hc := (clear_schedule w).bound (mark_nonneg hf.1)
  rw [hw] at hc
  change (ringProb (n+1))^k * mark g (List.replicate (n+1) false) ≤ between k (mark g) w at hc
  have hmark : mark g (List.replicate (n+1) false) = ringProb (n+1) * f (fresh n) := by
    change invRate (List.replicate n false) * f (fresh n) = ringProb (n+1) * f (fresh n)
    rw [bundled_ClearAtom_rate_length false]
    simp
  rw [hmark] at hc
  have hs := summable_of_sum_range_le (c:=1) (fun i => between_nonneg i (mark_nonneg hf.1) w)
    (fun m => search_partial_le_one hf m w)
  have hterm : between k (mark g) w ≤ firstFrom g w :=
    hs.le_tsum k (fun i _ => between_nonneg i (mark_nonneg hf.1) w)
  apply le_trans _ (hc.trans hterm)
  dsimp only [resetMass, k]
  rw [pow_succ]
  exact (mul_assoc ..).le

end TasepPalm
end

-- Source module EmbeddedMatrix
section
/-! The embedded chain on all possible tails after a successful admission.
Its actual first-hit series is identified with a finite stochastic matrix. -/
namespace TasepPalm

open Finset TASEPStationaryPrefix TASEPTransfer Filter Topology TasepStationary

abbrev Tail (n : ℕ) := Fin n → Bool
def encode (n : ℕ) (x : Tail n) := true :: List.ofFn x
def decode (n : ℕ) (v : List Bool) : Tail n := fun i => v.tail.getD i false
def emptyTail (n : ℕ) : Tail n := fun _ => false

theorem decode_encode (n : ℕ) (x : Tail n) : decode n (encode n x) = x := by
  funext i
  simp [decode, encode, List.getD, i.isLt]

theorem encode_decode (n : ℕ) (s : List Bool) (hs : s.length = n) :
    encode n (decode n (true::s)) = true::s := by
  unfold encode
  apply congrArg (List.cons true)
  apply List.ext_getElem
  · simp [hs]
  · intro i hi hj
    simp [decode, List.getD, List.getElem?_eq_getElem hj]

theorem decode_fresh (n : ℕ) : decode n (fresh n) = emptyTail n := by
  funext i
  simp [decode, fresh, emptyTail, List.getD]

noncomputable def π (n : ℕ) (f : Tail n → ℝ) : ℝ := postLaw n (fun v => f (decode n v))
noncomputable def atomReward (n : ℕ) (y : Tail n) : Reward :=
  fun _ v => if decode n v = y then 1 else 0

theorem atom_valid (n : ℕ) (y : Tail n) : Valid (atomReward n y) := by
  constructor <;> intro u v <;> simp only [atomReward] <;> split <;> norm_num

noncomputable def kernelEntry (n : ℕ) (x y : Tail n) : ℝ :=
  firstFrom (atomReward n y) (encode n x)

noncomputable def evolve (n : ℕ) (f : Tail n → ℝ) (x : Tail n) : ℝ :=
  ∑ y : Tail n, f y * kernelEntry n x y

theorem kernel_nonneg (n : ℕ) (x y : Tail n) : 0 ≤ kernelEntry n x y :=
  (firstFrom_bounds (atom_valid n y) _).1

private theorem bundled_EmbeddedMatrix_other_scale (c : ℝ) (f : Obs) (p : List Bool) (a : Bool) (s : List Bool) :
    other (fun q => c * f q) p a s = c * other f p a s := by
  induction s generalizing p a with
  | nil => rfl
  | cons b s ih => simp only [other, ih, mul_add]

private theorem bundled_EmbeddedMatrix_between_scale (k : ℕ) (c : ℝ) (f : Obs) (w : List Bool) :
    between k (fun q => c * f q) w = c * between k f w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    simp only [between]
    rw [show between k (fun q => c*f q) = (fun q => c*between k f q) from funext ih]
    cases w with
    | nil => rfl
    | cons a s => cases a <;> simp [miss, bundled_EmbeddedMatrix_other_scale] <;> ring

private theorem bundled_EmbeddedMatrix_between_zero (k : ℕ) (w : List Bool) : between k (fun _ => 0) w = 0 := by
  simpa using bundled_EmbeddedMatrix_between_scale k 0 one w

private theorem bundled_EmbeddedMatrix_between_sum {ι : Type*} (S : Finset ι) (k : ℕ) (f : ι → Obs) (w : List Bool) :
    between k (fun v => ∑ i ∈ S, f i v) w = ∑ i ∈ S, between k (f i) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bundled_EmbeddedMatrix_between_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, between_add, ih]

private theorem bundled_EmbeddedMatrix_mark_basis (n : ℕ) (f : Tail n → ℝ) (w : List Bool) :
    mark (fun _ v => f (decode n v)) w = ∑ y : Tail n, f y * mark (atomReward n y) w := by
  cases w with
  | nil => simp [mark]
  | cons a s =>
    cases a <;> simp [mark, atomReward, mul_ite, mul_comm]

private theorem bundled_EmbeddedMatrix_term_basis (n k : ℕ) (f : Tail n → ℝ) (w : List Bool) :
    between k (mark (fun _ v => f (decode n v))) w =
      ∑ y : Tail n, f y * between k (mark (atomReward n y)) w := by
  rw [show mark (fun _ v => f (decode n v)) =
    (fun v => ∑ y : Tail n, f y * mark (atomReward n y) v) from funext (bundled_EmbeddedMatrix_mark_basis n f),
    bundled_EmbeddedMatrix_between_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact bundled_EmbeddedMatrix_between_scale _ _ _ _

abbrev UnitTest {n : ℕ} (f : Tail n → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1)

theorem evolve_eq_search (n : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) (x : Tail n) :
    evolve n f x = firstFrom (fun _ v => f (decode n v)) (encode n x) := by
  have hh : Valid (fun _ v => f (decode n v)) := ⟨fun _ v => hf.1 _, fun _ v => hf.2 _⟩
  have lim := tendsto_finsetSum Finset.univ (fun y _ =>
    (firstFrom_limit (atom_valid n y) (encode n x)).const_mul (f y))
  apply tendsto_nhds_unique lim
  apply (firstFrom_limit hh (encode n x)).congr
  intro m
  simp only [bundled_EmbeddedMatrix_term_basis n _ f, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem evolve_valid (n : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) : UnitTest (evolve n f) := by
  have h : Valid (fun _ v => f (decode n v)) := ⟨fun _ v => hf.1 _, fun _ v => hf.2 _⟩
  constructor
  · intro x
    rw [evolve_eq_search n hf]
    exact (firstFrom_bounds h _).1
  · intro x
    rw [evolve_eq_search n hf]
    exact (firstFrom_bounds h _).2

theorem π_invariant (n : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) :
    π n (evolve n f) = π n f := by
  have h : Valid (fun _ v => f (decode n v)) := ⟨fun _ v => hf.1 _, fun _ v => hf.2 _⟩
  calc
    _ = postLaw n (firstFrom (fun _ v => f (decode n v))) := by
      unfold π
      rw [postLaw_formula, postLaw_formula]
      congr 1
      apply words_congr_length
      intro s hs
      rw [evolve_eq_search n hf, encode_decode n s hs]
    _ = _ := embedded_invariance n h

theorem π_const (n : ℕ) (c : ℝ) : π n (fun _ => c) = c := by
  rw [π, postLaw_formula]
  have h : sumWords n (fun s => W s*c) = c * kernel n 0 := by
    simp only [mul_comm _ c, sumWords_scale, W, weight, sum_coeff]
  rw [h, mul_div_cancel_right₀ _ (kernel_return_pos n).ne']

theorem π_mono (n : ℕ) {f g : Tail n → ℝ} (h : ∀ x, f x ≤ g x) : π n f ≤ π n g := by
  simp only [π, postLaw_formula]
  apply div_le_div_of_nonneg_right _ (kernel_return_pos _).le
  apply sumWords_mono_length
  intro s _
  exact mul_le_mul_of_nonneg_left (h _) (by dsimp [W]; exact_mod_cast (weight_positive s).le)

private theorem bundled_EmbeddedMatrix_word_le_sum (n : ℕ) {f : Obs} (h : ∀ w, 0 ≤ f w) (w : List Bool)
    (hw : w.length=n) : f w ≤ sumWords n f := by
  induction n generalizing f w with
  | zero => rw [List.length_eq_zero_iff.mp hw]; exact le_rfl
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons a s =>
      have hs : s.length = n := by simpa using hw
      cases a with
      | true =>
        exact (ih (fun v => h (true::v)) s hs).trans
          (le_add_of_nonneg_right (sumWords_nonneg _ (fun v => h (false::v))))
      | false =>
        exact (ih (fun v => h (false::v)) s hs).trans
          (le_add_of_nonneg_left (sumWords_nonneg _ (fun v => h (true::v))))

private theorem bundled_EmbeddedMatrix_π_full_support (n : ℕ) {f : Tail n → ℝ} (hf : ∀ x, 0 ≤ f x) (hπ : π n f = 0)
    (x : Tail n) : f x = 0 := by
  rw [π, postLaw_formula, div_eq_zero_iff] at hπ
  have hz := hπ.resolve_right (kernel_return_pos n).ne'
  have h := bundled_EmbeddedMatrix_word_le_sum n (f:=fun s => W s * f (decode n (true::s)))
    (fun s => mul_nonneg (by dsimp [W]; exact_mod_cast (weight_positive s).le) (hf _))
    (List.ofFn x) (by simp)
  rw [hz, show (true::List.ofFn x) = encode n x from rfl, decode_encode] at h
  have hw : 0 < W (List.ofFn x) := by dsimp [W]; exact_mod_cast (weight_positive (List.ofFn x))
  by_contra hn
  exact (not_lt_of_ge h) (mul_pos hw (lt_of_le_of_ne (hf x) (Ne.symm hn)))

theorem row_sum (n : ℕ) (x : Tail n) : ∑ y : Tail n, kernelEntry n x y = 1 := by
  have hv : UnitTest (fun _ : Tail n => (1:ℝ)) := ⟨fun _ => zero_le_one, fun _ => le_rfl⟩
  let f := evolve n (fun _ => 1)
  have he := evolve_valid n hv
  have hp : π n f = 1 := (π_invariant n hv).trans (π_const n 1)
  have hd : π n (fun z => 1-f z) = 0 := by
    have ha : π n (fun z => (1-f z)+f z) = π n (fun z => 1-f z) + π n f := by
      simp only [π, postLaw_formula, mul_add, sumWords_add, add_div]
    simp only [sub_add_cancel, π_const, hp] at ha
    linarith
  have hz := bundled_EmbeddedMatrix_π_full_support n (f:=fun z => 1-f z) (fun z => sub_nonneg.mpr (he.2 z)) hd x
  have hx : f x = 1 := by linarith
  simpa [f, evolve] using hx

theorem entry_reset (n : ℕ) (x : Tail n) : resetMass n ≤ kernelEntry n x (emptyTail n) := by
  have ha := common_fresh_atom n (encode n x) (by simp [encode]) (atom_valid n (emptyTail n))
  change resetMass n * (if decode n (fresh n) = emptyTail n then (1:ℝ) else 0) ≤
    firstFrom (atomReward n (emptyTail n)) (encode n x) at ha
  rw [decode_fresh, if_pos rfl, mul_one] at ha
  exact ha

end TasepPalm
end

-- Source module PalmMixing
section
/-! A constructive Doeblin argument on the finite, embedded entrance chain.
The relaxation rate may depend on the chain length. The limiting prefix
estimate is uniform in that length. -/
namespace TasepPalm

open Filter Topology TASEPStationaryPrefix

private noncomputable def bundled_PalmMixing_residual (n : ℕ) (x y : Tail n) : ℝ :=
  kernelEntry n x y - if y=emptyTail n then resetMass n else 0

private theorem bundled_PalmMixing_residual_nonneg (n : ℕ) (x y : Tail n) : 0 ≤ bundled_PalmMixing_residual n x y := by
  unfold bundled_PalmMixing_residual
  split
  · next h => simpa only [h, sub_nonneg] using entry_reset n x
  · simpa using kernel_nonneg n x y

private theorem bundled_PalmMixing_residual_sum (n : ℕ) (x : Tail n) :
    ∑ y : Tail n, bundled_PalmMixing_residual n x y = 1 - resetMass n := by
  classical
  simp [bundled_PalmMixing_residual, Finset.sum_sub_distrib, row_sum]

theorem resetMass_le_one (n : ℕ) : resetMass n ≤ 1 := by
  have h : 0 ≤ ∑ y : Tail n, bundled_PalmMixing_residual n (emptyTail n) y :=
    Finset.sum_nonneg (fun y _ => bundled_PalmMixing_residual_nonneg _ _ _)
  simpa [bundled_PalmMixing_residual_sum] using h

private theorem bundled_PalmMixing_evolution_split (n : ℕ) (f : Tail n → ℝ) (x : Tail n) :
    evolve n f x = resetMass n * f (emptyTail n) + ∑ y : Tail n, f y * bundled_PalmMixing_residual n x y := by
  classical
  simp [evolve, bundled_PalmMixing_residual, mul_sub, Finset.sum_sub_distrib, mul_ite]
  ring

private theorem bundled_PalmMixing_interval_step (n : ℕ) (f : Tail n → ℝ) {a b : ℝ} (h : ∀ y, a ≤ f y ∧ f y ≤ b)
    (x : Tail n) :
    resetMass n * f (emptyTail n) + (1-resetMass n)*a ≤ evolve n f x ∧
    evolve n f x ≤ resetMass n * f (emptyTail n) + (1-resetMass n)*b := by
  rw [bundled_PalmMixing_evolution_split]
  have hl := Finset.sum_le_sum (s:=Finset.univ)
    (fun y _ => mul_le_mul_of_nonneg_right (h y).1 (bundled_PalmMixing_residual_nonneg n x y))
  have hu := Finset.sum_le_sum (s:=Finset.univ)
    (fun y _ => mul_le_mul_of_nonneg_right (h y).2 (bundled_PalmMixing_residual_nonneg n x y))
  rw [← Finset.mul_sum, bundled_PalmMixing_residual_sum] at hl hu
  constructor <;> linarith

/-- Apply the actual first-following-success transition exactly k times. -/
noncomputable def advances (n : ℕ) : ℕ → (Tail n → ℝ) → Tail n → ℝ
  | 0, f => f
  | k+1, f => evolve n (advances n k f)

theorem advances_valid (n k : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) :
    UnitTest (advances n k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact evolve_valid n ih

theorem π_advances (n k : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) :
    π n (advances n k f) = π n f := by
  induction k with
  | zero => rfl
  | succ k ih => exact (π_invariant n (advances_valid n k hf)).trans ih

private theorem bundled_PalmMixing_shrinking_interval (n k : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) :
    ∃ a b : ℝ, b - a = (1-resetMass n)^k ∧
      ∀ x, a ≤ advances n k f x ∧ advances n k f x ≤ b := by
  induction k with
  | zero => exact ⟨0, 1, by simp, fun x => ⟨hf.1 x, hf.2 x⟩⟩
  | succ k ih =>
    obtain ⟨a,b,hw,hi⟩ := ih
    let c := resetMass n * advances n k f (emptyTail n)
    refine ⟨c + (1-resetMass n)*a, c+(1-resetMass n)*b, ?_, bundled_PalmMixing_interval_step n _ hi⟩
    rw [pow_succ, ← hw]
    ring

/-- Explicit convergence in the entrance number for every starting post-state
and every bounded test of the future post-state. The right side is independent
of the starting state and test. For fixed n it converges geometrically to zero. -/
theorem doeblin_error (n k : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) (x : Tail n) :
    |advances n k f x - π n f| ≤ (1-resetMass n)^k := by
  obtain ⟨a,b,hw,h⟩ := bundled_PalmMixing_shrinking_interval n k hf
  have hl := π_mono n (f:=fun _ => a) (g:=advances n k f) (fun y => (h y).1)
  have hu := π_mono n (f:=advances n k f) (g:=fun _ => b) (fun y => (h y).2)
  rw [π_const, π_advances n k hf] at hl hu
  rw [← hw, abs_le]
  constructor <;> linarith [(h x).1, (h x).2]

theorem entrance_mixing (n : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) (x : Tail n) :
    Tendsto (fun k => advances n k f x) atTop (𝓝 (π n f)) := by
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=1-resetMass n)
    (sub_nonneg.mpr (resetMass_le_one n)) (by linarith [resetMass_pos n])
  have lo := (tendsto_const_nhds (x:=π n f)).sub hr
  have hi := (tendsto_const_nhds (x:=π n f)).add hr
  simp only [sub_zero, add_zero] at lo hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro k
    linarith [(abs_le.mp (doeblin_error n k hf x)).1]
  · intro k
    linarith [(abs_le.mp (doeblin_error n k hf x)).2]

/-- The event of at most j holes in the next m sites behind the post-inlet
particle, measured at an actual successful entry. -/
noncomputable def rarePrefix (n m j : ℕ) (x : Tail n) : ℝ :=
  if holes ((List.ofFn x).take m) ≤ j then 1 else 0

theorem rarePrefix_valid (n m j : ℕ) : UnitTest (rarePrefix n m j) := by
  constructor <;> intro x <;> unfold rarePrefix <;> split <;> norm_num

theorem π_rarePrefix (m t j : ℕ) :
    π (m+t) (rarePrefix (m+t) m j) = fewHoles m t j := by
  rw [←edge_few_holes]
  unfold π
  rw [postLaw_formula, edgeLaw_formula]
  congr 1
  apply words_congr_length
  intro s hs
  have h := encode_decode (m+t) s hs
  simp only [encode, List.cons.injEq, true_and] at h
  simp only [rarePrefix, h, List.tail_cons]
  by_cases hq : holes (s.take m) ≤ j <;> simp [hq]

/-- On an initially vacant chain the first successful entrance produces
emptyTail; after k further successes the rare-prefix probability converges
to its exact stationary Palm value. -/
theorem empty_start_prefix_limit (m t j : ℕ) :
    Tendsto (fun k => advances (m+t) k (rarePrefix (m+t) m j) (emptyTail (m+t)))
      atTop (𝓝 (fewHoles m t j)) := by
  rw [← π_rarePrefix]
  exact entrance_mixing _ (rarePrefix_valid ..) _

/-- Fixed finite-size late-label estimates inherit the uniform spatial
exponential bound, with any positive tolerance and a size-dependent delay. -/
theorem empty_start_prefix_late (j t : ℕ) (ht : 3 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K,
      advances (10*j+t) k (rarePrefix (10*j+t) (10*j) j) (emptyTail _) <
        ((10*j:ℕ)+1:ℝ)*(2/3:ℝ)^j + ε := by
  have h := (empty_start_prefix_limit (10*j) t j).eventually
    (eventually_lt_nhds (show fewHoles (10*j) t j < fewHoles (10*j) t j + ε by linarith))
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  exact ⟨K, fun k hk => (hK k hk).trans_le (by linarith [fewHoles_exponential j t ht])⟩

end TasepPalm
end

-- Source module EmptyStart
section
/-! Start with a genuinely empty word, run every uniformized clock and score
the actual (k+1)-st successful entrance. This links the physical repeated
first-hit kernel to the finite embedded matrix and its late-label limits. -/
namespace TasepPalm

open Filter Topology TASEPStationaryPrefix

private theorem bundled_EmptyStart_other_length_congr {f g : Obs} (p : List Bool) (a : Bool) (s : List Bool)
    (h : ∀ v, v.length = (p++a::s).length → f v = g v) :
    other f p a s = other g p a s := by
  induction s generalizing p a with
  | nil => exact h _ (by simp)
  | cons b s ih =>
    simp only [other]
    rw [h (p++(a && b)::(a || b)::s) (by simp)]
    congr 1
    apply ih
    simpa [List.append_assoc] using h

private theorem bundled_EmptyStart_miss_length_congr {f g : Obs} (w : List Bool)
    (h : ∀ v, v.length = w.length → f v = g v) : miss f w = miss g w := by
  cases w with
  | nil => exact h [] rfl
  | cons a s =>
    change invRate s * ((if a then f (true::s) else 0)+other f [] a s) = _
    rw [h (true::s) rfl, bundled_EmptyStart_other_length_congr [] a s h]
    rfl

private theorem bundled_EmptyStart_between_length_congr (k : ℕ) {f g : Obs} (w : List Bool)
    (h : ∀ v, v.length = w.length → f v = g v) : between k f w = between k g w := by
  induction k generalizing w with
  | zero => exact h _ rfl
  | succ k ih =>
    apply bundled_EmptyStart_miss_length_congr
    intro v hv
    exact ih v (fun q hq => h q (hq.trans hv))

/-- A first hit from an N-site word only queries rewards on legitimate
N-site entrance edges. -/
theorem firstFrom_size_congr (n : ℕ) (w : List Bool) (hw : w.length=n+1) {g h : Reward}
    (he : ∀ s, s.length = n → g (false::s) (true::s) = h (false::s) (true::s)) :
    firstFrom g w = firstFrom h w := by
  apply tsum_congr
  intro k
  apply bundled_EmptyStart_between_length_congr
  intro v hv
  cases v with
  | nil => rfl
  | cons a s =>
    cases a with
    | true => rfl
    | false =>
      have hs : s.length=n := by
        simpa only [List.length_cons, Nat.add_right_cancel_iff] using (hv.trans hw)
      exact congrArg (fun q => invRate s * q) (he s hs)

private theorem bundled_EmptyStart_other_empty (f : Obs) (p : List Bool) (n : ℕ) :
    other f p false (List.replicate n false) =
      ((n:ℝ)+1) * f (p++List.replicate (n+1) false) := by
  induction n generalizing p with
  | zero => simp [other]
  | succ n ih =>
    simp only [List.replicate_succ, other, Bool.false_and, Bool.false_or, ih,
      Nat.cast_add, Nat.cast_one, List.append_assoc, List.singleton_append]
    ring

private theorem bundled_EmptyStart_rate_empty (n : ℕ) : invRate (List.replicate n false) = ringProb (n+1) := by
  simp only [invRate, List.length_replicate, ringProb, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private theorem bundled_EmptyStart_miss_empty (n : ℕ) (f : Obs) :
    miss f (List.replicate (n+1) false) = (1-ringProb (n+1)) * f (List.replicate (n+1) false) := by
  change invRate (List.replicate n false) * (0+other f [] false (List.replicate n false)) = _
  rw [bundled_EmptyStart_other_empty, bundled_EmptyStart_rate_empty]
  simp only [List.nil_append, zero_add, ringProb,
    Nat.cast_add, Nat.cast_one]
  have h : (n:ℝ)+1+1 ≠ 0 := by positivity
  field_simp
  ring

private theorem bundled_EmptyStart_between_empty (n k : ℕ) (f : Obs) :
    between k f (List.replicate (n+1) false) =
      (1-ringProb (n+1))^k * f (List.replicate (n+1) false) := by
  induction k with
  | zero => simp [between]
  | succ k ih => rw [between, bundled_EmptyStart_miss_empty, ih, pow_succ]; ring

/-- A successful entrance from the fully empty chain eventually occurs
with probability one and produces exactly the fresh post-state. -/
theorem firstFrom_empty (n : ℕ) (g : Reward) :
    firstFrom g (List.replicate (n+1) false) = g (List.replicate (n+1) false) (fresh n) := by
  have hq : ringProb (n+1) ≤ 1 := by
    unfold ringProb
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hp := ringProb_pos (n+1)
  have hmark : mark g (List.replicate (n+1) false) = ringProb (n+1) *
      g (List.replicate (n+1) false) (fresh n) := by
    change invRate (List.replicate n false) * _ = _
    rw [bundled_EmptyStart_rate_empty]
    rfl
  rw [firstFrom]
  simp_rw [bundled_EmptyStart_between_empty, hmark]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (sub_nonneg.mpr hq) (by linarith : 1-ringProb (n+1)<1)]
  simp [hp.ne']

/-- Repeat the actual first-success search on whole configurations,
allowing all ordinary self-loops between successive marked transitions. -/
noncomputable def actualEntrances : ℕ → Obs → Obs
  | 0, f => f
  | k+1, f => firstFrom (fun _ post => actualEntrances k f post)

theorem advances_exact (n k : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) (x : Tail n) :
    advances n k f x = actualEntrances k (fun v => f (decode n v)) (encode n x) := by
  induction k generalizing x with
  | zero => simp [advances, actualEntrances, decode_encode]
  | succ k ih =>
    rw [advances, evolve_eq_search n (advances_valid n k hf), actualEntrances]
    apply firstFrom_size_congr n _ (by simp [encode])
    intro s hs
    exact (ih (decode n (true::s))).trans (by rw [encode_decode n s hs])

theorem encode_emptyTail (n : ℕ) : encode n (emptyTail n) = fresh n := by
  have h := encode_decode n (List.replicate n false) (by simp)
  have hd : decode n (true::List.replicate n false) = emptyTail n := decode_fresh n
  rw [hd] at h
  exact h

/-- Under a real empty start the post-state of entrance number k+1,
scored by any test in [0,1], has exactly this finite-matrix value. -/
theorem empty_actual (n k : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) :
    actualEntrances (k+1) (fun v => f (decode n v)) (List.replicate (n+1) false) =
      advances n k f (emptyTail n) := by
  rw [actualEntrances, firstFrom_empty, advances_exact n k hf, encode_emptyTail]

/-- Every bounded post-state test converges to the stationary Palm average
along the successful entrance labels of the initially vacant physical chain. -/
theorem empty_actual_limit (n : ℕ) {f : Tail n → ℝ} (hf : UnitTest f) :
    Tendsto (fun k => actualEntrances (k+1) (fun v => f (decode n v))
      (List.replicate (n+1) false)) atTop (𝓝 (π n f)) := by
  simp only [empty_actual n _ hf]
  exact entrance_mixing n hf _

theorem empty_actual_prefix_late (j t : ℕ) (ht : 3 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K, actualEntrances (k+1)
      (fun v => rarePrefix (10*j+t) (10*j) j (decode (10*j+t) v))
      (List.replicate (10*j+t+1) false) <
        ((10*j:ℕ)+1:ℝ)*(2/3:ℝ)^j + ε := by
  simpa only [empty_actual _ _ (rarePrefix_valid ..)] using empty_start_prefix_late j t ht ε hε

end TasepPalm
end

-- Source module TapeReduction
section
/-! Final quantifier assembly for H3. The sole input is equality in law of
one scalar entrance-cylinder event for the original independent-exponential
tape and the uniformized chain. All estimates, limits and size/label choices
below are already proved for their respective concrete models. -/
namespace TasepPalm

open Filter Topology MeasureTheory OMA.S_mo_463426 TASEPStationaryPrefix

/-- The actual finite-ring reward. Start with all N sites empty, wait for K
successful inlet rings, then count holes on the next 10j sites beyond the
newly occupied inlet. -/
noncomputable def ringBlocked (N K j : ℕ) : ℝ :=
  actualEntrances K (fun post => if holes (post.tail.take (10*j)) ≤ j then 1 else 0)
    (List.replicate N false)

/-- Only the equality of the one original tape marginal and this actual
empty-start ring marginal is required, eventually in K for each long chain. -/
def TapeRingBlockedLaw : Prop :=
  ∀ N j : ℕ, 0 < j → 18*j < N → ∀ᶠ K : ℕ in atTop,
    tapeLaw N K {ω | TasepEmpty.blockedPrefix 1 j ω} = ENNReal.ofReal (ringBlocked N K j)

private theorem bundled_TapeReduction_actual_size_congr (k n : ℕ) {f g : Obs} (w : List Bool) (hw : w.length = n+1)
    (h : ∀ v, v.length = n+1 → f v = g v) :
    actualEntrances k f w = actualEntrances k g w := by
  induction k generalizing w with
  | zero => exact h w hw
  | succ k ih =>
    apply firstFrom_size_congr n w hw
    intro s hs
    exact ih (true::s) (by simp [hs])

private theorem bundled_TapeReduction_ringBlocked_actual (n k j : ℕ) :
    ringBlocked (n+1) (k+1) j = advances n k (rarePrefix n (10*j) j) (emptyTail n) := by
  rw [←empty_actual n k (rarePrefix_valid ..)]
  apply bundled_TapeReduction_actual_size_congr (k+1) n _ (by simp)
  intro w hw
  cases w with
  | nil => simp at hw
  | cons a s =>
    have hs : s.length = n := by simpa using hw
    have h := encode_decode n s hs
    simp only [encode, List.cons.injEq, true_and] at h
    change (if holes (s.take (10*j)) ≤ j then 1 else 0) =
      if holes ((List.ofFn (decode n (true::s))).take (10*j)) ≤ j then 1 else 0
    rw [h]

theorem ringBlocked_limit (j t : ℕ) :
    Tendsto (fun k => ringBlocked (10*j+t+1) (k+1) j) atTop (𝓝 (fewHoles (10*j) t j)) := by
  simp only [bundled_TapeReduction_ringBlocked_actual]
  exact empty_start_prefix_limit (10*j) t j

/-- The fixed constant is exactly 80 and the remaining quantifier order,
including the unbounded-choice label L, is the official H3 statement. -/
theorem eager_H3_eighty (hbridge : TapeRingBlockedLaw) :
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ N j : ℕ, J ≤ j → j ≤ N →
      ∀ M : ℕ, ∃ L : ℕ, M ≤ L ∧
        tapeLaw N L {ω | 80*(j:ℝ) < transit 1 j ω} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨Jf,hf⟩ := fewHoles_uniform (ε/3) he
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  obtain ⟨Jp,hp⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε/3) he)
  refine ⟨max 1 (max Jf Jp), ?_⟩
  intro N j hJ hjN M
  have hj : 0 < j := by omega
  have hpow : (1/2:ℝ)^j < ε/3 := hp j (by omega)
  by_cases short : N ≤ 18*j
  · let L := max M 1
    refine ⟨L, le_max_left .., ?_⟩
    have h := TasepEmpty.empty_eighty N L j 1 (by norm_num) (by dsimp [L]; omega) hj hjN
      ((min_le_left N L).trans short)
    exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · let t := N - (10*j+1)
    have ht : 3 ≤ t := by dsimp [t]; omega
    have hN : 10*j+t+1 = N := by dsimp [t]; omega
    have hrare : fewHoles (10*j) t j < ε/3 := hf j (by omega) t ht
    have hlim' := ringBlocked_limit j t
    obtain ⟨Kr,hKr⟩ := eventually_atTop.1 ((tendsto_order.1 hlim').2
      (fewHoles (10*j) t j + ε/3) (by linarith))
    obtain ⟨Kb,hKb⟩ := eventually_atTop.1 (hbridge N j hj (by omega))
    let k := max M (max Kr Kb)
    have hK : Kr ≤ k := by dsimp [k]; omega
    have hB : Kb ≤ k+1 := by dsimp [k]; omega
    have hr := hKr k hK
    change ringBlocked (10*j+t+1) (k+1) j < _ at hr
    rw [hN] at hr
    refine ⟨k+1, by dsimp [k]; omega, ?_⟩
    have hu := TasepEmpty.original_tail_union N (k+1) j 1 (by norm_num) (by omega) hj hjN
    rw [hKb (k+1) hB] at hu
    apply hu.trans
    calc
      _ ≤ ENNReal.ofReal (2*ε/3) + ENNReal.ofReal (ε/3) :=
        add_le_add (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal hpow.le)
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith : 0 ≤ 2*ε/3) he.le]
        congr 1
        ring

theorem H3_of_tape_ring (hbridge : TapeRingBlockedLaw) : TasepBundledReduction.H3 :=
  ⟨80, by norm_num, eager_H3_eighty hbridge⟩


end TasepPalm
end

-- Source module HistoryMeasures
section
/-! Real masses of strict histories and their terminal marked event, all evaluated
on the original tape. -/
noncomputable section
namespace TasepChronology

open OMA.S_mo_463426 OMA.TASEPClocks TasepWindow TasepEmpty TasepPalm
open MeasureTheory ProbabilityTheory TASEPStationaryPrefix
open scoped ENNReal
noncomputable local instance bundled_HistoryMeasures_propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

local instance (N K : ℕ) : IsProbabilityMeasure (tapeLaw N K) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold tapeLaw
  infer_instance

def mass {N K : ℕ} (l : List (Key N K)) : ℝ := (tapeLaw N K (event l)).toReal
def scoreMass {N K : ℕ} (j : ℕ) (l : List (Key N K)) : ℝ :=
  (tapeLaw N K (event l ∩ {ω | blockedPrefix 1 j ω})).toReal

def holeTest (j : ℕ) (w : List Bool) : ℝ := if holes (w.tail.take (10*j)) ≤ j then 1 else 0

def watch (N k : ℕ) : Key N (k+1) := (Fin.last k,0)

theorem positive_witness {N K : ℕ} (l : List (Key N K)) (hm : 0 < mass l) :
    ∃ ω : Tape N K, ω ∈ event l ∧ ∀ q, 0 < ω q := by
  by_contra! h
  have hz : ∀ᵐ ω ∂tapeLaw N K, ω ∉ event l := by
    filter_upwards [tape_ae_positive N K] with ω hp
    intro hw
    obtain ⟨q,hq⟩ := h ω hw
    exact (not_lt_of_ge hq) (hp q)
  have hzero := measure_eq_zero_iff_ae_notMem.mpr hz
  simp [mass, hzero] at hm

theorem score_le_mass {N K : ℕ} (j : ℕ) (l : List (Key N K)) : scoreMass j l ≤ mass l :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)

theorem mass_choice {N K : ℕ} (hN : 0<N) (p : Key N K) (v : List (Key N K))
    (hm : 0 < mass (p::v)) (q : Choices (p::v)) :
    mass (q.val.val::p::v) = mass (p::v) / (Fintype.card (Choices (p::v)):ℝ) := by
  obtain ⟨ω,hω,_⟩ := positive_witness (p::v) hm
  have hl := (layer_iff _ _ _).mpr ((prefix_at_last _ _ _).mp hω).2
  have hc := isIdeal_of_layer hN _ _ (waitAt_nonneg 1 (by norm_num) ω) _ (departure_nonneg _ _ (waitAt_nonneg 1 (by norm_num) ω) _ _) hl
  have h := congrArg ENNReal.toReal (child_mass hN p v hc q)
  simpa [mass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1/(Fintype.card (Choices (p::v)):ℝ)), div_eq_mul_inv] using h

theorem score_split {N K : ℕ} (hN : 0 < N) (j : ℕ) (l : List (Key N K))
    (hrem : ∃ r : Key N K, r ∉ l) :
    scoreMass j l = ∑ q : Choices l, scoreMass j (q.val.val::l) := by
  have h := congrArg ENNReal.toReal (children_sum hN l hrem _ (measurableSet_blockedPrefix 1 j))
  simpa only [scoreMass, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] using h

theorem layer_at_watch {N k : ℕ} (v : List (Key N (k+1))) {ω : Tape N (k+1)}
    (hω : ω ∈ event (watch N k :: v)) :
    exactLayer N (k+1) (historyMask (watch N k::v)) (waitAt 1 ω) (departure N (waitAt 1 ω) (k+1) 0) :=
  (layer_iff _ _ _).mpr ((prefix_at_last _ _ _).mp hω).2

theorem flux_full_at_watch {N k : ℕ} (hN : 0<N) (v : List (Key N (k+1)))
    (hm : 0 < mass (watch N k::v)) : historyFlux (watch N k::v) 0 = k+1 := by
  obtain ⟨ω,hw,_⟩ := positive_witness _ hm
  have hp := waitAt_nonneg 1 (by norm_num) ω
  have hT := departure_nonneg N _ hp (k+1) 0
  have hl := layer_at_watch v hw
  rw [historyFlux_eq_flux N (k+1) hN _ hp _ hT _ (order_nodup _ _ hw.1) hl 0 (by omega)]
  apply le_antisymm (flux_le_labels ..)
  exact (completed_iff_flux N (k+1) hN _ hp _ hT (k+1) 0 le_rfl (by omega)).mp le_rfl

theorem notyet_at_watch {N k : ℕ} (hN : 0<N) (p : Key N (k+1)) (v : List (Key N (k+1)))
    (hm : 0 < mass (p::v)) (hn : watch N k ∉ p::v) : historyFlux (p::v) 0 < k+1 := by
  obtain ⟨ω,hw,_⟩ := positive_witness _ hm
  have hp := waitAt_nonneg 1 (by norm_num) ω
  let T := timeOf (waitAt 1 ω) p
  have hT : 0 ≤ T := departure_nonneg N _ hp _ _
  have hprop := (prefix_at_last _ _ _).mp hw
  have hl := (layer_iff (p::v) _ T).mpr hprop.2
  have hnT := mt (hprop.2 (watch N k)).mpr hn
  rw [historyFlux_eq_flux N (k+1) hN _ hp _ hT _ (order_nodup _ _ hw.1) hl 0 (by omega)]
  apply lt_of_not_ge
  exact fun h => hnT ((completed_iff_flux N (k+1) hN _ hp _ hT (k+1) 0 le_rfl (by omega)).mpr h)

theorem score_terminal {N k : ℕ} (hN : 0<N) (j : ℕ) (v : List (Key N (k+1))) :
    scoreMass j (watch N k::v) = mass (watch N k::v) *
      holeTest j (fluxWord N (historyFlux (watch N k::v))) := by
  let l := watch N k::v
  let W := fluxWord N (historyFlux l)
  have ha : ∀ᵐ ω ∂tapeLaw N (k+1), ω ∈ event l →
      (blockedPrefix 1 j ω ↔ holes (W.tail.take (10*j)) ≤ j) := by
    filter_upwards [tape_ae_positive N (k+1)] with ω hp hw
    have hn := order_nodup _ _ hw.1
    have htime := layer_at_watch v hw
    have hword := history_at_entry N (k+1) hN (by omega) _ (waitAt_nonneg 1 (by norm_num) ω)
      (positive_wait ω hp k (by omega) 1 hN) l hn htime
    change holes ((entranceWord N (waitAt 1 ω) (k+1)).take (10*j)) ≤ j ↔ holes (W.tail.take (10*j)) ≤ j
    dsimp [W]
    rw [hword]
    rfl
  by_cases hb : holes (W.tail.take (10*j)) ≤ j
  · have hset : (event l ∩ {ω | blockedPrefix 1 j ω} : Set (Tape N (k+1))) =ᵐ[tapeLaw N (k+1)] event l := by
      filter_upwards [ha] with ω h
      exact propext ⟨And.left,fun hω => ⟨hω,(h hω).mpr hb⟩⟩
    change (tapeLaw N (k+1) _).toReal = mass l * holeTest j W
    rw [measure_congr hset, holeTest, if_pos hb, mul_one]
    rfl
  · have hset : (event l ∩ {ω | blockedPrefix 1 j ω} : Set (Tape N (k+1))) =ᵐ[tapeLaw N (k+1)] (∅ : Set _) := by
      filter_upwards [ha] with ω h
      apply propext
      exact ⟨fun ⟨hω,hb'⟩ => False.elim (hb ((h hω).mp hb')),False.elim⟩
    change (tapeLaw N (k+1) _).toReal = mass l * holeTest j W
    rw [measure_congr hset, holeTest, if_neg hb, mul_zero, measure_empty, ENNReal.toReal_zero]

end TasepChronology
end
end

-- Source module FirstRing
section
/-! Renewal and uniform bond-choice identities for the embedded entrance kernel. -/
noncomputable section
namespace TasepSchedule

open TasepPalm Filter Topology

private theorem bundled_FirstRing_other_zero (p : List Bool) (a : Bool) (s : List Bool) :
    other (fun _ => 0) p a s = 0 := by
  induction s generalizing p a with
  | nil => rfl
  | cons b s ih => simp [other,ih]

private theorem bundled_FirstRing_miss_zero (w : List Bool) : miss (fun _ => 0) w = 0 := by
  cases w with
  | nil => rfl
  | cons a s => cases a <;> simp [miss,bundled_FirstRing_other_zero]

theorem other_limit (F : ℕ → Obs) (f : Obs)
    (h : ∀ w, Tendsto (fun m => F m w) atTop (𝓝 (f w))) (p : List Bool) (a : Bool) (s : List Bool) :
    Tendsto (fun m => other (F m) p a s) atTop (𝓝 (other f p a s)) := by
  induction s generalizing p a with
  | nil => exact h _
  | cons b s ih => exact (h _).add (ih _ _)

theorem miss_limit (F : ℕ → Obs) (f : Obs)
    (h : ∀ w, Tendsto (fun m => F m w) atTop (𝓝 (f w))) (w : List Bool) :
    Tendsto (fun m => miss (F m) w) atTop (𝓝 (miss f w)) := by
  cases w with
  | nil => exact h _
  | cons a s =>
    cases a with
    | false => simpa [miss] using (other_limit F f h [] false s).const_mul (invRate s)
    | true => simpa [miss] using ((h _).add (other_limit F f h [] true s)).const_mul (invRate s)

private theorem bundled_FirstRing_miss_partial (g : Reward) (m : ℕ) (w : List Bool) :
    miss (fun v => ∑ i ∈ Finset.range m, between i (mark g) v) w =
      ∑ i ∈ Finset.range m, between (i+1) (mark g) w := by
  induction m with
  | zero => simp [bundled_FirstRing_miss_zero]
  | succ m ih =>
    simp only [Finset.sum_range_succ, miss_add]
    rw [ih]
    rfl

/-- Condition on one actual bond ring, retaining each unsuccessful self-loop. -/
theorem firstFrom_first_ring (g : Reward) (hg : Valid g) (w : List Bool) :
    firstFrom g w = mark g w + miss (firstFrom g) w := by
  have h := (firstFrom_limit hg w).comp (tendsto_add_atTop_nat 1)
  have h' := (miss_limit _ _ (firstFrom_limit hg) w).const_add (mark g w)
  apply tendsto_nhds_unique h _
  apply h'.congr'
  apply Filter.Eventually.of_forall
  intro m
  change mark g w + miss _ w = ∑ i ∈ Finset.range (m+1), between i (mark g) w
  rw [bundled_FirstRing_miss_partial, Finset.sum_range_succ', add_comm]
  rfl

end TasepSchedule
end
end

-- Source module ActiveSchedule
section
/-! The embedded chain satisfies a recursion over exactly the available successful
moves. All inactive rings cancel explicitly. -/
noncomputable section
namespace TasepSchedule

open TasepWindow TasepPalm

theorem other_bonds (f : Obs) (p : List Bool) (a : Bool) (s : List Bool) :
    other f p a s = ∑ b ∈ Finset.range (s.length+1),
      f (ringAt (p++a::s) (p.length+b+1)) := by
  induction s generalizing p a with
  | nil => simp [other, ringAt_exit]
  | cons c s ih =>
    rw [other, ih (p++[a]) c]
    simp only [List.length_cons, Finset.sum_range_succ' _ (s.length+1), Nat.add_zero, ringAt_inner]
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add,List.append_assoc,
      List.cons_append,List.nil_append]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    congr 2
    omega

/-- The reward after the next real update. Only a new entrant decreases the
number of future entrances still being sought. -/
def nextScore (g : Reward) (w : List Bool) (b : ℕ) : ℝ :=
  if b = 0 ∧ w.head? = some false then g w (ringAt w b) else firstFrom g (ringAt w b)

theorem multiply_first_ring (g : Reward) (hg : Valid g) (a : Bool) (s : List Bool) :
    ((s.length:ℝ)+2)*firstFrom g (a::s) =
      ∑ b ∈ Finset.range (s.length+2), nextScore g (a::s) b := by
  have h := firstFrom_first_ring g hg (a::s)
  rw [Finset.sum_range_succ' _ (s.length+1)]
  have hi : (∑ b ∈ Finset.range (s.length+1), nextScore g (a::s) (b+1)) =
      other (firstFrom g) [] a s := by
    rw [other_bonds]
    simp [nextScore]
  rw [hi]
  cases a <;> simp [nextScore,mark,miss,invRate,ringAt_entry] at h ⊢ <;>
    field_simp at h <;> linarith

def activeBonds (w : List Bool) : Finset ℕ :=
  (Finset.range (w.length+1)).filter (fun b => ringAt w b ≠ w)

private theorem bundled_ActiveSchedule_inactive_score {w : List Bool} (g : Reward) {b : ℕ} (h : ringAt w b = w) :
    nextScore g w b = firstFrom g w := by
  have hx : ¬ (b = 0 ∧ w.head? = some false) := by
    rintro ⟨rfl, hw⟩
    cases w with
    | nil => simp at hw
    | cons a s => cases a <;> simp_all [ringAt_entry]
  simp [nextScore, hx, h]

/-- Dividing this identity by the number of active bonds gives uniform choice among them. -/
theorem active_recursion (g : Reward) (hg : Valid g) (a : Bool) (s : List Bool) :
    ((activeBonds (a::s)).card:ℝ) * firstFrom g (a::s) =
      ∑ b ∈ activeBonds (a::s), nextScore g (a::s) b := by
  let w := a::s
  let allB := Finset.range (w.length+1)
  let A := activeBonds w
  have hsub : A ⊆ allB := Finset.filter_subset _ _
  have hf : ∑ b ∈ allB \ A, nextScore g w b =
      ((allB \ A).card : ℝ) * firstFrom g w := by
    calc
      _ = ∑ _b ∈ allB \ A, firstFrom g w := by
        apply Finset.sum_congr rfl
        intro b hb
        apply bundled_ActiveSchedule_inactive_score
        have ⟨hb₁,hb₂⟩ := Finset.mem_sdiff.mp hb
        have : ¬ (b ∈ allB ∧ ringAt w b ≠ w) := by
          simpa only [A, activeBonds, Finset.mem_filter] using hb₂
        exact Classical.byContradiction fun h => this ⟨hb₁,h⟩
      _ = _ := by simp
  have hs := Finset.sum_sdiff hsub (f := nextScore g w)
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hc' : ((allB \ A).card:ℝ) + (A.card:ℝ) = ((allB.card:ℕ):ℝ) := by exact_mod_cast hc
  have ha : (allB.card:ℝ) * firstFrom g w = ∑ b ∈ allB, nextScore g w b := by
    simpa [allB, w, add_assoc] using multiply_first_ring g hg a s
  change (A.card:ℝ) * firstFrom g w = _
  rw [hf] at hs
  linear_combination ha - hs + (firstFrom g w)*hc'

theorem actual_valid (f : Obs) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) (k : ℕ) :
    ∀ w, 0 ≤ actualEntrances k f w ∧ actualEntrances k f w ≤ 1 := by
  induction k with
  | zero => exact hf
  | succ k ih => exact fun w => firstFrom_bounds ⟨fun _ v => (ih v).1,fun _ v => (ih v).2⟩ w

theorem entrance_recursion (f : Obs) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1)
    (k : ℕ) (a : Bool) (s : List Bool) :
    ((activeBonds (a::s)).card:ℝ) * actualEntrances (k+1) f (a::s) =
      ∑ b ∈ activeBonds (a::s),
        if b = 0 then actualEntrances k f (ringAt (a::s) b)
        else actualEntrances (k+1) f (ringAt (a::s) b) := by
  let g : Reward := fun _ post => actualEntrances k f post
  have hg : Valid g := ⟨fun _ v => (actual_valid f hf k v).1,fun _ v => (actual_valid f hf k v).2⟩
  apply (active_recursion g hg a s).trans
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : b=0
  · subst b
    cases a with
    | false => simp [nextScore,g]
    | true => simp [activeBonds,ringAt_entry] at hb
  · simp [nextScore,h,actualEntrances,g]

end TasepSchedule
end
end

-- Source module HistoryValue
section
/-! Harmonicity of the future-entrance score on any current strict service history. -/
noncomputable section
namespace TasepChronology
open TasepWindow TasepPalm TasepSchedule OMA.TASEPClocks OMA.S_mo_463426

noncomputable local instance bundled_HistoryValue_propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Observed history is newest first. The observable is evaluated at the
post-state of entrance K, or immediately when that entrance has occurred. -/
def value (N K : ℕ) (f : Obs) (l : List (Key N K)) : ℝ :=
  actualEntrances (K-historyFlux l 0) f (fluxWord N (historyFlux l))

private theorem bundled_HistoryValue_childState {N K : ℕ} (hN : 0<N) (l : List (Key N K))
    (slope : ∀ b, b<N → historyFlux l (b+1) ≤ historyFlux l b ∧
      historyFlux l b ≤ historyFlux l (b+1)+1) (q : Key N K)
    (ha : bondActive N (historyFlux l) q.2.val) :
    fluxWord N (historyFlux (q::l)) = ringAt (fluxWord N (historyFlux l)) q.2.val := by
  have hfun : historyFlux (q::l) = raiseFlux (historyFlux l) q.2.val := by
    funext b
    rw [historyFlux_cons]
    by_cases h : q.2.val=b
    · simp [raiseFlux,h]
    · simp [raiseFlux,h,Ne.symm h]
  rw [hfun]
  exact word_after_raise N hN _ _ (Nat.le_of_lt_succ q.2.isLt) slope ha

/-- The finite current's enabled service labels are in bijection with active
physical bonds. No outgoing history is required to occur on the current tape. -/
theorem value_harmonic_on_layer {N K : ℕ} (hN : 0<N) (f : Obs)
    (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) (l : List (Key N K)) (hn : l.Nodup)
    (σ : Service) (hσ : ∀ k b, 0 ≤ σ k b) (T : ℝ) (hT : 0 ≤ T)
    (hL : exactLayer N K (historyMask l) σ T) (hleft : historyFlux l 0<K) :
    (Fintype.card (activeKey N K (historyMask l)) : ℝ) * value N K f l =
      ∑ q : activeKey N K (historyMask l), value N K f (q.val.val::l) := by
  classical
  let C := historyMask l
  let W := fluxWord N (historyFlux l)
  let A := activeBonds W
  let k := K-historyFlux l 0-1
  let score := fun b : ℕ => if b=0 then actualEntrances k f (ringAt W b)
                                else actualEntrances (k+1) f (ringAt W b)
  have height := historyFlux_eq_flux N K hN σ hσ T hT l hn hL
  have hbefore : T < departure N σ K 0 := by
    by_contra! h
    have hh := (completed_iff_flux N K hN σ hσ T hT K 0 le_rfl (Nat.zero_le _)).mp h
    rw [← height 0 (Nat.zero_le _)] at hh
    omega
  have hlen : W.length=N := by simp [W,fluxWord]
  have slopes (s : ℕ) (hs : s<N) : historyFlux l (s+1) ≤ historyFlux l s ∧
      historyFlux l s ≤ historyFlux l (s+1)+1 := by
    rw [height (s+1) hs, height s hs.le]
    exact flux_slope N K hN σ hσ T hT s hs
  have chosen (b : ℕ) (hb : b≤N) : ringAt W b ≠ W ↔
      ∃! i : Fin K, enabled N C i b ∧ ¬C i b :=
    history_ring_iff_unique_key N K hN σ hσ T hT hbefore l hn hL b hb
  have keyInfo (q : activeKey N K C) :
      q.val.val.1.val = flux N K σ T q.val.val.2.val ∧
      bondActive N (flux N K σ T) q.val.val.2.val :=
    (ideal_key_iff N K hN σ hσ T hT C hL _ _ q.val.val.1.isLt
      (Nat.le_of_lt_succ q.val.val.2.isLt)).mp ⟨q.2,q.1.2⟩
  have changed (q : activeKey N K C) : ringAt W q.val.val.2.val ≠ W := by
    rw [show W = fluxWord N (flux N K σ T) from historyWord_eq_fluxWord _ _ hN _ hσ _ hT _ hn hL]
    exact (ring_changed_iff_active N hN _ _ (Nat.le_of_lt_succ q.val.val.2.isLt)).mpr (keyInfo q).2
  let toBond : activeKey N K C → ↥A := fun q =>
    ⟨q.val.val.2.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hlen]; exact q.val.val.2.isLt),
        changed q⟩⟩
  have hi : Function.Injective toBond := by
    intro q r he
    have he₂ : q.val.val.2.val = r.val.val.2.val := congrArg Subtype.val he
    have he₁ : q.val.val.1.val = r.val.val.1.val :=
      (keyInfo q).1.trans ((congrArg (flux N K σ T) he₂).trans (keyInfo r).1.symm)
    exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext he₁) (Fin.ext he₂)))
  have hs : Function.Surjective toBond := by
    intro y
    obtain ⟨hb,hy⟩ := Finset.mem_filter.mp y.2
    have hb' : y.val ≤ N := by
      have hh := Finset.mem_range.mp hb
      rw [hlen] at hh
      omega
    obtain ⟨i, he, _⟩ := (chosen y.val hb').mp hy
    exact ⟨⟨⟨(i,⟨y.val,by omega⟩),he.2⟩,he.1⟩,Subtype.ext rfl⟩
  let e := Equiv.ofBijective toBond ⟨hi,hs⟩
  have ec : Fintype.card (activeKey N K C) = A.card := by simpa using Fintype.card_congr e
  have hrem : K-historyFlux l 0 = k+1 := by dsimp [k]; omega
  have hrec : (A.card : ℝ)* value N K f l = ∑ b ∈ A, score b := by
    change ((activeBonds W).card:ℝ)*actualEntrances (K-historyFlux l 0) f W = _
    rw [hrem]
    change _ = ∑ b ∈ activeBonds W, if b=0 then actualEntrances k f (ringAt W b)
      else actualEntrances (k+1) f (ringAt W b)
    cases he : W with
    | nil => simp [he] at hlen; omega
    | cons a s => exact entrance_recursion f hf k a s
  have eqscore (q : activeKey N K C) : score (e q).val = value N K f (q.val.val::l) := by
    have bcap := Nat.le_of_lt_succ q.val.val.2.isLt
    have ha := (ring_changed_iff_active N hN (historyFlux l) _ bcap).mp (changed q)
    have hu := bundled_HistoryValue_childState hN l slopes q.val.val ha
    change (if q.val.val.2.val=0 then actualEntrances k f (ringAt W q.val.val.2.val)
      else actualEntrances (k+1) f (ringAt W q.val.val.2.val)) =
      actualEntrances (K-historyFlux (q.val.val::l) 0) f (fluxWord N (historyFlux (q.val.val::l)))
    rw [hu,historyFlux_cons]
    by_cases h : q.val.val.2.val=0
    · simp only [h,↓reduceIte]
      rw [show K-(historyFlux l 0+1)=k by dsimp [k]; omega]
    · simp [h,hrem,W]
  change (Fintype.card (activeKey N K C):ℝ)*value N K f l = _
  rw [ec,hrec]
  calc
    _ = ∑ y : ↥A, score y.val := (Finset.sum_attach A score).symm
    _ = ∑ q : activeKey N K C, score (e q).val := (e.sum_comp (fun y : ↥A => score y.val)).symm
    _ = _ := Finset.sum_congr rfl (fun q _ => eqscore q)

/-- A single actual tape witnessing the nonempty chronological prefix suffices
for the deterministic harmonic identity. -/
theorem history_harmonic {N K : ℕ} (hN : 0<N) (f : Obs) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1)
    (p : Key N K) (v : List (Key N K)) (ω : Tape N K) (hω : ω ∈ event (p::v))
    (hleft : historyFlux (p::v) 0<K) :
    (Fintype.card (activeKey N K (historyMask (p::v))) : ℝ)*value N K f (p::v) =
      ∑ q : activeKey N K (historyMask (p::v)), value N K f (q.val.val::p::v) := by
  let σ := waitAt 1 ω
  have hσ := waitAt_nonneg 1 (by norm_num) ω
  have hh := (prefix_at_last (timeOf σ) p v).mp hω
  exact value_harmonic_on_layer hN f hf (p::v) (order_nodup _ _ hh.1)
    σ hσ (timeOf σ p) (departure_nonneg N σ hσ _ _)
    ((layer_iff (p::v) σ _).mpr hh.2) hleft

end TasepChronology
end
end

-- Source module HistoryTree
section
/-! Finite backward induction for the two event models. The parent supplies
local mass identities only for nonterminal histories having positive mass.
No irreducibility, a priori probability for an entire history, or limiting
operation enters this finite tree argument. -/
namespace TasepHistoryTree

open OMA.TASEPClocks TasepWindow
noncomputable local instance bundled_HistoryTree_propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev History (N K : ℕ) := List (Key N K)
abbrev Child {N K : ℕ} (l : History N K) := activeKey N K (historyMask l)

def child {N K : ℕ} (l : History N K) (q : Child l) : History N K := q.1.1 :: l

def remaining {N K : ℕ} (l : History N K) : ℕ := Fintype.card (Key N K) - l.length

theorem child_nodup {N K : ℕ} {l : History N K} (hn : l.Nodup) (q : Child l) :
    (child l q).Nodup :=
  List.nodup_cons.mpr ⟨fun h => q.1.2 ((historyMask_key l q.1.1).mpr h), hn⟩

theorem remaining_child_lt {N K : ℕ} {l : History N K} (hn : l.Nodup) (q : Child l) :
    remaining (child l q) < remaining l := by
  have hlen := List.toFinset_card_of_nodup (child_nodup hn q)
  have hh := Finset.card_le_univ ((child l q).toFinset)
  rw [hlen] at hh
  simp only [remaining, child, List.length_cons] at *
  omega

/-- The exact physical child indices of a history missing a specified watch
key are nonempty. This follows from the predecessor DAG itself, independent
of any probability associated with this history. -/
theorem child_of_missing {N K : ℕ} (hN : 0<N) (l : History N K) (watch : Key N K)
    (hm : watch ∉ l) : Nonempty (Child l) := by
  let w : Service := fun _ _ => 1
  have hp : TasepFrontier.FinitePositive N K w := fun _ _ _ _ => zero_lt_one
  obtain ⟨q,hq,he,_⟩ := TasepFrontier.frontier_before hN hp (historyMask l) watch
    (fun h => hm ((historyMask_key l watch).mp h))
  exact ⟨⟨⟨q,hq⟩,he⟩⟩

/-- Three exact real-valued identities at a nonterminal node. Child
distribution and physical mass enter separately from the score recursion. -/
structure Branch {N K : ℕ} (m u V : History N K → ℝ) (l : History N K) : Prop where
  joint : u l = ∑ q : Child l, u (child l q)
  mass : ∀ q : Child l, m (child l q) = m l / (Fintype.card (Child l):ℝ)
  value : (Fintype.card (Child l):ℝ) * V l = ∑ q : Child l, V (child l q)

/-- From any repetition-free reverse history, the joint score equals its
mass times the ring value if local equations hold at every positive-mass,
nonterminal node and such nodes have a child. -/
theorem factor_at_terminal {N K : ℕ} (keep stop : History N K → Prop) (m u V : History N K → ℝ)
    (nonneg : ∀ l, keep l → l.Nodup → 0 ≤ m l)
    (zero : ∀ l, keep l → l.Nodup → m l=0 → u l=0)
    (leaf : ∀ l, keep l → l.Nodup → 0 < m l → stop l → u l = m l * V l)
    (step : ∀ l, keep l → l.Nodup → 0 < m l → ¬ stop l → Nonempty (Child l) ∧ Branch m u V l)
    (next : ∀ l, keep l → l.Nodup → 0 < m l → ¬ stop l → ∀ q : Child l, keep (child l q))
    (l : History N K) (hk : keep l) (hn : l.Nodup) : u l = m l * V l := by
  suffices rec : ∀ fuel (t : History N K), keep t → t.Nodup → remaining t ≤ fuel →
      u t = m t * V t from rec (remaining l) l hk hn le_rfl
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro t htkeep ht hb
    by_cases hm : m t=0
    · rw [zero t htkeep ht hm, hm, zero_mul]
    have hp := lt_of_le_of_ne (nonneg t htkeep ht) (Ne.symm hm)
    by_cases finished : stop t
    · exact leaf t htkeep ht hp finished
    obtain ⟨hchild,E⟩ := step t htkeep ht hp finished
    have hc : (0:ℝ) < Fintype.card (Child t) := by
      exact_mod_cast Fintype.card_pos_iff.mpr hchild
    rw [E.joint]
    calc
      _ = ∑ q : Child t, m (child t q) * V (child t q) := by
        apply Finset.sum_congr rfl
        intro q _
        exact ih (remaining (child t q)) ((remaining_child_lt ht q).trans_le hb)
          (child t q) (next t htkeep ht hp finished q) (child_nodup ht q) le_rfl
      _ = (m t/(Fintype.card (Child t):ℝ)) * ∑ q : Child t, V (child t q) := by
        simp only [E.mass, Finset.mul_sum]
      _ = m t * V t := by rw [← E.value]; field_simp

/-- Start from any kept reverse history whose tail does not already contain
the watch. At a terminal leaf the watch must be the very latest event, so the
terminal score is only ever requested for a history whose head is the watch.
Additional application-specific reachability properties are carried by keep. -/
theorem factor_at_watch {N K : ℕ} (hN : 0<N) (watch : Key N K) (keep : History N K → Prop)
    (m u V : History N K → ℝ)
    (nonneg : ∀ l, keep l → l.Nodup → 0 ≤ m l)
    (zero : ∀ l, keep l → l.Nodup → m l=0 → u l=0)
    (leaf : ∀ l, keep l → l.Nodup → 0 < m l → l.head? = some watch → u l = m l * V l)
    (step : ∀ l, keep l → l.Nodup → 0 < m l → watch ∉ l → Branch m u V l)
    (next : ∀ l, keep l → l.Nodup → 0 < m l → watch ∉ l → ∀ q : Child l, keep (child l q))
    (l : History N K) (hk : keep l) (hn : l.Nodup) (hstart : watch ∉ l.tail) :
    u l = m l * V l := by
  let safe (t : History N K) := keep t ∧ watch ∉ t.tail
  apply factor_at_terminal safe (fun t => watch ∈ t) m u V
    (fun t h => nonneg t h.1) (fun t h => zero t h.1) _ _ _ l ⟨hk,hstart⟩ hn
  · intro t hs hd hp hm
    apply leaf t hs.1 hd hp
    cases t with
    | nil => simp at hm
    | cons x xs =>
      rcases List.mem_cons.mp hm with h | h
      · simp [h]
      · exact (hs.2 h).elim
  · intro t h hd hp hm
    exact ⟨child_of_missing hN t watch hm,step t h.1 hd hp hm⟩
  · intro t h hd hp hm q
    exact ⟨next t h.1 hd hp hm q,hm⟩

end TasepHistoryTree
end

-- Source module CompletedTransport
section
/-! Identification of tagged-admission marginals and the uniform passage time of
the initially empty open exclusion process. -/
noncomputable section
namespace TasepChronology
open OMA.S_mo_463426 OMA.TASEPClocks TasepWindow TasepEmpty TasepPalm
open MeasureTheory ProbabilityTheory TASEPStationaryPrefix Filter Topology
open scoped ENNReal
noncomputable local instance bundled_CompletedTransport_propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

private theorem bundled_CompletedTransport_holeTest_bounds (j : ℕ) (w : List Bool) : 0 ≤ holeTest j w ∧ holeTest j w ≤ 1 := by
  unfold holeTest
  split <;> norm_num

theorem trace_factor (N k j : ℕ) (hN : 0 < N) (l : List (Key N (k+1)))
    (hne : l ≠ []) (hn : l.Nodup) (hs : watch N k ∉ l.tail) :
    scoreMass j l = mass l * value N (k+1) (holeTest j) l := by
  apply TasepHistoryTree.factor_at_watch hN (watch N k) (fun t => t ≠ []) mass (scoreMass j)
    (value N (k+1) (holeTest j)) _ _ _ _ _ l hne hn hs
  · exact fun _ _ _ => ENNReal.toReal_nonneg
  · intro t _ _ hz
    exact le_antisymm ((score_le_mass j t).trans_eq hz) ENNReal.toReal_nonneg
  · intro t hne _ hm hhead
    cases t with
    | nil => exact False.elim (hne rfl)
    | cons p v =>
      have he : p = watch N k := Option.some.inj hhead
      subst p
      have hf := flux_full_at_watch hN v hm
      simpa [value,hf,actualEntrances] using score_terminal hN j v
  · intro t hne _ hm hnot
    cases t with
    | nil => exact False.elim (hne rfl)
    | cons p v =>
      obtain ⟨ω,he,_⟩ := positive_witness (p::v) hm
      refine ⟨score_split hN j (p::v) ⟨watch N k,hnot⟩,
        mass_choice hN p v hm,?_⟩
      exact history_harmonic hN (holeTest j) (bundled_CompletedTransport_holeTest_bounds j) p v ω he (notyet_at_watch hN p v hm hnot)
  · exact fun _ _ _ _ _ _ => List.cons_ne_nil _ _

theorem first_word (n k : ℕ) :
    fluxWord (n+1) (historyFlux [((0,0) : Key (n+1) (k+1))]) = fresh n := by
  apply List.ext_getElem
  · simp [fluxWord,fresh]
  · intro i hi hj
    cases i with
    | zero => simp [fluxWord,historyFlux,fresh]
    | succ i => simp [fluxWord,historyFlux,fresh]

theorem original_equals_rings (n k j : ℕ) :
    tapeLaw (n+1) (k+1) {ω | blockedPrefix 1 j ω} = ENNReal.ofReal (ringBlocked (n+1) (k+1) j) := by
  let N := n+1
  let K := k+1
  let μ := tapeLaw N K
  let B : Set (Tape N K) := {ω | blockedPrefix 1 j ω}
  let e : Key (n+1) (k+1) := (0,0)
  have htotal : μ (event [e]) = 1 := first_entry_event _ _
  let : IsProbabilityMeasure μ := by
    let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    dsimp [μ,tapeLaw]
    infer_instance
  have hone : event [e] =ᵐ[μ] (Set.univ : Set (Tape N K)) :=
    ae_eq_of_subset_of_measure_ge (Set.subset_univ _) (by rw [htotal,measure_univ]) (measurable_event _).nullMeasurableSet (by finiteness)
  have hi : (event [e] ∩ B : Set (Tape N K)) =ᵐ[μ] B := by
    filter_upwards [hone] with ω hw
    apply propext
    exact ⟨And.right,fun hb => ⟨(Iff.of_eq hw).mpr trivial,hb⟩⟩
  have hm : mass [e] = 1 := by
    change (μ (event [e])).toReal = _
    rw [htotal,ENNReal.toReal_one]
  have hscore : scoreMass j [e] = (μ B).toReal := congrArg ENNReal.toReal (measure_congr hi)
  have h := trace_factor N k j (by dsimp [N]; omega) [e] (by simp) (by simp) (by simp)
  rw [hscore,hm,one_mul] at h
  have hflux : historyFlux [e] 0 = 1 := by simp [historyFlux,e]
  have hword : fluxWord N (historyFlux [e]) = fresh n := first_word n k
  rw [value,hflux,Nat.add_sub_cancel,hword] at h
  have hring : ringBlocked N K j = actualEntrances k (holeTest j) (fresh n) := by
    unfold ringBlocked
    change firstFrom (fun _ v => actualEntrances k (holeTest j) v) (List.replicate (n+1) false) = _
    rw [firstFrom_empty]
  calc
    _ = ENNReal.ofReal (μ B).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = _ := congrArg ENNReal.ofReal (h.trans hring.symm)

theorem original_tape_ring : TapeRingBlockedLaw := by
  intro N j hj hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  apply eventually_atTop.mpr
  refine ⟨1,?_⟩
  intro K hK
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  exact original_equals_rings n k j

theorem provedH3 : TasepBundledReduction.H3 := H3_of_tape_ring original_tape_ring

end TasepChronology
end
end

-- Source module SlowInlet
section
open OMA.S_mo_463426 MeasureTheory

namespace TasepComparison

/-- Along a paired update, the gap to the preceding particle grows when the
input row has smaller horizontal increments and the inlet waiting time grows. -/
private theorem bundled_SlowInlet_vertical_compare (N : ℕ) (p q x y : ℕ → ℝ)
    (hp : ∀ j, p (j + 1) - p j ≤ q (j + 1) - q j)
    (h0 : y 0 ≤ x 0) (hs : ∀ j, x (j + 1) = y (j + 1)) (j : ℕ) :
    nextRow N q y j - q (j + 1) ≤ nextRow N p x j - p (j + 1) := by
  induction j with
  | zero => simp [nextRow, h0]
  | succ j ih =>
    have hdiff : nextRow N q y j - q (j + 2) ≤ nextRow N p x j - p (j + 2) := by
      linarith [hp (j + 1)]
    simp only [nextRow, hs j]
    split_ifs <;> (try simp only [max_def]) <;> (try split_ifs) <;> linarith

/-- The whole output row of horizontal residence times is monotone in the
input row and antitone in the waiting time for injection. -/
theorem next_horizontal (N : ℕ) (p q x y : ℕ → ℝ)
    (hp : ∀ j, p (j + 1) - p j ≤ q (j + 1) - q j)
    (h0 : y 0 ≤ x 0) (hs : ∀ j, x (j + 1) = y (j + 1)) (j : ℕ) :
    nextRow N p x (j + 1) - nextRow N p x j ≤
      nextRow N q y (j + 1) - nextRow N q y j := by
  have hv := bundled_SlowInlet_vertical_compare N p q x y hp h0 hs j
  have hdiff : p (j + 2) - nextRow N p x j ≤ q (j + 2) - nextRow N q y j := by
    linarith [hp (j + 1)]
  simp only [nextRow, hs j]
  split_ifs <;> (try simp only [max_def]) <;> (try split_ifs) <;> linarith

/-- Compare arbitrary deterministic tapes, even with time-dependent clocks.
Only changing inlet waits is needed; all bulk and exit waits stay coupled. -/
theorem departure_horizontal (N : ℕ) (x y : ℕ → ℕ → ℝ)
    (h0 : ∀ k, y k 0 ≤ x k 0) (hs : ∀ k j, x k (j + 1) = y k (j + 1)) (K : ℕ) :
    ∀ j, departure N x K (j + 1) - departure N x K j ≤
      departure N y K (j + 1) - departure N y K j := by
  induction K with
  | zero => simp [departure]
  | succ k ih => exact next_horizontal N _ _ _ _ ih (h0 k) (hs k)

theorem transit_antitone {N K : ℕ} {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (j : ℕ) (ω : Tape N K) : transit α j ω ≤ transit β j ω := by
  have hi (k : ℕ) : waitAt β ω k 0 ≤ waitAt α ω k 0 := by
    simp only [waitAt, ite_true]
    split_ifs <;> first | exact le_rfl | apply div_le_div_of_nonneg_left (le_max_left _ _) hα hαβ
  have hs (k n : ℕ) : waitAt α ω k (n + 1) = waitAt β ω k (n + 1) := by
    simp [waitAt]
  have hh := departure_horizontal N (waitAt α ω) (waitAt β ω) hi hs K
  induction j with
  | zero => simp [transit]
  | succ j ih =>
    unfold transit at ih ⊢
    linarith [hh j]

theorem at_slower_rates (h : linearTransit 1) : ∀ α : ℝ, 0 < α → α ≤ 1 → linearTransit α := by
  obtain ⟨C, hC, htail⟩ := h
  intro α hα hα1
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨J, hJ⟩ := htail ε hε
  refine ⟨J, fun N K j hK hj hN => ?_⟩
  exact (measure_mono fun ω hω => lt_of_lt_of_le hω (transit_antitone hα hα1 j ω)).trans
    (hJ N K j hK hj hN)

end TasepComparison
end

-- Source module LabelShift
section
open OMA.S_mo_463426 MeasureTheory ProbabilityTheory

namespace TasepComparison

private theorem bundled_LabelShift_next_horizontal_same (N : ℕ) (p q x : ℕ → ℝ)
    (h : ∀ j, p (j+1)-p j ≤ q (j+1)-q j) (j : ℕ) :
    nextRow N p x (j+1)-nextRow N p x j ≤ nextRow N q x (j+1)-nextRow N q x j := by
  exact next_horizontal N p q x x h (by rfl) (fun _ => rfl) j

private theorem bundled_LabelShift_departure_row_shift (N : ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w 0 n) (K : ℕ) :
    ∀ j, departure N (fun k => w (k+1)) K (j+1) - departure N (fun k => w (k+1)) K j ≤
      departure N w (K+1) (j+1) - departure N w (K+1) j := by
  induction K with
  | zero =>
    intro j
    simp only [departure, nextRow, sub_self]
    split_ifs <;> first | linarith [le_max_left (nextRow N (fun _ => 0) (w 0) j) 0, hw (j+1)] | linarith [hw (j+1)]
  | succ k ih => exact bundled_LabelShift_next_horizontal_same N _ _ _ ih

abbrev suffixIndex {N K : ℕ} (i : Fin K × Fin (N+1)) : Fin (K+1) × Fin (N+1) :=
  (i.1.succ, i.2)

abbrev dropRow {N K : ℕ} (ω : Tape N (K+1)) : Tape N K := fun i => ω (suffixIndex i)

private theorem bundled_LabelShift_suffix_preserves (N K : ℕ) :
    MeasurePreserving (@dropRow N K) (tapeLaw N (K+1)) (tapeLaw N K) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hi : Function.Injective (@suffixIndex N K) := by
    rintro ⟨a,b⟩ ⟨c,e⟩ h
    have h1 : a.succ = c.succ := congrArg Prod.fst h
    have h2 : b = e := congrArg Prod.snd h
    simp_all
  have ind : iIndepFun (fun (i : Fin (K+1) × Fin (N+1)) (ω : Tape N (K+1)) => ω i)
      (tapeLaw N (K+1)) :=
    iIndepFun_pi (μ := fun _ => expMeasure 1) (X := fun _ x => x) (fun _ => aemeasurable_id)
  have hs := ind.precomp hi
  refine ⟨by fun_prop, ?_⟩
  calc
    _ = Measure.pi (fun i : Fin K × Fin (N+1) => (tapeLaw N (K+1)).map (Function.eval (suffixIndex i))) :=
      iIndepFun.map_fun_eq_pi_map (fun i => (measurable_pi_apply (suffixIndex i)).aemeasurable) hs
    _ = _ := by
      unfold tapeLaw
      congr 1
      funext i
      exact (measurePreserving_eval (fun _ => expMeasure 1) (suffixIndex i)).map_eq

private theorem bundled_LabelShift_wait_shift {N K : ℕ} (α : ℝ) (ω : Tape N (K+1)) (k j : ℕ) :
    waitAt α (dropRow ω) k j = waitAt α ω (k+1) j := by
  by_cases hk : k < K <;> by_cases hj : j < N+1 <;> simp [waitAt, hk, hj, dropRow, suffixIndex]

private theorem bundled_LabelShift_measurable_transit (α : ℝ) (N K j : ℕ) : Measurable (@transit N K α j) := by
  have hw (k i : ℕ) : Measurable (fun ω : Tape N K => waitAt α ω k i) := by
    unfold waitAt
    split_ifs <;> fun_prop
  have hd (k : ℕ) : ∀ m, Measurable (fun ω : Tape N K => departure N (waitAt α ω) k m) := by
    induction k with
    | zero => intro m; exact measurable_const
    | succ k ih =>
      intro m
      change Measurable (fun ω : Tape N K => nextRow N (departure N (waitAt α ω) k) (waitAt α ω k) m)
      induction m with
      | zero => exact (ih 1).add (hw k 0)
      | succ t ht =>
        simp only [nextRow]
        split_ifs <;> first | exact (ht.max (ih (t+2))).add (hw k (t+1)) | exact ht.add (hw k (t+1))
  exact (hd K j).sub (hd K 0)

/-- The post-admission sojourn is stochastically nondecreasing in the label of
an admitted particle when the chain starts empty. -/
theorem tag_succ (N K j : ℕ) (x : ℝ) :
    tapeLaw N K {ω | x < transit 1 j ω} ≤ tapeLaw N (K+1) {ω | x < transit 1 j ω} := by
  have pp (ω : Tape N (K+1)) : transit 1 j (dropRow ω) ≤ transit 1 j ω := by
    have hw (k : ℕ) : 0 ≤ waitAt 1 ω 0 k := by
      simp only [waitAt]
      split_ifs <;> positivity
    have hh := bundled_LabelShift_departure_row_shift N (waitAt 1 ω) hw K
    have hshift : waitAt 1 (dropRow ω) = (fun k => waitAt 1 ω (k+1)) := by
      funext k i
      exact bundled_LabelShift_wait_shift _ _ _ _
    unfold transit
    rw [hshift]
    induction j with
    | zero => simp
    | succ j ih => linarith [hh j]
  have hmeas : MeasurableSet {ω : Tape N K | x < transit 1 j ω} :=
    measurableSet_lt measurable_const (bundled_LabelShift_measurable_transit 1 N K j)
  rw [← (bundled_LabelShift_suffix_preserves N K).measure_preimage hmeas.nullMeasurableSet]
  exact measure_mono fun ω hω => lt_of_lt_of_le hω (pp ω)

end TasepComparison
end

-- Source module QuantitativeRoot
section
/-! An explicit uniform tail for the original open-boundary TASEP, conditional only
on the marginal identification of the true blocked prefix with its ring-chain model. -/

namespace OMA.TASEPClocks

open OMA.S_mo_463426 MeasureTheory Filter Topology TasepPalm TASEPStationaryPrefix

/-- The estimates hold for every positive integer distance up to the outlet, every real
admission rate in (0,1], and every admitted label. The speed threshold is fixed at 80. -/
theorem quantitative_tail (hbridge : TapeRingBlockedLaw) (N K j : ℕ)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K) (hj : 0 < j) (hjN : j ≤ N) :
    tapeLaw N K {ω | 80*(j:ℝ) < transit α j ω} ≤
      ENNReal.ofReal (((10*j:ℕ)+1 : ℝ) * (2/3:ℝ)^j + (1/2:ℝ)^j) := by
  have hrare0 : 0 ≤ ((10*j:ℕ)+1 : ℝ) * (2/3:ℝ)^j := by positivity
  have herr0 : 0 ≤ (1/2:ℝ)^j := by positivity
  by_cases hnear : min N K ≤ 18*j
  · exact (TasepEmpty.empty_eighty N K j α hα hK hj hjN hnear).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hlong : 18*j < N := by omega
  let t := N-(10*j+1)
  have ht : 3 ≤ t := by dsimp [t]; omega
  have hlen : 10*j+t+1 = N := by dsimp [t]; omega
  let tail (k : ℕ) := tapeLaw N k {ω | 80*(j:ℝ) < transit 1 j ω}
  have mono : Monotone tail :=
    monotone_nat_of_le_succ fun k => TasepComparison.tag_succ N k j (80*(j:ℝ))
  have hrate : tapeLaw N K {ω | 80*(j:ℝ) < transit α j ω} ≤ tail K :=
    measure_mono fun ω h => lt_of_lt_of_le h (TasepComparison.transit_antitone hα hα1 j ω)
  have hlim := ringBlocked_limit j t
  rw [hlen] at hlim
  have hsum : Tendsto
      (fun k : ℕ => ENNReal.ofReal (ringBlocked N (k+1) j) + ENNReal.ofReal ((1/2:ℝ)^j))
      atTop (𝓝 (ENNReal.ofReal (fewHoles (10*j) t j) + ENNReal.ofReal ((1/2:ℝ)^j))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).add tendsto_const_nhds
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hbridge N j hj hlong)
  have hevent : ∀ᶠ k : ℕ in atTop, tail K ≤
      ENNReal.ofReal (ringBlocked N (k+1) j) + ENNReal.ofReal ((1/2:ℝ)^j) := by
    filter_upwards [eventually_ge_atTop (max K L₀)] with k hk
    have hu := TasepEmpty.original_tail_union N (k+1) j 1 (by norm_num) (by omega) hj hjN
    rw [hL₀ (k+1) (by omega)] at hu
    exact (mono (show K ≤ k+1 by omega)).trans hu
  refine hrate.trans ((ge_of_tendsto hsum hevent).trans ?_)
  rw [ENNReal.ofReal_add hrare0 herr0]
  exact add_le_add (ENNReal.ofReal_le_ofReal (fewHoles_exponential j t ht)) le_rfl


end OMA.TASEPClocks
end

-- Source module UniformTransit
section
/-! The original all-rate, all-label statement for the open TASEP. -/
namespace TasepChronology
open OMA.S_mo_463426 TasepComparison

theorem uniform_open_tasep : ∀ α : ℝ, 0 < α → α ≤ 1 → linearTransit α :=
  TasepBundledReduction.assemble
    (fun _ _ j _ _ hα hαβ ω => transit_antitone hα hαβ j ω) tag_succ provedH3

theorem quantified_open_tasep (N K j : ℕ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hj : 0 < j) (hjN : j ≤ N) :
    tapeLaw N K {ω | 80*(j:ℝ) < transit α j ω} ≤
      ENNReal.ofReal (((10*j:ℕ)+1:ℝ)*(2/3:ℝ)^j + (1/2:ℝ)^j) :=
  OMA.TASEPClocks.quantitative_tail original_tape_ring N K j α hα hα1 hK hj hjN

end TasepChronology
end

theorem OMA.solution : type_of% @OMA.S_mo_463426.main := TasepChronology.uniform_open_tasep
