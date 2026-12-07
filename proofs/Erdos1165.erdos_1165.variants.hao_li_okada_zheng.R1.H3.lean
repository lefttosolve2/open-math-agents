import OMAReductions.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1
import Mathlib

/-
Erdős 1165, Hao–Li–Okada–Zheng variant, reduction R1, hypothesis H3.
Credit: @apullin.
The planar three-favourite argument follows Hao, Li, Okada and Zheng,
arXiv:2409.00995v2, Section 4.1. Finite-walk, heat-kernel and stopping-clock
lemmas are adapted from the public plby/lean-proofs development by Codex and
GPT-5.6 Sol, commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e:
https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1165

Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0:
https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS, WITHOUT
WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.

This adaptation substitutes a finite-block estimate for the sharp
maximal-local-time deviation estimate used in the published proof.
-/


-- Adapted from Basic.lean in the cited public development.
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace H3Walk

/-! ## The canonical planar simple random walk -/

/-- The four equiprobable directions of planar simple random walk. -/
abbrev Direction := Fin 4

/-- Lattice points are represented by pairs of integers. -/
abbrev Point := ℤ × ℤ

/-- A sequence of independent directions. -/
abbrev StepPath := ℕ → Direction

/-- A path in the integer lattice. -/
abbrev WalkPath := ℕ → Point

/-- The lattice displacement belonging to one direction. -/
def directionVector : Direction → Point
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (0, -1)

lemma measurable_directionVector : Measurable directionVector := measurable_of_countable _

lemma directionVector_injective : Function.Injective directionVector := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [directionVector]

/-- The uniform law on the four directions. -/
noncomputable def fairStep : Measure Direction :=
  ProbabilityTheory.uniformOn Set.univ

noncomputable instance : IsProbabilityMeasure fairStep := by
  unfold fairStep
  infer_instance

@[simp] lemma fairStep_singleton (d : Direction) : fairStep {d} = 1 / 4 := by
  rw [fairStep, uniformOn_univ]
  norm_num

/-- The IID product law of all increments. -/
noncomputable def fairSteps : Measure StepPath :=
  Measure.infinitePi fun _ : ℕ ↦ fairStep

noncomputable instance : IsProbabilityMeasure fairSteps := by
  unfold fairSteps
  infer_instance

lemma fairSteps_eval (n : ℕ) : fairSteps.map (fun ω ↦ ω n) = fairStep := by
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairStep) n

lemma fairSteps_independent : iIndepFun (fun n (ω : StepPath) ↦ ω n) fairSteps := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairStep) fun _ ↦ measurable_id

/-- The trajectory determined by an increment sequence.  Time `0` is the origin
and the position at time `n` is the sum of the first `n` increments. -/
def trajectory (ω : StepPath) (n : ℕ) : Point :=
  ∑ j ∈ Finset.range n, directionVector (ω j)

@[simp] lemma trajectory_zero (ω : StepPath) : trajectory ω 0 = (0, 0) := by
  rfl

lemma trajectory_succ (ω : StepPath) (n : ℕ) :
    trajectory ω (n + 1) = trajectory ω n + directionVector (ω n) := by
  simp [trajectory, Finset.sum_range_succ]

lemma trajectory_increment (ω : StepPath) (n : ℕ) :
    trajectory ω (n + 1) - trajectory ω n = directionVector (ω n) := by
  rw [trajectory_succ]
  abel

lemma measurable_trajectory : Measurable trajectory := by
  apply measurable_pi_lambda
  intro n
  unfold trajectory
  fun_prop

/-- The law of planar simple symmetric random walk, as a measure on lattice-valued paths. -/
noncomputable def simpleRandomWalk : Measure WalkPath :=
  fairSteps.map trajectory

noncomputable instance : IsProbabilityMeasure simpleRandomWalk := by
  unfold simpleRandomWalk
  exact Measure.isProbabilityMeasure_map measurable_trajectory.aemeasurable

lemma simpleRandomWalk_starts_at_origin :
    ∀ᵐ s ∂simpleRandomWalk, s 0 = (0, 0) := by
  rw [simpleRandomWalk, ae_map_iff measurable_trajectory.aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
  exact Filter.Eventually.of_forall trajectory_zero

lemma simpleRandomWalk_increment_map (n : ℕ) :
    simpleRandomWalk.map (fun s : WalkPath ↦ s (n + 1) - s n) =
      fairStep.map directionVector := by
  calc
    simpleRandomWalk.map (fun s : WalkPath ↦ s (n + 1) - s n) =
        fairSteps.map ((fun s : WalkPath ↦ s (n + 1) - s n) ∘ trajectory) := by
      rw [simpleRandomWalk, Measure.map_map (by fun_prop) measurable_trajectory]
    _ = fairSteps.map (directionVector ∘ fun ω : StepPath ↦ ω n) := by
      congr 1
      funext ω
      exact trajectory_increment ω n
    _ = (fairSteps.map (fun ω : StepPath ↦ ω n)).map directionVector := by
      rw [Measure.map_map measurable_directionVector (by fun_prop)]
    _ = fairStep.map directionVector := by rw [fairSteps_eval]

lemma simpleRandomWalk_each_increment (n : ℕ) (d : Direction) :
    simpleRandomWalk {s | s (n + 1) - s n = directionVector d} = 1 / 4 := by
  have hinc : Measurable (fun s : WalkPath ↦ s (n + 1) - s n) := by fun_prop
  have hsingle : MeasurableSet ({directionVector d} : Set Point) := measurableSet_singleton _
  change simpleRandomWalk ((fun s : WalkPath ↦ s (n + 1) - s n) ⁻¹'
    {directionVector d}) = 1 / 4
  rw [← Measure.map_apply_of_aemeasurable hinc.aemeasurable hsingle,
    simpleRandomWalk_increment_map]
  rw [Measure.map_apply_of_aemeasurable measurable_directionVector.aemeasurable hsingle]
  have hpre : directionVector ⁻¹' {directionVector d} = {d} := by
    ext e
    simp [directionVector_injective.eq_iff]
  rw [hpre, fairStep_singleton]

/-! ## Local time and favorite sites -/

/-- The finite path prefix through time `n`, including both times `0` and `n`. -/
def pathPrefix (s : WalkPath) (n : ℕ) : Fin (n + 1) → Point :=
  fun j ↦ s j

/-- The local time of `x` in a finite prefix. -/
def localTimePrefix {n : ℕ} (u : Fin (n + 1) → Point) (x : Point) : ℕ :=
  (Finset.univ.filter fun j ↦ u j = x).card

/-- The finite set of sites visited by a prefix. -/
def visitedPrefix {n : ℕ} (u : Fin (n + 1) → Point) : Finset Point :=
  Finset.univ.image u

/-- The maximal local time in a finite prefix. -/
def maxLocalTimePrefix {n : ℕ} (u : Fin (n + 1) → Point) : ℕ :=
  (visitedPrefix u).sup (localTimePrefix u)

/-- The favorite sites of a finite prefix. -/
def favoritePrefix {n : ℕ} (u : Fin (n + 1) → Point) : Finset Point :=
  (visitedPrefix u).filter fun x ↦ localTimePrefix u x = maxLocalTimePrefix u

/-- The local time of a path at a site, counting times `0, ..., n`. -/
def localTime (s : WalkPath) (n : ℕ) (x : Point) : ℕ :=
  localTimePrefix (pathPrefix s n) x

/-- The finite range of a path through time `n`. -/
def visitedSites (s : WalkPath) (n : ℕ) : Finset Point :=
  visitedPrefix (pathPrefix s n)

/-- The maximal local time of a path through time `n`. -/
def maxLocalTime (s : WalkPath) (n : ℕ) : ℕ :=
  maxLocalTimePrefix (pathPrefix s n)

/-- The set of favorite sites at time `n`. -/
def favoriteSites (s : WalkPath) (n : ℕ) : Finset Point :=
  favoritePrefix (pathPrefix s n)

/-- The number of favorite sites at time `n`. -/
def favoriteCount (s : WalkPath) (n : ℕ) : ℕ :=
  (favoriteSites s n).card

lemma mem_visitedPrefix_iff {n : ℕ} {u : Fin (n + 1) → Point} {x : Point} :
    x ∈ visitedPrefix u ↔ ∃ j, u j = x := by
  simp [visitedPrefix]

lemma visitedPrefix_nonempty {n : ℕ} (u : Fin (n + 1) → Point) :
    (visitedPrefix u).Nonempty := by
  exact ⟨u 0, by simp [visitedPrefix]⟩

lemma localTimePrefix_pos_of_mem_visited {n : ℕ} {u : Fin (n + 1) → Point} {x : Point}
    (hx : x ∈ visitedPrefix u) : 0 < localTimePrefix u x := by
  rw [mem_visitedPrefix_iff] at hx
  obtain ⟨j, rfl⟩ := hx
  rw [localTimePrefix, Finset.card_pos]
  exact ⟨j, by simp⟩

lemma localTimePrefix_eq_zero_of_notMem_visited {n : ℕ}
    {u : Fin (n + 1) → Point} {x : Point} (hx : x ∉ visitedPrefix u) :
    localTimePrefix u x = 0 := by
  apply Finset.card_eq_zero.mpr
  rw [Finset.filter_eq_empty_iff]
  intro j _ hj
  apply hx
  exact mem_visitedPrefix_iff.mpr ⟨j, hj⟩

lemma localTimePrefix_le_maxLocalTimePrefix {n : ℕ}
    (u : Fin (n + 1) → Point) {x : Point} (hx : x ∈ visitedPrefix u) :
    localTimePrefix u x ≤ maxLocalTimePrefix u := by
  exact Finset.le_sup (f := localTimePrefix u) hx

lemma exists_mem_favoritePrefix {n : ℕ} (u : Fin (n + 1) → Point) :
    ∃ x, x ∈ favoritePrefix u := by
  obtain ⟨x, hx, hmax⟩ :=
    Finset.exists_mem_eq_sup (visitedPrefix u) (visitedPrefix_nonempty u) (localTimePrefix u)
  refine ⟨x, ?_⟩
  rw [favoritePrefix, Finset.mem_filter]
  exact ⟨hx, hmax.symm⟩

lemma favoritePrefix_nonempty {n : ℕ} (u : Fin (n + 1) → Point) :
    (favoritePrefix u).Nonempty := by
  obtain ⟨x, hx⟩ := exists_mem_favoritePrefix u
  exact ⟨x, hx⟩

/-- The finite-prefix definition is exactly the global argmax definition from the problem. -/
theorem mem_favoriteSites_iff_forall (s : WalkPath) (n : ℕ) (x : Point) :
    x ∈ favoriteSites s n ↔ ∀ y : Point, localTime s n y ≤ localTime s n x := by
  constructor
  · intro hx y
    rw [favoriteSites, favoritePrefix] at hx
    obtain ⟨hxVisited, hxMax⟩ := Finset.mem_filter.mp hx
    by_cases hy : y ∈ visitedSites s n
    · change y ∈ visitedPrefix (pathPrefix s n) at hy
      change localTimePrefix (pathPrefix s n) y ≤ localTimePrefix (pathPrefix s n) x
      rw [hxMax]
      exact localTimePrefix_le_maxLocalTimePrefix (pathPrefix s n) hy
    · rw [localTime, localTimePrefix_eq_zero_of_notMem_visited hy]
      exact Nat.zero_le _
  · intro h
    have hxVisited : x ∈ visitedSites s n := by
      by_contra hx
      have hx0 : localTime s n x = 0 := localTimePrefix_eq_zero_of_notMem_visited hx
      obtain ⟨y, hy⟩ := visitedPrefix_nonempty (pathPrefix s n)
      have hypos : 0 < localTime s n y := localTimePrefix_pos_of_mem_visited hy
      exact (Nat.not_lt_of_ge (h y)) (by simpa [hx0] using hypos)
    rw [favoriteSites, favoritePrefix, Finset.mem_filter]
    refine ⟨hxVisited, ?_⟩
    apply Nat.le_antisymm
    · exact localTimePrefix_le_maxLocalTimePrefix (pathPrefix s n) hxVisited
    · apply Finset.sup_le
      intro y hy
      exact h y

lemma favoriteSites_nonempty (s : WalkPath) (n : ℕ) :
    (favoriteSites s n).Nonempty := favoritePrefix_nonempty (pathPrefix s n)

lemma favoriteCount_pos (s : WalkPath) (n : ℕ) : 0 < favoriteCount s n := by
  exact Finset.card_pos.mpr (favoriteSites_nonempty s n)

/-! ## Measurability and the infinitely-often event -/

lemma measurable_pathPrefix (n : ℕ) : Measurable fun s : WalkPath ↦ pathPrefix s n := by
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i : ℕ)

lemma measurable_favoriteCount (n : ℕ) : Measurable fun s : WalkPath ↦ favoriteCount s n := by
  exact (measurable_of_countable
    (fun u : Fin (n + 1) → Point ↦ (favoritePrefix u).card)).comp (measurable_pathPrefix n)

/-- The event that exactly `r` favorite sites occur infinitely often. -/
def favoriteEvent (r : ℕ) : Set WalkPath :=
  {s | ∃ᶠ n in atTop, favoriteCount s n = r}

theorem mem_favoriteEvent_iff (s : WalkPath) (r : ℕ) :
    s ∈ favoriteEvent r ↔ ∃ᶠ n in atTop, favoriteCount s n = r := Iff.rfl

theorem mem_favoriteEvent_iff_infinite (s : WalkPath) (r : ℕ) :
    s ∈ favoriteEvent r ↔ Set.Infinite {n | favoriteCount s n = r} := by
  exact Nat.frequently_atTop_iff_infinite

lemma measurableSet_favoriteEvent (r : ℕ) : MeasurableSet (favoriteEvent r) := by
  rw [favoriteEvent, show {s : WalkPath | ∃ᶠ n in atTop, favoriteCount s n = r} =
      limsup (fun n ↦ {s | favoriteCount s n = r}) atTop by
        ext s
        change (∃ᶠ n in atTop, favoriteCount s n = r) ↔
          s ∈ limsup (fun n ↦ {s | favoriteCount s n = r}) atTop
        simp only [mem_limsup_iff_frequently_mem, mem_ofPred_eq]]
  exact MeasurableSet.measurableSet_limsup fun n ↦
    measurableSet_eq_fun (measurable_favoriteCount n) measurable_const

/-! ## The elementary pathwise content of the HLOZ limsup theorem -/

/-- The almost-sure conclusion of the planar theorem in a form tailored to
natural-valued favorite counts. -/
def HLOZConclusion (s : WalkPath) : Prop :=
  (∃ᶠ n in atTop, 3 ≤ favoriteCount s n) ∧
    ∀ᶠ n in atTop, favoriteCount s n ≤ 3

lemma hlozConclusion_three_frequently {s : WalkPath} (hs : HLOZConclusion s) :
    ∃ᶠ n in atTop, favoriteCount s n = 3 := by
  exact (hs.1.and_eventually hs.2).mono fun _ h ↦ Nat.le_antisymm h.2 h.1

lemma hlozConclusion_not_frequently_of_four_le {s : WalkPath} (hs : HLOZConclusion s)
    {r : ℕ} (hr : 4 ≤ r) : ¬∃ᶠ n in atTop, favoriteCount s n = r := by
  intro hfreq
  obtain ⟨n, hn, hle⟩ := hfreq.and_eventually hs.2 |>.exists
  omega

end H3Walk

end


-- Adapted from Clock.lean in the cited public development.
section
open Filter Set

namespace H3Walk

/-! ## Threshold sets and their one-step evolution -/

/-- Sites whose local time through `n` is at least `m`. -/
def thresholdSites (s : WalkPath) (n m : ℕ) : Finset Point :=
  (visitedSites s n).filter fun x ↦ m ≤ localTime s n x

/-- Number of sites whose local time through `n` is at least `m`. -/
def thresholdCount (s : WalkPath) (n m : ℕ) : ℕ :=
  (thresholdSites s n m).card

@[simp] theorem mem_thresholdSites (s : WalkPath) (n m : ℕ) (x : Point) :
    x ∈ thresholdSites s n m ↔ x ∈ visitedSites s n ∧ m ≤ localTime s n x := by
  simp [thresholdSites]

theorem mem_visitedSites_iff_localTime_pos (s : WalkPath) (n : ℕ) (x : Point) :
    x ∈ visitedSites s n ↔ 0 < localTime s n x := by
  constructor
  · exact localTimePrefix_pos_of_mem_visited
  · intro hx
    by_contra hnot
    have hzero : localTime s n x = 0 :=
      localTimePrefix_eq_zero_of_notMem_visited hnot
    rw [hzero] at hx
    omega

theorem mem_thresholdSites_iff (s : WalkPath) (n m : ℕ) (x : Point) (hm : 0 < m) :
    x ∈ thresholdSites s n m ↔ m ≤ localTime s n x := by
  rw [mem_thresholdSites]
  constructor
  · exact And.right
  · intro hx
    refine ⟨?_, hx⟩
    rw [mem_visitedSites_iff_localTime_pos]
    omega

theorem localTime_succ (s : WalkPath) (n : ℕ) (x : Point) :
    localTime s (n + 1) x = localTime s n x + if s (n + 1) = x then 1 else 0 := by
  unfold localTime localTimePrefix pathPrefix
  nth_rewrite 1 [Fin.univ_castSuccEmb]
  have hfilter :
      ((Finset.univ.map Fin.castSuccEmb).filter
          (fun j : Fin (n + 2) ↦ s (j : ℕ) = x)).card =
        (Finset.univ.filter (fun j : Fin (n + 1) ↦ s (j : ℕ) = x)).card := by
    rw [Finset.filter_map, Finset.card_map]
    rfl
  by_cases h : s (n + 1) = x
  · have hlast : s ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = x := by
      change s (n + 1) = x
      exact h
    rw [Finset.filter_cons]
    simp only [if_pos hlast, Finset.card_cons, hfilter, if_pos h]
  · have hlast : ¬s ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = x := by
      change ¬s (n + 1) = x
      exact h
    rw [Finset.filter_cons]
    simp only [if_neg hlast, hfilter, if_neg h, Nat.add_zero]

theorem localTime_mono_time (s : WalkPath) (x : Point) :
    Monotone fun n ↦ localTime s n x := by
  apply monotone_nat_of_le_succ
  intro n
  rw [localTime_succ]
  omega

theorem thresholdSites_mono_time (s : WalkPath) (m : ℕ) :
    Monotone fun n ↦ thresholdSites s n m := by
  intro a b hab x hx
  by_cases hm : m = 0
  · subst m
    simp only [mem_thresholdSites] at hx ⊢
    refine ⟨?_, Nat.zero_le _⟩
    rw [mem_visitedSites_iff_localTime_pos] at hx ⊢
    exact lt_of_lt_of_le hx.1 (localTime_mono_time s x hab)
  · rw [mem_thresholdSites_iff s a m x (Nat.pos_of_ne_zero hm)] at hx
    rw [mem_thresholdSites_iff s b m x (Nat.pos_of_ne_zero hm)]
    exact hx.trans (localTime_mono_time s x hab)

theorem thresholdCount_mono_time (s : WalkPath) (m : ℕ) :
    Monotone fun n ↦ thresholdCount s n m := by
  intro a b hab
  exact Finset.card_le_card (thresholdSites_mono_time s m hab)

theorem thresholdSites_antitone_level (s : WalkPath) (n : ℕ) :
    Antitone fun m ↦ thresholdSites s n m := by
  intro m q hmq x hx
  rw [mem_thresholdSites] at hx ⊢
  exact ⟨hx.1, hmq.trans hx.2⟩

theorem thresholdCount_antitone_level (s : WalkPath) (n : ℕ) :
    Antitone fun m ↦ thresholdCount s n m := by
  intro m q hmq
  exact Finset.card_le_card (thresholdSites_antitone_level s n hmq)

theorem thresholdSites_succ_subset_insert (s : WalkPath) (n m : ℕ) :
    thresholdSites s (n + 1) m ⊆ insert (s (n + 1)) (thresholdSites s n m) := by
  intro x hx
  by_cases hnew : x = s (n + 1)
  · simp [hnew]
  · simp only [Finset.mem_insert, hnew, false_or]
    have hlocal : localTime s (n + 1) x = localTime s n x := by
      rw [localTime_succ]
      simp [Ne.symm hnew]
    by_cases hm : m = 0
    · subst m
      rw [mem_thresholdSites] at hx ⊢
      refine ⟨?_, Nat.zero_le _⟩
      rw [mem_visitedSites_iff_localTime_pos] at hx ⊢
      simpa [hlocal] using hx.1
    · rw [mem_thresholdSites_iff s (n + 1) m x (Nat.pos_of_ne_zero hm)] at hx
      rw [mem_thresholdSites_iff s n m x (Nat.pos_of_ne_zero hm)]
      simpa [hlocal] using hx

theorem thresholdCount_succ_le (s : WalkPath) (n m : ℕ) :
    thresholdCount s (n + 1) m ≤ thresholdCount s n m + 1 := by
  calc
    thresholdCount s (n + 1) m ≤ (insert (s (n + 1)) (thresholdSites s n m)).card :=
      Finset.card_le_card (thresholdSites_succ_subset_insert s n m)
    _ ≤ thresholdCount s n m + 1 := by
      rw [thresholdCount]
      exact Finset.card_insert_le _ _

theorem thresholdCount_succ_bounds (s : WalkPath) (n m : ℕ) :
    thresholdCount s n m ≤ thresholdCount s (n + 1) m ∧
      thresholdCount s (n + 1) m ≤ thresholdCount s n m + 1 := by
  exact ⟨thresholdCount_mono_time s m (Nat.le_succ n), thresholdCount_succ_le s n m⟩

theorem localTime_le_maxLocalTime (s : WalkPath) (n : ℕ) {x : Point}
    (hx : x ∈ visitedSites s n) : localTime s n x ≤ maxLocalTime s n := by
  exact localTimePrefix_le_maxLocalTimePrefix (pathPrefix s n) hx

theorem localTime_le_time_add_one (s : WalkPath) (n : ℕ) (x : Point) :
    localTime s n x ≤ n + 1 := by
  unfold localTime localTimePrefix
  calc
    (Finset.univ.filter fun j : Fin (n + 1) ↦ pathPrefix s n j = x).card ≤
        (Finset.univ : Finset (Fin (n + 1))).card :=
      Finset.card_le_card
        (Finset.filter_subset (fun j : Fin (n + 1) ↦ pathPrefix s n j = x) Finset.univ)
    _ = n + 1 := by simp

theorem maxLocalTime_le_time_add_one (s : WalkPath) (n : ℕ) :
    maxLocalTime s n ≤ n + 1 := by
  unfold maxLocalTime maxLocalTimePrefix
  apply Finset.sup_le
  intro x _
  exact localTime_le_time_add_one s n x

theorem maxLocalTime_pos (s : WalkPath) (n : ℕ) : 0 < maxLocalTime s n := by
  obtain ⟨x, hx⟩ := favoriteSites_nonempty s n
  have hxVisited : x ∈ visitedSites s n := by
    rw [favoriteSites, favoritePrefix, Finset.mem_filter] at hx
    exact hx.1
  exact (localTimePrefix_pos_of_mem_visited hxVisited).trans_le
    (localTime_le_maxLocalTime s n hxVisited)

theorem thresholdSites_at_max_eq_favoriteSites (s : WalkPath) (n : ℕ) :
    thresholdSites s n (maxLocalTime s n) = favoriteSites s n := by
  ext x
  simp only [mem_thresholdSites, favoriteSites, favoritePrefix, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, Nat.le_antisymm (localTime_le_maxLocalTime s n hx) hmax⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, heq.ge⟩

theorem thresholdCount_at_max_eq_favoriteCount (s : WalkPath) (n : ℕ) :
    thresholdCount s n (maxLocalTime s n) = favoriteCount s n := by
  rw [thresholdCount, favoriteCount, thresholdSites_at_max_eq_favoriteSites]

theorem thresholdCount_eq_zero_iff_forall_lt (s : WalkPath) (n q : ℕ) (hq : 0 < q) :
    thresholdCount s n q = 0 ↔ ∀ x : Point, localTime s n x < q := by
  rw [thresholdCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_thresholdSites_iff s n q _ hq, not_le]

theorem thresholdCount_succ_level_eq_zero_iff (s : WalkPath) (n m : ℕ) :
    thresholdCount s n (m + 1) = 0 ↔ maxLocalTime s n ≤ m := by
  rw [thresholdCount_eq_zero_iff_forall_lt s n (m + 1) (Nat.zero_lt_succ m)]
  constructor
  · intro h
    unfold maxLocalTime maxLocalTimePrefix
    apply Finset.sup_le
    intro x _
    exact Nat.lt_succ_iff.mp (h x)
  · intro h x
    by_cases hx : x ∈ visitedSites s n
    · exact Nat.lt_succ_iff.mpr ((localTime_le_maxLocalTime s n hx).trans h)
    · have hzero : localTime s n x = 0 :=
        localTimePrefix_eq_zero_of_notMem_visited hx
      rw [hzero]
      exact Nat.zero_lt_succ m

/-! ## Level events -/

/-- `M_m^k`: at some time the maximal local time is `m` and there are exactly
`k` favorite sites. -/
def levelFavorite (s : WalkPath) (m k : ℕ) : Prop :=
  ∃ n, maxLocalTime s n = m ∧ favoriteCount s n = k

/-- At some time of maximal-local-time height `m`, there are at least `k`
favorite sites. -/
def levelFavoriteAtLeast (s : WalkPath) (m k : ℕ) : Prop :=
  ∃ n, maxLocalTime s n = m ∧ k ≤ favoriteCount s n

/-- The path-space event corresponding to `M_m^k`. -/
def levelFavoriteSet (m k : ℕ) : Set WalkPath :=
  {s | levelFavorite s m k}

theorem levelFavorite_iff_thresholdCounts (s : WalkPath) (m k : ℕ) (hk : 0 < k) :
    levelFavorite s m k ↔
      ∃ n, thresholdCount s n m = k ∧ thresholdCount s n (m + 1) = 0 := by
  constructor
  · rintro ⟨n, hmax, hcount⟩
    refine ⟨n, ?_, ?_⟩
    · rw [← hmax, thresholdCount_at_max_eq_favoriteCount, hcount]
    · rw [thresholdCount_succ_level_eq_zero_iff, ← hmax]
  · rintro ⟨n, hcount, hnext⟩
    have hmax_le : maxLocalTime s n ≤ m :=
      (thresholdCount_succ_level_eq_zero_iff s n m).mp hnext
    have hnonempty : (thresholdSites s n m).Nonempty := by
      rw [← Finset.card_pos, ← thresholdCount, hcount]
      exact hk
    obtain ⟨x, hx⟩ := hnonempty
    have hm_le : m ≤ maxLocalTime s n :=
      (mem_thresholdSites s n m x).mp hx |>.2 |>.trans
        (localTime_le_maxLocalTime s n ((mem_thresholdSites s n m x).mp hx).1)
    have hmax : maxLocalTime s n = m := Nat.le_antisymm hmax_le hm_le
    refine ⟨n, hmax, ?_⟩
    rw [← thresholdCount_at_max_eq_favoriteCount, hmax, hcount]

theorem levelFavorite_iff_levelFavoriteAtLeast_of_count_le (s : WalkPath) (m k : ℕ)
    (hupper : ∀ n, maxLocalTime s n = m → favoriteCount s n ≤ k) :
    levelFavorite s m k ↔ levelFavoriteAtLeast s m k := by
  constructor
  · rintro ⟨n, hm, hk⟩
    exact ⟨n, hm, hk.ge⟩
  · rintro ⟨n, hm, hk⟩
    exact ⟨n, hm, Nat.le_antisymm (hupper n hm) hk⟩

theorem levelFavoriteAtLeast_iff_thresholdCounts (s : WalkPath) (m k : ℕ) (hk : 0 < k) :
    levelFavoriteAtLeast s m k ↔
      ∃ n, k ≤ thresholdCount s n m ∧ thresholdCount s n (m + 1) = 0 := by
  constructor
  · rintro ⟨n, hmax, hcount⟩
    refine ⟨n, ?_, ?_⟩
    · rwa [← hmax, thresholdCount_at_max_eq_favoriteCount]
    · rw [thresholdCount_succ_level_eq_zero_iff, ← hmax]
  · rintro ⟨n, hcount, hnext⟩
    have hmax_le : maxLocalTime s n ≤ m :=
      (thresholdCount_succ_level_eq_zero_iff s n m).mp hnext
    have hnonempty : (thresholdSites s n m).Nonempty := by
      rw [← Finset.card_pos, ← thresholdCount]
      exact hk.trans_le hcount
    obtain ⟨x, hx⟩ := hnonempty
    have hm_le : m ≤ maxLocalTime s n :=
      (mem_thresholdSites s n m x).mp hx |>.2 |>.trans
        (localTime_le_maxLocalTime s n ((mem_thresholdSites s n m x).mp hx).1)
    have hmax : maxLocalTime s n = m := Nat.le_antisymm hmax_le hm_le
    refine ⟨n, hmax, ?_⟩
    rwa [← thresholdCount_at_max_eq_favoriteCount, hmax]

theorem measurable_thresholdCount (n m : ℕ) :
    Measurable fun s : WalkPath ↦ thresholdCount s n m := by
  change Measurable
    ((fun u : Fin (n + 1) → Point ↦
        ((visitedPrefix u).filter fun x ↦ m ≤ localTimePrefix u x).card) ∘
      fun s : WalkPath ↦ pathPrefix s n)
  exact (measurable_of_countable _).comp (measurable_pathPrefix n)

theorem measurableSet_levelFavoriteSet (m k : ℕ) (hk : 0 < k) :
    MeasurableSet (levelFavoriteSet m k) := by
  have heq : levelFavoriteSet m k =
      ⋃ n : ℕ, {s : WalkPath | thresholdCount s n m = k} ∩
        {s : WalkPath | thresholdCount s n (m + 1) = 0} := by
    ext s
    simp only [levelFavoriteSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact levelFavorite_iff_thresholdCounts s m k hk
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    (measurableSet_eq_fun (measurable_thresholdCount n m) measurable_const).inter
      (measurableSet_eq_fun (measurable_thresholdCount n (m + 1)) measurable_const)

/-- The event that `M_m^k` occurs at infinitely many maximal-local-time levels. -/
def frequentLevelFavoriteSet (k : ℕ) : Set WalkPath :=
  {s | ∃ᶠ m in atTop, levelFavorite s m k}

theorem measurableSet_frequentLevelFavoriteSet (k : ℕ) (hk : 0 < k) :
    MeasurableSet (frequentLevelFavoriteSet k) := by
  rw [show frequentLevelFavoriteSet k = limsup (fun m ↦ levelFavoriteSet m k) atTop by
    ext s
    change (∃ᶠ m in atTop, levelFavorite s m k) ↔
      s ∈ limsup (fun m ↦ levelFavoriteSet m k) atTop
    simp only [mem_limsup_iff_frequently_mem, levelFavoriteSet, Set.mem_ofPred_eq]]
  exact MeasurableSet.measurableSet_limsup fun m ↦ measurableSet_levelFavoriteSet m k hk

/-! ## First-passage clocks -/

/-- A threshold is reached if at some finite time at least `k` sites have
local time at least `m`. -/
def ReachesThreshold (s : WalkPath) (m k : ℕ) : Prop :=
  ∃ n, k ≤ thresholdCount s n m

/-- The first time at which `k` sites have reached local-time level `m`, with
value `⊤` when this never happens.  This is the totalized version of
`T_m^k`. -/
noncomputable def thresholdTime (s : WalkPath) (m k : ℕ) : WithTop ℕ :=
  by
    classical
    exact if h : ReachesThreshold s m k then (Nat.find h : WithTop ℕ) else ⊤

theorem thresholdTime_eq_top_iff (s : WalkPath) (m k : ℕ) :
    thresholdTime s m k = ⊤ ↔ ¬ReachesThreshold s m k := by
  unfold thresholdTime
  by_cases h : ReachesThreshold s m k <;> simp [h]

theorem thresholdTime_lt_top_iff (s : WalkPath) (m k : ℕ) :
    thresholdTime s m k < ⊤ ↔ ReachesThreshold s m k := by
  unfold thresholdTime
  by_cases h : ReachesThreshold s m k <;> simp [h]

theorem thresholdTime_eq_coe (s : WalkPath) (m k : ℕ) (h : ReachesThreshold s m k) :
    thresholdTime s m k = (Nat.find h : WithTop ℕ) := by
  simp [thresholdTime, h]

theorem thresholdTime_spec (s : WalkPath) (m k : ℕ) (h : ReachesThreshold s m k) :
    k ≤ thresholdCount s (Nat.find h) m := by
  exact Nat.find_spec h

theorem thresholdTime_min (s : WalkPath) (m k n : ℕ) (h : ReachesThreshold s m k)
    (hn : k ≤ thresholdCount s n m) : Nat.find h ≤ n := by
  exact Nat.find_min' h hn

@[simp] theorem thresholdTime_zero (s : WalkPath) (m : ℕ) :
    thresholdTime s m 0 = 0 := by
  let h : ReachesThreshold s m 0 := ⟨0, Nat.zero_le _⟩
  rw [thresholdTime_eq_coe s m 0 h]
  have hfind : Nat.find h = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' h (Nat.zero_le _))
  rw [hfind]
  rfl

theorem thresholdTime_mono_count (s : WalkPath) (m : ℕ) :
    Monotone fun k ↦ thresholdTime s m k := by
  intro k l hkl
  change thresholdTime s m k ≤ thresholdTime s m l
  by_cases hl : ReachesThreshold s m l
  · let hk : ReachesThreshold s m k :=
      ⟨Nat.find hl, hkl.trans (Nat.find_spec hl)⟩
    rw [thresholdTime_eq_coe s m k hk, thresholdTime_eq_coe s m l hl]
    exact_mod_cast Nat.find_min' hk (hkl.trans (Nat.find_spec hl))
  · rw [(thresholdTime_eq_top_iff s m l).mpr hl]
    exact le_top

theorem thresholdTime_mono_level (s : WalkPath) (k : ℕ) :
    Monotone fun m ↦ thresholdTime s m k := by
  intro m q hmq
  change thresholdTime s m k ≤ thresholdTime s q k
  by_cases hq : ReachesThreshold s q k
  · let hm : ReachesThreshold s m k :=
      ⟨Nat.find hq,
        (Nat.find_spec hq).trans (thresholdCount_antitone_level s (Nat.find hq) hmq)⟩
    rw [thresholdTime_eq_coe s m k hm, thresholdTime_eq_coe s q k hq]
    exact_mod_cast Nat.find_min' hm
      ((Nat.find_spec hq).trans (thresholdCount_antitone_level s (Nat.find hq) hmq))
  · rw [(thresholdTime_eq_top_iff s q k).mpr hq]
    exact le_top

theorem thresholdCount_le_time_add_one (s : WalkPath) (n m : ℕ) :
    thresholdCount s n m ≤ n + 1 := by
  calc
    thresholdCount s n m ≤ (visitedSites s n).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ n + 1 := by
      unfold visitedSites visitedPrefix
      calc
        (Finset.univ.image (pathPrefix s n)).card ≤
            (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_image_le
        _ = n + 1 := by simp

/-- Because one visit occurs per unit of time, the first time at which at
least `k > 0` sites reach a level has exactly `k` such sites. -/
theorem thresholdCount_at_thresholdTime (s : WalkPath) (m k : ℕ) (hk : 0 < k)
    (h : ReachesThreshold s m k) :
    thresholdCount s (Nat.find h) m = k := by
  apply Nat.le_antisymm ?_ (Nat.find_spec h)
  cases htime : Nat.find h with
  | zero =>
      have hle : thresholdCount s 0 m ≤ 1 := by
        simpa using thresholdCount_le_time_add_one s 0 m
      omega
  | succ n =>
      have hprev : ¬k ≤ thresholdCount s n m := by
        apply Nat.find_min h
        omega
      have hstep := thresholdCount_succ_le s n m
      omega

/-- Clock ordering is equivalent to reaching the lower threshold while no
site has yet reached the next local-time level. -/
theorem thresholdTime_lt_next_iff_exists (s : WalkPath) (m k : ℕ) :
    thresholdTime s m k < thresholdTime s (m + 1) 1 ↔
      ∃ n, k ≤ thresholdCount s n m ∧ thresholdCount s n (m + 1) = 0 := by
  constructor
  · intro hlt
    have hreach : ReachesThreshold s m k := by
      rw [← thresholdTime_lt_top_iff]
      exact hlt.trans_le le_top
    refine ⟨Nat.find hreach, Nat.find_spec hreach, ?_⟩
    by_contra hne
    have hpositive : 1 ≤ thresholdCount s (Nat.find hreach) (m + 1) :=
      Nat.one_le_iff_ne_zero.mpr hne
    let hnext : ReachesThreshold s (m + 1) 1 := ⟨Nat.find hreach, hpositive⟩
    have hmin : Nat.find hnext ≤ Nat.find hreach := Nat.find_min' hnext hpositive
    rw [thresholdTime_eq_coe s m k hreach,
      thresholdTime_eq_coe s (m + 1) 1 hnext] at hlt
    exact (not_lt_of_ge (by exact_mod_cast hmin)) hlt
  · rintro ⟨n, hn, hnextZero⟩
    let hreach : ReachesThreshold s m k := ⟨n, hn⟩
    by_cases hnext : ReachesThreshold s (m + 1) 1
    · have hnextAfter : n < Nat.find hnext := by
        by_contra hnot
        have hle : Nat.find hnext ≤ n := Nat.le_of_not_gt hnot
        have hpositive : 1 ≤ thresholdCount s n (m + 1) :=
          (Nat.find_spec hnext).trans
            (thresholdCount_mono_time s (m + 1) hle)
        omega
      have hfirst : Nat.find hreach ≤ n := Nat.find_min' hreach hn
      rw [thresholdTime_eq_coe s m k hreach,
        thresholdTime_eq_coe s (m + 1) 1 hnext]
      exact_mod_cast hfirst.trans_lt hnextAfter
    · rw [thresholdTime_eq_coe s m k hreach]
      have htop : thresholdTime s (m + 1) 1 = ⊤ :=
        (thresholdTime_eq_top_iff s (m + 1) 1).mpr hnext
      rw [htop]
      exact WithTop.coe_lt_top _

/-- Exact form of the clock identity.  The one-step bound for threshold
counts is what upgrades at least `k` to exactly `k` at the first time. -/
theorem thresholdTime_lt_next_iff_exists_eq (s : WalkPath) (m k : ℕ) (hk : 0 < k) :
    thresholdTime s m k < thresholdTime s (m + 1) 1 ↔
      ∃ n, thresholdCount s n m = k ∧ thresholdCount s n (m + 1) = 0 := by
  constructor
  · intro hlt
    have hreach : ReachesThreshold s m k := by
      rw [← thresholdTime_lt_top_iff]
      exact hlt.trans_le le_top
    refine ⟨Nat.find hreach, thresholdCount_at_thresholdTime s m k hk hreach, ?_⟩
    by_contra hne
    have hpositive : 1 ≤ thresholdCount s (Nat.find hreach) (m + 1) :=
      Nat.one_le_iff_ne_zero.mpr hne
    let hnext : ReachesThreshold s (m + 1) 1 := ⟨Nat.find hreach, hpositive⟩
    have hmin : Nat.find hnext ≤ Nat.find hreach := Nat.find_min' hnext hpositive
    rw [thresholdTime_eq_coe s m k hreach,
      thresholdTime_eq_coe s (m + 1) 1 hnext] at hlt
    exact (not_lt_of_ge (by exact_mod_cast hmin)) hlt
  · rintro ⟨n, hn, hnext⟩
    exact (thresholdTime_lt_next_iff_exists s m k).mpr ⟨n, hn.ge, hnext⟩

/-- HLOZ identity `M_m^k = {T_m^k < T_{m+1}^1}`, valid pathwise for every
positive `k`. -/
theorem levelFavorite_iff_thresholdTime_lt (s : WalkPath) (m k : ℕ) (hk : 0 < k) :
    levelFavorite s m k ↔ thresholdTime s m k < thresholdTime s (m + 1) 1 := by
  rw [levelFavorite_iff_thresholdCounts s m k hk,
    thresholdTime_lt_next_iff_exists_eq s m k hk]

/-- Having at least `k` favorites at height `m` is equivalent to having
exactly `k` favorites at some (possibly earlier) time of the same height. -/
theorem levelFavorite_iff_levelFavoriteAtLeast (s : WalkPath) (m k : ℕ) (hk : 0 < k) :
    levelFavorite s m k ↔ levelFavoriteAtLeast s m k := by
  constructor
  · rintro ⟨n, hm, hk'⟩
    exact ⟨n, hm, hk'.ge⟩
  · intro h
    apply (levelFavorite_iff_thresholdTime_lt s m k hk).mpr
    apply (thresholdTime_lt_next_iff_exists s m k).mpr
    exact (levelFavoriteAtLeast_iff_thresholdCounts s m k hk).mp h

/-! ## Returning from the level clock to ordinary time -/

theorem visitedSites_mono_time (s : WalkPath) : Monotone fun n ↦ visitedSites s n := by
  intro a b hab x hx
  rw [mem_visitedSites_iff_localTime_pos] at hx ⊢
  exact hx.trans_le (localTime_mono_time s x hab)

theorem maxLocalTime_mono_time (s : WalkPath) : Monotone fun n ↦ maxLocalTime s n := by
  intro a b hab
  obtain ⟨x, hx⟩ := favoriteSites_nonempty s a
  rw [favoriteSites, favoritePrefix, Finset.mem_filter] at hx
  have hxAtB : x ∈ visitedSites s b := visitedSites_mono_time s hab hx.1
  calc
    maxLocalTime s a = localTime s a x := hx.2.symm
    _ ≤ localTime s b x := localTime_mono_time s x hab
    _ ≤ maxLocalTime s b := localTime_le_maxLocalTime s b hxAtB

/-- The deterministic hypothesis needed to identify infinitely many ordinary
times with infinitely many maximal-local-time levels.  Planar recurrence will
establish this almost surely for the random walk. -/
def MaxLocalTimeDiverges (s : WalkPath) : Prop :=
  Tendsto (maxLocalTime s) atTop atTop

theorem maxLocalTimeDiverges_iff_unbounded (s : WalkPath) :
    MaxLocalTimeDiverges s ↔ ∀ m, ∃ n, m ≤ maxLocalTime s n := by
  rw [MaxLocalTimeDiverges,
    (maxLocalTime_mono_time s).tendsto_atTop_atTop_iff]

/-- HLOZ identity (3.5), first in its at least `k` level-event form. -/
theorem frequently_favoriteCount_ge_iff_frequently_levelFavoriteAtLeast
    (s : WalkPath) (k : ℕ) (hdiv : MaxLocalTimeDiverges s) :
    (∃ᶠ n in atTop, k ≤ favoriteCount s n) ↔
      ∃ᶠ m in atTop, levelFavoriteAtLeast s m k := by
  constructor
  · intro hfreq
    refine frequently_atTop.2 fun M ↦ ?_
    have hlarge : ∀ᶠ n in atTop, M ≤ maxLocalTime s n :=
      (tendsto_atTop.1 hdiv M)
    obtain ⟨n, hcount, hmax⟩ := (hfreq.and_eventually hlarge).exists
    exact ⟨maxLocalTime s n, hmax, n, rfl, hcount⟩
  · intro hfreq
    refine frequently_atTop.2 fun N ↦ ?_
    obtain ⟨m, hm, n, hmax, hcount⟩ := (frequently_atTop.1 hfreq) (N + 1)
    refine ⟨n, ?_, hcount⟩
    have hbound := maxLocalTime_le_time_add_one s n
    rw [hmax] at hbound
    omega

/-- HLOZ identity (3.5) in the exact `M_m^k` form used by the proof. -/
theorem frequently_favoriteCount_ge_iff_frequently_levelFavorite
    (s : WalkPath) (k : ℕ) (hk : 0 < k) (hdiv : MaxLocalTimeDiverges s) :
    (∃ᶠ n in atTop, k ≤ favoriteCount s n) ↔
      ∃ᶠ m in atTop, levelFavorite s m k := by
  rw [frequently_favoriteCount_ge_iff_frequently_levelFavoriteAtLeast s k hdiv]
  apply frequently_congr
  filter_upwards [] with m
  exact (levelFavorite_iff_levelFavoriteAtLeast s m k hk).symm

/-- The same infinitely-often identity expressed purely as ordering of the
two threshold clocks. -/
theorem frequently_favoriteCount_ge_iff_frequently_thresholdTime_lt
    (s : WalkPath) (k : ℕ) (hk : 0 < k) (hdiv : MaxLocalTimeDiverges s) :
    (∃ᶠ n in atTop, k ≤ favoriteCount s n) ↔
      ∃ᶠ m in atTop, thresholdTime s m k < thresholdTime s (m + 1) 1 := by
  rw [frequently_favoriteCount_ge_iff_frequently_levelFavorite s k hk hdiv]
  apply frequently_congr
  filter_upwards [] with m
  exact levelFavorite_iff_thresholdTime_lt s m k hk

end H3Walk

end


-- Adapted from Markov.lean in the cited public development.
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace H3Walk

/-! ## Deterministic shifts and finite blocks -/

/-- Drop the first `n` increments. -/
def shiftSteps (n : ℕ) (ω : StepPath) : StepPath := fun j ↦ ω (n + j)

/-- The first `n` increments as a tuple indexed by `Fin n`. -/
def stepPrefix (n : ℕ) (ω : StepPath) : Fin n → Direction := fun j ↦ ω j

/-- The block of `k` increments beginning at index `n`. -/
def stepBlock (n k : ℕ) (ω : StepPath) : Fin k → Direction :=
  fun j ↦ ω (n + j)

/-- The product law of a block of `k` fair increments. -/
noncomputable def fairBlock (k : ℕ) : Measure (Fin k → Direction) :=
  Measure.infinitePi fun _ : Fin k ↦ fairStep

noncomputable instance (k : ℕ) : IsProbabilityMeasure (fairBlock k) := by
  unfold fairBlock
  infer_instance

lemma measurable_shiftSteps (n : ℕ) : Measurable (shiftSteps n) := by
  exact measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

lemma measurable_stepPrefix (n : ℕ) : Measurable (stepPrefix n) := by
  exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : ℕ)

lemma measurable_stepBlock (n k : ℕ) : Measurable (stepBlock n k) := by
  exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (n + j)

@[simp] lemma stepBlock_eq_stepPrefix_shiftSteps (n k : ℕ) (ω : StepPath) :
    stepBlock n k ω = stepPrefix k (shiftSteps n ω) := rfl

/-! ## The increments are IID -/

/-- The coordinate increments are mutually independent. -/
theorem fairSteps_iIndep :
    iIndepFun (fun n : ℕ ↦ fun ω : StepPath ↦ ω n) fairSteps := by
  unfold fairSteps
  exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- Every coordinate increment has law `fairStep`. -/
theorem fairSteps_map_eval (n : ℕ) :
    fairSteps.map (fun ω : StepPath ↦ ω n) = fairStep := by
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairStep) n

/-- A deterministic tail of the increment sequence again has the IID product law. -/
theorem fairSteps_map_shiftSteps (n : ℕ) :
    fairSteps.map (shiftSteps n) = fairSteps := by
  unfold fairSteps shiftSteps
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ fairStep) (f := fun j : ℕ ↦ n + j) fun _ _ ↦ Nat.add_left_cancel

/-- Every deterministic finite block has the corresponding finite product law. -/
theorem fairSteps_map_stepBlock (n k : ℕ) :
    fairSteps.map (stepBlock n k) = fairBlock k := by
  unfold fairSteps fairBlock stepBlock
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ fairStep) (f := fun j : Fin k ↦ n + j) fun i j h ↦ by
      exact Fin.ext (Nat.add_left_cancel h)

/-! ## Independence of the past and a deterministic future block -/

private def prefixIndexSet (n : ℕ) : Finset ℕ := Finset.range n

private def blockIndexSet (n k : ℕ) : Finset ℕ :=
  (Finset.range k).image fun j ↦ n + j

private lemma prefixIndexSet_disjoint_blockIndexSet (n k : ℕ) :
    Disjoint (prefixIndexSet n) (blockIndexSet n k) := by
  rw [Finset.disjoint_left]
  intro i hi h'i
  rw [prefixIndexSet, Finset.mem_range] at hi
  rw [blockIndexSet, Finset.mem_image] at h'i
  obtain ⟨j, hj, rfl⟩ := h'i
  omega

/-- The first `n` increments are independent of the next `k` increments. -/
theorem indepFun_stepPrefix_stepBlock (n k : ℕ) :
    IndepFun (stepPrefix n) (stepBlock n k) fairSteps := by
  let S := prefixIndexSet n
  let T := blockIndexSet n k
  have h := fairSteps_iIndep.indepFun_finset S T
    (prefixIndexSet_disjoint_blockIndexSet n k) (fun _ ↦ measurable_pi_apply _)
  let toPrefix : (S → Direction) → (Fin n → Direction) :=
    fun u i ↦ u ⟨i, by simp [S, prefixIndexSet]⟩
  let toBlock : (T → Direction) → (Fin k → Direction) :=
    fun u i ↦ u ⟨n + i, by
      simp only [T, blockIndexSet, Finset.mem_image]
      exact ⟨i, by simp, rfl⟩⟩
  have hc := h.comp (measurable_of_countable toPrefix) (measurable_of_countable toBlock)
  have hp : stepPrefix n = fun x i ↦ x (i : ℕ) := rfl
  have hb : stepBlock n k = fun x i ↦ x (n + (i : ℕ)) := rfl
  rw [hp, hb]
  simpa [Function.comp_def, toPrefix, toBlock] using hc

/-! ## The increment filtration and finite stopping times -/

private def truncatePrefix {n m : ℕ} (h : n ≤ m) (u : Fin m → Direction) :
    Fin n → Direction := fun i ↦ u ⟨i, lt_of_lt_of_le i.isLt h⟩

/-- The information carried by increments with indices `< n`.  Thus the
position at time `n` is measurable at filtration time `n`. -/
def incrementFiltration : Filtration ℕ (inferInstance : MeasurableSpace StepPath) where
  seq n := MeasurableSpace.comap (stepPrefix n) inferInstance
  mono' := by
    intro n m hnm
    exact MeasurableSpace.comap_le_comap_of_eq_comp (truncatePrefix hnm)
      (measurable_of_countable _) (by ext ω i; rfl)
  le' n := (measurable_stepPrefix n).comap_le

@[simp] lemma incrementFiltration_apply (n : ℕ) :
    incrementFiltration n = MeasurableSpace.comap (stepPrefix n) inferInstance := rfl

/-- A finite stopping time is a natural-valued stopping time for the increment
filtration.  It cannot take the value `∞`; its coercion to `WithTop ℕ` is used
only to interoperate with Mathlib's standard stopping-time API. -/
def IsFiniteStoppingTime (τ : StepPath → ℕ) : Prop :=
  IsStoppingTime incrementFiltration fun ω ↦ (τ ω : WithTop ℕ)

theorem isFiniteStoppingTime_const (n : ℕ) :
    IsFiniteStoppingTime fun _ : StepPath ↦ n := by
  exact isStoppingTime_const incrementFiltration n

lemma IsFiniteStoppingTime.measurableSet_eq (hτ : IsFiniteStoppingTime τ) (n : ℕ) :
    MeasurableSet[incrementFiltration n] {ω | τ ω = n} := by
  change IsStoppingTime incrementFiltration (fun ω ↦ (τ ω : WithTop ℕ)) at hτ
  simpa using MeasureTheory.IsStoppingTime.measurableSet_eq hτ n

lemma IsFiniteStoppingTime.measurableSet_eq_global (hτ : IsFiniteStoppingTime τ) (n : ℕ) :
    MeasurableSet {ω | τ ω = n} :=
  incrementFiltration.le n _ (hτ.measurableSet_eq n)

/-! ## Strong Markov property at a finite stopping time -/

/-- At a fixed value of a finite stopping time, the next finite block has its
unconditional product law.  This is the atomic factorization from which the
finite-dimensional strong Markov theorem is assembled. -/
theorem strongMarkov_at_value (hτ : IsFiniteStoppingTime τ) (n k : ℕ)
    (v : Fin k → Direction) :
    fairSteps ({ω | τ ω = n} ∩ {ω | stepBlock n k ω = v}) =
      fairSteps {ω | τ ω = n} * fairBlock k {v} := by
  have hn := hτ.measurableSet_eq n
  rw [incrementFiltration_apply] at hn
  obtain ⟨s, hs, hs_eq⟩ := hn
  have hind := (indepFun_stepPrefix_stepBlock n k).measure_inter_preimage_eq_mul
    s {v} hs (measurableSet_singleton v)
  have hblock : fairSteps {ω | stepBlock n k ω = v} = fairBlock k {v} := by
    rw [← fairSteps_map_stepBlock n k, Measure.map_apply (measurable_stepBlock n k)
      (measurableSet_singleton v)]
    rfl
  rw [← hblock]
  simpa only [Set.preimage_ofPred_eq, Set.mem_singleton_iff] using hs_eq ▸ hind

/-- An event is observable at the finite stopping time `τ` when its part on
each atom `{τ = n}` is measurable using the first `n` increments.  For
natural-valued stopping times this is the concrete form of measurability with
respect to the stopped σ-algebra. -/
def IsMeasurableAtStopping (τ : StepPath → ℕ) (A : Set StepPath) : Prop :=
  ∀ n, MeasurableSet[incrementFiltration n] (A ∩ {ω | τ ω = n})

lemma IsMeasurableAtStopping.measurableSet (hA : IsMeasurableAtStopping τ A) :
    MeasurableSet A := by
  have h_union : (⋃ n, A ∩ {ω | τ ω = n}) = A := by
    ext ω
    simp
  rw [← h_union]
  exact MeasurableSet.iUnion fun n ↦ incrementFiltration.le n _ (hA n)

/-- Mathlib's stopped σ-algebra implies the concrete atomwise formulation
`IsMeasurableAtStopping`. -/
theorem isMeasurableAtStopping_of_measurableSet_stopping
    (hτ : IsFiniteStoppingTime τ)
    (hA : MeasurableSet[(show IsStoppingTime incrementFiltration
      (fun ω ↦ (τ ω : WithTop ℕ)) from hτ).measurableSpace] A) :
    IsMeasurableAtStopping τ A := by
  intro n
  let hτ' : IsStoppingTime incrementFiltration
      (fun ω ↦ (τ ω : WithTop ℕ)) := hτ
  have hEqFiltration : MeasurableSet[incrementFiltration n]
      {ω | (τ ω : WithTop ℕ) = n} := hτ'.measurableSet_eq n
  have hEqStopped : MeasurableSet[hτ'.measurableSpace]
      {ω | (τ ω : WithTop ℕ) = n} := by
    have := (hτ'.measurableSet_inter_eq_iff Set.univ n).2 (by
      simpa using hEqFiltration)
    simpa using this
  have hInt : MeasurableSet[hτ'.measurableSpace]
      (A ∩ {ω | (τ ω : WithTop ℕ) = n}) := hA.inter hEqStopped
  have := (hτ'.measurableSet_inter_eq_iff A n).1 hInt
  simpa using this

/-- A stopped-past event, restricted to `{τ = n}`, is independent of a
specified block of future increments. -/
theorem strongMarkov_stoppedEvent_at_value
    (hA : IsMeasurableAtStopping τ A) (n k : ℕ) (v : Fin k → Direction) :
    fairSteps ((A ∩ {ω | τ ω = n}) ∩ {ω | stepBlock n k ω = v}) =
      fairSteps (A ∩ {ω | τ ω = n}) * fairBlock k {v} := by
  have hn := hA n
  rw [incrementFiltration_apply] at hn
  obtain ⟨s, hs, hs_eq⟩ := hn
  have hind := (indepFun_stepPrefix_stepBlock n k).measure_inter_preimage_eq_mul
    s {v} hs (measurableSet_singleton v)
  have hblock : fairSteps {ω | stepBlock n k ω = v} = fairBlock k {v} := by
    rw [← fairSteps_map_stepBlock n k, Measure.map_apply (measurable_stepBlock n k)
      (measurableSet_singleton v)]
    rfl
  rw [← hblock]
  simpa only [Set.preimage_ofPred_eq, Set.mem_singleton_iff] using hs_eq ▸ hind

/-- The block of `k` increments immediately following a finite stopping time. -/
def postStoppingBlock (τ : StepPath → ℕ) (k : ℕ) (ω : StepPath) : Fin k → Direction :=
  fun j ↦ ω (τ ω + j)

private lemma postStoppingBlock_eq_on (τ : StepPath → ℕ) (k n : ℕ)
    {ω : StepPath} (hω : τ ω = n) :
    postStoppingBlock τ k ω = stepBlock n k ω := by
  ext j
  simp [postStoppingBlock, stepBlock, hω]

lemma measurable_postStoppingBlock (hτ : IsFiniteStoppingTime τ) (k : ℕ) :
    Measurable (postStoppingBlock τ k) := by
  intro s hs
  have hpre : postStoppingBlock τ k ⁻¹' s = ⋃ n,
      {ω | τ ω = n} ∩ stepBlock n k ⁻¹' s := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hω
      refine ⟨τ ω, rfl, ?_⟩
      rw [← postStoppingBlock_eq_on τ k (τ ω) rfl]
      exact hω
    · rintro ⟨n, hn, hω⟩
      rw [postStoppingBlock_eq_on τ k n hn]
      exact hω
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦
    (hτ.measurableSet_eq_global n).inter ((measurable_stepBlock n k) hs)

/-- **Finite-dimensional strong Markov property.**  For every natural-valued
stopping time, the first `k` increments after the stopping time have exactly the
same law as `k` fresh fair increments. -/
theorem fairSteps_map_postStoppingBlock (hτ : IsFiniteStoppingTime τ) (k : ℕ) :
    fairSteps.map (postStoppingBlock τ k) = fairBlock k := by
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (measurable_postStoppingBlock hτ k) (measurableSet_singleton v)]
  let A : ℕ → Set StepPath := fun n ↦
    {ω | τ ω = n} ∩ {ω | stepBlock n k ω = v}
  have h_union : {ω | postStoppingBlock τ k ω = v} = ⋃ n, A n := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, A]
    constructor
    · intro h
      refine ⟨τ ω, rfl, ?_⟩
      exact (postStoppingBlock_eq_on τ k (τ ω) rfl).symm.trans h
    · rintro ⟨n, hn, hv⟩
      exact (postStoppingBlock_eq_on τ k n hn).trans hv
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    (hτ.measurableSet_eq_global n).inter
      ((measurable_stepBlock n k) (measurableSet_singleton v))
  have hA_disjoint : Pairwise fun n m ↦ Disjoint (A n) (A m) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro ω hωn hωm
    exact hnm (hωn.1.symm.trans hωm.1)
  change fairSteps {ω | postStoppingBlock τ k ω = v} = fairBlock k {v}
  rw [h_union, measure_iUnion hA_disjoint hA_meas]
  simp_rw [A, strongMarkov_at_value hτ]
  rw [ENNReal.tsum_mul_right]
  have hτ_union : (⋃ n, {ω | τ ω = n}) = Set.univ := by
    ext ω
    simp
  have hτ_disjoint : Pairwise fun n m ↦
      Disjoint {ω | τ ω = n} {ω | τ ω = m} := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro ω hωn hωm
    exact hnm (hωn.symm.trans hωm)
  have hτ_meas : ∀ n, MeasurableSet {ω | τ ω = n} := hτ.measurableSet_eq_global
  rw [← measure_iUnion hτ_disjoint hτ_meas, hτ_union, measure_univ, one_mul]

/-- **Strong Markov factorization.**  Every event observable at the stopping
time is independent of every singleton event for a finite block of increments
after the stopping time.  Since the block space is finite, singleton events
generate its full σ-algebra. -/
theorem strongMarkov_stoppedEvent (_hτ : IsFiniteStoppingTime τ)
    (hA : IsMeasurableAtStopping τ A) (k : ℕ) (v : Fin k → Direction) :
    fairSteps (A ∩ {ω | postStoppingBlock τ k ω = v}) =
      fairSteps A * fairBlock k {v} := by
  let B : ℕ → Set StepPath := fun n ↦
    (A ∩ {ω | τ ω = n}) ∩ {ω | stepBlock n k ω = v}
  have h_union : A ∩ {ω | postStoppingBlock τ k ω = v} = ⋃ n, B n := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, B]
    constructor
    · rintro ⟨hωA, hωv⟩
      refine ⟨τ ω, ⟨hωA, rfl⟩, ?_⟩
      exact (postStoppingBlock_eq_on τ k (τ ω) rfl).symm.trans hωv
    · rintro ⟨n, ⟨hωA, hn⟩, hωv⟩
      exact ⟨hωA, (postStoppingBlock_eq_on τ k n hn).trans hωv⟩
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    (incrementFiltration.le n _ (hA n)).inter
      ((measurable_stepBlock n k) (measurableSet_singleton v))
  have hB_disjoint : Pairwise fun n m ↦ Disjoint (B n) (B m) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro ω hωn hωm
    exact hnm (hωn.1.2.symm.trans hωm.1.2)
  rw [h_union, measure_iUnion hB_disjoint hB_meas]
  simp_rw [B, strongMarkov_stoppedEvent_at_value hA]
  rw [ENNReal.tsum_mul_right]
  have hA_union : (⋃ n, A ∩ {ω | τ ω = n}) = A := by
    ext ω
    simp
  have hA_disjoint : Pairwise fun n m ↦
      Disjoint (A ∩ {ω | τ ω = n}) (A ∩ {ω | τ ω = m}) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro ω hωn hωm
    exact hnm (hωn.2.symm.trans hωm.2)
  have hA_meas : ∀ n, MeasurableSet (A ∩ {ω | τ ω = n}) := fun n ↦
    incrementFiltration.le n _ (hA n)
  rw [← measure_iUnion hA_disjoint hA_meas, hA_union]

/-- Measure-valued form of the finite-dimensional strong Markov property.
Restricting to an event observable at `τ`, then mapping the post-`τ` block,
gives its probability times the fresh product law. -/
theorem map_restrict_postStoppingBlock (hτ : IsFiniteStoppingTime τ)
    (hA : IsMeasurableAtStopping τ A) (k : ℕ) :
    (fairSteps.restrict A).map (postStoppingBlock τ k) =
      (fairSteps A) • fairBlock k := by
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (measurable_postStoppingBlock hτ k) (measurableSet_singleton v)]
  rw [Measure.restrict_apply ((measurable_postStoppingBlock hτ k)
    (measurableSet_singleton v))]
  rw [Measure.smul_apply, smul_eq_mul]
  have hpre : postStoppingBlock τ k ⁻¹' {v} =
      {ω | postStoppingBlock τ k ω = v} := by
    ext ω
    simp
  rw [hpre, Set.inter_comm]
  exact strongMarkov_stoppedEvent hτ hA k v

/-- Setwise form of strong Markov: every measurable event of a finite future
block factors from every event observable at the stopping time. -/
theorem strongMarkov_stoppedEvent_set (hτ : IsFiniteStoppingTime τ)
    (hA : IsMeasurableAtStopping τ A) (k : ℕ) (C : Set (Fin k → Direction)) :
    fairSteps (A ∩ postStoppingBlock τ k ⁻¹' C) =
      fairSteps A * fairBlock k C := by
  have hC : MeasurableSet C := (Set.to_countable C).measurableSet
  have h := congrArg (fun μ : Measure (Fin k → Direction) ↦ μ C)
    (map_restrict_postStoppingBlock hτ hA k)
  rw [Measure.map_apply (measurable_postStoppingBlock hτ k) hC] at h
  rw [Measure.restrict_apply ((measurable_postStoppingBlock hτ k)
    hC)] at h
  rw [Measure.smul_apply, smul_eq_mul] at h
  simpa only [Set.inter_comm] using h

/-! ## Relation to the position process -/

/-- Restarting the trajectory after deterministic time `n` subtracts the old
position and is the trajectory generated by the shifted increments. -/
theorem trajectory_add_sub_trajectory (ω : StepPath) (n k : ℕ) :
    trajectory ω (n + k) - trajectory ω n = trajectory (shiftSteps n ω) k := by
  simp only [trajectory, shiftSteps]
  rw [Finset.sum_range_add, add_sub_cancel_left]

/-- The finite vector of displacements after a stopping time has the law of a
fresh finite vector of displacements.  This pointwise identity is the bridge
from `fairSteps_map_postStoppingBlock` to random-walk restart arguments. -/
theorem trajectory_after_stopping (τ : StepPath → ℕ) (ω : StepPath) (k : ℕ) :
    trajectory ω (τ ω + k) - trajectory ω (τ ω) =
      trajectory (shiftSteps (τ ω) ω) k :=
  trajectory_add_sub_trajectory ω (τ ω) k

/-- The displacement encoded by a finite tuple of increments. -/
def markovBlockDisplacement {k : ℕ} (u : Fin k → Direction) : Point :=
  ∑ j, directionVector (u j)

lemma measurable_markovBlockDisplacement (k : ℕ) :
    Measurable (@markovBlockDisplacement k) := measurable_of_countable _

lemma trajectory_eq_markovBlockDisplacement_stepPrefix (ω : StepPath) (k : ℕ) :
    trajectory ω k = markovBlockDisplacement (stepPrefix k ω) := by
  simp only [trajectory, markovBlockDisplacement, stepPrefix]
  rw [← Fin.sum_univ_eq_sum_range]

/-- The displacement during the `k` increments immediately after `τ`. -/
def postStoppingDisplacement (τ : StepPath → ℕ) (k : ℕ) (ω : StepPath) : Point :=
  markovBlockDisplacement (postStoppingBlock τ k ω)

lemma postStoppingDisplacement_eq_trajectory_sub (τ : StepPath → ℕ)
    (k : ℕ) (ω : StepPath) :
    postStoppingDisplacement τ k ω =
      trajectory ω (τ ω + k) - trajectory ω (τ ω) := by
  rw [trajectory_after_stopping]
  exact (trajectory_eq_markovBlockDisplacement_stepPrefix (shiftSteps (τ ω) ω) k).symm

/-- A displacement over a fixed finite horizon after a stopping time has the
same law as the displacement of a fresh walk over that horizon. -/
theorem fairSteps_map_postStoppingDisplacement (hτ : IsFiniteStoppingTime τ) (k : ℕ) :
    fairSteps.map (postStoppingDisplacement τ k) =
      (fairBlock k).map markovBlockDisplacement := by
  have h := congrArg (fun μ : Measure (Fin k → Direction) ↦ μ.map markovBlockDisplacement)
    (fairSteps_map_postStoppingBlock hτ k)
  rw [Measure.map_map (measurable_markovBlockDisplacement k)
    (measurable_postStoppingBlock hτ k)] at h
  rw [show postStoppingDisplacement τ k =
    fun x ↦ markovBlockDisplacement (postStoppingBlock τ k x) from rfl]
  simpa only [Function.comp_def] using h

end H3Walk

end


-- Adapted from FourierReturn.lean in the cited public development.
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace H3Walk

/-! ## The diagonal encoding of a finite block -/

/-- A Boolean sign, with `true` representing `+1`. -/
def boolSign : Bool → ℤ
  | true => 1
  | false => -1

/-- The four directions, encoded by their two diagonal signs. -/
def directionBits : Direction ≃ Bool × Bool where
  toFun
    | ⟨0, _⟩ => (true, true)
    | ⟨1, _⟩ => (false, false)
    | ⟨2, _⟩ => (true, false)
    | ⟨3, _⟩ => (false, true)
  invFun
    | (true, true) => 0
    | (false, false) => 1
    | (true, false) => 2
    | (false, true) => 3
  left_inv d := by fin_cases d <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- The additive diagonal change of coordinates `(x,y) ↦ (x+y,x-y)`. -/
def diagonalMap : Point →+ Point where
  toFun p := (p.1 + p.2, p.1 - p.2)
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp <;> ring

lemma diagonalMap_injective : Function.Injective diagonalMap := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  change (x + y, x - y) = (x' + y', x' - y') at h
  simp only [Prod.mk.injEq] at h
  ext <;> omega

@[simp] lemma diagonalMap_directionVector (d : Direction) :
    diagonalMap (directionVector d) =
      (boolSign (directionBits d).1, boolSign (directionBits d).2) := by
  fin_cases d <;> rfl

/-- The displacement of a finite word of increments. -/
def blockDisplacement {N : ℕ} (u : Fin N → Direction) : Point :=
  ∑ i, directionVector (u i)

/-- Splitting every direction into its two diagonal signs is an equivalence of
finite words. -/
def blockBitsEquiv (N : ℕ) :
    (Fin N → Direction) ≃ (Fin N → Bool) × (Fin N → Bool) where
  toFun u := (fun i ↦ (directionBits (u i)).1, fun i ↦ (directionBits (u i)).2)
  invFun p i := directionBits.symm (p.1 i, p.2 i)
  left_inv u := by
    funext i
    exact directionBits.symm_apply_apply (u i)
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (directionBits.apply_symm_apply (a i, b i))
    · exact congrArg Prod.snd (directionBits.apply_symm_apply (a i, b i))

/-- The positions at which a Boolean word has positive sign. -/
def truePositions {N : ℕ} (f : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ f i = true

lemma sum_boolSign_eq (f : Fin N → Bool) :
    ∑ i, boolSign (f i) = 2 * (truePositions f).card - N := by
  classical
  have hpoint (i : Fin N) :
      boolSign (f i) = 2 * (if f i = true then (1 : ℤ) else 0) - 1 := by
    cases h : f i <;> simp [boolSign] at h ⊢
  simp_rw [hpoint]
  calc
    (∑ i : Fin N, ((2 * if f i = true then (1 : ℤ) else 0) - 1)) =
        2 * (∑ i : Fin N, if f i = true then (1 : ℤ) else 0) - N := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul, Finset.sum_boole, sub_left_inj]
      rw [← Finset.sum_boole (R := ℤ) (fun i : Fin N ↦ f i = true) Finset.univ,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> norm_num
    _ = 2 * (truePositions f).card - N := by simp [truePositions]

lemma sum_boolSign_eq_zero_iff (f : Fin (2 * n) → Bool) :
    (∑ i, boolSign (f i)) = 0 ↔ (truePositions f).card = n := by
  rw [sum_boolSign_eq]
  constructor
  · intro h
    exact_mod_cast (show ((truePositions f).card : ℤ) = n by omega)
  · intro h
    rw [h]
    norm_num

lemma blockDisplacement_eq_zero_iff (u : Fin (2 * n) → Direction) :
    blockDisplacement u = 0 ↔
      (truePositions (blockBitsEquiv (2 * n) u).1).card = n ∧
        (truePositions (blockBitsEquiv (2 * n) u).2).card = n := by
  have hdiag : diagonalMap (blockDisplacement u) =
      (∑ i, boolSign ((blockBitsEquiv (2 * n) u).1 i),
        ∑ i, boolSign ((blockBitsEquiv (2 * n) u).2 i)) := by
    rw [blockDisplacement, map_sum]
    simp only [diagonalMap_directionVector, blockBitsEquiv]
    apply Prod.ext
    · exact Prod.fst_sum
    · exact Prod.snd_sum
  constructor
  · intro h
    rw [h, map_zero] at hdiag
    have h₁ : (∑ i, boolSign ((blockBitsEquiv (2 * n) u).1 i)) = 0 := by
      simpa using congrArg Prod.fst hdiag.symm
    have h₂ : (∑ i, boolSign ((blockBitsEquiv (2 * n) u).2 i)) = 0 := by
      simpa using congrArg Prod.snd hdiag.symm
    exact ⟨(sum_boolSign_eq_zero_iff _).mp h₁, (sum_boolSign_eq_zero_iff _).mp h₂⟩
  · intro h
    apply diagonalMap_injective
    rw [hdiag, map_zero]
    exact Prod.ext
      (by simpa using (sum_boolSign_eq_zero_iff _).mpr h.1)
      (by simpa using (sum_boolSign_eq_zero_iff _).mpr h.2)

/-! ## Counting balanced words -/

/-- Boolean words of length `2n` with exactly `n` positive signs. -/
def BalancedWords (n : ℕ) :=
  {f : Fin (2 * n) → Bool // (truePositions f).card = n}

noncomputable def boolWordEquivFinset (N : ℕ) :
    (Fin N → Bool) ≃ Finset (Fin N) where
  toFun := truePositions
  invFun s i := decide (i ∈ s)
  left_inv f := by
    funext i
    cases h : f i <;> simp [truePositions, h]
  right_inv s := by
    ext i
    simp [truePositions]

noncomputable def balancedWordsEquivPowerset (n : ℕ) :
    BalancedWords n ≃ {s : Finset (Fin (2 * n)) // s ∈ Finset.univ.powersetCard n} where
  toFun f := ⟨boolWordEquivFinset (2 * n) f.1, by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, f.property⟩⟩
  invFun s := ⟨(boolWordEquivFinset (2 * n)).symm s.1, by
    have hs := (Finset.mem_powersetCard.mp s.property).2
    change (truePositions ((boolWordEquivFinset (2 * n)).symm s.1)).card = n
    rw [show truePositions ((boolWordEquivFinset (2 * n)).symm s.1) = s.1 from
      (boolWordEquivFinset (2 * n)).apply_symm_apply s.1]
    exact hs⟩
  left_inv f := by
    apply Subtype.ext
    exact (boolWordEquivFinset (2 * n)).symm_apply_apply f.1
  right_inv s := by
    apply Subtype.ext
    exact (boolWordEquivFinset (2 * n)).apply_symm_apply s

noncomputable instance (n : ℕ) : Fintype (BalancedWords n) := by
  unfold BalancedWords
  infer_instance

lemma card_balancedWords (n : ℕ) : Fintype.card (BalancedWords n) = Nat.centralBinom n := by
  rw [Fintype.card_congr (balancedWordsEquivPowerset n)]
  simp [Nat.centralBinom]

/-- Returning direction words are pairs of balanced diagonal sign words. -/
noncomputable def returnBlocksEquiv (n : ℕ) :
    {u : Fin (2 * n) → Direction // blockDisplacement u = 0} ≃
      BalancedWords n × BalancedWords n where
  toFun u := by
    have hu := (blockDisplacement_eq_zero_iff (n := n) u.1).mp u.property
    exact ⟨⟨(blockBitsEquiv (2 * n) u.1).1, hu.1⟩,
      ⟨(blockBitsEquiv (2 * n) u.1).2, hu.2⟩⟩
  invFun p := by
    refine ⟨(blockBitsEquiv (2 * n)).symm (p.1.1, p.2.1), ?_⟩
    apply (blockDisplacement_eq_zero_iff (n := n) _).mpr
    simpa using And.intro p.1.2 p.2.2
  left_inv u := by
    apply Subtype.ext
    exact (blockBitsEquiv (2 * n)).symm_apply_apply u
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst ((blockBitsEquiv (2 * n)).apply_symm_apply (a.1, b.1))
    · exact congrArg Prod.snd ((blockBitsEquiv (2 * n)).apply_symm_apply (a.1, b.1))

lemma card_returning_blocks (n : ℕ) :
    Fintype.card {u : Fin (2 * n) → Direction // blockDisplacement u = 0} =
      Nat.centralBinom n ^ 2 := by
  rw [Fintype.card_congr (returnBlocksEquiv n), Fintype.card_prod, card_balancedWords]
  ring

/-! ## The product measure on a finite prefix -/

/-- The first `N` increments. -/
def returnStepPrefix (N : ℕ) (ω : StepPath) : Fin N → Direction := fun i ↦ ω i

/-- The fair product law on a finite block. -/
noncomputable def returnBlockLaw (N : ℕ) : Measure (Fin N → Direction) :=
  Measure.infinitePi fun _ : Fin N ↦ fairStep

noncomputable instance (N : ℕ) : IsProbabilityMeasure (returnBlockLaw N) := by
  unfold returnBlockLaw
  infer_instance

lemma measurable_returnStepPrefix (N : ℕ) : Measurable (returnStepPrefix N) := by
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i : ℕ)

lemma fairSteps_map_returnStepPrefix (N : ℕ) :
    fairSteps.map (returnStepPrefix N) = returnBlockLaw N := by
  unfold fairSteps returnBlockLaw returnStepPrefix
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ fairStep) (f := fun i : Fin N ↦ (i : ℕ)) fun i j h ↦ Fin.ext h

lemma returnBlockLaw_eq_uniform (N : ℕ) :
    returnBlockLaw N = ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Direction)) := by
  rw [returnBlockLaw, Measure.infinitePi_eq_pi]
  symm
  simpa [fairStep] using
    (ProbabilityTheory.uniformOn_pi (f := fun _ : Fin N ↦ (Set.univ : Set Direction)))

lemma trajectory_eq_blockDisplacement_prefix (ω : StepPath) (N : ℕ) :
    trajectory ω N = blockDisplacement (returnStepPrefix N ω) := by
  rw [trajectory, blockDisplacement]
  simp only [returnStepPrefix]
  exact (Fin.sum_univ_eq_sum_range _ N).symm

/-! ## Exact probability and the harmonic lower bound -/

/-- The real-valued exact return probability formula. -/
noncomputable def planarReturnProbability (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) ^ 2 / 16 ^ n

theorem simpleRandomWalk_return_probability (n : ℕ) :
    simpleRandomWalk {s | s (2 * n) = (0, 0)} =
      ENNReal.ofReal (planarReturnProbability n) := by
  rw [simpleRandomWalk, Measure.map_apply measurable_trajectory
    (measurableSet_eq_fun (measurable_pi_apply (2 * n)) measurable_const)]
  change fairSteps {ω | trajectory ω (2 * n) = (0, 0)} = _
  rw [show {ω | trajectory ω (2 * n) = (0, 0)} =
      returnStepPrefix (2 * n) ⁻¹' {u | blockDisplacement u = 0} by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage]
        rw [trajectory_eq_blockDisplacement_prefix]
        change blockDisplacement (returnStepPrefix (2 * n) ω) = 0 ↔
          blockDisplacement (returnStepPrefix (2 * n) ω) = 0
        rfl]
  rw [← Measure.map_apply (measurable_returnStepPrefix (2 * n))
      (measurableSet_eq_fun (measurable_of_countable blockDisplacement) measurable_const),
    fairSteps_map_returnStepPrefix, returnBlockLaw_eq_uniform,
    ProbabilityTheory.uniformOn_univ]
  rw [show ({u | blockDisplacement u = 0} : Set (Fin (2 * n) → Direction)) =
      (Finset.univ.filter fun u ↦ blockDisplacement u = 0 :
        Finset (Fin (2 * n) → Direction)) by ext; simp]
  rw [MeasureTheory.Measure.count_apply_finset]
  rw [show (Finset.univ.filter fun u : Fin (2 * n) → Direction ↦
      blockDisplacement u = 0).card = Nat.centralBinom n ^ 2 by
        let e : ↥(Finset.univ.filter fun u : Fin (2 * n) → Direction ↦
            blockDisplacement u = 0) ≃
            {u : Fin (2 * n) → Direction // blockDisplacement u = 0} :=
          { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
            invFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        calc
          (Finset.univ.filter fun u : Fin (2 * n) → Direction ↦
              blockDisplacement u = 0).card =
              Fintype.card ↥(Finset.univ.filter fun u : Fin (2 * n) → Direction ↦
                blockDisplacement u = 0) := (Fintype.card_coe _).symm
          _ = Fintype.card {u : Fin (2 * n) → Direction // blockDisplacement u = 0} :=
            Fintype.card_congr e
          _ = Nat.centralBinom n ^ 2 := card_returning_blocks n]
  simp [planarReturnProbability, pow_mul, ENNReal.ofReal_div_of_pos]

lemma planarReturnProbability_pos (n : ℕ) : 0 < planarReturnProbability n := by
  unfold planarReturnProbability
  apply div_pos
  · exact sq_pos_of_pos (by exact_mod_cast Nat.centralBinom_pos n)
  · positivity

/-- A Wallis-strength lower bound, proved only from the recurrence for central
binomial coefficients. -/
theorem planarReturnProbability_lower_bound {n : ℕ} (hn : 0 < n) :
    1 / (4 * n : ℝ) ≤ planarReturnProbability n := by
  induction n using Nat.case_strong_induction_on with
  | hz => simp at hn
  | hi n ih =>
      by_cases hzero : n = 0
      · subst n
        norm_num [planarReturnProbability, Nat.centralBinom]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hzero
        have hih := ih n (Nat.le_refl n) hnpos
        have hrec := Nat.succ_mul_centralBinom_succ n
        unfold planarReturnProbability at hih ⊢
        rw [pow_succ]
        have hrecR : ((n + 1 : ℕ) : ℝ) * Nat.centralBinom (n + 1) =
            2 * (2 * n + 1) * Nat.centralBinom n := by exact_mod_cast hrec
        have hc : (Nat.centralBinom (n + 1) : ℝ) =
            2 * (2 * n + 1) * Nat.centralBinom n / (n + 1) := by
          apply (eq_div_iff (by positivity : (n + 1 : ℝ) ≠ 0)).2
          norm_num only [Nat.cast_add, Nat.cast_one] at hrecR ⊢
          simpa [mul_comm] using hrecR
        have hprobRec :
            (Nat.centralBinom (n + 1) : ℝ) ^ 2 / 16 ^ (n + 1) =
              ((Nat.centralBinom n : ℝ) ^ 2 / 16 ^ n) *
                ((2 * n + 1 : ℝ) / (2 * (n + 1))) ^ 2 := by
          rw [hc, pow_succ]
          field_simp
          ring
        have hratio :
            1 / (4 * (n + 1 : ℕ) : ℝ) ≤
              (1 / (4 * n : ℝ)) * ((2 * n + 1 : ℝ) / (2 * (n + 1))) ^ 2 := by
          norm_num only [Nat.cast_add, Nat.cast_one]
          field_simp
          nlinarith
        calc
          1 / (4 * (n + 1 : ℕ) : ℝ) ≤
              (1 / (4 * n : ℝ)) * ((2 * n + 1 : ℝ) / (2 * (n + 1))) ^ 2 := hratio
          _ ≤ ((Nat.centralBinom n : ℝ) ^ 2 / 16 ^ n) *
                ((2 * n + 1 : ℝ) / (2 * (n + 1))) ^ 2 := by
              gcongr
          _ = (Nat.centralBinom (n + 1) : ℝ) ^ 2 / 16 ^ (n + 1) := hprobRec.symm

theorem simpleRandomWalk_return_probability_lower_bound {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / (4 * n : ℝ)) ≤
      simpleRandomWalk {s | s (2 * n) = (0, 0)} := by
  rw [simpleRandomWalk_return_probability]
  exact ENNReal.ofReal_le_ofReal (planarReturnProbability_lower_bound hn)

/-- The sum of the even-time return probabilities diverges.  This is the
quantitative input to the standard renewal/Markov proof of recurrence. -/
theorem not_summable_simpleRandomWalk_return_probabilities :
    ¬Summable (fun n : ℕ ↦
      (simpleRandomWalk {s | s (2 * (n + 1)) = (0, 0)}).toReal) := by
  intro hsum
  have hlower (n : ℕ) :
      1 / (4 * (n + 1) : ℝ) ≤
        (simpleRandomWalk {s | s (2 * (n + 1)) = (0, 0)}).toReal := by
    rw [simpleRandomWalk_return_probability, ENNReal.toReal_ofReal
      (planarReturnProbability_pos (n + 1)).le]
    simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
      planarReturnProbability_lower_bound (Nat.succ_pos n)
  have hsummable : Summable (fun n : ℕ ↦ 1 / (4 * (n + 1) : ℝ)) :=
    hsum.of_nonneg_of_le (fun _ ↦ by positivity) hlower
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  exact (hsummable.mul_left 4).congr fun n ↦ by
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp

/-- Consequently the complete sequence of return probabilities (including odd
times) is not summable. -/
theorem not_summable_all_simpleRandomWalk_return_probabilities :
    ¬Summable (fun n : ℕ ↦
      (simpleRandomWalk {s | s n = (0, 0)}).toReal) := by
  intro hsum
  apply not_summable_simpleRandomWalk_return_probabilities
  exact hsum.comp_injective fun a b h ↦ by omega

/-- Equivalently, the expected number of visits to the origin up to time `N`
tends to infinity. -/
theorem tendsto_sum_simpleRandomWalk_return_probabilities :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (simpleRandomWalk {s | s n = (0, 0)}).toReal)
      atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).mp
  exact not_summable_all_simpleRandomWalk_return_probabilities

end H3Walk

end


-- Adapted from RenewalBound.lean in the cited public development.
section
open scoped BigOperators
open Finset

namespace H3Walk

/-- Reindex the positive integers through `n + 1` by the range beginning at zero. -/
lemma sum_Icc_one_succ_eq_sum_range (a : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), a k) =
      ∑ j ∈ Finset.range (n + 1), a (j + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.range_eq_Ico]
  have hmap : (Finset.Ico 0 (n + 1)).map (addRightEmbedding 1) =
      Finset.Ico 1 (n + 1 + 1) := by
    simpa using Finset.map_add_right_Ico 0 (n + 1) 1
  rw [← hmap]
  rw [Finset.sum_map]
  rfl

/-- Convert the customary `Icc 1 m` renewal inequality to the zero-based form used below. -/
lemma renewal_range_of_Icc
    (f u : ℕ → ℝ)
    (h : ∀ m, 0 < m →
      u m ≤ ∑ k ∈ Finset.Icc 1 m, f k * u (m - k)) :
    ∀ n, u (n + 1) ≤
      ∑ k ∈ Finset.range (n + 1), f (k + 1) * u (n - k) := by
  intro n
  have hn := h (n + 1) (by omega)
  rw [sum_Icc_one_succ_eq_sum_range] at hn
  simpa using hn

private def triangle (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N).biUnion Finset.HasAntidiagonal.antidiagonal

private lemma antidiagonal_pairwiseDisjoint (N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      Finset.HasAntidiagonal.antidiagonal := by
  intro i hi j hj hij
  change Disjoint (Finset.HasAntidiagonal.antidiagonal i)
    (Finset.HasAntidiagonal.antidiagonal j)
  rw [Finset.disjoint_left]
  intro p hpi hpj
  apply hij
  exact (Finset.HasAntidiagonal.mem_antidiagonal.mp hpi).symm.trans
    (Finset.HasAntidiagonal.mem_antidiagonal.mp hpj)

private lemma triangle_subset_product (N : ℕ) :
    triangle N ⊆ Finset.range N ×ˢ Finset.range N := by
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hp⟩
  have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hn_lt : n < N := Finset.mem_range.mp hn
  rw [Finset.mem_product]
  constructor <;> rw [Finset.mem_range]
  · exact (Nat.le_add_right p.1 p.2).trans_lt (hp_sum.trans_lt hn_lt)
  · exact (Nat.le_add_left p.2 p.1).trans_lt (add_comm p.2 p.1 ▸ hp_sum.trans_lt hn_lt)

private lemma triangle_sum_le_rectangle
    (g u : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hu : ∀ n, 0 ≤ u n) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g p.1 * u p.2) ≤
      (∑ k ∈ Finset.range N, g k) * ∑ j ∈ Finset.range N, u j := by
  rw [← Finset.sum_biUnion (antidiagonal_pairwiseDisjoint N)]
  rw [Finset.sum_mul_sum]
  calc
    _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, g p.1 * u p.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (triangle_subset_product N)
      intro p hp_rect hp_not_triangle
      exact mul_nonneg (hg p.1) (hu p.2)
    _ = _ := by rw [Finset.sum_product]

/-- A nonnegative renewal sequence whose interarrival mass is strictly subprobabilistic is
summable.  The renewal upper bound is written with the indexing used for first-return
probabilities: `f (k + 1)` is the mass of an excursion of length `k + 1`.  An exact renewal
identity is the special case in which the displayed inequality is an equality. -/
theorem summable_of_renewal_subprobability
    (f u : ℕ → ℝ)
    (hf_nonneg : ∀ n, 0 ≤ f n)
    (hu_nonneg : ∀ n, 0 ≤ u n)
    (hu_zero : u 0 = 1)
    (hrenew : ∀ n, u (n + 1) ≤
      ∑ k ∈ Finset.range (n + 1), f (k + 1) * u (n - k))
    (hf_summable : Summable f)
    (hf_mass_lt_one : (∑' n, f n) < 1) :
    Summable u := by
  let q : ℝ := ∑' n, f n
  have hq_nonneg : 0 ≤ q := tsum_nonneg hf_nonneg
  have hq_lt_one : q < 1 := hf_mass_lt_one
  have hf_partial_le (N : ℕ) : ∑ k ∈ Finset.range N, f (k + 1) ≤ q := by
    rw [← Finset.sum_image]
    · exact hf_summable.sum_le_tsum _ (fun n _ ↦ hf_nonneg n)
    · exact fun _ _ _ _ h ↦ Nat.succ.inj h
  have hu_partial_mono (N : ℕ) :
      (∑ j ∈ Finset.range N, u j) ≤ ∑ j ∈ Finset.range (N + 1), u j := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hu_nonneg N)
  have hpartial (N : ℕ) :
      (∑ j ∈ Finset.range N, u j) ≤ 1 / (1 - q) := by
    cases N with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact div_nonneg zero_le_one (sub_nonneg.mpr hq_lt_one.le)
    | succ N =>
        have hrenew_sum :
            (∑ n ∈ Finset.range N, u (n + 1)) ≤
              ∑ n ∈ Finset.range N,
                ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
                  f (p.1 + 1) * u p.2 := by
          apply Finset.sum_le_sum
          intro n hn
          exact (hrenew n).trans_eq (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun k j ↦ f (k + 1) * u j) n).symm
        have htriangle := triangle_sum_le_rectangle
          (fun k ↦ f (k + 1)) u (fun k ↦ hf_nonneg (k + 1)) hu_nonneg N
        have hS :
            (∑ j ∈ Finset.range (N + 1), u j) ≤
              1 + q * ∑ j ∈ Finset.range (N + 1), u j := by
          have hUN : 0 ≤ ∑ j ∈ Finset.range N, u j :=
            Finset.sum_nonneg fun j _ ↦ hu_nonneg j
          calc
            (∑ j ∈ Finset.range (N + 1), u j) =
                (∑ n ∈ Finset.range N, u (n + 1)) + 1 := by
              rw [Finset.sum_range_succ', hu_zero]
            _ ≤ (∑ n ∈ Finset.range N,
                ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
                  f (p.1 + 1) * u p.2) + 1 := add_le_add_left hrenew_sum 1
            (∑ n ∈ Finset.range N,
                ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
                  f (p.1 + 1) * u p.2) + 1 ≤
                (∑ k ∈ Finset.range N, f (k + 1)) *
                  (∑ j ∈ Finset.range N, u j) + 1 := add_le_add_left htriangle 1
            _ ≤ q * (∑ j ∈ Finset.range N, u j) + 1 :=
              add_le_add_left (mul_le_mul_of_nonneg_right (hf_partial_le N) hUN) 1
            _ ≤ q * (∑ j ∈ Finset.range (N + 1), u j) + 1 :=
              add_le_add_left (mul_le_mul_of_nonneg_left (hu_partial_mono N) hq_nonneg) 1
            _ = 1 + q * (∑ j ∈ Finset.range (N + 1), u j) := add_comm _ _
        apply (le_div_iff₀ (sub_pos.mpr hq_lt_one)).2
        nlinarith
  exact summable_of_sum_range_le hu_nonneg hpartial

/-- Contrapositive form of `summable_of_renewal_subprobability`: a nonsummable renewal sequence
forces the total interarrival mass to be at least one. -/
theorem one_le_tsum_of_not_summable_renewal
    (f u : ℕ → ℝ)
    (hf_nonneg : ∀ n, 0 ≤ f n)
    (hu_nonneg : ∀ n, 0 ≤ u n)
    (hu_zero : u 0 = 1)
    (hrenew : ∀ n, u (n + 1) ≤
      ∑ k ∈ Finset.range (n + 1), f (k + 1) * u (n - k))
    (hf_summable : Summable f)
    (hu_not_summable : ¬Summable u) :
    1 ≤ ∑' n, f n := by
  by_contra h
  exact hu_not_summable <| summable_of_renewal_subprobability f u hf_nonneg hu_nonneg
    hu_zero hrenew hf_summable (lt_of_not_ge h)

end H3Walk

end


-- Adapted from Recurrence.lean in the cited public development.
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace H3Walk

/-! ## Returns and first returns on the increment space -/

/-- The event that the walk is at the origin at time `n`. -/
def returnAt (n : ℕ) : Set StepPath := {ω | trajectory ω n = (0, 0)}

/-- The event that `n` is the first strictly positive return time. -/
def firstReturnAt (n : ℕ) : Set StepPath :=
  {ω | 0 < n ∧ trajectory ω n = (0, 0) ∧
    ∀ j, 0 < j → j < n → trajectory ω j ≠ (0, 0)}

/-- The displacement in the `m` increments beginning at time `n` is zero. -/
def relativeReturnAt (n m : ℕ) : Set StepPath :=
  {ω | trajectory ω (n + m) - trajectory ω n = (0, 0)}

lemma returnAt_eq_stepPrefix_preimage (n : ℕ) :
    returnAt n = stepPrefix n ⁻¹' {u | markovBlockDisplacement u = (0, 0)} := by
  ext ω
  simp only [returnAt, mem_ofPred_eq, mem_preimage]
  rw [trajectory_eq_markovBlockDisplacement_stepPrefix]

lemma measurableSet_returnAt_filtration (n : ℕ) :
    MeasurableSet[incrementFiltration n] (returnAt n) := by
  rw [returnAt_eq_stepPrefix_preimage, incrementFiltration_apply]
  exact ⟨_, measurableSet_eq_fun (measurable_of_countable _) measurable_const, rfl⟩

lemma measurableSet_returnAt (n : ℕ) : MeasurableSet (returnAt n) :=
  incrementFiltration.le n _ (measurableSet_returnAt_filtration n)

lemma measurableSet_firstReturnAt_filtration (n : ℕ) :
    MeasurableSet[incrementFiltration n] (firstReturnAt n) := by
  by_cases hn : 0 < n
  · have hreturn : MeasurableSet[incrementFiltration n] (returnAt n) :=
      measurableSet_returnAt_filtration n
    have hbefore : MeasurableSet[incrementFiltration n]
        (⋂ j : ℕ, ⋂ (_ : 0 < j), ⋂ (_ : j < n), (returnAt j)ᶜ) := by
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun hj ↦
          ((incrementFiltration.mono (Nat.le_of_lt hj)) _
            (measurableSet_returnAt_filtration j)).compl
    have heq : firstReturnAt n = returnAt n ∩
        (⋂ j : ℕ, ⋂ (_ : 0 < j), ⋂ (_ : j < n), (returnAt j)ᶜ) := by
      ext ω
      simp [firstReturnAt, returnAt, hn]
    rw [heq]
    exact hreturn.inter hbefore
  · have heq : firstReturnAt n = ∅ := by
      ext ω
      simp [firstReturnAt, hn]
    rw [heq]
    exact (incrementFiltration n).measurableSet_empty

lemma measurableSet_firstReturnAt (n : ℕ) : MeasurableSet (firstReturnAt n) :=
  incrementFiltration.le n _ (measurableSet_firstReturnAt_filtration n)

lemma firstReturnAt_subset_returnAt (n : ℕ) : firstReturnAt n ⊆ returnAt n := by
  intro ω hω
  exact hω.2.1

lemma firstReturnAt_pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint (firstReturnAt i) (firstReturnAt j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro ω hi hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (hj.2.2 i hi.1 hlt) hi.2.1
  · exact hij heq
  · exact (hi.2.2 j hj.1 hgt) hj.2.1

lemma firstReturnAt_exists_of_return {ω : StepPath} {n : ℕ} (hn : 0 < n)
    (hreturn : ω ∈ returnAt n) :
    ∃ k ∈ Finset.Icc 1 n, ω ∈ firstReturnAt k := by
  let k := Nat.find (show ∃ k, 0 < k ∧ trajectory ω k = (0, 0) from
    ⟨n, hn, hreturn⟩)
  have hk := Nat.find_spec (show ∃ k, 0 < k ∧ trajectory ω k = (0, 0) from
    ⟨n, hn, hreturn⟩)
  have hkn : k ≤ n := Nat.find_min' _ ⟨hn, hreturn⟩
  refine ⟨k, Finset.mem_Icc.mpr ⟨Nat.succ_le_iff.mpr hk.1, hkn⟩,
    hk.1, hk.2, ?_⟩
  intro j hjpos hjlt hjzero
  exact (Nat.not_lt_of_ge (Nat.find_min'
    (show ∃ k, 0 < k ∧ trajectory ω k = (0, 0) from ⟨n, hn, hreturn⟩)
    ⟨hjpos, hjzero⟩)) hjlt

lemma returnAt_subset_firstReturn_relative_union {n : ℕ} (hn : 0 < n) :
    returnAt n ⊆ ⋃ k ∈ Finset.Icc 1 n, firstReturnAt k ∩ relativeReturnAt k (n - k) := by
  intro ω hω
  obtain ⟨k, hk, hkfirst⟩ := firstReturnAt_exists_of_return hn hω
  rw [mem_iUnion₂]
  refine ⟨k, hk, hkfirst, ?_⟩
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  change trajectory ω (k + (n - k)) - trajectory ω k = (0, 0)
  rw [Nat.add_sub_of_le hkn, hω, hkfirst.2.1]
  change (0 : Point) = 0
  rfl

lemma isMeasurableAtStopping_firstReturnAt_const (k : ℕ) :
    IsMeasurableAtStopping (fun _ : StepPath ↦ k) (firstReturnAt k) := by
  intro n
  by_cases hnk : n = k
  · subst n
    simpa using measurableSet_firstReturnAt_filtration k
  · have heq : firstReturnAt k ∩ {ω : StepPath | k = n} = ∅ := by
      ext ω
      simp [Ne.symm hnk]
    rw [heq]
    exact (incrementFiltration n).measurableSet_empty

lemma relativeReturnAt_eq_postStoppingBlock_preimage (n m : ℕ) :
    relativeReturnAt n m =
      postStoppingBlock (fun _ : StepPath ↦ n) m ⁻¹'
        {u | markovBlockDisplacement u = (0, 0)} := by
  ext ω
  simp only [relativeReturnAt, mem_ofPred_eq, mem_preimage]
  rw [show postStoppingBlock (fun _ : StepPath ↦ n) m ω = stepBlock n m ω from rfl]
  rw [show markovBlockDisplacement (stepBlock n m ω) =
      trajectory (shiftSteps n ω) m by
        exact (trajectory_eq_markovBlockDisplacement_stepPrefix (shiftSteps n ω) m).symm]
  rw [← trajectory_add_sub_trajectory]

lemma fairBlock_zero_displacement (m : ℕ) :
    fairBlock m {u | markovBlockDisplacement u = (0, 0)} = fairSteps (returnAt m) := by
  have hset : stepBlock 0 m ⁻¹' {u | markovBlockDisplacement u = (0, 0)} =
      returnAt m := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, returnAt]
    rw [show stepBlock 0 m ω = stepPrefix m ω by ext j; simp [stepBlock, stepPrefix]]
    rw [← trajectory_eq_markovBlockDisplacement_stepPrefix]
  rw [← fairSteps_map_stepBlock 0 m]
  rw [Measure.map_apply (measurable_stepBlock 0 m)
    (measurableSet_eq_fun (measurable_of_countable _) measurable_const)]
  rw [hset]

lemma measure_firstReturnAt_inter_relativeReturnAt (k m : ℕ) :
    fairSteps (firstReturnAt k ∩ relativeReturnAt k m) =
      fairSteps (firstReturnAt k) * fairSteps (returnAt m) := by
  rw [relativeReturnAt_eq_postStoppingBlock_preimage]
  rw [strongMarkov_stoppedEvent_set (isFiniteStoppingTime_const k)
    (isMeasurableAtStopping_firstReturnAt_const k) m
    {u | markovBlockDisplacement u = (0, 0)}]
  rw [fairBlock_zero_displacement]

lemma firstReturn_relative_subset_returnAt {n k : ℕ} (hk : k ≤ n) :
    firstReturnAt k ∩ relativeReturnAt k (n - k) ⊆ returnAt n := by
  intro ω hω
  change trajectory ω n = (0, 0)
  have hrelative : trajectory ω (k + (n - k)) - trajectory ω k = (0, 0) := hω.2
  rw [Nat.add_sub_of_le hk, hω.1.2.1] at hrelative
  change trajectory ω n - (0 : Point) = 0 at hrelative
  change trajectory ω n = (0 : Point)
  simpa using hrelative

lemma returnAt_eq_firstReturn_relative_union {n : ℕ} (hn : 0 < n) :
    returnAt n = ⋃ k ∈ Finset.Icc 1 n,
      firstReturnAt k ∩ relativeReturnAt k (n - k) := by
  apply Set.Subset.antisymm (returnAt_subset_firstReturn_relative_union hn)
  rw [iUnion_subset_iff]
  intro k
  rw [iUnion_subset_iff]
  intro hk
  exact firstReturn_relative_subset_returnAt (Finset.mem_Icc.mp hk).2

lemma measurableSet_relativeReturnAt (n m : ℕ) : MeasurableSet (relativeReturnAt n m) := by
  rw [relativeReturnAt_eq_postStoppingBlock_preimage]
  exact (measurable_postStoppingBlock (isFiniteStoppingTime_const n) m)
    (measurableSet_eq_fun (measurable_of_countable _) measurable_const)

lemma measurableSet_firstReturn_inter_relative (n k : ℕ) :
    MeasurableSet (firstReturnAt k ∩ relativeReturnAt k (n - k)) :=
  (measurableSet_firstReturnAt k).inter (measurableSet_relativeReturnAt k (n - k))

lemma firstReturn_relative_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ)
      fun k ↦ firstReturnAt k ∩ relativeReturnAt k (n - k) := by
  intro i hi j hj hij
  exact (firstReturnAt_pairwise_disjoint hij).mono inter_subset_left inter_subset_left

lemma measure_returnAt_renewal {n : ℕ} (hn : 0 < n) :
    fairSteps (returnAt n) =
      ∑ k ∈ Finset.Icc 1 n,
        fairSteps (firstReturnAt k) * fairSteps (returnAt (n - k)) := by
  rw [returnAt_eq_firstReturn_relative_union hn]
  rw [measure_biUnion_finset (firstReturn_relative_pairwiseDisjoint n)
    fun k _ ↦ measurableSet_firstReturn_inter_relative n k]
  apply Finset.sum_congr rfl
  intro k hk
  exact measure_firstReturnAt_inter_relativeReturnAt k (n - k)

/-! ## The renewal inequality -/

/-- Real-valued return probabilities. -/
noncomputable def returnProbability (n : ℕ) : ℝ := (fairSteps (returnAt n)).toReal

/-- Real-valued first-return probabilities. -/
noncomputable def firstReturnProbability (n : ℕ) : ℝ :=
  (fairSteps (firstReturnAt n)).toReal

lemma returnProbability_nonneg (n : ℕ) : 0 ≤ returnProbability n :=
  ENNReal.toReal_nonneg

lemma firstReturnProbability_nonneg (n : ℕ) : 0 ≤ firstReturnProbability n :=
  ENNReal.toReal_nonneg

@[simp] lemma returnProbability_zero : returnProbability 0 = 1 := by
  have hset : returnAt 0 = Set.univ := by
    ext ω
    simp [returnAt]
  simp [returnProbability, hset]

@[simp] lemma firstReturnProbability_zero : firstReturnProbability 0 = 0 := by
  have hset : firstReturnAt 0 = ∅ := by
    ext ω
    simp [firstReturnAt]
  simp [firstReturnProbability, hset]

lemma fairSteps_returnAt_eq_simpleRandomWalk (n : ℕ) :
    fairSteps (returnAt n) = simpleRandomWalk {s | s n = (0, 0)} := by
  rw [simpleRandomWalk, Measure.map_apply measurable_trajectory
    (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)]
  congr 1

lemma not_summable_returnProbability : ¬Summable returnProbability := by
  intro h
  apply not_summable_all_simpleRandomWalk_return_probabilities
  convert h using 1
  funext n
  rw [returnProbability, fairSteps_returnAt_eq_simpleRandomWalk]

lemma summable_firstReturnProbability : Summable firstReturnProbability := by
  exact summable_measure_toReal measurableSet_firstReturnAt firstReturnAt_pairwise_disjoint

lemma returnProbability_le_renewal_sum {n : ℕ} (hn : 0 < n) :
    returnProbability n ≤
      ∑ k ∈ Finset.Icc 1 n, firstReturnProbability k * returnProbability (n - k) := by
  have hmeasure : fairSteps (returnAt n) ≤
      ∑ k ∈ Finset.Icc 1 n,
        fairSteps (firstReturnAt k ∩ relativeReturnAt k (n - k)) :=
    (measure_mono (returnAt_subset_firstReturn_relative_union hn)).trans
      (measure_biUnion_finset_le (μ := fairSteps) (Finset.Icc 1 n)
        fun k ↦ firstReturnAt k ∩ relativeReturnAt k (n - k))
  calc
    returnProbability n = (fairSteps (returnAt n)).toReal := rfl
    _ ≤ (∑ k ∈ Finset.Icc 1 n,
        fairSteps (firstReturnAt k ∩ relativeReturnAt k (n - k))).toReal := by
      apply ENNReal.toReal_mono
      · exact ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
      · exact hmeasure
    _ = ∑ k ∈ Finset.Icc 1 n,
        firstReturnProbability k * returnProbability (n - k) := by
      rw [ENNReal.toReal_sum]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [measure_firstReturnAt_inter_relativeReturnAt, ENNReal.toReal_mul]
        rfl
      · intro k hk
        exact measure_ne_top _ _

lemma returnProbability_le_renewal_range (n : ℕ) :
    returnProbability (n + 1) ≤
      ∑ k ∈ Finset.range (n + 1),
        firstReturnProbability (k + 1) * returnProbability (n - k) := by
  exact renewal_range_of_Icc firstReturnProbability returnProbability
    (fun m hm ↦ returnProbability_le_renewal_sum hm) n

lemma one_le_tsum_firstReturnProbability :
    1 ≤ ∑' n, firstReturnProbability n := by
  exact one_le_tsum_of_not_summable_renewal firstReturnProbability returnProbability
    firstReturnProbability_nonneg returnProbability_nonneg returnProbability_zero
    returnProbability_le_renewal_range summable_firstReturnProbability
    not_summable_returnProbability

lemma tsum_firstReturnProbability_le_one :
    (∑' n, firstReturnProbability n) ≤ 1 := by
  have hmeasure : (∑' n, fairSteps (firstReturnAt n)) ≤ 1 := by
    rw [← measure_iUnion firstReturnAt_pairwise_disjoint measurableSet_firstReturnAt]
    exact prob_le_one
  calc
    (∑' n, firstReturnProbability n) =
        (∑' n, fairSteps (firstReturnAt n)).toReal := by
      rw [ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top fairSteps (firstReturnAt n)]
      rfl
    _ ≤ (1 : ℝ≥0∞).toReal := by
      apply ENNReal.toReal_mono
      · exact ENNReal.one_ne_top
      · exact hmeasure
    _ = 1 := by simp

theorem tsum_firstReturnProbability_eq_one :
    (∑' n, firstReturnProbability n) = 1 :=
  le_antisymm tsum_firstReturnProbability_le_one one_le_tsum_firstReturnProbability

/-! ## Probability-one recurrence -/

/-- The walk returns to the origin at some strictly positive time. -/
def positiveReturnEvent : Set StepPath :=
  {ω | ∃ n, 0 < n ∧ trajectory ω n = (0, 0)}

/-- The walk returns to the origin infinitely often. -/
def infiniteReturnEvent : Set StepPath :=
  {ω | ∃ᶠ n in atTop, trajectory ω n = (0, 0)}

/-- Time `m` is the final visit to the origin. -/
def lastReturnEvent (m : ℕ) : Set StepPath :=
  {ω | trajectory ω m = (0, 0) ∧
    ∀ k, 0 < k → trajectory ω (m + k) ≠ (0, 0)}

lemma positiveReturnEvent_eq_iUnion_firstReturnAt :
    positiveReturnEvent = ⋃ n, firstReturnAt n := by
  ext ω
  simp only [positiveReturnEvent, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨n, hn, hreturn⟩
    obtain ⟨k, hk, hkfirst⟩ :=
      firstReturnAt_exists_of_return hn (show ω ∈ returnAt n from hreturn)
    exact ⟨k, hkfirst⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.1, hn.2.1⟩

lemma measurableSet_positiveReturnEvent : MeasurableSet positiveReturnEvent := by
  rw [positiveReturnEvent_eq_iUnion_firstReturnAt]
  exact MeasurableSet.iUnion measurableSet_firstReturnAt

theorem fairSteps_positiveReturnEvent : fairSteps positiveReturnEvent = 1 := by
  apply (ENNReal.toReal_eq_one_iff _).mp
  rw [positiveReturnEvent_eq_iUnion_firstReturnAt]
  rw [measure_iUnion firstReturnAt_pairwise_disjoint measurableSet_firstReturnAt]
  rw [ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top fairSteps (firstReturnAt n)]
  exact tsum_firstReturnProbability_eq_one

lemma measurableSet_infiniteReturnEvent : MeasurableSet infiniteReturnEvent := by
  rw [infiniteReturnEvent, show
    {ω : StepPath | ∃ᶠ n in atTop, trajectory ω n = (0, 0)} =
      limsup (fun n ↦ returnAt n) atTop by
        ext ω
        change (∃ᶠ n in atTop, trajectory ω n = (0, 0)) ↔
          ω ∈ limsup (fun n ↦ returnAt n) atTop
        simpa only [returnAt, mem_ofPred_eq] using
          (mem_limsup_iff_frequently_mem
            (s := fun n ↦ returnAt n) (𝓕 := atTop) (a := ω)).symm]
  exact MeasurableSet.measurableSet_limsup measurableSet_returnAt

lemma not_infiniteReturnEvent_subset_iUnion_lastReturnEvent :
    infiniteReturnEventᶜ ⊆ ⋃ m, lastReturnEvent m := by
  intro ω hω
  have hnot : ¬ ∃ᶠ n in atTop, trajectory ω n = (0, 0) := by
    simpa [infiniteReturnEvent] using hω
  have hev : ∀ᶠ n in atTop, trajectory ω n ≠ (0, 0) :=
    (not_frequently).mp hnot
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hNpos : 0 < N := by
    by_contra h
    have hNzero : N = 0 := Nat.eq_zero_of_not_pos h
    have hcontra := hN 0 (by simp [hNzero])
    exact hcontra (trajectory_zero ω)
  let R : Finset ℕ := (Finset.range N).filter fun n ↦ trajectory ω n = (0, 0)
  have hR : R.Nonempty := by
    refine ⟨0, ?_⟩
    simp [R, hNpos, trajectory_zero]
  let m : ℕ := R.max' hR
  have hmR : m ∈ R := Finset.max'_mem R hR
  have hmReturn : trajectory ω m = (0, 0) := (Finset.mem_filter.mp hmR).2
  refine mem_iUnion.mpr ⟨m, hmReturn, ?_⟩
  intro k hk hmkReturn
  by_cases hmkN : m + k < N
  · have hmkR : m + k ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmkN, hmkReturn⟩
    have hle : m + k ≤ m := Finset.le_max' R (m + k) hmkR
    omega
  · exact hN (m + k) (Nat.le_of_not_gt hmkN) hmkReturn

lemma lastReturnEvent_subset_shift_noPositiveReturn (m : ℕ) :
    lastReturnEvent m ⊆ shiftSteps m ⁻¹' positiveReturnEventᶜ := by
  intro ω hω
  rw [mem_preimage, mem_compl_iff]
  intro htail
  obtain ⟨k, hk, hkzero⟩ := htail
  apply hω.2 k hk
  have hadd := trajectory_add_sub_trajectory ω m k
  rw [hω.1] at hadd
  change trajectory ω (m + k) - (0 : Point) =
    trajectory (shiftSteps m ω) k at hadd
  simpa only [sub_zero] using hadd.trans hkzero

theorem fairSteps_infinite_returns :
    ∀ᵐ ω ∂fairSteps, ∃ᶠ n in atTop, trajectory ω n = (0, 0) := by
  have hnoReturn : fairSteps positiveReturnEventᶜ = 0 := by
    rw [measure_compl measurableSet_positiveReturnEvent
      (measure_ne_top fairSteps positiveReturnEvent), fairSteps_positiveReturnEvent, measure_univ]
    norm_num
  have hlast : ∀ m, fairSteps (lastReturnEvent m) = 0 := by
    intro m
    apply measure_mono_null (lastReturnEvent_subset_shift_noPositiveReturn m)
    rw [← Measure.map_apply (measurable_shiftSteps m)
      measurableSet_positiveReturnEvent.compl, fairSteps_map_shiftSteps, hnoReturn]
  have hcompl : fairSteps infiniteReturnEventᶜ = 0 := by
    apply le_zero_iff.mp
    calc
      fairSteps infiniteReturnEventᶜ ≤ fairSteps (⋃ m, lastReturnEvent m) :=
        measure_mono not_infiniteReturnEvent_subset_iUnion_lastReturnEvent
      _ = 0 := measure_iUnion_null hlast
  rw [ae_iff]
  change fairSteps infiniteReturnEventᶜ = 0
  exact hcompl

/-! ## Divergence of the maximal local time -/

lemma localTime_eq_sum_indicator (s : WalkPath) (n : ℕ) (x : Point) :
    localTime s n x = ∑ k ∈ Finset.range (n + 1), if s k = x then 1 else 0 := by
  rw [localTime, localTimePrefix, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ if s k = x then 1 else 0) (n + 1)

lemma rec_localTime_succ (s : WalkPath) (n : ℕ) (x : Point) :
    localTime s (n + 1) x = localTime s n x + if s (n + 1) = x then 1 else 0 := by
  calc
    localTime s (n + 1) x =
        ∑ k ∈ Finset.range (n + 2), if s k = x then 1 else 0 := by
      simpa [Nat.add_assoc] using localTime_eq_sum_indicator s (n + 1) x
    _ = (∑ k ∈ Finset.range (n + 1), if s k = x then 1 else 0) +
        if s (n + 1) = x then 1 else 0 := by
      exact Finset.sum_range_succ _ _
    _ = localTime s n x + if s (n + 1) = x then 1 else 0 := by
      rw [localTime_eq_sum_indicator]

lemma localTime_le_succ (s : WalkPath) (n : ℕ) (x : Point) :
    localTime s n x ≤ localTime s (n + 1) x := by
  rw [rec_localTime_succ]
  omega

lemma monotone_localTime (s : WalkPath) (x : Point) :
    Monotone fun n ↦ localTime s n x :=
  monotone_nat_of_le_succ fun n ↦ localTime_le_succ s n x

lemma localTime_eq_card_filter_range (s : WalkPath) (n : ℕ) (x : Point) :
    localTime s n x = ((Finset.range (n + 1)).filter (fun k ↦ s k = x)).card := by
  rw [localTime_eq_sum_indicator, Finset.card_filter]

lemma tendsto_localTime_atTop_of_frequently (s : WalkPath) (x : Point)
    (hrec : ∃ᶠ n in atTop, s n = x) :
    Tendsto (fun n ↦ localTime s n x) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hinf : Set.Infinite {n : ℕ | s n = x} :=
    Nat.frequently_atTop_iff_infinite.mp hrec
  obtain ⟨t, ht, htcard⟩ := hinf.exists_subset_card_eq b
  obtain ⟨N, htN⟩ := Finset.exists_nat_subset_range t
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [localTime_eq_card_filter_range, ← htcard]
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_filter]
  exact ⟨Finset.range_mono (hn.trans (Nat.le_succ n)) (htN hk), ht hk⟩

lemma eventually_mem_visitedSites_of_frequently (s : WalkPath) (x : Point)
    (hrec : ∃ᶠ n in atTop, s n = x) :
    ∀ᶠ n in atTop, x ∈ visitedSites s n := by
  obtain ⟨k, hk⟩ := hrec.exists
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [visitedSites, mem_visitedPrefix_iff]
  exact ⟨⟨k, Nat.lt_succ_of_le hn⟩, hk⟩

lemma rec_localTime_le_maxLocalTime (s : WalkPath) (n : ℕ) (x : Point)
    (hx : x ∈ visitedSites s n) :
    localTime s n x ≤ maxLocalTime s n :=
  localTimePrefix_le_maxLocalTimePrefix (pathPrefix s n) hx

lemma tendsto_maxLocalTime_atTop_of_frequently (s : WalkPath) (x : Point)
    (hrec : ∃ᶠ n in atTop, s n = x) :
    Tendsto (maxLocalTime s) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hlocal := tendsto_atTop.mp (tendsto_localTime_atTop_of_frequently s x hrec) b
  filter_upwards [hlocal, eventually_mem_visitedSites_of_frequently s x hrec]
    with n hbn hxn
  exact hbn.trans (rec_localTime_le_maxLocalTime s n x hxn)

lemma measurable_maxLocalTime (n : ℕ) :
    Measurable fun s : WalkPath ↦ maxLocalTime s n := by
  exact (measurable_of_countable
    (fun u : Fin (n + 1) → Point ↦ maxLocalTimePrefix u)).comp (measurable_pathPrefix n)

lemma measurableSet_tendsto_maxLocalTime :
    MeasurableSet {s : WalkPath | Tendsto (maxLocalTime s) atTop atTop} := by
  let E : Set WalkPath :=
    ⋂ b : ℕ, ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n},
      {s : WalkPath | b ≤ maxLocalTime s n}
  have hset : {s : WalkPath | Tendsto (maxLocalTime s) atTop atTop} = E := by
    ext s
    simp only [Set.mem_ofPred_eq, E, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hs b
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hs b)
      exact ⟨N, fun n ↦ hN n n.property⟩
    · intro hs
      rw [tendsto_atTop]
      intro b
      obtain ⟨N, hN⟩ := hs b
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN ⟨n, hn⟩⟩
  rw [hset]
  exact MeasurableSet.iInter fun b ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦
      measurableSet_le measurable_const (measurable_maxLocalTime n)

/-- Planar simple random walk has maximal local time tending to infinity almost surely. -/
theorem simpleRandomWalk_maxLocalTime_tendsto :
    ∀ᵐ s ∂simpleRandomWalk, Tendsto (maxLocalTime s) atTop atTop := by
  rw [simpleRandomWalk, ae_map_iff measurable_trajectory.aemeasurable
    measurableSet_tendsto_maxLocalTime]
  filter_upwards [fairSteps_infinite_returns] with ω hω
  exact tendsto_maxLocalTime_atTop_of_frequently (trajectory ω) (0, 0) hω

/-- Alias exposing the recurrence bridge in the name used by the main HLOZ development. -/
theorem ae_maxLocalTime_tendsto_atTop :
    ∀ᵐ s ∂simpleRandomWalk, Tendsto (maxLocalTime s) atTop atTop :=
  simpleRandomWalk_maxLocalTime_tendsto

end H3Walk

end


-- Adapted from StrongMarkovWithTop.lean in the cited public development.
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace H3Walk

variable {τ : StepPath → WithTop ℕ} {A : Set StepPath}

/-! ## Deterministic truncation -/

/-- The natural-valued clock obtained by replacing `τ` by `min τ N` and
removing the (now impossible) value `⊤`. -/
def truncateStoppingTime (τ : StepPath → WithTop ℕ) (N : ℕ) : StepPath → ℕ :=
  fun ω ↦ (min (τ ω) (N : WithTop ℕ)).untop
    ((min_le_right (τ ω) (N : WithTop ℕ)).trans_lt (WithTop.coe_lt_top N)).ne

@[simp] theorem coe_truncateStoppingTime (τ : StepPath → WithTop ℕ) (N : ℕ)
    (ω : StepPath) :
    (truncateStoppingTime τ N ω : WithTop ℕ) = min (τ ω) N := by
  exact WithTop.coe_untop _ _

/-- Truncating a `WithTop` stopping time produces a finite stopping time. -/
theorem isFiniteStoppingTime_truncate
    (hτ : IsStoppingTime incrementFiltration τ) (N : ℕ) :
    IsFiniteStoppingTime (truncateStoppingTime τ N) := by
  change IsStoppingTime incrementFiltration
    (fun ω ↦ (truncateStoppingTime τ N ω : WithTop ℕ))
  intro n
  change MeasurableSet[incrementFiltration n]
    {ω | (truncateStoppingTime τ N ω : WithTop ℕ) ≤ (n : WithTop ℕ)}
  by_cases hNn : N ≤ n
  · have hall : {ω : StepPath | (truncateStoppingTime τ N ω : WithTop ℕ) ≤ n} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [coe_truncateStoppingTime]
      exact (min_le_right (τ ω) N).trans (by exact_mod_cast hNn)
    rw [hall]
    exact MeasurableSet.univ
  · have heq : {ω : StepPath | (truncateStoppingTime τ N ω : WithTop ℕ) ≤ n} =
        {ω | τ ω ≤ n} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, coe_truncateStoppingTime]
      simp only [min_le_iff]
      norm_cast
      simp [hNn]
    rw [heq]
    exact hτ n

@[simp] theorem truncateStoppingTime_eq_of_le {N : ℕ} {ω : StepPath}
    (hτN : τ ω ≤ N) :
    (truncateStoppingTime τ N ω : WithTop ℕ) = τ ω := by
  rw [coe_truncateStoppingTime, min_eq_left hτN]

/-! ## Events observable at an extended stopping time -/

/-- Concrete atomwise form of measurability at a possibly-infinite stopping
time.  The value-`n` part must be observable from the first `n` increments.
No condition at `⊤` is needed for a theorem restricted to `{τ < ⊤}`. -/
def IsMeasurableAtWithTopStopping (τ : StepPath → WithTop ℕ)
    (A : Set StepPath) : Prop :=
  ∀ n, MeasurableSet[incrementFiltration n] (A ∩ {ω | τ ω = n})

/-- Mathlib's stopped sigma-algebra implies the atomwise formulation used in
this file. -/
theorem isMeasurableAtWithTopStopping_of_measurableSet_stopping
    (hτ : IsStoppingTime incrementFiltration τ)
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    IsMeasurableAtWithTopStopping τ A := by
  intro n
  exact (hτ.measurableSet_inter_eq_iff A n).mp
    (hA.inter (hτ.measurableSet_eq' n))

/-! ## Future blocks and bounded stopped events -/

/-- The first `k` increments after a `WithTop ℕ` clock.  Its value on
`{τ = ⊤}` is deliberately arbitrary (the default time is zero); every theorem
below either restricts to `{τ < ⊤}` or assumes this exceptional event is null. -/
def postWithTopStoppingBlock (τ : StepPath → WithTop ℕ) (k : ℕ)
    (ω : StepPath) : Fin k → Direction :=
  fun j ↦ ω ((τ ω).untopD 0 + j)

private theorem postWithTopStoppingBlock_eq_truncate_of_le (N k : ℕ)
    {ω : StepPath} (hτN : τ ω ≤ N) :
    postWithTopStoppingBlock τ k ω =
      postStoppingBlock (truncateStoppingTime τ N) k ω := by
  cases h : τ ω with
  | top => simp [h] at hτN
  | coe n =>
      have hnN : n ≤ N := WithTop.coe_le_coe.mp (h ▸ hτN)
      have htrunc : truncateStoppingTime τ N ω = n := by
        apply WithTop.coe_injective
        calc
          (truncateStoppingTime τ N ω : WithTop ℕ) = min (τ ω) N :=
            coe_truncateStoppingTime τ N ω
          _ = min (n : WithTop ℕ) N :=
            congrArg (fun q : WithTop ℕ ↦ min q (N : WithTop ℕ)) h
          _ = n := by simp [hnN]
      funext j
      simp only [postWithTopStoppingBlock, postStoppingBlock, h, htrunc]
      rw [WithTop.untopD_coe]

/-- Restricting an event observable at `τ` to `{τ ≤ N}` makes it observable
at the natural-valued truncated clock. -/
theorem isMeasurableAtStopping_inter_le_truncate
    (hA : IsMeasurableAtWithTopStopping τ A) (N : ℕ) :
    IsMeasurableAtStopping (truncateStoppingTime τ N)
      (A ∩ {ω | τ ω ≤ N}) := by
  intro n
  by_cases hnN : n ≤ N
  · have heq :
        (A ∩ {ω | τ ω ≤ N}) ∩ {ω | truncateStoppingTime τ N ω = n} =
          A ∩ {ω | τ ω = n} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hωA, hτN⟩, htrunc⟩
        refine ⟨hωA, ?_⟩
        have hcoetrunc := congrArg (fun q : ℕ ↦ (q : WithTop ℕ)) htrunc
        rw [coe_truncateStoppingTime, min_eq_left hτN] at hcoetrunc
        exact hcoetrunc
      · rintro ⟨hωA, hτn⟩
        have hτN : τ ω ≤ (N : WithTop ℕ) := by
          rw [hτn]
          exact_mod_cast hnN
        refine ⟨⟨hωA, hτN⟩, ?_⟩
        apply WithTop.coe_injective
        calc
          (truncateStoppingTime τ N ω : WithTop ℕ) = min (τ ω) N :=
            coe_truncateStoppingTime τ N ω
          _ = τ ω := min_eq_left hτN
          _ = n := hτn
    rw [heq]
    exact hA n
  · have heq :
        (A ∩ {ω | τ ω ≤ N}) ∩ {ω | truncateStoppingTime τ N ω = n} =
          ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨⟨_, _⟩, htrunc⟩
        have htrunc_le : truncateStoppingTime τ N ω ≤ N := by
          apply WithTop.coe_le_coe.mp
          calc
            (truncateStoppingTime τ N ω : WithTop ℕ) = min (τ ω) N :=
              coe_truncateStoppingTime τ N ω
            _ ≤ N := min_le_right _ _
        exact hnN (htrunc ▸ htrunc_le)
      · exact False.elim
    rw [heq]
    exact @MeasurableSet.empty StepPath (incrementFiltration n)

/-- Strong Markov factorization on the bounded finite-value event `{τ ≤ N}`.
This is exactly the finite theorem after deterministic truncation. -/
theorem strongMarkov_withTop_bounded
    (hτ : IsStoppingTime incrementFiltration τ)
    (hA : IsMeasurableAtWithTopStopping τ A) (N k : ℕ)
    (C : Set (Fin k → Direction)) :
    fairSteps ((A ∩ {ω | τ ω ≤ N}) ∩ postWithTopStoppingBlock τ k ⁻¹' C) =
      fairSteps (A ∩ {ω | τ ω ≤ N}) * fairBlock k C := by
  have heq :
      (A ∩ {ω | τ ω ≤ N}) ∩ postWithTopStoppingBlock τ k ⁻¹' C =
        (A ∩ {ω | τ ω ≤ N}) ∩
          postStoppingBlock (truncateStoppingTime τ N) k ⁻¹' C := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hω, hblock⟩
      exact ⟨hω,
        (postWithTopStoppingBlock_eq_truncate_of_le N k hω.2) ▸ hblock⟩
    · rintro ⟨hω, hblock⟩
      exact ⟨hω,
        (postWithTopStoppingBlock_eq_truncate_of_le N k hω.2).symm ▸ hblock⟩
  rw [heq]
  exact strongMarkov_stoppedEvent_set
    (isFiniteStoppingTime_truncate hτ N)
    (isMeasurableAtStopping_inter_le_truncate hA N) k C

/-! ## Exhaustion of the finite-value event -/

/-- **Strong Markov factorization for a possibly infinite clock.**  The
factorization is exact after intersecting the stopped-past event with the
finite-value event `{τ < ⊤}`. -/
theorem strongMarkov_withTop_finiteEvent
    (hτ : IsStoppingTime incrementFiltration τ)
    (hA : IsMeasurableAtWithTopStopping τ A) (k : ℕ)
    (C : Set (Fin k → Direction)) :
    fairSteps ((A ∩ {ω | τ ω < ⊤}) ∩ postWithTopStoppingBlock τ k ⁻¹' C) =
      fairSteps (A ∩ {ω | τ ω < ⊤}) * fairBlock k C := by
  let B : ℕ → Set StepPath := fun N ↦ A ∩ {ω | τ ω ≤ N}
  let D : ℕ → Set StepPath := fun N ↦ B N ∩ postWithTopStoppingBlock τ k ⁻¹' C
  have hBmono : Monotone B := by
    intro n m hnm ω hω
    exact ⟨hω.1, hω.2.trans (WithTop.coe_le_coe.mpr hnm)⟩
  have hDmono : Monotone D := by
    intro n m hnm ω hω
    exact ⟨hBmono hnm hω.1, hω.2⟩
  have hBunion : (⋃ N, B N) = A ∩ {ω | τ ω < ⊤} := by
    ext ω
    simp only [Set.mem_iUnion, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨N, hωA, hτN⟩
      exact ⟨hωA, hτN.trans_lt (WithTop.coe_lt_top N)⟩
    · rintro ⟨hωA, hτfinite⟩
      have hne : τ ω ≠ ⊤ := WithTop.lt_top_iff_ne_top.mp hτfinite
      lift τ ω to ℕ using hne with n hn
      exact ⟨n, hωA, le_rfl⟩
  have hDunion :
      (⋃ N, D N) =
        (A ∩ {ω | τ ω < ⊤}) ∩ postWithTopStoppingBlock τ k ⁻¹' C := by
    calc
      (⋃ N, D N) = (⋃ N, B N) ∩ postWithTopStoppingBlock τ k ⁻¹' C := by
        exact (Set.iUnion_inter (postWithTopStoppingBlock τ k ⁻¹' C) B).symm
      _ = (A ∩ {ω | τ ω < ⊤}) ∩ postWithTopStoppingBlock τ k ⁻¹' C := by
        rw [hBunion]
  have hfactor (N : ℕ) :
      fairSteps (D N) = fairSteps (B N) * fairBlock k C := by
    exact strongMarkov_withTop_bounded hτ hA N k C
  calc
    fairSteps ((A ∩ {ω | τ ω < ⊤}) ∩ postWithTopStoppingBlock τ k ⁻¹' C) =
        fairSteps (⋃ N, D N) := congrArg fairSteps hDunion.symm
    _ = ⨆ N, fairSteps (D N) := hDmono.measure_iUnion
    _ = ⨆ N, fairSteps (B N) * fairBlock k C := by
      congr 1
      funext N
      exact hfactor N
    _ = (⨆ N, fairSteps (B N)) * fairBlock k C :=
      (ENNReal.iSup_mul (fun N ↦ fairSteps (B N)) (fairBlock k C)).symm
    _ = fairSteps (⋃ N, B N) * fairBlock k C := by
      rw [hBmono.measure_iUnion]
    _ = fairSteps (A ∩ {ω | τ ω < ⊤}) * fairBlock k C := by
      rw [hBunion]

/-- Version of `strongMarkov_withTop_finiteEvent` whose measurability
hypothesis is stated using Mathlib's stopped sigma-algebra. -/
theorem strongMarkov_withTop_finiteEvent_of_measurableSet_stopping
    (hτ : IsStoppingTime incrementFiltration τ)
    (hA : MeasurableSet[hτ.measurableSpace] A) (k : ℕ)
    (C : Set (Fin k → Direction)) :
    fairSteps ((A ∩ {ω | τ ω < ⊤}) ∩ postWithTopStoppingBlock τ k ⁻¹' C) =
      fairSteps (A ∩ {ω | τ ω < ⊤}) * fairBlock k C :=
  strongMarkov_withTop_finiteEvent hτ
    (isMeasurableAtWithTopStopping_of_measurableSet_stopping hτ hA) k C

/-- The finite-value event itself factors from every finite future block. -/
theorem strongMarkov_withTop_finiteEvent_univ
    (hτ : IsStoppingTime incrementFiltration τ) (k : ℕ)
    (C : Set (Fin k → Direction)) :
    fairSteps ({ω | τ ω < ⊤} ∩ postWithTopStoppingBlock τ k ⁻¹' C) =
      fairSteps {ω | τ ω < ⊤} * fairBlock k C := by
  have hU : IsMeasurableAtWithTopStopping τ (Set.univ : Set StepPath) := by
    intro n
    simpa using hτ.measurableSet_eq n
  simpa using
    (strongMarkov_withTop_finiteEvent (τ := τ) (A := Set.univ) hτ hU k C)

/-! ## Almost-surely finite clocks -/

/-- If the stopping time is almost surely finite, the exceptional
`{τ = ⊤}` part can be removed from both sides of the exact finite-event
factorization. -/
theorem strongMarkov_withTop_of_ae_finite
    (hτ : IsStoppingTime incrementFiltration τ)
    (hA : IsMeasurableAtWithTopStopping τ A)
    (hfinite : ∀ᵐ ω ∂fairSteps, τ ω < ⊤) (k : ℕ)
    (C : Set (Fin k → Direction)) :
    fairSteps (A ∩ postWithTopStoppingBlock τ k ⁻¹' C) =
      fairSteps A * fairBlock k C := by
  have hAeq : (A : Set StepPath) =ᵐ[fairSteps]
      (A ∩ {ω | τ ω < ⊤} : Set StepPath) := by
    filter_upwards [hfinite] with ω hω
    exact propext (and_iff_left hω).symm
  have hleft :
      (A ∩ postWithTopStoppingBlock τ k ⁻¹' C : Set StepPath) =ᵐ[fairSteps]
        ((A ∩ {ω | τ ω < ⊤}) ∩
          postWithTopStoppingBlock τ k ⁻¹' C : Set StepPath) :=
    hAeq.inter (ae_eq_refl _)
  rw [measure_congr hleft,
    strongMarkov_withTop_finiteEvent hτ hA k C,
    measure_congr hAeq]

/-- Almost-surely finite specialization with a Mathlib stopped-sigma-algebra
hypothesis for the past event. -/
theorem strongMarkov_withTop_of_ae_finite_of_measurableSet_stopping
    (hτ : IsStoppingTime incrementFiltration τ)
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (hfinite : ∀ᵐ ω ∂fairSteps, τ ω < ⊤) (k : ℕ)
    (C : Set (Fin k → Direction)) :
    fairSteps (A ∩ postWithTopStoppingBlock τ k ⁻¹' C) =
      fairSteps A * fairBlock k C :=
  strongMarkov_withTop_of_ae_finite hτ
    (isMeasurableAtWithTopStopping_of_measurableSet_stopping hτ hA)
    hfinite k C

/-- At an almost surely finite `WithTop ℕ` stopping time, a finite future
block has exactly its fresh product law. -/
theorem fairSteps_postWithTopStoppingBlock_of_ae_finite
    (hτ : IsStoppingTime incrementFiltration τ)
    (hfinite : ∀ᵐ ω ∂fairSteps, τ ω < ⊤) (k : ℕ)
    (C : Set (Fin k → Direction)) :
    fairSteps (postWithTopStoppingBlock τ k ⁻¹' C) = fairBlock k C := by
  have hU : IsMeasurableAtWithTopStopping τ (Set.univ : Set StepPath) := by
    intro n
    simpa using hτ.measurableSet_eq n
  simpa using
    (strongMarkov_withTop_of_ae_finite (τ := τ) (A := Set.univ)
      hτ hU hfinite k C)

end H3Walk

end


-- Adapted from PlanarPotential.lean in the cited public development.
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace H3Walk

namespace PlanarPotential

lemma directionVector_injective : Function.Injective directionVector := by
  intro d e h
  fin_cases d <;> fin_cases e <;> simp_all [directionVector]

/-- The walk started from `a` and driven by `ω`. -/
def trajectoryFrom (a : Point) (ω : StepPath) (n : ℕ) : Point :=
  a + trajectory ω n

@[simp] lemma trajectoryFrom_zero (a : Point) (ω : StepPath) :
    trajectoryFrom a ω 0 = a := by simp [trajectoryFrom]

lemma trajectoryFrom_succ (a : Point) (ω : StepPath) (n : ℕ) :
    trajectoryFrom a ω (n + 1) = trajectoryFrom a ω n + directionVector (ω n) := by
  rw [trajectoryFrom, trajectoryFrom, trajectory_succ]
  abel

lemma trajectoryFrom_eq_add_trajectory (a : Point) (ω : StepPath) (n : ℕ) :
    trajectoryFrom a ω n = a + trajectory ω n := by
  rfl

lemma measurable_trajectoryFrom (a : Point) : Measurable (trajectoryFrom a) := by
  apply measurable_pi_lambda
  intro n
  change Measurable fun ω : StepPath ↦
    (a.1 + (trajectory ω n).1, a.2 + (trajectory ω n).2)
  have htraj : Measurable (fun ω : StepPath ↦ trajectory ω n) :=
    (measurable_pi_apply n).comp measurable_trajectory
  exact (measurable_const.add htraj.fst).prodMk (measurable_const.add htraj.snd)

/-- The law of planar simple random walk started from `a`. -/
noncomputable def simpleRandomWalkFrom (a : Point) : Measure WalkPath :=
  fairSteps.map (trajectoryFrom a)

noncomputable instance (a : Point) : IsProbabilityMeasure (simpleRandomWalkFrom a) := by
  unfold simpleRandomWalkFrom
  exact Measure.isProbabilityMeasure_map (measurable_trajectoryFrom a).aemeasurable

/-! ## Exact finite-prefix probabilities -/

/-- The event that the first `n` increments agree with `ω₀`. -/
def stepCylinder (ω₀ : StepPath) (n : ℕ) : Set StepPath :=
  Set.pi (Finset.range n) fun j ↦ {ω₀ j}

lemma measurableSet_stepCylinder (ω₀ : StepPath) (n : ℕ) :
    MeasurableSet (stepCylinder ω₀ n) := by
  exact MeasurableSet.pi (Finset.range n).countable_toSet fun _ _ ↦ MeasurableSet.singleton _

lemma mem_stepCylinder_iff (ω ω₀ : StepPath) (n : ℕ) :
    ω ∈ stepCylinder ω₀ n ↔ ∀ j < n, ω j = ω₀ j := by
  simp [stepCylinder]

/-- Every prescribed length-`n` increment word has probability exactly `4⁻ⁿ`. -/
theorem fairSteps_stepCylinder (ω₀ : StepPath) (n : ℕ) :
    fairSteps (stepCylinder ω₀ n) = (4 : ℝ≥0∞)⁻¹ ^ n := by
  rw [fairSteps, stepCylinder, Measure.infinitePi_pi]
  · simp [fairStep_singleton]
  · intro i hi
    exact MeasurableSet.singleton _

/-- The event that a path agrees with `s₀` through time `n`, inclusive. -/
def walkCylinder (s₀ : WalkPath) (n : ℕ) : Set WalkPath :=
  Set.pi (Finset.range (n + 1)) fun j ↦ {s₀ j}

lemma measurableSet_walkCylinder (s₀ : WalkPath) (n : ℕ) :
    MeasurableSet (walkCylinder s₀ n) := by
  exact MeasurableSet.pi (Finset.range (n + 1)).countable_toSet
    fun _ _ ↦ MeasurableSet.singleton _

lemma mem_walkCylinder_iff (s s₀ : WalkPath) (n : ℕ) :
    s ∈ walkCylinder s₀ n ↔ ∀ j ≤ n, s j = s₀ j := by
  simp only [walkCylinder, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro h j hj
    exact h j (Nat.lt_succ_iff.mpr hj)
  · intro h j hj
    exact h j (Nat.le_of_lt_succ hj)

lemma trajectory_mem_walkCylinder_iff (ω ω₀ : StepPath) (n : ℕ) :
    trajectory ω ∈ walkCylinder (trajectory ω₀) n ↔ ω ∈ stepCylinder ω₀ n := by
  rw [mem_walkCylinder_iff, mem_stepCylinder_iff]
  constructor
  · intro h j hj
    have hsucc := h (j + 1) (Nat.succ_le_iff.mpr hj)
    have hprev := h j (Nat.le_trans (Nat.le_succ j) (Nat.succ_le_iff.mpr hj))
    rw [trajectory_succ, trajectory_succ, hprev] at hsucc
    exact directionVector_injective (add_left_cancel hsucc)
  · intro h j hj
    rw [trajectory]
    apply Finset.sum_congr rfl
    intro k hk
    rw [h k ((Finset.mem_range.mp hk).trans_le hj)]

/-- Every admissible walk prefix of length `n` has probability exactly `4⁻ⁿ`. -/
theorem simpleRandomWalk_walkCylinder (ω₀ : StepPath) (n : ℕ) :
    simpleRandomWalk (walkCylinder (trajectory ω₀) n) = (4 : ℝ≥0∞)⁻¹ ^ n := by
  rw [simpleRandomWalk, Measure.map_apply measurable_trajectory
    (measurableSet_walkCylinder (trajectory ω₀) n)]
  have heq : trajectory ⁻¹' walkCylinder (trajectory ω₀) n = stepCylinder ω₀ n := by
    ext ω
    exact trajectory_mem_walkCylinder_iff ω ω₀ n
  rw [heq, fairSteps_stepCylinder]

/-! ## Translation and reflection symmetry -/

/-- Translate every point of a path by `a`. -/
def translatePath (a : Point) (s : WalkPath) : WalkPath := fun n ↦ a + s n

lemma measurable_translatePath (a : Point) : Measurable (translatePath a) := by
  apply measurable_pi_lambda
  intro n
  change Measurable fun s : WalkPath ↦ (a.1 + (s n).1, a.2 + (s n).2)
  have heval : Measurable (fun s : WalkPath ↦ s n) := measurable_pi_apply n
  exact (measurable_const.add heval.fst).prodMk (measurable_const.add heval.snd)

lemma translatePath_trajectory (a : Point) (ω : StepPath) :
    translatePath a (trajectory ω) = trajectoryFrom a ω := by
  funext n
  exact (trajectoryFrom_eq_add_trajectory a ω n).symm

/-- Starting at `a` is precisely translating the origin-started path law by `a`. -/
theorem simpleRandomWalkFrom_eq_map_translatePath (a : Point) :
    simpleRandomWalkFrom a = simpleRandomWalk.map (translatePath a) := by
  rw [simpleRandomWalkFrom, simpleRandomWalk,
    Measure.map_map (measurable_translatePath a) measurable_trajectory]
  congr 1

/-- Reverse each of the four increments. -/
def reverseDirection : Direction → Direction := ![1, 0, 3, 2]

@[simp] lemma reverseDirection_involutive : Function.Involutive reverseDirection := by
  intro d
  fin_cases d <;> rfl

lemma reverseDirection_bijective : Function.Bijective reverseDirection :=
  reverseDirection_involutive.bijective

lemma directionVector_reverseDirection (d : Direction) :
    directionVector (reverseDirection d) = -directionVector d := by
  fin_cases d <;> decide

/-- Reverse every increment. -/
def reverseSteps (ω : StepPath) : StepPath := fun n ↦ reverseDirection (ω n)

lemma measurable_reverseSteps : Measurable reverseSteps := by
  apply measurable_pi_lambda
  intro n
  exact (measurable_of_countable reverseDirection).comp (measurable_pi_apply n)

/-- Reflect every point through the origin. -/
def reflectPath (s : WalkPath) : WalkPath := fun n ↦ -s n

lemma measurable_reflectPath : Measurable reflectPath := by
  apply measurable_pi_lambda
  intro n
  change Measurable fun s : WalkPath ↦ (-((s n).1), -((s n).2))
  have heval : Measurable (fun s : WalkPath ↦ s n) := measurable_pi_apply n
  exact heval.fst.neg.prodMk heval.snd.neg

lemma trajectory_reverseSteps (ω : StepPath) :
    trajectory (reverseSteps ω) = reflectPath (trajectory ω) := by
  funext n
  simp only [trajectory, reverseSteps, reflectPath,
    directionVector_reverseDirection]
  rw [Finset.sum_neg_distrib]

lemma fairStep_map_reverseDirection : fairStep.map reverseDirection = fairStep := by
  refine Measure.ext_of_singleton fun d ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton _)]
  have hpre : reverseDirection ⁻¹' ({d} : Set Direction) = {reverseDirection d} := by
    ext e
    constructor
    · intro he
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at he ⊢
      rw [← reverseDirection_involutive e, he]
    · intro he
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at he ⊢
      rw [he, reverseDirection_involutive]
  rw [hpre, fairStep_singleton, fairStep_singleton]

theorem fairSteps_map_reverseSteps : fairSteps.map reverseSteps = fairSteps := by
  have hmap := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ ↦ fairStep) (Y := fun _ : ℕ ↦ Direction)
    (f := fun _ : ℕ ↦ reverseDirection) (fun _ ↦ measurable_of_countable _)
  rw [fairSteps, show reverseSteps =
      (fun ω : StepPath ↦ fun n : ℕ ↦ reverseDirection (ω n)) by rfl, hmap]
  congr 1
  funext n
  exact fairStep_map_reverseDirection

/-- The origin-started path law is invariant under central reflection. -/
theorem simpleRandomWalk_map_reflectPath :
    simpleRandomWalk.map reflectPath = simpleRandomWalk := by
  rw [simpleRandomWalk, Measure.map_map measurable_reflectPath measurable_trajectory]
  have hcomp : reflectPath ∘ trajectory = trajectory ∘ reverseSteps := by
    funext ω
    exact (trajectory_reverseSteps ω).symm
  rw [hcomp, ← Measure.map_map measurable_trajectory measurable_reverseSteps,
    fairSteps_map_reverseSteps]

/-! ## Hitting times -/

/-- The coordinate process on canonical path space. -/
def coordinateProcess (n : ℕ) (s : WalkPath) : Point := s n

/-- The canonical filtration generated by coordinates through the current time. -/
def walkFiltration : Filtration ℕ (inferInstance : MeasurableSpace WalkPath) :=
  Filtration.piLE (X := fun _ : ℕ ↦ Point)

lemma coordinateProcess_adapted : Adapted walkFiltration coordinateProcess := by
  intro n
  rw [walkFiltration, Filtration.piLE_eq_comap_frestrictLe]
  apply Measurable.of_comap_le
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun u : ((i : Finset.Iic n) → Point) ↦ u ⟨n, by simp⟩)
    (measurable_pi_apply (⟨n, by simp⟩ : Finset.Iic n)) (by
      funext s
      rfl)

/-- The first time at or after time `0` at which a canonical path visits `x`. -/
noncomputable def firstHit (x : Point) : WalkPath → WithTop ℕ :=
  hittingAfter coordinateProcess {x} 0

/-- The first visit to `x` between times `0` and `N`, defaulting to `N` if absent. -/
noncomputable def firstHitBefore (x : Point) (N : ℕ) : WalkPath → ℕ :=
  hittingBtwn coordinateProcess {x} 0 N

theorem firstHit_isStoppingTime (x : Point) :
    IsStoppingTime walkFiltration (firstHit x) := by
  exact coordinateProcess_adapted.isStoppingTime_hittingAfter (MeasurableSet.singleton x)

theorem firstHitBefore_isStoppingTime (x : Point) (N : ℕ) :
    IsStoppingTime walkFiltration (fun s ↦ (firstHitBefore x N s : WithTop ℕ)) := by
  exact coordinateProcess_adapted.isStoppingTime_hittingBtwn (MeasurableSet.singleton x)

theorem firstHit_eq_top_iff (s : WalkPath) (x : Point) :
    firstHit x s = ⊤ ↔ ∀ n, s n ≠ x := by
  simp [firstHit, coordinateProcess, hittingAfter_eq_top_iff]

theorem firstHit_le_iff (s : WalkPath) (x : Point) (N : ℕ) :
    firstHit x s ≤ N ↔ ∃ n ≤ N, s n = x := by
  simpa [firstHit, coordinateProcess] using
    (hittingAfter_le_iff (u := coordinateProcess) (s := ({x} : Set Point))
      (n := 0) (i := N) (ω := s))

/-! ## Finite Green functions -/

lemma localTime_le (s : WalkPath) (n : ℕ) (x : Point) : localTime s n x ≤ n + 1 := by
  unfold localTime localTimePrefix
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

@[simp] lemma localTime_zero_origin (s : WalkPath) (hs : s 0 = 0) :
    0 < localTime s 0 0 := by
  rw [localTime, localTimePrefix, Finset.card_pos]
  exact ⟨0, by simp [pathPrefix, hs]⟩

/-- The finite-horizon Green function, i.e. expected local time. -/
noncomputable def finiteGreen (n : ℕ) (x : Point) : ℝ≥0∞ :=
  ∫⁻ s, (localTime s n x : ℝ≥0∞) ∂simpleRandomWalk

lemma finiteGreen_le (n : ℕ) (x : Point) : finiteGreen n x ≤ n + 1 := by
  rw [finiteGreen]
  calc
    (∫⁻ s, (localTime s n x : ℝ≥0∞) ∂simpleRandomWalk)
        ≤ ∫⁻ _s : WalkPath, (n + 1 : ℝ≥0∞) ∂simpleRandomWalk := by
          apply lintegral_mono
          intro s
          change (localTime s n x : ℝ≥0∞) ≤ (n + 1 : ℝ≥0∞)
          exact_mod_cast localTime_le s n x
    _ = n + 1 := by simp

lemma simpleRandomWalk_trajectory_zero :
    ∀ᵐ s ∂simpleRandomWalk, s 0 = 0 := by
  have hmeas : MeasurableSet {s : WalkPath | s 0 = 0} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  apply (mem_ae_iff_prob_eq_one hmeas).mpr
  rw [simpleRandomWalk, Measure.map_apply measurable_trajectory hmeas]
  rw [show trajectory ⁻¹' {s : WalkPath | s 0 = 0} = Set.univ by
    ext ω
    simp [trajectory_zero]]
  exact measure_univ

lemma one_le_finiteGreen_origin (n : ℕ) : 1 ≤ finiteGreen n 0 := by
  rw [finiteGreen]
  calc
    (1 : ℝ≥0∞) = ∫⁻ _s : WalkPath, 1 ∂simpleRandomWalk := by simp
    _ ≤ ∫⁻ s, (localTime s n 0 : ℝ≥0∞) ∂simpleRandomWalk := by
      apply lintegral_mono_ae
      filter_upwards [simpleRandomWalk_trajectory_zero] with s hs
      exact_mod_cast (show 1 ≤ localTime s n 0 by
        rw [localTime, localTimePrefix, Finset.one_le_card]
        refine ⟨(0 : Fin (n + 1)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [pathPrefix] using hs)

end PlanarPotential

end H3Walk

end


-- Adapted from OffDiagonal.lean in the cited public development.
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace H3Walk

/-! ## The diagonal bit transform -/

-- `boolSign` and `directionBits` are shared with `FourierReturn`.

@[simp] lemma directionBits_zero : directionBits 0 = (true, true) := rfl
@[simp] lemma directionBits_one : directionBits 1 = (false, false) := rfl
@[simp] lemma directionBits_two : directionBits 2 = (true, false) := rfl
@[simp] lemma directionBits_three : directionBits 3 = (false, true) := rfl

/-- The first diagonal sign of a direction is the sum of its Cartesian coordinates. -/
lemma directionVector_fst_add_snd (d : Direction) :
    (directionVector d).1 + (directionVector d).2 = boolSign (directionBits d).1 := by
  fin_cases d <;> rfl

/-- The second diagonal sign of a direction is the difference of its Cartesian coordinates. -/
lemma directionVector_fst_sub_snd (d : Direction) :
    (directionVector d).1 - (directionVector d).2 = boolSign (directionBits d).2 := by
  fin_cases d <;> rfl

/-- Splitting a direction-valued family gives two Boolean-valued families. -/
def splitDirectionBits (I : Type*) : (I → Direction) ≃ (I → Bool) × (I → Bool) where
  toFun ω := (fun i ↦ (directionBits (ω i)).1, fun i ↦ (directionBits (ω i)).2)
  invFun ab i := directionBits.symm (ab.1 i, ab.2 i)
  left_inv ω := by
    ext i
    change (directionBits.symm (directionBits (ω i))).val = (ω i).val
    exact congr_arg Fin.val (directionBits.symm_apply_apply (ω i))
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    apply Prod.ext <;> funext i
    · exact congr_arg Prod.fst (directionBits.apply_symm_apply (a i, b i))
    · exact congr_arg Prod.snd (directionBits.apply_symm_apply (a i, b i))

/-! ## One-dimensional signs and their exact count -/

/-- The number of positive signs in a Boolean-valued finite family. -/
def positiveBitCount {I : Type*} [Fintype I] (a : I → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ a i = true).card

/-- The endpoint of the corresponding one-dimensional sign walk. -/
def signedEndpoint {I : Type*} [Fintype I] (a : I → Bool) : ℤ :=
  2 * positiveBitCount a - Fintype.card I

/-- The explicit range-and-parity condition for reaching `z` in `n` sign steps. -/
def OneDimAdmissible (n : ℕ) (z : ℤ) : Prop :=
  z.natAbs ≤ n ∧ (n - z.natAbs) % 2 = 0

instance instDecidableOneDimAdmissible (n : ℕ) (z : ℤ) :
    Decidable (OneDimAdmissible n z) := by
  unfold OneDimAdmissible
  infer_instance

/-- The binomial index in the symmetric formula: the number of signs of the minority type. -/
def oneDimMinorityIndex (n : ℕ) (z : ℤ) : ℕ :=
  (n - z.natAbs) / 2

/-- The exact number of one-dimensional sign paths ending at `z`. -/
noncomputable def oneDimEndpointCount (n : ℕ) (z : ℤ) : ℕ :=
  by
    classical
    exact if OneDimAdmissible n z then n.choose (oneDimMinorityIndex n z) else 0

/-- The corresponding one-dimensional probability mass. -/
noncomputable def oneDimEndpointMass (n : ℕ) (z : ℤ) : ℝ≥0∞ :=
  oneDimEndpointCount n z / 2 ^ n

/-- A finite direction family has the indicated Cartesian endpoint. -/
def finiteDirectionEndpoint {I : Type*} [Fintype I] (ω : I → Direction) : Point :=
  (∑ i, (directionVector (ω i)).1, ∑ i, (directionVector (ω i)).2)

lemma finiteDirectionEndpoint_eq_sum {I : Type*} [Fintype I] (ω : I → Direction) :
    finiteDirectionEndpoint ω = ∑ i, directionVector (ω i) := by
  classical
  have h (s : Finset I) :
      (∑ i ∈ s, (directionVector (ω i)).1, ∑ i ∈ s, (directionVector (ω i)).2) =
        ∑ i ∈ s, directionVector (ω i) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        rw [← ih]
        rfl
  simpa [finiteDirectionEndpoint] using h Finset.univ

lemma sum_boolSign_eq_signedEndpoint {I : Type*} [Fintype I] (a : I → Bool) :
    (∑ i, boolSign (a i)) = signedEndpoint a := by
  classical
  rw [show (∑ i, boolSign (a i)) =
      ∑ i, ((2 : ℤ) * (if a i = true then 1 else 0) - 1) by
    apply Finset.sum_congr rfl
    intro i _
    cases a i <;> norm_num [boolSign]]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [signedEndpoint, positiveBitCount]

/-- The diagonal coordinates of a finite planar path are the endpoints of the two sign paths. -/
lemma finiteDirectionEndpoint_diagonal {I : Type*} [Fintype I] (ω : I → Direction) :
    let ab := splitDirectionBits I ω
    (finiteDirectionEndpoint ω).1 + (finiteDirectionEndpoint ω).2 = signedEndpoint ab.1 ∧
      (finiteDirectionEndpoint ω).1 - (finiteDirectionEndpoint ω).2 = signedEndpoint ab.2 := by
  dsimp only
  constructor
  · rw [← sum_boolSign_eq_signedEndpoint]
    simp only [finiteDirectionEndpoint, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simpa [splitDirectionBits] using directionVector_fst_add_snd (ω i)
  · rw [← sum_boolSign_eq_signedEndpoint]
    simp only [finiteDirectionEndpoint, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simpa [splitDirectionBits] using directionVector_fst_sub_snd (ω i)

/-- Equality of Cartesian endpoints is equivalent to equality of the two diagonal endpoints. -/
lemma finiteDirectionEndpoint_eq_iff {I : Type*} [Fintype I] (ω : I → Direction)
    (x : Point) :
    finiteDirectionEndpoint ω = x ↔
      signedEndpoint (splitDirectionBits I ω).1 = x.1 + x.2 ∧
        signedEndpoint (splitDirectionBits I ω).2 = x.1 - x.2 := by
  have hdiag := finiteDirectionEndpoint_diagonal ω
  constructor
  · intro h
    rw [h] at hdiag
    exact ⟨hdiag.1.symm, hdiag.2.symm⟩
  · rintro ⟨h₁, h₂⟩
    apply Prod.ext
    · omega
    · omega

/-! ### Arithmetic form of the range-and-parity condition -/

lemma oneDimAdmissible_iff_exists (n : ℕ) (z : ℤ) :
    OneDimAdmissible n z ↔
      ∃ k : ℕ, k ≤ n ∧ (2 : ℤ) * k - n = z := by
  constructor
  · rintro ⟨habs, hpar⟩
    obtain ⟨a, ha⟩ := (Nat.even_iff.mpr hpar)
    by_cases hz : 0 ≤ z
    · have hzabs : (z.natAbs : ℤ) = z := by simpa using Int.natAbs_of_nonneg hz
      refine ⟨n - a, by omega, ?_⟩
      omega
    · have hz' : z < 0 := lt_of_not_ge hz
      have hzabs : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz'.le
      refine ⟨a, by omega, ?_⟩
      omega
  · rintro ⟨k, hk, hkz⟩
    by_cases hz : 0 ≤ z
    · have hzabs : (z.natAbs : ℤ) = z := by simpa using Int.natAbs_of_nonneg hz
      refine ⟨by omega, Nat.even_iff.mp ⟨n - k, by omega⟩⟩
    · have hz' : z < 0 := lt_of_not_ge hz
      have hzabs : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz'.le
      refine ⟨by omega, Nat.even_iff.mp ⟨k, by omega⟩⟩

lemma oneDimAdmissible_of_endpoint {n k : ℕ} {z : ℤ} (hk : k ≤ n)
    (hz : (2 : ℤ) * k - n = z) : OneDimAdmissible n z :=
  (oneDimAdmissible_iff_exists n z).2 ⟨k, hk, hz⟩

lemma endpoint_count_choose_minority {n k : ℕ} {z : ℤ} (hk : k ≤ n)
    (hz : (2 : ℤ) * k - n = z) :
    n.choose k = n.choose (oneDimMinorityIndex n z) := by
  have hadm := oneDimAdmissible_of_endpoint hk hz
  obtain ⟨a, ha⟩ := Nat.even_iff.mpr hadm.2
  have haa : (a + a) / 2 = a := by omega
  rw [oneDimMinorityIndex, ha, haa]
  by_cases hz0 : 0 ≤ z
  · have hzabs : (z.natAbs : ℤ) = z := by simpa using Int.natAbs_of_nonneg hz0
    have hka : k = n - a := by omega
    rw [hka, Nat.choose_symm]
    omega
  · have hzneg : z < 0 := lt_of_not_ge hz0
    have hzabs : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hzneg.le
    congr
    omega

/-! ### Counting Boolean sign paths -/

/-- A Boolean-valued family is equivalently its finite set of `true` positions. -/
noncomputable def bitSupportEquiv (I : Type*) [Fintype I] : (I → Bool) ≃ Finset I := by
  classical
  exact
    { toFun := fun a ↦ Finset.univ.filter fun i ↦ a i = true
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun a ↦ by
        funext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases a i <;> simp
      right_inv := fun s ↦ by ext i; simp }

@[simp] lemma bitSupportEquiv_card {I : Type*} [Fintype I] (a : I → Bool) :
    (bitSupportEquiv I a).card = positiveBitCount a := rfl

/-- Boolean families with exactly `k` positive signs are counted by `choose`. -/
lemma card_bit_paths_with_count (I : Type*) [Fintype I] (k : ℕ) :
    Nat.card {a : I → Bool // positiveBitCount a = k} =
      (Fintype.card I).choose k := by
  classical
  let e : {a : I → Bool // positiveBitCount a = k} ≃ Set.powersetCard I k :=
    { toFun := fun a ↦ ⟨bitSupportEquiv I a, by simpa using a.2⟩
      invFun := fun s ↦ ⟨(bitSupportEquiv I).symm s.1, by
        rw [← bitSupportEquiv_card, (bitSupportEquiv I).apply_symm_apply]
        exact s.2⟩
      left_inv := fun a ↦ by apply Subtype.ext; exact (bitSupportEquiv I).symm_apply_apply a
      right_inv := fun s ↦ by apply Subtype.ext; exact (bitSupportEquiv I).apply_symm_apply s }
  rw [Nat.card_congr e, Set.powersetCard.card, Nat.card_eq_fintype_card]

lemma card_signedEndpoint_fiber (I : Type*) [Fintype I] (z : ℤ) :
    Nat.card {a : I → Bool // signedEndpoint a = z} =
      oneDimEndpointCount (Fintype.card I) z := by
  classical
  unfold oneDimEndpointCount
  split_ifs with hadm
  · obtain ⟨k, hk, hkz⟩ := (oneDimAdmissible_iff_exists (Fintype.card I) z).1 hadm
    let e : {a : I → Bool // signedEndpoint a = z} ≃
        {a : I → Bool // positiveBitCount a = k} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun a ↦ by
        simp only [Equiv.refl_apply, signedEndpoint]
        constructor <;> intro h <;> omega
    rw [Nat.card_congr e, card_bit_paths_with_count]
    exact endpoint_count_choose_minority hk hkz
  · rw [Nat.card_eq_zero]
    left
    constructor
    intro a
    apply hadm
    have hk : positiveBitCount a.1 ≤ Fintype.card I := by
      unfold positiveBitCount
      simpa using Finset.card_le_card (Finset.filter_subset (s := Finset.univ)
        (p := fun i ↦ a.1 i = true))
    exact oneDimAdmissible_of_endpoint hk (by simpa [signedEndpoint] using a.2)

/-! ## The product count for planar paths -/

/-- The exact number of planar direction strings with a specified endpoint. -/
noncomputable def planarEndpointCount (n : ℕ) (x : Point) : ℕ :=
  oneDimEndpointCount n (x.1 + x.2) * oneDimEndpointCount n (x.1 - x.2)

/-- The range-and-parity condition for a planar endpoint, in diagonal coordinates. -/
def PlanarAdmissible (n : ℕ) (x : Point) : Prop :=
  OneDimAdmissible n (x.1 + x.2) ∧ OneDimAdmissible n (x.1 - x.2)

instance instDecidablePlanarAdmissible (n : ℕ) (x : Point) :
    Decidable (PlanarAdmissible n x) := by
  unfold PlanarAdmissible
  infer_instance

@[simp] lemma oneDimEndpointCount_of_admissible {n : ℕ} {z : ℤ}
    (h : OneDimAdmissible n z) :
    oneDimEndpointCount n z = n.choose (oneDimMinorityIndex n z) := by
  simp [oneDimEndpointCount, h]

@[simp] lemma oneDimEndpointCount_of_not_admissible {n : ℕ} {z : ℤ}
    (h : ¬OneDimAdmissible n z) : oneDimEndpointCount n z = 0 := by
  simp [oneDimEndpointCount, h]

/-- Expanded piecewise form of the planar count, displaying both range-and-parity tests. -/
theorem planarEndpointCount_eq_ite (n : ℕ) (x : Point) :
    planarEndpointCount n x =
      if PlanarAdmissible n x then
        n.choose (oneDimMinorityIndex n (x.1 + x.2)) *
          n.choose (oneDimMinorityIndex n (x.1 - x.2))
      else 0 := by
  classical
  by_cases h₁ : OneDimAdmissible n (x.1 + x.2) <;>
    by_cases h₂ : OneDimAdmissible n (x.1 - x.2) <;>
    simp [planarEndpointCount, PlanarAdmissible, h₁, h₂]

/-- The diagonal transform sends the planar endpoint fiber bijectively to a product of two
one-dimensional endpoint fibers. -/
noncomputable def finiteEndpointFiberEquiv (I : Type*) [Fintype I] (x : Point) :
    { ω : I → Direction // finiteDirectionEndpoint ω = x } ≃
      { a : I → Bool // signedEndpoint a = x.1 + x.2 } ×
        { b : I → Bool // signedEndpoint b = x.1 - x.2 } where
  toFun ω :=
    let ab := splitDirectionBits I ω.1
    ⟨⟨ab.1, ((finiteDirectionEndpoint_eq_iff ω.1 x).1 ω.2).1⟩,
      ⟨ab.2, ((finiteDirectionEndpoint_eq_iff ω.1 x).1 ω.2).2⟩⟩
  invFun ab :=
    ⟨(splitDirectionBits I).symm (ab.1.1, ab.2.1),
      (finiteDirectionEndpoint_eq_iff _ x).2 (by
        simpa using And.intro ab.1.2 ab.2.2)⟩
  left_inv ω := by
    apply Subtype.ext
    exact (splitDirectionBits I).symm_apply_apply ω.1
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    apply Prod.ext <;> apply Subtype.ext
    · exact congr_arg Prod.fst ((splitDirectionBits I).apply_symm_apply (a.1, b.1))
    · exact congr_arg Prod.snd ((splitDirectionBits I).apply_symm_apply (a.1, b.1))

/-- Exact combinatorial product formula for the planar endpoint fiber. -/
theorem card_finiteDirectionEndpoint_fiber (I : Type*) [Fintype I] (x : Point) :
    Nat.card { ω : I → Direction // finiteDirectionEndpoint ω = x } =
      planarEndpointCount (Fintype.card I) x := by
  rw [Nat.card_congr (finiteEndpointFiberEquiv I x), Nat.card_prod,
    card_signedEndpoint_fiber, card_signedEndpoint_fiber]
  rfl

/-! ## From finite counting to the random-walk transition probability -/

/-- Restriction of an infinite increment sequence to its first `n` entries. -/
def finiteSteps (n : ℕ) (ω : StepPath) : Fin n → Direction :=
  fun i ↦ ω i

lemma measurable_finiteSteps (n : ℕ) : Measurable (finiteSteps n) := by
  unfold finiteSteps
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i : ℕ)

/-- The first `n` directions are uniformly distributed among all `4^n` direction strings. -/
lemma fairSteps_map_finiteSteps (n : ℕ) :
    fairSteps.map (finiteSteps n) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Direction)) := by
  rw [fairSteps]
  change (Measure.infinitePi fun _ : ℕ ↦ fairStep).map
    (fun ω (i : Fin n) ↦ ω (i : ℕ)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj
    (f := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective]
  rw [Measure.infinitePi_eq_pi]
  simpa [fairStep] using
    (ProbabilityTheory.uniformOn_pi
      (f := fun _ : Fin n ↦ (Set.univ : Set Direction))).symm

lemma fairSteps_finiteSteps_apply (n : ℕ) (A : Set (Fin n → Direction)) :
    fairSteps {ω | finiteSteps n ω ∈ A} =
      Measure.count A / (4 : ℝ≥0∞) ^ n := by
  change fairSteps ((finiteSteps n) ⁻¹' A) = _
  rw [← Measure.map_apply (measurable_finiteSteps n) (by measurability)]
  rw [fairSteps_map_finiteSteps, ProbabilityTheory.uniformOn_univ]
  simp

lemma finiteDirectionEndpoint_finiteSteps (ω : StepPath) (n : ℕ) :
    finiteDirectionEndpoint (finiteSteps n ω) = trajectory ω n := by
  rw [finiteDirectionEndpoint_eq_sum, trajectory]
  change (∑ i : Fin n, directionVector (ω (i : ℕ))) =
    ∑ i ∈ Finset.range n, directionVector (ω i)
  exact Fin.sum_univ_eq_sum_range (fun i ↦ directionVector (ω i)) n

/-- The finite set of direction strings ending at `x`. -/
def endpointFiber (n : ℕ) (x : Point) : Set (Fin n → Direction) :=
  {u | finiteDirectionEndpoint u = x}

/-- Endpoint probability expressed as the cardinality of the finite endpoint fiber. -/
lemma simpleRandomWalk_endpoint_apply_ncard (n : ℕ) (x : Point) :
    simpleRandomWalk {s | s n = x} =
      ((endpointFiber n x).ncard : ℝ≥0∞) / (4 : ℝ≥0∞) ^ n := by
  rw [simpleRandomWalk]
  have hset : MeasurableSet ({s : WalkPath | s n = x}) :=
    measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  rw [Measure.map_apply measurable_trajectory hset]
  change fairSteps {ω | trajectory ω n = x} = _
  rw [show {ω | trajectory ω n = x} =
      {ω | finiteSteps n ω ∈ endpointFiber n x} by
    ext ω
    simp only [Set.mem_ofPred_eq, endpointFiber]
    rw [finiteDirectionEndpoint_finiteSteps]]
  rw [fairSteps_finiteSteps_apply]
  have hfinite : (endpointFiber n x).Finite := Set.toFinite _
  rw [Measure.count_apply_finite _ hfinite]
  rw [Set.ncard_eq_toFinset_card _ hfinite]

lemma endpointFiber_ncard (n : ℕ) (x : Point) :
    (endpointFiber n x).ncard = planarEndpointCount n x := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card { ω : Fin n → Direction // finiteDirectionEndpoint ω = x } =
    planarEndpointCount n x
  simpa using card_finiteDirectionEndpoint_fiber (Fin n) x

/-- Exact endpoint formula for planar simple symmetric random walk. -/
theorem simpleRandomWalk_endpoint_apply (n : ℕ) (x : Point) :
    simpleRandomWalk {s | s n = x} =
      (planarEndpointCount n x : ℝ≥0∞) / (4 : ℝ≥0∞) ^ n := by
  rw [simpleRandomWalk_endpoint_apply_ncard, endpointFiber_ncard]

/-- Product form: after the diagonal transform the two endpoint masses are independent. -/
theorem simpleRandomWalk_endpoint_apply_product (n : ℕ) (x : Point) :
    simpleRandomWalk {s | s n = x} =
      oneDimEndpointMass n (x.1 + x.2) * oneDimEndpointMass n (x.1 - x.2) := by
  rw [simpleRandomWalk_endpoint_apply]
  simp only [oneDimEndpointMass, planarEndpointCount, Nat.cast_mul]
  simp only [div_eq_mul_inv]
  rw [show (4 : ℝ≥0∞) ^ n = (2 : ℝ≥0∞) ^ n * (2 : ℝ≥0∞) ^ n by
    rw [← mul_pow]
    norm_num, ENNReal.mul_inv (by simp) (by simp)]
  ac_rfl

/-- Fully expanded range/parity case distinction for the planar transition probability. -/
theorem simpleRandomWalk_endpoint_apply_ite (n : ℕ) (x : Point) :
    simpleRandomWalk {s | s n = x} =
      if PlanarAdmissible n x then
        ((n.choose (oneDimMinorityIndex n (x.1 + x.2)) *
          n.choose (oneDimMinorityIndex n (x.1 - x.2)) : ℕ) : ℝ≥0∞) /
            (4 : ℝ≥0∞) ^ n
      else 0 := by
  rw [simpleRandomWalk_endpoint_apply, planarEndpointCount_eq_ite]
  split_ifs <;> simp

/-! ## Useful special cases -/

@[simp] lemma oneDimEndpointCount_even_zero (m : ℕ) :
    oneDimEndpointCount (2 * m) 0 = (2 * m).choose m := by
  simp [oneDimEndpointCount, OneDimAdmissible, oneDimMinorityIndex]

@[simp] lemma oneDimEndpointCount_odd_zero (m : ℕ) :
    oneDimEndpointCount (2 * m + 1) 0 = 0 := by
  simp [oneDimEndpointCount, OneDimAdmissible]

@[simp] lemma planarEndpointCount_even_origin (m : ℕ) :
    planarEndpointCount (2 * m) (0, 0) = ((2 * m).choose m) ^ 2 := by
  simp [planarEndpointCount, pow_two]

@[simp] lemma planarEndpointCount_odd_origin (m : ℕ) :
    planarEndpointCount (2 * m + 1) (0, 0) = 0 := by
  simp [planarEndpointCount]

/-- The classical exact return probability at even times. -/
theorem simpleRandomWalk_even_return (m : ℕ) :
    simpleRandomWalk {s | s (2 * m) = (0, 0)} =
      (((2 * m).choose m : ℕ) : ℝ≥0∞) ^ 2 / (4 : ℝ≥0∞) ^ (2 * m) := by
  rw [simpleRandomWalk_endpoint_apply]
  simp

/-- The walk cannot return to the origin at an odd time. -/
theorem simpleRandomWalk_odd_return (m : ℕ) :
    simpleRandomWalk {s | s (2 * m + 1) = (0, 0)} = 0 := by
  rw [simpleRandomWalk_endpoint_apply]
  simp

/-! ## The sharp on-diagonal local limit -/

/-- Wallis' product gives an exact normalization identity for the return mass. -/
lemma mul_planarReturnProbability_eq_wallis (n : ℕ) :
    (n : ℝ) * planarReturnProbability n =
      ((n : ℝ) / (2 * n + 1)) / Real.Wallis.W n := by
  have hfac :
      (Nat.choose (2 * n) n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
        ((2 * n).factorial : ℝ) := by
    exact_mod_cast (by
      simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial
        (Nat.le_mul_of_pos_left n (by omega : 0 < 2)))
  rw [Real.Wallis.W_eq_factorial_ratio]
  unfold planarReturnProbability
  field_simp
  rw [← hfac]
  have hp : (2 : ℝ) ^ (4 * n) = 16 ^ n := by
    rw [pow_mul]
    norm_num
  rw [hp]
  simp only [Nat.centralBinom, two_mul]
  ring

/-- Sharp local limit at the origin: `n P(S_(2n)=0) → 1/π`. -/
theorem tendsto_mul_planarReturnProbability :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * planarReturnProbability n) Filter.atTop
      (nhds (1 / Real.pi)) := by
  have hratio :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * n + 1)) Filter.atTop (nhds (1 / 2)) :=
    Stirling.tendsto_self_div_two_mul_self_add_one
  have hW : Filter.Tendsto (fun n : ℕ ↦ (Real.Wallis.W n)⁻¹) Filter.atTop
      (nhds ((Real.pi / 2)⁻¹)) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
  have h := hratio.mul hW
  convert h using 1
  · funext n
    rw [mul_planarReturnProbability_eq_wallis, div_eq_mul_inv]
  · field_simp

end H3Walk

end


-- Adapted from PotentialKernel.lean in the cited public development.
section
open scoped BigOperators

namespace H3Walk
namespace PotentialKernel

/-! ## Endpoint probabilities and finite propagation -/

/-- The taxicab (`ℓ¹`) norm on the integer lattice. -/
def manhattanNorm (x : Point) : ℕ := x.1.natAbs + x.2.natAbs

@[simp] lemma manhattanNorm_zero : manhattanNorm (0 : Point) = 0 := by
  rfl

@[simp] lemma manhattanNorm_eq_zero_iff (x : Point) :
    manhattanNorm x = 0 ↔ x = 0 := by
  rcases x with ⟨a, b⟩
  simp [manhattanNorm, Prod.ext_iff]

@[simp] lemma manhattanNorm_directionVector (d : Direction) :
    manhattanNorm (directionVector d) = 1 := by
  fin_cases d <;> rfl

/-- A word of `N` nearest-neighbour steps has endpoint of taxicab norm at
most `N`. -/
theorem manhattanNorm_blockDisplacement_le {N : ℕ} (u : Fin N → Direction) :
    manhattanNorm (blockDisplacement u) ≤ N := by
  have hfst := Int.natAbs_sum_le Finset.univ
    (fun i : Fin N ↦ (directionVector (u i)).1)
  have hsnd := Int.natAbs_sum_le Finset.univ
    (fun i : Fin N ↦ (directionVector (u i)).2)
  rw [blockDisplacement]
  unfold manhattanNorm
  rw [Prod.fst_sum, Prod.snd_sum]
  calc
    (∑ i : Fin N, (directionVector (u i)).1).natAbs +
          (∑ i : Fin N, (directionVector (u i)).2).natAbs ≤
        (∑ i : Fin N, (directionVector (u i)).1.natAbs) +
          ∑ i : Fin N, (directionVector (u i)).2.natAbs :=
      Nat.add_le_add hfst hsnd
    _ = ∑ i : Fin N, manhattanNorm (directionVector (u i)) := by
      rw [← Finset.sum_add_distrib]
      rfl
    _ = N := by simp

/-- The finite set of length-`N` increment words ending at `x`. -/
def endpointBlocks (N : ℕ) (x : Point) : Finset (Fin N → Direction) :=
  Finset.univ.filter fun u ↦ blockDisplacement u = x

@[simp] lemma mem_endpointBlocks {N : ℕ} {x : Point} {u : Fin N → Direction} :
    u ∈ endpointBlocks N x ↔ blockDisplacement u = x := by
  simp [endpointBlocks]

/-- Exact real-valued endpoint probability, defined by finite counting. -/
noncomputable def endpointProbability (N : ℕ) (x : Point) : ℝ :=
  (endpointBlocks N x).card / (4 : ℝ) ^ N

lemma endpointProbability_nonneg (N : ℕ) (x : Point) :
    0 ≤ endpointProbability N x := by
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem endpointBlocks_eq_empty_of_lt {N : ℕ} {x : Point}
    (hN : N < manhattanNorm x) : endpointBlocks N x = ∅ := by
  ext u
  constructor
  · intro hu
    have hreach := manhattanNorm_blockDisplacement_le u
    rw [mem_endpointBlocks] at hu
    rw [hu] at hreach
    omega
  · intro hu
    simp at hu

theorem endpointProbability_eq_zero_of_lt {N : ℕ} {x : Point}
    (hN : N < manhattanNorm x) : endpointProbability N x = 0 := by
  rw [endpointProbability, endpointBlocks_eq_empty_of_lt hN]
  simp

/-! ## The return probability on the even skeleton -/

theorem card_endpointBlocks_even_zero (n : ℕ) :
    (endpointBlocks (2 * n) 0).card = Nat.centralBinom n ^ 2 := by
  rw [← card_returning_blocks n]
  let e : ↥(endpointBlocks (2 * n) 0) ≃
      {u : Fin (2 * n) → Direction // blockDisplacement u = 0} :=
    { toFun := fun u ↦ ⟨u.1, (mem_endpointBlocks.mp u.2)⟩
      invFun := fun u ↦ ⟨u.1, mem_endpointBlocks.mpr u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    (endpointBlocks (2 * n) 0).card =
        Fintype.card ↥(endpointBlocks (2 * n) 0) := (Fintype.card_coe _).symm
    _ = Fintype.card {u : Fin (2 * n) → Direction // blockDisplacement u = 0} :=
      Fintype.card_congr e

theorem endpointProbability_even_zero (n : ℕ) :
    endpointProbability (2 * n) 0 = planarReturnProbability n := by
  rw [endpointProbability, card_endpointBlocks_even_zero]
  simp only [Nat.cast_pow]
  rw [show (4 : ℝ) ^ (2 * n) = 16 ^ n by
    calc
      (4 : ℝ) ^ (2 * n) = ((4 : ℝ) ^ 2) ^ n := by rw [pow_mul]
      _ = 16 ^ n := by norm_num]
  rfl

/-- A matching elementary upper bound for the exact return probability.  The
proof uses only the central-binomial recurrence. -/
theorem planarReturnProbability_upper_bound (n : ℕ) :
    planarReturnProbability n ≤ 1 / (n + 1 : ℝ) := by
  induction n with
  | zero => norm_num [planarReturnProbability, Nat.centralBinom]
  | succ n ih =>
      have hrec := Nat.succ_mul_centralBinom_succ n
      unfold planarReturnProbability at ih ⊢
      have hrecR : ((n + 1 : ℕ) : ℝ) * Nat.centralBinom (n + 1) =
          2 * (2 * n + 1) * Nat.centralBinom n := by
        exact_mod_cast hrec
      have hc : (Nat.centralBinom (n + 1) : ℝ) =
          2 * (2 * n + 1) * Nat.centralBinom n / (n + 1) := by
        apply (eq_div_iff (by positivity : (n + 1 : ℝ) ≠ 0)).2
        norm_num only [Nat.cast_add, Nat.cast_one] at hrecR ⊢
        simpa [mul_comm] using hrecR
      have hprobRec :
          (Nat.centralBinom (n + 1) : ℝ) ^ 2 / 16 ^ (n + 1) =
            ((Nat.centralBinom n : ℝ) ^ 2 / 16 ^ n) *
              ((2 * n + 1 : ℝ) / (2 * (n + 1))) ^ 2 := by
        rw [hc, pow_succ]
        field_simp
        ring
      have hratio :
          (1 / (n + 1 : ℝ)) * ((2 * n + 1 : ℝ) / (2 * (n + 1))) ^ 2 ≤
            1 / (n + 2 : ℝ) := by
        field_simp
        nlinarith
      rw [hprobRec]
      have hfinal := (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans hratio
      norm_num only [Nat.cast_add, Nat.cast_one] at hfinal ⊢
      ring_nf at hfinal ⊢
      exact hfinal

/-! ## The finite even-skeleton potential kernel -/

/-- Potential-kernel truncation for the aperiodic two-step skeleton. -/
noncomputable def evenPotentialTrunc (m : ℕ) (x : Point) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (endpointProbability (2 * k) 0 - endpointProbability (2 * k) x)

theorem evenPotentialTrunc_eq_return_sum_of_lt {m : ℕ} {x : Point}
    (hmx : 2 * m < manhattanNorm x) :
    evenPotentialTrunc m x =
      ∑ k ∈ Finset.range (m + 1), planarReturnProbability k := by
  rw [evenPotentialTrunc]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hkx : 2 * k < manhattanNorm x := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hkm) hmx
  rw [endpointProbability_eq_zero_of_lt hkx, sub_zero, endpointProbability_even_zero]

theorem evenPotentialTrunc_upper_bound (m : ℕ) (x : Point) :
    evenPotentialTrunc m x ≤ 1 + Real.log (m + 1 : ℝ) := by
  calc
    evenPotentialTrunc m x ≤
        ∑ k ∈ Finset.range (m + 1), planarReturnProbability k := by
      rw [evenPotentialTrunc]
      apply Finset.sum_le_sum
      intro k hk
      rw [endpointProbability_even_zero]
      linarith [endpointProbability_nonneg (2 * k) x]
    _ ≤ ∑ k ∈ Finset.range (m + 1), (1 / (k + 1 : ℝ)) := by
      exact Finset.sum_le_sum fun k _ ↦ planarReturnProbability_upper_bound k
    _ = (harmonic (m + 1) : ℝ) := by
      simp [harmonic, one_div]
    _ ≤ 1 + Real.log (m + 1 : ℝ) := by
      exact_mod_cast harmonic_le_one_add_log (m + 1)

theorem evenPotentialTrunc_log_lower_bound {m : ℕ} {x : Point}
    (hmx : 2 * m < manhattanNorm x) :
    (1 / 4 : ℝ) * Real.log (m + 1 : ℝ) ≤ evenPotentialTrunc m x := by
  rw [evenPotentialTrunc_eq_return_sum_of_lt hmx]
  calc
    (1 / 4 : ℝ) * Real.log (m + 1 : ℝ) ≤
        (1 / 4 : ℝ) * (harmonic m : ℝ) := by
      gcongr
      exact_mod_cast log_add_one_le_harmonic m
    _ = ∑ k ∈ Finset.Icc 1 m, (1 / (4 * k : ℝ)) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      field_simp
    _ ≤ ∑ k ∈ Finset.Icc 1 m, planarReturnProbability k := by
      apply Finset.sum_le_sum
      intro k hk
      exact planarReturnProbability_lower_bound (Finset.mem_Icc.mp hk).1
    _ ≤ ∑ k ∈ Finset.range (m + 1), planarReturnProbability k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
      · intro k _ _
        exact (planarReturnProbability_pos k).le

theorem evenPotentialTrunc_two_sided {m : ℕ} {x : Point}
    (hmx : 2 * m < manhattanNorm x) :
    (1 / 4 : ℝ) * Real.log (m + 1 : ℝ) ≤ evenPotentialTrunc m x ∧
      evenPotentialTrunc m x ≤ 1 + Real.log (m + 1 : ℝ) :=
  ⟨evenPotentialTrunc_log_lower_bound hmx, evenPotentialTrunc_upper_bound m x⟩

/-- Radial form of the logarithmic estimate.  The truncation is chosen at the
largest even time strictly below the taxicab distance to `x`. -/
theorem evenPotentialTrunc_radial_two_sided {x : Point} (hx : x ≠ 0) :
    let m := (manhattanNorm x - 1) / 2
    (1 / 4 : ℝ) * Real.log ((manhattanNorm x : ℝ) / 2) ≤
        evenPotentialTrunc m x ∧
      evenPotentialTrunc m x ≤ 1 + Real.log (manhattanNorm x : ℝ) := by
  let d := manhattanNorm x
  let m := (d - 1) / 2
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hx (manhattanNorm_eq_zero_iff x |>.mp hd0)
  have hmd : 2 * m < d := by
    dsimp [m]
    omega
  have hdm : d ≤ 2 * (m + 1) := by
    dsimp [m]
    omega
  have hmd' : m + 1 ≤ d := by
    dsimp [m]
    omega
  have hscaleLower : (d : ℝ) / 2 ≤ (m + 1 : ℕ) := by
    have hdmR : (d : ℝ) ≤ 2 * (m + 1 : ℕ) := by exact_mod_cast hdm
    linarith
  have hscaleUpper : ((m + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hmd'
  have hlowerLog : Real.log ((d : ℝ) / 2) ≤ Real.log (m + 1 : ℕ) :=
    Real.log_le_log (by positivity) hscaleLower
  have hupperLog : Real.log (m + 1 : ℕ) ≤ Real.log (d : ℝ) :=
    Real.log_le_log (by positivity) hscaleUpper
  dsimp only
  constructor
  · calc
      (1 / 4 : ℝ) * Real.log ((manhattanNorm x : ℝ) / 2) ≤
          (1 / 4 : ℝ) * Real.log (m + 1 : ℕ) := by
        dsimp [d] at hlowerLog
        gcongr
      _ ≤ evenPotentialTrunc m x := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          evenPotentialTrunc_log_lower_bound hmd
  · exact (evenPotentialTrunc_upper_bound m x).trans (by
      dsimp [d] at hupperLog
      norm_num only [Nat.cast_add, Nat.cast_one] at hupperLog
      linarith)

end PotentialKernel
end H3Walk

end


-- Adapted from TwoPointAvoidance.lean in the cited public development.
section
open MeasureTheory Set

namespace H3Walk.TwoPointAvoidance

def avoidsTwoPointsThrough (x : Point) (n : ℕ) : Set StepPath :=
  {omega | ∀ k, 0 < k → k ≤ n →
    trajectory omega k ≠ (0 : Point) ∧ trajectory omega k ≠ x}

/-- The same finite avoidance event on canonical path space. -/
def walkAvoidsTwoPointsThrough (x : Point) (n : ℕ) : Set WalkPath :=
  {s | ∀ k, 0 < k → k ≤ n → s k ≠ (0 : Point) ∧ s k ≠ x}

lemma measurableSet_walkAvoidsTwoPointsThrough (x : Point) (n : ℕ) :
    MeasurableSet (walkAvoidsTwoPointsThrough x n) := by
  unfold walkAvoidsTwoPointsThrough
  measurability

lemma avoidsTwoPointsThrough_eq_preimage (x : Point) (n : ℕ) :
    avoidsTwoPointsThrough x n =
      trajectory ⁻¹' walkAvoidsTwoPointsThrough x n := by
  rfl

end H3Walk.TwoPointAvoidance

end


-- Adapted from TwoPointLogAvoidance.lean in the cited public development.
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace H3Walk
namespace TwoPointLogAvoidance

open PlanarPotential PotentialKernel

/-! ## Finite avoidance events -/

/-- The increment path avoids both `0` and `x` at all positive times through
`n`. -/
def avoidsPair (x : Point) (n : ℕ) : Set StepPath :=
  {ω | ∀ k, 0 < k → k ≤ n →
    trajectory ω k ≠ (0 : Point) ∧ trajectory ω k ≠ x}

lemma measurableSet_avoidsPair (x : Point) (n : ℕ) :
    MeasurableSet (avoidsPair x n) := by
  have heq : avoidsPair x n = ⋂ k : Fin (n + 1),
      if 0 < (k : ℕ) then
        {ω | trajectory ω k ≠ (0 : Point) ∧ trajectory ω k ≠ x}
      else Set.univ := by
    ext ω
    simp only [avoidsPair, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h k
      by_cases hk : 0 < (k : ℕ)
      · simpa [hk] using h k hk (Nat.le_of_lt_succ k.isLt)
      · simp [hk]
    · intro h k hk hkn
      have h' := h ⟨k, Nat.lt_succ_of_le hkn⟩
      simpa [hk] using h'
  rw [heq]
  apply MeasurableSet.iInter
  intro k
  split_ifs
  · have htraj : Measurable (fun ω : StepPath ↦ trajectory ω (k : ℕ)) :=
      (measurable_pi_apply (k : ℕ)).comp measurable_trajectory
    exact (measurableSet_eq_fun htraj measurable_const).compl.inter
      (measurableSet_eq_fun htraj measurable_const).compl
  · exact MeasurableSet.univ

/-- Real-valued survival probability. -/
noncomputable def avoidanceProbability (x : Point) (n : ℕ) : ℝ :=
  fairSteps.real (avoidsPair x n)

lemma avoidanceProbability_nonneg (x : Point) (n : ℕ) :
    0 ≤ avoidanceProbability x n := measureReal_nonneg

lemma avoidanceProbability_le_one (x : Point) (n : ℕ) :
    avoidanceProbability x n ≤ 1 := by
  rw [avoidanceProbability]
  have h := MeasureTheory.measureReal_mono (μ := fairSteps)
    (subset_univ (avoidsPair x n)) (by finiteness)
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using h

lemma avoidsPair_mono {x : Point} {m n : ℕ} (hmn : m ≤ n) :
    avoidsPair x n ⊆ avoidsPair x m := by
  intro ω hω k hk hkm
  exact hω k hk (hkm.trans hmn)

lemma avoidanceProbability_antitone (x : Point) :
    Antitone (avoidanceProbability x) := by
  intro m n hmn
  exact MeasureTheory.measureReal_mono (avoidsPair_mono hmn)

/-! ## A uniform endpoint estimate -/

/-- Real-valued endpoint probability, expressed by the exact finite count
from `OffDiagonal.lean`. -/
noncomputable def endpointProbabilityReal (n : ℕ) (x : Point) : ℝ :=
  (planarEndpointCount n x : ℝ) / (4 : ℝ) ^ n

lemma endpointProbabilityReal_nonneg (n : ℕ) (x : Point) :
    0 ≤ endpointProbabilityReal n x := by
  unfold endpointProbabilityReal
  positivity

lemma simpleRandomWalk_endpoint_toReal (n : ℕ) (x : Point) :
    (simpleRandomWalk {s | s n = x}).toReal = endpointProbabilityReal n x := by
  rw [simpleRandomWalk_endpoint_apply]
  unfold endpointProbabilityReal
  rw [ENNReal.toReal_div]
  simp

lemma fairSteps_endpoint_toReal (n : ℕ) (x : Point) :
    (fairSteps {w | trajectory w n = x}).toReal = endpointProbabilityReal n x := by
  have hmeas : MeasurableSet {s : WalkPath | s n = x} :=
    measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  have hmap : simpleRandomWalk {s | s n = x} =
      fairSteps {w | trajectory w n = x} := by
    rw [simpleRandomWalk, Measure.map_apply measurable_trajectory hmeas]
    rfl
  rw [← simpleRandomWalk_endpoint_toReal, hmap]

lemma oneDimEndpointCount_le_middle (n : ℕ) (z : ℤ) :
    oneDimEndpointCount n z ≤ n.choose (n / 2) := by
  unfold oneDimEndpointCount
  split_ifs
  · exact Nat.choose_le_middle _ _
  · exact Nat.zero_le _

lemma planarEndpointCount_le_middle_sq (n : ℕ) (x : Point) :
    planarEndpointCount n x ≤ (n.choose (n / 2)) ^ 2 := by
  unfold planarEndpointCount
  simpa [pow_two] using Nat.mul_le_mul
    (oneDimEndpointCount_le_middle n (x.1 + x.2))
    (oneDimEndpointCount_le_middle n (x.1 - x.2))

lemma central_odd_probability_le_even (m : ℕ) :
    (((2 * m + 1).choose m : ℝ) ^ 2) / (4 : ℝ) ^ (2 * m + 1) ≤
      (((2 * m).choose m : ℝ) ^ 2) / (4 : ℝ) ^ (2 * m) := by
  have hchoose : (2 * m + 1).choose m ≤ 2 * (2 * m).choose m := by
    calc
      (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
        simpa [two_mul, Nat.add_assoc] using
          (Nat.choose_symm_add (a := m) (b := m + 1))
      _ = (2 * m).choose m + (2 * m).choose (m + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ' (2 * m) m
      _ ≤ (2 * m).choose m + (2 * m).choose m := by
        gcongr
        have hhalf : (2 * m) / 2 = m := by omega
        simpa [hhalf] using Nat.choose_le_middle (m + 1) (2 * m)
      _ = 2 * (2 * m).choose m := by omega
  have hchooseR : ((2 * m + 1).choose m : ℝ) ≤
      2 * ((2 * m).choose m : ℝ) := by exact_mod_cast hchoose
  have hsquare : (((2 * m + 1).choose m : ℝ) ^ 2) ≤
      (2 * ((2 * m).choose m : ℝ)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hchooseR
  calc
    (((2 * m + 1).choose m : ℝ) ^ 2) / (4 : ℝ) ^ (2 * m + 1) ≤
        (2 * ((2 * m).choose m : ℝ)) ^ 2 /
          (4 : ℝ) ^ (2 * m + 1) := by gcongr
    _ = (((2 * m).choose m : ℝ) ^ 2) / (4 : ℝ) ^ (2 * m) := by
      rw [pow_succ]
      ring

/-- The heat kernel is uniformly bounded by `2/(n+1)`.  The constant is
chosen so that the same formula covers both parities. -/
theorem endpointProbabilityReal_le (n : ℕ) (x : Point) :
    endpointProbabilityReal n x ≤ 2 / (n + 1 : ℝ) := by
  have hcount := planarEndpointCount_le_middle_sq n x
  have hcountR : (planarEndpointCount n x : ℝ) ≤
      ((n.choose (n / 2) : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcount
  have hmiddle : endpointProbabilityReal n x ≤
      ((n.choose (n / 2) : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ n := by
    unfold endpointProbabilityReal
    gcongr
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨m, rfl⟩ := hn
    have hhalf : (m + m) / 2 = m := by omega
    have heven : endpointProbabilityReal (2 * m) x ≤ 2 / (2 * m + 1 : ℝ) := by
      calc
      endpointProbabilityReal (2 * m) x ≤
          (((2 * m).choose m : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ (2 * m) := by
            simpa [two_mul, hhalf] using hmiddle
      _ = planarReturnProbability m := by
        unfold planarReturnProbability
        rw [show (4 : ℝ) ^ (2 * m) = 16 ^ m by
          rw [pow_mul]
          norm_num]
        rfl
      _ ≤ 1 / (m + 1 : ℝ) := planarReturnProbability_upper_bound m
      _ ≤ 2 / (2 * m + 1 : ℝ) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith
    simpa [two_mul] using heven
  · obtain ⟨m, rfl⟩ := hn
    have hhalf : (m + m + 1) / 2 = m := by omega
    have hodd : endpointProbabilityReal (2 * m + 1) x ≤
        (((2 * m + 1).choose m : ℕ) : ℝ) ^ 2 /
          (4 : ℝ) ^ (2 * m + 1) := by
        simpa [two_mul, hhalf] using hmiddle
    have hoddFinal : endpointProbabilityReal (2 * m + 1) x ≤
        2 / (2 * m + 1 + 1 : ℝ) := by
      calc
      endpointProbabilityReal (2 * m + 1) x ≤
          (((2 * m + 1).choose m : ℕ) : ℝ) ^ 2 /
            (4 : ℝ) ^ (2 * m + 1) := hodd
      _ ≤ (((2 * m).choose m : ℕ) : ℝ) ^ 2 /
            (4 : ℝ) ^ (2 * m) := central_odd_probability_le_even m
      _ = planarReturnProbability m := by
        unfold planarReturnProbability
        rw [show (4 : ℝ) ^ (2 * m) = 16 ^ m by
          rw [pow_mul]
          norm_num]
        rfl
      _ ≤ 1 / (m + 1 : ℝ) := planarReturnProbability_upper_bound m
      _ = 2 / (2 * m + 1 + 1 : ℝ) := by
        field_simp
        ring
    simpa [two_mul] using hoddFinal

/-! ## Reflection and deterministic-time factorization -/

lemma trajectory_reverseSteps_apply (w : StepPath) (k : ℕ) :
    trajectory (reverseSteps w) k = -trajectory w k := by
  exact congrFun (trajectory_reverseSteps w) k

lemma reverseSteps_preimage_avoidsPair (x : Point) (n : ℕ) :
    reverseSteps ⁻¹' avoidsPair x n = avoidsPair (-x) n := by
  ext w
  simp only [Set.mem_preimage, avoidsPair, Set.mem_ofPred_eq,
    trajectory_reverseSteps_apply]
  constructor
  · intro h k hk hkn
    have hk' := h k hk hkn
    constructor
    · intro hz
      apply hk'.1
      rw [hz, neg_zero]
    · intro hx
      apply hk'.2
      rw [hx, neg_neg]
  · intro h k hk hkn
    have hk' := h k hk hkn
    constructor
    · intro hz
      apply hk'.1
      exact neg_eq_zero.mp hz
    · intro hx
      apply hk'.2
      have hx' := congrArg Neg.neg hx
      simpa using hx'

theorem avoidanceProbability_neg (x : Point) (n : ℕ) :
    avoidanceProbability (-x) n = avoidanceProbability x n := by
  rw [avoidanceProbability, avoidanceProbability]
  have hmap := congrArg (fun μ : Measure StepPath ↦ μ (avoidsPair x n))
    fairSteps_map_reverseSteps
  rw [Measure.map_apply measurable_reverseSteps (measurableSet_avoidsPair x n)] at hmap
  rw [reverseSteps_preimage_avoidsPair] at hmap
  exact congrArg ENNReal.toReal hmap

/-- Extend a finite increment block arbitrarily after its endpoint. -/
def extendBlock {n : ℕ} (u : Fin n → Direction) : StepPath :=
  fun j ↦ if h : j < n then u ⟨j, h⟩ else 0

@[simp] lemma extendBlock_apply_lt {n : ℕ} (u : Fin n → Direction)
    {j : ℕ} (hj : j < n) : extendBlock u j = u ⟨j, hj⟩ := by
  simp [extendBlock, hj]

lemma trajectory_eq_of_eq_lt {w v : StepPath} {n k : ℕ}
    (h : ∀ j < n, w j = v j) (hk : k ≤ n) :
    trajectory w k = trajectory v k := by
  unfold trajectory
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j ((Finset.mem_range.mp hj).trans_le hk)]

/-- The finite-block version of `avoidsPair`. -/
def avoidingBlocks (x : Point) (n : ℕ) : Set (Fin n → Direction) :=
  {u | extendBlock u ∈ avoidsPair x n}

lemma measurableSet_avoidingBlocks (x : Point) (n : ℕ) :
    MeasurableSet (avoidingBlocks x n) := (Set.to_countable _).measurableSet

lemma mem_avoidingBlocks_stepPrefix_iff (x : Point) (n : ℕ) (w : StepPath) :
    stepPrefix n w ∈ avoidingBlocks x n ↔ w ∈ avoidsPair x n := by
  unfold avoidingBlocks
  simp only [Set.mem_ofPred_eq]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hk
  apply imp_congr_right
  intro hkn
  have heq : trajectory (extendBlock (stepPrefix n w)) k = trajectory w k := by
    apply trajectory_eq_of_eq_lt _ hkn
    intro j hj
    simp [stepPrefix, extendBlock, hj]
  rw [heq]

lemma stepBlock_mem_avoidingBlocks_iff (x : Point) (k n : ℕ) (w : StepPath) :
    stepBlock k n w ∈ avoidingBlocks x n ↔
      shiftSteps k w ∈ avoidsPair x n := by
  rw [← mem_avoidingBlocks_stepPrefix_iff]
  rfl

lemma fairBlock_avoidingBlocks_toReal (x : Point) (n : ℕ) :
    (fairBlock n (avoidingBlocks x n)).toReal = avoidanceProbability x n := by
  rw [avoidanceProbability]
  have hmap := congrArg (fun μ : Measure (Fin n → Direction) ↦
      μ (avoidingBlocks x n)) (fairSteps_map_stepBlock 0 n)
  rw [Measure.map_apply (measurable_stepBlock 0 n)
    (measurableSet_avoidingBlocks x n)] at hmap
  have hevent : stepBlock 0 n ⁻¹' avoidingBlocks x n = avoidsPair x n := by
    ext w
    have hshift : shiftSteps 0 w = w := by funext j; simp [shiftSteps]
    simpa [hshift] using stepBlock_mem_avoidingBlocks_iff x 0 n w
  rw [hevent] at hmap
  exact congrArg ENNReal.toReal hmap.symm

/-- A finite block has prescribed displacement. -/
def endpointBlocksSet (n : ℕ) (a : Point) : Set (Fin n → Direction) :=
  {u | markovBlockDisplacement u = a}

lemma measurableSet_endpointBlocksSet (n : ℕ) (a : Point) :
    MeasurableSet (endpointBlocksSet n a) := (Set.to_countable _).measurableSet

lemma stepPrefix_mem_endpointBlocksSet_iff (n : ℕ) (a : Point) (w : StepPath) :
    stepPrefix n w ∈ endpointBlocksSet n a ↔ trajectory w n = a := by
  simp only [endpointBlocksSet, Set.mem_ofPred_eq]
  exact (trajectory_eq_markovBlockDisplacement_stepPrefix w n).symm ▸ Iff.rfl

/-- Independence of a prescribed endpoint and a translated future avoidance
event, stated directly in real probabilities. -/
theorem endpoint_inter_shiftAvoids_measureReal (k h : ℕ) (a x : Point) :
    fairSteps.real ({w | trajectory w k = a} ∩
      {w | shiftSteps k w ∈ avoidsPair x h}) =
      endpointProbabilityReal k a * avoidanceProbability x h := by
  let B := endpointBlocksSet k a
  let C := avoidingBlocks x h
  have hind := (indepFun_stepPrefix_stepBlock k h).measure_inter_preimage_eq_mul
    B C (measurableSet_endpointBlocksSet k a) (measurableSet_avoidingBlocks x h)
  have hfirst : stepPrefix k ⁻¹' B = {w | trajectory w k = a} := by
    ext w
    exact stepPrefix_mem_endpointBlocksSet_iff k a w
  have hsecond : stepBlock k h ⁻¹' C = {w | shiftSteps k w ∈ avoidsPair x h} := by
    ext w
    exact stepBlock_mem_avoidingBlocks_iff x k h w
  rw [hfirst, hsecond] at hind
  have hshift : fairSteps {w | shiftSteps k w ∈ avoidsPair x h} =
      fairSteps (avoidsPair x h) := by
    change fairSteps (shiftSteps k ⁻¹' avoidsPair x h) = fairSteps (avoidsPair x h)
    rw [← Measure.map_apply (measurable_shiftSteps k)
      (measurableSet_avoidsPair x h), fairSteps_map_shiftSteps]
  rw [measureReal_def, hind, ENNReal.toReal_mul, fairSteps_endpoint_toReal,
    hshift]
  rfl

/-! ## The finite last-exit decomposition -/

/-- Visit times to the two-point set through a fixed horizon. -/
def pairVisitTimes (x : Point) (N : ℕ) (w : StepPath) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun k ↦
    trajectory w k = (0 : Point) ∨ trajectory w k = x

lemma zero_mem_pairVisitTimes (x : Point) (N : ℕ) (w : StepPath) :
    0 ∈ pairVisitTimes x N w := by
  simp [pairVisitTimes, trajectory_zero]

lemma pairVisitTimes_nonempty (x : Point) (N : ℕ) (w : StepPath) :
    (pairVisitTimes x N w).Nonempty :=
  ⟨0, zero_mem_pairVisitTimes x N w⟩

/-- Last visit to `{0,x}` no later than `N`.  Time zero makes the defining
finite set nonempty. -/
noncomputable def lastPairVisit (x : Point) (N : ℕ) (w : StepPath) : ℕ :=
  (pairVisitTimes x N w).max' (pairVisitTimes_nonempty x N w)

lemma lastPairVisit_mem (x : Point) (N : ℕ) (w : StepPath) :
    lastPairVisit x N w ∈ pairVisitTimes x N w := by
  exact Finset.max'_mem _ _

lemma lastPairVisit_le (x : Point) (N : ℕ) (w : StepPath) :
    lastPairVisit x N w ≤ N := by
  have hmem := lastPairVisit_mem x N w
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

lemma lastPairVisit_position (x : Point) (N : ℕ) (w : StepPath) :
    trajectory w (lastPairVisit x N w) = 0 ∨
      trajectory w (lastPairVisit x N w) = x := by
  exact (Finset.mem_filter.mp (lastPairVisit_mem x N w)).2

lemma visit_le_lastPairVisit {x : Point} {N k : ℕ} {w : StepPath}
    (hkN : k ≤ N) (hk : trajectory w k = 0 ∨ trajectory w k = x) :
    k ≤ lastPairVisit x N w := by
  apply Finset.le_max'
  rw [pairVisitTimes, Finset.mem_filter]
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), hk⟩

/-- Last visit at time `k`, with the Boolean recording which of the two
points was visited (`false` for `0`, `true` for `x`). -/
def lastVisitPiece (x : Point) (N : ℕ) (i : Fin (N + 1) × Bool) : Set StepPath :=
  if i.2 then
    {w | lastPairVisit x N w = (i.1 : ℕ) ∧ trajectory w i.1 = x}
  else
    {w | lastPairVisit x N w = (i.1 : ℕ) ∧ trajectory w i.1 = 0}

lemma trajectory_shift_eq_of_endpoint (w : StepPath) (k t : ℕ) (a : Point)
    (hk : trajectory w k = a) :
    trajectory (shiftSteps k w) t = trajectory w (k + t) - a := by
  rw [← hk]
  exact (trajectory_add_sub_trajectory w k t).symm

lemma lastVisitPiece_false_eq {x : Point} {N : ℕ} (k : Fin (N + 1)) :
    lastVisitPiece x N (k, false) =
      {w | trajectory w k = 0} ∩
        {w | shiftSteps k w ∈ avoidsPair x (N - k)} := by
  ext w
  simp only [lastVisitPiece, Bool.false_eq_true, if_false, Set.mem_ofPred_eq,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨hlast, hkzero⟩
    refine ⟨hkzero, ?_⟩
    intro t ht hthorizon
    have hktN : (k : ℕ) + t ≤ N := by omega
    have hshift := trajectory_shift_eq_of_endpoint w k t 0 hkzero
    simp only [sub_zero] at hshift
    constructor
    · intro hz
      have hvis : trajectory w ((k : ℕ) + t) = 0 ∨
          trajectory w ((k : ℕ) + t) = x := Or.inl (hshift.symm.trans hz)
      have hle := visit_le_lastPairVisit hktN hvis
      rw [hlast] at hle
      omega
    · intro hx
      have hvis : trajectory w ((k : ℕ) + t) = 0 ∨
          trajectory w ((k : ℕ) + t) = x := Or.inr (hshift.symm.trans hx)
      have hle := visit_le_lastPairVisit hktN hvis
      rw [hlast] at hle
      omega
  · rintro ⟨hkzero, hfuture⟩
    refine ⟨Nat.le_antisymm ?_
      (visit_le_lastPairVisit (Nat.le_of_lt_succ k.isLt) (Or.inl hkzero)), hkzero⟩
    apply Finset.max'_le
    intro j hj
    have hjparts := Finset.mem_filter.mp hj
    have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hjparts.1)
    by_contra hjk
    have hkj : (k : ℕ) < j := lt_of_not_ge hjk
    let t := j - (k : ℕ)
    have ht : 0 < t := by dsimp [t]; omega
    have hthorizon : t ≤ N - (k : ℕ) := by dsimp [t]; omega
    have havoid := hfuture t ht hthorizon
    have hshift := trajectory_shift_eq_of_endpoint w k t 0 hkzero
    have htime : (k : ℕ) + t = j := by dsimp [t]; omega
    rw [htime, sub_zero] at hshift
    rcases hjparts.2 with hjzero | hjx
    · exact havoid.1 (hshift.trans hjzero)
    · exact havoid.2 (hshift.trans hjx)

lemma lastVisitPiece_true_eq {x : Point} {N : ℕ} (k : Fin (N + 1)) :
    lastVisitPiece x N (k, true) =
      {w | trajectory w k = x} ∩
        {w | shiftSteps k w ∈ avoidsPair (-x) (N - k)} := by
  ext w
  simp only [lastVisitPiece, if_true, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hlast, hkx⟩
    refine ⟨hkx, ?_⟩
    intro t ht hthorizon
    have hktN : (k : ℕ) + t ≤ N := by omega
    have hshift := trajectory_shift_eq_of_endpoint w k t x hkx
    constructor
    · intro hz
      have hvis : trajectory w ((k : ℕ) + t) = 0 ∨
          trajectory w ((k : ℕ) + t) = x := by
        right
        apply sub_eq_zero.mp
        rw [← hshift]
        exact hz
      have hle := visit_le_lastPairVisit hktN hvis
      rw [hlast] at hle
      omega
    · intro hnegx
      have hpos : trajectory w ((k : ℕ) + t) = 0 := by
        have := congrArg (fun z : Point ↦ z + x) (hshift.symm.trans hnegx)
        simpa [sub_eq_add_neg, add_assoc] using this
      have hle := visit_le_lastPairVisit (x := x) hktN (Or.inl hpos)
      rw [hlast] at hle
      omega
  · rintro ⟨hkx, hfuture⟩
    refine ⟨Nat.le_antisymm ?_
      (visit_le_lastPairVisit (Nat.le_of_lt_succ k.isLt) (Or.inr hkx)), hkx⟩
    apply Finset.max'_le
    intro j hj
    have hjparts := Finset.mem_filter.mp hj
    have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hjparts.1)
    by_contra hjk
    have hkj : (k : ℕ) < j := lt_of_not_ge hjk
    let t := j - (k : ℕ)
    have ht : 0 < t := by dsimp [t]; omega
    have hthorizon : t ≤ N - (k : ℕ) := by dsimp [t]; omega
    have havoid := hfuture t ht hthorizon
    have hshift := trajectory_shift_eq_of_endpoint w k t x hkx
    have htime : (k : ℕ) + t = j := by dsimp [t]; omega
    rw [htime] at hshift
    rcases hjparts.2 with hjzero | hjx
    · apply havoid.2
      rw [hshift, hjzero, zero_sub]
    · apply havoid.1
      rw [hshift, hjx, sub_self]

lemma measurableSet_lastVisitPiece (x : Point) (N : ℕ)
    (i : Fin (N + 1) × Bool) : MeasurableSet (lastVisitPiece x N i) := by
  rcases i with ⟨k, b⟩
  cases b
  · rw [lastVisitPiece_false_eq]
    exact (measurableSet_eq_fun
      ((measurable_pi_apply (k : ℕ)).comp measurable_trajectory) measurable_const).inter
      ((measurable_shiftSteps k) (measurableSet_avoidsPair x (N - k)))
  · rw [lastVisitPiece_true_eq]
    exact (measurableSet_eq_fun
      ((measurable_pi_apply (k : ℕ)).comp measurable_trajectory) measurable_const).inter
      ((measurable_shiftSteps k) (measurableSet_avoidsPair (-x) (N - k)))

lemma mem_lastVisitPiece_time {x : Point} {N : ℕ}
    {i : Fin (N + 1) × Bool} {w : StepPath} (hw : w ∈ lastVisitPiece x N i) :
    lastPairVisit x N w = (i.1 : ℕ) := by
  unfold lastVisitPiece at hw
  split at hw <;> exact hw.1

lemma lastVisitPiece_pairwiseDisjoint {x : Point} {N : ℕ} (hx : x ≠ 0) :
    ((Finset.univ : Finset (Fin (N + 1) × Bool)) : Set (Fin (N + 1) × Bool)).PairwiseDisjoint
      (lastVisitPiece x N) := by
  intro i _ j _ hij
  change Disjoint (lastVisitPiece x N i) (lastVisitPiece x N j)
  rw [Set.disjoint_left]
  intro w hwi hwj
  have htime : i.1 = j.1 := by
    apply Fin.ext
    exact (mem_lastVisitPiece_time hwi).symm.trans (mem_lastVisitPiece_time hwj)
  by_cases hbool : i.2 = j.2
  · apply hij
    exact Prod.ext htime hbool
  · rcases i with ⟨i, bi⟩
    rcases j with ⟨j, bj⟩
    cases bi <;> cases bj
    · exact (hbool rfl).elim
    · simp only [lastVisitPiece, Bool.false_eq_true, if_false, if_true,
        Set.mem_ofPred_eq] at hwi hwj
      simp only at htime
      subst j
      exact hx (hwj.2.symm.trans hwi.2)
    · simp only [lastVisitPiece, Bool.false_eq_true, if_false, if_true,
        Set.mem_ofPred_eq] at hwi hwj
      simp only at htime
      subst j
      exact hx (hwi.2.symm.trans hwj.2)
    · exact (hbool rfl).elim

lemma iUnion_lastVisitPiece (x : Point) (N : ℕ) :
    (⋃ i ∈ (Finset.univ : Finset (Fin (N + 1) × Bool)), lastVisitPiece x N i) =
      (Set.univ : Set StepPath) := by
  ext w
  simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, iff_true]
  let k : Fin (N + 1) :=
    ⟨lastPairVisit x N w, Nat.lt_succ_of_le (lastPairVisit_le x N w)⟩
  rcases lastPairVisit_position x N w with hzero | hx
  · refine ⟨(k, false), True.intro, ?_⟩
    exact ⟨rfl, hzero⟩
  · refine ⟨(k, true), True.intro, ?_⟩
    exact ⟨rfl, hx⟩

lemma lastVisitPiece_measureReal_false (x : Point) (N : ℕ) (k : Fin (N + 1)) :
    fairSteps.real (lastVisitPiece x N (k, false)) =
      endpointProbabilityReal k 0 * avoidanceProbability x (N - k) := by
  rw [lastVisitPiece_false_eq]
  exact endpoint_inter_shiftAvoids_measureReal k (N - k) 0 x

lemma lastVisitPiece_measureReal_true (x : Point) (N : ℕ) (k : Fin (N + 1)) :
    fairSteps.real (lastVisitPiece x N (k, true)) =
      endpointProbabilityReal k x * avoidanceProbability x (N - k) := by
  rw [lastVisitPiece_true_eq, endpoint_inter_shiftAvoids_measureReal,
    avoidanceProbability_neg]

/-- Exact finite last-exit convolution for a genuine two-point set. -/
theorem lastExit_convolution {x : Point} (hx : x ≠ 0) (N : ℕ) :
    1 = ∑ k ∈ Finset.range (N + 1),
      (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
        avoidanceProbability x (N - k) := by
  have hdis := lastVisitPiece_pairwiseDisjoint (x := x) (N := N) hx
  have hmeasure := MeasureTheory.measureReal_biUnion_finset (μ := fairSteps)
    hdis (fun i _ ↦ measurableSet_lastVisitPiece x N i)
    (fun _ _ ↦ by finiteness)
  rw [iUnion_lastVisitPiece] at hmeasure
  have huniv : fairSteps.real (Set.univ : Set StepPath) = 1 := by
    rw [measureReal_def, measure_univ]
    simp
  rw [huniv] at hmeasure
  have hprod :
      (∑ i : Fin (N + 1) × Bool, fairSteps.real (lastVisitPiece x N i)) =
        ∑ k : Fin (N + 1),
          (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
            avoidanceProbability x (N - k) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_bool, lastVisitPiece_measureReal_true,
      lastVisitPiece_measureReal_false]
    ring
  rw [hprod] at hmeasure
  calc
    1 = ∑ k : Fin (N + 1),
        (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
          avoidanceProbability x (N - k) := hmeasure
    _ = ∑ k ∈ Finset.range (N + 1),
        (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
          avoidanceProbability x (N - k) :=
      Fin.sum_univ_eq_sum_range
        (fun k ↦ (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
          avoidanceProbability x (N - k)) (N + 1)

/-! ## Bounding the two pieces of the convolution -/

lemma pairEndpointProbabilityReal_nonneg (k : ℕ) (x : Point) :
    0 ≤ endpointProbabilityReal k 0 + endpointProbabilityReal k x :=
  add_nonneg (endpointProbabilityReal_nonneg k 0) (endpointProbabilityReal_nonneg k x)

lemma pairEndpointProbabilityReal_le (k : ℕ) (x : Point) :
    endpointProbabilityReal k 0 + endpointProbabilityReal k x ≤
      4 / (k + 1 : ℝ) := by
  have h0 := endpointProbabilityReal_le k 0
  have hx := endpointProbabilityReal_le k x
  calc
    endpointProbabilityReal k 0 + endpointProbabilityReal k x ≤
        2 / (k + 1 : ℝ) + 2 / (k + 1 : ℝ) := add_le_add h0 hx
    _ = 4 / (k + 1 : ℝ) := by ring

lemma sum_pairEndpointProbabilityReal_le (M : ℕ) (x : Point) :
    (∑ k ∈ Finset.range M,
        (endpointProbabilityReal k 0 + endpointProbabilityReal k x)) ≤
      4 * (harmonic M : ℝ) := by
  calc
    (∑ k ∈ Finset.range M,
        (endpointProbabilityReal k 0 + endpointProbabilityReal k x)) ≤
        ∑ k ∈ Finset.range M, 4 / (k + 1 : ℝ) := by
      exact Finset.sum_le_sum fun k _ ↦ pairEndpointProbabilityReal_le k x
    _ = 4 * (harmonic M : ℝ) := by
      calc
        (∑ k ∈ Finset.range M, 4 / (k + 1 : ℝ)) =
            4 * ∑ k ∈ Finset.range M, 1 / (k + 1 : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = 4 * (harmonic M : ℝ) := by
          congr 1
          simp [harmonic, one_div]

lemma lastExit_prefix_le {x : Point} (n : ℕ) :
    (∑ k ∈ Finset.range (7 * n + 1),
        (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
          avoidanceProbability x (8 * n - k)) ≤
      avoidanceProbability x n * (4 * (harmonic (7 * n + 1) : ℝ)) := by
  calc
    (∑ k ∈ Finset.range (7 * n + 1),
        (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
          avoidanceProbability x (8 * n - k)) ≤
        ∑ k ∈ Finset.range (7 * n + 1),
          (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
            avoidanceProbability x n := by
      apply Finset.sum_le_sum
      intro k hk
      have hk7 : k ≤ 7 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hn : n ≤ 8 * n - k := by omega
      exact mul_le_mul_of_nonneg_left
        (avoidanceProbability_antitone x hn)
        (pairEndpointProbabilityReal_nonneg k x)
    _ = avoidanceProbability x n *
        (∑ k ∈ Finset.range (7 * n + 1),
          (endpointProbabilityReal k 0 + endpointProbabilityReal k x)) := by
      calc
        (∑ k ∈ Finset.range (7 * n + 1),
            (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
              avoidanceProbability x n) =
            (∑ k ∈ Finset.range (7 * n + 1),
              (endpointProbabilityReal k 0 + endpointProbabilityReal k x)) *
                avoidanceProbability x n := by
              rw [Finset.sum_mul]
        _ = _ := mul_comm _ _
    _ ≤ avoidanceProbability x n * (4 * (harmonic (7 * n + 1) : ℝ)) := by
      gcongr
      · exact avoidanceProbability_nonneg x n
      · exact sum_pairEndpointProbabilityReal_le (7 * n + 1) x

lemma lastExit_tail_le {x : Point} {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.Ico (7 * n + 1) (8 * n + 1),
        (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
          avoidanceProbability x (8 * n - k)) ≤ 4 / 7 := by
  calc
    (∑ k ∈ Finset.Ico (7 * n + 1) (8 * n + 1),
        (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
          avoidanceProbability x (8 * n - k)) ≤
        ∑ _k ∈ Finset.Ico (7 * n + 1) (8 * n + 1),
          (4 : ℝ) / (7 * n + 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkmem := Finset.mem_Ico.mp hk
      have hpnonneg := pairEndpointProbabilityReal_nonneg k x
      calc
        (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
            avoidanceProbability x (8 * n - k) ≤
            endpointProbabilityReal k 0 + endpointProbabilityReal k x := by
          exact mul_le_of_le_one_right hpnonneg
            (avoidanceProbability_le_one x (8 * n - k))
        _ ≤ 4 / (k + 1 : ℝ) := pairEndpointProbabilityReal_le k x
        _ ≤ 4 / (7 * n + 2 : ℝ) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          have hkR : ((7 * n + 2 : ℕ) : ℝ) ≤ k + 1 := by
            exact_mod_cast (show 7 * n + 2 ≤ k + 1 by omega)
          norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hkR ⊢
          exact mul_le_mul_of_nonneg_left hkR (by norm_num)
    _ = (n : ℝ) * (4 / (7 * n + 2 : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.Ico (7 * n + 1) (8 * n + 1)).card = n := by
        simp
        omega
      rw [hcard]
    _ ≤ 4 / 7 := by
      field_simp
      nlinarith

/-- Explicit logarithmic two-point survival estimate.  Constants are kept
visible because later applications only use the order `1 / log n`. -/
theorem avoidanceProbability_lower_log_of_ne {x : Point} (hx : x ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    3 / (28 * (1 + Real.log (7 * n + 1 : ℝ))) ≤
      avoidanceProbability x n := by
  let f : ℕ → ℝ := fun k ↦
    (endpointProbabilityReal k 0 + endpointProbabilityReal k x) *
      avoidanceProbability x (8 * n - k)
  have hconv := lastExit_convolution hx (8 * n)
  have hsplit := Finset.sum_range_add_sum_Ico f
    (show 7 * n + 1 ≤ 8 * n + 1 by omega)
  have htotal : 1 =
      (∑ k ∈ Finset.range (7 * n + 1), f k) +
        ∑ k ∈ Finset.Ico (7 * n + 1) (8 * n + 1), f k := by
    rw [hsplit]
    simpa [f] using hconv
  have hprefix := lastExit_prefix_le (x := x) n
  have htail := lastExit_tail_le (x := x) hn
  change (∑ k ∈ Finset.range (7 * n + 1), f k) ≤ _ at hprefix
  change (∑ k ∈ Finset.Ico (7 * n + 1) (8 * n + 1), f k) ≤ _ at htail
  have hcore : (3 / 7 : ℝ) ≤
      avoidanceProbability x n * (4 * (harmonic (7 * n + 1) : ℝ)) := by
    linarith
  have hHpos : 0 < (harmonic (7 * n + 1) : ℝ) := by
    exact_mod_cast harmonic_pos (by omega : 7 * n + 1 ≠ 0)
  have hraw : 3 / (28 * (harmonic (7 * n + 1) : ℝ)) ≤
      avoidanceProbability x n := by
    apply (div_le_iff₀ (by positivity : 0 < 28 * (harmonic (7 * n + 1) : ℝ))).2
    nlinarith
  have hHlog : (harmonic (7 * n + 1) : ℝ) ≤
      1 + Real.log (7 * n + 1 : ℝ) := by
    exact_mod_cast harmonic_le_one_add_log (7 * n + 1)
  have hDpos : 0 < 1 + Real.log (7 * n + 1 : ℝ) := hHpos.trans_le hHlog
  calc
    3 / (28 * (1 + Real.log (7 * n + 1 : ℝ))) ≤
        3 / (28 * (harmonic (7 * n + 1) : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    _ ≤ avoidanceProbability x n := hraw

/-- Conventional `c / log n` form of the bound, with an explicit universal
constant. -/
theorem avoidanceProbability_lower_one_div_log_of_ne {x : Point} (hx : x ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    1 / (100 * Real.log n) ≤ avoidanceProbability x n := by
  have hbase := avoidanceProbability_lower_log_of_ne hx (show 0 < n by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hfactor : 0 ≤ ((n : ℝ) - 2) *
      ((n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 4 * n + 1) := by
    positivity
  have hpoly : (7 * (n : ℝ) + 1) ≤ (n : ℝ) ^ 4 := by
    nlinarith
  have hlogpoly : Real.log (7 * n + 1 : ℝ) ≤ 4 * Real.log n := by
    calc
      Real.log (7 * n + 1 : ℝ) ≤ Real.log ((n : ℝ) ^ 4) := by
        apply Real.log_le_log (by positivity)
        exact hpoly
      _ = 4 * Real.log n := by rw [Real.log_pow]; norm_num
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hlogMono : Real.log 2 ≤ Real.log n := by
    apply Real.log_le_log (by norm_num)
    exact hnR
  have hone : (1 : ℝ) ≤ 2 * Real.log n := by nlinarith
  have hden : 1 + Real.log (7 * n + 1 : ℝ) ≤ 6 * Real.log n := by
    linarith
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hDpos : 0 < 1 + Real.log (7 * n + 1 : ℝ) := by
    have : (1 : ℝ) < 7 * n + 1 := by
      exact_mod_cast (show 1 < 7 * n + 1 by omega)
    nlinarith [Real.log_pos this]
  calc
    1 / (100 * Real.log n) ≤
        3 / (28 * (1 + Real.log (7 * n + 1 : ℝ))) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    _ ≤ avoidanceProbability x n := hbase

/-- The same explicit estimate also covers `x = 0`; compare with avoidance
of the origin and one fixed neighboring point. -/
theorem avoidanceProbability_lower_log (x : Point) {n : ℕ} (hn : 0 < n) :
    3 / (28 * (1 + Real.log (7 * n + 1 : ℝ))) ≤
      avoidanceProbability x n := by
  by_cases hx : x = 0
  · subst x
    let e : Point := directionVector 0
    have he : e ≠ 0 := by
      intro h
      norm_num [e, directionVector] at h
    have hlower := avoidanceProbability_lower_log_of_ne he hn
    have hsubset : avoidsPair e n ⊆ avoidsPair 0 n := by
      intro w hw k hk hkn
      have h := hw k hk hkn
      exact ⟨h.1, h.1⟩
    exact hlower.trans (MeasureTheory.measureReal_mono hsubset)
  · exact avoidanceProbability_lower_log_of_ne hx hn

theorem avoidanceProbability_lower_one_div_log (x : Point) {n : ℕ} (hn : 2 ≤ n) :
    1 / (100 * Real.log n) ≤ avoidanceProbability x n := by
  by_cases hx : x = 0
  · subst x
    let e : Point := directionVector 0
    have he : e ≠ 0 := by
      intro h
      norm_num [e, directionVector] at h
    have hlower := avoidanceProbability_lower_one_div_log_of_ne he hn
    have hsubset : avoidsPair e n ⊆ avoidsPair 0 n := by
      intro w hw k hk hkn
      have h := hw k hk hkn
      exact ⟨h.1, h.1⟩
    exact hlower.trans (MeasureTheory.measureReal_mono hsubset)
  · exact avoidanceProbability_lower_one_div_log_of_ne hx hn

/-- Increment-space form, convenient after a strong-Markov restart. -/
theorem fairSteps_avoidsPair_lower_log (x : Point) {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal (1 / (100 * Real.log n)) ≤ fairSteps (avoidsPair x n) := by
  apply (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).2
  exact avoidanceProbability_lower_one_div_log x hn

/-! ## Canonical walk-space statement -/

lemma simpleRandomWalk_walkAvoidsTwoPointsThrough_toReal (x : Point) (n : ℕ) :
    (simpleRandomWalk (TwoPointAvoidance.walkAvoidsTwoPointsThrough x n)).toReal =
      avoidanceProbability x n := by
  rw [simpleRandomWalk, Measure.map_apply measurable_trajectory
    (TwoPointAvoidance.measurableSet_walkAvoidsTwoPointsThrough x n)]
  rfl

/-- Uniform logarithmic two-point avoidance in the exact canonical walk law.
This is the lower-bound half of HLOZ (4.4), with explicit constants. -/
theorem simpleRandomWalk_walkAvoidsTwoPointsThrough_lower_log
    (x : Point) {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal (1 / (100 * Real.log n)) ≤
      simpleRandomWalk (TwoPointAvoidance.walkAvoidsTwoPointsThrough x n) := by
  apply (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).2
  rw [simpleRandomWalk_walkAvoidsTwoPointsThrough_toReal]
  exact avoidanceProbability_lower_one_div_log x hn



end TwoPointLogAvoidance
end H3Walk

end


-- Adapted from Lower.lean in the cited public development.
section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace H3Walk.Lower

variable {Omega : Type*} {m0 : MeasurableSpace Omega} {mu : Measure Omega}
  {F : Filtration Nat m0} {events : Nat -> Set Omega}

/-! ## Sigma-algebras at increasing stopping times -/

/-- An increasing sequence of stopping times induces a filtration by taking
the sigma-algebra available at each stopping time.  For HLOZ's lower bound,
the sequence is `m ↦ T_(m+1)^1`. -/
noncomputable def filtrationAtIncreasingStoppingTimes
    (base : Filtration Nat m0) (tau : Nat -> Omega -> WithTop Nat)
    (htau : ∀ n, IsStoppingTime base (tau n)) (htau_mono : Monotone tau) :
    Filtration Nat m0 where
  seq n := (htau n).measurableSpace
  mono' := by
    intro i j hij
    exact IsStoppingTime.measurableSpace_mono (htau i) (htau j) (htau_mono hij)
  le' n := (htau n).measurableSpace_le

/-- In discrete time, the strict-order event `{tau < pi}` is measurable in
the sigma-algebra at the right-hand stopping time.  This is the exact fact
needed for `M_m^k = {T_m^k < T_(m+1)^1}` to be visible at `T_(m+1)^1`. -/
theorem measurableSet_stoppingTime_lt_right
    {base : Filtration Nat m0} {tau pi : Omega -> WithTop Nat}
    (htau : IsStoppingTime base tau) (hpi : IsStoppingTime base pi) :
    MeasurableSet[hpi.measurableSpace] {omega | tau omega < pi omega} := by
  have hle : MeasurableSet[hpi.measurableSpace] {omega | tau omega ≤ pi omega} :=
    IsStoppingTime.measurableSet_stopping_time_le htau hpi
  have heq : MeasurableSet[hpi.measurableSpace] {omega | tau omega = pi omega} := by
    simpa only [eq_comm] using
      (IsStoppingTime.measurableSet_eq_stopping_time hpi htau)
  convert hle.diff heq using 1
  ext omega
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, lt_iff_le_and_ne]

/-! ## The two-stage tower estimate -/

/-- The tower calculation used to combine the two successive costs in the
creation of a second and a third favorite site.  If `B` is visible at the
intermediate sigma-algebra, the conditional cost of `C` there is at least
`a`, and the earlier conditional cost of `B` is at least `b`, then the earlier
conditional cost of `B ∩ C` is at least `a * b`.

This is a purely measure-theoretic lemma; its proof uses conditional-
expectation monotonicity, pull-out, and the tower property. -/
theorem condExp_indicator_inter_lower_bound
    [IsProbabilityMeasure mu] {mG mH : MeasurableSpace Omega}
    (hGH : mG ≤ mH) (hH : mH ≤ m0) {B C : Set Omega}
    (hB : MeasurableSet[mH] B) (hC : @MeasurableSet Omega m0 C)
    {a b : Real} (ha : 0 ≤ a)
    (hCcond : ∀ᵐ omega ∂mu,
      a ≤ (mu[C.indicator (1 : Omega -> Real) | mH]) omega)
    (hBcond : ∀ᵐ omega ∂mu,
      b ≤ (mu[B.indicator (1 : Omega -> Real) | mG]) omega) :
    ∀ᵐ omega ∂mu,
      a * b ≤ (mu[(B ∩ C).indicator (1 : Omega -> Real) | mG]) omega := by
  let iB : Omega -> Real := B.indicator 1
  let iC : Omega -> Real := C.indicator 1
  have hBglobal : @MeasurableSet Omega m0 B := hH B hB
  have hiB : Integrable iB mu := (integrable_const 1).indicator hBglobal
  have hiC : Integrable iC mu := (integrable_const 1).indicator hC
  have hinter : (B ∩ C).indicator (1 : Omega -> Real) = iB * iC := by
    funext omega
    by_cases hBo : omega ∈ B <;> by_cases hCo : omega ∈ C <;>
      simp [iB, iC, hBo, hCo]
  have hiBC : Integrable ((B ∩ C).indicator (1 : Omega -> Real)) mu :=
    (integrable_const 1).indicator (hBglobal.inter hC)
  have hprod : Integrable (iB * iC) mu := by simpa only [← hinter] using hiBC
  have hpull :
      mu[iB * iC | mH] =ᵐ[mu] iB * mu[iC | mH] := by
    exact condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_one.indicator hB) hprod hiC
  have hinner :
      (fun omega => a * iB omega) ≤ᵐ[mu]
        mu[(B ∩ C).indicator (1 : Omega -> Real) | mH] := by
    rw [hinter]
    filter_upwards [hCcond, hpull] with omega hCo hpull_o
    rw [hpull_o]
    by_cases hBo : omega ∈ B
    · simpa [iB, hBo] using hCo
    · simp [iB, hBo]
  have hmono :
      mu[fun omega => a * iB omega | mG] ≤ᵐ[mu]
        mu[mu[(B ∩ C).indicator (1 : Omega -> Real) | mH] | mG] := by
    exact condExp_mono (hiB.const_mul a) integrable_condExp hinner
  have htower :
      mu[mu[(B ∩ C).indicator (1 : Omega -> Real) | mH] | mG] =ᵐ[mu]
        mu[(B ∩ C).indicator (1 : Omega -> Real) | mG] :=
    condExp_condExp_of_le hGH hH
  have hscale :
      mu[fun omega => a * iB omega | mG] =ᵐ[mu]
        fun omega => a * (mu[iB | mG]) omega := by
    exact condExp_mul_of_stronglyMeasurable_left
      stronglyMeasurable_const (hiB.const_mul a) hiB
  filter_upwards [hmono, htower, hscale, hBcond]
    with omega hmono_o htower_o hscale_o hB_o
  change b ≤ (mu[iB | mG]) omega at hB_o
  calc
    a * b ≤ a * (mu[iB | mG]) omega := mul_le_mul_of_nonneg_left hB_o ha
    _ = (mu[fun omega => a * iB omega | mG]) omega := hscale_o.symm
    _ ≤ (mu[mu[(B ∩ C).indicator (1 : Omega -> Real) | mH] | mG]) omega := hmono_o
    _ = (mu[(B ∩ C).indicator (1 : Omega -> Real) | mG]) omega := htower_o

/-- Conditional-probability partial sums, with the indexing used in Lévy's
generalized Borel--Cantelli theorem. -/
noncomputable def conditionalProbabilitySum
    (F : Filtration Nat m0) (mu : Measure Omega) (events : Nat -> Set Omega)
    (n : Nat) (omega : Omega) : Real :=
  ∑ k ∈ Finset.range n,
    (mu[(events (k + 1)).indicator (1 : Omega -> Real) | F k]) omega

/-- A pointwise lower bound for all summands transfers divergence to the
conditional-probability partial sums. -/
theorem ae_conditionalProbabilitySum_tendsto_of_lower_bound
    [IsFiniteMeasure mu] (lower : Nat -> Real)
    (hlower : Tendsto (fun n => ∑ k ∈ Finset.range n, lower k) atTop atTop)
    (hbound : ∀ᵐ omega ∂mu, ∀ k,
      lower k ≤
        (mu[(events (k + 1)).indicator (1 : Omega -> Real) | F k]) omega) :
    ∀ᵐ omega ∂mu,
      Tendsto
        (fun n => conditionalProbabilitySum F mu events n omega)
        atTop atTop := by
  filter_upwards [hbound] with omega homega
  apply Filter.tendsto_atTop_mono (fun n => ?_) hlower
  exact Finset.sum_le_sum fun k _ => homega k

/-- If adapted events have conditionally probability at least a positive
constant times `1 / (k + 1)`, they occur infinitely often almost surely. -/
theorem ae_frequently_mem_of_harmonic_conditional_lower_bound
    [IsFiniteMeasure mu] (hmeas : ∀ n, MeasurableSet[F n] (events n))
    {c : Real} (hc : 0 < c)
    (hbound : ∀ᵐ omega ∂mu, ∀ k,
      c / (k + 1 : Nat) ≤
        (mu[(events (k + 1)).indicator (1 : Omega -> Real) | F k]) omega) :
    ∀ᵐ omega ∂mu, ∃ᶠ n in atTop, omega ∈ events n := by
  have hharmonic :
      Tendsto (fun n => ∑ k ∈ Finset.range n, c / (k + 1 : Nat)) atTop atTop := by
    have h :=
      (Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop hc
    convert h using 1
    funext n
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    norm_num [div_eq_mul_inv]
  have hdiv := ae_conditionalProbabilitySum_tendsto_of_lower_bound
    (fun k => c / (k + 1 : Nat)) hharmonic hbound
  filter_upwards [MeasureTheory.ae_mem_limsup_atTop_iff mu hmeas, hdiv]
    with omega hiff homega
  exact mem_limsup_iff_frequently_mem.mp (hiff.mpr homega)

/-- The eventual version of the harmonic conditional Borel--Cantelli
criterion.  This is the form needed for estimates deduced from an asymptotic
tail bound: no control of the finitely many initial events is required. -/
theorem ae_frequently_mem_of_eventually_harmonic_conditional_lower_bound
    [IsFiniteMeasure mu] (hmeas : ∀ n, MeasurableSet[F n] (events n))
    {c : Real} (hc : 0 < c)
    (hbound : ∀ᵐ omega ∂mu, ∀ᶠ k in atTop,
      c / (k + 1 : Nat) ≤
        (mu[(events (k + 1)).indicator (1 : Omega -> Real) | F k]) omega) :
    ∀ᵐ omega ∂mu, ∃ᶠ n in atTop, omega ∈ events n := by
  have hnonneg : ∀ᵐ omega ∂mu, ∀ k,
      0 ≤ (mu[(events (k + 1)).indicator (1 : Omega -> Real) | F k]) omega := by
    rw [ae_all_iff]
    intro k
    exact condExp_nonneg (Filter.Eventually.of_forall fun omega => by
      by_cases h : omega ∈ events (k + 1) <;> simp [Set.indicator, h])
  have hdiv : ∀ᵐ omega ∂mu,
      Tendsto (fun n => conditionalProbabilitySum F mu events n omega)
        atTop atTop := by
    filter_upwards [hbound, hnonneg] with omega homega hnonneg_o
    obtain ⟨K, hK⟩ := eventually_atTop.mp homega
    have hscaled : Tendsto
        (fun n => ∑ k ∈ Finset.range n,
          (c / (K + 1 : Nat)) * (1 / (k + 1 : Nat) : ℝ)) atTop atTop := by
      have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
        (div_pos hc (by positivity : (0 : ℝ) < (K + 1 : ℕ)))
      convert h using 1
      funext n
      rw [Finset.mul_sum]
      simp only [Nat.cast_add, Nat.cast_one]
    have htail : Tendsto
        (fun n => ∑ k ∈ Finset.range n, c / (K + k + 1 : Nat))
        atTop atTop := by
      apply Filter.tendsto_atTop_mono (fun n => ?_) hscaled
      apply Finset.sum_le_sum
      intro k _
      have hden : ((K + k + 1 : ℕ) : ℝ) ≤
          ((K + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
        nlinarith [mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
          (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc
        (c / (K + 1 : Nat)) * (1 / (k + 1 : Nat) : ℝ) =
            c / ((K + 1 : ℕ) * (k + 1 : ℕ)) := by
              push_cast
              field_simp
        _ ≤ c / (K + k + 1 : Nat) := by
          exact div_le_div_of_nonneg_left hc.le (by positivity) hden
    apply (Filter.tendsto_add_atTop_iff_nat K).mp
    apply Filter.tendsto_atTop_mono (fun n => ?_) htail
    rw [conditionalProbabilitySum, Nat.add_comm, Finset.sum_range_add]
    have htailLe :
        (∑ k ∈ Finset.range n, c / (K + k + 1 : Nat)) ≤
          ∑ k ∈ Finset.range n,
            (mu[(events (K + k + 1)).indicator (1 : Omega -> Real) |
              F (K + k)]) omega := by
      exact Finset.sum_le_sum fun k _ => hK (K + k) (by omega)
    have hprefix : 0 ≤ ∑ k ∈ Finset.range K,
        (mu[(events (k + 1)).indicator (1 : Omega -> Real) | F k]) omega :=
      Finset.sum_nonneg fun k _ => hnonneg_o k
    exact htailLe.trans (le_add_of_nonneg_left hprefix)
  filter_upwards [MeasureTheory.ae_mem_limsup_atTop_iff mu hmeas, hdiv]
    with omega hiff homega
  exact mem_limsup_iff_frequently_mem.mp (hiff.mpr homega)

end H3Walk.Lower

end


-- Adapted from StoppedInsertion.lean in the cited public development.
section
open MeasureTheory Set

namespace H3Walk.StoppedInsertion

def extendPrefix {n : ℕ} (u : Fin n → Direction) : StepPath :=
  fun q ↦ if h : q < n then u ⟨q, h⟩ else 0

/-- The trajectory prefix reconstructed from exactly `n` increments. -/
def trajectoryPrefix {n : ℕ} (u : Fin n → Direction) : Fin (n + 1) → Point :=
  fun j ↦ trajectory (extendPrefix u) j

theorem trajectoryPrefix_stepPrefix (ω : StepPath) (n : ℕ) :
    trajectoryPrefix (stepPrefix n ω) = pathPrefix (trajectory ω) n := by
  funext j
  simp only [trajectoryPrefix, pathPrefix, trajectory]
  apply Finset.sum_congr rfl
  intro q hq
  have hqn : q < n :=
    (Finset.mem_range.mp hq).trans_le (Nat.le_of_lt_succ j.isLt)
  change directionVector (if h : q < n then ω q else 0) = directionVector (ω q)
  simp [hqn]

/-- The threshold count through time `n`, viewed as a function of precisely
the first `n` increments. -/
def thresholdCountPrefix (n m : ℕ) (u : Fin n → Direction) : ℕ :=
  let p := trajectoryPrefix u
  ((visitedPrefix p).filter fun x ↦ m ≤ localTimePrefix p x).card

theorem thresholdCountPrefix_stepPrefix (ω : StepPath) (n m : ℕ) :
    thresholdCountPrefix n m (stepPrefix n ω) = thresholdCount (trajectory ω) n m := by
  simp only [thresholdCountPrefix, thresholdCount, thresholdSites]
  rw [trajectoryPrefix_stepPrefix]
  rfl

/-- Reaching the level/count threshold by deterministic time `n` is observable
from the first `n` increments. -/
theorem measurableSet_thresholdCount_ge (n m k : ℕ) :
    MeasurableSet[incrementFiltration n]
      {ω : StepPath | k ≤ thresholdCount (trajectory ω) n m} := by
  rw [incrementFiltration_apply]
  let C : Set (Fin n → Direction) := {u | k ≤ thresholdCountPrefix n m u}
  have hC : MeasurableSet C := (Set.to_countable C).measurableSet
  have heq : {ω : StepPath | k ≤ thresholdCount (trajectory ω) n m} =
      stepPrefix n ⁻¹' C := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, C]
    rw [thresholdCountPrefix_stepPrefix]
  rw [heq]
  exact ⟨C, hC, rfl⟩

end H3Walk.StoppedInsertion

end


-- Adapted from HLOZPathEvents.lean in the cited public development.
section
open MeasureTheory Set

namespace H3Walk.HLOZPathEvents

def ThresholdCreation (s : WalkPath) (m k n : ℕ) : Prop :=
  k ≤ thresholdCount s n m ∧ ∀ q < n, thresholdCount s q m < k

def thresholdCreationSet (m k n : ℕ) : Set WalkPath :=
  {s | ThresholdCreation s m k n}

lemma thresholdCount_eq_of_creation {s : WalkPath} {m k n : ℕ}
    (hk : 0 < k) (h : ThresholdCreation s m k n) :
    thresholdCount s n m = k := by
  apply Nat.le_antisymm ?_ h.1
  cases n with
  | zero =>
      have hle := thresholdCount_le_time_add_one s 0 m
      omega
  | succ q =>
      have hprev := h.2 q (Nat.lt_succ_self q)
      have hstep := thresholdCount_succ_le s q m
      omega

lemma position_mem_thresholdSites_of_creation {s : WalkPath} {m k n : ℕ}
    (hk : 0 < k) (h : ThresholdCreation s m k n) :
    s n ∈ thresholdSites s n m := by
  cases n with
  | zero =>
      have hcount : 0 < thresholdCount s 0 m := hk.trans_le h.1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hcount
      have hxv := (mem_thresholdSites s 0 m x).mp hx |>.1
      have hxeq : x = s 0 := by
        simpa [visitedSites, visitedPrefix, pathPrefix] using hxv
      simpa [hxeq] using hx
  | succ q =>
      have hcount : thresholdCount s (q + 1) m = k :=
        thresholdCount_eq_of_creation hk h
      have hprev : thresholdCount s q m < k := h.2 q (Nat.lt_succ_self q)
      by_contra hnot
      have hsub : thresholdSites s (q + 1) m ⊆ thresholdSites s q m := by
        intro x hx
        have hx' := thresholdSites_succ_subset_insert s q m hx
        rw [Finset.mem_insert] at hx'
        rcases hx' with hnew | hold
        · subst x
          exact (hnot hx).elim
        · exact hold
      have hcard := Finset.card_le_card hsub
      change thresholdCount s (q + 1) m ≤ thresholdCount s q m at hcard
      omega

lemma thresholdCreation_natFind {s : WalkPath} {m k : ℕ}
    (h : ReachesThreshold s m k) : ThresholdCreation s m k (Nat.find h) := by
  refine ⟨Nat.find_spec h, ?_⟩
  intro q hq
  exact Nat.lt_of_not_ge (Nat.find_min h hq)

end H3Walk.HLOZPathEvents

end


-- Adapted from LowerAssembly.lean in the cited public development.
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace H3Walk.LowerAssembly

open Lower

/-! ## The level clocks on increment space -/

/-- Pullback of `T_m^k` from canonical walk space to IID increment space. -/
noncomputable def levelTimeSteps (m k : ℕ) (omega : StepPath) : WithTop ℕ :=
  thresholdTime (trajectory omega) m k

theorem levelTimeSteps_le_iff (m k n : ℕ) (omega : StepPath) :
    levelTimeSteps m k omega ≤ n ↔
      k ≤ thresholdCount (trajectory omega) n m := by
  by_cases hreach : ReachesThreshold (trajectory omega) m k
  · rw [levelTimeSteps, thresholdTime_eq_coe _ _ _ hreach]
    norm_cast
    constructor
    · intro hfind
      exact (Nat.find_spec hreach).trans
        (thresholdCount_mono_time (trajectory omega) m hfind)
    · exact Nat.find_min' hreach
  · have hright : ¬k ≤ thresholdCount (trajectory omega) n m := by
      intro h
      exact hreach ⟨n, h⟩
    rw [levelTimeSteps, (thresholdTime_eq_top_iff _ _ _).mpr hreach]
    simp [hright]

/-- Every pulled-back level clock is a stopping time for the natural
increment filtration. -/
theorem isStoppingTime_levelTimeSteps (m k : ℕ) :
    IsStoppingTime incrementFiltration (levelTimeSteps m k) := by
  intro n
  convert StoppedInsertion.measurableSet_thresholdCount_ge n m k using 1
  ext omega
  exact levelTimeSteps_le_iff m k n omega

theorem levelTimeSteps_mono_level (k : ℕ) :
    Monotone fun m ↦ levelTimeSteps m k := by
  intro m q hmq omega
  exact thresholdTime_mono_level (trajectory omega) k hmq

theorem levelTimeSteps_mono_count (m : ℕ) :
    Monotone fun k ↦ levelTimeSteps m k := by
  intro k q hkq omega
  exact thresholdTime_mono_count (trajectory omega) m hkq

/-- The canonical level event on increment space. -/
def levelEventSteps (m k : ℕ) : Set StepPath :=
  {omega | levelTimeSteps m k omega < levelTimeSteps (m + 1) 1 omega}

theorem levelEventSteps_eq_preimage (m k : ℕ) (hk : 0 < k) :
    levelEventSteps m k = trajectory ⁻¹' levelFavoriteSet m k := by
  ext omega
  exact (levelFavorite_iff_thresholdTime_lt (trajectory omega) m k hk).symm

theorem measurableSet_levelEventSteps (m k : ℕ) (hk : 0 < k) :
    MeasurableSet (levelEventSteps m k) := by
  rw [levelEventSteps_eq_preimage m k hk]
  exact (measurableSet_levelFavoriteSet m k hk).preimage measurable_trajectory

/-- `M_m^k` is observable at the right-hand clock `T_(m+1)^1`. -/
theorem measurableSet_levelEventSteps_at_next (m k : ℕ) :
    MeasurableSet[(isStoppingTime_levelTimeSteps (m + 1) 1).measurableSpace]
      (levelEventSteps m k) := by
  exact measurableSet_stoppingTime_lt_right
    (isStoppingTime_levelTimeSteps m k)
    (isStoppingTime_levelTimeSteps (m + 1) 1)

/-- The same clock-ordering event is already known at the left-hand clock.
This is the stopped-sigma-algebra fact used when restarting at `T_m^k`. -/
theorem measurableSet_stoppingTime_lt_left
    {tau pi : StepPath → WithTop ℕ}
    (htau : IsStoppingTime incrementFiltration tau)
    (hpi : IsStoppingTime incrementFiltration pi) :
    MeasurableSet[htau.measurableSpace] {omega | tau omega < pi omega} := by
  have hnot : MeasurableSet[htau.measurableSpace]
      {omega | ¬pi omega ≤ tau omega} :=
    (IsStoppingTime.measurableSet_stopping_time_le hpi htau).compl
  simpa only [not_le] using hnot

theorem measurableSet_levelEventSteps_at_current (m k : ℕ) :
    MeasurableSet[(isStoppingTime_levelTimeSteps m k).measurableSpace]
      (levelEventSteps m k) := by
  unfold levelEventSteps
  exact measurableSet_stoppingTime_lt_left
    (isStoppingTime_levelTimeSteps m k)
    (isStoppingTime_levelTimeSteps (m + 1) 1)

/-- The filtration `G_m = F_(T_(m+1)^1)` used in the conditional
Borel--Cantelli argument. -/
noncomputable def levelFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace StepPath) :=
  filtrationAtIncreasingStoppingTimes incrementFiltration
    (fun m ↦ levelTimeSteps (m + 1) 1)
    (fun m ↦ isStoppingTime_levelTimeSteps (m + 1) 1)
    (by
      intro m q hmq omega
      exact levelTimeSteps_mono_level 1 (Nat.add_le_add_right hmq 1) omega)

theorem levelFiltration_apply (m : ℕ) :
    levelFiltration m =
      (isStoppingTime_levelTimeSteps (m + 1) 1).measurableSpace := rfl

theorem measurableSet_levelEventSteps_levelFiltration (m k : ℕ) :
    MeasurableSet[levelFiltration m] (levelEventSteps m k) := by
  exact measurableSet_levelEventSteps_at_next m k

theorem levelFavorite_one_of_reaches_next (s : WalkPath) (m : ℕ) (hm : 0 < m)
    (hnext : ReachesThreshold s (m + 1) 1) :
    levelFavorite s m 1 := by
  apply (levelFavorite_iff_thresholdTime_lt s m 1 (by omega)).mpr
  cases hq : Nat.find hnext with
  | zero =>
      have hspec : 1 ≤ thresholdCount s 0 (m + 1) := by
        simpa [hq] using Nat.find_spec hnext
      have hmax : maxLocalTime s 0 ≤ m :=
        (maxLocalTime_le_time_add_one s 0).trans (by omega)
      have hzero : thresholdCount s 0 (m + 1) = 0 :=
        (thresholdCount_succ_level_eq_zero_iff s 0 m).mpr hmax
      omega
  | succ n =>
      have hspec : 1 ≤ thresholdCount s (n + 1) (m + 1) := by
        simpa [hq] using Nat.find_spec hnext
      have hprev : thresholdCount s n (m + 1) = 0 := by
        by_contra hne
        have hone : 1 ≤ thresholdCount s n (m + 1) :=
          Nat.one_le_iff_ne_zero.mpr hne
        exact Nat.find_min hnext (by omega) hone
      have hnonempty : (thresholdSites s (n + 1) (m + 1)).Nonempty := by
        rw [← Finset.card_pos, ← thresholdCount]
        exact hspec
      obtain ⟨x, hx⟩ := hnonempty
      have hxlocal : m + 1 ≤ localTime s (n + 1) x :=
        (mem_thresholdSites_iff s (n + 1) (m + 1) x (by omega)).mp hx
      have hxcurrent : x = s (n + 1) := by
        by_contra hne
        have hxprevLocal : m + 1 ≤ localTime s n x := by
          rw [localTime_succ] at hxlocal
          simpa [Ne.symm hne] using hxlocal
        have hxprev : x ∈ thresholdSites s n (m + 1) :=
          (mem_thresholdSites_iff s n (m + 1) x (by omega)).mpr hxprevLocal
        have hpositive : 0 < thresholdCount s n (m + 1) := by
          rw [thresholdCount, Finset.card_pos]
          exact ⟨x, hxprev⟩
        omega
      have hxmCurrent : m ≤ localTime s n (s (n + 1)) := by
        rw [hxcurrent, localTime_succ, if_pos rfl] at hxlocal
        omega
      have hxm : m ≤ localTime s n x := by
        simpa only [hxcurrent] using hxmCurrent
      have hxAtM : x ∈ thresholdSites s n m :=
        (mem_thresholdSites_iff s n m x hm).mpr hxm
      have hcountM : 1 ≤ thresholdCount s n m := by
        rw [thresholdCount, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
        exact ⟨x, hxAtM⟩
      let hreachM : ReachesThreshold s m 1 := ⟨n, hcountM⟩
      rw [thresholdTime_eq_coe s m 1 hreachM,
        thresholdTime_eq_coe s (m + 1) 1 hnext]
      exact_mod_cast (Nat.find_min' hreachM hcountM).trans_lt (by omega)

/-- Divergence of maximal local time makes every positive first-level clock
finite and makes `M_m^1` occur. -/
theorem levelFavorite_one_of_maxLocalTimeDiverges (s : WalkPath) (m : ℕ)
    (hm : 0 < m) (hdiv : MaxLocalTimeDiverges s) :
    levelFavorite s m 1 := by
  have hevent : ∀ᶠ n in atTop, m + 1 ≤ maxLocalTime s n :=
    (tendsto_atTop.1 hdiv (m + 1))
  obtain ⟨n, hn⟩ := hevent.exists
  obtain ⟨x, hx⟩ := favoriteSites_nonempty s n
  have hxlocal : m + 1 ≤ localTime s n x := by
    rw [favoriteSites, favoritePrefix, Finset.mem_filter] at hx
    exact hn.trans_eq hx.2.symm
  have hxthreshold : x ∈ thresholdSites s n (m + 1) :=
    (mem_thresholdSites_iff s n (m + 1) x (by omega)).mpr hxlocal
  have hcount : 1 ≤ thresholdCount s n (m + 1) := by
    rw [thresholdCount, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    exact ⟨x, hxthreshold⟩
  exact levelFavorite_one_of_reaches_next s m hm ⟨n, hcount⟩

theorem condExp_indicator_localized_lower_bound
    {Omega : Type*} {m0 : MeasurableSpace Omega} {mu : Measure Omega}
    [IsProbabilityMeasure mu] {mG mH : MeasurableSpace Omega}
    (hGH : mG ≤ mH) (hH : mH ≤ m0) {B C : Set Omega}
    (hB : MeasurableSet[mH] B) (hC : @MeasurableSet Omega m0 C)
    {a b : ℝ} (ha : 0 ≤ a)
    (hCcond : ∀ᵐ omega ∂mu,
      a * B.indicator (1 : Omega → ℝ) omega ≤
        (mu[C.indicator (1 : Omega → ℝ) | mH]) omega)
    (hBcond : ∀ᵐ omega ∂mu,
      b ≤ (mu[B.indicator (1 : Omega → ℝ) | mG]) omega) :
    ∀ᵐ omega ∂mu,
      a * b ≤ (mu[C.indicator (1 : Omega → ℝ) | mG]) omega := by
  let iB : Omega → ℝ := B.indicator 1
  let iC : Omega → ℝ := C.indicator 1
  have hBglobal : @MeasurableSet Omega m0 B := hH B hB
  have hiB : Integrable iB mu := (integrable_const 1).indicator hBglobal
  have hiC : Integrable iC mu := (integrable_const 1).indicator hC
  have hmono :
      mu[fun omega ↦ a * iB omega | mG] ≤ᵐ[mu]
        mu[mu[iC | mH] | mG] := by
    exact condExp_mono (hiB.const_mul a) integrable_condExp hCcond
  have htower :
      mu[mu[iC | mH] | mG] =ᵐ[mu] mu[iC | mG] :=
    condExp_condExp_of_le hGH hH
  have hscale :
      mu[fun omega ↦ a * iB omega | mG] =ᵐ[mu]
        fun omega ↦ a * (mu[iB | mG]) omega := by
    exact condExp_mul_of_stronglyMeasurable_left
      stronglyMeasurable_const (hiB.const_mul a) hiB
  filter_upwards [hmono, htower, hscale, hBcond]
    with omega hmono_o htower_o hscale_o hB_o
  change b ≤ (mu[iB | mG]) omega at hB_o
  calc
    a * b ≤ a * (mu[iB | mG]) omega := mul_le_mul_of_nonneg_left hB_o ha
    _ = (mu[fun omega ↦ a * iB omega | mG]) omega := hscale_o.symm
    _ ≤ (mu[mu[iC | mH] | mG]) omega := hmono_o
    _ = (mu[iC | mG]) omega := htower_o

/-! ## Strong Markov as a conditional-probability identity -/

/-- A finite block following a possibly infinite stopping time is globally
measurable.  On the exceptional value `⊤`, `postWithTopStoppingBlock` uses
time zero, exactly as in its definition. -/
theorem measurable_postWithTopStoppingBlock
    {tau : StepPath → WithTop ℕ}
    (htau : IsStoppingTime incrementFiltration tau) (k : ℕ) :
    Measurable (postWithTopStoppingBlock tau k) := by
  intro C hC
  have hpre : postWithTopStoppingBlock tau k ⁻¹' C =
      ({omega | tau omega = ⊤} ∩ stepBlock 0 k ⁻¹' C) ∪
        ⋃ n : ℕ, {omega | tau omega = n} ∩ stepBlock n k ⁻¹' C := by
    ext omega
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    cases h : tau omega with
    | top =>
        have hblock : postWithTopStoppingBlock tau k omega = stepBlock 0 k omega := by
          funext j
          simp [postWithTopStoppingBlock, stepBlock, h]
        rw [hblock]
        simp
    | coe n =>
        have hblock : postWithTopStoppingBlock tau k omega = stepBlock n k omega := by
          funext j
          change omega ((tau omega).untopD 0 + (j : ℕ)) = omega (n + (j : ℕ))
          rw [h, WithTop.untopD_coe]
        rw [hblock]
        simp
  rw [hpre]
  have hcoe (n : ℕ) : MeasurableSet {omega : StepPath | tau omega = (n : WithTop ℕ)} :=
    incrementFiltration.le n _ (htau.measurableSet_eq n)
  have htopEq : {omega : StepPath | tau omega = ⊤} =
      (⋃ n : ℕ, {omega | tau omega = (n : WithTop ℕ)})ᶜ := by
    ext omega
    cases h : tau omega <;> simp [h]
  have htop : MeasurableSet {omega : StepPath | tau omega = ⊤} := by
    rw [htopEq]
    exact (MeasurableSet.iUnion hcoe).compl
  exact (htop.inter ((measurable_stepBlock 0 k) hC)).union
    (MeasurableSet.iUnion fun n : ℕ ↦
      (hcoe n).inter ((measurable_stepBlock n k) hC))

/-- Conditional-expectation form of finite-dimensional strong Markov at an
almost surely finite `WithTop` stopping time.  It is useful because the HLOZ
stage estimates are stated as pointwise lower bounds for conditional
probabilities, whereas `StrongMarkovWithTop.lean` gives factorization on every
stopped-past event. -/
theorem condExp_indicator_postWithTopStoppingBlock
    {tau : StepPath → WithTop ℕ}
    (htau : IsStoppingTime incrementFiltration tau)
    (hfinite : ∀ᵐ omega ∂fairSteps, tau omega < ⊤)
    (k : ℕ) (C : Set (Fin k → Direction)) :
    fairSteps[(postWithTopStoppingBlock tau k ⁻¹' C).indicator
        (1 : StepPath → ℝ) | htau.measurableSpace] =ᵐ[fairSteps]
      fun _ ↦ (fairBlock k C).toReal := by
  let D : Set StepPath := postWithTopStoppingBlock tau k ⁻¹' C
  have hD : MeasurableSet D :=
    (measurable_postWithTopStoppingBlock htau k) (Set.to_countable C).measurableSet
  have hiD : Integrable (D.indicator (1 : StepPath → ℝ)) fairSteps :=
    (integrable_const 1).indicator hD
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq htau.measurableSpace_le hiD
  · intro A _ _
    exact (integrable_const (fairBlock k C).toReal).integrableOn
  · intro A hA _
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [setIntegral_indicator hD]
    change (fairBlock k C).toReal * fairSteps.real A =
      ∫ _ in A ∩ D, (1 : ℝ) ∂fairSteps
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, measureReal_def]
    rw [strongMarkov_withTop_of_ae_finite_of_measurableSet_stopping
      htau hA hfinite k C]
    rw [mul_comm]
    exact ENNReal.toReal_mul.symm
  · exact stronglyMeasurable_const.aestronglyMeasurable

/-- Localized strong Markov identity.  Global almost-sure finiteness of the
clock is unnecessary when the stopped-past event `B` itself forces finiteness.
This is the exact form needed at `T_m^2`, where finiteness is known on
`M_m^2`. -/
theorem condExp_indicator_inter_postWithTopStoppingBlock
    {tau : StepPath → WithTop ℕ}
    (htau : IsStoppingTime incrementFiltration tau)
    {B : Set StepPath} (hB : MeasurableSet[htau.measurableSpace] B)
    (hBfinite : B ⊆ {omega | tau omega < ⊤})
    (k : ℕ) (C : Set (Fin k → Direction)) :
    fairSteps[((B ∩ postWithTopStoppingBlock tau k ⁻¹' C).indicator
        (1 : StepPath → ℝ)) | htau.measurableSpace] =ᵐ[fairSteps]
      fun omega ↦ (fairBlock k C).toReal * B.indicator (1 : StepPath → ℝ) omega := by
  let D : Set StepPath := postWithTopStoppingBlock tau k ⁻¹' C
  let E : Set StepPath := B ∩ D
  have hBglobal : MeasurableSet B := htau.measurableSpace_le B hB
  have hD : MeasurableSet D :=
    (measurable_postWithTopStoppingBlock htau k) (Set.to_countable C).measurableSet
  have hE : MeasurableSet E := hBglobal.inter hD
  have hiE : Integrable (E.indicator (1 : StepPath → ℝ)) fairSteps :=
    (integrable_const 1).indicator hE
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq htau.measurableSpace_le hiE
  · intro A _ _
    exact ((integrable_const 1).indicator hBglobal).const_mul
      (fairBlock k C).toReal |>.integrableOn
  · intro A hA _
    have hAB : MeasurableSet[htau.measurableSpace] (A ∩ B) := hA.inter hB
    have hfiniteEq : (A ∩ B) ∩ {omega | tau omega < ⊤} = A ∩ B := by
      ext omega
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact and_iff_left_of_imp fun h ↦ hBfinite h.2
    have hfactor := strongMarkov_withTop_finiteEvent_of_measurableSet_stopping
      htau hAB k C
    rw [hfiniteEq] at hfactor
    rw [integral_const_mul]
    rw [setIntegral_indicator hBglobal]
    change (fairBlock k C).toReal * (∫ _ in A ∩ B, (1 : ℝ) ∂fairSteps) =
      ∫ _ in A, E.indicator (1 : StepPath → ℝ) _ ∂fairSteps
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [setIntegral_indicator hE]
    change (fairBlock k C).toReal * fairSteps.real (A ∩ B) =
      ∫ _ in A ∩ E, (1 : ℝ) ∂fairSteps
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, measureReal_def]
    have hset : A ∩ E = (A ∩ B) ∩ D := by
      ext omega
      simp [E, D, and_assoc]
    rw [hset, hfactor, ENNReal.toReal_mul, mul_comm]
  · exact ((stronglyMeasurable_one.indicator hB).const_mul
      (fairBlock k C).toReal).aestronglyMeasurable

/-- The first-level clock is almost surely finite for every positive level. -/
theorem ae_levelTimeSteps_one_lt_top (m : ℕ) (hm : 0 < m) :
    ∀ᵐ omega ∂fairSteps, levelTimeSteps m 1 omega < ⊤ := by
  have hdivSteps : ∀ᵐ omega ∂fairSteps,
      MaxLocalTimeDiverges (trajectory omega) := by
    change ∀ᵐ omega ∂fairSteps,
      Tendsto (maxLocalTime (trajectory omega)) atTop atTop
    rw [← ae_map_iff measurable_trajectory.aemeasurable
      measurableSet_tendsto_maxLocalTime, ← simpleRandomWalk]
    exact ae_maxLocalTime_tendsto_atTop
  filter_upwards [hdivSteps] with omega hdiv
  have hlevel := levelFavorite_one_of_maxLocalTimeDiverges
    (trajectory omega) m hm hdiv
  exact ((levelFavorite_iff_thresholdTime_lt (trajectory omega) m 1 (by omega)).mp
    hlevel).trans_le le_top

end H3Walk.LowerAssembly

end

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace H3Walk.LowerAssembly

def freshCreationSteps (N m : ℕ) (x : Point) : Set StepPath :=
  TwoPointAvoidance.avoidsTwoPointsThrough x N ∩
    {w | levelTimeSteps m 1 w ≤ N}

end H3Walk.LowerAssembly


-- Adapted from RestartBridge.lean in the cited public development.
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace H3Walk.RestartBridge

open HLOZPathEvents LowerAssembly

/-! ## Local-time comparison under a deterministic restart -/

/-- Local time accumulated by the shifted walk is bounded by the global local
time at the correspondingly translated site.  The shifted time zero maps to
global time `n`, so this comparison includes the endpoint of the old prefix. -/
theorem localTime_shift_le_localTime_add (omega : StepPath) (n q : ℕ) (y : Point) :
    localTime (trajectory (shiftSteps n omega)) q y ≤
      localTime (trajectory omega) (n + q) (trajectory omega n + y) := by
  let e : Fin (q + 1) ↪ Fin (n + q + 1) :=
    ⟨fun j ↦ ⟨n + j, by omega⟩, fun i j h ↦ by
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  unfold localTime localTimePrefix pathPrefix
  apply Finset.card_le_card_of_injOn e
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hshift := trajectory_add_sub_trajectory omega n (j : ℕ)
    have hadd : trajectory omega (n + (j : ℕ)) =
        trajectory omega n + trajectory (shiftSteps n omega) j := by
      simpa [add_comm] using (sub_eq_iff_eq_add.mp hshift)
    change trajectory omega (n + (j : ℕ)) = trajectory omega n + y
    rw [hadd, hj]
  · intro i _ j _ hij
    exact e.injective hij

/-- If a site is avoided at every positive time after `n`, its local time is
unchanged through `n + q`. -/
theorem localTime_add_eq_of_avoids (s : WalkPath) (n q : ℕ) (x : Point)
    (havoid : ∀ j, 0 < j → j ≤ q → s (n + j) ≠ x) :
    localTime s (n + q) x = localTime s n x := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show n + (q + 1) = (n + q) + 1 by omega, localTime_succ]
      have hne : s (n + q + 1) ≠ x := by
        simpa [Nat.add_assoc] using havoid (q + 1) (by omega) le_rfl
      rw [if_neg hne]
      simpa using ih (fun j hjpos hjq ↦ havoid j hjpos (by omega))

/-! ## The deterministic creation lemma -/

/-- If level `m` has exactly `k` threshold sites at time `n`, none is yet at
level `m+1`, the old sites are avoided, and one more `m`-threshold site exists
by time `n+N`, then `M_m^(k+1)` occurs. -/
theorem levelFavorite_succ_of_avoids_old_until_reach
    (s : WalkPath) (m k n N : ℕ) (hm : 0 < m)
    (hcount : thresholdCount s n m = k)
    (hnext : thresholdCount s n (m + 1) = 0)
    (havoid : ∀ j, 0 < j → j ≤ N →
      s (n + j) ∉ thresholdSites s n m)
    (hreach : k + 1 ≤ thresholdCount s (n + N) m) :
    levelFavorite s m (k + 1) := by
  let P : ℕ → Prop := fun q ↦ k + 1 ≤ thresholdCount s (n + q) m
  let hex : ∃ q, P q := ⟨N, hreach⟩
  let q := Nat.find hex
  have hqspec : P q := Nat.find_spec hex
  have hqN : q ≤ N := Nat.find_min' hex hreach
  have hqpos : 0 < q := by
    by_contra hq0
    have hqzero : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hqzero] at hqspec
    simp only [P, Nat.add_zero, hcount] at hqspec
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
  have hrlt : r < q := by omega
  have hprev_lt : thresholdCount s (n + r) m < k + 1 := by
    have hnot := Nat.find_min hex hrlt
    exact Nat.lt_of_not_ge hnot
  have hprev_ge : k ≤ thresholdCount s (n + r) m := by
    rw [← hcount]
    exact thresholdCount_mono_time s m (Nat.le_add_right n r)
  have hprev_eq : thresholdCount s (n + r) m = k := by omega
  have hcur_ge : k + 1 ≤ thresholdCount s ((n + r) + 1) m := by
    change k + 1 ≤ thresholdCount s (n + q) m at hqspec
    rw [hr] at hqspec
    simpa [Nat.add_assoc] using hqspec
  have hcur_le := thresholdCount_succ_le s (n + r) m
  have hcur_eq : thresholdCount s ((n + r) + 1) m = k + 1 := by
    rw [hprev_eq] at hcur_le
    omega
  let D := thresholdSites s n m
  have hDsub : D ⊆ thresholdSites s (n + r) m := by
    exact thresholdSites_mono_time s m (Nat.le_add_right n r)
  have hDeq : thresholdSites s (n + r) m = D := by
    symm
    apply Finset.eq_of_subset_of_card_le hDsub
    change thresholdCount s (n + r) m ≤ thresholdCount s n m
    omega
  have hqN' : r + 1 ≤ N := by omega
  have hcurrent_not : s ((n + r) + 1) ∉ D := by
    change s ((n + r) + 1) ∉ thresholdSites s n m
    rw [show (n + r) + 1 = n + (r + 1) by omega]
    exact havoid (r + 1) (by omega) hqN'
  have hnextCur : thresholdCount s ((n + r) + 1) (m + 1) = 0 := by
    rw [thresholdCount_eq_zero_iff_forall_lt s ((n + r) + 1) (m + 1) (by omega)]
    intro x
    by_cases hxD : x ∈ D
    · have hstay : localTime s ((n + r) + 1) x = localTime s n x := by
        rw [show (n + r) + 1 = n + (r + 1) by omega]
        apply localTime_add_eq_of_avoids
        intro j hjpos hjle hvisit
        exact (havoid j hjpos (hjle.trans hqN')) (hvisit ▸ hxD)
      have hlt : localTime s n x < m + 1 :=
        (thresholdCount_eq_zero_iff_forall_lt s n (m + 1) (by omega)).mp hnext x
      rw [hstay]
      exact hlt
    · have hxPrev : x ∉ thresholdSites s (n + r) m := by
        rwa [hDeq]
      have hxlt : localTime s (n + r) x < m := by
        simpa only [mem_thresholdSites_iff s (n + r) m x hm, not_le] using hxPrev
      rw [localTime_succ]
      by_cases hcur : s ((n + r) + 1) = x
      · rw [if_pos hcur]
        omega
      · rw [if_neg hcur]
        omega
  apply (levelFavorite_iff_thresholdCounts s m (k + 1) (by omega)).mpr
  exact ⟨(n + r) + 1, hcur_eq, hnextCur⟩

/-! ## A fresh restart supplies the extra threshold site -/

/-- A fresh one-site threshold reached by time `N`, while all old sites are
avoided, forces one more global threshold site by time `n+N`. -/
theorem thresholdCount_succ_le_of_fresh_reaches
    (omega : StepPath) (m k n N : ℕ) (hm : 2 ≤ m)
    (hcount : thresholdCount (trajectory omega) n m = k)
    (havoid : ∀ j, 0 < j → j ≤ N →
      trajectory omega n + trajectory (shiftSteps n omega) j ∉
        thresholdSites (trajectory omega) n m)
    (hfresh : levelTimeSteps m 1 (shiftSteps n omega) ≤ N) :
    k + 1 ≤ thresholdCount (trajectory omega) (n + N) m := by
  let w := shiftSteps n omega
  have hcountFresh : 1 ≤ thresholdCount (trajectory w) N m :=
    (levelTimeSteps_le_iff m 1 N w).mp hfresh
  let hreachFresh : ReachesThreshold (trajectory w) m 1 := ⟨N, hcountFresh⟩
  let q := Nat.find hreachFresh
  have hqN : q ≤ N := Nat.find_min' hreachFresh hcountFresh
  have hcreation : ThresholdCreation (trajectory w) m 1 q :=
    thresholdCreation_natFind hreachFresh
  have hqpos : 0 < q := by
    by_contra hnot
    have hqzero : q = 0 := Nat.eq_zero_of_not_pos hnot
    have hy := position_mem_thresholdSites_of_creation (s := trajectory w)
      (m := m) (k := 1) (n := q) (by omega) hcreation
    have hylocal : m ≤ localTime (trajectory w) 0 (trajectory w 0) := by
      simpa [hqzero] using
        (mem_thresholdSites_iff (trajectory w) q m (trajectory w q) (by omega)).mp hy
    have hupper := localTime_le_time_add_one (trajectory w) 0 (trajectory w 0)
    omega
  let y := trajectory w q
  have hyFresh : y ∈ thresholdSites (trajectory w) q m :=
    position_mem_thresholdSites_of_creation (s := trajectory w)
      (m := m) (k := 1) (n := q) (by omega) hcreation
  have hym : m ≤ localTime (trajectory w) q y :=
    (mem_thresholdSites_iff (trajectory w) q m y (by omega)).mp hyFresh
  let z := trajectory omega n + y
  have hznot : z ∉ thresholdSites (trajectory omega) n m := by
    exact havoid q hqpos hqN
  have hzlocal : m ≤ localTime (trajectory omega) (n + N) z := by
    exact hym.trans
      ((localTime_shift_le_localTime_add omega n q y).trans
        (localTime_mono_time (trajectory omega) z (Nat.add_le_add_left hqN n)))
  have hzmem : z ∈ thresholdSites (trajectory omega) (n + N) m :=
    (mem_thresholdSites_iff (trajectory omega) (n + N) m z (by omega)).mpr hzlocal
  have hsub : thresholdSites (trajectory omega) n m ⊆
      thresholdSites (trajectory omega) (n + N) m :=
    thresholdSites_mono_time (trajectory omega) m (Nat.le_add_right n N)
  have hproper : thresholdSites (trajectory omega) n m ⊂
      thresholdSites (trajectory omega) (n + N) m := by
    refine ⟨hsub, ?_⟩
    intro hreverse
    exact hznot (hreverse hzmem)
  have hcard := Finset.card_lt_card hproper
  change thresholdCount (trajectory omega) n m <
    thresholdCount (trajectory omega) (n + N) m at hcard
  rw [hcount] at hcard
  omega

/-- General deterministic restart implication in the form used at both
`T_m^1` and `T_m^2`. -/
theorem levelFavorite_succ_of_fresh_restart
    (omega : StepPath) (m k n N : ℕ) (hm : 2 ≤ m)
    (hcount : thresholdCount (trajectory omega) n m = k)
    (hnext : thresholdCount (trajectory omega) n (m + 1) = 0)
    (havoid : ∀ j, 0 < j → j ≤ N →
      trajectory omega n + trajectory (shiftSteps n omega) j ∉
        thresholdSites (trajectory omega) n m)
    (hfresh : levelTimeSteps m 1 (shiftSteps n omega) ≤ N) :
    levelFavorite (trajectory omega) m (k + 1) := by
  apply levelFavorite_succ_of_avoids_old_until_reach
    (trajectory omega) m k n N (by omega) hcount hnext
  · intro j hjpos hjN
    have hadd : trajectory omega (n + j) =
        trajectory omega n + trajectory (shiftSteps n omega) j := by
      simpa [add_comm] using
        (sub_eq_iff_eq_add.mp (trajectory_add_sub_trajectory omega n j))
    rw [hadd]
    exact havoid j hjpos hjN
  · exact thresholdCount_succ_le_of_fresh_reaches
      omega m k n N hm hcount havoid hfresh

/-! ## The fresh event as a finite block event -/

lemma trajectory_extendPrefix_stepPrefix_of_le (omega : StepPath) (N q : ℕ)
    (hq : q ≤ N) :
    trajectory (StoppedInsertion.extendPrefix (stepPrefix N omega)) q =
      trajectory omega q := by
  have h := congrFun (StoppedInsertion.trajectoryPrefix_stepPrefix omega N)
    (⟨q, by omega⟩ : Fin (N + 1))
  exact h

lemma thresholdCount_extendPrefix_stepPrefix (omega : StepPath) (N m : ℕ) :
    thresholdCount
        (trajectory (StoppedInsertion.extendPrefix (stepPrefix N omega))) N m =
      thresholdCount (trajectory omega) N m := by
  have hp := StoppedInsertion.trajectoryPrefix_stepPrefix omega N
  unfold thresholdCount thresholdSites visitedSites localTime
  rw [show pathPrefix (trajectory (StoppedInsertion.extendPrefix (stepPrefix N omega))) N =
      pathPrefix (trajectory omega) N by
    funext j
    change trajectory (StoppedInsertion.extendPrefix (stepPrefix N omega)) j =
      trajectory omega j
    exact congrFun hp j]

/-- Finite block form of `freshCreationSteps`. -/
def freshCreationBlock (N : ℕ) (m : ℕ) (x : Point) :
    Set (Fin (N) → Direction) :=
  {u | StoppedInsertion.extendPrefix u ∈ freshCreationSteps N m x}

theorem measurableSet_freshCreationBlock (N : ℕ) (m : ℕ) (x : Point) :
    MeasurableSet (freshCreationBlock N m x) :=
  (Set.to_countable _).measurableSet

theorem mem_freshCreationBlock_stepPrefix_iff
    (N : ℕ) (m : ℕ) (x : Point) (omega : StepPath) :
    stepPrefix (N) omega ∈ freshCreationBlock N m x ↔
      omega ∈ freshCreationSteps N m x := by
  change StoppedInsertion.extendPrefix (stepPrefix N omega) ∈
      freshCreationSteps N m x ↔ omega ∈ freshCreationSteps N m x
  unfold freshCreationSteps TwoPointAvoidance.avoidsTwoPointsThrough
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have htraj (q : ℕ) (hq : q ≤ N) :
      trajectory (StoppedInsertion.extendPrefix (stepPrefix N omega)) q =
        trajectory omega q :=
    trajectory_extendPrefix_stepPrefix_of_le omega N q hq
  have hclock :
      levelTimeSteps m 1 (StoppedInsertion.extendPrefix (stepPrefix N omega)) ≤ N ↔
        levelTimeSteps m 1 omega ≤ N := by
    rw [levelTimeSteps_le_iff, levelTimeSteps_le_iff,
      thresholdCount_extendPrefix_stepPrefix]
  constructor
  · rintro ⟨havoid, hlevel⟩
    refine ⟨?_, hclock.mp hlevel⟩
    intro q hqpos hqN
    simpa only [htraj q hqN] using havoid q hqpos hqN
  · rintro ⟨havoid, hlevel⟩
    refine ⟨?_, hclock.mpr hlevel⟩
    intro q hqpos hqN
    simpa only [htraj q hqN] using havoid q hqpos hqN

theorem postWithTopStoppingBlock_mem_freshCreationBlock_iff
    {tau : StepPath → WithTop ℕ} {omega : StepPath} {n : ℕ}
    (htau : tau omega = n) (N : ℕ) (m : ℕ) (x : Point) :
    postWithTopStoppingBlock tau (N) omega ∈
        freshCreationBlock N m x ↔
      shiftSteps n omega ∈ freshCreationSteps N m x := by
  have hblock : postWithTopStoppingBlock tau (N) omega =
      stepPrefix (N) (shiftSteps n omega) := by
    have hvalue : (tau omega).untopD 0 = n := by
      rw [htau]
      exact WithTop.untopD_coe (0 : ℕ) n
    funext j
    change omega ((tau omega).untopD 0 + (j : ℕ)) = omega (n + (j : ℕ))
    rw [hvalue]
  rw [hblock]
  exact mem_freshCreationBlock_stepPrefix_iff N m x (shiftSteps n omega)

/-! ## Facts at a realized level clock -/

theorem thresholdCreation_of_levelTimeSteps_eq
    {omega : StepPath} {m k n : ℕ} (_hk : 0 < k)
    (htime : levelTimeSteps m k omega = n) :
    ThresholdCreation (trajectory omega) m k n := by
  constructor
  · exact (levelTimeSteps_le_iff m k n omega).mp (by rw [htime])
  · intro q hqn
    by_contra hnot
    have hle : levelTimeSteps m k omega ≤ q :=
      (levelTimeSteps_le_iff m k q omega).mpr (Nat.le_of_not_gt hnot)
    rw [htime] at hle
    exact (not_le_of_gt hqn) (by exact_mod_cast hle)

theorem levelEventSteps_at_value_thresholdCounts
    {omega : StepPath} {m k n : ℕ} (hk : 0 < k)
    (htime : levelTimeSteps m k omega = n)
    (hevent : omega ∈ levelEventSteps m k) :
    thresholdCount (trajectory omega) n m = k ∧
      thresholdCount (trajectory omega) n (m + 1) = 0 := by
  have hcreation := thresholdCreation_of_levelTimeSteps_eq hk htime
  refine ⟨thresholdCount_eq_of_creation hk hcreation, ?_⟩
  by_contra hne
  have hpositive : 1 ≤ thresholdCount (trajectory omega) n (m + 1) :=
    Nat.one_le_iff_ne_zero.mpr hne
  have hnextLe : levelTimeSteps (m + 1) 1 omega ≤ n :=
    (levelTimeSteps_le_iff (m + 1) 1 n omega).mpr hpositive
  have hlt : (n : WithTop ℕ) < levelTimeSteps (m + 1) 1 omega := by
    change levelTimeSteps m k omega < levelTimeSteps (m + 1) 1 omega at hevent
    simpa [htime] using hevent
  exact (not_lt_of_ge hnextLe) hlt

/-! ## The first-stage restart -/

/-- A fresh block avoiding the old first favorite and reaching a fresh
one-site threshold creates `M_m^2`. -/
theorem firstStage_freshCreation_subset_levelEventTwo
    (N : ℕ) (m : ℕ) (hm : 2 ≤ m) :
    levelEventSteps m 1 ∩
        postWithTopStoppingBlock (levelTimeSteps m 1) (N) ⁻¹'
          freshCreationBlock N m 0 ⊆
      levelEventSteps m 2 := by
  intro omega homega
  rcases homega with ⟨hM, hfreshBlock⟩
  have htfinite : levelTimeSteps m 1 omega < ⊤ := by
    exact hM.trans_le le_top
  have htne : levelTimeSteps m 1 omega ≠ ⊤ := WithTop.lt_top_iff_ne_top.mp htfinite
  lift levelTimeSteps m 1 omega to ℕ using htne with n htime
  have hcounts := levelEventSteps_at_value_thresholdCounts (by omega) htime.symm hM
  have hcreation := thresholdCreation_of_levelTimeSteps_eq (by omega) htime.symm
  have hcurrent : trajectory omega n ∈ thresholdSites (trajectory omega) n m :=
    position_mem_thresholdSites_of_creation (by omega) hcreation
  have hDcard : (thresholdSites (trajectory omega) n m).card = 1 := by
    simpa [thresholdCount] using hcounts.1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hDcard
  have hacurrent : a = trajectory omega n := by
    have hcurrent' : trajectory omega n = a := by
      simpa [ha] using hcurrent
    exact hcurrent'.symm
  have hD : thresholdSites (trajectory omega) n m = {trajectory omega n} := by
    simpa [hacurrent] using ha
  have hfresh : shiftSteps n omega ∈ freshCreationSteps N m 0 :=
    (postWithTopStoppingBlock_mem_freshCreationBlock_iff htime.symm N m 0).mp hfreshBlock
  have havold : ∀ j, 0 < j → j ≤ N →
      trajectory omega n + trajectory (shiftSteps n omega) j ∉
        thresholdSites (trajectory omega) n m := by
    intro j hjpos hjN
    rw [hD, Finset.mem_singleton]
    intro heq
    have hzero : trajectory (shiftSteps n omega) j = 0 := by
      simpa only [add_eq_left] using heq
    exact (hfresh.1 j hjpos hjN).1 hzero
  have hlevel : levelFavorite (trajectory omega) m 2 :=
    levelFavorite_succ_of_fresh_restart omega m 1 n (N)
      hm hcounts.1 hcounts.2 havold hfresh.2
  rw [levelEventSteps_eq_preimage m 2 (by omega)]
  exact hlevel

/-! ## The second old favorite and its stopped-prefix measurability -/

/-- A canonical choice of an old threshold site different from the current
site.  The fallback value is irrelevant when the threshold set has cardinality
two and contains the current position. -/
noncomputable def otherThresholdSite (s : WalkPath) (n m : ℕ) : Point :=
  by
    classical
    exact if h : ∃ x, x ∈ (thresholdSites s n m).erase (s n) then h.choose else 0

theorem otherThresholdSite_mem_erase
    (s : WalkPath) (n m : ℕ)
    (hcard : (thresholdSites s n m).card = 2)
    (hcurrent : s n ∈ thresholdSites s n m) :
    otherThresholdSite s n m ∈ (thresholdSites s n m).erase (s n) := by
  have heraseCard : ((thresholdSites s n m).erase (s n)).card = 1 := by
    rw [Finset.card_erase_of_mem hcurrent, hcard]
  have hex : ∃ x, x ∈ (thresholdSites s n m).erase (s n) := by
    exact Finset.card_pos.mp (by omega)
  rw [otherThresholdSite, dif_pos hex]
  exact hex.choose_spec

theorem otherThresholdSite_mem
    (s : WalkPath) (n m : ℕ)
    (hcard : (thresholdSites s n m).card = 2)
    (hcurrent : s n ∈ thresholdSites s n m) :
    otherThresholdSite s n m ∈ thresholdSites s n m := by
  exact Finset.mem_of_mem_erase
    (otherThresholdSite_mem_erase s n m hcard hcurrent)

theorem otherThresholdSite_ne_current
    (s : WalkPath) (n m : ℕ)
    (hcard : (thresholdSites s n m).card = 2)
    (hcurrent : s n ∈ thresholdSites s n m) :
    otherThresholdSite s n m ≠ s n := by
  exact (Finset.mem_erase.mp
    (otherThresholdSite_mem_erase s n m hcard hcurrent)).1

/-- When there are exactly two threshold sites and the walk currently sits at
one of them, the threshold set is the pair consisting of the current site and
`otherThresholdSite`. -/
theorem thresholdSites_eq_current_insert_other
    (s : WalkPath) (n m : ℕ)
    (hcard : (thresholdSites s n m).card = 2)
    (hcurrent : s n ∈ thresholdSites s n m) :
    thresholdSites s n m = {s n, otherThresholdSite s n m} := by
  have hotherErase := otherThresholdSite_mem_erase s n m hcard hcurrent
  have hother := Finset.mem_of_mem_erase hotherErase
  have hne := (Finset.mem_erase.mp hotherErase).1
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rw [Finset.mem_insert]
    by_cases hzc : z = s n
    · exact Or.inl hzc
    · right
      have hzErase : z ∈ (thresholdSites s n m).erase (s n) :=
        Finset.mem_erase.mpr ⟨hzc, hz⟩
      have heraseCard : ((thresholdSites s n m).erase (s n)).card = 1 := by
        rw [Finset.card_erase_of_mem hcurrent, hcard]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp heraseCard
      have hza : z = a := by simpa [ha] using hzErase
      have hoa : otherThresholdSite s n m = a := by simpa [ha] using hotherErase
      simpa using hza.trans hoa.symm
  · rw [hcard]
    simp [hne.symm]

theorem thresholdSites_extendPrefix_stepPrefix (omega : StepPath) (n m : ℕ) :
    thresholdSites
        (trajectory (StoppedInsertion.extendPrefix (stepPrefix n omega))) n m =
      thresholdSites (trajectory omega) n m := by
  have hp := StoppedInsertion.trajectoryPrefix_stepPrefix omega n
  unfold thresholdSites visitedSites localTime
  rw [show pathPrefix
      (trajectory (StoppedInsertion.extendPrefix (stepPrefix n omega))) n =
      pathPrefix (trajectory omega) n by
    funext j
    exact congrFun hp j]

/-- The displacement from the current site to the canonical other threshold
site, expressed explicitly as a statistic of the first `n` increments. -/
noncomputable def secondFavoriteDisplacementAt (m n : ℕ) (omega : StepPath) : Point :=
  let w := StoppedInsertion.extendPrefix (stepPrefix n omega)
  otherThresholdSite (trajectory w) n m - trajectory w n

theorem secondFavoriteDisplacementAt_eq
    (m n : ℕ) (omega : StepPath) :
    secondFavoriteDisplacementAt m n omega =
      otherThresholdSite (trajectory omega) n m - trajectory omega n := by
  have hsite := thresholdSites_extendPrefix_stepPrefix omega n m
  have hend := trajectory_extendPrefix_stepPrefix_of_le omega n n le_rfl
  dsimp only [secondFavoriteDisplacementAt]
  unfold otherThresholdSite
  rw [hsite, hend]

theorem measurable_secondFavoriteDisplacementAt (m n : ℕ) :
    Measurable[incrementFiltration n]
      (secondFavoriteDisplacementAt m n) := by
  let F : (Fin n → Direction) → Point := fun u ↦
    otherThresholdSite (trajectory (StoppedInsertion.extendPrefix u)) n m -
      trajectory (StoppedInsertion.extendPrefix u) n
  have hF : Measurable[MeasurableSpace.comap (stepPrefix n) inferInstance]
      (fun omega : StepPath ↦ F (stepPrefix n omega)) :=
    (measurable_of_countable F).comp (comap_measurable (stepPrefix n))
  rw [incrementFiltration_apply]
  exact hF

/-- The same displacement evaluated at the second threshold-creation clock.
On the exceptional value `⊤` it uses the arbitrary prefix at time zero. -/
noncomputable def secondFavoriteDisplacement (m : ℕ) (omega : StepPath) : Point :=
  secondFavoriteDisplacementAt m ((levelTimeSteps m 2 omega).untopD 0) omega

theorem secondFavoriteDisplacement_at_levelTime_two
    {m n : ℕ} {omega : StepPath}
    (htime : levelTimeSteps m 2 omega = n) :
    secondFavoriteDisplacement m omega = secondFavoriteDisplacementAt m n omega := by
  have hvalue : (levelTimeSteps m 2 omega).untopD 0 = n := by
    rw [htime]
    exact WithTop.untopD_coe (0 : ℕ) n
  simp only [secondFavoriteDisplacement, hvalue]

/-- Each value fiber of the random second-favorite displacement is observable
at the clock `T_m^2`.  This atomwise formulation is exactly the one consumed by
the extended strong Markov theorem. -/
theorem isMeasurableAtWithTopStopping_secondFavoriteDisplacement_fiber
    (m : ℕ) (x : Point) :
    IsMeasurableAtWithTopStopping (levelTimeSteps m 2)
      {omega | secondFavoriteDisplacement m omega = x} := by
  intro n
  have heq :
      {omega | secondFavoriteDisplacement m omega = x} ∩
          {omega | levelTimeSteps m 2 omega = n} =
        {omega | secondFavoriteDisplacementAt m n omega = x} ∩
          {omega | levelTimeSteps m 2 omega = n} := by
    ext omega
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hdisp, htime⟩
      exact ⟨(secondFavoriteDisplacement_at_levelTime_two htime).symm.trans hdisp,
        htime⟩
    · rintro ⟨hdisp, htime⟩
      exact ⟨(secondFavoriteDisplacement_at_levelTime_two htime).trans hdisp,
        htime⟩
  rw [heq]
  exact (measurableSet_eq_fun (measurable_secondFavoriteDisplacementAt m n)
      measurable_const).inter
    ((isStoppingTime_levelTimeSteps m 2).measurableSet_eq n)

theorem isMeasurableAtWithTopStopping_levelEventTwo_displacement_fiber
    (m : ℕ) (x : Point) :
    IsMeasurableAtWithTopStopping (levelTimeSteps m 2)
      (levelEventSteps m 2 ∩ {omega | secondFavoriteDisplacement m omega = x}) := by
  have hM : IsMeasurableAtWithTopStopping (levelTimeSteps m 2)
      (levelEventSteps m 2) :=
    isMeasurableAtWithTopStopping_of_measurableSet_stopping
      (isStoppingTime_levelTimeSteps m 2)
      (measurableSet_levelEventSteps_at_current m 2)
  have hx := isMeasurableAtWithTopStopping_secondFavoriteDisplacement_fiber m x
  intro n
  have heq :
      (levelEventSteps m 2 ∩ {omega | secondFavoriteDisplacement m omega = x}) ∩
          {omega | levelTimeSteps m 2 omega = n} =
        (levelEventSteps m 2 ∩ {omega | levelTimeSteps m 2 omega = n}) ∩
          ({omega | secondFavoriteDisplacement m omega = x} ∩
            {omega | levelTimeSteps m 2 omega = n}) := by
    ext omega
    simp only [Set.mem_inter_iff]
    tauto
  rw [heq]
  exact (hM n).inter (hx n)

/-! ## The second-stage restart -/

/-- On the fiber where the random displacement is `x`, a fresh block avoiding
`0` and `x` creates the third favorite. -/
theorem secondStage_freshCreation_fiber_subset_levelEventThree
    (N : ℕ) (m : ℕ) (hm : 2 ≤ m) (x : Point) :
    (levelEventSteps m 2 ∩ {omega | secondFavoriteDisplacement m omega = x}) ∩
        postWithTopStoppingBlock (levelTimeSteps m 2) (N) ⁻¹'
          freshCreationBlock N m x ⊆
      levelEventSteps m 3 := by
  intro omega homega
  rcases homega with ⟨⟨hM, hdisp⟩, hfreshBlock⟩
  have htfinite : levelTimeSteps m 2 omega < ⊤ := hM.trans_le le_top
  have htne : levelTimeSteps m 2 omega ≠ ⊤ := WithTop.lt_top_iff_ne_top.mp htfinite
  lift levelTimeSteps m 2 omega to ℕ using htne with n htime
  have hcounts := levelEventSteps_at_value_thresholdCounts (by omega) htime.symm hM
  have hcreation := thresholdCreation_of_levelTimeSteps_eq (by omega) htime.symm
  have hcurrent : trajectory omega n ∈ thresholdSites (trajectory omega) n m :=
    position_mem_thresholdSites_of_creation (by omega) hcreation
  have hDcard : (thresholdSites (trajectory omega) n m).card = 2 := by
    simpa [thresholdCount] using hcounts.1
  have hD := thresholdSites_eq_current_insert_other
    (trajectory omega) n m hDcard hcurrent
  have hdispAt : secondFavoriteDisplacementAt m n omega = x :=
    (secondFavoriteDisplacement_at_levelTime_two htime.symm).symm.trans hdisp
  have hx : otherThresholdSite (trajectory omega) n m - trajectory omega n = x := by
    rw [← secondFavoriteDisplacementAt_eq m n omega]
    exact hdispAt
  have hfresh : shiftSteps n omega ∈ freshCreationSteps N m x :=
    (postWithTopStoppingBlock_mem_freshCreationBlock_iff htime.symm N m x).mp
      hfreshBlock
  have havold : ∀ j, 0 < j → j ≤ N →
      trajectory omega n + trajectory (shiftSteps n omega) j ∉
        thresholdSites (trajectory omega) n m := by
    intro j hjpos hjN
    rw [hD, Finset.mem_insert, Finset.mem_singleton]
    intro hold
    rcases hold with hcur | hother
    · have hzero : trajectory (shiftSteps n omega) j = 0 := by
        simpa only [add_eq_left] using hcur
      exact (hfresh.1 j hjpos hjN).1 hzero
    · have hoffset : trajectory (shiftSteps n omega) j = x := by
        rw [← hx]
        exact eq_sub_of_add_eq (by simpa [add_comm] using hother)
      exact (hfresh.1 j hjpos hjN).2 hoffset
  have hlevel : levelFavorite (trajectory omega) m 3 :=
    levelFavorite_succ_of_fresh_restart omega m 2 n (N)
      hm hcounts.1 hcounts.2 havold hfresh.2
  rw [levelEventSteps_eq_preimage m 3 (by omega)]
  exact hlevel

end H3Walk.RestartBridge

end


-- Adapted from LowerConclusion.lean in the cited public development.
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace H3Walk.LowerConclusion

open Lower LowerAssembly RestartBridge

theorem fairBlock_freshCreationBlock_toReal_eq
    (N : ℕ) (m : ℕ) (x : Point) :
    (fairBlock (N) (freshCreationBlock N m x)).toReal =
      fairSteps.real (freshCreationSteps N m x) := by
  rw [measureReal_def, ← fairSteps_map_stepBlock 0 (N)]
  rw [Measure.map_apply (measurable_stepBlock 0 (N))
    (measurableSet_freshCreationBlock N m x)]
  have heq : stepBlock 0 (N) =
      stepPrefix (N) := by
    funext omega j
    simp [stepBlock, stepPrefix]
  rw [heq]
  congr 2
  ext omega
  change stepPrefix (N) omega ∈ freshCreationBlock N m x ↔ _
  exact mem_freshCreationBlock_stepPrefix_iff N m x omega

theorem ae_mem_levelEventSteps_one (m : ℕ) (hm : 0 < m) :
    ∀ᵐ omega ∂fairSteps, omega ∈ levelEventSteps m 1 := by
  have hdivSteps : ∀ᵐ omega ∂fairSteps,
      MaxLocalTimeDiverges (trajectory omega) := by
    change ∀ᵐ omega ∂fairSteps,
      Tendsto (maxLocalTime (trajectory omega)) atTop atTop
    rw [← ae_map_iff measurable_trajectory.aemeasurable
      measurableSet_tendsto_maxLocalTime, ← simpleRandomWalk]
    exact ae_maxLocalTime_tendsto_atTop
  filter_upwards [hdivSteps] with omega hdiv
  rw [levelEventSteps_eq_preimage m 1 (by omega)]
  exact levelFavorite_one_of_maxLocalTimeDiverges (trajectory omega) m hm hdiv

theorem firstStage_condExp_lower
    (N : ℕ) (m : ℕ) (hm : 2 ≤ m) :
    ∀ᵐ omega ∂fairSteps,
      fairSteps.real (freshCreationSteps N m 0) ≤
        (fairSteps[(levelEventSteps m 2).indicator (1 : StepPath → ℝ) |
          (isStoppingTime_levelTimeSteps m 1).measurableSpace]) omega := by
  let B := levelEventSteps m 1
  let D := postWithTopStoppingBlock (levelTimeSteps m 1)
      (N) ⁻¹' freshCreationBlock N m 0
  let E := B ∩ D
  have hB : MeasurableSet[(isStoppingTime_levelTimeSteps m 1).measurableSpace] B :=
    measurableSet_levelEventSteps_at_current m 1
  have hBfinite : B ⊆ {omega | levelTimeSteps m 1 omega < ⊤} := by
    intro omega homega
    change levelTimeSteps m 1 omega < levelTimeSteps (m + 1) 1 omega at homega
    exact homega.trans_le le_top
  have hEmeas : MeasurableSet E :=
    ((isStoppingTime_levelTimeSteps m 1).measurableSpace_le B hB).inter
      ((measurable_postWithTopStoppingBlock (isStoppingTime_levelTimeSteps m 1)
        (N)) (measurableSet_freshCreationBlock N m 0))
  have hM2meas : MeasurableSet (levelEventSteps m 2) :=
    measurableSet_levelEventSteps m 2 (by omega)
  have hmono :
      fairSteps[E.indicator (1 : StepPath → ℝ) |
          (isStoppingTime_levelTimeSteps m 1).measurableSpace] ≤ᵐ[fairSteps]
        fairSteps[(levelEventSteps m 2).indicator (1 : StepPath → ℝ) |
          (isStoppingTime_levelTimeSteps m 1).measurableSpace] := by
    apply condExp_mono
    · exact (integrable_const 1).indicator hEmeas
    · exact (integrable_const 1).indicator hM2meas
    · exact Filter.Eventually.of_forall fun omega ↦ by
        by_cases he : omega ∈ E
        · have hm2 : omega ∈ levelEventSteps m 2 :=
            firstStage_freshCreation_subset_levelEventTwo N m hm he
          simp [Set.indicator, he, hm2]
        · by_cases hm2 : omega ∈ levelEventSteps m 2 <;>
            simp [Set.indicator, he, hm2]
  have hmarkov := condExp_indicator_inter_postWithTopStoppingBlock
    (isStoppingTime_levelTimeSteps m 1) hB hBfinite
    (N) (freshCreationBlock N m 0)
  have hBae := ae_mem_levelEventSteps_one m (by omega)
  filter_upwards [hmono, hmarkov, hBae] with omega hmono_o hmarkov_o hB_o
  calc
    fairSteps.real (freshCreationSteps N m 0) =
        (fairBlock (N)
          (freshCreationBlock N m 0)).toReal :=
      (fairBlock_freshCreationBlock_toReal_eq N m 0).symm
    _ = (fairBlock (N)
          (freshCreationBlock N m 0)).toReal * B.indicator
            (1 : StepPath → ℝ) omega := by simp [B, hB_o]
    _ = (fairSteps[E.indicator (1 : StepPath → ℝ) |
          (isStoppingTime_levelTimeSteps m 1).measurableSpace]) omega := by
      exact hmarkov_o.symm
    _ ≤ _ := hmono_o

/-- For an extended natural-valued stopping time, atomwise measurability is
enough to give Mathlib stopped-sigma-algebra measurability for an event that
itself forces the clock to be finite. -/
theorem measurableSet_stopping_of_atomwise_of_finite
    {tau : StepPath → WithTop ℕ} {A : Set StepPath}
    (htau : IsStoppingTime incrementFiltration tau)
    (hA : IsMeasurableAtWithTopStopping tau A)
    (hfinite : A ⊆ {omega | tau omega < ⊤}) :
    MeasurableSet[htau.measurableSpace] A := by
  rw [htau.measurableSet]
  constructor
  · have hdecomp : A = ⋃ n : ℕ, A ∩ {omega | tau omega = n} := by
      ext omega
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro homega
        have ht : tau omega < ⊤ := hfinite homega
        have htne : tau omega ≠ ⊤ := WithTop.lt_top_iff_ne_top.mp ht
        lift tau omega to ℕ using htne with n hn
        exact ⟨n, homega, rfl⟩
      · rintro ⟨n, homega, _⟩
        exact homega
    rw [hdecomp]
    exact MeasurableSet.iUnion fun n ↦ le_iSup incrementFiltration n _ (hA n)
  · intro i
    have hdecomp : A ∩ {omega | tau omega ≤ i} =
        ⋃ n : Fin (i + 1), A ∩ {omega | tau omega = (n : ℕ)} := by
      ext omega
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨homega, ht⟩
        have htne : tau omega ≠ ⊤ :=
          WithTop.lt_top_iff_ne_top.mp (ht.trans_lt (WithTop.coe_lt_top i))
        lift tau omega to ℕ using htne with n hn
        have hni : n ≤ i := WithTop.coe_le_coe.mp ht
        exact ⟨⟨n, Nat.lt_succ_of_le hni⟩, homega, rfl⟩
      · rintro ⟨n, homega, hn⟩
        refine ⟨homega, ?_⟩
        rw [hn]
        exact_mod_cast Nat.le_of_lt_succ n.isLt
    change MeasurableSet[incrementFiltration i]
      (A ∩ {omega | tau omega ≤ (i : WithTop ℕ)})
    rw [hdecomp]
    exact MeasurableSet.iUnion fun n ↦
      incrementFiltration.mono (Nat.le_of_lt_succ n.isLt) _ (hA n)

theorem secondStage_condExp_lower
    (N : ℕ) (m : ℕ) (hm : 2 ≤ m) (r : ℝ)
    (hr : ∀ x : Point, r ≤ fairSteps.real (freshCreationSteps N m x)) :
    ∀ᵐ omega ∂fairSteps,
      r * (levelEventSteps m 2).indicator (1 : StepPath → ℝ) omega ≤
        (fairSteps[(levelEventSteps m 3).indicator (1 : StepPath → ℝ) |
          (isStoppingTime_levelTimeSteps m 2).measurableSpace]) omega := by
  let target := fairSteps[(levelEventSteps m 3).indicator (1 : StepPath → ℝ) |
    (isStoppingTime_levelTimeSteps m 2).measurableSpace]
  have hfiber (x : Point) : ∀ᵐ omega ∂fairSteps,
      r * (levelEventSteps m 2 ∩
          {omega | secondFavoriteDisplacement m omega = x}).indicator
            (1 : StepPath → ℝ) omega ≤ target omega := by
    let B := levelEventSteps m 2 ∩
      {omega | secondFavoriteDisplacement m omega = x}
    let D := postWithTopStoppingBlock (levelTimeSteps m 2)
      (N) ⁻¹' freshCreationBlock N m x
    let E := B ∩ D
    have hBfinite : B ⊆ {omega | levelTimeSteps m 2 omega < ⊤} := by
      intro omega homega
      have hM : omega ∈ levelEventSteps m 2 := homega.1
      change levelTimeSteps m 2 omega < levelTimeSteps (m + 1) 1 omega at hM
      exact hM.trans_le le_top
    have hB : MeasurableSet[(isStoppingTime_levelTimeSteps m 2).measurableSpace] B :=
      measurableSet_stopping_of_atomwise_of_finite
        (isStoppingTime_levelTimeSteps m 2)
        (isMeasurableAtWithTopStopping_levelEventTwo_displacement_fiber m x)
        hBfinite
    have hEmeas : MeasurableSet E :=
      ((isStoppingTime_levelTimeSteps m 2).measurableSpace_le B hB).inter
        ((measurable_postWithTopStoppingBlock (isStoppingTime_levelTimeSteps m 2)
          (N)) (measurableSet_freshCreationBlock N m x))
    have hM3meas : MeasurableSet (levelEventSteps m 3) :=
      measurableSet_levelEventSteps m 3 (by omega)
    have hmono :
        fairSteps[E.indicator (1 : StepPath → ℝ) |
            (isStoppingTime_levelTimeSteps m 2).measurableSpace] ≤ᵐ[fairSteps]
          target := by
      apply condExp_mono
      · exact (integrable_const 1).indicator hEmeas
      · exact (integrable_const 1).indicator hM3meas
      · exact Filter.Eventually.of_forall fun omega ↦ by
          by_cases he : omega ∈ E
          · have hm3 : omega ∈ levelEventSteps m 3 :=
              secondStage_freshCreation_fiber_subset_levelEventThree N m hm x he
            simp [Set.indicator, he, hm3]
          · by_cases hm3 : omega ∈ levelEventSteps m 3 <;>
              simp [Set.indicator, he, hm3]
    have hmarkov := condExp_indicator_inter_postWithTopStoppingBlock
      (isStoppingTime_levelTimeSteps m 2) hB hBfinite
      (N) (freshCreationBlock N m x)
    filter_upwards [hmono, hmarkov] with omega hmono_o hmarkov_o
    calc
      r * B.indicator (1 : StepPath → ℝ) omega ≤
          fairSteps.real (freshCreationSteps N m x) *
              B.indicator (1 : StepPath → ℝ) omega := by
        exact mul_le_mul_of_nonneg_right (hr x) (by
          by_cases h : omega ∈ B <;> simp [Set.indicator, h])
      _ = (fairBlock (N)
            (freshCreationBlock N m x)).toReal *
              B.indicator (1 : StepPath → ℝ) omega := by
        rw [fairBlock_freshCreationBlock_toReal_eq]
      _ = (fairSteps[E.indicator (1 : StepPath → ℝ) |
            (isStoppingTime_levelTimeSteps m 2).measurableSpace]) omega := hmarkov_o.symm
      _ ≤ target omega := hmono_o
  have hall : ∀ᵐ omega ∂fairSteps, ∀ x : Point,
      r * (levelEventSteps m 2 ∩
          {omega | secondFavoriteDisplacement m omega = x}).indicator
            (1 : StepPath → ℝ) omega ≤ target omega := by
    rw [ae_all_iff]
    exact hfiber
  filter_upwards [hall] with omega homega
  let x := secondFavoriteDisplacement m omega
  have hx := homega x
  by_cases hM : omega ∈ levelEventSteps m 2
  · simpa [target, x, Set.indicator, hM] using hx
  · simpa [target, x, Set.indicator, hM] using hx

end H3Walk.LowerConclusion

end

section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace H3Walk
open TwoPointLogAvoidance

/-- The singleton version uses only the origin pieces of the last-exit partition. -/
private lemma singleLastExit (N : ℕ) :
    1 = ∑ j ∈ Finset.range (N + 1),
      endpointProbabilityReal j 0 * avoidanceProbability 0 (N - j) := by
  let E (j : Fin (N + 1)) := lastVisitPiece 0 N (j, false)
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (N + 1)))) E := by
    intro i _ j _ hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    intro w hi hj
    exact hij (Fin.ext ((mem_lastVisitPiece_time hi).symm.trans (mem_lastVisitPiece_time hj)))
  have hu : (⋃ j ∈ (Finset.univ : Finset (Fin (N + 1))), E j) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Finset.mem_univ, true_and, Set.mem_univ, iff_true]
    have h0 : trajectory w (lastPairVisit 0 N w) = 0 := by
      simpa using lastPairVisit_position 0 N w
    exact ⟨⟨lastPairVisit 0 N w, Nat.lt_succ_of_le (lastPairVisit_le 0 N w)⟩, trivial, rfl, h0⟩
  have h := measureReal_biUnion_finset (μ := fairSteps) hd
    (fun j _ ↦ measurableSet_lastVisitPiece 0 N (j, false)) (fun _ _ ↦ by finiteness)
  rw [hu, probReal_univ] at h
  rw [h, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ lastVisitPiece_measureReal_false 0 N j

private lemma evenEndpoint_lower (j : ℕ) :
    1 / (4 * (j + 1 : ℝ)) ≤ endpointProbabilityReal (2 * (j + 1)) 0 := by
  rw [← simpleRandomWalk_endpoint_toReal]
  change _ ≤ (simpleRandomWalk {s | s (2 * (j + 1)) = (0, 0)}).toReal
  rw [simpleRandomWalk_return_probability, ENNReal.toReal_ofReal (planarReturnProbability_pos (j + 1)).le]
  simpa only [Nat.cast_add, Nat.cast_one] using
    planarReturnProbability_lower_bound (n := j + 1) (by omega)

private lemma singletonAvoidance_mul_log (d : ℕ) :
    avoidanceProbability 0 (2 * d) * Real.log (d + 1 : ℝ) ≤ 4 := by
  let a := avoidanceProbability 0 (2 * d)
  let f (j : ℕ) := endpointProbabilityReal j 0 * avoidanceProbability 0 (2 * d - j)
  have he : (∑ i ∈ Finset.range d, f (2 * (i + 1))) ≤ 1 := by
    let g (i : ℕ) := 2 * (i + 1)
    have hg : Function.Injective g := by
      intro i j h
      dsimp [g] at h
      omega
    calc
      (∑ i ∈ Finset.range d, f (g i)) = ∑ j ∈ (Finset.range d).image g, f j :=
        (Finset.sum_image (fun _ _ _ _ h ↦ hg h)).symm
      _ ≤ ∑ j ∈ Finset.range (2 * d + 1), f j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          simp only [Finset.mem_range] at hi ⊢
          dsimp [g]
          omega
        · intro i _ _
          exact mul_nonneg (endpointProbabilityReal_nonneg ..) (avoidanceProbability_nonneg ..)
      _ = 1 := (singleLastExit (2 * d)).symm
  have hl : (∑ i ∈ Finset.range d, a * (1 / (4 * (i + 1 : ℝ)))) ≤
      ∑ i ∈ Finset.range d, f (2 * (i + 1)) := by
    apply Finset.sum_le_sum
    intro i _
    dsimp only [a, f]
    rw [mul_comm]
    exact mul_le_mul (evenEndpoint_lower i)
      (avoidanceProbability_antitone 0 (Nat.sub_le _ _))
      (avoidanceProbability_nonneg ..) (endpointProbabilityReal_nonneg ..)
  have hh : (∑ i ∈ Finset.range d, a * (1 / (4 * (i + 1 : ℝ)))) =
      a * (harmonic d : ℝ) / 4 := by
    simp only [← Finset.mul_sum]
    have hh' : (harmonic d : ℝ) = ∑ i ∈ Finset.range d, 1 / (i + 1 : ℝ) := by
      simp [harmonic, one_div]
    rw [hh', mul_div_assoc, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  rw [hh] at hl
  have h := hl.trans he
  have hlog : Real.log (d + 1 : ℝ) ≤ (harmonic d : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic d
  have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ a from avoidanceProbability_nonneg ..)
  change a * Real.log (d + 1 : ℝ) ≤ 4
  linarith

/-- A prefix event and an event depending on a fixed number of fresh increments
have product probability. -/
private lemma prefix_inter_shift {A B : Set StepPath} {n r : ℕ}
    (hA : MeasurableSet[incrementFiltration n] A)
    (hB : MeasurableSet[incrementFiltration r] B) :
    fairSteps.real (A ∩ shiftSteps n ⁻¹' B) = fairSteps.real A * fairSteps.real B := by
  rw [incrementFiltration_apply] at hA hB
  obtain ⟨C, hC, rfl⟩ := hA
  obtain ⟨D, hD, rfl⟩ := hB
  change fairSteps.real (stepPrefix n ⁻¹' C ∩ stepBlock n r ⁻¹' D) = _
  rw [measureReal_def, (indepFun_stepPrefix_stepBlock n r).measure_inter_preimage_eq_mul
    C D hC hD, ENNReal.toReal_mul]
  rw [← Measure.map_apply (measurable_stepBlock n r) hD, fairSteps_map_stepBlock]
  have hz : stepPrefix r = stepBlock 0 r := by ext w j; simp [stepPrefix, stepBlock]
  rw [measureReal_def fairSteps (stepPrefix r ⁻¹' D), hz,
    ← Measure.map_apply (measurable_stepBlock 0 r) hD, fairSteps_map_stepBlock]
  rfl

private lemma union_firstReturns (B : ℕ) :
    (⋃ j ∈ Finset.Icc 1 B, firstReturnAt j) = (avoidsPair 0 B)ᶜ := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_compl_iff]
  constructor
  · rintro ⟨j, hj, hw⟩ h
    exact (h j hw.1 (Finset.mem_Icc.mp hj).2).1 hw.2.1
  · intro hw
    change ¬ (∀ j, 0 < j → j ≤ B → trajectory w j ≠ 0 ∧ trajectory w j ≠ 0) at hw
    simp only [and_self] at hw
    push_neg at hw
    obtain ⟨j, hj, hjB, h⟩ := hw
    obtain ⟨i, hi, hret⟩ := firstReturnAt_exists_of_return hj h
    exact ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans hjB⟩, hret⟩

private lemma shiftedReturns_le (w : StepPath) {j : ℕ} (hj : 0 < j)
    (h0 : trajectory w j = 0) (r : ℕ) :
    localTime (trajectory (shiftSteps j w)) r 0 + 1 ≤
      localTime (trajectory w) (j + r) 0 := by
  induction r with
  | zero =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hbase : localTime (trajectory w) 0 0 = 1 := by
      simp [localTime_eq_sum_indicator, trajectory]
    have hshift : localTime (trajectory (shiftSteps (i + 1) w)) 0 0 = 1 := by
      simp [localTime_eq_sum_indicator, trajectory]
    have hmono := localTime_mono_time (trajectory w) (0 : Point) (Nat.zero_le i)
    change localTime (trajectory w) 0 0 ≤ localTime (trajectory w) i 0 at hmono
    rw [hbase] at hmono
    rw [hshift, Nat.add_zero, localTime_succ, if_pos h0]
    omega
  | succ r ih =>
    have he := trajectory_add_sub_trajectory w j (r + 1)
    rw [h0, sub_zero, ← Nat.add_assoc] at he
    rw [← Nat.add_assoc, localTime_succ (trajectory (shiftSteps j w)) r,
      localTime_succ (trajectory w) (j + r), he]
    omega

private def manyReturns (B m : ℕ) : Set StepPath :=
  {w | m + 1 ≤ localTime (trajectory w) (m * B) 0}

private lemma measurableSet_manyReturns (B m : ℕ) :
    MeasurableSet[incrementFiltration (m * B)] (manyReturns B m) := by
  rw [incrementFiltration_apply]
  let C : Set (Fin (m * B) → Direction) :=
    {u | m + 1 ≤ localTimePrefix (StoppedInsertion.trajectoryPrefix u) 0}
  refine ⟨C, (Set.to_countable C).measurableSet, ?_⟩
  ext w
  simp [C, manyReturns, localTime, StoppedInsertion.trajectoryPrefix_stepPrefix]

private lemma measure_manyReturns (B m : ℕ) :
    (1 - avoidanceProbability 0 B) ^ m ≤ fairSteps.real (manyReturns B m) := by
  have hq : 0 ≤ 1 - avoidanceProbability 0 B := sub_nonneg.mpr (avoidanceProbability_le_one ..)
  induction m with
  | zero =>
    have he : manyReturns B 0 = Set.univ := by
      ext w
      simp [manyReturns, localTime_eq_sum_indicator, trajectory]
    simp [he, probReal_univ]
  | succ m ih =>
    let D (j : ℕ) := firstReturnAt j ∩ shiftSteps j ⁻¹' manyReturns B m
    have hsub : (⋃ j ∈ Finset.Icc 1 B, D j) ⊆ manyReturns B (m + 1) := by
      intro w hw
      simp only [Set.mem_iUnion, D, Set.mem_inter_iff, Set.mem_preimage] at hw
      obtain ⟨j, hj, hjret, htail⟩ := hw
      have he := shiftedReturns_le w hjret.1 hjret.2.1 (m * B)
      have hmono := localTime_mono_time (trajectory w) (0 : Point)
        (show j + m * B ≤ (m + 1) * B by
          rw [Nat.add_mul]
          simpa [add_comm] using Nat.add_le_add_left (Finset.mem_Icc.mp hj).2 (m * B))
      change localTime (trajectory w) (j + m * B) 0 ≤
        localTime (trajectory w) ((m + 1) * B) 0 at hmono
      change m + 1 ≤ localTime (trajectory (shiftSteps j w)) (m * B) 0 at htail
      change m + 1 + 1 ≤ localTime (trajectory w) ((m + 1) * B) 0
      omega
    have hdis : Set.PairwiseDisjoint (↑(Finset.Icc 1 B)) D := by
      intro i _ j _ hij
      exact (firstReturnAt_pairwise_disjoint hij).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas (j : ℕ) : MeasurableSet (D j) :=
      (measurableSet_firstReturnAt j).inter ((measurable_shiftSteps j)
        (incrementFiltration.le _ _ (measurableSet_manyReturns B m)))
    have hp :
        fairSteps.real (⋃ j ∈ Finset.Icc 1 B, D j) =
        (1 - avoidanceProbability 0 B) * fairSteps.real (manyReturns B m) := by
      rw [measureReal_biUnion_finset hdis (fun j _ ↦ hmeas j) (fun _ _ ↦ by finiteness)]
      simp_rw [D, prefix_inter_shift (measurableSet_firstReturnAt_filtration _) (measurableSet_manyReturns B m)]
      rw [← Finset.sum_mul, ← measureReal_biUnion_finset
        (fun _ _ _ _ hij ↦ firstReturnAt_pairwise_disjoint hij)
        (fun j _ ↦ measurableSet_firstReturnAt j) (fun _ _ ↦ by finiteness),
        union_firstReturns, measureReal_compl (measurableSet_avoidsPair 0 B), probReal_univ]
      rfl
    exact (by rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left ih hq :
        _ ≤ (1 - avoidanceProbability 0 B) * fairSteps.real (manyReturns B m)).trans
      (hp ▸ measureReal_mono hsub)

private def missesHeight (m n : ℕ) : Set StepPath :=
  {w | ¬ 1 ≤ thresholdCount (trajectory w) n m}

private lemma measurableSet_missesHeight (m n : ℕ) :
    MeasurableSet[incrementFiltration n] (missesHeight m n) :=
  (StoppedInsertion.measurableSet_thresholdCount_ge n m 1).compl

private lemma missesHeight_sub {m n r : ℕ} (hm : 0 < m) :
    missesHeight m (n + r) ⊆ missesHeight m n ∩ shiftSteps n ⁻¹' missesHeight m r := by
  intro w hw
  constructor
  · intro h
    exact hw (h.trans (thresholdCount_mono_time _ _ (Nat.le_add_right n r)))
  · intro h
    obtain ⟨y, hy⟩ := Finset.card_pos.mp h
    have hl := (mem_thresholdSites_iff _ _ _ _ hm).mp hy
    have hglob := hl.trans (RestartBridge.localTime_shift_le_localTime_add w n r y)
    exact hw (Finset.card_pos.mpr ⟨_, (mem_thresholdSites_iff _ _ _ _ hm).mpr hglob⟩)

private lemma measure_missesHeight_blocks {m : ℕ} (hm : 0 < m) (L K : ℕ) :
    fairSteps.real (missesHeight m (L * K)) ≤ (fairSteps.real (missesHeight m L)) ^ K := by
  induction K with
  | zero =>
    simpa using (measureReal_mono (μ := fairSteps) (subset_univ (missesHeight m 0))).trans_eq
      probReal_univ
  | succ K ih =>
    rw [Nat.mul_succ, pow_succ]
    calc
      _ ≤ fairSteps.real (missesHeight m (L * K) ∩ shiftSteps (L * K) ⁻¹' missesHeight m L) :=
        measureReal_mono (missesHeight_sub hm)
      _ = fairSteps.real (missesHeight m (L * K)) * fairSteps.real (missesHeight m L) :=
        prefix_inter_shift (measurableSet_missesHeight ..) (measurableSet_missesHeight ..)
      _ ≤ _ := mul_le_mul_of_nonneg_right ih measureReal_nonneg

private lemma measure_missesHeight_single {m : ℕ} (hm : 0 < m) (B : ℕ) :
    fairSteps.real (missesHeight m (m * B)) ≤ 1 - (1 - avoidanceProbability 0 B) ^ m := by
  have hsub : manyReturns B m ⊆ (missesHeight m (m * B))ᶜ := by
    intro w hw
    change ¬ w ∈ missesHeight m (m * B)
    intro h
    have he : m ≤ localTime (trajectory w) (m * B) 0 :=
      Nat.le_succ m |>.trans hw
    apply h
    exact Finset.card_pos.mpr ⟨0, (mem_thresholdSites_iff _ _ _ _ hm).mpr he⟩
  have h := (measure_manyReturns B m).trans (measureReal_mono hsub)
  have hmeas : MeasurableSet (missesHeight m (m * B)) :=
    incrementFiltration.le _ _ (measurableSet_missesHeight ..)
  rw [measureReal_compl hmeas, probReal_univ] at h
  linarith

end H3Walk
end

section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace H3Walk
open TwoPointLogAvoidance LowerAssembly

private def heightScale (m : ℕ) := Nat.sqrt m + 1
private def blockCount (m : ℕ) := 2 ^ (16 * heightScale m)
private def returnHorizon (m : ℕ) := 2 * blockCount m
private def trialHorizon (m : ℕ) := m * returnHorizon m * blockCount m

private lemma scale_pos (m : ℕ) : 0 < heightScale m := by simp [heightScale]

private lemma height_le_scale_sq (m : ℕ) : m ≤ heightScale m ^ 2 :=
  (Nat.lt_succ_sqrt' m).le

private lemma scale_sq_le (m : ℕ) (hm : 0 < m) :
    (heightScale m : ℝ) ^ 2 ≤ 4 * (m : ℝ) := by
  have h₁ : (1 : ℝ) ≤ (Nat.sqrt m : ℝ) := by
    exact_mod_cast (Nat.sqrt_pos.mpr hm)
  have h₂ : (Nat.sqrt m : ℝ) ^ 2 ≤ (m : ℝ) := by
    exact_mod_cast Nat.sqrt_le' m
  have h₃ : (heightScale m : ℝ) ≤ 2 * (Nat.sqrt m : ℝ) := by
    simp only [heightScale, Nat.cast_add, Nat.cast_one]
    linarith
  calc
    (heightScale m : ℝ) ^ 2 ≤ (2 * (Nat.sqrt m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ _
    _ ≤ 4 * (m : ℝ) := by nlinarith

private lemma log_blockCount_bound (m : ℕ) :
    8 * (heightScale m : ℝ) ≤ Real.log (blockCount m + 1 : ℝ) := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have hK : (0 : ℝ) < (blockCount m : ℝ) := Nat.cast_pos.mpr
    (pow_pos (by decide : 0 < (2 : ℕ)) (16 * heightScale m))
  have hx : Real.log (blockCount m : ℝ) ≤ Real.log (blockCount m + 1 : ℝ) :=
    Real.log_le_log hK (le_add_of_nonneg_right zero_le_one)
  have he : Real.log (blockCount m : ℝ) = 16 * (heightScale m : ℝ) * Real.log 2 := by
    simp only [blockCount, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
  rw [he] at hx
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (heightScale m)) (sub_nonneg.mpr hlog)]

private lemma singleAvoidance_returnHorizon (m : ℕ) :
    avoidanceProbability 0 (returnHorizon m) ≤ 1 / (2 * (heightScale m : ℝ)) := by
  have h := singletonAvoidance_mul_log (blockCount m)
  have hm : (0 : ℝ) < heightScale m := by exact_mod_cast scale_pos m
  have hg := mul_le_mul_of_nonneg_left (log_blockCount_bound m)
    (avoidanceProbability_nonneg 0 (returnHorizon m))
  change avoidanceProbability 0 (returnHorizon m) * Real.log (blockCount m + 1 : ℝ) ≤ 4 at h
  apply (le_div_iff₀ (by positivity)).mpr
  linarith [hg.trans h]

private lemma manyReturns_bound (m : ℕ) :
    (1 / 2 : ℝ) ^ heightScale m ≤ (1 - avoidanceProbability 0 (returnHorizon m)) ^ m := by
  let k := heightScale m
  let u : ℝ := 1 / (2 * (k : ℝ))
  have hk : (0 : ℝ) < k := by exact_mod_cast scale_pos m
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast scale_pos m
  have hu : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₁ : (1 / 2 : ℝ) ≤ (1 - u) ^ k := by
    have hb := one_add_mul_le_pow (a := -u) (by linarith : -2 ≤ -u) k
    have he : (k : ℝ) * u = 1 / 2 := by dsimp [u]; field_simp
    rw [← sub_eq_add_neg, mul_neg, he] at hb
    linarith
  calc
    (1 / 2 : ℝ) ^ k ≤ ((1 - u) ^ k) ^ k := pow_le_pow_left₀ (by norm_num) h₁ _
    _ = (1 - u) ^ (k ^ 2) := by rw [pow_two k, pow_mul]
    _ ≤ (1 - u) ^ m := pow_le_pow_of_le_one (by linarith) (by linarith) (height_le_scale_sq m)
    _ ≤ (1 - avoidanceProbability 0 (returnHorizon m)) ^ m :=
      pow_le_pow_left₀ (by linarith)
        (sub_le_sub_left (singleAvoidance_returnHorizon m) 1) _

private lemma blockCount_times_success (m : ℕ) :
    10000 * (heightScale m : ℝ) ≤ (blockCount m : ℝ) * (1 / 2 : ℝ) ^ heightScale m := by
  let k := heightScale m
  have hpow : (blockCount m : ℝ) * (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ 15) ^ k := by
    simp only [blockCount, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    change (2 : ℝ) ^ (16 * k) * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (15 * k)
    rw [pow_mul, pow_mul, ← mul_pow]
    norm_num
  rw [hpow]
  have h := one_add_mul_le_pow (a := (32767 : ℝ)) (by norm_num) k
  norm_num at h ⊢
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  linarith

private lemma log_trialHorizon (m : ℕ) (hm : 0 < m) :
    Real.log (trialHorizon m : ℝ) ≤ 35 * (heightScale m : ℝ) := by
  let k := heightScale m
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (scale_pos m)
  have hmk : (m : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
    have h₁ : (m : ℝ) ≤ (k : ℝ) ^ 2 := by
      simpa only [Nat.cast_pow] using (Nat.cast_le.mpr (height_le_scale_sq m) :
        (m : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ))
    have h₂ : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le.mpr (Nat.lt_two_pow_self (n := k)).le :
          (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))
    exact h₁.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ _)
  have hlogm : Real.log (m : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by
    have h := Real.log_le_log hm' hmk
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, ← mul_assoc] at h
  have hlogN : Real.log (trialHorizon m : ℝ) =
      Real.log (m : ℝ) + (1 + 32 * (k : ℝ)) * Real.log 2 := by
    simp only [trialHorizon, returnHorizon, blockCount, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hm'.ne' (by positivity),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.log_pow]
    simp only [Nat.cast_mul, Nat.cast_ofNat, k]
    ring
  have ht : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  rw [hlogN]
  change Real.log (m : ℝ) + (1 + 32 * (k : ℝ)) * Real.log 2 ≤ 35 * (k : ℝ)
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sub_nonneg.mpr ht)]

private lemma trialHorizon_ge_two (m : ℕ) (hm : 0 < m) : 2 ≤ trialHorizon m := by
  have hK : 1 ≤ blockCount m := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hm' : 1 ≤ m := hm
  unfold trialHorizon returnHorizon
  calc
    2 = 1 * (2 * 1) * 1 := by decide
    _ ≤ m * (2 * blockCount m) * blockCount m := by gcongr

private lemma failure_le_inv_scale (m : ℕ) (hm : 0 < m) :
    fairSteps.real (missesHeight m (trialHorizon m)) ≤ 1 / (10000 * (heightScale m : ℝ)) := by
  let k := heightScale m
  let p : ℝ := (1 / 2 : ℝ) ^ k
  let K := blockCount m
  let B := returnHorizon m
  have hs : p ≤ (1 - avoidanceProbability 0 B) ^ m := manyReturns_bound m
  have h₀ : (0 : ℝ) ≤ 1 - p := by
    have hp : p ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) k
    linarith
  have hl : (0 : ℝ) < 10000 * (k : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast scale_pos m
    positivity
  have he : 10000 * (k : ℝ) ≤ Real.exp ((K : ℝ) * p) := by
    have h := Real.add_one_le_exp ((K : ℝ) * p)
    linarith [blockCount_times_success m]
  calc
    fairSteps.real (missesHeight m (trialHorizon m)) ≤
        (fairSteps.real (missesHeight m (m * B))) ^ K :=
      measure_missesHeight_blocks hm (m * B) K
    _ ≤ (1 - p) ^ K := pow_le_pow_left₀ measureReal_nonneg
      ((measure_missesHeight_single hm B).trans (sub_le_sub_left hs 1)) _
    _ ≤ Real.exp (-p) ^ K := pow_le_pow_left₀ h₀ (Real.one_sub_le_exp_neg p) _
    _ = (Real.exp ((K : ℝ) * p))⁻¹ := by
      rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg]
    _ ≤ 1 / (10000 * (k : ℝ)) := by
      rw [one_div]
      exact inv_anti₀ hl he

/-- The cost of preserving up to two old favourites while the fresh block
reaches height m. Only an elementary block lower bound on the maximum is used. -/
private lemma freshProbability (m : ℕ) (hm : 0 < m) (x : Point) :
    1 / (10000 * (heightScale m : ℝ)) ≤
      fairSteps.real (freshCreationSteps (trialHorizon m) m x) := by
  let N := trialHorizon m
  let A := avoidsPair x N
  let U := freshCreationSteps N m x
  have hN := trialHorizon_ge_two m hm
  have hl : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hk : (0 : ℝ) < heightScale m := by exact_mod_cast scale_pos m
  have hlow : 1 / (5000 * (heightScale m : ℝ)) ≤ fairSteps.real A :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith [log_trialHorizon m hm])).trans
      (avoidanceProbability_lower_one_div_log x hN)
  have hsub : A ⊆ U ∪ missesHeight m N := by
    intro w hw
    by_cases ht : 1 ≤ thresholdCount (trajectory w) N m
    · exact Or.inl ⟨hw, (levelTimeSteps_le_iff m 1 N w).mpr ht⟩
    · exact Or.inr ht
  have h := (measureReal_mono (μ := fairSteps) hsub).trans (measureReal_union_le U _)
  have hfail := failure_le_inv_scale m hm
  change _ ≤ fairSteps.real U
  have hconst : (1 : ℝ) / (5000 * (heightScale m : ℝ)) =
      2 * (1 / (10000 * (heightScale m : ℝ))) := by
    field_simp
    <;> ring
  rw [hconst] at hlow
  linarith

end H3Walk
end

section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace H3Walk
open LowerAssembly LowerConclusion

private lemma frequently_exact_three_heights :
    ∀ᵐ w ∂fairSteps, ∃ᶠ m in atTop, levelFavorite (trajectory w) m 3 := by
  let c : ℝ := 1 / 400000000
  let q (m : ℕ) : ℝ := 1 / (10000 * (heightScale m : ℝ))
  have hprod (m : ℕ) (hm : 0 < m) : c / (m : ℝ) ≤ q m * q m := by
    have hk : (0 : ℝ) < heightScale m := by exact_mod_cast scale_pos m
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have he : q m * q m = 1 / (100000000 * (heightScale m : ℝ) ^ 2) := by
      dsimp only [q]
      field_simp
      norm_num
    rw [he]
    dsimp only [c]
    rw [div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith [scale_sq_le m hm]
  have hcond : ∀ᵐ w ∂fairSteps, ∀ m : ℕ, 1 ≤ m →
      c / ((m + 1 : ℕ) : ℝ) ≤
        (fairSteps[(levelEventSteps (m + 1) 3).indicator (1 : StepPath → ℝ) |
          levelFiltration m]) w := by
    rw [ae_all_iff]
    intro m
    by_cases hm : 1 ≤ m
    · let ℓ := m + 1
      have hs : 2 ≤ ℓ := by omega
      have hle : levelFiltration m ≤
          (isStoppingTime_levelTimeSteps ℓ 2).measurableSpace := by
        rw [levelFiltration_apply]
        exact IsStoppingTime.measurableSpace_mono (isStoppingTime_levelTimeSteps ℓ 1)
          (isStoppingTime_levelTimeSteps ℓ 2) (levelTimeSteps_mono_count ℓ (by omega))
      have hfirst : ∀ᵐ w ∂fairSteps,
          q ℓ ≤ (fairSteps[(levelEventSteps ℓ 2).indicator (1 : StepPath → ℝ) |
            levelFiltration m]) w := by
        rw [levelFiltration_apply]
        filter_upwards [firstStage_condExp_lower (trialHorizon ℓ) ℓ hs] with w h
        exact (freshProbability ℓ (by omega) 0).trans h
      have hsecond := secondStage_condExp_lower (trialHorizon ℓ) ℓ hs (q ℓ)
        (freshProbability ℓ (by omega))
      have htwo := condExp_indicator_localized_lower_bound hle
        (isStoppingTime_levelTimeSteps ℓ 2).measurableSpace_le
        (measurableSet_levelEventSteps_at_current ℓ 2)
        (measurableSet_levelEventSteps ℓ 3 (by omega)) (by dsimp only [q]; positivity)
        hsecond hfirst
      filter_upwards [htwo] with w h _
      exact (hprod ℓ (by omega)).trans h
    · exact Eventually.of_forall fun _ h ↦ (hm h).elim
  have hf : ∀ᵐ w ∂fairSteps, ∃ᶠ m in atTop, w ∈ levelEventSteps m 3 := by
    apply Lower.ae_frequently_mem_of_eventually_harmonic_conditional_lower_bound
      (F := levelFiltration) (fun m ↦ measurableSet_levelEventSteps_levelFiltration m 3)
      (show 0 < c by norm_num [c])
    filter_upwards [hcond] with w hw
    exact eventually_atTop.mpr ⟨1, hw⟩
  filter_upwards [hf] with w hw
  exact hw.mono fun m hm ↦
    (levelFavorite_iff_thresholdTime_lt (trajectory w) m 3 (by omega)).mpr hm

end H3Walk
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

namespace Erdos1165HeightBridge

abbrev Point := ℤ × ℤ
abbrev Path := ℕ → Point
abbrev Directions := ℕ → Fin 4
abbrev coord (k : ℕ) (s : Path) : Point := s k

def step (d : Fin 4) : Point :=
  if d.val = 0 then (1, 0) else if d.val = 1 then (-1, 0)
    else if d.val = 2 then (0, 1) else (0, -1)

theorem step_inj : Function.Injective step := by
  intro d e h
  fin_cases d <;> fin_cases e <;> first | rfl | norm_num [step] at h

theorem range_step : Set.range step = Erdos1165.steps := by
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    fin_cases d <;> norm_num [step, Erdos1165.steps]
  · simp only [Erdos1165.steps, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem count_steps : (Measure.count : Measure Point) Erdos1165.steps = 4 := by
  have h : (↑(Finset.univ.image step) : Set Point) = Erdos1165.steps := by
    simpa using range_step
  rw [← h, Measure.count_apply_finset, Finset.card_image_of_injective _ step_inj]
  norm_num

noncomputable def fair : Measure (Fin 4) := ProbabilityTheory.uniformOn Set.univ

noncomputable instance : IsProbabilityMeasure fair := by
  unfold fair
  infer_instance

noncomputable def μdir : Measure Directions := Measure.infinitePi fun _ : ℕ => fair

noncomputable instance : IsProbabilityMeasure μdir := by
  unfold μdir
  infer_instance

noncomputable abbrev μ : Measure Path :=
  Measure.infinitePi fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps

def increments (s : Directions) : Path := fun k => step (s k)

def trajectory (s : Directions) : Path := fun n => Erdos1165.position coord n (increments s)

noncomputable def μwalk : Measure Path := Measure.map trajectory μdir

theorem measurable_increments : Measurable increments :=
  measurable_pi_lambda _ fun k => Measurable.of_discrete.comp (measurable_pi_apply k)

theorem measurable_trajectory : Measurable trajectory := by
  apply measurable_pi_lambda
  intro n
  unfold trajectory Erdos1165.position
  exact Finset.measurable_fun_sum _ fun k _ => (measurable_pi_apply k).comp measurable_increments

theorem step_law : Measure.map step fair = ProbabilityTheory.cond Measure.count Erdos1165.steps := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete, count_steps]
  by_cases hx : x ∈ Set.range step
  · obtain ⟨d, rfl⟩ := hx
    have hpre : step ⁻¹' {step d} = {d} := by ext e; simp [step_inj.eq_iff]
    have hin : step d ∈ Erdos1165.steps := range_step ▸ Set.mem_range_self d
    rw [hpre, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hin), fair, uniformOn_univ]
    norm_num
  · have hpre : step ⁻¹' {x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact hx ⟨d, hd⟩
    have hdis : Disjoint Erdos1165.steps {x} := by
      simpa [← range_step] using hx
    rw [hpre, hdis.inter_eq, measure_empty, measure_empty, mul_zero]

theorem increments_law : Measure.map increments μdir = μ := by
  unfold increments μdir
  rw [Measure.infinitePi_map_pi _ (fun _ => Measurable.of_discrete), step_law]

theorem canonical_isProbabilityMeasure : IsProbabilityMeasure μ := by
  rw [← increments_law]
  constructor
  rw [Measure.map_apply measurable_increments MeasurableSet.univ, Set.preimage_univ, measure_univ]

def visits (n : ℕ) (p : Path) (x : Point) : ℕ :=
  (Finset.univ.filter fun i : Fin (n + 1) => p i = x).card

def visited (n : ℕ) (p : Path) : Finset Point :=
  Finset.univ.image fun i : Fin (n + 1) => p i

def peak (n : ℕ) (p : Path) : ℕ := (visited n p).sup (visits n p)

def favourites (n : ℕ) (p : Path) : Finset Point :=
  (visited n p).filter fun x => visits n p x = peak n p

theorem visits_trajectory (n : ℕ) (s : Directions) (x : Point) :
    visits n (trajectory s) x = Erdos1165.localTime coord n (increments s) x := by
  unfold visits Erdos1165.localTime
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hi⟩
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro k hk
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_filter.mp hk
    exact ⟨⟨k, Finset.mem_range.mp hk₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁⟩, rfl⟩

theorem visits_le_peak (n : ℕ) (p : Path) (x : Point) : visits n p x ≤ peak n p := by
  by_cases hx : x ∈ visited n p
  · exact Finset.le_sup hx
  · have hzero : visits n p x = 0 := by
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    rw [hzero]
    exact Nat.zero_le _

def heightTie (s : Path) (m n : ℕ) : Prop :=
  (∀ x, Erdos1165.localTime coord n s x ≤ m) ∧
  (∃ x, Erdos1165.localTime coord n s x = m) ∧
  (3 : ℕ∞) ≤ (Erdos1165.favouriteSites coord n s).encard

theorem tie_of_trajectory (n m : ℕ) (s : Directions)
    (hp : peak n (trajectory s) = m) (hf : 3 ≤ (favourites n (trajectory s)).card) :
    heightTie (increments s) m n := by
  have hle (x : Point) : Erdos1165.localTime coord n (increments s) x ≤ m := by
    rw [← visits_trajectory, ← hp]
    exact visits_le_peak n _ x
  have hsub : (↑(favourites n (trajectory s)) : Set Point) ⊆
      Erdos1165.favouriteSites coord n (increments s) := by
    intro x hx y
    have heq := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    rw [hp, visits_trajectory] at heq
    exact heq ▸ hle y
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (favourites n (trajectory s)).card by omega)
  refine ⟨hle, ⟨x, ?_⟩, ?_⟩
  · rw [← visits_trajectory, ← hp]
    exact (Finset.mem_filter.mp hx).2
  · refine le_trans ?_ (Set.encard_le_encard hsub)
    simpa using (ENat.natCast_le_natCast.mpr hf)

theorem position_eq_of_prefix {s t : Path} {n k : ℕ}
    (h : ∀ j < n, s j = t j) (hk : k ≤ n) :
    Erdos1165.position coord k s = Erdos1165.position coord k t := by
  apply Finset.sum_congr rfl
  intro j hj
  exact h j ((Finset.mem_range.mp hj).trans_le hk)

theorem localTime_eq_of_prefix {s t : Path} {n : ℕ}
    (h : ∀ j < n, s j = t j) (x : Point) :
    Erdos1165.localTime coord n s x = Erdos1165.localTime coord n t x := by
  unfold Erdos1165.localTime
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [position_eq_of_prefix h (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem measurableSet_of_prefix (n : ℕ) (p : Path → Prop)
    (h : ∀ s t : Path, (∀ j < n, s j = t j) → (p s ↔ p t)) : MeasurableSet {s | p s} := by
  let r (s : Path) (i : Fin n) : Point := s i
  let e (v : Fin n → Point) (j : ℕ) : Point := if hj : j < n then v ⟨j, hj⟩ else 0
  have hr : Measurable r := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  have hm : MeasurableSet {v | p (e v)} := MeasurableSet.of_discrete
  convert hm.preimage hr using 1
  ext s
  exact h s (e (r s)) (fun j hj => by simp [e, r, hj])

theorem measurableSet_heightTie (m n : ℕ) : MeasurableSet {s | heightTie s m n} := by
  apply measurableSet_of_prefix n
  intro s t h
  have hf : Erdos1165.favouriteSites coord n s = Erdos1165.favouriteSites coord n t := by
    ext x
    change (∀ y, Erdos1165.localTime coord n s y ≤ Erdos1165.localTime coord n s x) ↔
      (∀ y, Erdos1165.localTime coord n t y ≤ Erdos1165.localTime coord n t x)
    simp_rw [localTime_eq_of_prefix h]
  unfold heightTie
  simp_rw [localTime_eq_of_prefix h, hf]

theorem measurableSet_unboundedHeightTie :
    MeasurableSet {s : Path | ∀ M : ℕ, ∃ m ≥ M, ∃ n : ℕ, heightTie s m n} := by
  let A (M m n : ℕ) : Set Path := {s | M ≤ m ∧ heightTie s m n}
  have h : {s : Path | ∀ M : ℕ, ∃ m ≥ M, ∃ n : ℕ, heightTie s m n} =
      ⋂ M : ℕ, ⋃ m : ℕ, ⋃ n : ℕ, A M m n := by
    ext s
    simp [A, and_comm, exists_and_right]
  rw [h]
  refine MeasurableSet.iInter fun M => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => ?_
  by_cases hMm : M ≤ m
  · simpa [A, hMm] using measurableSet_heightTie m n
  · simp [A, hMm]

/-- The published favourite-level event on trajectories implies the exact H3 on increments. -/
theorem h3_of_frequently_exact_three
    (h : ∀ᵐ p ∂μwalk, ∃ᶠ m in atTop,
      ∃ n, peak n p = m ∧ (favourites n p).card = 3) :
    OMA.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1.H3 := by
  have hh := ae_of_ae_map measurable_trajectory.aemeasurable h
  change ∀ᵐ s ∂μ, ∀ M : ℕ, ∃ m ≥ M, ∃ n : ℕ, heightTie s m n
  rw [← increments_law, ae_map_iff measurable_increments.aemeasurable measurableSet_unboundedHeightTie]
  filter_upwards [hh] with s hs M
  obtain ⟨m, hm, n, hpeak, hcard⟩ := frequently_atTop.mp hs M
  exact ⟨m, hm, n, tie_of_trajectory n m s hpeak hcard.ge⟩

end Erdos1165HeightBridge

end

open MeasureTheory Filter

theorem OMA.solution : OMA.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1.H3 := by
  apply Erdos1165HeightBridge.h3_of_frequently_exact_three
  rw [Erdos1165HeightBridge.μwalk, ae_map_iff
    Erdos1165HeightBridge.measurable_trajectory.aemeasurable]
  · have he : Erdos1165HeightBridge.trajectory = H3Walk.trajectory := by
      have hstep : Erdos1165HeightBridge.step = H3Walk.directionVector := by
        funext i
        fin_cases i <;> rfl
      funext s n
      unfold Erdos1165HeightBridge.trajectory Erdos1165HeightBridge.increments
        Erdos1165.position H3Walk.trajectory
      simp only [hstep]
    rw [he]
    exact H3Walk.frequently_exact_three_heights
  · exact H3Walk.measurableSet_frequentLevelFavoriteSet 3 (by decide)
