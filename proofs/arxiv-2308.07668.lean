import OMAStatements.S_arxiv_2308_07668
import Mathlib

-- Lemma 20, Theorem 29 and Theorem 30 of arXiv:2308.07668.
-- Lemma 20: off the diagonal d_c takes values in [1, 2], which gives the triangle inequality.
-- Theorem 29: colour a pair of reals by whether the usual order agrees with a well-ordering.
-- A monochromatic set is then well-ordered by < or by >, hence countable (disjoint open
-- intervals from each point to its successor).
-- Theorem 30: identify the set with the family of subsets of [0, 1] and colour a pair of
-- distinct subsets by a chosen point of their symmetric difference. Three subsets cannot
-- pairwise differ at the same point.

namespace OMA.Proof_arxiv_2308_07668

open OMA.S_arxiv_2308_07668

theorem dC_bounds {X : Type*} (c : Sym2 X → ℝ) (hc : ∀ p, c p ∈ Set.Icc (0 : ℝ) 1) (x y : X)
    (h : x ≠ y) : 1 ≤ dC c x y ∧ dC c x y ≤ 2 := by
  have h1 := hc s(x, y)
  rw [dC, if_neg h]
  constructor <;> linarith [h1.1, h1.2]

theorem part1 {X : Type*} (c : Sym2 X → ℝ) (hc : ∀ p, c p ∈ Set.Icc (0 : ℝ) 1) :
    (∃ m : MetricSpace X, ∀ x y, m.dist x y = dC c x y) ∧ ∀ x y, dC c x y ≤ 2 := by
  have self : ∀ x, dC c x x = 0 := fun x => by simp [dC]
  have comm : ∀ x y, dC c x y = dC c y x := fun x y => by
    by_cases h : x = y
    · subst h; rfl
    · rw [dC, dC, if_neg h, if_neg (Ne.symm h), Sym2.eq_swap]
  have bound : ∀ x y, dC c x y ≤ 2 := fun x y => by
    by_cases h : x = y
    · subst h; rw [self]; norm_num
    · exact (dC_bounds c hc x y h).2
  have tri : ∀ x y z, dC c x z ≤ dC c x y + dC c y z := fun x y z => by
    by_cases h1 : x = y
    · subst h1; rw [self]; linarith
    by_cases h2 : y = z
    · subst h2; rw [self]; linarith
    linarith [bound x z, (dC_bounds c hc x y h1).1, (dC_bounds c hc y z h2).1]
  refine ⟨⟨{ dist := dC c, dist_self := self, dist_comm := comm, dist_triangle := tri,
             eq_of_dist_eq_zero := ?_ }, fun _ _ => rfl⟩, bound⟩
  intro x y h
  by_contra hne
  have := (dC_bounds c hc x y hne).1
  have h2 : dC c x y = 0 := h
  linarith

theorem key (S : Set ℝ)
    (h : ∀ T : Set ℝ, T ⊆ S → T.Nonempty → ∃ m ∈ T, ∀ t ∈ T, m ≤ t) : S.Countable := by
  classical
  have hy : ∀ x : ℝ, ∃ y : ℝ, x < y ∧ ∀ t ∈ S, x < t → y ≤ t := by
    intro x
    by_cases hne : (S ∩ Set.Ioi x).Nonempty
    · obtain ⟨m, hm, hmin⟩ := h _ Set.inter_subset_left hne
      exact ⟨m, hm.2, fun t ht hxt => hmin t ⟨ht, hxt⟩⟩
    · exact ⟨x + 1, by linarith, fun t ht hxt => absurd ⟨t, ht, hxt⟩ hne⟩
  choose y hy1 hy2 using hy
  refine Set.PairwiseDisjoint.countable_of_Ioo (y := y) ?_ (fun x _ => hy1 x)
  intro a ha b hb hab
  rw [Function.onFun, Set.disjoint_left]
  rintro z ⟨hz1, hz2⟩ ⟨hz3, hz4⟩
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have := hy2 a b hb hlt; linarith
  · have := hy2 b a ha hlt; linarith

theorem part2R : ∃ c : Sym2 ℝ → Bool, ∀ S : Set ℝ, IsMonochromatic c S → S.Countable := by
  classical
  let c : Sym2 ℝ → Bool := fun p => decide (∃ u v : ℝ, p = s(u, v) ∧ u < v ∧ WellOrderingRel u v)
  have hc : ∀ u v : ℝ, u < v → (c s(u, v) = true ↔ WellOrderingRel u v) := by
    intro u v huv
    simp only [c, decide_eq_true_eq]
    constructor
    · rintro ⟨r, t, hp, hrt, hw⟩
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw
      · exact absurd hrt (not_lt.mpr huv.le)
    · exact fun hw => ⟨u, v, rfl, huv, hw⟩
  refine ⟨c, fun S ⟨b, hb⟩ => ?_⟩
  have hmono : ∀ u ∈ S, ∀ v ∈ S, u < v → c s(u, v) = b := by
    intro u hu v hv huv
    have : c s(u, v) ∈ c '' pairs S := ⟨_, ⟨u, hu, v, hv, huv.ne, rfl⟩, rfl⟩
    rw [hb] at this
    exact this
  have wf : WellFounded (WellOrderingRel : ℝ → ℝ → Prop) := IsWellFounded.wf
  cases b
  · have hneg : ({x | -x ∈ S} : Set ℝ).Countable := by
      apply key
      intro T hT hne
      have hneT : ({x | -x ∈ T} : Set ℝ).Nonempty := by
        obtain ⟨t, ht⟩ := hne
        exact ⟨-t, by simpa using ht⟩
      have hmT : -(wf.min _ hneT) ∈ T := wf.min_mem _ hneT
      refine ⟨-(wf.min _ hneT), hmT, fun t ht => ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      have hmS : wf.min _ hneT ∈ S := by simpa using hT hmT
      have h1 : wf.min _ hneT < -t := by linarith
      have h2 : ¬ WellOrderingRel (wf.min _ hneT) (-t) := by
        rw [← hc _ (-t) h1, hmono _ hmS (-t) (hT ht) h1]
        simp
      have h3 : ¬ WellOrderingRel (-t) (wf.min _ hneT) := fun h =>
        wf.not_lt_min {x | -x ∈ T} (x := -t) (by simpa using ht) h
      rcases trichotomous_of WellOrderingRel (wf.min _ hneT) (-t) with h | h | h
      · exact h2 h
      · linarith
      · exact h3 h
    refine Set.Countable.mono (fun x hx => ?_) (hneg.image (fun x => -x))
    exact ⟨-x, by simpa using hx, by simp⟩
  · apply key
    intro T hT hne
    refine ⟨wf.min T hne, wf.min_mem T hne, fun t ht => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact wf.not_lt_min T ht
      ((hc t _ hlt).mp (hmono t (hT ht) _ (hT (wf.min_mem T hne)) hlt))

theorem part2 (X : Type) (hX : Cardinal.mk X = Cardinal.continuum) :
    ∃ c : Sym2 X → Bool, ∀ S : Set X, IsMonochromatic c S → S.Countable := by
  obtain ⟨c, hc⟩ := part2R
  rw [← Cardinal.mk_real] at hX
  obtain ⟨e⟩ := Cardinal.eq.mp hX
  refine ⟨fun p => c (p.map e), fun S ⟨b, hb⟩ => ?_⟩
  have himg : (e '' S).Countable := by
    refine hc _ ⟨b, ?_⟩
    ext z
    rw [← hb]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨a2, ha2, rfl⟩, hne, rfl⟩, rfl⟩
      exact ⟨s(a, a2), ⟨a, ha, a2, ha2, fun h => hne (by rw [h]), rfl⟩, by simp⟩
    · rintro ⟨_, ⟨a, ha, a2, ha2, hne, rfl⟩, rfl⟩
      exact ⟨s(e a, e a2), ⟨e a, ⟨a, ha, rfl⟩, e a2, ⟨a2, ha2, rfl⟩, e.injective.ne hne, rfl⟩,
        by simp⟩
  exact Set.countable_of_injective_of_countable_image e.injective.injOn himg

theorem part3 (X : Type) (hX : Cardinal.mk X = 2 ^ Cardinal.continuum) :
    ∃ c : Sym2 X → ℝ, (∀ p, c p ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ S : Set X, S.ncard = 3 → ¬ IsMonochromatic c S := by
  classical
  have hI : Cardinal.mk (Set (Set.Icc (0 : ℝ) 1)) = 2 ^ Cardinal.continuum := by
    rw [Cardinal.mk_set, Cardinal.mk_Icc_real zero_lt_one]
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans hI.symm)
  let f : X → X → ℝ := fun x y =>
    if h : (symmDiff (e x) (e y)).Nonempty then (h.some : ℝ) else 0
  have fs : ∀ x y, f x y = f y x := by
    intro x y
    simp only [f, symmDiff_comm (e x) (e y)]
  have fmem : ∀ x y, f x y ∈ Set.Icc (0 : ℝ) 1 := by
    intro x y
    simp only [f]
    split_ifs with h
    · exact h.some.2
    · simp
  have fne : ∀ x y, x ≠ y → ∃ i : Set.Icc (0 : ℝ) 1, f x y = i ∧ (i ∈ e x ↔ ¬ i ∈ e y) := by
    intro x y hxy
    have h : (symmDiff (e x) (e y)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h0
      exact hxy (e.injective (symmDiff_eq_bot.mp h0))
    refine ⟨h.some, by simp only [f, dif_pos h], ?_⟩
    have := h.some_mem
    rw [Set.mem_symmDiff] at this
    tauto
  refine ⟨Sym2.lift ⟨f, fs⟩, fun p => ?_, ?_⟩
  · induction p using Sym2.ind with
    | _ x y => exact fmem x y
  · rintro S hS ⟨b, hb⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.ncard_eq_three.mp hS
    have col : ∀ u ∈ ({x, y, z} : Set X), ∀ v ∈ ({x, y, z} : Set X), u ≠ v → f u v = b := by
      intro u hu v hv huv
      have : Sym2.lift ⟨f, fs⟩ s(u, v) ∈ Sym2.lift ⟨f, fs⟩ '' pairs {x, y, z} :=
        ⟨_, ⟨u, hu, v, hv, huv, rfl⟩, rfl⟩
      rw [hb] at this
      exact this
    obtain ⟨i, hi, h1⟩ := fne x y hxy
    obtain ⟨j, hj, h2⟩ := fne x z hxz
    obtain ⟨k, hk, h3⟩ := fne y z hyz
    have e1 := col x (by simp) y (by simp) hxy
    have e2 := col x (by simp) z (by simp) hxz
    have e3 := col y (by simp) z (by simp) hyz
    have hij : i = j := Subtype.ext (by rw [← hi, ← hj, e1, e2])
    have hik : i = k := Subtype.ext (by rw [← hi, ← hk, e1, e3])
    subst hij
    subst hik
    tauto

end OMA.Proof_arxiv_2308_07668

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_07668.main :=
  ⟨fun _ c hc => OMA.Proof_arxiv_2308_07668.part1 c hc, OMA.Proof_arxiv_2308_07668.part2,
    OMA.Proof_arxiv_2308_07668.part3⟩
