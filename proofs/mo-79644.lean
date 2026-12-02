import OMAStatements.S_mo_79644
import Mathlib

open OMA.S_mo_79644

theorem OMA.solution : type_of% @OMA.S_mo_79644.main := by
  intro G
  constructor
  · rintro ⟨r, ⟨hirr, htr, htot⟩, hinv⟩ n
    refine ⟨fun a b => r a.val b.val, ⟨fun x => hirr _, fun x y z => htr _ _ _,
      fun x y hxy => htot _ _ (fun h => hxy (Fin.ext h))⟩, ?_⟩
    intro g a b c d hac hbd
    show r a.val b.val ↔ r c.val d.val
    rw [← hac, ← hbd]
    exact hinv g _ _
  · intro hW
    choose rn hrn using hW
    obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite :=
      ⟨Filter.hyperfilter ℕ, Filter.hyperfilter_le_cofinite⟩
    have hlarge : ∀ N : ℕ, ∀ᶠ n in (U : Filter ℕ), N < n := by
      intro N
      have h1 : ∀ᶠ n in Filter.cofinite, N < n := by
        rw [Filter.eventually_cofinite]
        exact (Set.finite_le_nat N).subset (fun n hn => not_lt.1 hn)
      exact h1.filter_mono hU
    refine ⟨fun x y => ∀ᶠ n in (U : Filter ℕ),
      ∃ (hx : x < n) (hy : y < n), rn n ⟨x, hx⟩ ⟨y, hy⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      have h1 : ∀ᶠ n in (U : Filter ℕ), False := by
        filter_upwards [hx] with n hn
        obtain ⟨h1, h2, h3⟩ := hn
        exact (hrn n).1.1 _ h3
      obtain ⟨n, hn⟩ := h1.exists
      exact hn
    · intro x y z hxy hyz
      filter_upwards [hxy, hyz] with n h1 h2
      obtain ⟨hx, hy, h3⟩ := h1
      obtain ⟨hy', hz, h4⟩ := h2
      exact ⟨hx, hz, (hrn n).1.2.1 _ _ _ h3 h4⟩
    · intro x y hxy
      show (∀ᶠ n in (U : Filter ℕ), ∃ (hx : x < n) (hy : y < n), rn n ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (∀ᶠ n in (U : Filter ℕ), ∃ (hy : y < n) (hx : x < n), rn n ⟨y, hy⟩ ⟨x, hx⟩)
      rw [← Ultrafilter.eventually_or]
      filter_upwards [hlarge (max x y)] with n hn
      have hx : x < n := lt_of_le_of_lt (le_max_left _ _) hn
      have hy : y < n := lt_of_le_of_lt (le_max_right _ _) hn
      rcases (hrn n).1.2.2 ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hxy (congrArg Fin.val h)) with h | h
      · exact Or.inl ⟨hx, hy, h⟩
      · exact Or.inr ⟨hy, hx, h⟩
    · intro g x y
      show (∀ᶠ n in (U : Filter ℕ), ∃ (hx : x < n) (hy : y < n), rn n ⟨x, hx⟩ ⟨y, hy⟩) ↔
        (∀ᶠ n in (U : Filter ℕ), ∃ (hx : g.val x < n) (hy : g.val y < n),
          rn n ⟨g.val x, hx⟩ ⟨g.val y, hy⟩)
      apply Filter.eventually_congr
      filter_upwards [hlarge (max (max x y) (max (g.val x) (g.val y)))] with n hn
      have hx : x < n :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hy : y < n :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hgx : g.val x < n :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hgy : g.val y < n :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hw := (hrn n).2 g ⟨x, hx⟩ ⟨y, hy⟩ ⟨g.val x, hgx⟩ ⟨g.val y, hgy⟩ rfl rfl
      constructor
      · rintro ⟨_, _, h⟩
        exact ⟨hgx, hgy, hw.1 h⟩
      · rintro ⟨_, _, h⟩
        exact ⟨hx, hy, hw.2 h⟩
