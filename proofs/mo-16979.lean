import OMAStatements.S_mo_16979

namespace OMA.S_mo_16979

private def smallSets (X : Type) [Fintype X] [DecidableEq X] : Finset (Finset X) :=
  Finset.univ.powerset.filter fun s => s.card ≤ 1

private theorem mem_smallSets {X : Type} [Fintype X] [DecidableEq X]
    (s : Finset X) : s ∈ smallSets X ↔ s.card ≤ 1 := by
  simp [smallSets]

private theorem smallSets_downwardClosed (X : Type) [Fintype X] [DecidableEq X] :
    DownwardClosed (smallSets X) := by
  intro s t hst ht
  exact (mem_smallSets s).mpr
    ((Finset.card_le_card hst).trans ((mem_smallSets t).mp ht))

private theorem two_columns_half_coverage : HalfCoverage (smallSets (Fin 2)) := by
  intro s
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hc : s.card ≤ 2 := by
      simpa using Finset.card_le_card (Finset.subset_univ s)
    refine ⟨{i}, (mem_smallSets _).mpr (by simp), ?_⟩
    rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hi)]
    simpa using hc
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨∅, (mem_smallSets _).mpr (by simp), by simp⟩

private theorem three_rows_two_columns :
    ¬ LaxColorable (smallSets (Fin 3)) (smallSets (Fin 2)) := by
  rintro ⟨A, B, hcover, hrows, hcols⟩
  have cover (x : Fin 3) (y : Fin 2) : (x, y) ∈ A ∨ (x, y) ∈ B := by
    rw [← Finset.mem_union, hcover]
    exact Finset.mem_univ _
  have blue (x : Fin 3) : ∃ y : Fin 2, (x, y) ∈ B := by
    by_contra! h
    have hrow : (Finset.univ.filter fun y => (x, y) ∈ A) = Finset.univ := by
      ext y
      simp [(cover x y).resolve_right (h y)]
    have hc := (mem_smallSets _).mp (hrows x)
    rw [hrow] at hc
    have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    omega
  choose f hf using blue
  have hinj : Function.Injective f := by
    intro x x' h
    by_contra hne
    have hsmall := (mem_smallSets _).mp (hcols (f x))
    have hsub : {x, x'} ⊆ (Finset.univ.filter fun a => (a, f x) ∈ B) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp [hf]
      · simp [h, hf]
    have hle := Finset.card_le_card hsub
    simp [hne] at hle
    omega
  have hcards := Fintype.card_le_of_injective f hinj
  simp at hcards

private theorem color_from_two_covers (X Y : Type) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (TX : Finset (Finset X)) (TY : Finset (Finset Y))
    (hX : TwoCover TX) (hY : TwoCover TY) : LaxColorable TX TY := by
  obtain ⟨P₀, hP₀, P₁, hP₁, hP⟩ := hX
  obtain ⟨Q₀, hQ₀, Q₁, hQ₁, hQ⟩ := hY
  let A : Finset (X × Y) :=
    Finset.univ.filter fun p => p.2 ∈ if p.1 ∈ P₀ then Q₀ else Q₁
  let B : Finset (X × Y) :=
    Finset.univ.filter fun p => p.1 ∈ if p.2 ∈ Q₀ then P₁ else P₀
  refine ⟨A, B, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    have hp : x ∈ P₀ ∨ x ∈ P₁ := by
      rw [← Finset.mem_union, hP]
      exact Finset.mem_univ _
    have hq : y ∈ Q₀ ∨ y ∈ Q₁ := by
      rw [← Finset.mem_union, hQ]
      exact Finset.mem_univ _
    by_cases hx : x ∈ P₀
    · by_cases hy : y ∈ Q₀ <;> simp [A, B, hx, hy]
    · by_cases hy : y ∈ Q₀
      · simp [A, B, hx, hy, hp.resolve_left hx]
      · simp [A, B, hx, hy, hq.resolve_left hy]
  · intro x
    have hrow : (Finset.univ.filter fun y => (x, y) ∈ A) =
        (if x ∈ P₀ then Q₀ else Q₁) := by
      ext y
      simp [A]
    rw [hrow]
    split <;> assumption
  · intro y
    have hcol : (Finset.univ.filter fun x => (x, y) ∈ B) =
        (if y ∈ Q₀ then P₁ else P₀) := by
      ext x
      simp [B]
    rw [hcol]
    split <;> assumption

end OMA.S_mo_16979

open OMA.S_mo_16979 in
theorem OMA.solution : type_of% @OMA.S_mo_16979.main := by
  exact ⟨⟨smallSets (Fin 3), smallSets (Fin 2),
    smallSets_downwardClosed _, smallSets_downwardClosed _,
    Or.inr two_columns_half_coverage, three_rows_two_columns⟩, color_from_two_covers⟩
