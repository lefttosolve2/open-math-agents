import OMAStatements.S_mo_16979

open OMA.S_mo_16979

private def mo16979_small (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card ≤ 1)

private lemma mo16979_mem_small {n : ℕ} {s : Finset (Fin n)} :
    s ∈ mo16979_small n ↔ s.card ≤ 1 := by
  simp [mo16979_small]

private lemma mo16979_small_down (n : ℕ) : DownwardClosed (mo16979_small n) := by
  intro s t hst ht
  exact mo16979_mem_small.mpr ((Finset.card_le_card hst).trans (mo16979_mem_small.mp ht))

private lemma mo16979_half_two : HalfCoverage (mo16979_small 2) := by
  intro s
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨∅, mo16979_mem_small.mpr (by simp), by simp⟩
  · refine ⟨{i}, mo16979_mem_small.mpr (by simp), ?_⟩
    rw [Finset.inter_singleton_of_mem hi]
    simpa using s.card_le_univ

-- The capacity obstruction is the finite specialization of Pietro Majer's
-- comment on https://mathoverflow.net/questions/16979
private lemma mo16979_not_coloring : ¬ LaxColorable (mo16979_small 3) (mo16979_small 2) := by
  rintro ⟨A, B, hcov, hrows, hcols⟩
  have hA : A.card ≤ (Finset.univ : Finset (Fin 3)).card := by
    refine Finset.card_le_card_of_injOn (t := Finset.univ) Prod.fst ?_ ?_
    · intro p _
      exact Finset.mem_univ _
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq he
      change x = x' at he
      subst x'
      have h := Finset.card_le_one.mp (mo16979_mem_small.mp (hrows x))
      have hy : y ∈ (Finset.univ.filter fun z : Fin 2 => (x, z) ∈ A) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      have hy' : y' ∈ (Finset.univ.filter fun z : Fin 2 => (x, z) ∈ A) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      exact Prod.ext rfl (h y hy y' hy')
  have hB : B.card ≤ (Finset.univ : Finset (Fin 2)).card := by
    refine Finset.card_le_card_of_injOn (t := Finset.univ) Prod.snd ?_ ?_
    · intro p _
      exact Finset.mem_univ _
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq he
      change y = y' at he
      subst y'
      have h := Finset.card_le_one.mp (mo16979_mem_small.mp (hcols y))
      have hx : x ∈ (Finset.univ.filter fun z : Fin 3 => (z, y) ∈ B) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      have hx' : x' ∈ (Finset.univ.filter fun z : Fin 3 => (z, y) ∈ B) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      exact Prod.ext (h x hx x' hx') rfl
  have hsum := Finset.card_union_le A B
  rw [hcov] at hsum
  simp at hA hB
  have h6 : (Finset.univ : Finset (Fin 3 × Fin 2)).card = 6 := by simp
  rw [h6] at hsum
  omega

private lemma mo16979_from_covers (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (TX : Finset (Finset X)) (TY : Finset (Finset Y)) :
    TwoCover TX → TwoCover TY → LaxColorable TX TY := by
  rintro ⟨U, hU, V, hV, hUV⟩ ⟨S, hS, T, hT, hST⟩
  let row (x : X) : Finset Y := if x ∈ U then S else T
  let col (y : Y) : Finset X := if y ∈ S then V else U
  let A := (Finset.univ : Finset (X × Y)).filter (fun p => p.2 ∈ row p.1)
  let B := (Finset.univ : Finset (X × Y)).filter (fun p => p.1 ∈ col p.2)
  have hXu (x : X) : x ∈ U ∨ x ∈ V := by
    apply Finset.mem_union.mp
    rw [hUV]
    exact Finset.mem_univ _
  have hYu (y : Y) : y ∈ S ∨ y ∈ T := by
    apply Finset.mem_union.mp
    rw [hST]
    exact Finset.mem_univ _
  refine ⟨A, B, ?_, ?_, ?_⟩
  · apply Finset.ext
    rintro ⟨x, y⟩
    refine ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_union.mpr ?_⟩
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ S
    · exact Or.inl (by simp [A, row, hx, hy])
    · exact Or.inr (by simp [B, col, hx, hy])
    · have hxV := (hXu x).resolve_left hx
      exact Or.inr (by simp [B, col, hy, hxV])
    · have hyT := (hYu y).resolve_left hy
      exact Or.inl (by simp [A, row, hx, hyT])
  · intro x
    have hrow : (Finset.univ.filter fun y : Y => (x, y) ∈ A) = row x := by
      apply Finset.ext
      intro y
      simp [A]
    rw [hrow]
    by_cases hx : x ∈ U
    · simpa [row, hx] using hS
    · simpa [row, hx] using hT
  · intro y
    have hcol : (Finset.univ.filter fun x : X => (x, y) ∈ B) = col y := by
      apply Finset.ext
      intro x
      simp [B]
    rw [hcol]
    by_cases hy : y ∈ S
    · simpa [col, hy] using hV
    · simpa [col, hy] using hU

theorem OMA.solution : type_of% @OMA.S_mo_16979.main := by
  exact ⟨⟨mo16979_small 3, mo16979_small 2, mo16979_small_down 3, mo16979_small_down 2, Or.inr mo16979_half_two, mo16979_not_coloring⟩,
    mo16979_from_covers⟩
