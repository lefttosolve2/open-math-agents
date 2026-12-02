import OMAStatements.S_arxiv_2008_09460
import Mathlib

/-!
Item (1): an injection `κ` with `ζ i ≤ ζ' (κ i)` maps the particles above `x` injectively to
particles above `x`. Conversely, Hall's theorem gives `κ`: for a set `s` of labels with minimum
value `m`, its neighbours are the labels `j` with `m ≤ ζ' j`, and the count of `m ≤ ζ i` is bounded
by the count at the level `x` = the largest value below `m` (or by `N ≤ N'` when `m = ⊥`).
Items (2) and (4)(a) split the count over `Fin (N + 1)` into the first `N` labels and the last one.
-/

open OMA.S_arxiv_2008_09460

private lemma ge_count {N N' : ℕ} (ζ : Fin N → WithBot ℝ) (ζ' : Fin N' → WithBot ℝ)
    (hN : N ≤ N') (h : MassTransportLE ζ ζ') (m : WithBot ℝ) :
    (Finset.univ.filter (fun i : Fin N => m ≤ ζ i)).card ≤
      (Finset.univ.filter (fun j : Fin N' => m ≤ ζ' j)).card := by
  classical
  induction m using WithBot.recBotCoe with
  | bot => simpa using hN
  | coe r =>
    set V : Finset (WithBot ℝ) :=
      (Finset.univ.image ζ ∪ Finset.univ.image ζ').filter (· < (r : WithBot ℝ)) with hV
    set x := V.sup id with hx
    have hxm : x < (r : WithBot ℝ) := by
      rcases V.eq_empty_or_nonempty with he | hne
      · rw [hx, he, Finset.sup_empty]; exact WithBot.bot_lt_coe r
      · obtain ⟨v, hv, hve⟩ := Finset.exists_mem_eq_sup V hne id
        rw [hx, hve]; exact (Finset.mem_filter.1 hv).2
    have key : ∀ v ∈ Finset.univ.image ζ ∪ Finset.univ.image ζ', (x < v ↔ (r : WithBot ℝ) ≤ v) := by
      intro v hv
      constructor
      · intro hlt
        by_contra hc
        push Not at hc
        have : v ∈ V := Finset.mem_filter.2 ⟨hv, hc⟩
        have := Finset.le_sup (f := id) this
        exact absurd hlt (not_lt.2 this)
      · intro hle; exact lt_of_lt_of_le hxm hle
    have e1 : (Finset.univ.filter (fun i : Fin N => (r : WithBot ℝ) ≤ ζ i)) =
        Finset.univ.filter (fun i : Fin N => x < ζ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (key (ζ i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).symm
    have e2 : (Finset.univ.filter (fun j : Fin N' => (r : WithBot ℝ) ≤ ζ' j)) =
        Finset.univ.filter (fun j : Fin N' => x < ζ' j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (key (ζ' j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).symm
    rw [e1, e2]
    exact h x

private lemma item1 (N N' : ℕ) (ζ : Fin N → WithBot ℝ) (ζ' : Fin N' → WithBot ℝ) :
    (N ≤ N' ∧ MassTransportLE ζ ζ') ↔
      (N ≤ N' ∧ ∃ κ : Fin N → Fin N', Function.Injective κ ∧ ∀ i, ζ i ≤ ζ' (κ i)) := by
  classical
  constructor
  · rintro ⟨hN, h⟩
    refine ⟨hN, ?_⟩
    obtain ⟨κ, hκ, hκt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i : Fin N => Finset.univ.filter (fun j : Fin N' => ζ i ≤ ζ' j))).1 (by
        intro s
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simp
        obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image s ζ hne
        calc s.card ≤ (Finset.univ.filter (fun i : Fin N => ζ i0 ≤ ζ i)).card := by
              apply Finset.card_le_card
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hmin i hi
          _ ≤ (Finset.univ.filter (fun j : Fin N' => ζ i0 ≤ ζ' j)).card := ge_count ζ ζ' hN h _
          _ ≤ (s.biUnion fun i => Finset.univ.filter (fun j : Fin N' => ζ i ≤ ζ' j)).card := by
              apply Finset.card_le_card
              intro j hj
              exact Finset.mem_biUnion.2 ⟨i0, hi0, hj⟩)
    exact ⟨κ, hκ, fun i => by simpa using hκt i⟩
  · rintro ⟨hN, κ, hκ, hle⟩
    refine ⟨hN, fun x => ?_⟩
    apply Finset.card_le_card_of_injOn κ
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
      exact lt_of_lt_of_le hi (hle i)
    · exact hκ.injOn

private lemma append_castSucc {N : ℕ} (x : WithBot ℝ) (ζ : Fin N → WithBot ℝ) (i : Fin N) :
    append x ζ i.castSucc = ζ i := by
  simp [append, i.isLt]

private lemma append_last {N : ℕ} (x : WithBot ℝ) (ζ : Fin N → WithBot ℝ) :
    append x ζ (Fin.last N) = x := by
  simp [append]

private lemma count_append {N : ℕ} (x y : WithBot ℝ) (ζ : Fin N → WithBot ℝ) :
    (Finset.univ.filter (fun j : Fin (N + 1) => y < append x ζ j)).card =
      (Finset.univ.filter (fun i : Fin N => y < ζ i)).card + (if y < x then 1 else 0) := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [append_castSucc, append_last]

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_09460.main := by
  refine ⟨item1, fun N ζ x y => ?_, fun N N' ζ ζ' x x' h hx y => ?_⟩
  · rw [count_append]; exact Nat.le_add_right _ _
  · rw [count_append, count_append]
    gcongr
    · exact h y
    · split_ifs with h1 h2 <;> first | omega | exact absurd (lt_of_lt_of_le h1 hx) h2
