import OMAStatements.S_mo_13701

/-!
Source: Anthony Peterson, Finding unknown integer-valued polynomials using
inequalities, MathOverflow question 13701,
https://mathoverflow.net/questions/13701 (unrefereed forum post).
The timed polynomial-comparison model is credited to the source. All generic
winning-set monotonicity, finite threshold normalization, search-correctness,
cardinality-budget arguments and Lean are authored here. No external target
Lean, merged proof or other agent mathematical note used. The proof concerns
the full registered finite-candidate search, not efficient median computation
for an implicitly represented exponential candidate set. It does not assume
that a median guess must be optimal.
-/

namespace OwnPolynomialGame
open OMA.S_mo_13701 Finset

lemma winning_mono {α : Type} [DecidableEq α] (value : α → ℕ → ℤ)
    {q n : ℕ} {s t : Finset α} (hst : t ⊆ s) (h : CanWin value q s n) :
    CanWin value q t n := by
  induction n generalizing q s t with
  | zero =>
    change s=∅ at h
    change t=∅
    exact Finset.subset_empty.mp (h ▸ hst)
  | succ n ih =>
    change s=∅ ∨ ∃ g : ℤ,CanWin value (q+1) (s.filter fun p => value p q<g) n ∧
      CanWin value (q+1) (s.filter fun p => g<value p q) n at h
    change t=∅ ∨ ∃ g : ℤ,CanWin value (q+1) (t.filter fun p => value p q<g) n ∧
      CanWin value (q+1) (t.filter fun p => g<value p q) n
    rcases h with he | ⟨g,hL,hR⟩
    · exact Or.inl (Finset.subset_empty.mp (he ▸ hst))
    · exact Or.inr ⟨g,ih (filter_subset_filter _ hst) hL,ih (filter_subset_filter _ hst) hR⟩

lemma normalize_guess (t : Finset ℤ) (ht : t.Nonempty) (g : ℤ) :
    ∃ a ∈ t,(∀ b ∈ t,b<a → b<g) ∧ (∀ b ∈ t,a<b → g<b) := by
  let left := t.filter (fun b => b≤g)
  by_cases hl : left.Nonempty
  · let a := left.max' hl
    have ha : a ∈ left := max'_mem _ _
    have hag : a≤g := (mem_filter.mp ha).2
    refine ⟨a,(mem_filter.mp ha).1,?_,?_⟩
    · intro b hb hba
      exact hba.trans_le hag
    · intro b hb hab
      by_contra hh
      have hb' : b ∈ left := mem_filter.mpr ⟨hb,le_of_not_gt hh⟩
      exact (not_lt_of_ge (left.le_max' b hb')) hab
  · let a := t.min' ht
    refine ⟨a,min'_mem _ _,?_,?_⟩
    · intro b hb hba
      exact ((not_lt_of_ge (t.min'_le b hb)) hba).elim
    · intro b hb hab
      by_contra hh
      exact hl ⟨b,mem_filter.mpr ⟨hb,le_of_not_gt hh⟩⟩

lemma search_step {α : Type} [DecidableEq α] (value : α → ℕ → ℤ)
    (q n : ℕ) (s : Finset α) (hs : s ≠ ∅) :
    searchWin value q s (n+1)=true ↔
      ∃ g ∈ s.image (fun p => value p q),
        searchWin value (q+1) (s.filter fun p => value p q<g) n=true ∧
        searchWin value (q+1) (s.filter fun p => g<value p q) n=true := by
  simp only [searchWin,if_neg hs,List.any_eq_true,Bool.and_eq_true,Finset.mem_sort]

lemma search_correct {α : Type} [DecidableEq α] (value : α → ℕ → ℤ)
    (q n : ℕ) (s : Finset α) : searchWin value q s n=true ↔ CanWin value q s n := by
  induction n generalizing q s with
  | zero => simp [searchWin,CanWin]
  | succ n ih =>
    by_cases hs : s=∅
    · simp [searchWin,CanWin,hs]
    rw [search_step value q n s hs]
    change (∃ g ∈ s.image (fun p => value p q),
      searchWin value (q+1) (s.filter fun p => value p q<g) n=true ∧
      searchWin value (q+1) (s.filter fun p => g<value p q) n=true) ↔
      s=∅ ∨ ∃ g : ℤ,CanWin value (q+1) (s.filter fun p => value p q<g) n ∧
        CanWin value (q+1) (s.filter fun p => g<value p q) n
    constructor
    · rintro ⟨g,hg,hL,hR⟩
      exact Or.inr ⟨g,(ih _ _).mp hL,(ih _ _).mp hR⟩
    · rintro (he | ⟨g,hL,hR⟩)
      · exact (hs he).elim
      obtain ⟨a,ha,hla,hra⟩ := normalize_guess _ ((nonempty_iff_ne_empty.mpr hs).image _) g
      have hsubL : (s.filter fun p => value p q<a) ⊆ (s.filter fun p => value p q<g) := by
        intro p hp
        obtain ⟨hp,hpa⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp,hla _ (mem_image_of_mem _ hp) hpa⟩
      have hsubR : (s.filter fun p => a<value p q) ⊆ (s.filter fun p => g<value p q) := by
        intro p hp
        obtain ⟨hp,hpa⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp,hra _ (mem_image_of_mem _ hp) hpa⟩
      exact ⟨a,ha,(ih _ _).mpr (winning_mono value hsubL hL),
        (ih _ _).mpr (winning_mono value hsubR hR)⟩

lemma cardinality_budget {α : Type} [DecidableEq α] (value : α → ℕ → ℤ)
    (q n : ℕ) (s : Finset α) (hcard : s.card≤n) : searchWin value q s n=true := by
  induction n generalizing q s with
  | zero =>
    have hs : s=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [searchWin,hs]
  | succ n ih =>
    by_cases hs : s=∅
    · simp [searchWin,hs]
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hs
    apply (search_step value q n s hs).mpr
    refine ⟨value p q,mem_image_of_mem _ hp,?_,?_⟩
    · apply ih
      have hlt : (s.filter fun x => value x q<value p q).card<s.card :=
        card_lt_card (filter_ssubset.mpr ⟨p,hp,lt_irrefl _⟩)
      omega
    · apply ih
      have hlt : (s.filter fun x => value p q<value x q).card<s.card :=
        card_lt_card (filter_ssubset.mpr ⟨p,hp,lt_irrefl _⟩)
      omega

lemma whole : ∀ (d q n : ℕ) (s : Finset (Fin (d+1) → ℤ)),
    let value := fun (p : Fin (d+1) → ℤ) (j : ℕ) => ∑ i : Fin (d+1),p i*(j : ℤ)^(i : ℕ)
    (searchWin value q s n=true ↔ CanWin value q s n) ∧ searchWin value q s s.card=true := by
  intro d q n s
  exact ⟨search_correct _ _ _ _,cardinality_budget _ _ _ _ le_rfl⟩
end OwnPolynomialGame

theorem OMA.solution : type_of% @OMA.S_mo_13701.main := OwnPolynomialGame.whole
