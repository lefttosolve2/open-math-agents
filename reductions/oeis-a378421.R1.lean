import OMAStatements.S_oeis_a378421

/-!
The second first-occurrence table follows completely from the primary data.
At positive multiples of ten the fallback contributes the three values 1, 6, 5
at 10, 20, 50, respectively. Taking the earliest index in the union introduces
1 at 10, replaces the index 52 for 6 by 20, and retains 5 at 5.
-/
namespace OMA.R_oeis_a378421_R1
open OMA.S_oeis_a378421

private def fallback : List (ℕ × ℤ) := [(10,1),(20,6),(50,5)]
private def table (xs : List (ℕ × ℤ)) := xs.filter fun p =>
  xs.all fun q => decide (q.2 = p.2 → p.1 ≤ q.1)

private theorem from_events {f : ℕ → ℤ} {xs : List (ℕ × ℤ)}
    (sound : ∀ n x, (n,x) ∈ xs → 2 ≤ n ∧ 0 < x ∧ f n = x)
    (cover : ∀ n x, 2 ≤ n → 0 < x → f n = x → ∃ m ≤ n, (m,x) ∈ xs)
    (n : ℕ) (x : ℤ) :
    FirstAt f n x ↔ (n,x) ∈ table xs := by
  simp only [table, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn,hx,he,first⟩
    obtain ⟨m,hm,hmx⟩ := cover n x hn hx he
    have hm' := sound _ _ hmx
    have hmn : m = n := by
      by_contra h
      exact first m hm'.1 (by omega) hm'.2.2
    subst m
    refine ⟨hmx, ?_⟩
    rintro ⟨j,y⟩ hj rfl
    have hh := sound _ _ hj
    by_contra h
    exact first _ hh.1 (by omega) hh.2.2
  · rintro ⟨mem,first⟩
    obtain ⟨hn,hx,he⟩ := sound _ _ mem
    refine ⟨hn,hx,he,?_⟩
    intro j hj hjn equal
    obtain ⟨m,hm,hmx⟩ := cover j x hj hx equal
    have low : n ≤ m := first (m,x) hmx rfl
    omega

private theorem f10 : a377124 (10 * 10) = 1 := by
  unfold a377124
  norm_num
  iterate 3 (rw [lastNonzero]; norm_num)

private theorem f20 : a377124 (20 * 10) = 6 := by
  unfold a377124
  norm_num
  iterate 3 (rw [lastNonzero]; norm_num)

private theorem f30 : a377124 (30 * 10) = 1 := by
  unfold a377124
  norm_num
  iterate 3 (rw [lastNonzero]; norm_num)

private theorem f40 : a377124 (40 * 10) = 6 := by
  unfold a377124
  norm_num
  iterate 3 (rw [lastNonzero]; norm_num)

private theorem f50 : a377124 (50 * 10) = 5 := by
  unfold a377124
  norm_num
  iterate 3 (rw [lastNonzero]; norm_num)

private theorem fallback_cover (n : ℕ) (hn : 2 ≤ n) (hm : n % 10 = 0) :
    ∃ k ≤ n, (k, a377124 (n*10)) ∈ fallback := by
  by_cases h : n < 50
  · have cases : n = 10 ∨ n = 20 ∨ n = 30 ∨ n = 40 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact ⟨10, by decide, by rw [f10]; decide⟩
    · exact ⟨20, by decide, by rw [f20]; decide⟩
    · exact ⟨10, by decide, by rw [f30]; decide⟩
    · exact ⟨20, by decide, by rw [f40]; decide⟩
  · by_cases five : lastNonzero (n*10) = 5
    · exact ⟨50, by omega, by simp only [a377124,five,if_true]; decide⟩
    by_cases even : lastNonzero (n*10) % 2 = 0
    · exact ⟨20, by omega, by simp only [a377124,five,even,if_false,if_true]; decide⟩
    · exact ⟨10, by omega, by simp only [a377124,five,even,if_false]; decide⟩

private theorem primary_valid : ∀ p ∈ primaryFirst, 2 ≤ p.1 ∧ 0 < p.2 ∧ p.1 % 10 ≠ 0 := by decide
private theorem fallback_valid : ∀ p ∈ fallback, 2 ≤ p.1 ∧ 0 < p.2 ∧ combined p.1 = p.2 := by
  intro p hp
  simp only [fallback, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨by decide, by decide, (if_pos (by decide) : combined 10 = a377124 (10*10)) |>.trans f10⟩
  · exact ⟨by decide, by decide, (if_pos (by decide) : combined 20 = a377124 (20*10)) |>.trans f20⟩
  · exact ⟨by decide, by decide, (if_pos (by decide) : combined 50 = a377124 (50*10)) |>.trans f50⟩

/-- Each listed primary value is attained at its proposed index. -/
def H1 : Prop := ∀ n x, (n,x) ∈ primaryFirst → a376446 n = x

/-- Every positive primary value has a listed occurrence at or before the given index. -/
def H2 : Prop := ∀ n x, 2 ≤ n → 0 < x → a376446 n = x → ∃ m ≤ n, (m,x) ∈ primaryFirst

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a378421.main := by
  intro realized complete
  have ps : ∀ n x, (n,x) ∈ primaryFirst → 2 ≤ n ∧ 0 < x ∧ a376446 n = x := by
    intro n x h
    exact ⟨(primary_valid _ h).1,(primary_valid _ h).2.1,realized _ _ h⟩
  constructor
  · intro n x
    rw [from_events ps complete, show table primaryFirst = primaryFirst by decide]
  · let xs := primaryFirst ++ fallback
    have sound : ∀ n x, (n,x) ∈ xs → 2 ≤ n ∧ 0 < x ∧ combined n = x := by
      intro n x mem
      rcases List.mem_append.mp mem with h|h
      · obtain ⟨hn,hx,he⟩ := ps _ _ h
        exact ⟨hn,hx,by simpa [combined,(primary_valid _ h).2.2] using he⟩
      · exact fallback_valid _ h
    have cover : ∀ n x, 2 ≤ n → 0 < x → combined n = x → ∃ m ≤ n, (m,x) ∈ xs := by
      intro n x hn hx he
      by_cases h : n % 10 = 0
      · rw [combined, if_pos h] at he
        subst x
        obtain ⟨m,h1,h2⟩ := fallback_cover n hn h
        exact ⟨m,h1,List.mem_append_right _ h2⟩
      · rw [combined, if_neg h] at he
        obtain ⟨m,h1,h2⟩ := complete n x hn hx he
        exact ⟨m,h1,List.mem_append_left _ h2⟩
    intro n x
    rw [from_events sound cover]
    have perm : (table xs).Perm combinedFirst := by decide
    exact perm.mem_iff

end OMA.R_oeis_a378421_R1
