import OMAStatements.S_oeis_a256918

-- Reduction oeis-a256918.R1 of A256918: repetition of adjacent gcd values in A257218.
-- Credit: Sudharsan Rajendiran

namespace OMA.R_oeis_a256918_R1

open OMA.S_oeis_a256918
open Finset

private theorem admissible_congr {s t : ℕ → ℕ} {n y : ℕ} (hn : 2 ≤ n)
    (h : ∀ i : ℕ, 1 ≤ i → i < n → s i = t i) :
    Admissible s n y ↔ Admissible t n y := by
  have hcount (d : ℕ) : gcdCount s n d = gcdCount t n d := by
    unfold gcdCount
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [h (i - 1) (by omega) (by omega), h i (by omega) (by omega)]
  have hprevious := h (n - 1) (by omega) (by omega)
  unfold Admissible
  rw [hprevious, hcount]
  have hf : ∀ i ∈ Icc 1 (n - 1), s i = t i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact h i hi.1 (by omega)
  constructor <;> intro ha <;> refine ⟨ha.1, ?_, ha.2.2⟩
  · intro i hi
    rw [← hf i hi]
    exact ha.2.1 i hi
  · intro i hi
    rw [hf i hi]
    exact ha.2.1 i hi

private def sample (n : ℕ) : ℕ :=
  match n with
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 4
  | 6 => 8
  | 7 => 10
  | 8 => 5
  | 9 => 15
  | 10 => 9
  | _ => 0

set_option maxRecDepth 4096 in
private theorem sample_admissible : ∀ n : Fin 11, 2 ≤ n.val → Admissible sample n.val (sample n) := by
  simp only [Admissible, gcdCount]
  decide

private theorem sample_bound : ∀ n : Fin 11, sample n < 16 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem sample_minimal : ∀ n : Fin 11, ∀ y : Fin 16,
    2 ≤ n.val → y.val < sample n → ¬ Admissible sample n.val y.val := by
  simp only [Admissible, gcdCount]
  decide

private theorem initial_terms {s : ℕ → ℕ} (hs : IsA257218 s) (n : ℕ) (hn : 1 ≤ n)
    (hmax : n ≤ 10) : s n = sample n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h1 : n = 1
      · subst n
        exact hs.1
      have h2 : 2 ≤ n := by omega
      have hprev (i : ℕ) (hi : 1 ≤ i) (hin : i < n) : s i = sample i :=
        ih i hin hi (by omega)
      let j : Fin 11 := ⟨n, by omega⟩
      have hsample : IsLeast {y | Admissible s n y} (sample n) := by
        refine ⟨(admissible_congr h2 hprev).mpr (sample_admissible j h2), ?_⟩
        intro y hy
        by_contra! hlt
        have hy16 : y < 16 := hlt.trans (sample_bound j)
        exact sample_minimal j ⟨y, hy16⟩ h2 hlt ((admissible_congr h2 hprev).mp hy)
      exact (hs.2 n h2).unique hsample

private theorem term_admissible {s : ℕ → ℕ} (hs : IsA257218 s) {n : ℕ} (hn : 2 ≤ n) :
    Admissible s n (s n) := (hs.2 n hn).1

private theorem term_pos {s : ℕ → ℕ} (hs : IsA257218 s) {n : ℕ} (hn : 1 ≤ n) : 0 < s n := by
  by_cases h1 : n = 1
  · simp [h1, hs.1]
  · exact (term_admissible hs (by omega)).1

private theorem gcd_pos {s : ℕ → ℕ} (hs : IsA257218 s) {n : ℕ} (hn : 1 ≤ n) : 0 < g s n :=
  Nat.gcd_pos_of_pos_left _ (term_pos hs hn)

private theorem small_gcds {s : ℕ → ℕ} (hs : IsA257218 s) :
    g s 1 = 1 ∧ g s 2 = 1 ∧ g s 4 = 2 ∧ g s 6 = 2 ∧ g s 3 = 3 ∧ g s 9 = 3 := by
  norm_num [g, initial_terms hs 1 (by decide) (by decide), initial_terms hs 2 (by decide) (by decide),
    initial_terms hs 3 (by decide) (by decide), initial_terms hs 4 (by decide) (by decide),
    initial_terms hs 5 (by decide) (by decide), initial_terms hs 6 (by decide) (by decide),
    initial_terms hs 7 (by decide) (by decide), initial_terms hs 9 (by decide) (by decide),
    initial_terms hs 10 (by decide) (by decide), sample]

/-- Two earlier edges with equal gcd prevent that value on any later edge. -/
theorem gcd_saturated {s : ℕ → ℕ} (hs : IsA257218 s) {i j n : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjn : j < n) (heq : g s i = g s j) : g s n ≠ g s i := by
  intro hg
  have hcap := (term_admissible hs (n := n + 1) (by omega)).2.2
  rw [Nat.add_sub_cancel, ← g, hg] at hcap
  have hsub : ({i + 1, j + 1} : Finset ℕ) ⊆
      (Icc 2 n).filter (fun k => Nat.gcd (s (k - 1)) (s k) = g s i) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by simp [g]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by simpa [g] using heq.symm⟩
  have hcard := Finset.card_le_card hsub
  simp [gcdCount] at hcap
  rw [Finset.card_pair_eq_two_iff.mpr (by omega : i + 1 ≠ j + 1)] at hcard
  omega

private theorem one_saturated {s : ℕ → ℕ} (hs : IsA257218 s) {n : ℕ} (hn : 3 ≤ n) : g s n ≠ 1 := by
  have hsmall := small_gcds hs
  simpa [hsmall.1] using gcd_saturated hs (i := 1) (j := 2) (by decide) (by decide) (by omega)
    (hsmall.1.trans hsmall.2.1.symm)

/-- The value of an observed gcd has already occurred as a vertex by the end of its edge. -/
theorem gcd_value_visited {s : ℕ → ℕ} (hs : IsA257218 s) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧ s i = g s n := by
  by_cases hseen : ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ s i = g s n
  · obtain ⟨i, hi, hin, heq⟩ := hseen
    exact ⟨i, hi, by omega, heq⟩
  have hstep : 2 ≤ n + 1 := by omega
  have hd : g s n ∣ s n := Nat.gcd_dvd_left _ _
  have hgcd : Nat.gcd (s n) (g s n) = g s n := Nat.gcd_eq_right_iff_dvd.mpr hd
  have ha : Admissible s (n + 1) (g s n) := by
    refine ⟨gcd_pos hs hn, ?_, ?_⟩
    · intro i hi heq
      rw [Nat.add_sub_cancel, Finset.mem_Icc] at hi
      exact hseen ⟨i, hi.1, hi.2, heq⟩
    · rw [Nat.add_sub_cancel, hgcd]
      exact (term_admissible hs hstep).2.2
  have hle := (hs.2 (n + 1) hstep).2 ha
  have hge : g s n ≤ s (n + 1) := Nat.gcd_le_right _ (term_pos hs (by omega))
  exact ⟨n + 1, by omega, le_rfl, le_antisymm hle hge⟩

private theorem repeat_from_pair {s : ℕ → ℕ} {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i ≠ j) (hei : g s i = g s n) (hej : g s j = g s n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≠ n ∧ g s m = g s n := by
  by_cases h : i = n
  · exact ⟨j, hj, fun h' => hij (h.trans h'.symm), hej⟩
  · exact ⟨i, hi, h, hei⟩

/-- After gcd one is exhausted, both edges at a prime-valued vertex have that prime gcd. -/
theorem prime_vertex_gcds {s : ℕ → ℕ} (hs : IsA257218 s) {i : ℕ}
    (hi : 4 ≤ i) (hp : (s i).Prime) : g s (i - 1) = s i ∧ g s i = s i := by
  have hleft : g s (i - 1) ∣ s i := by
    rw [g, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    exact Nat.gcd_dvd_right _ _
  have hright : g s i ∣ s i := Nat.gcd_dvd_left _ _
  exact ⟨((hp.dvd_iff_eq (one_saturated hs (by omega))).mp hleft).symm,
    ((hp.dvd_iff_eq (one_saturated hs (by omega))).mp hright).symm⟩

/-- Every observed prime gcd, and the gcd 1, has a second occurrence. -/
theorem prime_or_one_repeats {s : ℕ → ℕ} (hs : IsA257218 s) {n : ℕ} (hn : 1 ≤ n)
    (h : g s n = 1 ∨ (g s n).Prime) : ∃ m : ℕ, 1 ≤ m ∧ m ≠ n ∧ g s m = g s n := by
  obtain ⟨h1, h2, h4, h6, h3, h9⟩ := small_gcds hs
  rcases h with hg | hp
  · exact repeat_from_pair (i := 1) (j := 2) (by decide) (by decide) (by decide)
      (h1.trans hg.symm) (h2.trans hg.symm)
  by_cases hp2 : g s n = 2
  · exact repeat_from_pair (i := 4) (j := 6) (by decide) (by decide) (by decide)
      (h4.trans hp2.symm) (h6.trans hp2.symm)
  by_cases hp3 : g s n = 3
  · exact repeat_from_pair (i := 3) (j := 9) (by decide) (by decide) (by decide)
      (h3.trans hp3.symm) (h9.trans hp3.symm)
  obtain ⟨i, hi, _, hval⟩ := gcd_value_visited hs hn
  have hi4 : 4 ≤ i := by
    by_contra! hsmall
    interval_cases i
    · exact hp.ne_one (hval.symm.trans hs.1)
    · exact hp2 (hval.symm.trans (initial_terms hs 2 (by decide) (by decide)))
    · exact hp3 (hval.symm.trans (initial_terms hs 3 (by decide) (by decide)))
  obtain ⟨hleft, hright⟩ := prime_vertex_gcds hs hi4 (hval.symm ▸ hp)
  exact repeat_from_pair (i := i - 1) (j := i) (by omega) (by omega) (by omega)
    (hleft.trans hval) (hright.trans hval)

/-- Repeat a composite gcd whose first edge meets its own vertex and whose other edge there
has strictly smaller gcd. -/
def H1 : Prop := ∀ s : ℕ → ℕ, IsA257218 s → ∀ n : ℕ, 2 ≤ n →
  1 < g s n → ¬ (g s n).Prime → (∀ j : ℕ, 1 ≤ j → j < n → g s j ≠ g s n) →
  ((s n = g s n ∧ g s (n - 1) < g s n) ∨
    (s (n + 1) = g s n ∧ g s (n + 1) < g s n)) →
  ∃ m : ℕ, n < m ∧ g s m = g s n

/-- Repeat a composite gcd whose own vertex was visited before its first edge, with
strictly smaller gcd on both edges at that earlier vertex. -/
def H2 : Prop := ∀ s : ℕ → ℕ, IsA257218 s → ∀ n : ℕ, 2 ≤ n →
  1 < g s n → ¬ (g s n).Prime → (∀ j : ℕ, 1 ≤ j → j < n → g s j ≠ g s n) →
  (∃ i : ℕ, 2 ≤ i ∧ i < n ∧ s i = g s n ∧ g s (i - 1) < g s n ∧ g s i < g s n) →
  ∃ m : ℕ, n < m ∧ g s m = g s n

/-- The repetition assertion is equivalent to two local configurations at composite vertices. -/
theorem repetition_iff : (∀ s : ℕ → ℕ, IsA257218 s → ∀ n, 1 ≤ n →
    ∃ m, 1 ≤ m ∧ m ≠ n ∧ g s m = g s n) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have hnext (s : ℕ → ℕ) (hs : IsA257218 s) (n : ℕ) (hn : 2 ≤ n)
        (hfirst : ∀ j : ℕ, 1 ≤ j → j < n → g s j ≠ g s n) :
        ∃ m : ℕ, n < m ∧ g s m = g s n := by
      obtain ⟨m, hm, hne, heq⟩ := h s hs n (by omega)
      refine ⟨m, ?_, heq⟩
      by_contra! hle
      exact hfirst m hm (by omega) heq
    exact ⟨fun s hs n hn _ _ hf _ => hnext s hs n hn hf,
      fun s hs n hn _ _ hf _ => hnext s hs n hn hf⟩
  · rintro ⟨h1, h2⟩ s hs n hn
    by_cases hsmall : g s n = 1 ∨ (g s n).Prime
    · exact prime_or_one_repeats hs hn hsmall
    push Not at hsmall
    obtain ⟨hg, hp⟩ := hsmall
    have hgt : 1 < g s n := by have := gcd_pos hs hn; omega
    have hn2 : 2 ≤ n := by
      by_contra! h
      have h' : n = 1 := by omega
      exact hg (h' ▸ (small_gcds hs).1)
    by_contra! hnone
    have hfirst (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : g s j ≠ g s n :=
      hnone j hj (by omega)
    obtain ⟨i, hi, hin, hval⟩ := gcd_value_visited hs hn
    have hi2 : 2 ≤ i := by
      by_contra! h
      have hi1 : i = 1 := by omega
      exact hg (hval.symm.trans (hi1 ▸ hs.1))
    have hleft (h : i - 1 ≠ n) : g s (i - 1) < g s n := by
      apply lt_of_le_of_ne _ (hnone (i - 1) (by omega) h)
      rw [← hval, g, Nat.sub_add_cancel (by omega : 1 ≤ i)]
      exact Nat.gcd_le_right _ (term_pos hs hi)
    have hright (h : i ≠ n) : g s i < g s n := by
      apply lt_of_le_of_ne _ (hnone i hi h)
      rw [← hval]
      exact Nat.gcd_le_left _ (term_pos hs hi)
    have hnext : ∃ m : ℕ, n < m ∧ g s m = g s n := by
      rcases lt_trichotomy i n with hlt | heq | hgt'
      · exact h2 s hs n hn2 hgt hp hfirst
          ⟨i, hi2, hlt, hval, hleft (by omega), hright hlt.ne⟩
      · exact h1 s hs n hn2 hgt hp hfirst
          (Or.inl ⟨heq ▸ hval, heq ▸ hleft (by omega)⟩)
      · have heq : i = n + 1 := by omega
        exact h1 s hs n hn2 hgt hp hfirst (Or.inr ⟨heq ▸ hval, heq ▸ hright (by omega)⟩)
    obtain ⟨m, hm, heq⟩ := hnext
    exact hnone m (by omega) (by omega) heq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256918.main :=
  fun h1 h2 => repetition_iff.mpr ⟨h1, h2⟩

end OMA.R_oeis_a256918_R1
