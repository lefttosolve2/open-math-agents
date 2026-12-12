import OMAStatements.S_oeis_a055182
import Mathlib

-- Reduction oeis-a055182.R1 of A055182: n-th distinct number to appear in A055174.; also the n-th to appear in A055192.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves everything except that every positive integer is written at some stage:
* each stage is a prefix of the next (`stage_prefix`), so the list of distinct terms of a stage,
  in order of first occurrence, is a prefix of that of every later stage (`eraseDups_prefix`, via
  core's `List.eraseDups_append`); these lists have no repetitions (`nodup_eraseDups`);
* every term is at least 1 (`pos_of_mem_stage`): the first term is 4 and every count is the
  count of a number already written;
* `a n` is the entry at position `n - 1` of the distinct terms of any stage that has at least `n`
  distinct terms (`a_eq`). Once every positive integer is written somewhere, one stage contains
  `1, …, n` for each `n`, so such stages exist, and then `a` maps `[1, ∞)` into itself, is
  injective there (no repetitions) and onto (every integer is written).
The occurrence claim is split at 46. `H1`: every `m` in `[1, 46]` is written at some stage;
numerically all of them are written by stage 24 (959 terms), while stage 23 still lacks 39.
`H2`: every `m > 46` is written at some stage, which is the open part (the conjecture recorded in
A055180). The value sets of the stages are not initial segments (stage 8 lacks 11, stage 400
lacks 2677 while its largest term is 3371), so the gaps must be shown to fill later.
-/

namespace OMA.R_oeis_a055182_R1

open OMA.S_oeis_a055182

/-- The finite range of the occurrence claim: every `m` in `[1, 46]` is written at some stage. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 46 → ∃ k : ℕ, m ∈ stage k

/-- The open tail of the occurrence claim: every `m > 46` is written at some stage. -/
def H2 : Prop := ∀ m : ℕ, 46 < m → ∃ k : ℕ, m ∈ stage k

theorem stage_succ (n : ℕ) : stage (n + 1) = stage n ++ nextSegment (stage n) := rfl

/-- Earlier stages are prefixes of later ones. -/
theorem stage_prefix {j k : ℕ} (h : j ≤ k) : stage j <+: stage k := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    exact List.prefix_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h' | h'
    · rw [stage_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · have hj : j = k + 1 := by omega
      subst hj
      exact List.prefix_refl _

theorem mem_stage_mono {m j k : ℕ} (h : j ≤ k) (hm : m ∈ stage j) : m ∈ stage k :=
  (stage_prefix h).subset hm

/-- The distinct terms of a prefix form a prefix of the distinct terms. -/
theorem eraseDups_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) : l₁.eraseDups <+: l₂.eraseDups := by
  obtain ⟨t, rfl⟩ := h
  rw [List.eraseDups_append]
  exact List.prefix_append _ _

/-- `eraseDups` has no repetitions. -/
theorem nodup_eraseDups : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → l.eraseDups.Nodup
  | 0, l, h => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    simp
  | n + 1, [], _ => by simp
  | n + 1, x :: l, h => by
    rw [List.eraseDups_cons]
    apply List.Nodup.cons
    · intro hx
      rw [List.mem_eraseDups, List.mem_filter] at hx
      simp at hx
    · apply nodup_eraseDups n
      have hf := List.length_filter_le (fun b => !b == x) l
      simp only [List.length_cons] at h
      omega

/-- Every term is at least 1. -/
theorem pos_of_mem_stage : ∀ (k : ℕ), ∀ x ∈ stage k, 1 ≤ x
  | 0, x, hx => by
    simp only [stage, List.mem_singleton] at hx
    omega
  | k + 1, x, hx => by
    rw [stage_succ, List.mem_append] at hx
    rcases hx with hx | hx
    · exact pos_of_mem_stage k x hx
    · unfold nextSegment at hx
      rw [List.mem_flatMap] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      rw [List.mem_eraseDups] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with rfl | rfl
      · exact pos_of_mem_stage k _ hy
      · have hc := List.count_pos_iff.mpr hy
        omega

/-- `a n` is read off any stage with at least `n` distinct terms. -/
theorem a_eq {n k : ℕ} (hk : n - 1 < (stage k).eraseDups.length) :
    a n = (stage k).eraseDups[n - 1] := by
  have hne : ({j : ℕ | n - 1 < (stage j).eraseDups.length} : Set ℕ).Nonempty := ⟨k, hk⟩
  have hKmem : n - 1 < (stage (sInf {j : ℕ | n - 1 < (stage j).eraseDups.length})).eraseDups.length :=
    Nat.sInf_mem hne
  have hKle : sInf {j : ℕ | n - 1 < (stage j).eraseDups.length} ≤ k := Nat.sInf_le hk
  have hpre := eraseDups_prefix (stage_prefix hKle)
  unfold a
  rw [List.getD_eq_getElem _ _ hKmem]
  exact hpre.getElem hKmem

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055182.main := by
  intro h1 h2
  have occ : ∀ m, 1 ≤ m → ∃ k, m ∈ stage k := by
    intro m hm
    rcases Nat.lt_or_ge 46 m with h | h
    · exact h2 m h
    · exact h1 m hm h
  -- one stage contains `1, …, n`
  have common : ∀ n : ℕ, ∃ K, ∀ m, 1 ≤ m → m ≤ n → m ∈ stage K := by
    intro n
    induction n with
    | zero => exact ⟨0, fun m hm1 hm2 => by omega⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨k, hk⟩ := occ (n + 1) (by omega)
      refine ⟨max K k, fun m hm1 hm2 => ?_⟩
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact mem_stage_mono (le_max_left _ _) (hK m hm1 (by omega))
      · have hm : m = n + 1 := by omega
        subst hm
        exact mem_stage_mono (le_max_right _ _) hk
  -- so some stage has at least `n` distinct terms
  have long : ∀ n : ℕ, ∃ K, n ≤ (stage K).eraseDups.length := by
    intro n
    obtain ⟨K, hK⟩ := common n
    refine ⟨K, ?_⟩
    have hsub : Finset.Icc 1 n ⊆ (stage K).eraseDups.toFinset := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [List.mem_toFinset, List.mem_eraseDups]
      exact hK m hm.1 hm.2
    have hc := Finset.card_le_card hsub
    have hl := List.toFinset_card_le (l := (stage K).eraseDups)
    simp only [Nat.card_Icc] at hc
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [Set.mem_Ici] at hn
    obtain ⟨K, hK⟩ := long n
    have hlt : n - 1 < (stage K).eraseDups.length := by omega
    rw [Set.mem_Ici, a_eq hlt]
    exact pos_of_mem_stage K _ (List.mem_eraseDups.mp (List.getElem_mem hlt))
  · intro n₁ hn₁ n₂ hn₂ he
    rw [Set.mem_Ici] at hn₁ hn₂
    obtain ⟨K, hK⟩ := long (n₁ + n₂)
    have hl1 : n₁ - 1 < (stage K).eraseDups.length := by omega
    have hl2 : n₂ - 1 < (stage K).eraseDups.length := by omega
    have he' : a n₁ = a n₂ := he
    rw [a_eq hl1, a_eq hl2] at he'
    have hij := ((nodup_eraseDups _ _ le_rfl).getElem_inj_iff).mp he'
    omega
  · intro m hm
    rw [Set.mem_Ici] at hm
    obtain ⟨k, hk⟩ := occ m hm
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem (List.mem_eraseDups.mpr hk)
    refine ⟨i + 1, Set.mem_Ici.mpr (by omega), ?_⟩
    have hl : i + 1 - 1 < (stage k).eraseDups.length := by omega
    rw [a_eq hl]
    simpa using hie

end OMA.R_oeis_a055182_R1
