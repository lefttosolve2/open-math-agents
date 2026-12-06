import OMAStatements.S_mo_480978
import Mathlib

/-!
# Proof of mo-480978: Higher or lower (#2) Bayes-optimal public replay strategy

Shows by induction on the history `h` that `{d | play d h.length = h} = candidates h`,
then reduces `survival h i x b ≤ survival h i x (strategy h i x)` to monotonicity of
`ENNReal` division by the denominator `mass i x (candidates h)` and the defining
comparison in `vote`.
-/

namespace OMA.P_mo_480978

open OMA.S_mo_480978 MeasureTheory Set

private lemma play_eq_iff_mem_candidates {n : ℕ} (d : Deal n) (h : Hist n) :
    play d h.length = h ↔ d ∈ candidates h := by
  induction h with
  | nil => simp [play, candidates]
  | cons r h' ih =>
    simp only [List.length_cons, play, candidates, Set.mem_setOf_eq, List.cons.injEq]
    constructor
    · rintro ⟨hrec, hplay⟩
      have hdc : d ∈ candidates h' := ih.mp hplay
      refine ⟨hdc, ?_⟩
      simpa [hplay, strategy] using hrec
    · rintro ⟨hdc, hrec⟩
      have hplay : play d h'.length = h' := ih.mpr hdc
      refine ⟨?_, hplay⟩
      simpa [hplay, strategy] using hrec

theorem main_proof : ∀ (n : ℕ), 2 ≤ n → ∀ (h : Hist n) (i : P n) (x : ℝ),
    i ∈ live h → 2 ≤ (live h).card → x ∈ Icc 0 1 → ∀ b : Bool,
    survival h i x b ≤ survival h i x (strategy h i x) := by
  intro n _ h i x _ _ _ b
  dsimp [survival]
  have hset : ∀ c : Bool,
      {d | play d h.length = h ∧ win h d i c} = candidates h ∩ {d | win h d i c} := by
    intro c
    ext d
    simp [play_eq_iff_mem_candidates]
  rw [hset b, hset (strategy h i x)]
  gcongr
  by_cases hcmp : mass i x (candidates h ∩ {d | win h d i false}) ≤
      mass i x (candidates h ∩ {d | win h d i true})
  · have hstrat : strategy h i x = true := by
      simp [strategy, vote, hcmp]
    rw [hstrat]
    cases b
    · exact hcmp
    · exact le_rfl
  · have hstrat : strategy h i x = false := by
      simp [strategy, vote, hcmp]
    rw [hstrat]
    cases b
    · exact le_rfl
    · exact le_of_not_ge hcmp

end OMA.P_mo_480978

theorem OMA.solution : type_of% @OMA.S_mo_480978.main := OMA.P_mo_480978.main_proof
