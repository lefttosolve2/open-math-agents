import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H1_R1_H2_R1

/-!
Proof of `ComplexityTheory.NP_ne_coNP.R1.H1.R1.H2.R1.H1`.

1. **Exact `undelimit` reconstruction & length conservation**: proved by strong induction on
   `z.length` matching the defining recursion of `BitstringEncoding.undelimit`:
   - `z = false :: rest` gives `x = []`, `w = rest`, `delimit [] ++ rest = false :: rest`, and
     `z.length = 1 + rest.length`;
   - `z = true :: b :: input` maps `undelimit input = some (x', w)` to `(b :: x', w)`, giving
     `z = delimit (b :: x') ++ w` and `z.length = 2 * (x'.length + 1) + 1 + w.length`.
2. **Linear output-length ceiling**: immediate case split on `undelimit z`, using
   `x.length ≤ z.length` from the length conservation identity.
-/

namespace OMA.P_ComplexityTheory_NP_ne_coNP_R1_H1_R1_H2_R1_H1

open ComplexityTheory BitstringEncoding

private lemma undelimit_spec :
    ∀ (n : ℕ) (z x w : List Bool), z.length ≤ n → undelimit z = some (x, w) →
      z = delimit x ++ w ∧ z.length = 2 * x.length + 1 + w.length := by
  intro n
  induction n with
  | zero =>
    intro z x w hlen h
    cases z with
    | nil => simp [undelimit] at h
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro z x w hlen h
    rcases z with _ | ⟨b₁, rest₁⟩
    · simp [undelimit] at h
    · cases b₁ with
      | false =>
        simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [delimit]
        omega
      | true =>
        rcases rest₁ with _ | ⟨b₂, input⟩
        · simp [undelimit] at h
        · simp only [undelimit, Option.map_eq_some_iff] at h
          obtain ⟨⟨x', w'⟩, hrec, hpair⟩ := h
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          have hsub : input.length ≤ n := by simp at hlen; omega
          obtain ⟨heq, hlen_in⟩ := ih input x' w' hsub hrec
          refine ⟨?_, ?_⟩
          · simp only [delimit, List.cons_append]
            rw [← heq]
          · simp only [List.length_cons] at hlen_in ⊢
            omega

private lemma undelimit_exact (z x w : List Bool) (h : undelimit z = some (x, w)) :
    z = delimit x ++ w ∧ z.length = 2 * x.length + 1 + w.length :=
  undelimit_spec z.length z x w le_rfl h

private lemma selector_length_le (Q : List Bool × List Bool → Bool) (a z : List Bool) :
    (match undelimit z with
      | none => a
      | some (x, w) => if Q (x, w) = true then x else a).length ≤ z.length + a.length := by
  cases h : undelimit z with
  | none =>
    simp only
    omega
  | some p =>
    rcases p with ⟨x, w⟩
    have hlen := (undelimit_exact z x w h).2
    simp only
    split_ifs <;> omega

end OMA.P_ComplexityTheory_NP_ne_coNP_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H1_R1_H2_R1.H1 :=
  ⟨OMA.P_ComplexityTheory_NP_ne_coNP_R1_H1_R1_H2_R1_H1.undelimit_exact,
   OMA.P_ComplexityTheory_NP_ne_coNP_R1_H1_R1_H2_R1_H1.selector_length_le⟩
