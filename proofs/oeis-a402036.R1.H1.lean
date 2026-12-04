import OMAReductions.R_oeis_a402036_R1

open OMA.S_oeis_a402036

private def chowlaB (n : ℕ) : ℕ :=
  ((List.range n).filter (fun d => decide (1 < d ∧ n % d = 0))).sum

private lemma chowlaB_eq (n : ℕ) : chowlaB n = chowla n := by
  unfold chowlaB chowla
  have hnodup : ((List.range n).filter (fun d => decide (1 < d ∧ n % d = 0))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hsum : ((List.range n).filter (fun d => decide (1 < d ∧ n % d = 0))).sum =
      ∑ d ∈ ((List.range n).filter (fun d => decide (1 < d ∧ n % d = 0))).toFinset, d := by
    simpa using (List.sum_toFinset id hnodup).symm
  rw [hsum]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_filter, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hdn, h1, hmod⟩
    exact ⟨⟨Nat.dvd_of_mod_eq_zero hmod, hdn⟩, h1⟩
  · rintro ⟨⟨hdvd, hdn⟩, h1⟩
    exact ⟨hdn, h1, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma iter_chowlaB_eq (k n : ℕ) : chowlaB^[k] n = chowla^[k] n := by
  have hf : chowlaB = chowla := funext chowlaB_eq
  rw [hf]

private def witnesses : List (ℕ × ℕ) := [
  (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (1, 1), (3, 1), (4, 1),
  (4, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (7, 1), (2, 1), (5, 1), (6, 1), (7, 1), (1, 1), (2, 1),
  (1, 1), (3, 1), (4, 1), (2, 1), (6, 1), (8, 1), (1, 1), (4, 1), (5, 1), (3, 1), (1, 1), (2, 1), (1, 1), (6, 1), (4, 1),
  (3, 1), (1, 1), (0, 2), (2, 1), (3, 1), (5, 1), (5, 1), (1, 1), (7, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (2, 1),
  (1, 1), (5, 1), (4, 1), (6, 1), (6, 1), (7, 1), (1, 1), (4, 1), (6, 1), (2, 1), (1, 1), (6, 1), (1, 1), (6, 1), (0, 2),
  (5, 1), (6, 1), (2, 1), (1, 1), (7, 1), (6, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (6, 1), (1, 1), (9, 1),
  (5, 1), (1, 2), (3, 1), (3, 1), (8, 1), (10, 1), (1, 1), (7, 1), (6, 1), (5, 1), (1, 1), (2, 1), (1, 1), (7, 1), (6, 1),
  (6, 1), (1, 1), (8, 1), (1, 1), (7, 1), (4, 1), (9, 1), (1, 1), (4, 1), (8, 1), (4, 1), (7, 1), (2, 1), (8, 1), (2, 1),
  (2, 1), (5, 1), (7, 1), (7, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (10, 1), (6, 1), (7, 1), (8, 1),
  (7, 1), (1, 1), (2, 1), (1, 1), (0, 2), (4, 1), (2, 1), (8, 1), (3, 1), (3, 1), (1, 2), (8, 1), (8, 1), (1, 1), (4, 1),
  (1, 1), (9, 1), (8, 1), (7, 1), (9, 1), (7, 1), (1, 1), (7, 1), (6, 1), (6, 1), (3, 1), (6, 1), (1, 1), (5, 1), (6, 1),
  (4, 1), (1, 1), (2, 1), (2, 1), (9, 1), (7, 1), (9, 1), (1, 1), (4, 1), (7, 1), (1, 2), (6, 1), (6, 1), (1, 1), (4, 1),
  (1, 1), (9, 1), (7, 1), (8, 1), (3, 1), (2, 1), (8, 1), (9, 1), (4, 1), (3, 1), (1, 1), (6, 1), (1, 1), (7, 1), (0, 2),
  (3, 1), (1, 1), (2, 1), (1, 1), (5, 1)
]

private def checkFrom : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (i, p) :: rest =>
    decide (0 < p ∧ chowlaB^[i + p] n = chowlaB^[i] n) && checkFrom (n + 1) rest

private lemma checkFrom_sound : ∀ (k : ℕ) (L : List (ℕ × ℕ)),
    checkFrom k L = true →
    ∀ n : ℕ, k ≤ n → n < k + L.length →
      ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n := by
  intro k L
  induction L generalizing k with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨i, p⟩
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hp, heq⟩, hrest⟩
    by_cases hnk : n = k
    · subst hnk
      rw [iter_chowlaB_eq, iter_chowlaB_eq] at heq
      exact ⟨i, p, hp, heq⟩
    · simp only [List.length_cons] at h2
      exact ih (k + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 1 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 200 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a402036_R1.H1 := by
  intro n h1 hle
  have h := checkFrom_sound 1 witnesses witnesses_ok n h1
  rw [witnesses_len] at h
  exact h (by omega)
