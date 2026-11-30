import OMAStatements.S_arxiv_1903_01420
import Mathlib

open OMA.S_arxiv_1903_01420

namespace OMA.P_arxiv_1903_01420

/-- Upper unitriangular. -/
def UT {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  (∀ a b, b < a → M a b = 0) ∧ ∀ a, M a a = 1

theorem x_mul_apply {n : ℕ} (j : Fin n) (s : ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a b : Fin (n + 1)) :
    (x n j s * M) a b = M a b + if a = j.castSucc then s * M j.succ b else 0 := by
  unfold x
  rw [add_mul, one_mul, Matrix.add_apply]
  by_cases h : a = j.castSucc
  · subst h
    simp
  · rw [if_neg h, Matrix.single_mul_apply_of_ne _ _ _ _ _ h]

theorem f_succ {n d : ℕ} (Q : Fin (d + 1) → Fin n) (t : Fin (d + 1) → ℝ) :
    f n (d + 1) Q t = x n (Q 0) (t 0) * f n d (fun k => Q k.succ) (fun k => t k.succ) := by
  simp [f, List.ofFn_succ, List.prod_cons]

theorem key {n : ℕ} (d : ℕ) : ∀ (Q : Fin d → Fin n) (t : Fin d → ℝ),
    UT (f n d Q t) ∧ ∑ i : Fin n, f n d Q t i.castSucc i.succ = ∑ k, t k := by
  induction d with
  | zero =>
    intro Q t
    have h1 : f n 0 Q t = 1 := by simp [f]
    rw [h1]
    refine ⟨⟨fun a b hab => ?_, fun a => ?_⟩, ?_⟩
    · exact Matrix.one_apply_ne (ne_of_gt hab)
    · exact Matrix.one_apply_eq a
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      apply Finset.sum_eq_zero
      intro i _
      exact Matrix.one_apply_ne (ne_of_lt (Fin.castSucc_lt_succ (i := i)))
  | succ d ih =>
    intro Q t
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih (fun k => Q k.succ) (fun k => t k.succ)
    rw [f_succ]
    set M := f n d (fun k => Q k.succ) (fun k => t k.succ)
    refine ⟨⟨fun a b hab => ?_, fun a => ?_⟩, ?_⟩
    · rw [x_mul_apply, h1 a b hab]
      split_ifs with h
      · subst h
        rw [h1 _ _ (lt_trans hab Fin.castSucc_lt_succ)]
        ring
      · ring
    · rw [x_mul_apply, h2]
      split_ifs with h
      · subst h
        rw [h1 _ _ Fin.castSucc_lt_succ]
        ring
      · ring
    · simp only [x_mul_apply]
      rw [Finset.sum_add_distrib, h3, Fin.sum_univ_succ]
      have : ∑ i : Fin n, (if i.castSucc = (Q 0).castSucc then t 0 * M (Q 0).succ i.succ else 0)
          = t 0 := by
        rw [Finset.sum_eq_single (Q 0)]
        · simp [h2]
        · intro b _ hb
          rw [if_neg]
          intro h
          exact hb (Fin.castSucc_injective _ h)
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [this]
      ring

theorem f_zero {n d : ℕ} (Q : Fin d → Fin n) : f n d Q (fun _ => 0) = 1 := by
  unfold f
  apply List.prod_eq_one
  intro y hy
  rw [List.mem_ofFn] at hy
  obtain ⟨k, rfl⟩ := hy
  simp [x]

end OMA.P_arxiv_1903_01420

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_01420.main := by
  intro n d Q p hp
  by_cases hne : ∃ c : Fin d → ℝ, (∀ k, 0 ≤ c k) ∧ f n d Q c = p
  · obtain ⟨c, hc0, hcp⟩ := hne
    refine ⟨∑ k, c k, ?_, ?_⟩
    · rcases (Finset.sum_nonneg fun k _ => hc0 k).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz : ∀ k ∈ Finset.univ, c k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hc0 k).1 h.symm
        have : c = fun _ => 0 := funext fun k => hz k (Finset.mem_univ k)
        rw [this, OMA.P_arxiv_1903_01420.f_zero] at hcp
        exact hp hcp.symm
    · ext t
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ht0, htp⟩
        refine ⟨⟨ht0, ?_⟩, htp⟩
        rw [← (OMA.P_arxiv_1903_01420.key d Q t).2, ← (OMA.P_arxiv_1903_01420.key d Q c).2,
          htp, hcp]
      · rintro ⟨⟨ht0, _⟩, htp⟩
        exact ⟨ht0, htp⟩
  · refine ⟨1, one_pos, ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht0, htp⟩
      exact absurd ⟨t, ht0, htp⟩ hne
    · rintro ⟨⟨ht0, _⟩, htp⟩
      exact ⟨ht0, htp⟩
