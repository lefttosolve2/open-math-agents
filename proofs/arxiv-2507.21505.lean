import OMAStatements.S_arxiv_2507_21505

/-!
Proof (the recursion of Lemma 6.3, written out). The relations give `s₁ s₀ s₁⁻¹ = s₀²` and
`t s₀ t⁻¹ = s₁`, hence `s₁ᴷ s₀ s₁⁻ᴷ = s₀^(2ᴷ)` and `s₁ᴷ = t s₀ᴷ t⁻¹`. So if a word `w` of length
`L` represents `s₀ᴷ`, then `t w t⁻¹ s₀ t w⁻¹ t⁻¹` (length `2L + 5`) represents `s₀^(2ᴷ)`.
Starting from `w₀ = s₀` (length `1`), induction gives a word for `s₀^E(m,1)` with
`L + 5 ≤ 6 · 2^m`, since `2L + 10 ≤ 12 · 2^m`.
-/

namespace OMA.S_arxiv_2507_21505

/-- The formal inverse of a word. -/
def winv (l : List (Fin 3 × Bool)) : List (Fin 3 × Bool) := l.reverse.map (fun p => (p.1, !p.2))

theorem letter_flip (p : Fin 3 × Bool) : letter (p.1, !p.2) = (letter p)⁻¹ := by
  obtain ⟨x, b⟩ := p
  cases b <;> simp [letter]

theorem prod_winv (l : List (Fin 3 × Bool)) :
    ((winv l).map letter).prod = ((l.map letter).prod)⁻¹ := by
  induction l with
  | nil => simp [winv]
  | cons a l ih =>
    simp only [winv, List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢
    rw [ih, letter_flip]

theorem rel1 : (PresentedGroup.of 1 : G) * PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹ =
    (PresentedGroup.of 0) ^ 2 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 2)⁻¹)
    (by simp [rels])
  simp only [map_mul, map_inv, map_pow] at h
  exact mul_inv_eq_one.1 h

theorem rel2 : (PresentedGroup.of 2 : G) * PresentedGroup.of 0 * (PresentedGroup.of 2)⁻¹ =
    PresentedGroup.of 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹)
    (by simp [rels])
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.1 h

theorem conj_s1 (K : ℕ) : (PresentedGroup.of 1 : G) ^ K * PresentedGroup.of 0 *
    ((PresentedGroup.of 1 : G) ^ K)⁻¹ = (PresentedGroup.of 0) ^ (2 ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ', mul_inv_rev, show ∀ a b c d : G, a * b * c * (d * a⁻¹) = a * (b * c * d) * a⁻¹
      by intros; group, ih, ← conj_pow, rel1, ← pow_mul, pow_succ, mul_comm (2 ^ K) 2]

theorem s1_pow (K : ℕ) : (PresentedGroup.of 1 : G) ^ K =
    PresentedGroup.of 2 * (PresentedGroup.of 0) ^ K * (PresentedGroup.of 2)⁻¹ := by
  rw [← conj_pow, rel2]

end OMA.S_arxiv_2507_21505

open OMA.S_arxiv_2507_21505 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_21505.main := by
  intro m
  induction m with
  | zero => exact ⟨[(0, true)], by simp, by simp [tower, letter]⟩
  | succ m ih =>
    obtain ⟨w, hlen, hw⟩ := ih
    refine ⟨[(2, true)] ++ w ++ [(2, false), (0, true), (2, true)] ++ winv w ++ [(2, false)],
      ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, winv, List.length_map,
        List.length_reverse]
      rw [pow_succ]; omega
    · simp only [List.map_append, List.prod_append, prod_winv, hw, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      simp only [letter, if_true, Bool.false_eq_true, if_false]
      show _ = PresentedGroup.of 0 ^ (2 ^ tower m)
      rw [← conj_s1, s1_pow]
      group
