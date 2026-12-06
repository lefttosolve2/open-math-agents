import OMAStatements.S_mo_143083
import Mathlib.Tactic

/-!
# Proof of mo-143083

Proves both equivalences of `OMA.S_mo_143083.main`:
for any `n × n` integer matrix `A`, `2 ∣ period A P` for all symmetric `P` with even diagonal
(and likewise for all hyperbolic forms `u i * v j + v i * u j`) iff `2 ∣ A i j + A j i` for
every `i ≠ j`. Forward passes via `u = Pi.single i 1`, `v = Pi.single j 1`; backward splits
`period A P` into `i = j` (`2 ∣ P i i`), `i < j`, and `j < i` (`(A i j + A j i) * P i j`).
-/

namespace OMA.Proof.mo_143083

open OMA.S_mo_143083 Finset

private lemma even_period_of_symm {n : ℕ} {A P : Fin n → Fin n → ℤ}
    (hA : ∀ i j : Fin n, i ≠ j → 2 ∣ A i j + A j i)
    (hPsym : ∀ i j, P i j = P j i) (hPdiag : ∀ i, 2 ∣ P i i) :
    2 ∣ period A P := by
  unfold period
  let S : Finset (Fin n × Fin n) := univ
  have hpart : S = S.filter (fun p => p.1 = p.2) ∪
      S.filter (fun p => p.1 < p.2) ∪ S.filter (fun p => p.2 < p.1) := by
    ext ⟨i, j⟩
    simp only [S, mem_union, mem_filter, mem_univ, true_and]
    rcases lt_trichotomy i j with h | h | h <;> simp [h]
  have hd12 : Disjoint (S.filter (fun p => p.1 = p.2)) (S.filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [mem_filter] at h1 h2
    omega
  have hd13 : Disjoint (S.filter (fun p => p.1 = p.2) ∪ S.filter (fun p => p.1 < p.2))
      (S.filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [mem_union, mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  rw [← Finset.sum_product']
  change 2 ∣ ∑ p ∈ S, A p.1 p.2 * P p.1 p.2
  rw [hpart, Finset.sum_union hd13, Finset.sum_union hd12]
  have hdiag : 2 ∣ ∑ p ∈ S.filter (fun p => p.1 = p.2), A p.1 p.2 * P p.1 p.2 := by
    refine Finset.dvd_sum fun ⟨i, j⟩ hij => ?_
    simp only [mem_filter] at hij
    rcases hij with ⟨_, rfl⟩
    exact dvd_mul_of_dvd_right (hPdiag i) _
  have hswap : ∑ p ∈ S.filter (fun p => p.2 < p.1), A p.1 p.2 * P p.1 p.2 =
      ∑ p ∈ S.filter (fun p => p.1 < p.2), A p.2 p.1 * P p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hij; simp only [S, mem_filter, mem_univ, true_and] at hij ⊢; exact hij
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; cases h; rfl
    · intro ⟨i, j⟩ hij; refine ⟨(j, i), ?_, rfl⟩; simp only [S, mem_filter, mem_univ, true_and] at hij ⊢; exact hij
    · intro ⟨i, j⟩ _; rw [hPsym j i]
  have hoff : 2 ∣ (∑ p ∈ S.filter (fun p => p.1 < p.2), A p.1 p.2 * P p.1 p.2) +
      ∑ p ∈ S.filter (fun p => p.2 < p.1), A p.1 p.2 * P p.1 p.2 := by
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun ⟨i, j⟩ hij => ?_
    simp only [S, mem_filter, mem_univ, true_and] at hij
    rw [← add_mul]
    exact dvd_mul_of_dvd_left (hA i j hij.ne) _
  rw [add_assoc]
  exact dvd_add hdiag hoff

end OMA.Proof.mo_143083

open OMA.Proof.mo_143083 OMA.S_mo_143083 in
theorem OMA.solution : type_of% @OMA.S_mo_143083.main := by
  intro n A
  have h2to1 : (∀ P : Fin n → Fin n → ℤ, (∀ i j, P i j = P j i) → (∀ i, 2 ∣ P i i) → 2 ∣ period A P) →
      (∀ u v : Fin n → ℤ, 2 ∣ period A (fun i j => u i * v j + v i * u j)) := by
    intro h u v
    refine h (fun i j => u i * v j + v i * u j) (fun i j => by ring) (fun i => ?_)
    exact ⟨u i * v i, by ring⟩
  have h3to2 : (∀ u v : Fin n → ℤ, 2 ∣ period A (fun i j => u i * v j + v i * u j)) →
      (∀ i j : Fin n, i ≠ j → 2 ∣ A i j + A j i) := by
    intro h i j hij
    let u : Fin n → ℤ := fun k => if k = i then 1 else 0
    let v : Fin n → ℤ := fun k => if k = j then 1 else 0
    have hp := h u v
    have hval : period A (fun a b => u a * v b + v a * u b) = A i j + A j i := by
      unfold period
      have h1 : ∑ a : Fin n, ∑ b : Fin n, A a b * (u a * v b) = A i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [u, v]
          · intro b _ hb; simp [u, v, hb]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro a _ ha; simp [u, ha]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h2 : ∑ a : Fin n, ∑ b : Fin n, A a b * (v a * u b) = A j i := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp [u, v]
          · intro b _ hb; simp [u, v, hb]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro a _ ha; simp [v, ha]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hsplit : ∑ a : Fin n, ∑ b : Fin n, A a b * (u a * v b + v a * u b) =
          (∑ a : Fin n, ∑ b : Fin n, A a b * (u a * v b)) +
          ∑ a : Fin n, ∑ b : Fin n, A a b * (v a * u b) := by
        simp only [mul_add, Finset.sum_add_distrib]
      rw [hsplit, h1, h2]
    rwa [hval] at hp
  refine ⟨⟨fun h => h3to2 (h2to1 h), fun h P hsym hdiag => even_period_of_symm h hsym hdiag⟩,
    ⟨h3to2, fun h u v => even_period_of_symm h (fun i j => by ring) (fun i => ⟨u i * v i, by ring⟩)⟩⟩
