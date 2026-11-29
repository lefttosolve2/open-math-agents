import OMAStatements.S_mo_401842
import Mathlib

namespace OMA.Proof_mo_401842

open OMA.S_mo_401842

private lemma sq_lt_factorial (d : ℕ) (hd : 4 ≤ d) : d ^ 2 < d.factorial := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    nlinarith

private lemma perm_exists_lt_of_ne_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∃ i : Fin n, (σ i).val < i.val := by
  by_contra h
  push_neg at h
  have heq : ∀ i : Fin n, (σ i).val = i.val := by
    have hsum : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, i.val :=
      Equiv.sum_comp σ (fun i : Fin n => i.val)
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), i.val ≤ (σ i).val := fun i _ => h i
    intro i
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm i (Finset.mem_univ i) |>.symm
  apply hσ
  ext i
  exact heq i

private lemma main_proof : ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ M : Matrix (Fin n) (Fin n) ℕ,
    (∀ i, d ≤ ∑ j, M i j) ∧ (∀ j, d ≤ ∑ i, M i j) ∧ (∃ i j, 2 ≤ M i j) ∧
    perfectMatchings M = d ^ 2 ∧ d ^ 2 < d.factorial := by
  intro d hd N
  let n := max N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hNn : N ≤ n := le_max_left N 2
  let M : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j =>
    if i.val = 0 then d
    else if j.val = n - 1 then d
    else if i = j then 1
    else 0
  refine ⟨n, hNn, M, ?_, ?_, ?_, ?_, sq_lt_factorial d hd⟩
  · intro i
    let last : Fin n := ⟨n - 1, by omega⟩
    have hle : M i last ≤ ∑ j : Fin n, M i j :=
      Finset.single_le_sum (f := fun j => M i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
    have hval : M i last = d := by
      simp only [M, Matrix.of_apply, last]
      split_ifs <;> rfl
    omega
  · intro j
    let zero : Fin n := ⟨0, by omega⟩
    have hle : M zero j ≤ ∑ i : Fin n, M i j :=
      Finset.single_le_sum (f := fun i => M i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ zero)
    have hval : M zero j = d := by
      simp [M, zero]
    omega
  · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
    simp [M]
    omega
  · unfold perfectMatchings
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · let zero : Fin n := ⟨0, by omega⟩
      let last : Fin n := ⟨n - 1, by omega⟩
      have hzl : zero ≠ last := by
        intro h
        have := congr_arg Fin.val h
        simp only [zero, last] at this
        omega
      have hprod : ∏ i : Fin n, M i i = M zero zero * M last last := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => M i i) (Finset.mem_univ zero)]
        have hlast_mem : last ∈ (Finset.univ : Finset (Fin n)).erase zero := by
          simp [hzl.symm]
        rw [← Finset.mul_prod_erase _ (fun i => M i i) hlast_mem]
        have hrest : ∏ i ∈ ((Finset.univ : Finset (Fin n)).erase zero).erase last, M i i = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
          have h1 : i.val ≠ 0 := fun h => hi.2 (Fin.ext h)
          have h2 : i.val ≠ n - 1 := fun h => hi.1 (Fin.ext h)
          simp [M, h1, h2]
        rw [hrest, mul_one]
      have hz : M zero zero = d := by simp [M, zero]
      have hl : M last last = d := by
        simp only [M, Matrix.of_apply, last]
        split_ifs <;> rfl
      simp [hprod, hz, hl, sq]
    · intro σ _ hσ
      obtain ⟨i, hi⟩ := perm_exists_lt_of_ne_one σ hσ
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have h1 : i.val ≠ 0 := by omega
      have h2 : (σ i).val ≠ n - 1 := by omega
      have h3 : i ≠ σ i := fun h => by rw [← h] at hi; exact lt_irrefl _ hi
      simp [M, h1, h2, h3]
    · intro h
      exact absurd (Finset.mem_univ _) h

end OMA.Proof_mo_401842

theorem OMA.solution : type_of% @OMA.S_mo_401842.main :=
  OMA.Proof_mo_401842.main_proof
