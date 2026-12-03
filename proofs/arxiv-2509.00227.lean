import OMAStatements.S_arxiv_2509_00227
import Mathlib

namespace OMA.PFactor

theorem term_le {m q n : ℕ} (A : Matrix (Fin m) (Fin q) ℕ) (B : Matrix (Fin q) (Fin n) ℕ)
    (i : Fin m) (j : Fin q) (k : Fin n) : A i j * B j k ≤ (A * B) i k := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun j' => A i j' * B j' k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

theorem entry_le_total {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (k : Fin n) :
    G i k ≤ ∑ i, ∑ k, G i k := by
  calc G i k ≤ ∑ k', G i k' :=
        Finset.single_le_sum (f := fun k' => G i k') (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    _ ≤ ∑ i', ∑ k', G i' k' :=
        Finset.single_le_sum (f := fun i' => ∑ k', G i' k') (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)

theorem A_le {m q n : ℕ} (A : Matrix (Fin m) (Fin q) ℕ) (B : Matrix (Fin q) (Fin n) ℕ)
    (hB : ∀ j, ∃ k, 0 < B j k) (i : Fin m) (j : Fin q) :
    A i j ≤ ∑ i, ∑ k, (A * B) i k := by
  obtain ⟨k, hk⟩ := hB j
  calc A i j ≤ A i j * B j k := Nat.le_mul_of_pos_right _ hk
    _ ≤ (A * B) i k := term_le A B i j k
    _ ≤ _ := entry_le_total _ i k

theorem B_le {m q n : ℕ} (A : Matrix (Fin m) (Fin q) ℕ) (B : Matrix (Fin q) (Fin n) ℕ)
    (hA : ∀ j, ∃ i, 0 < A i j) (j : Fin q) (k : Fin n) :
    B j k ≤ ∑ i, ∑ k, (A * B) i k := by
  obtain ⟨i, hi⟩ := hA j
  calc B j k ≤ A i j * B j k := Nat.le_mul_of_pos_left _ hi
    _ ≤ (A * B) i k := term_le A B i j k
    _ ≤ _ := entry_le_total _ i k

theorem sum_eq {m q n : ℕ} (A : Matrix (Fin m) (Fin q) ℕ) (B : Matrix (Fin q) (Fin n) ℕ) :
    ∑ i, ∑ k, (A * B) i k = ∑ j, (∑ i, A i j) * (∑ k, B j k) := by
  simp only [Matrix.mul_apply, Finset.sum_mul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

theorem q_le {m q n : ℕ} (A : Matrix (Fin m) (Fin q) ℕ) (B : Matrix (Fin q) (Fin n) ℕ)
    (hA : ∀ j, ∃ i, 0 < A i j) (hB : ∀ j, ∃ k, 0 < B j k) :
    q ≤ ∑ i, ∑ k, (A * B) i k := by
  rw [sum_eq]
  calc q = ∑ _j : Fin q, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨i, hi⟩ := hA j
      obtain ⟨k, hk⟩ := hB j
      have h1 : 0 < ∑ i, A i j := lt_of_lt_of_le hi
        (Finset.single_le_sum (f := fun i' => A i' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))
      have h2 : 0 < ∑ k, B j k := lt_of_lt_of_le hk
        (Finset.single_le_sum (f := fun k' => B j k') (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k))
      exact Nat.mul_pos h1 h2

end OMA.PFactor

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_00227.main := by
  intro m n G
  set S := ∑ i, ∑ k, G i k with hS
  have hfin : ∀ q : ℕ, Set.Finite {y : Matrix (Fin m) (Fin q) ℕ × Matrix (Fin q) (Fin n) ℕ |
      (∀ i j, y.1 i j ≤ S) ∧ (∀ j k, y.2 j k ≤ S)} := by
    intro q
    apply (Set.finite_range (fun f : (Fin m → Fin q → Fin (S+1)) × (Fin q → Fin n → Fin (S+1)) =>
      ((Matrix.of fun i j => (f.1 i j : ℕ) : Matrix (Fin m) (Fin q) ℕ),
        (Matrix.of fun j k => (f.2 j k : ℕ) : Matrix (Fin q) (Fin n) ℕ)))).subset
    rintro ⟨A, B⟩ ⟨hA, hB⟩
    exact ⟨(fun i j => ⟨A i j, Nat.lt_succ_of_le (hA i j)⟩,
      fun j k => ⟨B j k, Nat.lt_succ_of_le (hB j k)⟩), rfl⟩
  apply (Set.Finite.biUnion (Finset.range (S+1)).finite_toSet
    (fun q _ => (hfin q).image (Sigma.mk q))).subset
  rintro ⟨q, A, B⟩ ⟨hAB, ⟨_, hA⟩, ⟨hB, _⟩⟩
  simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
  refine ⟨q, ?_, (A, B), ⟨?_, ?_⟩, rfl⟩
  · have := OMA.PFactor.q_le A B hA hB
    rw [hAB] at this
    omega
  · intro i j
    have := OMA.PFactor.A_le A B hB i j
    rw [hAB] at this
    exact this
  · intro j k
    have := OMA.PFactor.B_le A B hA j k
    rw [hAB] at this
    exact this
