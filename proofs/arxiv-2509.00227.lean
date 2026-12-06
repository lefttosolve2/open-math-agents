import OMAStatements.S_arxiv_2509_00227

open OMA.S_arxiv_2509_00227

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_00227.main := by
  intro m n G
  let M : ℕ := ∑ i : Fin m, ∑ j : Fin n, G i j
  let T := Σ q : Fin (M + 1),
    Matrix (Fin m) (Fin q.1) (Fin (M + 1)) × Matrix (Fin q.1) (Fin n) (Fin (M + 1))
  let f : T → Σ q : ℕ, Matrix (Fin m) (Fin q) ℕ × Matrix (Fin q) (Fin n) ℕ :=
    fun ⟨q, A, B⟩ => ⟨q.1, fun i k => (A i k).1, fun k j => (B k j).1⟩
  refine (Set.finite_range f).subset ?_
  rintro ⟨q, A, B⟩ ⟨hG, hA, hB⟩
  dsimp only at hG hA hB
  have hG_le : ∀ i j, G i j ≤ M := fun i j => by
    calc G i j ≤ ∑ j' : Fin n, G i j' :=
          Finset.single_le_sum (f := fun j' => G i j')
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin m, ∑ j' : Fin n, G i' j' :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, G i' j')
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hq : q ≤ M := by
    have hsum : M = ∑ k : Fin q, (∑ i : Fin m, A i k) * (∑ j : Fin n, B k j) := by
      calc M = ∑ i : Fin m, ∑ j : Fin n, (A * B) i j := by rw [hG]
        _ = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin q, A i k * B k j := by
            simp only [Matrix.mul_apply]
        _ = ∑ i : Fin m, ∑ k : Fin q, ∑ j : Fin n, A i k * B k j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact Finset.sum_comm
        _ = ∑ k : Fin q, ∑ i : Fin m, ∑ j : Fin n, A i k * B k j := Finset.sum_comm
        _ = ∑ k : Fin q, (∑ i : Fin m, A i k) * (∑ j : Fin n, B k j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    calc q = ∑ _k : Fin q, 1 := by simp
      _ ≤ ∑ k : Fin q, (∑ i : Fin m, A i k) * (∑ j : Fin n, B k j) := by
          refine Finset.sum_le_sum fun k _ => ?_
          obtain ⟨i, hi⟩ := hA.2 k
          obtain ⟨j, hj⟩ := hB.1 k
          have hi_sum : 1 ≤ ∑ i' : Fin m, A i' k :=
            Nat.le_trans hi (Finset.single_le_sum (f := fun i' => A i' k)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          have hj_sum : 1 ≤ ∑ j' : Fin n, B k j' :=
            Nat.le_trans hj (Finset.single_le_sum (f := fun j' => B k j')
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          exact Nat.mul_pos hi_sum hj_sum
      _ = M := hsum.symm
  have hA_le : ∀ i k, A i k ≤ M := fun i k => by
    obtain ⟨j, hj⟩ := hB.1 k
    calc A i k ≤ A i k * B k j := Nat.le_mul_of_pos_right (A i k) hj
      _ ≤ ∑ k' : Fin q, A i k' * B k' j :=
          Finset.single_le_sum (f := fun k' => A i k' * B k' j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      _ = G i j := by rw [← Matrix.mul_apply, hG]
      _ ≤ M := hG_le i j
  have hB_le : ∀ k j, B k j ≤ M := fun k j => by
    obtain ⟨i, hi⟩ := hA.2 k
    calc B k j ≤ A i k * B k j := Nat.le_mul_of_pos_left (B k j) hi
      _ ≤ ∑ k' : Fin q, A i k' * B k' j :=
          Finset.single_le_sum (f := fun k' => A i k' * B k' j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      _ = G i j := by rw [← Matrix.mul_apply, hG]
      _ ≤ M := hG_le i j
  exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩,
    fun i k => ⟨A i k, Nat.lt_succ_of_le (hA_le i k)⟩,
    fun k j => ⟨B k j, Nat.lt_succ_of_le (hB_le k j)⟩⟩, rfl⟩
