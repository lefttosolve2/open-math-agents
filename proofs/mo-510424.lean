import OMAStatements.S_mo_510424

open OMA.S_mo_510424

private def nearby (N : ℕ) (hN : N % 2 = 1) (i : Fin (N+1)) : Fin (N+1) :=
  ⟨if i.val % 2 = 0 then i.val+1 else i.val-1, by
    have hi := i.isLt
    split <;> omega⟩

private theorem nearby_val {N : ℕ} {hN : N % 2 = 1} (i : Fin (N+1)) :
    (nearby N hN i).val = if i.val % 2 = 0 then i.val+1 else i.val-1 := rfl

private theorem nearby_inv {N : ℕ} (hN : N % 2 = 1) :
    Function.Involutive (nearby N hN) := by
  intro i
  apply Fin.ext
  simp only [nearby_val]
  split <;> split <;> omega

private theorem choose_middle_segment (N j : ℕ) (h₂ : 2 ≤ j) (hj : j ≤ N / 2) :
    N.choose 2 ≤ N.choose j := by
  induction j, h₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ j h₂ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem choose_two_large (N : ℕ) (h : 5 ≤ N) : N+1 < N.choose 2 := by
  induction N, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have he : (n+1).choose 2 = n + n.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ n 1
    omega

private theorem choose_large (N j : ℕ) (hN : 7 ≤ N) (hj : 2 ≤ j) (hj' : j+2 ≤ N) :
    N+1 < N.choose j := by
  apply (choose_two_large N (by omega)).trans_le
  by_cases h : j ≤ N / 2
  · exact choose_middle_segment N j hj h
  · rw [← Nat.choose_symm (show j ≤ N by omega)]
    exact choose_middle_segment N (N-j) (by omega) (by omega)

private theorem pow_large (N : ℕ) (h : 7 ≤ N) : 8*(N+1) ≤ 2^N := by
  induction N, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

private theorem row_weights (N : ℕ) :
    (∑ i : Fin (N+1), (N.choose i.val : ℝ)) = 2^N := by
  exact_mod_cast (Fin.sum_univ_eq_sum_range (Nat.choose N) (N+1)).trans
    (Nat.sum_range_choose N)

private theorem good_row (N : ℕ) (hN : 7 ≤ N) (ho : N % 2 = 1) (M : ℕ) :
    ∃ (φ : Equiv.Perm (Fin (N+1))) (K : Finset (Fin (N+1))),
        Disjoint K (K.image φ) ∧ (1/8 : ℝ) < min (mass N K) (mass N (K.image φ)) ∧
        ∀ k ∈ K, N+1 < N.choose k.val ∧ N+1 < N.choose (φ k).val ∧
          |((φ k).val : ℝ) - k.val| < 2 ∧
          ∃ c d : ℤ, c ≠ 0 ∧ d ≠ 0 ∧ |(c : ℝ) - d| < 2 ∧
            (c : ℝ) * remainder N k.val M (N+1) +
            (d : ℝ) * remainder N (φ k).val M (N+1) < 2 := by
  classical
  let φ := Function.Involutive.toPerm (nearby N ho) (nearby_inv ho)
  let B : Finset (Fin (N+1)) := Finset.univ.filter fun i => 2 ≤ i.val ∧ i.val+2 ≤ N
  let K := B.filter fun i => i.val % 2 = 0
  have hB (i : Fin (N+1)) : i ∈ B ↔ 2 ≤ i.val ∧ i.val+2 ≤ N := by simp [B]
  have hK (i : Fin (N+1)) : i ∈ K ↔ (2 ≤ i.val ∧ i.val+2 ≤ N) ∧ i.val % 2 = 0 := by
    simp [K, hB]
  have hp (i : Fin (N+1)) : (φ i).val = if i.val % 2 = 0 then i.val+1 else i.val-1 := rfl
  have hpp (i : Fin (N+1)) : φ (φ i) = i := nearby_inv ho i
  have hI (i : Fin (N+1)) : i ∈ K.image φ ↔ (2 ≤ i.val ∧ i.val+2 ≤ N) ∧ i.val % 2 = 1 := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hK] at hj
      rw [hp, if_pos hj.2]
      omega
    · intro hi
      refine ⟨φ i, (hK _).2 ?_, hpp i⟩
      rw [hp, if_neg (by omega : ¬i.val % 2 = 0)]
      omega
  have hR (i : Fin (N+1)) : (Fin.revPerm i).val = N-i.val := by
    rw [Fin.revPerm_apply, Fin.val_rev]; omega
  have hrim : K.image Fin.revPerm = K.image φ := by
    ext i
    rw [Finset.mem_image, hI]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hK] at hj
      rw [hR]
      omega
    · intro hi
      refine ⟨Fin.revPerm i, (hK _).2 ?_, ?_⟩
      · rw [hR]; omega
      · apply Fin.ext
        rw [hR, hR]
        have hi' := i.isLt
        omega
  let w : Fin (N+1) → ℝ := fun i => N.choose i.val
  have hs : ∑ i ∈ K.image φ, w i = ∑ i ∈ K, w i := by
    rw [← hrim, Finset.sum_image (Fin.revPerm.injective.injOn)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [w, hR, Nat.choose_symm (show i.val ≤ N from Nat.le_of_lt_succ i.isLt)]
  have hsplit : (∑ i ∈ K, w i) + (∑ i ∈ K.image φ, w i) = ∑ i ∈ B, w i := by
    have e : K.image φ = B.filter (fun i => ¬i.val % 2 = 0) := by
      ext i
      rw [hI, Finset.mem_filter, hB]
      omega
    rw [e]
    exact Finset.sum_filter_add_sum_filter_not B _ w
  let T := Finset.univ.filter fun i : Fin (N+1) => ¬(2 ≤ i.val ∧ i.val+2 ≤ N)
  let a : Fin (N+1) := ⟨0, by omega⟩
  let b : Fin (N+1) := ⟨1, by omega⟩
  let c : Fin (N+1) := ⟨N-1, by omega⟩
  let d : Fin (N+1) := ⟨N, by omega⟩
  have ht : T = {a,b,c,d} := by
    ext i
    have hi := i.isLt
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, ← Fin.val_inj, a, b, c, d]
    omega
  have hcd : c ∉ ({d} : Finset (Fin (N+1))) := by
    simp only [Finset.mem_singleton, ← Fin.val_inj, c, d]
    omega
  have hbc : b ∉ ({c,d} : Finset (Fin (N+1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← Fin.val_inj, b, c, d]
    omega
  have hab : a ∉ ({b,c,d} : Finset (Fin (N+1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← Fin.val_inj, a, b, c, d]
    omega
  have hT : ∑ i ∈ T, w i = 2*((N : ℝ)+1) := by
    rw [ht, Finset.sum_insert hab, Finset.sum_insert hbc, Finset.sum_insert hcd,
      Finset.sum_singleton]
    simp only [w, a, b, c, d, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_symm (show 1 ≤ N by omega), Nat.choose_self, Nat.cast_one]
    ring
  have htogether : (∑ i ∈ B, w i) + (∑ i ∈ T, w i) = 2^N := by
    rw [← row_weights N]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ _ w
  have hpow : (8 : ℝ) * ((N : ℝ)+1) ≤ 2^N := by exact_mod_cast pow_large N hN
  rw [← hsplit, hs, hT] at htogether
  have hpos : (0 : ℝ) < 2^N := by positivity
  have hmass : (1/8 : ℝ) < mass N K := by
    apply (lt_div_iff₀ hpos).2
    change (1/8 : ℝ) * 2^N < ∑ i ∈ K, w i
    linarith
  refine ⟨φ, K, Finset.disjoint_left.mpr ?_, lt_min ?_ ?_, ?_⟩
  · intro i hi hi'
    have h0 := (hK _).1 hi
    have h1 := (hI _).1 hi'
    omega
  · exact hmass
  · unfold mass
    change (1/8 : ℝ) < (∑ i ∈ K.image φ, w i) / 2^N
    rwa [hs]
  · intro i hi
    have hi0 := (hK _).1 hi
    have hi1 := (hI _).1 (Finset.mem_image_of_mem φ hi)
    have he : (φ i).val = i.val + 1 := by rw [hp, if_pos hi0.2]
    refine ⟨choose_large N _ hN hi0.1.1 hi0.1.2,
      choose_large N _ hN hi1.1.1 hi1.1.2, ?_, -1, -1, by decide, by decide, by norm_num, ?_⟩
    · rw [he, Nat.cast_add, Nat.cast_one]
      have he' : (i.val : ℝ) + 1 - (i.val : ℝ) = 1 := by ring
      rw [he']; norm_num
    · have h₁ : (0 : ℝ) ≤ remainder N i.val M (N+1) := by positivity
      have h₂ : (0 : ℝ) ≤ remainder N (φ i).val M (N+1) := by positivity
      push_cast
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_510424.main := by
  refine ⟨1/8, 2, by norm_num, by norm_num, Set.infinite_iff_exists_gt.mpr ?_⟩
  intro a
  let N := 2*a+7
  refine ⟨a+1, ?_, by omega⟩
  exact ⟨by omega, N, N+1, by dsimp [N]; omega, by omega,
    good_row N (by dsimp [N]; omega) (by dsimp [N]; omega) (a+1)⟩
