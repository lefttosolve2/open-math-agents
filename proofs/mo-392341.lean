import OMAStatements.S_mo_392341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by
  refine ⟨?_, ?_⟩
  · rintro m n A b ⟨x0, hx0⟩
    constructor
    · rintro ⟨B, hB⟩ ⟨d, hd, hAd⟩
      obtain ⟨j0, hj0⟩ : ∃ j, d j ≠ 0 := by
        by_contra h
        rw [not_exists] at h
        exact hd (funext fun j => not_not.mp (h j))
      have hfeas : ∀ k : ℕ, ∀ i, ∑ j, A i j * (x0 j + (k : ℤ) * d j) ≤ b i := by
        intro k i
        have e : ∑ j, A i j * (x0 j + (k : ℤ) * d j)
            = ∑ j, A i j * x0 j + (k : ℤ) * ∑ j, A i j * d j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        have h1 := hx0 i
        have h2 := hAd i
        have h3 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
        nlinarith
      have h0 := hB (fun j => x0 j + ((0 : ℕ) : ℤ) * d j) (hfeas 0) j0
      have h1 := hB (fun j => x0 j + ((2 * B.toNat + 1 : ℕ) : ℤ) * d j) (hfeas _) j0
      simp only [Nat.cast_zero, zero_mul, add_zero] at h0
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) h0
      have hK : ((2 * B.toNat + 1 : ℕ) : ℤ) = 2 * B + 1 := by
        push_cast
        rw [Int.toNat_of_nonneg hB0]
      rw [hK] at h1
      rw [abs_le] at h0 h1
      rcases lt_or_gt_of_ne hj0 with h | h
      · have : d j0 ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ d j0 := by omega
        nlinarith
    · intro hno
      by_contra hB
      push Not at hB
      choose x hx hj using hB
      let y : ℕ → Fin n → ℤ := fun k => x (k : ℤ)
      let s : ℕ → Fin m → ℕ := fun k i => (b i - ∑ j, A i j * y k j).toNat
      obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := Fin m → ℕ)).exists_monotone_subseq s
      obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ∑ j, |y (g 0) j| := ⟨_, rfl⟩
      obtain ⟨N, hN⟩ : ∃ N : ℕ, N = M.toNat + 1 := ⟨_, rfl⟩
      apply hno
      refine ⟨fun j => y (g N) j - y (g 0) j, ?_, ?_⟩
      · intro h
        obtain ⟨j, hj'⟩ := hj (g N : ℕ)
        have h1 : y (g N) j = y (g 0) j := by
          have := congrFun h j
          simpa [sub_eq_zero] using this
        have h2 : |y (g 0) j| ≤ M := by
          rw [hM]
          exact Finset.single_le_sum (f := fun j => |y (g 0) j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
        have h3 : N ≤ g N := g.strictMono.id_le N
        have h4 : M < (N : ℤ) := by
          rw [hN]
          push_cast
          have := Int.self_le_toNat M
          linarith
        have h5 : (N : ℤ) ≤ ((g N : ℕ) : ℤ) := by exact_mod_cast h3
        have h6 : ((g N : ℕ) : ℤ) < |y (g N) j| := hj'
        rw [h1] at h6
        linarith
      · intro i
        have h := hg 0 N (Nat.zero_le _) i
        have h1 : ∑ j, A i j * y (g 0) j ≤ b i := hx _ i
        have h2 : ∑ j, A i j * y (g N) j ≤ b i := hx _ i
        have e1 : ((s (g 0) i : ℕ) : ℤ) = b i - ∑ j, A i j * y (g 0) j :=
          Int.toNat_of_nonneg (by linarith)
        have e2 : ((s (g N) i : ℕ) : ℤ) = b i - ∑ j, A i j * y (g N) j :=
          Int.toNat_of_nonneg (by linarith)
        have h' : ((s (g 0) i : ℕ) : ℤ) ≤ ((s (g N) i : ℕ) : ℤ) := by exact_mod_cast h
        have e : ∑ j, A i j * (y (g N) j - y (g 0) j)
            = ∑ j, A i j * y (g N) j - ∑ j, A i j * y (g 0) j := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        linarith
  · intro B
    refine ⟨!![1; -1], ![|B| + 1, -(|B| + 1)], fun _ => |B| + 1, fun y => ?_, ?_⟩
    · simp only [Fin.forall_fin_two, Fin.sum_univ_one]
      simp
      constructor
      · rintro ⟨h1, h2⟩
        funext j
        have : j = 0 := Subsingleton.elim _ _
        subst this
        linarith
      · rintro rfl
        simp
    · have h1 := le_abs_self B
      have h2 : (0 : ℤ) < |B| + 1 := by positivity
      rw [abs_of_pos h2]
      linarith
