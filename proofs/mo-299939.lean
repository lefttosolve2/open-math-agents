import OMAStatements.S_mo_299939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro hA
    have hrow : ∀ i : Fin n, ∑ j : Fin n, A i j * A i j = 1 := by
      intro i
      have h := congrFun (congrFun hA i) i
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hoff : ∀ i k : Fin n, i ≠ k → ∑ j : Fin n, A i j * A k j = 0 := by
      intro i k hik
      have h := congrFun (congrFun hA i) k
      simpa [Matrix.mul_apply, Matrix.one_apply, hik] using h
    have hex : ∀ i : Fin n, ∃ j : Fin n,
        (A i j = 1 ∨ A i j = -1) ∧ ∀ l : Fin n, l ≠ j → A i l = 0 := by
      intro i
      have hne : ∃ j : Fin n, A i j ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ j : Fin n, A i j * A i j = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hall j]
        linarith [hrow i]
      obtain ⟨j, hj⟩ := hne
      have hsq_le : ∀ l : Fin n, A i l * A i l ≤ 1 := by
        intro l
        have hle : A i l * A i l ≤ ∑ m : Fin n, A i m * A i m :=
          Finset.single_le_sum (fun m _ => mul_self_nonneg (A i m)) (Finset.mem_univ l)
        linarith [hrow i]
      have hsq_one : A i j * A i j = 1 := by
        have hle := hsq_le j
        have hpos : 1 ≤ A i j * A i j := by
          have : 0 < A i j * A i j := mul_self_pos.mpr hj
          omega
        omega
      have hval : A i j = 1 ∨ A i j = -1 := by
        have hsq : A i j ^ 2 = 1 := by linarith
        exact sq_eq_one_iff.mp hsq
      refine ⟨j, hval, fun l hlj => ?_⟩
      by_contra hl
      have hl_one : 1 ≤ A i l * A i l := by
        have : 0 < A i l * A i l := mul_self_pos.mpr hl
        omega
      have hpair : ∑ m ∈ ({j, l} : Finset (Fin n)), A i m * A i m ≤
          ∑ m : Fin n, A i m * A i m :=
        Finset.sum_le_univ_sum_of_nonneg fun m => mul_self_nonneg (A i m)
      rw [Finset.sum_pair hlj.symm] at hpair
      linarith [hrow i]
    choose f hf_val hf_zero using hex
    have hf_inj : Function.Injective f := by
      intro i k hik
      by_contra hne
      have hsum := hoff i k hne
      have hsingle : ∑ j : Fin n, A i j * A k j = A i (f i) * A k (f i) := by
        refine Finset.sum_eq_single (f i) ?_ (by simp)
        intro j _ hj
        simp [hf_zero i j hj]
      rw [hsingle, hik] at hsum
      rcases hf_val i with hi | hi <;> rcases hf_val k with hk | hk <;>
        (rw [hik] at hi; rw [hi, hk] at hsum; norm_num at hsum)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, fun i => A i (f i), hf_val, fun i j => ?_⟩
    change A i j = if j = f i then A i (f i) else 0
    split_ifs with h
    · subst h; rfl
    · exact hf_zero i j h
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hA]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        rcases hε i with h | h <;> rw [h] <;> norm_num
      · have hne : σ i ≠ σ k := fun h => hik (σ.injective h)
        simp [hik, hne]
    · intro j _ hj
      simp [hj]
    · simp
