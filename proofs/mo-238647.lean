import OMAStatements.S_mo_238647
import Mathlib

theorem OMA.aux238647 (n : ℕ) (V : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : ∀ i, i.val + 1 ≤ Module.finrank ℝ (V i)) :
    ∀ m, m ≤ n → ∃ w : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, i.val < m → w i ∈ V i) ∧
      (∀ i j : Fin n, i.val < m → j.val < m → inner ℝ (w i) (w j) = if i = j then (1 : ℝ) else 0) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, fun i h => absurd h (Nat.not_lt_zero _), fun i j h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨w, hmem, horth⟩ := ih (by omega)
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range fun i : Fin m => w ⟨i, by omega⟩) with hW
    have hWm : Module.finrank ℝ W ≤ m := by
      have := finrank_range_le_card (R := ℝ) (fun i : Fin m => w ⟨i, by omega⟩)
      simpa [Set.finrank] using this
    set k : Fin n := ⟨m, by omega⟩ with hk
    have h1 := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V k) Wᗮ
    have h3 := Submodule.finrank_le (V k ⊔ Wᗮ)
    rw [finrank_euclideanSpace_fin] at h3
    have h4 := hV k
    have hne : V k ⊓ Wᗮ ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at h2
      simp only [hk] at h4
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxV : x ∈ V k := (Submodule.mem_inf.mp hx).1
    have hxW : x ∈ Wᗮ := (Submodule.mem_inf.mp hx).2
    set u := (‖x‖⁻¹ : ℝ) • x with hu
    have huV : u ∈ V k := Submodule.smul_mem _ _ hxV
    have huW : u ∈ Wᗮ := Submodule.smul_mem _ _ hxW
    have huu : inner ℝ u u = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hu, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]; norm_num
    have hwW : ∀ i : Fin n, i.val < m → w i ∈ W := by
      intro i hi
      apply Submodule.subset_span
      exact ⟨⟨i.val, hi⟩, rfl⟩
    refine ⟨Function.update w k u, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik; simpa using huV
      · rw [Function.update_of_ne hik]
        have : i.val < m := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact h
          · exact absurd (Fin.ext h) hik
        exact hmem i this
    · intro i j hi hj
      have hik' : i ≠ k → i.val < m := fun hik => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h
        · exact absurd (Fin.ext h) hik
      have hjk' : j ≠ k → j.val < m := fun hjk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h
        · exact absurd (Fin.ext h) hjk
      by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hik; subst hjk; simpa using huu
      · subst hik
        rw [Function.update_self, Function.update_of_ne hjk, if_neg (Ne.symm hjk)]
        exact Submodule.inner_left_of_mem_orthogonal (hwW j (hjk' hjk)) huW
      · subst hjk
        rw [Function.update_self, Function.update_of_ne hik, if_neg hik]
        exact Submodule.inner_right_of_mem_orthogonal (hwW i (hik' hik)) huW
      · rw [Function.update_of_ne hik, Function.update_of_ne hjk]
        exact horth i j (hik' hik) (hjk' hjk)

theorem OMA.solution : type_of% @OMA.S_mo_238647.main := by
  intro n hn V hV
  obtain ⟨w, hmem, horth⟩ := OMA.aux238647 n V hV n le_rfl
  have hon : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    exact horth i j i.isLt j.isLt
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  set b := basisOfOrthonormalOfCardEqFinrank hon hcard
  have hb : Orthonormal ℝ b := by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon
  refine ⟨b.toOrthonormalBasis hb, fun i => ?_⟩
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  exact hmem i i.isLt

