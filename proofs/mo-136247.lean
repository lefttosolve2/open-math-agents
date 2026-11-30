import OMAStatements.S_mo_136247

namespace OMA.MO136247

theorem zeta_inv_conj {n : ℕ} (hn : 0 < n) {ζ : ℂ} (h : IsPrimitiveRoot ζ n) :
    ζ⁻¹ = (starRingEnd ℂ) ζ := by
  have h1 : ‖ζ‖ = 1 := h.norm'_eq_one hn.ne'
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
  simp

theorem im_zero_of_mem {α : ℂ} (hα : α.im = 0) {y : ℂ}
    (hy : y ∈ Algebra.adjoin ℤ ({α} : Set ℂ)) : y.im = 0 := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact hα
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [Complex.mul_im, hx, hy]

theorem decomp {ζ : ℂ} (hζ : ζ ≠ 0) {x : ℂ} (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) :
    ∃ a ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ),
      ∃ b ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ), x = a + b * ζ := by
  have hαR : ζ + ζ⁻¹ ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ) := Algebra.subset_adjoin (Set.mem_singleton _)
  have hsq : ζ * ζ = (ζ + ζ⁻¹) * ζ - 1 := by
    field_simp
    ring
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, by ring⟩
  | algebraMap r =>
    exact ⟨algebraMap ℤ ℂ r, Subalgebra.algebraMap_mem _ r, 0, Subalgebra.zero_mem _, by ring⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, Subalgebra.add_mem _ ha hc, b + d, Subalgebra.add_mem _ hb hd, by ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    refine ⟨a * c - b * d,
      Subalgebra.sub_mem _ (Subalgebra.mul_mem _ ha hc) (Subalgebra.mul_mem _ hb hd),
      a * d + b * c + b * d * (ζ + ζ⁻¹), ?_, ?_⟩
    · exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha hd)
        (Subalgebra.mul_mem _ hb hc)) (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hb hd) hαR)
    · linear_combination (b * d) * hsq

theorem main_thm : ∀ (n : ℕ), 0 < n → ∀ ζ : ℂ, IsPrimitiveRoot ζ n → ∀ x : ℂ,
    (x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) ∧ x.im = 0) ↔
      x ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ) := by
  intro n hn ζ h x
  have hζ0 : ζ ≠ 0 := h.ne_zero hn.ne'
  have hinv : ζ⁻¹ = (starRingEnd ℂ) ζ := zeta_inv_conj hn h
  have hαim : (ζ + ζ⁻¹).im = 0 := by
    rw [hinv, Complex.add_im, Complex.conj_im]
    ring
  constructor
  · rintro ⟨hx, hxim⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := decomp hζ0 hx
    have haim := im_zero_of_mem hαim ha
    have hbim := im_zero_of_mem hαim hb
    rw [Complex.add_im, Complex.mul_im, haim, hbim] at hxim
    have hprod : b.re * ζ.im = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hb0 | hζim
    · have hb' : b = 0 := Complex.ext hb0 hbim
      rw [hb', zero_mul, add_zero]
      exact ha
    · have hn1 : Complex.normSq ζ = 1 := by
        rw [Complex.normSq_eq_norm_sq, h.norm'_eq_one hn.ne']
        norm_num
      rw [Complex.normSq_apply, hζim] at hn1
      have hfac : (ζ.re - 1) * (ζ.re + 1) = 0 := by nlinarith
      have hζR : ζ ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ) := by
        rcases mul_eq_zero.mp hfac with h1 | h1
        · have : ζ = 1 := Complex.ext (by simp; linarith) (by simp [hζim])
          rw [this]; exact Subalgebra.one_mem _
        · have : ζ = -1 := Complex.ext (by simp; linarith) (by simp [hζim])
          rw [this]; exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)
      exact Subalgebra.add_mem _ ha (Subalgebra.mul_mem _ hb hζR)
  · intro hx
    refine ⟨?_, im_zero_of_mem hαim hx⟩
    have hpow : ζ ^ (n - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
      exact h.pow_eq_one
    have hinvmem : ζ⁻¹ ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
      rw [inv_eq_of_mul_eq_one_left hpow]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _
    have hαmem : ζ + ζ⁻¹ ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
      Subalgebra.add_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) hinvmem
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hαmem) hx

end OMA.MO136247

theorem OMA.solution : type_of% @OMA.S_mo_136247.main := by
  exact OMA.MO136247.main_thm
