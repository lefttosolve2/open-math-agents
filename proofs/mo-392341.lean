import OMAStatements.S_mo_392341

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by
  classical
  constructor
  · intro m n A b ⟨x₀, hx₀⟩
    constructor
    · rintro ⟨B, hB⟩ ⟨d, hd, hAd⟩
      obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra! h
        exact hd (funext h)
      let q := |B| + |x₀ j| + 1
      have hq : 0 ≤ q := by dsimp [q]; positivity
      let y := fun k => x₀ k + q * d k
      have hy (i : Fin m) : (∑ k, A i k * y k) ≤ b i := by
        simp only [y, mul_add, Finset.sum_add_distrib]
        simp_rw [mul_left_comm (A i _) q]
        rw [← Finset.mul_sum]
        exact (add_le_add (hx₀ i) (mul_nonpos_of_nonneg_of_nonpos hq (hAd i))).trans_eq
          (add_zero _)
      have hsmall := hB y hy j
      have hbig : q ≤ q * |d j| := by
        have hdpos : 1 ≤ |d j| := by
          have := abs_pos.mpr hj
          omega
        simpa using mul_le_mul_of_nonneg_left hdpos hq
      have htriangle : q * |d j| ≤ |y j| + |x₀ j| := by
        have heq : q * d j = y j + -x₀ j := by simp [y]
        rw [← abs_of_nonneg hq, ← abs_mul, heq]
        simpa using abs_add_le (y j) (-x₀ j)
      have hBabs := le_abs_self B
      have hdef : q = |B| + |x₀ j| + 1 := rfl
      omega
    · intro hd
      let F : Set (Fin n → ℤ) := {x | ∀ i, (∑ j, A i j * x j) ≤ b i}
      have hF : F.Finite := by
        by_contra! h
        let f := h.natEmbedding F
        let s (k : ℕ) (i : Fin m) : ℕ := (b i - ∑ j, A i j * (f k).val j).toNat
        obtain ⟨k, l, hkl, hs⟩ := wellQuasiOrdered_le s
        refine hd ⟨(f l).val - (f k).val, ?_, ?_⟩
        · intro he
          have he' : (f l).val = (f k).val := sub_eq_zero.mp he
          exact hkl.ne (f.injective (Subtype.val_injective he'.symm))
        · intro i
          have h₁ := (f k).property i
          have h₂ := (f l).property i
          have h₃ : s k i ≤ s l i := hs i
          simp only [s] at h₃
          simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          omega
      let J := hF.toFinset ×ˢ (Finset.univ : Finset (Fin n))
      refine ⟨(J.sup fun p => (p.1 p.2).natAbs : ℕ), ?_⟩
      intro x hx j
      have hm : (x, j) ∈ J := Finset.mem_product.mpr ⟨hF.mem_toFinset.mpr hx, Finset.mem_univ j⟩
      have he := Finset.le_sup (f := fun p : (Fin n → ℤ) × Fin n => (p.1 p.2).natAbs) hm
      change (x j).natAbs ≤ _ at he
      exact Int.natCast_natAbs (x j) ▸ (by exact_mod_cast he : ((x j).natAbs : ℤ) ≤ _)
  · intro B
    let x : Fin 1 → ℤ := fun _ => |B| + 1
    let a : Fin 2 → ℤ := ![1, -1]
    refine ⟨fun i _ => a i, fun i => a i * x 0, x, ?_, ?_⟩
    · intro y
      constructor
      · intro h
        have h₀ := h 0
        have h₁ := h 1
        simp [a, x] at h₀ h₁
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        dsimp [x]
        omega
      · intro h
        subst y
        simp
    · dsimp [x]
      have h := le_abs_self B
      exact lt_of_lt_of_le (by omega : B < |B| + 1) (le_abs_self _)
