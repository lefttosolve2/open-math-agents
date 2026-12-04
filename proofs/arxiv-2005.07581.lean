import OMAStatements.S_arxiv_2005_07581

open OMA.S_arxiv_2005_07581

private lemma abel_dec (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ)
    (ha_nonneg : ∀ k, L ≤ k → k ≤ R → 0 ≤ a k)
    (hb_bound : ∀ m n, L ≤ m → m ≤ n → n ≤ R → ‖∑ k ∈ Finset.Icc m n, b k‖ ≤ C)
    (ha_dec : ∀ k, L ≤ k → k + 1 ≤ R → a (k + 1) ≤ a k)
    (K1 K2 : ℤ) (hL : L ≤ K1) (hK : K1 ≤ K2) (hR : K2 ≤ R) :
    ‖∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k‖ ≤ C * a K1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, K2 = K1 + d := ⟨(K2 - K1).toNat, by omega⟩
  subst hd
  let S : ℕ → ℂ := fun j => ∑ k ∈ Finset.Icc K1 (K1 + j), b k
  have hS_bound : ∀ j : ℕ, j ≤ d → ‖S j‖ ≤ C := fun j hj =>
    hb_bound K1 (K1 + j) hL (by omega) (by omega)
  have hsum_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc K1 (K1 + (n : ℤ)), (a k : ℂ) * b k) =
        (a (K1 + n) : ℂ) * S n +
          ∑ j ∈ Finset.range n, ((a (K1 + j) - a (K1 + (j + 1 : ℕ)) : ℝ) : ℂ) * S j := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have hIcc : Finset.Icc K1 (K1 + ((n + 1 : ℕ) : ℤ)) =
          insert (K1 + ((n + 1 : ℕ) : ℤ)) (Finset.Icc K1 (K1 + (n : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : K1 + ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc K1 (K1 + (n : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      have hS_succ : S (n + 1) = S n + b (K1 + ((n + 1 : ℕ) : ℤ)) := by
        dsimp only [S]
        rw [hIcc, Finset.sum_insert hnotmem, add_comm]
      rw [hIcc, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ, hS_succ]
      push_cast
      ring
  rw [hsum_eq d]
  have hdiff_nonneg : ∀ j ∈ Finset.range d, 0 ≤ a (K1 + j) - a (K1 + (j + 1 : ℕ)) := by
    intro j hj
    have hjlt : j < d := Finset.mem_range.1 hj
    have h1 := ha_dec (K1 + j) (by omega) (by omega)
    have h2 : K1 + (j : ℤ) + 1 = K1 + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h2] at h1
    linarith
  have htel : ∀ m : ℕ, ∑ j ∈ Finset.range m, (a (K1 + j) - a (K1 + (j + 1 : ℕ))) = a K1 - a (K1 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc
    ‖(a (K1 + d) : ℂ) * S d +
        ∑ j ∈ Finset.range d, ((a (K1 + j) - a (K1 + (j + 1 : ℕ)) : ℝ) : ℂ) * S j‖
        ≤ ‖(a (K1 + d) : ℂ) * S d‖ +
            ‖∑ j ∈ Finset.range d, ((a (K1 + j) - a (K1 + (j + 1 : ℕ)) : ℝ) : ℂ) * S j‖ :=
          norm_add_le _ _
    _ ≤ a (K1 + d) * C + ∑ j ∈ Finset.range d, (a (K1 + j) - a (K1 + (j + 1 : ℕ))) * C := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg _ (by omega) hR)]
            exact mul_le_mul_of_nonneg_left (hS_bound d le_rfl) (ha_nonneg _ (by omega) hR)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            have hnn := hdiff_nonneg j hj
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hS_bound j (Finset.mem_range.1 hj).le) hnn
    _ = (a (K1 + d) + ∑ j ∈ Finset.range d, (a (K1 + j) - a (K1 + (j + 1 : ℕ)))) * C := by
          rw [← Finset.sum_mul, ← add_mul]
    _ = C * a K1 := by rw [htel d]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main := by
  intro a b C L R ha_nonneg hb_bound
  refine ⟨fun ha_dec K1 K2 hL hK hR => abel_dec a b C L R ha_nonneg hb_bound ha_dec K1 K2 hL hK hR, ?_⟩
  intro ha_inc K1 K2 hL hK hR
  have hrev := abel_dec (fun k => a (-k)) (fun k => b (-k)) C (-R) (-L)
    (fun k hk1 hk2 => ha_nonneg (-k) (by omega) (by omega))
    (fun m n hm hmn hn => by
      have hbij : ∑ k ∈ Finset.Icc m n, b (-k) = ∑ k ∈ Finset.Icc (-n) (-m), b k := by
        refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro k hk; exact ⟨-k, by simp only [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩
        · intro _ _; rfl
      rw [hbij]
      exact hb_bound (-n) (-m) (by omega) (by omega) (by omega))
    (fun k hk1 hk2 => by
      have h1 := ha_inc (-(k + 1)) (by omega) (by omega)
      have h2 : -(k + 1) + 1 = -k := by omega
      rwa [h2] at h1)
    (-K2) (-K1) (by omega) (by omega) (by omega)
  have hbij2 : ∑ k ∈ Finset.Icc (-K2) (-K1), (a (-k) : ℂ) * b (-k) =
      ∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k := by
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 _ k2 _ h; omega
    · intro k hk; exact ⟨-k, by simp only [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩
    · intro _ _; rfl
  rw [hbij2, neg_neg] at hrev
  exact hrev
