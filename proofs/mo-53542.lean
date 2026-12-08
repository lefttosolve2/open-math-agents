import OMAStatements.S_mo_53542

open OMA.S_mo_53542

theorem mo53542_abs_le_cut {n : ℕ} (A : Fin n → Fin n → ℝ) (I J : Finset (Fin n)) :
    |∑ i ∈ I, ∑ j ∈ J, A i j| ≤ cutNorm A := by
  unfold cutNorm
  exact le_csSup (Set.finite_range _).bddAbove ⟨(I, J), rfl⟩

/-- the row-constant 0/1 matrix attached to a set of rows -/
noncomputable def mo53542_rowMat {n : ℕ} (x : Finset (Fin n)) : Fin n → Fin n → ℝ :=
  fun i _ => if i ∈ x then 1 else 0

theorem mo53542_rowMat_mem {n : ℕ} (x : Finset (Fin n)) :
    ∀ i j, 0 ≤ mo53542_rowMat x i j ∧ mo53542_rowMat x i j ≤ 1 := by
  intro i j
  unfold mo53542_rowMat
  split_ifs <;> norm_num

theorem mo53542_sdiff_bound {n : ℕ} (x y : Finset (Fin n)) (B : Fin n → Fin n → ℝ) (ε : ℝ)
    (hx : cutNorm (fun i j => mo53542_rowMat x i j - B i j) ≤ ε)
    (hy : cutNorm (fun i j => mo53542_rowMat y i j - B i j) ≤ ε) :
    (n : ℝ) * ((x \ y).card : ℝ) ≤ 2 * ε := by
  have h1 := mo53542_abs_le_cut (fun i j => mo53542_rowMat x i j - B i j) (x \ y) Finset.univ
  have h2 := mo53542_abs_le_cut (fun i j => mo53542_rowMat y i j - B i j) (x \ y) Finset.univ
  have key : ∑ i ∈ x \ y, ∑ j ∈ (Finset.univ : Finset (Fin n)),
      (mo53542_rowMat x i j - B i j)
      - ∑ i ∈ x \ y, ∑ j ∈ (Finset.univ : Finset (Fin n)),
      (mo53542_rowMat y i j - B i j) = (n : ℝ) * ((x \ y).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ i ∈ x \ y, ∑ j ∈ (Finset.univ : Finset (Fin n)),
        (mo53542_rowMat x i j - B i j) - ∑ j ∈ (Finset.univ : Finset (Fin n)),
        (mo53542_rowMat y i j - B i j) = (n : ℝ) := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      rw [← Finset.sum_sub_distrib]
      simp [mo53542_rowMat, hi.1, hi.2]
    rw [Finset.sum_congr rfl this]
    simp [mul_comm]
  have hle := abs_le.mp (le_trans h1 hx)
  have hle2 := abs_le.mp (le_trans h2 hy)
  linarith [hle.1, hle.2, hle2.1, hle2.2]

theorem mo53542_ball_card (n r : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun d => d.card ≤ r)).card
      = ∑ i ∈ Finset.range (r + 1), n.choose i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun d : Finset (Fin n) => d.card)
    (t := Finset.range (r + 1))]
  · apply Finset.sum_congr rfl
    intro i hi
    have : ((Finset.univ : Finset (Finset (Fin n))).filter (fun d => d.card ≤ r)).filter
        (fun d => d.card = i) = Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
      rw [Finset.powersetCard_eq_filter]
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_univ]
      simp only [Finset.mem_range] at hi
      omega
    rw [this, Finset.card_powersetCard]
    simp
  · intro d hd
    simp at hd ⊢
    omega

theorem mo53542_fibre_card {n : ℕ} (ε : ℝ) (g : Finset (Fin n) → (Fin n → Fin n → ℝ))
    (hg : ∀ x, cutNorm (fun i j => mo53542_rowMat x i j - g x i j) ≤ ε)
    (B : Fin n → Fin n → ℝ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => g x = B)).card
      ≤ ∑ i ∈ Finset.range (⌊4 * ε / n⌋₊ + 1), n.choose i := by
  classical
  set F := (Finset.univ : Finset (Finset (Fin n))).filter (fun x => g x = B) with hF
  rcases F.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h]; simp
  · rw [← mo53542_ball_card]
    let d : Finset (Fin n) → Finset (Fin n) := fun y => (y \ x0) ∪ (x0 \ y)
    have hinj : Function.Injective d := by
      intro y y' h
      ext a
      have := congrArg (fun s => a ∈ s) h
      simp only [d, Finset.mem_union, Finset.mem_sdiff, eq_iff_iff] at this
      by_cases ha : a ∈ x0 <;> simp [ha] at this ⊢ <;> tauto
    have hmaps : ∀ y ∈ F, d y ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun d => d.card ≤ ⌊4 * ε / n⌋₊) := by
      intro y hy
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hy hx0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdc : (d y).card = (y \ x0).card + (x0 \ y).card := by
        apply Finset.card_union_of_disjoint
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_sdiff] at ha hb
        tauto
      rw [hdc]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have : (y \ x0).card = 0 := by
          apply Finset.card_eq_zero.mpr
          ext a; exact a.elim0
        have h2 : (x0 \ y).card = 0 := by
          apply Finset.card_eq_zero.mpr
          ext a; exact a.elim0
        omega
      · have e1 := mo53542_sdiff_bound y x0 B ε (hy ▸ hg y) (hx0 ▸ hg x0)
        have e2 := mo53542_sdiff_bound x0 y B ε (hx0 ▸ hg x0) (hy ▸ hg y)
        apply Nat.le_floor
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        rw [le_div_iff₀ hnr]
        push_cast
        nlinarith
    exact Finset.card_le_card_of_injOn d hmaps (hinj.injOn)

theorem OMA.solution : type_of% @OMA.S_mo_53542.main := by
  intro n ε S hS
  classical
  have hex : ∀ x : Finset (Fin n), ∃ B ∈ S,
      cutNorm (fun i j => mo53542_rowMat x i j - B i j) ≤ ε :=
    fun x => hS _ (mo53542_rowMat_mem x)
  choose g hgS hg using hex
  have h1 : (Finset.univ : Finset (Finset (Fin n))).card
      = ∑ B ∈ S, ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => g x = B)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => hgS x)
  have h2 : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by
    simp
  rw [← h2, h1]
  calc ∑ B ∈ S, ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => g x = B)).card
      ≤ ∑ _B ∈ S, ∑ i ∈ Finset.range (⌊4 * ε / n⌋₊ + 1), n.choose i :=
        Finset.sum_le_sum (fun B _ => mo53542_fibre_card ε g hg B)
    _ = S.card * ∑ i ∈ Finset.range (⌊4 * ε / n⌋₊ + 1), n.choose i := by
        simp
