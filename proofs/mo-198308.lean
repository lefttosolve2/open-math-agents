import OMAStatements.S_mo_198308

open Matrix

private lemma exists_lower_sol (m : ℕ) (L : Matrix (Fin m) (Fin m) ℝ)
    (htri : ∀ i j : Fin m, i < j → L i j = 0)
    (hdiag : ∀ i : Fin m, L i i ≠ 0) (b : Fin m → ℝ) :
    ∃ x : Fin m → ℝ, L *ᵥ x = b := by
  have hprefix : ∀ k : ℕ, k ≤ m → ∃ x : Fin m → ℝ, ∀ i : Fin m, i.val < k → (L *ᵥ x) i = b i := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨x0, hx0⟩ := ih (Nat.le_of_lt hk)
      let kfin : Fin m := ⟨k, hk⟩
      let s : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), L kfin j * x0 j
      let x : Fin m → ℝ := fun j => if j = kfin then (b kfin - s) / L kfin kfin else x0 j
      refine ⟨x, fun i hi => ?_⟩
      by_cases hik : i.val < k
      · have hne_k : ∀ j : Fin m, j ≤ i → j ≠ kfin := by
          intro j hj heq
          subst heq
          exact absurd (lt_of_le_of_lt hj hik) (lt_irrefl _)
        have hsum : (L *ᵥ x) i = (L *ᵥ x0) i := by
          simp only [mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ≤ i
          · simp [x, hne_k j hj]
          · have hij : i < j := lt_of_not_ge hj
            rw [htri i j hij, zero_mul, zero_mul]
        rw [hsum, hx0 i hik]
      · have hik_eq : i = kfin := Fin.ext (by dsimp [kfin]; omega)
        subst hik_eq
        have hsplit : ∑ j : Fin m, L kfin j * x j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), L kfin j * x j) +
            L kfin kfin * x kfin +
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => k < j.val), L kfin j * x j := by
          have hpart1 : ∀ j : Fin m, L kfin j * x j =
              (if j.val < k then L kfin j * x j else 0) +
              (if j = kfin then L kfin j * x j else 0) +
              (if k < j.val then L kfin j * x j else 0) := by
            intro j
            rcases lt_trichotomy j.val k with hlt | heq | hgt
            · have hne : j ≠ kfin := fun h => by subst h; exact lt_irrefl _ hlt
              simp [hlt, hne, not_lt_of_gt hlt]
            · have hjk : j = kfin := Fin.ext (by dsimp [kfin]; exact heq)
              subst hjk
              simp [kfin, lt_irrefl]
            · have hne : j ≠ kfin := fun h => by subst h; exact lt_irrefl _ hgt
              simp [hgt, hne, not_lt_of_gt hgt]
          rw [Finset.sum_congr rfl fun j _ => hpart1 j]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter]
        have hlow : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), L kfin j * x j = s := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j.val < k := (Finset.mem_filter.mp hj).2
          have hne : j ≠ kfin := fun h => by subst h; exact lt_irrefl _ hjk
          simp [x, hne]
        have hup : ∑ j ∈ Finset.univ.filter (fun j : Fin m => k < j.val), L kfin j * x j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hkj : k < j.val := (Finset.mem_filter.mp hj).2
          rw [htri kfin j hkj, zero_mul]
        have hdiag_val : L kfin kfin * x kfin = b kfin - s := by
          simp only [x, ↓reduceIte]
          exact mul_div_cancel₀ _ (hdiag kfin)
        simp only [mulVec, dotProduct]
        rw [hsplit, hlow, hup, hdiag_val]
        ring
  obtain ⟨x, hx⟩ := hprefix m (le_refl m)
  exact ⟨x, funext fun i => hx i i.isLt⟩

theorem OMA.solution : type_of% @OMA.S_mo_198308.main := by
  intro n
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun i j => if i < j then 0 else if i = j then 1 else if i.val = j.val + 1 then 1 else -1
  have hAtri : ∀ i j : Fin (n + 2), i < j → A i j = 0 := by
    intro i j hij; simp [A, hij]
  have hAdiag : ∀ i : Fin (n + 2), A i i = 1 := by
    intro i; simp [A]
  have hAsub : ∀ i j : Fin (n + 2), i.val = j.val + 1 → A i j = 1 := by
    intro i j hij
    have h1 : ¬ (i < j) := by intro h; exact absurd (Fin.lt_def.mp h) (by omega)
    have h2 : i ≠ j := fun h => by subst h; omega
    simp [A, h1, h2, hij]
  have hAlow : ∀ i j : Fin (n + 2), j.val + 1 < i.val → A i j < 0 := by
    intro i j hij
    have h1 : ¬ (i < j) := by intro h; exact absurd (Fin.lt_def.mp h) (by omega)
    have h2 : i ≠ j := fun h => by subst h; omega
    have h3 : i.val ≠ j.val + 1 := by omega
    simp [A, h1, h2, h3]
  let b : Fin (n + 2) → ℝ := fun i => if i = 0 then 1 else 0
  have hb : ∀ i, |b i| ≤ 1 := by
    intro i; by_cases hi : i = 0 <;> simp [b, hi]
  have hRtri : ∀ i j : Fin (n + 2), i < j → OMA.S_mo_198308.replacement A i j = 0 := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hsub : i.val ≠ j.val + 1 := by intro h; exact absurd (Fin.lt_def.mp hij) (by omega)
    simp [OMA.S_mo_198308.replacement, hne, hsub, hAtri i j hij]
  have hRdiag : ∀ i : Fin (n + 2), OMA.S_mo_198308.replacement A i i ≠ 0 := by
    intro i
    simp [OMA.S_mo_198308.replacement, hAdiag i]
  obtain ⟨x, hx⟩ := exists_lower_sol (n + 2) A hAtri (fun i => by rw [hAdiag]; norm_num) b
  obtain ⟨y, hy⟩ := exists_lower_sol (n + 2) (OMA.S_mo_198308.replacement A) hRtri hRdiag b
  refine ⟨A, hAtri, hAdiag, hAsub, hAlow, b, x, y, hb, hx, hy, 0, ?_⟩
  have hx0 : x 0 = 1 := by
    have h := congr_fun hx 0
    have hsum : (A *ᵥ x) 0 = x 0 := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single 0]
      · rw [hAdiag 0, one_mul]
      · intro j _ hj0
        have hjpos : (0 : Fin (n + 2)) < j := Fin.pos_of_ne_zero hj0
        rw [hAtri 0 j hjpos, zero_mul]
      · simp
    rw [hsum] at h
    simpa [b] using h
  have hy0 : y 0 = 1 / 2 := by
    have h := congr_fun hy 0
    have hsum : (OMA.S_mo_198308.replacement A *ᵥ y) 0 = 2 * y 0 := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single 0]
      · simp [OMA.S_mo_198308.replacement, hAdiag 0]
      · intro j _ hj0
        have hjpos : (0 : Fin (n + 2)) < j := Fin.pos_of_ne_zero hj0
        rw [hRtri 0 j hjpos, zero_mul]
      · simp
    rw [hsum] at h
    have hb0 : b 0 = 1 := by simp [b]
    rw [hb0] at h
    linarith
  rw [hx0, hy0]
  norm_num
