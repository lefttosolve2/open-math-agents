import OMAStatements.S_arxiv_2403_03754

open Polynomial OMA.S_arxiv_2403_03754

private noncomputable def prefProd (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℤ[X]
  | 0 => 1
  | m + 1 => prefProd n m * sigma n (m + 1)

private lemma list_prod_eq_prefProd (n : ℕ) : ∀ m : ℕ,
    ((List.range m).map (fun k => sigma n (k + 1))).prod = prefProd n m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, list_prod_eq_prefProd n m]
    rfl

private lemma prefProd_entry (n : ℕ) : ∀ m : ℕ, m < n → ∀ i j : Fin n,
    prefProd n m i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) < m then X ^ (j : ℕ) * (1 - X)
        else if (j : ℕ) = m then X ^ m
        else 0
      else if (i : ℕ) ≤ m then
        if (j : ℕ) + 1 = (i : ℕ) then 1 else 0
      else
        if i = j then 1 else 0
  | 0, _, i, j => by
    change (1 : Matrix (Fin n) (Fin n) ℤ[X]) i j = _
    rw [Matrix.one_apply]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte, Nat.not_lt_zero, pow_zero]
      by_cases hj : (j : ℕ) = 0
      · have hij : i = j := Fin.ext (hi.trans hj.symm)
        simp [hj, hij]
      · have hij : i ≠ j := fun h => hj (by rw [← h, hi])
        simp [hj, hij]
    · simp [hi]
  | m + 1, hm, i, j => by
    change (prefProd n m * sigma n (m + 1)) i j = _
    rw [Matrix.mul_apply]
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hprev := prefProd_entry n m hm' i
    let fm : Fin n := ⟨m, hm'⟩
    let fm1 : Fin n := ⟨m + 1, hm⟩
    have hsig_ne : ∀ r : Fin n, r ≠ fm → r ≠ fm1 →
        sigma n (m + 1) r j = if r = j then 1 else 0 := by
      intro r hr1 hr2
      have hr1' : (r : ℕ) ≠ m := fun h => hr1 (Fin.ext h)
      have hr2' : (r : ℕ) ≠ m + 1 := fun h => hr2 (Fin.ext h)
      unfold sigma
      by_cases hrj : r = j
      · subst hrj
        simp [hr1', hr2']
      · have hrj' : (r : ℕ) ≠ (j : ℕ) := fun h => hrj (Fin.ext h)
        simp [hr1', hr2', hrj, hrj']
    by_cases hj_m : (j : ℕ) = m
    · have hj_eq : j = fm := Fin.ext hj_m
      subst hj_eq
      have hterm : ∀ r : Fin n, prefProd n m i r * sigma n (m + 1) r fm =
          if r = fm then prefProd n m i fm * (1 - X)
          else if r = fm1 then prefProd n m i fm1
          else 0 := by
        intro r
        by_cases hr1 : r = fm
        · subst hr1
          simp [sigma, fm]
        · by_cases hr2 : r = fm1
          · subst hr2
            have hne : (m + 1 : ℕ) + 1 ≠ m + 1 := by omega
            simp [sigma, fm, fm1, hne]
          · rw [hsig_ne r hr1 hr2, if_neg hr1, mul_zero, if_neg hr1, if_neg hr2]
      have hfm_ne : fm ≠ fm1 := fun h => by have := congrArg Fin.val h; dsimp [fm, fm1] at this; omega
      have hsum2 : ∑ r : Fin n, prefProd n m i r * sigma n (m + 1) r fm =
          prefProd n m i fm * (1 - X) + prefProd n m i fm1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fm)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hfm_ne.symm, Finset.mem_univ fm1⟩)]
        have hzero : ∑ r ∈ (Finset.univ.erase fm).erase fm1, prefProd n m i r * sigma n (m + 1) r fm = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          simp only [Finset.mem_erase] at hr
          rw [hterm r, if_neg hr.2.1, if_neg hr.1]
        rw [hzero, add_zero, hterm fm, if_pos rfl, hterm fm1, if_neg hfm_ne.symm, if_pos rfl]
      rw [hsum2, hprev fm, hprev fm1]
      dsimp [fm, fm1]
      by_cases hi0 : (i : ℕ) = 0
      · simp [hi0]
      · by_cases him : (i : ℕ) ≤ m
        · have him1 : (i : ℕ) ≤ m + 1 := by omega
          have h1 : ¬ m + 1 = (i : ℕ) := by omega
          have h2 : ¬ m + 1 + 1 = (i : ℕ) := by omega
          simp [hi0, him, him1, h1, h2]
        · by_cases hi_eq : (i : ℕ) = m + 1
          · have hne1 : i ≠ ⟨m, hm'⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have heq2 : i = ⟨m + 1, hm⟩ := Fin.ext hi_eq
            simp [hi0, him, hi_eq, hne1, heq2]
          · have him1 : ¬ (i : ℕ) ≤ m + 1 := by omega
            have hne1 : i ≠ ⟨m, hm'⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : i ≠ ⟨m + 1, hm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [hi0, him, him1, hne1, hne2]
    · by_cases hj_m1 : (j : ℕ) = m + 1
      · have hj_eq : j = fm1 := Fin.ext hj_m1
        subst hj_eq
        have hsum2 : ∑ r : Fin n, prefProd n m i r * sigma n (m + 1) r fm1 =
            prefProd n m i fm * X := by
          rw [Finset.sum_eq_single fm]
          · have h1 : ¬ (m + 1 : ℕ) + 1 = m + 1 := by omega
            simp [sigma, fm, fm1, h1]
          · intro r _ hr1
            by_cases hr2 : r = fm1
            · subst hr2
              have h1 : ¬ (m + 1 : ℕ) + 1 = m + 1 := by omega
              simp [sigma, fm1, h1]
            · rw [hsig_ne r hr1 hr2, if_neg hr2, mul_zero]
          · intro h; exact absurd (Finset.mem_univ fm) h
        rw [hsum2, hprev fm]
        dsimp [fm, fm1]
        by_cases hi0 : (i : ℕ) = 0
        · simp [hi0, pow_succ]
        · by_cases him : (i : ℕ) ≤ m
          · have him1 : (i : ℕ) ≤ m + 1 := by omega
            have h1 : ¬ m + 1 = (i : ℕ) := by omega
            have h2 : ¬ m + 1 + 1 = (i : ℕ) := by omega
            simp [hi0, him, him1, h1, h2]
          · by_cases hi_eq : (i : ℕ) = m + 1
            · have hne1 : i ≠ ⟨m, hm'⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have h2 : ¬ m + 1 + 1 = (i : ℕ) := by omega
              simp [hi0, him, hi_eq, hne1, h2]
            · have him1 : ¬ (i : ℕ) ≤ m + 1 := by omega
              have hne1 : i ≠ ⟨m, hm'⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : i ≠ ⟨m + 1, hm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [hi0, him, him1, hne1, hne2]
      · have hj_ne1 : j ≠ fm := fun h => hj_m (congrArg Fin.val h)
        have hj_ne2 : j ≠ fm1 := fun h => hj_m1 (congrArg Fin.val h)
        have hsum2 : ∑ r : Fin n, prefProd n m i r * sigma n (m + 1) r j = prefProd n m i j := by
          rw [Finset.sum_eq_single j]
          · rw [hsig_ne j hj_ne1 hj_ne2, if_pos rfl, mul_one]
          · intro r _ hrj
            by_cases hr1 : r = fm
            · subst hr1
              have h1 : ¬ (m : ℕ) = m + 1 := by omega
              have h2 : ¬ (j : ℕ) + 1 = m + 1 := by omega
              have h3 : ¬ (m : ℕ) = (j : ℕ) := fun h => hj_m h.symm
              simp [sigma, fm, hj_m, hj_m1, h1, h2, h3]
            · by_cases hr2 : r = fm1
              · subst hr2
                have h1 : ¬ (m + 1 : ℕ) + 1 = m + 1 := by omega
                have h2 : ¬ (j : ℕ) + 1 = m + 1 := by omega
                have h3 : ¬ (m + 1 : ℕ) = (j : ℕ) := fun h => hj_m1 h.symm
                simp [sigma, fm1, hj_m, hj_m1, h1, h2, h3]
              · rw [hsig_ne r hr1 hr2, if_neg hrj, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum2, hprev j]
        by_cases hi0 : (i : ℕ) = 0
        · by_cases hlt : (j : ℕ) < m
          · have hlt1 : (j : ℕ) < m + 1 := by omega
            simp [hi0, hlt, hlt1]
          · have hlt1 : ¬ (j : ℕ) < m + 1 := by omega
            simp [hi0, hlt, hlt1, hj_m, hj_m1]
        · by_cases him : (i : ℕ) ≤ m
          · have him1 : (i : ℕ) ≤ m + 1 := by omega
            simp [hi0, him, him1]
          · by_cases hi_eq : (i : ℕ) = m + 1
            · have him1 : (i : ℕ) ≤ m + 1 := by omega
              have hne : i ≠ j := fun h => hj_m1 (by rw [← h, hi_eq])
              have h1 : ¬ (j : ℕ) + 1 = (i : ℕ) := by omega
              simp [hi0, him, him1, hne, h1]
            · have him1 : ¬ (i : ℕ) ≤ m + 1 := by omega
              simp [hi0, him, him1]

private lemma P_pow_entry (n : ℕ) (hn : 2 ≤ n) :
    let P := prefProd n (n - 1)
    ∀ k : ℕ, k ≤ n → ∀ i j : Fin n,
      (P ^ k) i j =
        if (i : ℕ) < k then
          X ^ (j : ℕ) * (1 - X) + if (j : ℕ) + k = n + (i : ℕ) then X ^ n else 0
        else
          if (j : ℕ) + k = (i : ℕ) then 1 else 0 := by
  intro P k
  induction k with
  | zero =>
    intro _ i j
    simp only [pow_zero, Matrix.one_apply, Nat.not_lt_zero, ↓reduceIte, add_zero]
    by_cases h : i = j
    · subst h; simp
    · have hne : (j : ℕ) ≠ (i : ℕ) := fun heq => h (Fin.ext heq.symm)
      simp [h, hne]
  | succ k ih =>
    intro hk i j
    rw [pow_succ, Matrix.mul_apply]
    have hP := prefProd_entry n (n - 1) (by omega)
    have hP0 : ∀ j' : Fin n, P ⟨0, by omega⟩ j' =
        X ^ (j' : ℕ) * (1 - X) + if (j' : ℕ) + 1 = n then X ^ n else 0 := by
      intro j'
      dsimp only [P]
      rw [hP ⟨0, by omega⟩ j']
      dsimp only
      by_cases hlt : (j' : ℕ) < n - 1
      · have hne : ¬ (j' : ℕ) + 1 = n := by omega
        simp [hlt, hne]
      · have heq : (j' : ℕ) = n - 1 := by omega
        have heq1 : (j' : ℕ) + 1 = n := by omega
        rw [if_pos rfl, if_neg hlt, if_pos heq, if_pos heq1, heq]
        have hpow : (X : ℤ[X]) ^ n = X ^ (n - 1) * X := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        rw [hpow]
        ring
    have hPr : ∀ (r : Fin n), (r : ℕ) ≠ 0 → P r j = if (j : ℕ) + 1 = (r : ℕ) then 1 else 0 := by
      intro r hr
      dsimp only [P]
      rw [hP r j]
      have hle : (r : ℕ) ≤ n - 1 := by omega
      simp [hr, hle]
    have hsum : ∑ r : Fin n, (P ^ k) i r * P r j =
        (P ^ k) i ⟨0, by omega⟩ * P ⟨0, by omega⟩ j +
          if hj : (j : ℕ) + 1 < n then (P ^ k) i ⟨(j : ℕ) + 1, hj⟩ else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
      congr 1
      by_cases hj : (j : ℕ) + 1 < n
      · rw [dif_pos hj]
        let fjp : Fin n := ⟨(j : ℕ) + 1, hj⟩
        have hfjp_mem : fjp ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n) := by
          rw [Finset.mem_erase]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp [fjp] at this; omega, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single fjp]
        · rw [hPr fjp (by dsimp [fjp]; omega), if_pos rfl, mul_one]
        · intro r hr hrf
          rw [Finset.mem_erase] at hr
          have hr0 : (r : ℕ) ≠ 0 := fun h => hr.1 (Fin.ext h)
          have hne : (j : ℕ) + 1 ≠ (r : ℕ) := fun h => hrf (Fin.ext h.symm)
          rw [hPr r hr0, if_neg hne, mul_zero]
        · intro h; exact absurd hfjp_mem h
      · rw [dif_neg hj]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_erase] at hr
        have hr0 : (r : ℕ) ≠ 0 := fun h => hr.1 (Fin.ext h)
        have hne : (j : ℕ) + 1 ≠ (r : ℕ) := by omega
        rw [hPr r hr0, if_neg hne, mul_zero]
    rw [hsum, hP0 j, ih (by omega) i ⟨0, by omega⟩]
    dsimp only
    by_cases hi_lt : (i : ℕ) < k
    · have hi_lt1 : (i : ℕ) < k + 1 := by omega
      have h0_ne : ¬ 0 + k = n + (i : ℕ) := by omega
      simp only [hi_lt, hi_lt1, ↓reduceIte, h0_ne, pow_zero, one_mul, add_zero]
      by_cases hj : (j : ℕ) + 1 < n
      · rw [dif_pos hj, ih (by omega) i ⟨(j : ℕ) + 1, hj⟩, if_pos hi_lt]
        have hj_ne : ¬ (j : ℕ) + 1 = n := by omega
        have heq_iff : ((j : ℕ) + 1 + k = n + (i : ℕ)) ↔ ((j : ℕ) + (k + 1) = n + (i : ℕ)) := by omega
        simp only [hj_ne, ↓reduceIte, add_zero, heq_iff]
        rw [pow_succ]
        ring
      · rw [dif_neg hj]
        have hj_eq : (j : ℕ) + 1 = n := by omega
        have hne : ¬ (j : ℕ) + (k + 1) = n + (i : ℕ) := by omega
        simp only [hj_eq, ↓reduceIte, hne, add_zero]
        have hpow : (X : ℤ[X]) ^ n = X ^ (j : ℕ) * X := by
          conv_lhs => rw [← hj_eq, pow_succ]
        rw [hpow]
        ring
    · by_cases hi_eq : (i : ℕ) = k
      · have hi_lt1 : (i : ℕ) < k + 1 := by omega
        have h0_eq : 0 + k = (i : ℕ) := by omega
        simp only [hi_lt, hi_lt1, h0_eq, ↓reduceIte, one_mul]
        have hsec : (if hj : (j : ℕ) + 1 < n then (P ^ k) i ⟨(j : ℕ) + 1, hj⟩ else 0) = 0 := by
          split_ifs with hj
          · rw [ih (by omega) i ⟨(j : ℕ) + 1, hj⟩, if_neg hi_lt]
            have hne : ¬ (j : ℕ) + 1 + k = (i : ℕ) := by omega
            simp [hne]
          · rfl
        rw [hsec, add_zero]
        have heq_iff : ((j : ℕ) + 1 = n) ↔ ((j : ℕ) + (k + 1) = n + (i : ℕ)) := by omega
        simp [heq_iff]
      · have hi_lt1 : ¬ (i : ℕ) < k + 1 := by omega
        have h0_ne : ¬ k = (i : ℕ) := by omega
        simp only [hi_lt, hi_lt1, h0_ne, ↓reduceIte, zero_mul, zero_add]
        by_cases hj : (j : ℕ) + 1 < n
        · rw [dif_pos hj, ih (by omega) i ⟨(j : ℕ) + 1, hj⟩, if_neg hi_lt]
          have heq_iff : ((j : ℕ) + 1 + k = (i : ℕ)) ↔ ((j : ℕ) + (k + 1) = (i : ℕ)) := by omega
          simp [heq_iff]
        · rw [dif_neg hj]
          have hne : ¬ (j : ℕ) + (k + 1) = (i : ℕ) := by omega
          simp [hne]

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754.main := by
  intro n hn i j
  unfold fullTwist
  rw [list_prod_eq_prefProd, P_pow_entry n hn n le_rfl i j]
  simp only [i.isLt, ↓reduceIte]
  by_cases hij : i = j
  · subst hij
    have heq : (i : ℕ) + n = n + (i : ℕ) := Nat.add_comm _ _
    rw [if_pos heq, if_pos rfl]
    have hgeom : (1 - (X : ℤ[X])) * ∑ m : Fin n, (X : ℤ[X]) ^ (m : ℕ) = 1 - X ^ n := by
      have hsum : ∑ m : Fin n, (X : ℤ[X]) ^ (m : ℕ) = ∑ m ∈ Finset.range n, (X : ℤ[X]) ^ m :=
        Fin.sum_univ_eq_sum_range (fun m => (X : ℤ[X]) ^ m) n
      rw [hsum]
      have h := mul_geom_sum (X : ℤ[X]) n
      linear_combination -h
    have herase : ∑ m ∈ Finset.univ.erase i, (X : ℤ[X]) ^ (m : ℕ) + X ^ (i : ℕ) =
        ∑ m : Fin n, (X : ℤ[X]) ^ (m : ℕ) :=
      Finset.sum_erase_add Finset.univ (fun m : Fin n => (X : ℤ[X]) ^ (m : ℕ)) (Finset.mem_univ i)
    linear_combination hgeom + (1 - X) * herase
  · have hne : ¬ (j : ℕ) + n = n + (i : ℕ) := by
      intro h; exact hij (Fin.ext (by omega))
    rw [if_neg hne, if_neg hij, add_zero]
