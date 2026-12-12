import OMAStatements.S_mo_481106

namespace OMA.P_mo_481106

open OMA.S_mo_481106

/-! ### Basic properties of `NonArchVal` -/

private lemma val_one {K : Type} [Field K] (V : NonArchVal K) : V.val 1 = 0 := by
  have h := V.val_mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

private lemma val_neg_one {K : Type} [Field K] (V : NonArchVal K) : V.val (-1) = 0 := by
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h := V.val_mul (-1) (-1) hne hne
  rw [neg_mul_neg, mul_one, val_one] at h
  omega

private lemma val_neg {K : Type} [Field K] (V : NonArchVal K) {x : K} (hx : x ≠ 0) :
    V.val (-x) = V.val x := by
  have h := V.val_mul (-1) x (neg_ne_zero.mpr one_ne_zero) hx
  rw [neg_one_mul, val_neg_one, zero_add] at h
  exact h

private lemma val_sub {K : Type} [Field K] (V : NonArchVal K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (V.val x) (V.val y) ≤ V.val (x - y) := by
  rw [sub_eq_add_neg] at hxy ⊢
  have h := V.val_add x (-y) hx (neg_ne_zero.mpr hy) hxy
  rwa [val_neg V hy] at h

private lemma val_add_strict_left {K : Type} [Field K] (V : NonArchVal K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : V.val x < V.val y) :
    x + y ≠ 0 ∧ V.val (x + y) = V.val x := by
  have hne : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [hyx, val_neg V hx] at hlt
    omega
  refine ⟨hne, ?_⟩
  have hle1 : V.val x ≤ V.val (x + y) := by
    have h := V.val_add x y hx hy hne
    omega
  have hle2 : V.val (x + y) ≤ V.val x := by
    have hx_eq : (x + y) + (-y) = x := by ring
    have h := V.val_add (x + y) (-y) hne (neg_ne_zero.mpr hy) (by rwa [hx_eq])
    rw [hx_eq, val_neg V hy] at h
    omega
  omega

private lemma val_sub_strict_left {K : Type} [Field K] (V : NonArchVal K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : V.val x < V.val y) :
    x - y ≠ 0 ∧ V.val (x - y) = V.val x := by
  rw [sub_eq_add_neg]
  exact val_add_strict_left V hx (neg_ne_zero.mpr hy) (by rwa [val_neg V hy])

private lemma val_pow {K : Type} [Field K] (V : NonArchVal K) {x : K} (hx : x ≠ 0) :
    ∀ n : ℕ, x ^ n ≠ 0 ∧ V.val (x ^ n) = (n : ℤ) * V.val x
  | 0 => by
      simp [val_one]
  | n + 1 => by
      obtain ⟨hne, hval⟩ := val_pow V hx n
      have hmul_ne : x ^ (n + 1) ≠ 0 := by
        rw [pow_succ]
        exact mul_ne_zero hne hx
      refine ⟨hmul_ne, ?_⟩
      rw [pow_succ, V.val_mul (x ^ n) x hne hx, hval]
      push_cast
      ring

private lemma val_sum_ge {K ι : Type} [Field K] [DecidableEq ι] (V : NonArchVal K)
    (s : Finset ι) (f : ι → K) (B : ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0 → B ≤ V.val (f i)) :
    (∑ i ∈ s, f i) ≠ 0 → B ≤ V.val (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp at h
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      intro hne
      by_cases hfa : f a = 0
      · rw [hfa, zero_add] at hne ⊢
        exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hne
      · by_cases hs : ∑ i ∈ s, f i = 0
        · rw [hs, add_zero]
          exact hf a (Finset.mem_insert_self a s) hfa
        · have h1 : B ≤ V.val (f a) := hf a (Finset.mem_insert_self a s) hfa
          have h2 : B ≤ V.val (∑ i ∈ s, f i) :=
            ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hs
          have hadd := V.val_add (f a) (∑ i ∈ s, f i) hfa hs hne
          omega

private lemma val_sum_strict_min {K ι : Type} [Field K] [DecidableEq ι] (V : NonArchVal K)
    (s : Finset ι) (f : ι → K) (i₀ : ι) (hi₀ : i₀ ∈ s) (hf0 : f i₀ ≠ 0)
    (hstrict : ∀ j ∈ s, j ≠ i₀ → f j ≠ 0 → V.val (f i₀) < V.val (f j)) :
    (∑ i ∈ s, f i) ≠ 0 ∧ V.val (∑ i ∈ s, f i) = V.val (f i₀) := by
  rw [← Finset.add_sum_erase s f hi₀]
  by_cases hrest : ∑ i ∈ s.erase i₀, f i = 0
  · rw [hrest, add_zero]
    exact ⟨hf0, rfl⟩
  · have hge : V.val (f i₀) + 1 ≤ V.val (∑ i ∈ s.erase i₀, f i) := by
      refine val_sum_ge V (s.erase i₀) f (V.val (f i₀) + 1) ?_ hrest
      intro j hj hfj
      have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
      have hlt := hstrict j hjs hjne hfj
      omega
    exact val_add_strict_left V hf0 hrest (by omega)

private lemma polyEval_zero {K : Type} [CommRing K] (a : ℕ → K) (d : ℕ) :
    polyEval a d 0 = a 0 := by
  unfold polyEval
  rw [Fin.sum_univ_succ]
  have hrest : ∑ i : Fin d, a i.succ.1 * (0 : K) ^ i.succ.1 = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hpow : (0 : K) ^ (i.1 + 1) = 0 := by rw [pow_succ, mul_zero]
    change a (i.1 + 1) * (0 : K) ^ (i.1 + 1) = 0
    rw [hpow, mul_zero]
  rw [hrest, add_zero]
  simp

/-! ### Part 1: Ultrametric root-slope principle -/

private theorem part1_root_slope {K : Type} [Field K] (V : NonArchVal K)
    (a : ℕ → K) (d : ℕ) (r : K) (ha0 : a 0 = 1) (hroot : polyEval a d r = 0) :
    r ≠ 0 ∧
    ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧ a j₁.1 ≠ 0 ∧ a j₂.1 ≠ 0 ∧
      V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r = V.val (a j₂.1) + (j₂.1 : ℤ) * V.val r ∧
      (∀ j : Fin (d + 1), a j.1 ≠ 0 →
        V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r ≤ V.val (a j.1) + (j.1 : ℤ) * V.val r) := by
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, polyEval_zero, ha0] at hroot
    exact one_ne_zero hroot
  refine ⟨hr, ?_⟩
  let _ := Classical.decEq K
  let term : Fin (d + 1) → K := fun j => a j.1 * r ^ j.1
  have hterm_val : ∀ j : Fin (d + 1), a j.1 ≠ 0 →
      term j ≠ 0 ∧ V.val (term j) = V.val (a j.1) + (j.1 : ℤ) * V.val r := by
    intro j haj
    obtain ⟨hpow_ne, hpow_val⟩ := val_pow V hr j.1
    refine ⟨mul_ne_zero haj hpow_ne, ?_⟩
    dsimp only [term]
    rw [V.val_mul (a j.1) (r ^ j.1) haj hpow_ne, hpow_val]
  let S : Finset (Fin (d + 1)) := Finset.univ.filter (fun j => a j.1 ≠ 0)
  have hS_ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩⟩
    change a 0 ≠ 0
    rw [ha0]
    exact one_ne_zero
  obtain ⟨j₁, hj₁S, hj₁_min⟩ := Finset.exists_min_image S (fun j => V.val (term j)) hS_ne
  have haj₁ : a j₁.1 ≠ 0 := (Finset.mem_filter.mp hj₁S).2
  have hmin_all : ∀ j : Fin (d + 1), a j.1 ≠ 0 →
      V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r ≤ V.val (a j.1) + (j.1 : ℤ) * V.val r := by
    intro j haj
    have h1 := hj₁_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩)
    rw [(hterm_val j₁ haj₁).2, (hterm_val j haj).2] at h1
    exact h1
  have hex : ∃ j₂ : Fin (d + 1), j₂ ≠ j₁ ∧ a j₂.1 ≠ 0 ∧
      V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r = V.val (a j₂.1) + (j₂.1 : ℤ) * V.val r := by
    by_contra hno
    have hstrict : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), j ≠ j₁ →
        term j ≠ 0 → V.val (term j₁) < V.val (term j) := by
      intro j _ hne htn
      have haj : a j.1 ≠ 0 := by
        intro h0
        apply htn
        dsimp only [term]
        rw [h0, zero_mul]
      have hle := hmin_all j haj
      have hneq : V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r ≠ V.val (a j.1) + (j.1 : ℤ) * V.val r :=
        fun heq => hno ⟨j, hne, haj, heq⟩
      rw [(hterm_val j₁ haj₁).2, (hterm_val j haj).2]
      omega
    have hnz := (val_sum_strict_min V Finset.univ term j₁ (Finset.mem_univ j₁)
      (hterm_val j₁ haj₁).1 hstrict).1
    exact hnz hroot
  obtain ⟨j₂, hj₂_ne, haj₂, heq⟩ := hex
  exact ⟨j₁, j₂, hj₂_ne.symm, haj₁, haj₂, heq, hmin_all⟩

/-! ### Part 2: Complete Newton polygon theorem for split polynomials -/

private lemma polyCoeff_zero {K : Type} [CommRing K] :
    ∀ {d : ℕ} (α : Fin d → K), polyCoeff α 0 = 1
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma polyCoeff_gt {K : Type} [CommRing K] :
    ∀ {d : ℕ} (α : Fin d → K) {j : ℕ}, d < j → polyCoeff α j = 0
  | 0, _, j, hj => by
      dsimp only [polyCoeff]
      rw [if_neg (by omega)]
  | d + 1, α, j, hj => by
      dsimp only [polyCoeff]
      rw [if_neg (by omega), polyCoeff_gt (Fin.init α) (by omega),
        polyCoeff_gt (Fin.init α) (by omega), mul_zero, sub_zero]

private lemma polyEval_polyCoeff {K : Type} [CommRing K] :
    ∀ {d : ℕ} (α : Fin d → K) (x : K),
      polyEval (polyCoeff α) d x = ∏ t : Fin d, (1 - α t * x)
  | 0, α, x => by
      unfold polyEval
      simp [polyCoeff]
  | d + 1, α, x => by
      rw [Fin.prod_univ_castSucc]
      change polyEval (polyCoeff α) (d + 1) x = (∏ t : Fin d, (1 - Fin.init α t * x)) * (1 - α (Fin.last d) * x)
      rw [← polyEval_polyCoeff (Fin.init α) x]
      unfold polyEval
      have h_lhs :
          (∑ j : Fin (d + 1 + 1), polyCoeff α j.1 * x ^ j.1) =
            (∑ j : Fin (d + 1), polyCoeff (Fin.init α) j.1 * x ^ j.1) -
              (∑ j : Fin (d + 1),
                α (Fin.last d) * polyCoeff (Fin.init α) j.1 * x ^ (j.1 + 1)) := by
        rw [Fin.sum_univ_succ (n := d + 1)]
        have h0 : polyCoeff α 0 * x ^ 0 = polyCoeff (Fin.init α) 0 * x ^ 0 := by
          rw [polyCoeff_zero, polyCoeff_zero]
        have hsucc :
            (∑ i : Fin (d + 1), polyCoeff α (i.1 + 1) * x ^ (i.1 + 1)) =
              (∑ i : Fin (d + 1), polyCoeff (Fin.init α) (i.1 + 1) * x ^ (i.1 + 1)) -
                (∑ i : Fin (d + 1),
                  α (Fin.last d) * polyCoeff (Fin.init α) i.1 * x ^ (i.1 + 1)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          change (polyCoeff (Fin.init α) (i.1 + 1) -
              α (Fin.last d) * polyCoeff (Fin.init α) i.1) * x ^ (i.1 + 1) = _
          ring
        have hshift :
            polyCoeff (Fin.init α) 0 * x ^ 0 +
                ∑ i : Fin (d + 1), polyCoeff (Fin.init α) (i.1 + 1) * x ^ (i.1 + 1) =
              ∑ j : Fin (d + 1), polyCoeff (Fin.init α) j.1 * x ^ j.1 := by
          have htop : polyCoeff (Fin.init α) (d + 1) * x ^ (d + 1) = 0 := by
            rw [polyCoeff_gt (Fin.init α) (by omega), zero_mul]
          have h1 := Fin.sum_univ_succ (n := d + 1)
            (fun j : Fin (d + 1 + 1) => polyCoeff (Fin.init α) j.1 * x ^ j.1)
          have h2 := Fin.sum_univ_castSucc (n := d + 1)
            (fun j : Fin (d + 1 + 1) => polyCoeff (Fin.init α) j.1 * x ^ j.1)
          simp only [Fin.val_zero, Fin.val_succ] at h1
          simp only [Fin.val_castSucc, Fin.val_last] at h2
          rw [← h1, h2, htop, add_zero]
        change polyCoeff α 0 * x ^ 0 +
            ∑ i : Fin (d + 1), polyCoeff α (i.1 + 1) * x ^ (i.1 + 1) = _
        rw [h0, hsucc, ← add_sub_assoc, hshift]
      rw [h_lhs]
      have hfactor :
          (∑ j : Fin (d + 1), α (Fin.last d) * polyCoeff (Fin.init α) j.1 * x ^ (j.1 + 1)) =
            (∑ j : Fin (d + 1), polyCoeff (Fin.init α) j.1 * x ^ j.1) * (α (Fin.last d) * x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ]
        ring
      rw [hfactor]
      ring

private lemma prefix_sum_castSucc {d : ℕ} (w : Fin (d + 1) → ℤ) {j : ℕ} (hj : j ≤ d) :
    (∑ t : Fin (d + 1), if t.1 < j then w t else 0) =
      ∑ t : Fin d, if t.1 < j then w t.castSucc else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last d).1 < j := by
    change ¬ d < j
    omega
  rw [if_neg hlast, add_zero]
  rfl

private lemma prefix_sum_succ {d : ℕ} (w : Fin d → ℤ) {j : ℕ} (hj : j < d) :
    (∑ t : Fin d, if t.1 < j + 1 then w t else 0) =
      (∑ t : Fin d, if t.1 < j then w t else 0) + w ⟨j, hj⟩ := by
  have hsplit :
      ∀ t : Fin d,
        (if t.1 < j + 1 then w t else 0) =
          (if t.1 < j then w t else 0) + (if t = ⟨j, hj⟩ then w t else 0) := by
    intro t
    by_cases h1 : t.1 < j
    · have h2 : t.1 < j + 1 := by omega
      have h3 : t ≠ ⟨j, hj⟩ := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
      rw [if_pos h2, if_pos h1, if_neg h3, add_zero]
    · by_cases h2 : t.1 = j
      · have h3 : t = ⟨j, hj⟩ := Fin.ext h2
        rw [if_pos (by omega), if_neg h1, if_pos h3, zero_add]
      · have h3 : ¬ t.1 < j + 1 := by omega
        have h4 : t ≠ ⟨j, hj⟩ := fun heq => h2 (congrArg Fin.val heq)
        rw [if_neg h3, if_neg h1, if_neg h4, add_zero]
  calc (∑ t : Fin d, if t.1 < j + 1 then w t else 0)
      = ∑ t : Fin d, ((if t.1 < j then w t else 0) + (if t = ⟨j, hj⟩ then w t else 0)) :=
          Finset.sum_congr rfl (fun t _ => hsplit t)
    _ = (∑ t : Fin d, if t.1 < j then w t else 0) +
          ∑ t : Fin d, if t = ⟨j, hj⟩ then w t else 0 := Finset.sum_add_distrib
    _ = (∑ t : Fin d, if t.1 < j then w t else 0) + w ⟨j, hj⟩ := by simp

private lemma polyCoeff_newton_ind {K : Type} [Field K] (V : NonArchVal K) :
    ∀ {d : ℕ} (α : Fin d → K),
      (∀ t : Fin d, α t ≠ 0) →
      (∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → V.val (α t₁) ≤ V.val (α t₂)) →
      (∀ j : ℕ, j ≤ d → polyCoeff α j ≠ 0 →
        (∑ t : Fin d, if t.1 < j then V.val (α t) else 0) ≤ V.val (polyCoeff α j)) ∧
      (∀ j : ℕ, j ≤ d →
        (j = 0 ∨ j = d ∨
          ∃ (h1 : j - 1 < d) (h2 : j < d), V.val (α ⟨j - 1, h1⟩) < V.val (α ⟨j, h2⟩)) →
        polyCoeff α j ≠ 0 ∧
        V.val (polyCoeff α j) = ∑ t : Fin d, if t.1 < j then V.val (α t) else 0)
  | 0, α, _, _ => by
      refine ⟨?_, ?_⟩
      · intro j hj _
        have hj0 : j = 0 := by omega
        subst hj0
        simp [polyCoeff, val_one]
      · intro j hj _
        have hj0 : j = 0 := by omega
        subst hj0
        simp [polyCoeff, val_one]
  | d + 1, α, hne, hmono => by
      have hne' : ∀ t : Fin d, Fin.init α t ≠ 0 := fun t => hne t.castSucc
      have hmono' : ∀ t₁ t₂ : Fin d, t₁ ≤ t₂ →
          V.val (Fin.init α t₁) ≤ V.val (Fin.init α t₂) :=
        fun t₁ t₂ h => hmono t₁.castSucc t₂.castSucc h
      obtain ⟨ih_ge, ih_eq⟩ := polyCoeff_newton_ind V (Fin.init α) hne' hmono'
      have hge_all : ∀ j : ℕ, j ≤ d + 1 → polyCoeff α j ≠ 0 →
          (∑ t : Fin (d + 1), if t.1 < j then V.val (α t) else 0) ≤ V.val (polyCoeff α j) := by
        intro j hj hnz
        by_cases hj0 : j = 0
        · subst hj0
          simp [polyCoeff, val_one]
        · dsimp only [polyCoeff] at hnz ⊢
          rw [if_neg hj0] at hnz ⊢
          set p1 := polyCoeff (Fin.init α) j
          set p2 := α (Fin.last d) * polyCoeff (Fin.init α) (j - 1)
          have hp2_bound :
              polyCoeff (Fin.init α) (j - 1) ≠ 0 →
                (∑ t : Fin (d + 1), if t.1 < j then V.val (α t) else 0) ≤ V.val p2 := by
            intro hp2_nz
            have h1 := ih_ge (j - 1) (by omega) hp2_nz
            have hmul := V.val_mul (α (Fin.last d)) (polyCoeff (Fin.init α) (j - 1))
              (hne (Fin.last d)) hp2_nz
            have hstep :
                (∑ t : Fin (d + 1), if t.1 < j then V.val (α t) else 0) =
                  (∑ t : Fin (d + 1), if t.1 < j - 1 then V.val (α t) else 0) +
                    V.val (α ⟨j - 1, by omega⟩) := by
              have h := prefix_sum_succ (fun t => V.val (α t)) (j := j - 1) (by omega)
              have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)
              rwa [hj_eq] at h
            have hpref :
                (∑ t : Fin (d + 1), if t.1 < j - 1 then V.val (α t) else 0) =
                  ∑ t : Fin d, if t.1 < j - 1 then V.val (Fin.init α t) else 0 :=
              prefix_sum_castSucc (fun t => V.val (α t)) (by omega)
            have hlast_ge : V.val (α ⟨j - 1, by omega⟩) ≤ V.val (α (Fin.last d)) :=
              hmono ⟨j - 1, by omega⟩ (Fin.last d) (Fin.le_last _)
            dsimp only [p2]
            rw [hmul, hstep, hpref]
            omega
          by_cases hjtop : j = d + 1
          · have hp1_0 : p1 = 0 := polyCoeff_gt (Fin.init α) (by omega)
            rw [hp1_0, zero_sub] at hnz ⊢
            have hp2_nz : polyCoeff (Fin.init α) (j - 1) ≠ 0 := by
              intro h0
              apply hnz
              dsimp only [p2]
              rw [h0, mul_zero, neg_zero]
            have hp2_ne : p2 ≠ 0 := mul_ne_zero (hne (Fin.last d)) hp2_nz
            rw [val_neg V hp2_ne]
            exact hp2_bound hp2_nz
          · have hjle : j ≤ d := by omega
            by_cases hp1_0 : p1 = 0
            · rw [hp1_0, zero_sub] at hnz ⊢
              have hp2_nz : polyCoeff (Fin.init α) (j - 1) ≠ 0 := by
                intro h0
                apply hnz
                dsimp only [p2]
                rw [h0, mul_zero, neg_zero]
              have hp2_ne : p2 ≠ 0 := mul_ne_zero (hne (Fin.last d)) hp2_nz
              rw [val_neg V hp2_ne]
              exact hp2_bound hp2_nz
            · have hp1_bound :
                  (∑ t : Fin (d + 1), if t.1 < j then V.val (α t) else 0) ≤ V.val p1 := by
                rw [prefix_sum_castSucc (fun t => V.val (α t)) hjle]
                exact ih_ge j hjle hp1_0
              by_cases hp2_nz : polyCoeff (Fin.init α) (j - 1) = 0
              · have hp2_0 : p2 = 0 := by dsimp only [p2]; rw [hp2_nz, mul_zero]
                rw [hp2_0, sub_zero]
                exact hp1_bound
              · have hp2_ne : p2 ≠ 0 := mul_ne_zero (hne (Fin.last d)) hp2_nz
                have h2 := hp2_bound hp2_nz
                have hsub := val_sub V hp1_0 hp2_ne hnz
                omega
      refine ⟨hge_all, ?_⟩
      intro j hj hbrk
      by_cases hj0 : j = 0
      · subst hj0
        simp [polyCoeff, val_one]
      · by_cases hjtop : j = d + 1
        · subst hjtop
          dsimp only [polyCoeff]
          rw [if_neg (by omega)]
          have hp1_0 : polyCoeff (Fin.init α) (d + 1) = 0 := polyCoeff_gt (Fin.init α) (by omega)
          obtain ⟨hd_ne, hd_val⟩ := ih_eq d le_rfl (Or.inr (Or.inl rfl))
          rw [hp1_0, zero_sub, Nat.add_sub_cancel]
          have hprod_ne : α (Fin.last d) * polyCoeff (Fin.init α) d ≠ 0 :=
            mul_ne_zero (hne (Fin.last d)) hd_ne
          refine ⟨neg_ne_zero.mpr hprod_ne, ?_⟩
          rw [val_neg V hprod_ne, V.val_mul (α (Fin.last d)) (polyCoeff (Fin.init α) d)
            (hne (Fin.last d)) hd_ne, hd_val]
          rw [Fin.sum_univ_castSucc]
          have hlast_lt : (Fin.last d).1 < d + 1 := by change d < d + 1; omega
          rw [if_pos hlast_lt]
          have hinit_sum :
              (∑ t : Fin d, if t.castSucc.1 < d + 1 then V.val (α t.castSucc) else 0) =
                ∑ t : Fin d, if t.1 < d then V.val (Fin.init α t) else 0 := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have h1 : t.castSucc.1 < d + 1 := by change t.1 < d + 1; omega
            have h2 : t.1 < d := t.2
            rw [if_pos h1, if_pos h2]
            rfl
          rw [hinit_sum, add_comm]
        · have hjle : j ≤ d := by omega
          have hjump : ∃ (h1 : j - 1 < d + 1) (h2 : j < d + 1),
              V.val (α ⟨j - 1, h1⟩) < V.val (α ⟨j, h2⟩) := by
            rcases hbrk with h | h | h
            · exact (hj0 h).elim
            · exact (hjtop h).elim
            · exact h
          obtain ⟨h1, h2, hlt⟩ := hjump
          have hbrk' : j = 0 ∨ j = d ∨
              ∃ (h1' : j - 1 < d) (h2' : j < d),
                V.val (Fin.init α ⟨j - 1, h1'⟩) < V.val (Fin.init α ⟨j, h2'⟩) := by
            by_cases hjd : j = d
            · exact Or.inr (Or.inl hjd)
            · exact Or.inr (Or.inr ⟨by omega, by omega, hlt⟩)
          obtain ⟨hp1_ne, hp1_val⟩ := ih_eq j hjle hbrk'
          dsimp only [polyCoeff]
          rw [if_neg hj0]
          have hpref_j :
              (∑ t : Fin (d + 1), if t.1 < j then V.val (α t) else 0) =
                ∑ t : Fin d, if t.1 < j then V.val (Fin.init α t) else 0 :=
            prefix_sum_castSucc (fun t => V.val (α t)) hjle
          by_cases hp2_nz : polyCoeff (Fin.init α) (j - 1) = 0
          · rw [hp2_nz, mul_zero, sub_zero]
            exact ⟨hp1_ne, by rw [hp1_val, hpref_j]⟩
          · have hp2_ne : α (Fin.last d) * polyCoeff (Fin.init α) (j - 1) ≠ 0 :=
              mul_ne_zero (hne (Fin.last d)) hp2_nz
            have h2_ge := ih_ge (j - 1) (by omega) hp2_nz
            have hmul := V.val_mul (α (Fin.last d)) (polyCoeff (Fin.init α) (j - 1))
              (hne (Fin.last d)) hp2_nz
            have hstep :
                (∑ t : Fin (d + 1), if t.1 < j then V.val (α t) else 0) =
                  (∑ t : Fin (d + 1), if t.1 < j - 1 then V.val (α t) else 0) +
                    V.val (α ⟨j - 1, h1⟩) := by
              have h := prefix_sum_succ (fun t => V.val (α t)) (j := j - 1) (by omega)
              have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)
              rwa [hj_eq] at h
            have hpref_jm1 :
                (∑ t : Fin (d + 1), if t.1 < j - 1 then V.val (α t) else 0) =
                  ∑ t : Fin d, if t.1 < j - 1 then V.val (Fin.init α t) else 0 :=
              prefix_sum_castSucc (fun t => V.val (α t)) (by omega)
            have hlt_last : V.val (α ⟨j - 1, h1⟩) < V.val (α (Fin.last d)) :=
              lt_of_lt_of_le hlt (hmono ⟨j, h2⟩ (Fin.last d) (Fin.le_last _))
            have hstrict :
                V.val (polyCoeff (Fin.init α) j) <
                  V.val (α (Fin.last d) * polyCoeff (Fin.init α) (j - 1)) := by
              rw [hp1_val, ← hpref_j, hstep, hpref_jm1, hmul]
              omega
            obtain ⟨hsub_ne, hsub_val⟩ := val_sub_strict_left V hp1_ne hp2_ne hstrict
            exact ⟨hsub_ne, by rw [hsub_val, hp1_val, hpref_j]⟩

private lemma card_filter_lt_eq (d k : ℕ) (hk : k ≤ d) :
    (Finset.univ.filter (fun t : Fin d => t.1 < k)).card = k := by
  induction d with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp
  | succ d ih =>
      by_cases hkd : k = d + 1
      · subst hkd
        have hall : Finset.univ.filter (fun t : Fin (d + 1) => t.1 < d + 1) = Finset.univ := by
          ext t
          simp
        rw [hall, Finset.card_univ, Fintype.card_fin]
      · have hkle : k ≤ d := by omega
        have hcard :
            (Finset.univ.filter (fun t : Fin (d + 1) => t.1 < k)).card =
              (Finset.univ.filter (fun t : Fin d => t.1 < k)).card := by
          refine Finset.card_bij (fun t _ => ⟨t.1, by
            have := (Finset.mem_filter.mp ‹_›).2; omega⟩) ?_ ?_ ?_
          · intro t ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
          · intro t₁ _ t₂ _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro u hu
            refine ⟨u.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hu).2⟩, rfl⟩
        rw [hcard, ih hkle]

private lemma downward_filter_iff {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    (hdown : ∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → P t₂ → P t₁) :
    ∀ t : Fin d, P t ↔ t.1 < (Finset.univ.filter P).card := by
  set k := (Finset.univ.filter P).card
  have hk_le : k ≤ d := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin d)) P
    simpa [Fintype.card_fin] using this
  have hprefix : ∃ m : ℕ, m ≤ d ∧ ∀ t : Fin d, P t ↔ t.1 < m := by
    by_cases hall : ∀ t : Fin d, P t
    · exact ⟨d, le_rfl, fun t => ⟨fun _ => t.2, fun _ => hall t⟩⟩
    · have hex : ∃ n : ℕ, ∃ h : n < d, ¬ P ⟨n, h⟩ := by
        by_contra hno
        apply hall
        intro t
        by_contra hnt
        exact hno ⟨t.1, t.2, hnt⟩
      let m := Nat.find hex
      have hm_spec := Nat.find_spec hex
      obtain ⟨hm_lt, hm_not⟩ := hm_spec
      refine ⟨m, by omega, fun t => ⟨?_, ?_⟩⟩
      · intro hpt
        by_contra hge
        have hle : (⟨m, hm_lt⟩ : Fin d) ≤ t := by
          show m ≤ t.1; omega
        exact hm_not (hdown ⟨m, hm_lt⟩ t hle hpt)
      · intro ht_lt
        by_contra hnt
        have hle := Nat.find_min' hex ⟨t.2, hnt⟩
        omega
  obtain ⟨m, hm_le, hm_iff⟩ := hprefix
  have hfeq : Finset.univ.filter P = Finset.univ.filter (fun t : Fin d => t.1 < m) := by
    ext t
    simp [hm_iff t]
  have hkm : k = m := by
    dsimp only [k]
    rw [hfeq, card_filter_lt_eq d m hm_le]
  rw [hkm]
  exact hm_iff

private theorem part2_newton_polygon {K : Type} [Field K] (V : NonArchVal K)
    {d : ℕ} (α : Fin d → K)
    (hne : ∀ t : Fin d, α t ≠ 0)
    (hmono : ∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → V.val (α t₁) ≤ V.val (α t₂)) :
    (∀ x : K, polyEval (polyCoeff α) d x = ∏ t : Fin d, (1 - α t * x)) ∧
    polyCoeff α 0 = 1 ∧
    (∀ j : ℕ, j ≤ d → polyCoeff α j ≠ 0 →
      (∑ t : Fin d, if t.1 < j then V.val (α t) else 0) ≤ V.val (polyCoeff α j)) ∧
    (∀ j : ℕ, j ≤ d →
      (j = 0 ∨ j = d ∨
        ∃ (h1 : j - 1 < d) (h2 : j < d), V.val (α ⟨j - 1, h1⟩) < V.val (α ⟨j, h2⟩)) →
      polyCoeff α j ≠ 0 ∧
      V.val (polyCoeff α j) = ∑ t : Fin d, if t.1 < j then V.val (α t) else 0) ∧
    (∀ μ : ℤ,
      let j₁ : ℕ := (Finset.univ.filter (fun t : Fin d => V.val (α t) < μ)).card
      let j₂ : ℕ := (Finset.univ.filter (fun t : Fin d => V.val (α t) ≤ μ)).card
      j₁ ≤ j₂ ∧ j₂ ≤ d ∧
      j₂ - j₁ = (Finset.univ.filter (fun t : Fin d => V.val (α t) = μ)).card ∧
      polyCoeff α j₁ ≠ 0 ∧ polyCoeff α j₂ ≠ 0 ∧
      V.val (polyCoeff α j₂) - V.val (polyCoeff α j₁) = ((j₂ - j₁ : ℕ) : ℤ) * μ ∧
      (∀ j : ℕ, j ≤ d → polyCoeff α j ≠ 0 →
        V.val (polyCoeff α j₁) + ((j : ℤ) - (j₁ : ℤ)) * μ ≤ V.val (polyCoeff α j))) := by
  obtain ⟨hge, heq⟩ := polyCoeff_newton_ind V α hne hmono
  refine ⟨polyEval_polyCoeff α, polyCoeff_zero α, hge, heq, ?_⟩
  intro μ
  dsimp only
  set j₁ : ℕ := (Finset.univ.filter (fun t : Fin d => V.val (α t) < μ)).card
  set j₂ : ℕ := (Finset.univ.filter (fun t : Fin d => V.val (α t) ≤ μ)).card
  have hj₁_iff : ∀ t : Fin d, V.val (α t) < μ ↔ t.1 < j₁ :=
    downward_filter_iff (fun t : Fin d => V.val (α t) < μ) (fun t₁ t₂ h h2 =>
      lt_of_le_of_lt (hmono t₁ t₂ h) h2)
  have hj₂_iff : ∀ t : Fin d, V.val (α t) ≤ μ ↔ t.1 < j₂ :=
    downward_filter_iff (fun t : Fin d => V.val (α t) ≤ μ) (fun t₁ t₂ h h2 =>
      le_trans (hmono t₁ t₂ h) h2)
  have hj₁_le_j₂ : j₁ ≤ j₂ := by
    refine Finset.card_le_card ?_
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_of_lt (Finset.mem_filter.mp ht).2⟩
  have hj₂_le_d : j₂ ≤ d := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun t => V.val (α t) ≤ μ)
    simpa [Fintype.card_fin] using this
  have hdiff_card : j₂ - j₁ = (Finset.univ.filter (fun t : Fin d => V.val (α t) = μ)).card := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun t : Fin d => V.val (α t) < μ))
        (Finset.univ.filter (fun t : Fin d => V.val (α t) = μ)) := by
      rw [Finset.disjoint_filter]
      intro t _ h1 h2
      omega
    have hunion :
        Finset.univ.filter (fun t : Fin d => V.val (α t) ≤ μ) =
          (Finset.univ.filter (fun t : Fin d => V.val (α t) < μ)) ∪
          (Finset.univ.filter (fun t : Fin d => V.val (α t) = μ)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [← hunion] at hsum
    change j₂ = j₁ + (Finset.univ.filter (fun t : Fin d => V.val (α t) = μ)).card at hsum
    omega
  have hbrk₁ : j₁ = 0 ∨ j₁ = d ∨
      ∃ (h1 : j₁ - 1 < d) (h2 : j₁ < d), V.val (α ⟨j₁ - 1, h1⟩) < V.val (α ⟨j₁, h2⟩) := by
    by_cases h0 : j₁ = 0
    · exact Or.inl h0
    · by_cases hd : j₁ = d
      · exact Or.inr (Or.inl hd)
      · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
        have hlt : V.val (α ⟨j₁ - 1, by omega⟩) < μ := (hj₁_iff ⟨j₁ - 1, by omega⟩).mpr (by change j₁ - 1 < j₁; omega)
        have hge' : ¬ V.val (α ⟨j₁, by omega⟩) < μ := by
          intro h
          have := (hj₁_iff ⟨j₁, by omega⟩).mp h
          dsimp at this
          omega
        omega
  have hbrk₂ : j₂ = 0 ∨ j₂ = d ∨
      ∃ (h1 : j₂ - 1 < d) (h2 : j₂ < d), V.val (α ⟨j₂ - 1, h1⟩) < V.val (α ⟨j₂, h2⟩) := by
    by_cases h0 : j₂ = 0
    · exact Or.inl h0
    · by_cases hd : j₂ = d
      · exact Or.inr (Or.inl hd)
      · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
        have hle : V.val (α ⟨j₂ - 1, by omega⟩) ≤ μ := (hj₂_iff ⟨j₂ - 1, by omega⟩).mpr (by change j₂ - 1 < j₂; omega)
        have hgt : ¬ V.val (α ⟨j₂, by omega⟩) ≤ μ := by
          intro h
          have := (hj₂_iff ⟨j₂, by omega⟩).mp h
          dsimp at this
          omega
        omega
  obtain ⟨hnz₁, hval₁⟩ := heq j₁ (by omega) hbrk₁
  obtain ⟨hnz₂, hval₂⟩ := heq j₂ hj₂_le_d hbrk₂
  have hslope : V.val (polyCoeff α j₂) - V.val (polyCoeff α j₁) = ((j₂ - j₁ : ℕ) : ℤ) * μ := by
    rw [hval₂, hval₁, ← Finset.sum_sub_distrib]
    have hterm : ∀ t : Fin d,
        (if t.1 < j₂ then V.val (α t) else 0) - (if t.1 < j₁ then V.val (α t) else 0) =
          if V.val (α t) = μ then μ else 0 := by
      intro t
      by_cases h1 : t.1 < j₁
      · have h2 : t.1 < j₂ := by omega
        have hlt : V.val (α t) < μ := (hj₁_iff t).mpr h1
        rw [if_pos h2, if_pos h1, sub_self, if_neg (by omega)]
      · by_cases h2 : t.1 < j₂
        · have hle : V.val (α t) ≤ μ := (hj₂_iff t).mpr h2
          have hge' : ¬ V.val (α t) < μ := fun h => h1 ((hj₁_iff t).mp h)
          have heqμ : V.val (α t) = μ := by omega
          rw [if_pos h2, if_neg h1, sub_zero, if_pos heqμ, heqμ]
        · have hgt : ¬ V.val (α t) ≤ μ := fun h => h2 ((hj₂_iff t).mp h)
          rw [if_neg h2, if_neg h1, sub_zero, if_neg (by omega)]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, ← hdiff_card]
  have hsupp : ∀ j : ℕ, j ≤ d → polyCoeff α j ≠ 0 →
      V.val (polyCoeff α j₁) + ((j : ℤ) - (j₁ : ℤ)) * μ ≤ V.val (polyCoeff α j) := by
    intro j hj hnzj
    have hgej := hge j hj hnzj
    suffices h : (∑ t : Fin d, if t.1 < j₁ then V.val (α t) else 0) + ((j : ℤ) - (j₁ : ℤ)) * μ ≤
        ∑ t : Fin d, if t.1 < j then V.val (α t) else 0 by
      rw [hval₁]; omega
    have hcard_j : (∑ t : Fin d, if t.1 < j then μ else 0) = (j : ℤ) * μ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        card_filter_lt_eq d j hj]
    have hcard_j₁ : (∑ t : Fin d, if t.1 < j₁ then μ else 0) = (j₁ : ℤ) * μ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        card_filter_lt_eq d j₁ (by omega)]
    have hsub_sum :
        (∑ t : Fin d, if t.1 < j then V.val (α t) else 0) -
          (∑ t : Fin d, if t.1 < j₁ then V.val (α t) else 0) - ((j : ℤ) - (j₁ : ℤ)) * μ =
          ∑ t : Fin d,
            (((if t.1 < j then V.val (α t) else 0) - (if t.1 < j₁ then V.val (α t) else 0)) -
              ((if t.1 < j then μ else 0) - (if t.1 < j₁ then μ else 0))) := by
      have hmul_sub : ((j : ℤ) - (j₁ : ℤ)) * μ = (j : ℤ) * μ - (j₁ : ℤ) * μ := by ring
      rw [hmul_sub, ← hcard_j, ← hcard_j₁, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
    have hnonneg :
        (0 : ℤ) ≤ ∑ t : Fin d,
          (((if t.1 < j then V.val (α t) else 0) - (if t.1 < j₁ then V.val (α t) else 0)) -
            ((if t.1 < j then μ else 0) - (if t.1 < j₁ then μ else 0))) := by
      have hterm_nn : ∀ t : Fin d,
          (0 : ℤ) ≤ ((if t.1 < j then V.val (α t) else 0) -
              (if t.1 < j₁ then V.val (α t) else 0)) -
            ((if t.1 < j then μ else 0) - (if t.1 < j₁ then μ else 0)) := by
        intro t
        by_cases h1 : t.1 < j <;> by_cases h2 : t.1 < j₁
        · simp [h1, h2]
        · have hgeμ : ¬ V.val (α t) < μ := fun h => h2 ((hj₁_iff t).mp h)
          simp only [if_pos h1, if_neg h2, sub_zero]
          omega
        · have hltμ : V.val (α t) < μ := (hj₁_iff t).mpr h2
          simp only [if_neg h1, if_pos h2, zero_sub]
          omega
        · simp [h1, h2]
      have hgen : ∀ (s : Finset (Fin d)) (g : Fin d → ℤ),
          (∀ t ∈ s, (0 : ℤ) ≤ g t) → (0 : ℤ) ≤ ∑ t ∈ s, g t := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            have h1 := hg a (Finset.mem_insert_self a s)
            have h2 := ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))
            omega
      exact hgen Finset.univ _ (fun t _ => hterm_nn t)
    omega
  exact ⟨hj₁_le_j₂, hj₂_le_d, hdiff_card, hnz₁, hnz₂, hslope, hsupp⟩

/-! ### Part 3a: Weierstrass unit nonvanishing on the closed ball `V.val x ≥ -m` -/

private theorem part3a_unit_nonvanishing {K : Type} [Field K] (V : NonArchVal K)
    (u : ℕ → K) (m : ℤ) (hu0 : u 0 = 1)
    (hu : ∀ j : ℕ, 1 ≤ j → u j ≠ 0 → (j : ℤ) * m < V.val (u j))
    (N : ℕ) (x : K) (hx : x = 0 ∨ -m ≤ V.val x) :
    polyEval u N x ≠ 0 ∧ V.val (polyEval u N x) = 0 := by
  rcases hx with rfl | hxm
  · rw [polyEval_zero, hu0]
    exact ⟨one_ne_zero, val_one V⟩
  · by_cases hx0 : x = 0
    · rw [hx0, polyEval_zero, hu0]
      exact ⟨one_ne_zero, val_one V⟩
    · let term : Fin (N + 1) → K := fun j => u j.1 * x ^ j.1
      have h0 : term 0 = 1 := by
        dsimp only [term]
        change u 0 * x ^ 0 = 1
        rw [hu0, pow_zero, mul_one]
      have hstrict : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), j ≠ 0 →
          term j ≠ 0 → V.val (term 0) < V.val (term j) := by
        intro j _ hne htn
        have hj1 : 1 ≤ j.1 := by
          have : j.1 ≠ 0 := fun h => hne (Fin.ext h)
          omega
        have huj : u j.1 ≠ 0 := by
          intro h
          apply htn
          dsimp only [term]
          rw [h, zero_mul]
        obtain ⟨hpow_ne, hpow_val⟩ := val_pow V hx0 j.1
        have hval_j : V.val (term j) = V.val (u j.1) + (j.1 : ℤ) * V.val x := by
          dsimp only [term]
          rw [V.val_mul (u j.1) (x ^ j.1) huj hpow_ne, hpow_val]
        have huj_gt : (j.1 : ℤ) * m < V.val (u j.1) := hu j.1 hj1 huj
        have hmul_le : (j.1 : ℤ) * (-m) ≤ (j.1 : ℤ) * V.val x :=
          Int.mul_le_mul_of_nonneg_left hxm (Int.natCast_nonneg j.1)
        have hneg_mul : (j.1 : ℤ) * (-m) = -((j.1 : ℤ) * m) := by ring
        rw [h0, val_one V, hval_j]
        omega
      have hres := val_sum_strict_min V Finset.univ term 0 (Finset.mem_univ 0)
        (by rw [h0]; exact one_ne_zero) hstrict
      rw [h0, val_one V] at hres
      exact hres

/-! ### Part 3b: Characteristic-`p` inseparable witness `(1 - α X)^p` -/

private theorem part3b_char_p_witness {K : Type} [Field K] (V : NonArchVal K)
    (p : ℕ) (α : K) (_hp : 2 ≤ p) (_hchar : ∀ x : K, (p : K) * x = 0) (hα : α ≠ 0) :
    polyCoeff (fun _ : Fin p => α) 0 = 1 ∧
    polyCoeff (fun _ : Fin p => α) p ≠ 0 ∧
    V.val (polyCoeff (fun _ : Fin p => α) p) = (p : ℤ) * V.val α := by
  obtain ⟨_, h0, _, hbrk, _⟩ := part2_newton_polygon V (fun _ : Fin p => α)
    (fun _ => hα) (fun _ _ _ => le_rfl)
  obtain ⟨hnzp, hvalp⟩ := hbrk p le_rfl (Or.inr (Or.inl rfl))
  refine ⟨h0, hnzp, ?_⟩
  rw [hvalp]
  have hall : (∑ t : Fin p, if t.1 < p then V.val α else 0) = (p : ℤ) * V.val α := by
    have hcongr : (∑ t : Fin p, if t.1 < p then V.val α else 0) = ∑ _t : Fin p, V.val α :=
      Finset.sum_congr rfl (fun t _ => if_pos t.2)
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hall

end OMA.P_mo_481106

theorem OMA.solution : type_of% @OMA.S_mo_481106.main := by
  exact ⟨fun V a d r ha0 hroot => OMA.P_mo_481106.part1_root_slope V a d r ha0 hroot,
    fun V _d α hne hmono => OMA.P_mo_481106.part2_newton_polygon V α hne hmono,
    fun V u m hu0 hu N x hx => OMA.P_mo_481106.part3a_unit_nonvanishing V u m hu0 hu N x hx,
    fun V p α hp hchar hα => OMA.P_mo_481106.part3b_char_p_witness V p α hp hchar hα⟩
