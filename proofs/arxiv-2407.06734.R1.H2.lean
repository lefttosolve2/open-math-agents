import OMAReductions.R_arxiv_2407_06734_R1
-- Step arxiv-2407.06734.R1.H2: hypothesis H2 of reduction arxiv-2407.06734.R1
-- Credit: @ehsanmok
-- Sample f along the level sets of the floor of its cumulative variation divided by ε.

open Set

theorem OMA.solution : OMA.R_arxiv_2407_06734_R1.H2 := by
  classical
  intro f hn hv ⟨R, hR⟩ ε hε
  have hfin : ∀ s : Set ℝ, eVariationOn f s ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top hv (eVariationOn.mono f (subset_univ s))
  let V : ℝ → ℝ := fun x => (eVariationOn f (Iic x)).toReal
  have hV0 : ∀ x, 0 ≤ V x := fun x => ENNReal.toReal_nonneg
  have hinc : ∀ a b, a ≤ b → |f a - f b| ≤ V b - V a := by
    intro a b hab
    have hu : eVariationOn f (Iic b) = eVariationOn f (Iic a) + eVariationOn f (Icc a b) := by
      rw [← eVariationOn.union f isGreatest_Iic (isLeast_Icc hab), Iic_union_Icc_eq_Iic hab]
    have hd := BoundedVariationOn.dist_le (hfin (Icc a b)) (left_mem_Icc.2 hab)
      (right_mem_Icc.2 hab)
    have hVb : V b = V a + (eVariationOn f (Icc a b)).toReal := by
      simp only [V]
      rw [hu, ENNReal.toReal_add (hfin _) (hfin _)]
    rw [Real.dist_eq] at hd
    linarith
  have hVmono : Monotone V := fun a b hab => by
    linarith [hinc a b hab, abs_nonneg (f a - f b)]
  let k : ℝ → ℕ := fun x => ⌊V x / ε⌋₊
  have hkmono : Monotone k := fun a b hab =>
    Nat.floor_mono (div_le_div_of_nonneg_right (hVmono hab) hε.le)
  have hclose : ∀ a b, k a = k b → |f a - f b| ≤ ε := by
    have key : ∀ a b, a ≤ b → k a = k b → |f a - f b| ≤ ε := by
      intro a b hab hk
      have h1 : (k a : ℝ) ≤ V a / ε := Nat.floor_le (div_nonneg (hV0 a) hε.le)
      have h2 : V b / ε < (k b : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← hk] at h2
      have h3 : (V b - V a) / ε < 1 := by
        rw [sub_div]
        linarith
      rw [div_lt_one hε] at h3
      linarith [hinc a b hab]
    intro a b hk
    rcases le_total a b with h | h
    · exact key a b h hk
    · rw [abs_sub_comm]
      exact key b a h hk.symm
  have hrep : ∀ j : ℕ, ∃ r : ℝ, (∀ x, k x = j → k r = j) ∧
      ((∃ x, x ∉ Icc (-R) R ∧ k x = j) → f r = 0) := by
    intro j
    by_cases h : ∃ x, x ∉ Icc (-R) R ∧ k x = j
    · obtain ⟨x, hx, hxj⟩ := h
      exact ⟨x, fun _ _ => hxj, fun _ => hR x hx⟩
    · by_cases h' : ∃ x, k x = j
      · obtain ⟨x, hxj⟩ := h'
        exact ⟨x, fun _ _ => hxj, fun h'' => absurd h'' h⟩
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h', fun h'' => absurd h'' h⟩
  choose rep hrep1 hrep2 using hrep
  let φ : ℝ → ℝ := fun x => rep (k x)
  have hkφ : ∀ x, k (φ x) = k x := fun x => hrep1 (k x) x rfl
  have hφmono : Monotone φ := by
    intro x y hxy
    by_contra hlt
    have hlt' : φ y < φ x := not_le.mp hlt
    have h1 : k (φ y) ≤ k (φ x) := hkmono hlt'.le
    rw [hkφ, hkφ] at h1
    have h2 : k x = k y := le_antisymm (hkmono hxy) h1
    apply hlt
    change rep (k x) ≤ rep (k y)
    rw [h2]
  refine ⟨f ∘ φ, fun x => hn _, ⟨R, fun x hx => hrep2 (k x) ⟨x, hx, rfl⟩⟩, ?_, ?_, ?_⟩
  · let N : ℕ := ⌊(eVariationOn f univ).toReal / ε⌋₊
    have hkN : ∀ x, k x ≤ N := fun x => Nat.floor_mono (div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hv (eVariationOn.mono f (subset_univ _))) hε.le)
    refine ⟨(Finset.range (N + 1)).image (fun j => sSup {z | k z = j}), ?_⟩
    intro x y hxy hdisj
    have hk : k x = k y := by
      by_contra hne
      have hlt : k x < k y := lt_of_le_of_ne (hkmono hxy) hne
      have hub : ∀ z ∈ {z | k z = k x}, z ≤ y := by
        intro z hz
        by_contra hzy
        have h3 := hkmono (not_le.mp hzy).le
        have hz2 : k z = k x := hz
        omega
      have hmem : sSup {z | k z = k x} ∈ Icc x y :=
        ⟨le_csSup ⟨y, hub⟩ rfl, csSup_le ⟨x, rfl⟩ hub⟩
      refine Set.disjoint_left.mp hdisj hmem ?_
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨k x, Finset.mem_range.mpr (Nat.lt_succ_of_le (hkN x)), rfl⟩
    change f (rep (k x)) = f (rep (k y))
    rw [hk]
  · exact eVariationOn.comp_le_of_monotoneOn f φ (hφmono.monotoneOn _) (mapsTo_univ _ _)
  · intro x
    exact hclose _ _ (hkφ x)
