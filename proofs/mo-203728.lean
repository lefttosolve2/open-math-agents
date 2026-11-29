import OMAStatements.S_mo_203728

open OMA.S_mo_203728

private lemma sum_lrm (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (lrm σ : ℚ)) =
      (n.factorial : ℚ) * ∑ k ∈ Finset.range n, (1 : ℚ) / (k + 1) := by
  have hswap : (∑ σ : Equiv.Perm (Fin n), (lrm σ : ℚ)) =
      ∑ i : Fin n, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ j : Fin n, j < i → σ i < σ j)).card : ℚ) := by
    simp_rw [lrm, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => (n.factorial : ℚ) * (1 / ((k : ℚ) + 1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j ≤ i)
  have hScard : S.card = i.1 + 1 := by
    have : S = (Finset.range (i.1 + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.le_def, Fin.ext_iff]
      exact ⟨fun h => ⟨j.1, by omega, rfl⟩, fun ⟨a, ha, hja⟩ => by omega⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
        Finset.card_attach, Finset.card_range]
  have hcount : (i.1 + 1) * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∀ j : Fin n, j < i → σ i < σ j)).card = n.factorial := by
    have hsum_j : ∑ j ∈ S, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ k ∈ S, k ≠ j → σ j < σ k)).card = n.factorial := by
      have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
        simp [Fintype.card_perm]
      rw [← hcard, ← Finset.card_biUnion]
      · congr 1; ext σ; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        obtain ⟨j, hjS, hmin⟩ := S.exists_min_image σ ⟨i, by simp [S]⟩
        exact ⟨j, hjS, fun k hk hkj => lt_of_le_of_ne (hmin k hk) (fun h => hkj (σ.injective h.symm))⟩
      · intro j1 hj1 j2 hj2 hne
        rw [Function.onFun, Finset.disjoint_left]; intro σ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have a := h1 j2 hj2 hne.symm
        have b := h2 j1 hj1 hne
        exact lt_asymm a b
    have heq : ∀ j ∈ S, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ k ∈ S, k ≠ j → σ j < σ k)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          ∀ k : Fin n, k < i → σ i < σ k)).card := by
      intro j hj
      refine Finset.card_bij (fun σ _ => σ * Equiv.swap i j) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        intro k hk
        have hkS : Equiv.swap i j k ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_cases hkj : k = j
          · subst hkj; simp
          · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hk) hkj]; exact hk.le
        have hkne : Equiv.swap i j k ≠ j := by
          intro h
          have : k = i := by simpa using congrArg (Equiv.swap i j) h
          exact ne_of_lt hk this
        simpa [Equiv.Perm.mul_apply] using hσ (Equiv.swap i j k) hkS hkne
      · intro σ1 _ σ2 _ h; exact mul_right_cancel h
      · intro τ hτ
        refine ⟨τ * Equiv.swap i j, ?_, by simp [mul_assoc]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        intro k hk hkj
        have hlt : Equiv.swap i j k < i := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          by_cases hki : k = i
          · subst hki; rw [Equiv.swap_apply_left]; exact lt_of_le_of_ne (by simpa [S] using hj) hkj.symm
          · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; exact lt_of_le_of_ne hk hki
        simpa [Equiv.Perm.mul_apply] using hτ (Equiv.swap i j k) hlt
    rw [Finset.sum_congr rfl heq, Finset.sum_const, hScard, smul_eq_mul] at hsum_j
    exact hsum_j
  have hq : (((i.1 : ℚ) + 1) * ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∀ j : Fin n, j < i → σ i < σ j)).card : ℚ)) = (n.factorial : ℚ) := by
    exact_mod_cast hcount
  have hi0 : (i.1 : ℚ) + 1 ≠ 0 := by positivity
  rw [mul_one_div, eq_div_iff hi0, mul_comm]; exact hq

theorem OMA.solution : type_of% @OMA.S_mo_203728.main :=
  fun n _ _ => sum_lrm n
