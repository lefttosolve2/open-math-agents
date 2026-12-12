import OMAReductions.R_UnionClosed_union_closed_R1_H3_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `UnionClosed.union_closed.R1.H3.R2.H2.R1.H1`

We prove all three parts of the bridge:
1. For any union-closed family `A` with `∅ ∈ A`, a nonempty member, and `A.card ≤ 6`:
   the top union `U = A.biUnion id` belongs to `A`. Setting `B = (A.erase ∅).erase U`:
   - if `B.card = 0`, any `i ∈ U` hits `1 = 2 / 2` members;
   - if `B.card ≤ 2`, any `i ∈ X` for `X ∈ B` hits both `X` and `U` (`2 ≥ A.card / 2`);
   - if `B.card ∈ {3, 4}`, either two distinct members `X, Y ∈ B` share an element `i` (hitting
     `X, Y, U`, so `3 ≥ A.card / 2`), or three distinct members `X, Y, Z ∈ B` are pairwise
     disjoint, generating `2 ^ 3 = 8` distinct unions in `A`, contradicting `A.card ≤ 6`.
2. Star families: if `i` lies in every nonempty member of `A`, then `A.erase ∅ ⊆ A.filter (i ∈ ·)`,
   giving `A.card - 1 ≥ A.card / 2` since `2 ≤ A.card`.
3. Empty-set insertion monotonicity: `i ∉ ∅`, so `(insert ∅ A).filter (i ∈ ·) = A.filter (i ∈ ·)`
   while `A.card ≤ (insert ∅ A).card`.
-/

private lemma biUnion_id_mem_of_isUnionClosed {m : ℕ} {A S : Finset (Finset (Fin m))}
    (hU : UnionClosed.IsUnionClosed A) (hS : S ⊆ A) (hSne : S.Nonempty) :
    S.biUnion id ∈ A := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hSne)
  | @insert X S hXS ih =>
    by_cases hSe : S = ∅
    · subst hSe
      simpa using hS (Finset.mem_insert_self X ∅)
    · have hSne' : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      have hX : X ∈ A := hS (Finset.mem_insert_self X S)
      have hSsub : S ⊆ A := fun Y hY => hS (Finset.mem_insert_of_mem hY)
      rw [Finset.biUnion_insert]
      exact hU X hX (S.biUnion id) (ih hSsub hSne')

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R1_H3_R2_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m A hU hempty hne hcard6
    obtain ⟨X₀, hX₀A, hX₀ne⟩ := hne
    have hAne : A.Nonempty := ⟨X₀, hX₀A⟩
    let U : Finset (Fin m) := A.biUnion id
    have hUA : U ∈ A := biUnion_id_mem_of_isUnionClosed hU (Finset.Subset.refl A) hAne
    have hsubU : ∀ X ∈ A, X ⊆ U := fun X hX => Finset.subset_biUnion_of_mem id hX
    have hUne : U ≠ ∅ := by
      intro hU0
      have hsub0 : X₀ ⊆ ∅ := hU0 ▸ hsubU X₀ hX₀A
      exact hX₀ne (Finset.subset_empty.mp hsub0)
    have hU_er : U ∈ A.erase ∅ := Finset.mem_erase.mpr ⟨hUne, hUA⟩
    let B : Finset (Finset (Fin m)) := (A.erase ∅).erase U
    have hB_card : B.card + 2 = A.card := by
      have h1 : (A.erase ∅).card + 1 = A.card := Finset.card_erase_add_one hempty
      have h2 : B.card + 1 = (A.erase ∅).card := Finset.card_erase_add_one hU_er
      omega
    by_cases hB0 : B.card = 0
    · obtain ⟨i, hiU⟩ := Finset.nonempty_iff_ne_empty.mpr hUne
      refine ⟨i, ?_⟩
      have hmem : U ∈ A.filter (fun X => i ∈ X) := Finset.mem_filter.mpr ⟨hUA, hiU⟩
      have hpos : 1 ≤ (A.filter (fun X => i ∈ X)).card := Finset.card_pos.mpr ⟨U, hmem⟩
      have hA2 : A.card = 2 := by omega
      rw [hA2]
      have hposQ : (1 : ℚ) ≤ ((A.filter (fun X => i ∈ X)).card : ℚ) := by exact_mod_cast hpos
      linarith
    · by_cases hB2 : B.card ≤ 2
      · have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨X, hXB⟩ := hBne
        have hXU : X ≠ U := (Finset.mem_erase.mp hXB).1
        have hXer : X ∈ A.erase ∅ := (Finset.mem_erase.mp hXB).2
        have hXne : X ≠ ∅ := (Finset.mem_erase.mp hXer).1
        have hXA : X ∈ A := (Finset.mem_erase.mp hXer).2
        obtain ⟨i, hiX⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
        have hiU : i ∈ U := hsubU X hXA hiX
        refine ⟨i, ?_⟩
        have hsub2 : ({X, U} : Finset (Finset (Fin m))) ⊆ A.filter (fun Y => i ∈ Y) := by
          intro Y hY
          rw [Finset.mem_insert, Finset.mem_singleton] at hY
          rcases hY with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hXA, hiX⟩
          · exact Finset.mem_filter.mpr ⟨hUA, hiU⟩
        have hpair : ({X, U} : Finset (Finset (Fin m))).card = 2 := Finset.card_pair hXU
        have h2le : 2 ≤ (A.filter (fun Y => i ∈ Y)).card := hpair ▸ Finset.card_le_card hsub2
        have hA4 : (A.card : ℚ) ≤ 4 := by exact_mod_cast (by omega : A.card ≤ 4)
        have h2Q : (2 : ℚ) ≤ ((A.filter (fun Y => i ∈ Y)).card : ℚ) := by exact_mod_cast h2le
        linarith
      · by_cases hoverlap : ∃ X ∈ B, ∃ Y ∈ B, X ≠ Y ∧ ∃ i : Fin m, i ∈ X ∧ i ∈ Y
        · obtain ⟨X, hXB, Y, hYB, hXY, i, hiX, hiY⟩ := hoverlap
          have hXU : X ≠ U := (Finset.mem_erase.mp hXB).1
          have hXA : X ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hXB).2).2
          have hYU : Y ≠ U := (Finset.mem_erase.mp hYB).1
          have hYA : Y ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hYB).2).2
          have hiU : i ∈ U := hsubU X hXA hiX
          refine ⟨i, ?_⟩
          have hsub3 : ({X, Y, U} : Finset (Finset (Fin m))) ⊆ A.filter (fun Z => i ∈ Z) := by
            intro Z hZ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
            rcases hZ with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hXA, hiX⟩
            · exact Finset.mem_filter.mpr ⟨hYA, hiY⟩
            · exact Finset.mem_filter.mpr ⟨hUA, hiU⟩
          have hcard3 : ({X, Y, U} : Finset (Finset (Fin m))).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hYU]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hXY, hXU⟩
          have h3le : 3 ≤ (A.filter (fun Z => i ∈ Z)).card := hcard3 ▸ Finset.card_le_card hsub3
          have hA6 : (A.card : ℚ) ≤ 6 := by exact_mod_cast hcard6
          have h3Q : (3 : ℚ) ≤ ((A.filter (fun Z => i ∈ Z)).card : ℚ) := by exact_mod_cast h3le
          linarith
        · exfalso
          have hdisj : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∀ i : Fin m, i ∈ X → i ∉ Y := by
            intro X hXB Y hYB hXY i hiX hiY
            exact hoverlap ⟨X, hXB, Y, hYB, hXY, i, hiX, hiY⟩
          have hB3 : 3 ≤ B.card := by omega
          obtain ⟨X, hXB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          have hBX_card : (B.erase X).card + 1 = B.card := Finset.card_erase_add_one hXB
          obtain ⟨Y, hYBX⟩ := Finset.card_pos.mp (by omega : 0 < (B.erase X).card)
          have hYX : Y ≠ X := (Finset.mem_erase.mp hYBX).1
          have hYB : Y ∈ B := (Finset.mem_erase.mp hYBX).2
          have hBXY_card : ((B.erase X).erase Y).card + 1 = (B.erase X).card :=
            Finset.card_erase_add_one hYBX
          obtain ⟨Z, hZBXY⟩ := Finset.card_pos.mp (by omega : 0 < ((B.erase X).erase Y).card)
          have hZY : Z ≠ Y := (Finset.mem_erase.mp hZBXY).1
          have hZBX : Z ∈ B.erase X := (Finset.mem_erase.mp hZBXY).2
          have hZX : Z ≠ X := (Finset.mem_erase.mp hZBX).1
          have hZB : Z ∈ B := (Finset.mem_erase.mp hZBX).2
          have hXA : X ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hXB).2).2
          have hXne : X ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hXB).2).1
          have hYA : Y ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hYB).2).2
          have hYne : Y ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hYB).2).1
          have hZA : Z ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hZB).2).2
          have hZne : Z ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hZB).2).1
          obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
          obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hYne
          obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hZne
          let f : Finset (Fin 3) → Finset (Fin m) := fun I =>
            (if (0 : Fin 3) ∈ I then X else ∅) ∪
            (if (1 : Fin 3) ∈ I then Y else ∅) ∪
            (if (2 : Fin 3) ∈ I then Z else ∅)
          let P : Finset (Finset (Fin 3)) := (Finset.univ : Finset (Fin 3)).powerset
          have hP_card : P.card = 8 := by
            dsimp only [P]
            rw [Finset.card_powerset, Finset.card_fin]
            norm_num
          have hmaps : ∀ I : Finset (Fin 3), f I ∈ A := by
            intro I
            have h0 : (if (0 : Fin 3) ∈ I then X else ∅) ∈ A := by
              by_cases h : (0 : Fin 3) ∈ I
              · rw [if_pos h]; exact hXA
              · rw [if_neg h]; exact hempty
            have h1 : (if (1 : Fin 3) ∈ I then Y else ∅) ∈ A := by
              by_cases h : (1 : Fin 3) ∈ I
              · rw [if_pos h]; exact hYA
              · rw [if_neg h]; exact hempty
            have h2 : (if (2 : Fin 3) ∈ I then Z else ∅) ∈ A := by
              by_cases h : (2 : Fin 3) ∈ I
              · rw [if_pos h]; exact hZA
              · rw [if_neg h]; exact hempty
            exact hU _ (hU _ h0 _ h1) _ h2
          have hinj : Function.Injective f := by
            intro I J hIJ
            have hx_iff : ∀ K : Finset (Fin 3), x₀ ∈ f K ↔ (0 : Fin 3) ∈ K := by
              intro K
              dsimp only [f]
              simp only [Finset.mem_union]
              constructor
              · rintro ((h | h) | h)
                · by_contra h0
                  rw [if_neg h0] at h
                  exact Finset.notMem_empty x₀ h
                · split_ifs at h
                  · exact False.elim (hdisj X hXB Y hYB hYX.symm x₀ hx₀ h)
                  · exact False.elim (Finset.notMem_empty x₀ h)
                · split_ifs at h
                  · exact False.elim (hdisj X hXB Z hZB hZX.symm x₀ hx₀ h)
                  · exact False.elim (Finset.notMem_empty x₀ h)
              · intro h0
                left; left
                rw [if_pos h0]
                exact hx₀
            have hy_iff : ∀ K : Finset (Fin 3), y₀ ∈ f K ↔ (1 : Fin 3) ∈ K := by
              intro K
              dsimp only [f]
              simp only [Finset.mem_union]
              constructor
              · rintro ((h | h) | h)
                · split_ifs at h
                  · exact False.elim (hdisj Y hYB X hXB hYX y₀ hy₀ h)
                  · exact False.elim (Finset.notMem_empty y₀ h)
                · by_contra h1
                  rw [if_neg h1] at h
                  exact Finset.notMem_empty y₀ h
                · split_ifs at h
                  · exact False.elim (hdisj Y hYB Z hZB hZY.symm y₀ hy₀ h)
                  · exact False.elim (Finset.notMem_empty y₀ h)
              · intro h1
                left; right
                rw [if_pos h1]
                exact hy₀
            have hz_iff : ∀ K : Finset (Fin 3), z₀ ∈ f K ↔ (2 : Fin 3) ∈ K := by
              intro K
              dsimp only [f]
              simp only [Finset.mem_union]
              constructor
              · rintro ((h | h) | h)
                · split_ifs at h
                  · exact False.elim (hdisj Z hZB X hXB hZX z₀ hz₀ h)
                  · exact False.elim (Finset.notMem_empty z₀ h)
                · split_ifs at h
                  · exact False.elim (hdisj Z hZB Y hYB hZY z₀ hz₀ h)
                  · exact False.elim (Finset.notMem_empty z₀ h)
                · by_contra h2
                  rw [if_neg h2] at h
                  exact Finset.notMem_empty z₀ h
              · intro h2
                right
                rw [if_pos h2]
                exact hz₀
            ext k
            fin_cases k
            · change (0 : Fin 3) ∈ I ↔ (0 : Fin 3) ∈ J
              rw [← hx_iff I, ← hx_iff J, hIJ]
            · change (1 : Fin 3) ∈ I ↔ (1 : Fin 3) ∈ J
              rw [← hy_iff I, ← hy_iff J, hIJ]
            · change (2 : Fin 3) ∈ I ↔ (2 : Fin 3) ∈ J
              rw [← hz_iff I, ← hz_iff J, hIJ]
          have hsub_img : P.image f ⊆ A := by
            intro S hS
            rw [Finset.mem_image] at hS
            obtain ⟨I, _, rfl⟩ := hS
            exact hmaps I
          have h8le : 8 ≤ A.card := by
            calc 8 = P.card := hP_card.symm
              _ = (P.image f).card := (Finset.card_image_of_injective P hinj).symm
              _ ≤ A.card := Finset.card_le_card hsub_img
          omega
  · intro m A hempty hne ⟨i, hi⟩
    obtain ⟨X₀, hX₀A, hX₀ne⟩ := hne
    have hsub : A.erase ∅ ⊆ A.filter (fun X => i ∈ X) := by
      intro X hX
      rw [Finset.mem_erase] at hX
      exact Finset.mem_filter.mpr ⟨hX.2, hi X hX.2 hX.1⟩
    have her : (A.erase ∅).card + 1 = A.card := Finset.card_erase_add_one hempty
    have h2le : 2 ≤ A.card := by
      have hpos : 0 < (A.erase ∅).card := Finset.card_pos.mpr ⟨X₀, Finset.mem_erase.mpr ⟨hX₀ne, hX₀A⟩⟩
      omega
    have hcle : (A.erase ∅).card ≤ (A.filter (fun X => i ∈ X)).card := Finset.card_le_card hsub
    have hnat : A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card := by omega
    have hQ : (A.card : ℚ) ≤ 2 * ((A.filter (fun X => i ∈ X)).card : ℚ) := by exact_mod_cast hnat
    refine ⟨i, ?_⟩
    linarith
  · intro m A i hi
    have hfilt : (insert ∅ A).filter (fun X => i ∈ X) = A.filter (fun X => i ∈ X) := by
      rw [Finset.filter_insert, if_neg (Finset.notMem_empty i)]
    have hle : A.card ≤ (insert ∅ A).card := Finset.card_le_card (Finset.subset_insert ∅ A)
    have hleQ : (A.card : ℚ) ≤ ((insert ∅ A).card : ℚ) := by exact_mod_cast hle
    rw [hfilt] at hi
    linarith
