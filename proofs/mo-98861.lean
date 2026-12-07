import OMAStatements.S_mo_98861

open OMA.S_mo_98861

namespace MO98861

private def HasMonoAP {α : Type*} (k N : ℕ) (c : ℕ → α) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, c (a + i.val * d) = c a

private def HasFan {r : ℕ} (k m N : ℕ) (c : ℕ → Fin r) : Prop :=
  ∃ (a : ℕ) (d : Fin m → ℕ) (col : Fin m → Fin r),
    a < N ∧
    (∀ j, 0 < d j) ∧
    (∀ j, a + (k - 1) * d j < N) ∧
    Function.Injective col ∧
    ∀ j : Fin m, ∀ i : Fin (k - 1), c (a + (i.val + 1) * d j) = col j

private lemma vdw_of_type {α : Type*} [Fintype α] (k : ℕ)
    (hvdw : ∀ r : ℕ, 0 < r → ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ → Fin r, HasMonoAP k N c) :
    Nonempty α → ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ → α, HasMonoAP k N c := by
  intro hne
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hne
  obtain ⟨N, hN, h⟩ := hvdw (Fintype.card α) hpos
  refine ⟨N, hN, fun c => ?_⟩
  obtain ⟨a, d, hd, hlt, hcol⟩ := h (e ∘ c)
  exact ⟨a, d, hd, hlt, fun i => e.injective (hcol i)⟩

private lemma van_der_waerden (k : ℕ) (hk : 1 ≤ k) :
    ∀ r : ℕ, 0 < r → ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ → Fin r, HasMonoAP k N c := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      intro r _
      exact ⟨2, by omega, fun c => ⟨0, 1, by omega, by omega, fun i => by
        have hi : i.val = 0 := by omega
        rw [hi]⟩⟩
    have hk1 : 1 ≤ k := by omega
    by_cases hk2 : k = 1
    · subst hk2
      intro r hr
      refine ⟨r + 1, by omega, fun c => ?_⟩
      have hlt : Fintype.card (Fin r) < Fintype.card (Fin (r + 1)) := by simp
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin (r + 1) => c x.val) hlt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact ⟨i.val, j.val - i.val, by omega, by omega, fun t => by
          fin_cases t
          · simp
          · simpa [Nat.add_sub_of_le h.le] using heq.symm⟩
      · exact ⟨j.val, i.val - j.val, by omega, by omega, fun t => by
          fin_cases t
          · simp
          · simpa [Nat.add_sub_of_le h.le] using heq⟩
    have hprev := ih hk1
    have hfan : ∀ (r : ℕ), 0 < r → ∀ m : ℕ,
        ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ → Fin r, HasMonoAP (k + 1) N c ∨ HasFan (k + 1) m N c := by
      intro r hr m
      induction m with
      | zero =>
        exact ⟨1, by omega, fun _ => Or.inr ⟨0, Fin.elim0, Fin.elim0, by omega,
          fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
          fun j => Fin.elim0 j⟩⟩
      | succ m ihm =>
        obtain ⟨M, hM_pos, hM⟩ := ihm
        have : Nonempty (Fin M → Fin r) := ⟨fun _ => ⟨0, hr⟩⟩
        obtain ⟨L, hL_pos, hL⟩ := vdw_of_type (α := Fin M → Fin r) k hprev inferInstance
        refine ⟨2 * L * M, by positivity, fun c => ?_⟩
        let C : ℕ → (Fin M → Fin r) := fun b t => c ((L + b) * M + t.val)
        obtain ⟨b, D, hD_pos, hbD_lt, hC_eq⟩ := hL C
        have hD_lt_L : D < L := by
          have h1 : 1 ≤ k - 1 := by omega
          have h2 : D ≤ (k - 1) * D := Nat.le_mul_of_pos_left D h1
          omega
        let c1 : ℕ → Fin r := fun t => c ((L + b) * M + t)
        rcases hM c1 with ⟨a', d', hd'_pos, ha'd'_lt, hc1_ap⟩ |
          ⟨a', d', col', ha'_lt, hd'_pos, ha'd'_lt, hcol'_inj, hfan1⟩
        · left
          refine ⟨(L + b) * M + a', d', hd'_pos, ?_, ?_⟩
          · simp only [Nat.add_sub_cancel] at ha'd'_lt ⊢
            have hLb : L + b + 1 ≤ 2 * L := by omega
            have hmul : (L + b + 1) * M ≤ 2 * L * M := Nat.mul_le_mul_right M hLb
            linarith
          · intro i
            simpa [c1, Nat.add_assoc] using hc1_ap i
        · by_cases hhit : ∃ j0 : Fin m, c ((L + b) * M + a') = col' j0
          · left
            obtain ⟨j0, hj0⟩ := hhit
            refine ⟨(L + b) * M + a', d' j0, hd'_pos j0, ?_, ?_⟩
            · have ha'd'_j0 := ha'd'_lt j0
              simp only [Nat.add_sub_cancel] at ha'd'_j0 ⊢
              have hLb : L + b + 1 ≤ 2 * L := by omega
              have hmul : (L + b + 1) * M ≤ 2 * L * M := Nat.mul_le_mul_right M hLb
              linarith
            · intro i
              by_cases hi : i.val = 0
              · simp [hi]
              · have hi' : i.val - 1 < k := by omega
                have h := hfan1 j0 ⟨i.val - 1, hi'⟩
                have heq : i.val - 1 + 1 = i.val := by omega
                simpa [c1, heq, Nat.add_assoc, hj0] using h
          · right
            push Not at hhit
            let a_new : ℕ := (L + b - D) * M + a'
            let d_new : Fin (m + 1) → ℕ :=
              Fin.snoc (fun j : Fin m => D * M + d' j) (D * M)
            let col_new : Fin (m + 1) → Fin r :=
              Fin.snoc col' (c ((L + b) * M + a'))
            have hblock_eq : ∀ (i : Fin k) (t : Fin M),
                c ((L + b + i.val * D) * M + t.val) = c ((L + b) * M + t.val) := by
              intro i t
              have h := congrFun (hC_eq i) t
              simpa [C, Nat.add_assoc] using h
            have ha_shift : ∀ (i : Fin k),
                a_new + (i.val + 1) * (D * M) = (L + b + i.val * D) * M + a' := by
              intro i
              have h1 : (L + b - D) + (i.val + 1) * D = L + b + i.val * D := by
                rw [Nat.add_mul, one_mul]
                omega
              calc a_new + (i.val + 1) * (D * M)
                  = ((L + b - D) + (i.val + 1) * D) * M + a' := by ring
                _ = (L + b + i.val * D) * M + a' := by rw [h1]
            refine ⟨a_new, d_new, col_new, ?_, ?_, ?_, ?_, ?_⟩
            · have h1 : L + b - D + 1 ≤ 2 * L := by omega
              have h2 : (L + b - D + 1) * M ≤ 2 * L * M := Nat.mul_le_mul_right M h1
              have h3 : a_new < (L + b - D + 1) * M := by
                dsimp only [a_new]
                linarith
              exact lt_of_lt_of_le h3 h2
            · intro j
              refine Fin.lastCases ?_ ?_ j
              · simp only [d_new, Fin.snoc_last]
                exact Nat.mul_pos hD_pos hM_pos
              · intro j0
                simp only [d_new, Fin.snoc_castSucc]
                exact Nat.add_pos_left (Nat.mul_pos hD_pos hM_pos) _
            · intro j
              have hlast : L + b + (k - 1) * D + 1 ≤ 2 * L := by omega
              have hmul : (L + b + (k - 1) * D + 1) * M ≤ 2 * L * M := Nat.mul_le_mul_right M hlast
              have hstep : a_new + k * (D * M) = (L + b + (k - 1) * D) * M + a' := by
                have h := ha_shift ⟨k - 1, by omega⟩
                have hk_eq : k - 1 + 1 = k := by omega
                simpa [hk_eq] using h
              refine Fin.lastCases ?_ ?_ j
              · simp only [d_new, Fin.snoc_last, Nat.add_sub_cancel]
                linarith
              · intro j0
                simp only [d_new, Fin.snoc_castSucc, Nat.add_sub_cancel]
                have hsplit : a_new + k * (D * M + d' j0) =
                    (L + b + (k - 1) * D) * M + (a' + k * d' j0) := by
                  calc a_new + k * (D * M + d' j0)
                      = (a_new + k * (D * M)) + k * d' j0 := by ring
                    _ = (L + b + (k - 1) * D) * M + a' + k * d' j0 := by rw [hstep]
                    _ = (L + b + (k - 1) * D) * M + (a' + k * d' j0) := by ring
                rw [hsplit]
                have := ha'd'_lt j0
                simp only [Nat.add_sub_cancel] at this
                linarith
            · intro j1 j2
              refine Fin.lastCases ?_ ?_ j1
              · refine Fin.lastCases ?_ ?_ j2
                · intro _; rfl
                · intro j0 hj
                  simp only [col_new, Fin.snoc_last, Fin.snoc_castSucc] at hj
                  exact absurd hj (hhit j0)
              · intro i1
                refine Fin.lastCases ?_ ?_ j2
                · intro hj
                  simp only [col_new, Fin.snoc_last, Fin.snoc_castSucc] at hj
                  exact absurd hj.symm (hhit i1)
                · intro i2 hj
                  simp only [col_new, Fin.snoc_castSucc] at hj
                  exact congrArg Fin.castSucc (hcol'_inj hj)
            · intro j i
              refine Fin.lastCases ?_ ?_ j
              · simp only [d_new, col_new, Fin.snoc_last]
                rw [ha_shift i]
                exact hblock_eq i ⟨a', ha'_lt⟩
              · intro j0
                simp only [d_new, col_new, Fin.snoc_castSucc]
                have hsplit : a_new + (i.val + 1) * (D * M + d' j0) =
                    (L + b + i.val * D) * M + (a' + (i.val + 1) * d' j0) := by
                  calc a_new + (i.val + 1) * (D * M + d' j0)
                      = (a_new + (i.val + 1) * (D * M)) + (i.val + 1) * d' j0 := by ring
                    _ = (L + b + i.val * D) * M + a' + (i.val + 1) * d' j0 := by rw [ha_shift i]
                    _ = (L + b + i.val * D) * M + (a' + (i.val + 1) * d' j0) := by ring
                rw [hsplit]
                have ht_lt : a' + (i.val + 1) * d' j0 < M := by
                  have h1 : (i.val + 1) * d' j0 ≤ k * d' j0 :=
                    Nat.mul_le_mul_right (d' j0) (by omega)
                  have h2 := ha'd'_lt j0
                  simp only [Nat.add_sub_cancel] at h2
                  omega
                rw [hblock_eq i ⟨a' + (i.val + 1) * d' j0, ht_lt⟩]
                simpa [c1, Nat.add_assoc] using hfan1 j0 i
    intro r hr
    obtain ⟨N, hN_pos, hN⟩ := hfan r hr r
    refine ⟨N, hN_pos, fun c => ?_⟩
    rcases hN c with hap | ⟨a, d, col, ha_lt, hd_pos, had_lt, hcol_inj, hfan_col⟩
    · exact hap
    · have hsurj : Function.Surjective col := Finite.surjective_of_injective hcol_inj
      obtain ⟨j0, hj0⟩ := hsurj (c a)
      refine ⟨a, d j0, hd_pos j0, had_lt j0, fun i => ?_⟩
      by_cases hi : i.val = 0
      · simp [hi]
      · have h := hfan_col j0 ⟨i.val - 1, by omega⟩
        have heq : i.val - 1 + 1 = i.val := by omega
        rw [heq, hj0] at h
        exact h

end MO98861

theorem OMA.solution : type_of% @OMA.S_mo_98861.main := by
  intro k t hk _
  obtain ⟨W, _, hW⟩ := MO98861.van_der_waerden k hk 2 (by norm_num)
  refine ⟨W, fun N color b hno => ?_⟩
  have hN_le : N ≤ W := by
    by_contra hgt
    push Not at hgt
    let c : ℕ → Fin 2 := fun n => if color (n + 1) then 1 else 0
    obtain ⟨a, d, hd_pos, had_lt, hcol⟩ := hW c
    apply hno
    refine ⟨fun i => a + 1 + i.val * d, d, color (a + 1), ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only
      have : i.val * d < j.val * d := Nat.mul_lt_mul_of_pos_right hij hd_pos
      omega
    · intro i
      dsimp only
      refine ⟨by omega, ?_, ?_⟩
      · have hi : i.val ≤ k - 1 := by omega
        have hmul : i.val * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hi
        omega
      · have hci := hcol i
        have heq : a + i.val * d + 1 = a + 1 + i.val * d := by omega
        simp only [c, heq] at hci
        cases h1 : color (a + 1 + i.val * d) <;> cases h2 : color (a + 1) <;>
          simp [h1, h2] at hci ⊢
    · intro i j hj
      right
      have : a + 1 + j.val * d - (a + 1 + i.val * d) = d := by
        rw [hj, Nat.add_mul, one_mul]
        omega
      exact this
  calc (starts N t color b).card
      ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp
    _ ≤ W := hN_le
