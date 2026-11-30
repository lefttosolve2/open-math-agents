import OMAStatements.S_oeis_a321729

namespace OMA.P_oeis_a321729

open OMA.S_oeis_a321729

private def flip22 {k : ℕ} (M : Fin k → Fin k → Bool) (r₁ r₂ c₁ c₂ : Fin k)
    (i j : Fin k) : Bool :=
  if (i = r₁ ∧ j = c₁) ∨ (i = r₂ ∧ j = c₂) then false
  else if (i = r₁ ∧ j = c₂) ∨ (i = r₂ ∧ j = c₁) then true
  else M i j

private lemma flip22_row_card {k : ℕ} (M : Fin k → Fin k → Bool) {r₁ r₂ c₁ c₂ : Fin k}
    (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂)
    (h11 : M r₁ c₁ = true) (h22 : M r₂ c₂ = true)
    (h12 : M r₁ c₂ = false) (h21 : M r₂ c₁ = false) (i : Fin k) :
    (Finset.univ.filter (fun j => flip22 M r₁ r₂ c₁ c₂ i j = true)).card =
      (Finset.univ.filter (fun j => M i j = true)).card := by
  let S := Finset.univ.filter (fun j => M i j = true)
  let T := Finset.univ.filter (fun j => flip22 M r₁ r₂ c₁ c₂ i j = true)
  change T.card = S.card
  by_cases hi1 : i = r₁
  · subst hi1
    have hc1 : c₁ ∈ S := by simp [S, h11]
    have hc2 : c₂ ∉ S := by simp [S, h12]
    have hT : T = insert c₂ (S.erase c₁) := by
      ext j
      simp only [T, S, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, flip22]
      by_cases hj1 : j = c₁
      · subst hj1; simp [hc, hr]
      · by_cases hj2 : j = c₂
        · subst hj2; simp [hc.symm, hr]
        · simp [hj1, hj2]
    have hc2_erase : c₂ ∉ S.erase c₁ := fun h => hc2 (Finset.mem_of_mem_erase h)
    rw [hT, Finset.card_insert_of_notMem hc2_erase, Finset.card_erase_of_mem hc1]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨c₁, hc1⟩
    omega
  · by_cases hi2 : i = r₂
    · subst hi2
      have hc2 : c₂ ∈ S := by simp [S, h22]
      have hc1 : c₁ ∉ S := by simp [S, h21]
      have hT : T = insert c₁ (S.erase c₂) := by
        ext j
        simp only [T, S, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and, flip22]
        by_cases hj1 : j = c₁
        · subst hj1; simp [hc, hr.symm]
        · by_cases hj2 : j = c₂
          · subst hj2; simp [hc.symm, hr.symm]
          · simp [hj1, hj2]
      have hc1_erase : c₁ ∉ S.erase c₂ := fun h => hc1 (Finset.mem_of_mem_erase h)
      rw [hT, Finset.card_insert_of_notMem hc1_erase, Finset.card_erase_of_mem hc2]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨c₂, hc2⟩
      omega
    · congr 1
      ext j
      simp [T, S, flip22, hi1, hi2]

private lemma flip22_col_card {k : ℕ} (M : Fin k → Fin k → Bool) {r₁ r₂ c₁ c₂ : Fin k}
    (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂)
    (h11 : M r₁ c₁ = true) (h22 : M r₂ c₂ = true)
    (h12 : M r₁ c₂ = false) (h21 : M r₂ c₁ = false) (j : Fin k) :
    (Finset.univ.filter (fun i => flip22 M r₁ r₂ c₁ c₂ i j = true)).card =
      (Finset.univ.filter (fun i => M i j = true)).card := by
  have heq : ∀ i, flip22 M r₁ r₂ c₁ c₂ i j =
      flip22 (fun a b => M b a) c₁ c₂ r₁ r₂ j i := by
    intro i
    simp only [flip22]
    by_cases h1 : i = r₁ <;> by_cases h2 : i = r₂ <;> by_cases h3 : j = c₁ <;>
      by_cases h4 : j = c₂ <;> simp [h1, h2, h3, h4]
  simp_rw [heq]
  exact flip22_row_card (fun a b => M b a) hc hr h11 h22 h21 h12 j

private lemma align_zero {m : ℕ} (y : Fin (m + 1) → ℕ) (M : Fin (m + 1) → Fin (m + 1) → Bool)
    (hrow : ∀ i, (Finset.univ.filter (fun j => M i j = true)).card = y i)
    (hcol : ∀ j, (Finset.univ.filter (fun i => M i j = true)).card = y j) :
    ∃ M' : Fin (m + 1) → Fin (m + 1) → Bool,
      (∀ i, (Finset.univ.filter (fun j => M' i j = true)).card = y i) ∧
      (∀ j, (Finset.univ.filter (fun i => M' i j = true)).card = y j) ∧
      (∀ j, M' 0 j = M' j 0) := by
  suffices h : ∀ d (M : Fin (m + 1) → Fin (m + 1) → Bool),
      (Finset.univ.filter (fun j => M 0 j ≠ M j 0)).card ≤ d →
      (∀ i, (Finset.univ.filter (fun j => M i j = true)).card = y i) →
      (∀ j, (Finset.univ.filter (fun i => M i j = true)).card = y j) →
      ∃ M' : Fin (m + 1) → Fin (m + 1) → Bool,
        (∀ i, (Finset.univ.filter (fun j => M' i j = true)).card = y i) ∧
        (∀ j, (Finset.univ.filter (fun i => M' i j = true)).card = y j) ∧
        (∀ j, M' 0 j = M' j 0) from
    h _ M le_rfl hrow hcol
  intro d
  induction d with
  | zero =>
    intro M hd hr hc
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd
    refine ⟨M, hr, hc, fun j => ?_⟩
    by_contra hne
    exact hd (Finset.mem_univ j) hne
  | succ d ih =>
    intro M hd hr hc
    by_cases h0 : (Finset.univ.filter (fun j => M 0 j ≠ M j 0)).card ≤ d
    · exact ih M h0 hr hc
    · have hpos : 0 < (Finset.univ.filter (fun j => M 0 j ≠ M j 0)).card := by omega
      let B := Finset.univ.filter (fun j => M 0 j = true ∧ M j 0 = false)
      let C := Finset.univ.filter (fun j => M 0 j = false ∧ M j 0 = true)
      let D := Finset.univ.filter (fun j => M 0 j = true ∧ M j 0 = true)
      have hBC_card : B.card = C.card := by
        have hr0 : Finset.univ.filter (fun j => M 0 j = true) = B ∪ D := by
          ext j; simp only [B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases M j 0 <;> simp
        have hc0 : Finset.univ.filter (fun j => M j 0 = true) = C ∪ D := by
          ext j; simp only [C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases M 0 j <;> simp
        have hdisjB : Disjoint B D := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp [B, D] at h1 h2; simp [h1.2] at h2
        have hdisjC : Disjoint C D := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp [C, D] at h1 h2; simp [h1.1] at h2
        have h1 := congrArg Finset.card hr0
        have h2 := congrArg Finset.card hc0
        rw [Finset.card_union_of_disjoint hdisjB] at h1
        rw [Finset.card_union_of_disjoint hdisjC] at h2
        rw [hr 0] at h1
        rw [hc 0] at h2
        omega
      have hU : Finset.univ.filter (fun j => M 0 j ≠ M j 0) = B ∪ C := by
        ext j
        simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases M 0 j <;> cases M j 0 <;> simp
      have hBne : B.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hBe
        have hCe : C = ∅ := by rw [← Finset.card_eq_zero, ← hBC_card, hBe, Finset.card_empty]
        rw [hU, hBe, hCe, Finset.empty_union, Finset.card_empty] at hpos
        omega
      have hCne : C.Nonempty := by
        rw [← Finset.card_pos, ← hBC_card, Finset.card_pos]; exact hBne
      obtain ⟨b, hb⟩ := hBne
      obtain ⟨c, hc_mem⟩ := hCne
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
      have hb0 : b ≠ 0 := by intro heq; subst heq; simp [hb.1] at hb
      have hc0 : c ≠ 0 := by intro heq; subst heq; simp [hc_mem.1] at hc_mem
      have hbc : b ≠ c := by intro heq; subst heq; simp [hb.1] at hc_mem
      have hex : (∃ r, M r c = true ∧ M r b = false) ∨
          (∃ r', M b r' = true ∧ M c r' = false) := by
        by_contra hnone
        push Not at hnone
        have hsub1 : Finset.univ.filter (fun r => M r c = true) ⊂
            Finset.univ.filter (fun r => M r b = true) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r hr_mem => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_mem ⊢
            cases hrb : M r b
            · exact absurd hrb (hnone.1 r hr_mem)
            · rfl
          · have h0b : (0 : Fin (m + 1)) ∈ Finset.univ.filter (fun r => M r b = true) := by
              simp [hb.1]
            rw [← heq] at h0b
            simp [hc_mem.1] at h0b
        have hlt1 : y c < y b := by
          rw [← hc c, ← hc b]
          exact Finset.card_lt_card hsub1
        have hsub2 : Finset.univ.filter (fun r' => M b r' = true) ⊂
            Finset.univ.filter (fun r' => M c r' = true) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r' hr_mem => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_mem ⊢
            cases hcr : M c r'
            · exact absurd hcr (hnone.2 r' hr_mem)
            · rfl
          · have h0c : (0 : Fin (m + 1)) ∈ Finset.univ.filter (fun r' => M c r' = true) := by
              simp [hc_mem.2]
            rw [← heq] at h0c
            simp [hb.2] at h0c
        have hlt2 : y b < y c := by
          rw [← hr b, ← hr c]
          exact Finset.card_lt_card hsub2
        omega
      rcases hex with ⟨r, hrc, hrb⟩ | ⟨r', hbr, hcr⟩
      · have hr0 : (0 : Fin (m + 1)) ≠ r := by
          intro heq; subst heq; simp [hc_mem.1] at hrc
        let M₁ := flip22 M 0 r b c
        have hr₁ : ∀ i, (Finset.univ.filter (fun j => M₁ i j = true)).card = y i := fun i => by
          rw [flip22_row_card M hr0 hbc hb.1 hrc hc_mem.1 hrb i, hr i]
        have hc₁ : ∀ j, (Finset.univ.filter (fun i => M₁ i j = true)).card = y j := fun j => by
          rw [flip22_col_card M hr0 hbc hb.1 hrc hc_mem.1 hrb j, hc j]
        have hss : Finset.univ.filter (fun j => M₁ 0 j ≠ M₁ j 0) ⊂
            Finset.univ.filter (fun j => M 0 j ≠ M j 0) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hcol0 : M₁ j 0 = M j 0 := by simp [M₁, flip22, hb0.symm, hc0.symm]
            by_cases hjb : j = b
            · have : M₁ 0 b = false := by simp [M₁, flip22]
              rw [hjb] at hj hcol0
              rw [this, hcol0, hb.2] at hj
              exact absurd rfl hj
            · by_cases hjc : j = c
              · have : M₁ 0 c = true := by simp [M₁, flip22, hbc.symm, hr0]
                rw [hjc] at hj hcol0
                rw [this, hcol0, hc_mem.2] at hj
                exact absurd rfl hj
              · have hrow0 : M₁ 0 j = M 0 j := by simp [M₁, flip22, hjb, hjc]
                rwa [hrow0, hcol0] at hj
          · have hb_old : b ∈ Finset.univ.filter (fun j => M 0 j ≠ M j 0) := by
              simp [hb.1, hb.2]
            rw [← heq] at hb_old
            have : M₁ 0 b = M₁ b 0 := by simp [M₁, flip22, hb0.symm, hc0.symm, hb.2]
            simp [this] at hb_old
        have hlt := Finset.card_lt_card hss
        exact ih M₁ (by omega) hr₁ hc₁
      · have hr'0 : (0 : Fin (m + 1)) ≠ r' := by
          intro heq; subst heq; simp [hb.2] at hbr
        let M₁ := flip22 M c b 0 r'
        have hr₁ : ∀ i, (Finset.univ.filter (fun j => M₁ i j = true)).card = y i := fun i => by
          rw [flip22_row_card M hbc.symm hr'0 hc_mem.2 hbr hcr hb.2 i, hr i]
        have hc₁ : ∀ j, (Finset.univ.filter (fun i => M₁ i j = true)).card = y j := fun j => by
          rw [flip22_col_card M hbc.symm hr'0 hc_mem.2 hbr hcr hb.2 j, hc j]
        have hss : Finset.univ.filter (fun j => M₁ 0 j ≠ M₁ j 0) ⊂
            Finset.univ.filter (fun j => M 0 j ≠ M j 0) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hrow0 : M₁ 0 j = M 0 j := by simp [M₁, flip22, hc0.symm, hb0.symm]
            by_cases hjb : j = b
            · have : M₁ b 0 = true := by simp [M₁, flip22, hbc, hr'0]
              rw [hjb] at hj hrow0
              rw [hrow0, this, hb.1] at hj
              exact absurd rfl hj
            · by_cases hjc : j = c
              · have : M₁ c 0 = false := by simp [M₁, flip22]
                rw [hjc] at hj hrow0
                rw [hrow0, this, hc_mem.1] at hj
                exact absurd rfl hj
              · have hcol0 : M₁ j 0 = M j 0 := by simp [M₁, flip22, hjb, hjc]
                rwa [hrow0, hcol0] at hj
          · have hb_old : b ∈ Finset.univ.filter (fun j => M 0 j ≠ M j 0) := by
              simp [hb.1, hb.2]
            rw [← heq] at hb_old
            have : M₁ 0 b = M₁ b 0 := by
              simp [M₁, flip22, hb0.symm, hc0.symm, hbc, hr'0, hb.1]
            simp [this] at hb_old
        have hlt := Finset.card_lt_card hss
        exact ih M₁ (by omega) hr₁ hc₁

private lemma filter_fin_succ_card {m : ℕ} (p : Fin (m + 1) → Bool) :
    (Finset.univ.filter (fun j => p j = true)).card =
      (if p 0 = true then 1 else 0) +
        (Finset.univ.filter (fun j : Fin m => p j.succ = true)).card := by
  have hdisj :
      (0 : Fin (m + 1)) ∉ (Finset.univ.filter (fun i : Fin m => p i.succ = true)).image Fin.succ := by
    simp [Fin.succ_ne_zero]
  have hB : ((Finset.univ.filter (fun i : Fin m => p i.succ = true)).image Fin.succ).card =
      (Finset.univ.filter (fun i : Fin m => p i.succ = true)).card :=
    Finset.card_image_of_injective _ (Fin.succ_injective _)
  by_cases hp0 : p 0 = true
  · have hA : Finset.univ.filter (fun b : Fin (m + 1) => p b = true) =
        insert 0 ((Finset.univ.filter (fun i : Fin m => p i.succ = true)).image Fin.succ) := by
      ext b
      cases b using Fin.cases with
      | zero => simp [hp0, Fin.succ_ne_zero]
      | succ i => simp [Fin.succ_ne_zero]
    rw [hA, Finset.card_insert_of_notMem hdisj, hB, if_pos hp0]
    omega
  · have hA : Finset.univ.filter (fun b : Fin (m + 1) => p b = true) =
        (Finset.univ.filter (fun i : Fin m => p i.succ = true)).image Fin.succ := by
      ext b
      cases b using Fin.cases with
      | zero => simp [hp0, Fin.succ_ne_zero]
      | succ i => simp
    rw [hA, hB, if_neg hp0, zero_add]

private lemma symm_matrix_of_row_eq_col (k : ℕ) (y : Fin k → ℕ) (M : Fin k → Fin k → Bool)
    (hrow : ∀ i, (Finset.univ.filter (fun j => M i j = true)).card = y i)
    (hcol : ∀ j, (Finset.univ.filter (fun i => M i j = true)).card = y j) :
    ∃ S : Fin k → Fin k → Bool, (∀ i j, S i j = S j i) ∧
      (∀ i, (Finset.univ.filter (fun j => S i j = true)).card = y i) := by
  induction k with
  | zero =>
    exact ⟨M, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨M₁, hr₁, hc₁, hsym0⟩ := align_zero y M hrow hcol
    let y_sub : Fin m → ℕ := fun a => y a.succ - (if M₁ 0 a.succ = true then 1 else 0)
    let M_sub : Fin m → Fin m → Bool := fun a b => M₁ a.succ b.succ
    have hrow_sub : ∀ a, (Finset.univ.filter (fun b => M_sub a b = true)).card = y_sub a := by
      intro a
      have hr := hr₁ a.succ
      rw [filter_fin_succ_card, ← hsym0 a.succ] at hr
      dsimp [y_sub, M_sub]
      omega
    have hcol_sub : ∀ b, (Finset.univ.filter (fun a => M_sub a b = true)).card = y_sub b := by
      intro b
      have hc := hc₁ b.succ
      rw [filter_fin_succ_card] at hc
      dsimp [y_sub, M_sub]
      omega
    obtain ⟨S_sub, hS_sym, hS_row⟩ := ih y_sub M_sub hrow_sub hcol_sub
    let S : Fin (m + 1) → Fin (m + 1) → Bool :=
      Fin.cases (fun j => M₁ 0 j) (fun a => Fin.cases (M₁ 0 a.succ) (fun b => S_sub a b))
    refine ⟨S, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases <;> simp [S]
      | succ a =>
        cases j using Fin.cases with
        | zero => simp [S]
        | succ b => simp [S, hS_sym a b]
    · intro i
      cases i using Fin.cases with
      | zero =>
        have hset0 : Finset.univ.filter (fun j => S 0 j = true) =
            Finset.univ.filter (fun j => M₁ 0 j = true) :=
          Finset.filter_congr (fun j _ => by simp [S])
        rw [hset0, hr₁ 0]
      | succ a =>
        rw [filter_fin_succ_card]
        have hpos : (if M₁ 0 a.succ = true then 1 else 0) ≤ y a.succ := by
          have hr := hr₁ a.succ
          rw [filter_fin_succ_card, ← hsym0 a.succ] at hr
          omega
        have hrow_eq : (Finset.univ.filter (fun j : Fin m => S a.succ j.succ = true)).card =
            y_sub a := by
          have hset : Finset.univ.filter (fun j : Fin m => S a.succ j.succ = true) =
              Finset.univ.filter (fun j : Fin m => S_sub a j = true) :=
            Finset.filter_congr (fun j _ => by simp [S])
          rw [hset, hS_row a]
        have h0_eq : S a.succ 0 = M₁ 0 a.succ := by simp [S]
        rw [hrow_eq, h0_eq]
        dsimp [y_sub]
        omega

end OMA.P_oeis_a321729

open OMA.S_oeis_a321729 OMA.P_oeis_a321729 in
theorem OMA.solution : type_of% @OMA.S_oeis_a321729.main := by
  intro n
  unfold a h
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, y, hy, M, hrow, hcol⟩
    obtain ⟨S, hS_sym, hS_row⟩ := symm_matrix_of_row_eq_col k y M hrow hcol
    exact ⟨k, y, hy, S, hS_sym, hS_row⟩
  · rintro ⟨k, y, hy, M, hsym, hrow⟩
    refine ⟨k, y, hy, M, hrow, fun j => ?_⟩
    simpa [hsym] using hrow j
