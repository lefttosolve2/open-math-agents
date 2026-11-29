import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2

/-! A three-color averaging argument for the lines through each center. -/

open Finset
open scoped Classical

private lemma card_colorings_rainbow {A F : Finset ℝ} (hFA : F ⊆ A) (hF3 : F.card = 3) :
    9 * ((Finset.univ : Finset (A → Fin 3)).filter (fun χ =>
      ∀ i : Fin 3, (F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)).card = 1)).card =
      2 * 3 ^ A.card := by
  -- Biject good colorings with (bijections F ≃ Fin 3) × ((A \ F) → Fin 3)
  let Good := (Finset.univ : Finset (A → Fin 3)).filter (fun χ =>
    ∀ i : Fin 3, (F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)).card = 1)
  let R := A \ F
  let BijF := (Finset.univ : Finset (F → Fin 3)).filter Function.Bijective
  let Rest := (Finset.univ : Finset (R → Fin 3))
  have hBij_card : BijF.card = 6 := by
    have heq : BijF.card = Fintype.card (F ≃ Fin 3) := by
      refine Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ _ f₂ _ h; funext x; exact congrFun (congrArg DFunLike.coe h) x
      · intro e _
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩, by ext x; rfl⟩
    have eF : F ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hF3])
    rw [heq, Fintype.card_congr (Equiv.equivCongr eF (Equiv.refl (Fin 3))), Fintype.card_perm]
    simp [Nat.factorial]
  have hRest_card : Rest.card = 3 ^ (A.card - 3) := by
    simp only [Rest, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFA, hF3]
  have hGood_card : Good.card = BijF.card * Rest.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun χ _ => (fun x : F => χ ⟨x.1, hFA x.2⟩, fun y : R => χ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
      ?_ ?_ ?_
    · intro χ hχ
      have h1 := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have hsurj : Function.Surjective (fun x : F => χ ⟨x.1, hFA x.2⟩) := by
        intro i
        have hpos : 0 < (F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)).card := by rw [h1 i]; decide
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        obtain ⟨haF, _, hχa⟩ := Finset.mem_filter.mp ha
        exact ⟨⟨a, haF⟩, hχa⟩
      exact ⟨(Finite.injective_iff_surjective_of_equiv
        (Fintype.equivFinOfCardEq (by simp [hF3]))).mpr hsurj, hsurj⟩
    · intro χ₁ _ χ₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext ⟨a, ha⟩
      by_cases haF : a ∈ F
      · exact congrFun h1 ⟨a, haF⟩
      · exact congrFun h2 ⟨a, Finset.mem_sdiff.mpr ⟨ha, haF⟩⟩
    · rintro ⟨f, g⟩ hfg
      obtain ⟨hf, _⟩ := Finset.mem_product.mp hfg
      have hbij : Function.Bijective f := (Finset.mem_filter.mp hf).2
      let χ : A → Fin 3 := fun x =>
        if hx : x.1 ∈ F then f ⟨x.1, hx⟩ else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      refine ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
      · obtain ⟨⟨a₀, ha₀F⟩, ha₀eq⟩ := hbij.2 i
        have hfilt : F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i) = {a₀} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨haF, hA', hχa⟩
            simp only [χ, dif_pos haF] at hχa
            have : (⟨a, haF⟩ : F) = ⟨a₀, ha₀F⟩ := hbij.1 (hχa.trans ha₀eq.symm)
            exact congrArg Subtype.val this
          · rintro rfl
            exact ⟨ha₀F, hFA ha₀F, by simp [χ, dif_pos ha₀F, ha₀eq]⟩
        rw [hfilt, Finset.card_singleton]
      · ext x
        · simp [χ, dif_pos x.2]
        · have hxF : x.1 ∉ F := (Finset.mem_sdiff.mp x.2).2
          simp [χ, dif_neg hxF]
  have h3le : 3 ≤ A.card := hF3 ▸ Finset.card_le_card hFA
  have hpow : 3 ^ A.card = 27 * 3 ^ (A.card - 3) := by
    have : A.card = 3 + (A.card - 3) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  rw [hGood_card, hBij_card, hRest_card, hpow]
  ring

private lemma count_swap {α β : Type*} (A : Finset α) (B : Finset β) (p : α → β → Prop) :
    ∑ a ∈ A, (B.filter (p a)).card = ∑ b ∈ B, (A.filter (fun a => p a b)).card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2.H1 := by
  classical
  intro τ _ X XT f _ hsize hstars
  let C : Finset (X → Fin 3) := univ
  let col (c : X → Fin 3) (u : ℝ) := if h : u ∈ X then c ⟨u,h⟩ else 0
  let P (c : X → Fin 3) (x : ℝ) (l : ℝ × ℝ) :=
    ∀ i : Fin 3, ∃ u ∈ X, u ≠ x ∧ col c u = i ∧ f u = l.1 * u + l.2
  let G (c : X → Fin 3) (x : ℝ) := ∃ M : Finset (ℝ × ℝ),
    (τ / 9) * (X.card : ℝ) ≤ M.card ∧ ∀ l ∈ M, f x = l.1 * x + l.2 ∧ P c x l
  have center (x : ℝ) (hx : x ∈ XT) : C.card ≤ 9 * (C.filter (fun c => G c x)).card := by
    obtain ⟨M, hm, hM⟩ := hstars x hx
    by_cases hz : M.card = 0
    · have hg : ∀ c, G c x := fun c => ⟨∅, by simp at hm ⊢; rw [hz] at hm; push_cast at hm; linarith, by simp⟩
      simpa [hg] using (show C.card ≤ 9 * C.card by omega)
    have line (l) (hl : l ∈ M) : 2 * C.card ≤ 9 * (C.filter (fun c => P c x l)).card := by
      let S := X.filter (fun u => f u = l.1 * u + l.2)
      have hs : 4 ≤ S.card := (hM l hl).2
      have he' : S.card - 1 ≤ (S.erase x).card := Finset.pred_card_le_card_erase
      obtain ⟨F, hF, h3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (S.erase x).card by omega)
      have hFX : F ⊆ X := hF.trans ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
      have hcount := card_colorings_rainbow hFX h3
      have hsub : (C.filter (fun χ => ∀ i : Fin 3,
          (F.filter (fun a => ∃ h : a ∈ X, χ ⟨a,h⟩ = i)).card = 1)) ⊆
          C.filter (fun c => P c x l) := by
        intro c hc
        refine mem_filter.mpr ⟨(mem_filter.mp hc).1, fun i => ?_⟩
        have hi := (mem_filter.mp hc).2 i
        obtain ⟨u,hu⟩ := card_pos.mp (show 0 < _ by rw [hi]; decide)
        obtain ⟨huF, huX, hcu⟩ := mem_filter.mp hu
        obtain ⟨hne, huS⟩ := mem_erase.mp (hF huF)
        exact ⟨u, huX, hne, by simpa [col,huX] using hcu, (mem_filter.mp huS).2⟩
      have hc : C.card = 3 ^ X.card := by simp [C]
      rw [hc, ← hcount]
      exact Nat.mul_le_mul_left _ (card_le_card hsub)
    let n (c : X → Fin 3) := (M.filter (P c x)).card
    have lo : 2 * C.card * M.card ≤ 9 * ∑ c ∈ C, n c := by
      have h := Finset.sum_le_sum line
      rw [← Finset.mul_sum M _ 9] at h
      have swap : (∑ l ∈ M, (C.filter (fun c => P c x l)).card) = ∑ c ∈ C, n c := by
        simp only [n, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [swap] at h
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
    have hi (c) (_ : c ∈ C) : 9 * n c ≤ M.card + (if G c x then 9 * M.card else 0) := by
      by_cases hg : G c x
      · have hn : n c ≤ M.card := Finset.card_filter_le _ _
        simp [hg]; omega
      · simp [hg]
        by_contra! h
        apply hg
        refine ⟨M.filter (P c x), ?_, ?_⟩
        · have hh : (M.card : ℝ) < 9 * (n c : ℝ) := by exact_mod_cast h
          change _ ≤ (n c : ℝ)
          linarith
        · intro l hl
          exact ⟨(hM l (mem_filter.mp hl).1).1, (mem_filter.mp hl).2⟩
    have hup := sum_le_sum hi
    rw [← mul_sum, sum_add_distrib] at hup
    simp only [sum_const, smul_eq_mul] at hup
    have hs : (∑ c ∈ C, if G c x then 9 * M.card else 0) =
        (C.filter (fun c => G c x)).card * (9 * M.card) := by
      rw [← sum_filter]; simp
    rw [hs] at hup
    have hh : C.card * M.card ≤ (9 * (C.filter (fun c => G c x)).card) * M.card := by
      nlinarith
    exact Nat.le_of_mul_le_mul_right hh (Nat.pos_of_ne_zero hz)
  have total := sum_le_sum center
  rw [← mul_sum, ← count_swap C XT G] at total
  simp only [sum_const, smul_eq_mul] at total
  obtain ⟨c, hc, hmax⟩ := C.exists_max_image (fun c => (XT.filter (G c)).card)
    (show C.Nonempty from ⟨fun _ => 0, mem_univ _⟩)
  have upper := sum_le_sum hmax
  simp only [sum_const, smul_eq_mul] at upper
  have hC : 0 < C.card := card_pos.mpr ⟨c,hc⟩
  have hbound : XT.card ≤ 9 * (XT.filter (G c)).card := by
    apply Nat.le_of_mul_le_mul_right _ hC
    nlinarith
  refine ⟨col c, XT.filter (G c), filter_subset _ _, ?_, fun x hx => (mem_filter.mp hx).2⟩
  have hb : (XT.card : ℝ) ≤ 9 * ((XT.filter (G c)).card : ℝ) := by exact_mod_cast hbound
  linarith
