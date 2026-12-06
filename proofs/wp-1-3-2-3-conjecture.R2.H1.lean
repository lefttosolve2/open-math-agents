import OMAReductions.R_wp_1_3_2_3_conjecture_R2

-- Step wp-1-3-2-3-conjecture.R2.H1: hypothesis H1 of reduction wp-1-3-2-3-conjecture.R2
-- Credit: @nanami233333

private lemma transport_prob {n : ℕ} (po : PartialOrder (Fin n))
    {d : DecidablePred (fun rank : Fin n ≃ Fin n =>
      ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)}
    (R : Fin n → Fin n → Prop) [DecidableRel R]
    (e : Fin n ≃ Fin n)
    (he : ∀ a b : Fin n, @LT.lt (Fin n) po.toLT (e a) (e b) ↔ R a b)
    (i₀ j₀ : Fin n) (hne₀ : i₀ ≠ j₀)
    (c b : ℕ)
    (hc : (Finset.univ.filter (fun σ : Fin n ≃ Fin n => ∀ x y : Fin n, R x y → σ x < σ y)).card = c)
    (hb : ((Finset.univ.filter (fun σ : Fin n ≃ Fin n => ∀ x y : Fin n, R x y → σ x < σ y)).filter
      (fun σ => σ i₀ < σ j₀)).card = b)
    (hbound : (1 : ℚ) / 3 ≤ (b : ℚ) / (c : ℚ) ∧ (b : ℚ) / (c : ℚ) ≤ 2 / 3) :
    ∃ i j : Fin n, i ≠ j ∧
      let extensions : Finset (Fin n ≃ Fin n) :=
        @Finset.filter (Fin n ≃ Fin n)
          (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b) d Finset.univ
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3 := by
  refine ⟨e i₀, e j₀, fun h => hne₀ (e.injective h), ?_⟩
  let Φ : (Fin n ≃ Fin n) → (Fin n ≃ Fin n) := fun σ => e.symm.trans σ
  have hΦ : Function.Injective Φ := by
    intro σ τ h
    apply Equiv.ext
    intro x
    have := Equiv.congr_fun h (e x)
    simpa [Φ, Equiv.trans_apply] using this
  have hExt :
      @Finset.filter (Fin n ≃ Fin n)
        (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b) d Finset.univ =
      (Finset.univ.filter
        (fun σ : Fin n ≃ Fin n => ∀ x y : Fin n, R x y → σ x < σ y)).image Φ := by
    apply Finset.ext
    intro rank
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hr
      refine ⟨e.trans rank, ?_, ?_⟩
      · intro x y hxy
        simpa [Equiv.trans_apply] using hr (e x) (e y) ((he x y).mpr hxy)
      · ext x
        simp [Φ, Equiv.trans_apply]
    · intro ⟨σ, hσ, heq⟩
      subst heq
      intro a b hab
      have hab' := (he (e.symm a) (e.symm b)).mp (by simpa using hab)
      simpa [Φ, Equiv.trans_apply] using hσ (e.symm a) (e.symm b) hab'
  have hBef :
      (@Finset.filter (Fin n ≃ Fin n)
        (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b) d Finset.univ).filter
          (fun rank => rank (e i₀) < rank (e j₀)) =
      ((Finset.univ.filter
        (fun σ : Fin n ≃ Fin n => ∀ x y : Fin n, R x y → σ x < σ y)).filter
          (fun σ => σ i₀ < σ j₀)).image Φ := by
    apply Finset.ext
    intro rank
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hr, hij⟩
      refine ⟨e.trans rank, ⟨?_, ?_⟩, ?_⟩
      · intro x y hxy
        simpa [Equiv.trans_apply] using hr (e x) (e y) ((he x y).mpr hxy)
      · simpa [Equiv.trans_apply] using hij
      · ext x
        simp [Φ, Equiv.trans_apply]
    · intro ⟨σ, ⟨hσ, hij⟩, heq⟩
      subst heq
      refine ⟨?_, ?_⟩
      · intro a b hab
        have hab' := (he (e.symm a) (e.symm b)).mp (by simpa using hab)
        simpa [Φ, Equiv.trans_apply] using hσ (e.symm a) (e.symm b) hab'
      · simpa [Φ, Equiv.trans_apply] using hij
  dsimp only
  rw [hBef, hExt, Finset.card_image_of_injective _ hΦ, Finset.card_image_of_injective _ hΦ, hc, hb]
  exact hbound

private noncomputable def mkEquiv3 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective
    (fun i : Fin 3 => match i with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all, rfl⟩)

@[simp] private lemma mkEquiv3_zero (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mkEquiv3 a b c hab hac hbc 0 = a := rfl

@[simp] private lemma mkEquiv3_one (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mkEquiv3 a b c hab hac hbc 1 = b := rfl

@[simp] private lemma mkEquiv3_two (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mkEquiv3 a b c hab hac hbc 2 = c := rfl

private def R2 : Fin 2 → Fin 2 → Prop := fun _ _ => False
private def R_anti : Fin 3 → Fin 3 → Prop := fun _ _ => False
private def R_edge : Fin 3 → Fin 3 → Prop := fun a b => a = 0 ∧ b = 1
private def R_V : Fin 3 → Fin 3 → Prop := fun a b => a = 0 ∧ (b = 1 ∨ b = 2)
private def R_L : Fin 3 → Fin 3 → Prop := fun a b => (a = 0 ∨ a = 1) ∧ b = 2

private instance : DecidableRel R2 := fun _ _ => inferInstanceAs (Decidable False)
private instance : DecidableRel R_anti := fun _ _ => inferInstanceAs (Decidable False)
private instance : DecidableRel R_edge := fun a b => inferInstanceAs (Decidable (a = 0 ∧ b = 1))
private instance : DecidableRel R_V :=
  fun a b => inferInstanceAs (Decidable (a = 0 ∧ (b = 1 ∨ b = 2)))
private instance : DecidableRel R_L :=
  fun a b => inferInstanceAs (Decidable ((a = 0 ∨ a = 1) ∧ b = 2))

private lemma solve_edge (po : PartialOrder (Fin 3))
    {d : DecidablePred (fun rank : Fin 3 ≃ Fin 3 =>
      ∀ a b : Fin 3, @LT.lt (Fin 3) po.toLT a b → rank a < rank b)}
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hlt : @LT.lt (Fin 3) po.toLT a b)
    (hnba : ¬ @LT.lt (Fin 3) po.toLT b a)
    (hnac : ¬ @LT.lt (Fin 3) po.toLT a c) (hnca : ¬ @LT.lt (Fin 3) po.toLT c a)
    (hnbc : ¬ @LT.lt (Fin 3) po.toLT b c) (hncb : ¬ @LT.lt (Fin 3) po.toLT c b) :
    ∃ i j : Fin 3, i ≠ j ∧
      let extensions : Finset (Fin 3 ≃ Fin 3) :=
        @Finset.filter (Fin 3 ≃ Fin 3)
          (fun rank => ∀ x y : Fin 3, @LT.lt (Fin 3) po.toLT x y → rank x < rank y) d Finset.univ
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3 := by
  refine @transport_prob 3 po d R_edge _ (mkEquiv3 a b c hab hac hbc) ?_ 0 2 (by decide) 3 2
    (by decide) (by decide) (by norm_num)
  intro x y
  fin_cases x <;> fin_cases y <;>
    simp [R_edge, hlt, hnba, hnac, hnca, hnbc, hncb]

theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R2.H1 := by
  intro n hn po hnt
  interval_cases n
  · exfalso
    exact hnt (fun i => i.elim0)
  · exfalso
    exact hnt (fun i j => Or.inl (Subsingleton.elim i j ▸ po.le_refl j))
  · push Not at hnt
    obtain ⟨u, v, huv_nle, hvu_nle⟩ := hnt
    have hlt_false : ∀ a b : Fin 2, ¬ @LT.lt (Fin 2) po.toLT a b := by
      intro a b hab
      have hle : @LE.le (Fin 2) po.toLE a b := @le_of_lt _ po.toPreorder a b hab
      have hne : a ≠ b := fun heq => @lt_irrefl (Fin 2) po.toPreorder a (heq ▸ hab)
      have hsub : ∀ x : Fin 2, x = u ∨ x = v := by
        have huv : u ≠ v := fun h => huv_nle (h ▸ po.le_refl u)
        revert huv
        fin_cases u <;> fin_cases v <;> intro huv
        · exact absurd rfl huv
        · exact fun x => by fin_cases x <;> decide
        · exact fun x => by fin_cases x <;> decide
        · exact absurd rfl huv
      rcases hsub a with rfl | rfl <;> rcases hsub b with rfl | rfl
      · exact hne rfl
      · exact huv_nle hle
      · exact hvu_nle hle
      · exact hne rfl
    refine transport_prob po R2 (Equiv.refl (Fin 2)) ?_ 0 1 (by decide) 2 1
      (by decide) (by decide) (by norm_num)
    intro a b
    simpa [R2] using hlt_false a b
  · push Not at hnt
    obtain ⟨u, v, huv_nle, hvu_nle⟩ := hnt
    have huv : u ≠ v := fun h => huv_nle (h ▸ po.le_refl u)
    have huv_nlt : ¬ @LT.lt (Fin 3) po.toLT u v :=
      fun h => huv_nle (@le_of_lt _ po.toPreorder u v h)
    have hvu_nlt : ¬ @LT.lt (Fin 3) po.toLT v u :=
      fun h => hvu_nle (@le_of_lt _ po.toPreorder v u h)
    have hex : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
      revert huv
      fin_cases u <;> fin_cases v <;> decide
    obtain ⟨w, hwu, hwv⟩ := hex
    by_cases h1 : @LT.lt (Fin 3) po.toLT u w <;>
      by_cases h2 : @LT.lt (Fin 3) po.toLT w u <;>
      by_cases h3 : @LT.lt (Fin 3) po.toLT v w <;>
      by_cases h4 : @LT.lt (Fin 3) po.toLT w v
    · exact absurd h2 (@lt_asymm _ po.toPreorder u w h1)
    · exact absurd h2 (@lt_asymm _ po.toPreorder u w h1)
    · exact absurd h2 (@lt_asymm _ po.toPreorder u w h1)
    · exact absurd h2 (@lt_asymm _ po.toPreorder u w h1)
    · exact absurd h4 (@lt_asymm _ po.toPreorder v w h3)
    · refine transport_prob po R_L (mkEquiv3 u v w huv hwu.symm hwv.symm) ?_ 0 1
        (by decide) 2 1 (by decide) (by decide) (by norm_num)
      intro x y
      fin_cases x <;> fin_cases y <;>
        simp [R_L, h1, h2, h3, h4, huv_nlt, hvu_nlt]
    · exact absurd (@lt_trans _ po.toPreorder u w v h1 h4) huv_nlt
    · exact solve_edge po u w v hwu.symm huv hwv h1 h2 huv_nlt hvu_nlt h4 h3
    · exact absurd h4 (@lt_asymm _ po.toPreorder v w h3)
    · exact absurd (@lt_trans _ po.toPreorder v w u h3 h2) hvu_nlt
    · refine transport_prob po R_V (mkEquiv3 w u v hwu hwv huv) ?_ 1 2
        (by decide) 2 1 (by decide) (by decide) (by norm_num)
      intro x y
      fin_cases x <;> fin_cases y <;>
        simp [R_V, h1, h2, h3, h4, huv_nlt, hvu_nlt]
    · exact solve_edge po w u v hwu hwv huv h2 h1 h4 h3 huv_nlt hvu_nlt
    · exact absurd h4 (@lt_asymm _ po.toPreorder v w h3)
    · exact solve_edge po v w u hwv.symm huv.symm hwu h3 h4 hvu_nlt huv_nlt h2 h1
    · exact solve_edge po w v u hwv hwu huv.symm h4 h3 h2 h1 hvu_nlt huv_nlt
    · refine transport_prob po R_anti (mkEquiv3 u v w huv hwu.symm hwv.symm) ?_ 0 1
        (by decide) 6 3 (by decide) (by decide) (by norm_num)
      intro x y
      fin_cases x <;> fin_cases y <;>
        simp [R_anti, h1, h2, h3, h4, huv_nlt, hvu_nlt]
