import OMAReductions.R_wp_mckay_conjecture_R1

-- Step wp-mckay-conjecture.R1.H1: hypothesis H1 of reduction wp-mckay-conjecture.R1
-- Credit: @green-notes

open CategoryTheory OMA.S_wp_mckay_conjecture

private lemma p'Count_congr {H1 H2 : Type} [Group H1] [Group H2] (e : H1 ≃* H2) (p : ℕ) :
    p'Count H1 p = p'Count H2 p := by
  let E : FDRep ℂ H2 ≌ FDRep ℂ H1 := Action.resEquiv (FGModuleCat.{0} ℂ) e
  let phi : (H2 → ℂ) ≃ (H1 → ℂ) :=
    { toFun := fun χ g => χ (e g)
      invFun := fun χ h => χ (e.symm h)
      left_inv := fun χ => by funext h; simp
      right_inv := fun χ => by funext g; simp }
  have himg :
      phi '' {χ : H2 → ℂ | ∃ V : FDRep ℂ H2, Simple V ∧ V.character = χ ∧
        ¬ p ∣ Module.finrank ℂ V} =
      {χ : H1 → ℂ | ∃ V : FDRep ℂ H1, Simple V ∧ V.character = χ ∧
        ¬ p ∣ Module.finrank ℂ V} := by
    ext χ
    constructor
    · rintro ⟨χ2, ⟨V, hV, rfl, hdeg⟩, rfl⟩
      refine ⟨E.functor.obj V, ?_, ?_, hdeg⟩
      · exact simple_obj E.functor V
      · rfl
    · rintro ⟨W, hW, rfl, hdeg⟩
      refine ⟨(E.inverse.obj W).character, ⟨E.inverse.obj W, ?_, rfl, hdeg⟩, ?_⟩
      · exact simple_obj E.inverse W
      · funext g
        change W.character (e.symm (e g)) = W.character g
        simp
  unfold p'Count
  rw [← himg, Set.ncard_image_of_injective _ phi.injective]

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R1.H1 := by
  intro hred G _ _ p _ P
  classical
  by_cases hnorm : (P : Subgroup G).Normal
  · have htop : Subgroup.normalizer (P : Set G) = ⊤ := by
      ext g
      simp only [Subgroup.mem_top, iff_true]
      change ∀ n : G, n ∈ (P : Subgroup G) ↔ g * n * g⁻¹ ∈ (P : Subgroup G)
      intro n
      constructor
      · intro hn
        exact hnorm.conj_mem n hn g
      · intro hn
        have h2 := hnorm.conj_mem (g * n * g⁻¹) hn g⁻¹
        simpa [mul_assoc] using h2
    let eN : Subgroup.normalizer (P : Set G) ≃* G :=
      (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact p'Count_congr eN.symm p
  · letI : Fintype G := Fintype.ofFinite G
    have hex : ∃ x ∈ (P : Subgroup G), ∃ g : G, g * x * g⁻¹ ∉ (P : Subgroup G) := by
      by_contra h
      push Not at h
      exact hnorm ⟨fun x hx g => h x hx g⟩
    obtain ⟨x, hxP, g, hgxP⟩ := hex
    let y : G := g * x * g⁻¹
    have hx1 : x ≠ 1 := by
      intro h
      subst h
      apply hgxP
      simp [(P : Subgroup G).one_mem]
    have hy1 : y ≠ 1 := by
      intro h
      apply hgxP
      change y ∈ (P : Subgroup G)
      rw [h]
      exact (P : Subgroup G).one_mem
    have hyx : y ≠ x := by
      intro h
      apply hgxP
      change y ∈ (P : Subgroup G)
      rw [h]
      exact hxP
    have h3 : 3 ≤ Nat.card G := by
      have hcard3 : ({1, x, y} : Finset G).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyx.symm]
        · simp [hx1.symm, hy1.symm]
      calc
        3 = ({1, x, y} : Finset G).card := hcard3.symm
        _ ≤ Fintype.card G := Finset.card_le_univ _
        _ = Nat.card G := Fintype.card_eq_nat_card
    have hp_dvd : p ∣ Nat.card G := by
      by_contra hndvd
      have hfact : (Nat.card G).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      have hP1 : Nat.card P = 1 := by
        rw [P.card_eq_multiplicity, hfact, pow_zero]
      have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hP1).1
      have hsub : (⟨x, hxP⟩ : P) = ⟨1, (P : Subgroup G).one_mem⟩ := Subsingleton.elim _ _
      exact hx1 (congrArg Subtype.val hsub)
    let n : ℕ := Nat.card G
    let efin : G ≃ Fin n :=
      (Fintype.equivFin G).trans (finCongr Fintype.card_eq_nat_card)
    let phi : G →* Equiv.Perm (Fin n) :=
      { toFun := fun a => efin.permCongr (MulAction.toPermHom G G a)
        map_one' := by ext i; simp
        map_mul' := fun a b => by ext i; simp [mul_assoc] }
    have hphi_inj : Function.Injective phi := by
      intro a b hab
      have hperm : MulAction.toPermHom G G a = MulAction.toPermHom G G b :=
        efin.permCongr.injective hab
      have h1 := congrArg (fun f : Equiv.Perm G => f 1) hperm
      simpa using h1
    let H : Subgroup (Equiv.Perm (Fin n)) := phi.range
    let e : G ≃* H :=
      MulEquiv.ofBijective phi.rangeRestrict
        ⟨fun a b h => hphi_inj (congrArg Subtype.val h),
         fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
    have hcardH : Nat.card H = Nat.card G := Nat.card_congr e.toEquiv.symm
    let Q : Subgroup H := (P : Subgroup G).map e.toMonoidHom
    have hcardQ : Nat.card Q = p ^ (Nat.card H).factorization p := by
      have hQe : (P : Subgroup G) ≃* Q :=
        MulEquiv.subgroupMap e (P : Subgroup G)
      rw [Nat.card_congr hQe.toEquiv.symm, hcardH]
      exact P.card_eq_multiplicity
    let P' : Sylow p H := Sylow.ofCard Q hcardQ
    have hP'_coe : (P' : Subgroup H) = Q := Sylow.coe_ofCard Q hcardQ
    have hmemP' : ∀ a : G, e a ∈ (P' : Subgroup H) ↔ a ∈ (P : Subgroup G) := by
      intro a
      rw [hP'_coe]
      constructor
      · rintro ⟨b, hb, hba⟩
        have hab : b = a := e.injective hba
        rwa [← hab]
      · intro ha
        exact ⟨a, ha, rfl⟩
    have hnn' : ¬ (P' : Subgroup H).Normal := by
      intro hnorm'
      have hexP' : e x ∈ (P' : Subgroup H) := (hmemP' x).mpr hxP
      have hconj := hnorm'.conj_mem (e x) hexP' (e g)
      have hconj' : e (g * x * g⁻¹) ∈ (P' : Subgroup H) := by
        simpa [map_mul, map_inv] using hconj
      exact hgxP ((hmemP' (g * x * g⁻¹)).mp hconj')
    have hmemN : ∀ a : G, a ∈ Subgroup.normalizer (P : Set G) ↔
        e a ∈ Subgroup.normalizer (P' : Set H) := by
      intro a
      change (∀ n : G, n ∈ (P : Subgroup G) ↔ a * n * a⁻¹ ∈ (P : Subgroup G)) ↔
        (∀ h : H, h ∈ (P' : Subgroup H) ↔ e a * h * (e a)⁻¹ ∈ (P' : Subgroup H))
      constructor
      · intro ha h
        obtain ⟨b, rfl⟩ := e.surjective h
        have h1 : e a * e b * (e a)⁻¹ = e (a * b * a⁻¹) := by
          simp [map_mul, map_inv]
        rw [h1, hmemP', hmemP']
        exact ha b
      · intro ha b
        have h1 : e a * e b * (e a)⁻¹ = e (a * b * a⁻¹) := by
          simp [map_mul, map_inv]
        have := ha (e b)
        rwa [h1, hmemP', hmemP'] at this
    let eN : Subgroup.normalizer (P : Set G) ≃* Subgroup.normalizer (P' : Set H) :=
      { toFun := fun a => ⟨e a.1, (hmemN a.1).mp a.2⟩
        invFun := fun b => ⟨e.symm b.1, (hmemN (e.symm b.1)).mpr (by simp [b.2])⟩
        left_inv := fun a => by ext; simp
        right_inv := fun b => by ext; simp
        map_mul' := fun a b => by ext; simp }
    have hp_dvd' : p ∣ Nat.card H := by rwa [hcardH]
    calc
      p'Count G p = p'Count H p := p'Count_congr e p
      _ = p'Count (Subgroup.normalizer (P' : Set H)) p := hred n H p P' h3 hp_dvd' hnn'
      _ = p'Count (Subgroup.normalizer (P : Set G)) p := p'Count_congr eN.symm p
