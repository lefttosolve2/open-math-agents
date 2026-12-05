import OMAReductions.R_wp_mckay_conjecture_R1

-- Step wp-mckay-conjecture.R1.H1: hypothesis H1 of reduction wp-mckay-conjecture.R1
-- Credit: @a5sl

open CategoryTheory OMA.S_wp_mckay_conjecture

private lemma p'Count_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    p'Count G p = p'Count H p := by
  unfold p'Count
  refine Set.ncard_congr (fun χ _ h => χ (e.symm h)) ?_ ?_ ?_
  · rintro χ ⟨V, hV, rfl, hdeg⟩
    let E : FDRep ℂ G ≌ FDRep ℂ H := Action.resEquiv (FGModuleCat.{0} ℂ) e.symm
    have : Simple V := hV
    refine ⟨E.functor.obj V, CategoryTheory.simple_obj E.functor V, rfl, ?_⟩
    exact hdeg
  · intro χ₁ χ₂ _ _ h
    ext g
    have hg := congrFun h (e g)
    simpa using hg
  · rintro ψ ⟨W, hW, rfl, hdeg⟩
    let E' : FDRep ℂ H ≌ FDRep ℂ G := Action.resEquiv (FGModuleCat.{0} ℂ) e
    have : Simple W := hW
    refine ⟨(E'.functor.obj W).character, ⟨E'.functor.obj W, CategoryTheory.simple_obj E'.functor W, rfl, hdeg⟩, ?_⟩
    ext h
    change W.character (e (e.symm h)) = W.character h
    simp

private lemma dvd_card_of_not_normal {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hN : ¬ (P : Subgroup G).Normal) : p ∣ Nat.card G := by
  by_contra hndvd
  have hfac : Nat.factorization (Nat.card G) p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  have hcard : Nat.card P = 1 := by
    rw [P.card_eq_multiplicity, hfac, pow_zero]
  have hbot : (P : Subgroup G) = ⊥ := Subgroup.eq_bot_of_card_eq _ hcard
  exact hN (hbot ▸ Subgroup.normal_bot)

private lemma three_le_card_of_not_normal {G : Type} [Group G] [Finite G] {p : ℕ}
    (P : Sylow p G) (hN : ¬ (P : Subgroup G).Normal) : 3 ≤ Nat.card G := by
  classical
  by_contra hlt
  have hle : Nat.card G ≤ 2 := by omega
  let : Fintype G := Fintype.ofFinite G
  have hfc : Fintype.card G ≤ 2 := by simpa [Nat.card_eq_fintype_card] using hle
  have hcomm : ∀ a b : G, a * b = b * a := by
    intro a b
    by_cases ha : a = 1
    · simp [ha]
    · by_cases hb : b = 1
      · simp [hb]
      · by_cases hab : a = b
        · simp [hab]
        · have h3 : ({1, a, b} : Finset G).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hab]
            · simp [Ne.symm ha, Ne.symm hb]
          have hsub : ({1, a, b} : Finset G).card ≤ Fintype.card G :=
            Finset.card_le_univ _
          omega
  apply hN
  refine ⟨fun n hn g => ?_⟩
  have hcg : g * n * g⁻¹ = n := by
    rw [hcomm g n, mul_assoc, mul_inv_cancel, mul_one]
  simpa [hcg] using hn

private def normalizer_congr {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {p : ℕ} (P : Sylow p G) (Q : Sylow p H)
    (hQ : (Q : Subgroup H) = (P : Subgroup G).map e.toMonoidHom) :
    Subgroup.normalizer (P : Set G) ≃* Subgroup.normalizer (Q : Set H) := by
  have hmem : ∀ y : H, y ∈ (Q : Set H) ↔ e.symm y ∈ (P : Set G) := by
    intro y
    change y ∈ (Q : Subgroup H) ↔ e.symm y ∈ (P : Subgroup G)
    rw [hQ, Subgroup.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hy
      exact ⟨e.symm y, hy, by simp⟩
  refine
    { toFun := fun x => ⟨e x.1, ?_⟩
      invFun := fun y => ⟨e.symm y.1, ?_⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
  · rw [Subgroup.mem_set_normalizer_iff'']
    intro y
    have hx := (Subgroup.mem_set_normalizer_iff'').mp x.2 (e.symm y)
    rw [hmem y, hmem ((e x.1)⁻¹ * y * e x.1)]
    have hconj : e.symm ((e x.1)⁻¹ * y * e x.1) = x.1⁻¹ * e.symm y * x.1 := by
      simp [map_mul, map_inv]
    rw [hconj]
    exact hx
  · rw [Subgroup.mem_set_normalizer_iff'']
    intro x
    have hy := (Subgroup.mem_set_normalizer_iff'').mp y.2 (e x)
    have h1 : x ∈ (P : Set G) ↔ e x ∈ (Q : Set H) := by
      rw [hmem (e x)]
      simp
    have h2 : (e.symm y.1)⁻¹ * x * e.symm y.1 ∈ (P : Set G) ↔
        e ((e.symm y.1)⁻¹ * x * e.symm y.1) ∈ (Q : Set H) := by
      rw [hmem]
      simp
    have hconj : e ((e.symm y.1)⁻¹ * x * e.symm y.1) = y.1⁻¹ * e x * y.1 := by
      simp [map_mul, map_inv]
    rw [h1, h2, hconj]
    exact hy

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R1.H1 := by
  intro hmain G _ _ p _ P
  by_cases hN : (P : Subgroup G).Normal
  · have htop : Subgroup.normalizer (P : Set G) = ⊤ := Subgroup.normalizer_eq_top_iff.mpr hN
    rw [htop]
    exact p'Count_congr Subgroup.topEquiv.symm p
  · have hp_dvd : p ∣ Nat.card G := dvd_card_of_not_normal P hN
    have h3 : 3 ≤ Nat.card G := three_le_card_of_not_normal P hN
    let : Fintype G := Fintype.ofFinite G
    let n : ℕ := Nat.card G
    let eqFin : G ≃ Fin n := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
    let φ : G →* Equiv.Perm (Fin n) :=
      (eqFin.permCongrHom : Equiv.Perm G →* Equiv.Perm (Fin n)).comp (MulAction.toPermHom G G)
    have hφ : Function.Injective φ := by
      intro a b hab
      have h1 := congrArg (fun σ : Equiv.Perm (Fin n) => eqFin.symm (σ (eqFin 1))) hab
      simpa [φ] using h1
    let H : Subgroup (Equiv.Perm (Fin n)) := φ.range
    let e : G ≃* H :=
      MulEquiv.ofBijective (φ.codRestrict H (fun g => ⟨g, rfl⟩))
        ⟨fun a b hab => hφ (congrArg Subtype.val hab),
          by
            rintro ⟨σ, g, rfl⟩
            exact ⟨g, rfl⟩⟩
    have hcardH : Nat.card H = Nat.card G := Nat.card_congr e.toEquiv.symm
    let Qsub : Subgroup H := (P : Subgroup G).map e.toMonoidHom
    have hQcard : Nat.card Qsub = p ^ (Nat.card H).factorization p := by
      dsimp only [Qsub]
      rw [Subgroup.card_map_of_injective (K := (P : Subgroup G)) (f := e.toMonoidHom) e.injective,
        P.card_eq_multiplicity, hcardH]
    let Q : Sylow p H := Sylow.ofCard Qsub hQcard
    have hQcoe : (Q : Subgroup H) = Qsub := Sylow.coe_ofCard Qsub hQcard
    have hQN : ¬ (Q : Subgroup H).Normal := by
      intro hnorm
      apply hN
      refine ⟨fun x hx g => ?_⟩
      have hconj := hnorm.conj_mem (e x) (by rw [hQcoe]; exact ⟨x, hx, rfl⟩) (e g)
      rw [hQcoe, Subgroup.mem_map] at hconj
      rcases hconj with ⟨y, hy, hy_eq⟩
      have hxy : y = g * x * g⁻¹ := e.injective (by simpa [map_mul, map_inv] using hy_eq)
      exact hxy ▸ hy
    have hstep := hmain n H p Q h3 (hcardH.symm ▸ hp_dvd) hQN
    have he_norm := normalizer_congr e P Q hQcoe
    rw [p'Count_congr e p, p'Count_congr he_norm p]
    exact hstep
