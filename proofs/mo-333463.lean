import OMAStatements.S_mo_333463
import Mathlib

/-!
# Proof for mo-333463: Semisimplicity of End(𝟙_ C) for a semisimple monoidal unit

By Eckmann-Hilton (`whisker_exchange` and `unitors_equal` together with naturality of `λ_` and
`ρ_`), `End (𝟙_ C)` is commutative, and hence so is `End (⨁ S)` via `𝟙_ C ≅ ⨁ S`. Commutativity
forces `Hom (S i, S j) = 0` for all `i ≠ j` (otherwise `π_i ≫ h ≫ ι_j` fails to commute with the
`i`-th idempotent `π_i ≫ ι_i`). Consequently `End (⨁ S) ≃+* ∀ i, End (S i)`. Since each `S i` is
simple in an abelian category, `End (S i)` is a division ring by Schur's lemma
(`isIso_of_hom_simple`), so their finite product is semisimple, and hence `End (𝟙_ C)` is a
commutative semisimple ring.
-/

open scoped BigOperators
open CategoryTheory CategoryTheory.Limits MonoidalCategory

private lemma unit_end_comp_comm {C : Type*} [Category C] [MonoidalCategory C]
    (f g : End (𝟙_ C)) : f ≫ g = g ≫ f := by
  have hL : f ▷ 𝟙_ C = (ρ_ (𝟙_ C)).hom ≫ f ≫ (ρ_ (𝟙_ C)).inv := by
    rw [← Category.assoc, ← rightUnitor_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hR : 𝟙_ C ◁ g = (λ_ (𝟙_ C)).hom ≫ g ≫ (λ_ (𝟙_ C)).inv := by
    rw [← Category.assoc, ← leftUnitor_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinv : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := by
    rw [← Category.id_comp (λ_ (𝟙_ C)).inv, ← (ρ_ (𝟙_ C)).inv_hom_id, Category.assoc,
      ← unitors_equal, Iso.hom_inv_id, Category.comp_id]
  have heh : (f ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g) = (𝟙_ C ◁ g) ≫ (f ▷ 𝟙_ C) := (whisker_exchange f g).symm
  rw [hL, hR, unitors_equal, hinv] at heh
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at heh
  have heh' : (ρ_ (𝟙_ C)).hom ≫ (f ≫ g) ≫ (ρ_ (𝟙_ C)).inv =
      (ρ_ (𝟙_ C)).hom ≫ (g ≫ f) ≫ (ρ_ (𝟙_ C)).inv := by
    simpa only [Category.assoc] using heh
  exact (cancel_mono (ρ_ (𝟙_ C)).inv).mp ((cancel_epi (ρ_ (𝟙_ C)).hom).mp heh')

private lemma pi_divisionRing_semisimple {n : ℕ} (D : Fin n → Type*)
    [∀ i, DivisionRing (D i)] : IsSemisimpleRing (∀ i, D i) := by
  classical
  have hcomp : ComplementedLattice (Submodule (∀ i, D i) (∀ i, D i)) := ⟨fun I => by
    let e : Fin n → (∀ i, D i) := fun i => Pi.single i 1
    let J : Submodule (∀ i, D i) (∀ i, D i) :=
      { carrier := {y | ∀ i, e i ∈ I → y i = 0}
        add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c y hy i hi => by simp [smul_eq_mul, hy i hi] }
    refine ⟨J, ?_, ?_⟩
    · rw [disjoint_iff]
      ext z
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨hzI, hzJ⟩
        ext i
        by_cases hi : e i ∈ I
        · exact hzJ i hi
        · by_contra hzi
          have hei : e i ∈ I := by
            have heq : (Pi.single i (z i)⁻¹ : ∀ j, D j) • z = e i := by
              ext j
              simp only [smul_eq_mul, e]
              by_cases hj : j = i
              · subst hj; simp [inv_mul_cancel₀ hzi]
              · simp [Pi.single_eq_of_ne hj]
            rw [← heq]
            exact I.smul_mem _ hzI
          exact hi hei
      · rintro rfl
        exact ⟨I.zero_mem, J.zero_mem⟩
    · rw [codisjoint_iff]
      ext z
      simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
      let x : ∀ i, D i := fun i => if e i ∈ I then z i else 0
      let y : ∀ i, D i := fun i => if e i ∈ I then 0 else z i
      have hxI : x ∈ I := by
        have hsum : x = ∑ i : Fin n, (if e i ∈ I then z else 0) • e i := by
          ext k
          simp only [x, Finset.sum_apply, smul_eq_mul, e]
          rw [Finset.sum_eq_single k]
          · by_cases hk : Pi.single k (1 : D k) ∈ I <;> simp [hk]
          · intro i _ hik
            simp [Pi.single_eq_of_ne hik.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsum]
        refine Submodule.sum_mem I fun i _ => ?_
        by_cases hi : e i ∈ I
        · exact I.smul_mem _ hi
        · simp [hi, I.zero_mem]
      have hyJ : y ∈ J := fun i hi => by simp [y, hi]
      refine ⟨x, hxI, y, hyJ, ?_⟩
      ext i
      dsimp [x, y]
      by_cases hi : e i ∈ I <;> simp [hi]⟩
  exact @IsSemisimpleModule.mk _ _ _ _ _ hcomp

theorem OMA.solution : type_of% @OMA.S_mo_333463.main := by
  intro K _ C _ _ _ _ _ n S _ _ e
  have hunit_comm : ∀ f g : End (𝟙_ C), f * g = g * f := fun f g => by
    first
    | exact unit_end_comp_comm f g
    | exact unit_end_comp_comm g f
  refine ⟨hunit_comm, ?_⟩
  let eRing : End (𝟙_ C) ≃+* End (⨁ S) :=
    { toFun := fun f => e.inv ≫ f ≫ e.hom
      invFun := fun g => e.hom ≫ g ≫ e.inv
      left_inv := fun f => by simp [Category.assoc]
      right_inv := fun g => by simp [Category.assoc]
      map_mul' := fun f g => by
        change e.inv ≫ (g ≫ f) ≫ e.hom = (e.inv ≫ g ≫ e.hom) ≫ (e.inv ≫ f ≫ e.hom)
        simp [Category.assoc]
      map_add' := fun f g => by
        change e.inv ≫ ((f : 𝟙_ C ⟶ 𝟙_ C) + (g : 𝟙_ C ⟶ 𝟙_ C)) ≫ e.hom =
          e.inv ≫ (f : 𝟙_ C ⟶ 𝟙_ C) ≫ e.hom + e.inv ≫ (g : 𝟙_ C ⟶ 𝟙_ C) ≫ e.hom
        rw [Preadditive.add_comp, Preadditive.comp_add] }
  have hsum_comm : ∀ f g : End (⨁ S), f ≫ g = g ≫ f := by
    intro f g
    have hmul : eRing.symm (f * g) = eRing.symm (g * f) := by
      rw [map_mul, map_mul]
      exact hunit_comm _ _
    have hfg : f * g = g * f := eRing.symm.injective hmul
    first
    | exact hfg
    | exact hfg.symm
  have hoff : ∀ i j : Fin n, i ≠ j → ∀ h : S i ⟶ S j, h = 0 := by
    intro i j hij h
    let u : End (⨁ S) := biproduct.π S i ≫ h ≫ biproduct.ι S j
    let p : End (⨁ S) := biproduct.π S i ≫ biproduct.ι S i
    have hup : u ≫ p = 0 := by
      dsimp [u, p]
      rw [Category.assoc, Category.assoc, ← Category.assoc (biproduct.ι S j) (biproduct.π S i),
        biproduct.ι_π_ne S hij.symm]
      simp
    have hpu : p ≫ u = u := by
      dsimp [u, p]
      rw [Category.assoc, ← Category.assoc (biproduct.ι S i) (biproduct.π S i),
        biproduct.ι_π_self S i, Category.id_comp]
    have hu0 : u = 0 := by rw [← hpu, ← hsum_comm, hup]
    have h0 := congrArg (fun k => biproduct.ι S i ≫ k ≫ biproduct.π S j) hu0
    dsimp only [u] at h0
    simp only [Limits.comp_zero, Limits.zero_comp] at h0
    rw [← Category.assoc, ← Category.assoc (biproduct.ι S i) (biproduct.π S i),
      biproduct.ι_π_self, Category.id_comp, Category.assoc, biproduct.ι_π_self,
      Category.comp_id] at h0
    exact h0
  let diagIso : End (⨁ S) ≃+* (∀ i : Fin n, End (S i)) :=
    { toFun := fun f i => biproduct.ι S i ≫ f ≫ biproduct.π S i
      invFun := fun g => ∑ i : Fin n, biproduct.π S i ≫ g i ≫ biproduct.ι S i
      left_inv := fun f => by
        dsimp only
        have hstep : ∀ i : Fin n,
            biproduct.π S i ≫ (biproduct.ι S i ≫ f ≫ biproduct.π S i) ≫ biproduct.ι S i =
              f ≫ biproduct.π S i ≫ biproduct.ι S i := fun i => by
          have hsum_j : (∑ j : Fin n, (biproduct.π S j ≫ biproduct.ι S j) ≫
              f ≫ biproduct.π S i ≫ biproduct.ι S i) =
              biproduct.π S i ≫ (biproduct.ι S i ≫ f ≫ biproduct.π S i) ≫ biproduct.ι S i := by
            rw [Finset.sum_eq_single i]
            · simp [Category.assoc]
            · intro j _ hji
              have hzero : biproduct.ι S j ≫ f ≫ biproduct.π S i = 0 := hoff j i hji _
              calc
                (biproduct.π S j ≫ biproduct.ι S j) ≫ f ≫ biproduct.π S i ≫ biproduct.ι S i =
                    biproduct.π S j ≫ (biproduct.ι S j ≫ f ≫ biproduct.π S i) ≫ biproduct.ι S i := by
                  simp only [Category.assoc]
                _ = biproduct.π S j ≫ 0 ≫ biproduct.ι S i := by rw [hzero]
                _ = 0 := by simp
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [← hsum_j, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
        calc
          ∑ i : Fin n, biproduct.π S i ≫ (biproduct.ι S i ≫ f ≫ biproduct.π S i) ≫ biproduct.ι S i =
              ∑ i : Fin n, f ≫ biproduct.π S i ≫ biproduct.ι S i := by
            refine Finset.sum_congr rfl fun i _ => hstep i
          _ = f ≫ ∑ i : Fin n, biproduct.π S i ≫ biproduct.ι S i := by
            rw [← Preadditive.comp_sum]
          _ = f := by rw [biproduct.total, Category.comp_id]
      right_inv := fun g => by
        ext i
        change biproduct.ι S i ≫ (∑ j : Fin n, biproduct.π S j ≫ g j ≫ biproduct.ι S j) ≫
          biproduct.π S i = g i
        simp only [Preadditive.comp_sum, Preadditive.sum_comp]
        rw [Finset.sum_eq_single i]
        · simp only [Category.assoc]
          rw [biproduct.ι_π_self, Category.comp_id, ← Category.assoc, biproduct.ι_π_self, Category.id_comp]
        · intro j _ hji
          calc
            biproduct.ι S i ≫ (biproduct.π S j ≫ g j ≫ biproduct.ι S j) ≫ biproduct.π S i =
                (biproduct.ι S i ≫ biproduct.π S j) ≫ g j ≫ biproduct.ι S j ≫ biproduct.π S i := by
              simp only [Category.assoc]
            _ = 0 ≫ g j ≫ biproduct.ι S j ≫ biproduct.π S i := by rw [biproduct.ι_π_ne S hji.symm]
            _ = 0 := by simp
        · intro hi; exact absurd (Finset.mem_univ i) hi
      map_mul' := fun f₁ f₂ => by
        ext i
        have hcomp : ∀ (a b : End (⨁ S)),
            biproduct.ι S i ≫ (a ≫ b) ≫ biproduct.π S i =
              (biproduct.ι S i ≫ a ≫ biproduct.π S i) ≫
                (biproduct.ι S i ≫ b ≫ biproduct.π S i) := fun a b => by
          have hid : a ≫ b = a ≫ (∑ k : Fin n, biproduct.π S k ≫ biproduct.ι S k) ≫ b := by
            rw [biproduct.total, Category.id_comp]
          rw [hid]
          simp only [Preadditive.comp_sum, Preadditive.sum_comp]
          rw [Finset.sum_eq_single i]
          · simp [Category.assoc]
          · intro k _ hki
            have hzero : biproduct.ι S i ≫ a ≫ biproduct.π S k = 0 := hoff i k hki.symm _
            calc
              biproduct.ι S i ≫ (a ≫ (biproduct.π S k ≫ biproduct.ι S k) ≫ b) ≫ biproduct.π S i =
                  (biproduct.ι S i ≫ a ≫ biproduct.π S k) ≫
                    (biproduct.ι S k ≫ b ≫ biproduct.π S i) := by
                simp only [Category.assoc]
              _ = 0 ≫ (biproduct.ι S k ≫ b ≫ biproduct.π S i) := by rw [hzero]
              _ = 0 := by simp
          · intro hi; exact absurd (Finset.mem_univ i) hi
        first
        | exact hcomp f₁ f₂
        | exact hcomp f₂ f₁
      map_add' := fun f₁ f₂ => by
        ext i
        change biproduct.ι S i ≫ ((f₁ : (⨁ S) ⟶ (⨁ S)) + (f₂ : (⨁ S) ⟶ (⨁ S))) ≫ biproduct.π S i =
          biproduct.ι S i ≫ (f₁ : (⨁ S) ⟶ (⨁ S)) ≫ biproduct.π S i +
            biproduct.ι S i ≫ (f₂ : (⨁ S) ⟶ (⨁ S)) ≫ biproduct.π S i
        rw [Preadditive.add_comp, Preadditive.comp_add] }
  letI : ∀ i : Fin n, DivisionRing (End (S i)) := fun i => by
    classical
    let invFn : End (S i) → End (S i) := fun f =>
      if hf : f = 0 then 0 else @inv _ _ _ _ f (isIso_of_hom_simple hf)
    have hmul : ∀ f : End (S i), f ≠ 0 → f * invFn f = 1 := fun f hf => by
      dsimp [invFn]
      rw [dif_neg hf]
      have : IsIso f := isIso_of_hom_simple hf
      first
      | exact IsIso.hom_inv_id f
      | exact IsIso.inv_hom_id f
    exact
      { (inferInstance : Ring (End (S i))) with
        inv := invFn
        exists_pair_ne := ⟨1, 0, id_nonzero (S i)⟩
        mul_inv_cancel := hmul
        inv_zero := dif_pos rfl
        nnqsmul := (· • ·)
        nnqsmul_def := fun _ _ => rfl
        qsmul := (· • ·)
        qsmul_def := fun _ _ => rfl }
  have hpi : IsSemisimpleRing (∀ i : Fin n, End (S i)) := pi_divisionRing_semisimple (fun i => End (S i))
  have hsum_ss : IsSemisimpleRing (End (⨁ S)) := @RingEquiv.isSemisimpleRing _ _ _ _ diagIso.symm hpi
  exact @RingEquiv.isSemisimpleRing _ _ _ _ eRing.symm hsum_ss
