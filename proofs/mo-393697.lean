import OMAStatements.S_mo_393697
import Mathlib.Tactic

namespace OMA.P_mo_393697

open CategoryTheory

abbrev R : Type := ZMod 4

private lemma isUnit_zmod4_iff (a : R) : IsUnit a ↔ a = 1 ∨ a = 3 := by
  have : Nontrivial R := ⟨⟨0, 1, by decide⟩⟩
  fin_cases a
  · exact ⟨fun h => absurd h not_isUnit_zero, fun h => h.elim (fun h => absurd (show (0 : R) = 1 from h) (by decide)) (fun h => absurd (show (0 : R) = 3 from h) (by decide))⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => isUnit_one⟩
  · constructor
    · rintro ⟨u, hu⟩
      have h : (u.val : R) * (u.inv : R) = 1 := u.val_inv
      rw [hu] at h
      have h2 : ∀ x : R, (2 : R) * x ≠ 1 := by decide
      exact absurd h (h2 u.inv)
    · intro h
      have : ¬ ((2 : R) = 1 ∨ (2 : R) = 3) := by decide
      exact absurd h this
  · constructor
    · intro _; right; rfl
    · intro _; exact ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

local instance instLocalR : IsLocalRing R :=
  letI : Nontrivial R := ⟨⟨0, 1, by decide⟩⟩
  IsLocalRing.of_nonunits_add (by
    intro a b ha hb hab
    rw [mem_nonunits_iff, isUnit_zmod4_iff] at ha hb
    rw [isUnit_zmod4_iff] at hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | exact absurd (Or.inl rfl) ha
      | exact absurd (Or.inr rfl) ha
      | exact absurd (Or.inl rfl) hb
      | exact absurd (Or.inr rfl) hb)

private def cast42 : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

local instance instMod : Module R (ZMod 2) := Module.compHom (ZMod 2) cast42

private lemma nonunit_zmod4 (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) : r = 0 ∨ r = 2 := by
  have hnu : ¬ IsUnit r := (IsLocalRing.mem_maximalIdeal r).mp hr
  rw [isUnit_zmod4_iff] at hnu
  fin_cases r
  · left; rfl
  · exact absurd (Or.inl rfl) hnu
  · right; rfl
  · exact absurd (Or.inr rfl) hnu

private lemma isSMulRegular_of_cons {M : Type*} [AddCommGroup M] [Module R M]
    {r : R} {rs' : List R} (hreg : RingTheory.Sequence.IsRegular M (r :: rs')) :
    IsSMulRegular M r := by
  have h0 := hreg.1.regular_mod_prev 0 (Nat.zero_lt_succ _)
  intro a b hab
  have hq : r • Submodule.Quotient.mk (p := Ideal.ofList (List.take 0 (r :: rs')) • (⊤ : Submodule R M)) a =
      r • Submodule.Quotient.mk b := by
    dsimp only at hab
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, hab]
  have heq := h0 hq
  rw [Submodule.Quotient.eq] at heq
  have hbot : Ideal.ofList (List.take 0 (r :: rs')) • (⊤ : Submodule R M) = ⊥ := by
    simp [Ideal.ofList]
  rw [hbot, Submodule.mem_bot] at heq
  exact sub_eq_zero.mp heq

lemma depth_zmod4_self : OMA.S_mo_393697.depth R R = 0 := by
  unfold OMA.S_mo_393697.depth
  apply le_antisymm
  · refine iSup_le fun rs => iSup_le fun hreg => iSup_le fun hmem => ?_
    cases rs with
    | nil => simp
    | cons r rs' =>
      exfalso
      have hsr : IsSMulRegular R r := isSMulRegular_of_cons hreg
      rcases nonunit_zmod4 r (hmem r List.mem_cons_self) with rfl | rfl
      · have : (0 : R) = 1 := hsr (by decide : (0 : R) • (0 : R) = (0 : R) • (1 : R))
        exact absurd this (by decide)
      · have : (0 : R) = 2 := hsr (by decide : (2 : R) • (0 : R) = (2 : R) • (2 : R))
        exact absurd this (by decide)
  · exact bot_le

lemma depth_zmod4_mod : OMA.S_mo_393697.depth R (ZMod 2) = 0 := by
  unfold OMA.S_mo_393697.depth
  apply le_antisymm
  · refine iSup_le fun rs => iSup_le fun hreg => iSup_le fun hmem => ?_
    cases rs with
    | nil => simp
    | cons r rs' =>
      exfalso
      have hsr : IsSMulRegular (ZMod 2) r := isSMulRegular_of_cons hreg
      rcases nonunit_zmod4 r (hmem r List.mem_cons_self) with rfl | rfl
      · have h0 : (0 : R) • (0 : ZMod 2) = (0 : R) • (1 : ZMod 2) := by
          change cast42 0 * 0 = cast42 0 * 1; simp
        exact absurd (hsr h0) (by decide)
      · have h2 : (2 : R) • (0 : ZMod 2) = (2 : R) • (1 : ZMod 2) := by
          change cast42 2 * 0 = cast42 2 * 1
          have hc : cast42 2 = 0 := by decide
          simp [hc]
        exact absurd (hsr h2) (by decide)
  · exact bot_le

lemma ringKrullDim_R : ringKrullDim R = 0 := by
  have hsub : Subsingleton (PrimeSpectrum R) := by
    constructor
    intro p q
    ext x
    have hmem : ∀ P : PrimeSpectrum R, ∀ y : R, y ∈ P.asIdeal ↔ y = 0 ∨ y = 2 := by
      intro P y
      have h2 : (2 : R) ∈ P.asIdeal := by
        have h22 : (2 : R) * 2 ∈ P.asIdeal := by
          change (0 : R) ∈ P.asIdeal
          exact P.asIdeal.zero_mem
        exact (P.isPrime.mem_or_mem h22).elim id id
      have h1 : (1 : R) ∉ P.asIdeal := fun h => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
      have h3 : (3 : R) ∉ P.asIdeal := fun h =>
        P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((isUnit_zmod4_iff 3).mpr (Or.inr rfl)))
      fin_cases y
      · exact ⟨fun _ => Or.inl rfl, fun _ => P.asIdeal.zero_mem⟩
      · exact ⟨fun h => absurd h h1, fun h => h.elim (fun h => absurd (show (1 : R) = 0 from h) (by decide)) (fun h => absurd (show (1 : R) = 2 from h) (by decide))⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => h2⟩
      · exact ⟨fun h => absurd h h3, fun h => h.elim (fun h => absurd (show (3 : R) = 0 from h) (by decide)) (fun h => absurd (show (3 : R) = 2 from h) (by decide))⟩
    simp [hmem]
  have hne : Nonempty (PrimeSpectrum R) := inferInstance
  unfold ringKrullDim
  exact Order.krullDim_eq_zero_of_unique

lemma supportDim_mod : Module.supportDim R (ZMod 2) = 0 := by
  have hle : Module.supportDim R (ZMod 2) ≤ 0 := by
    rw [← ringKrullDim_R]
    exact Module.supportDim_le_ringKrullDim R (ZMod 2)
  have hne : Module.supportDim R (ZMod 2) ≠ ⊥ := Module.supportDim_ne_bot_of_nontrivial R (ZMod 2)
  cases h : Module.supportDim R (ZMod 2) with
  | bot => exact absurd h hne
  | coe a =>
    rw [h] at hle
    have ha : a = 0 := le_antisymm (WithBot.coe_le_coe.mp hle) bot_le
    rw [ha]; rfl

private def ι : ZMod 2 →ₗ[R] R where
  toFun x := if x = 0 then 0 else 2
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide
  map_smul' r x := by
    change (if cast42 r * x = 0 then (0 : R) else 2) = r * (if x = 0 then 0 else 2)
    fin_cases r <;> fin_cases x <;> decide

private def π : R →ₗ[R] ZMod 2 where
  toFun := cast42
  map_add' := cast42.map_add
  map_smul' r x := by
    change cast42 (r * x) = cast42 r * cast42 x
    exact cast42.map_mul r x

lemma not_hasProjectiveDimensionLT (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of R (ZMod 2)) n := by
  let M : ModuleCat R := ModuleCat.of R (ZMod 2)
  let P : ModuleCat R := ModuleCat.of R R
  let S : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom π) (by
      ext x
      change cast42 (if x = 0 then 0 else 2) = 0
      fin_cases x <;> decide)
  have hmono : Mono S.f := by
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    change (if x = 0 then (0 : R) else 2) = (if y = 0 then 0 else 2) at h
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rfl
  have hepi : Epi S.g := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    fin_cases y
    · exact ⟨0, by change cast42 0 = 0; decide⟩
    · exact ⟨1, by change cast42 1 = 1; decide⟩
  have hexact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change cast42 x = 0 at hx
    fin_cases x
    · exact ⟨0, by change (if (0 : ZMod 2) = 0 then (0 : R) else 2) = 0; decide⟩
    · exact absurd hx (by decide)
    · exact ⟨1, by change (if (1 : ZMod 2) = 0 then (0 : R) else 2) = 2; decide⟩
    · exact absurd hx (by decide)
  have hSE : S.ShortExact := { exact := hexact, mono_f := hmono, epi_g := hepi }
  have hProjP : Projective P := inferInstance
  induction n with
  | zero =>
    intro h0
    have hz := isZero_of_hasProjectiveDimensionLT_zero M
    have h10 : (1 : ZMod 2) = 0 := by
      have hid : 𝟙 M = 0 := hz.eq_of_src _ _
      exact congrArg (fun f : M ⟶ M => f 1) hid
    exact absurd h10 (by decide)
  | succ k ih =>
    cases k with
    | zero =>
      intro h1
      have hProjM : Projective M := projective_iff_hasProjectiveDimensionLT_one.mpr h1
      let s : M ⟶ P := Projective.factorThru (𝟙 M) S.g
      have hs : s ≫ S.g = 𝟙 M := Projective.factorThru_comp (𝟙 M) S.g
      have hπ : cast42 (s 1) = 1 := congrArg (fun f : M ⟶ M => f 1) hs
      have h2s : (2 : R) * (s 1) = 0 := by
        have hsmul : s ((2 : R) • (1 : ZMod 2)) = (2 : R) • s 1 := map_smul s.hom (2 : R) (1 : ZMod 2)
        have h21 : (2 : R) • (1 : ZMod 2) = 0 := by
          change cast42 2 * 1 = 0; decide
        rw [h21, map_zero] at hsmul
        exact hsmul.symm
      generalize s 1 = a at hπ h2s
      fin_cases a
      · exact absurd hπ (by decide)
      · exact absurd h2s (by decide)
      · exact absurd hπ (by decide)
      · exact absurd h2s (by decide)
    | succ m =>
      intro hsucc
      have : HasProjectiveDimensionLT P 1 := projective_iff_hasProjectiveDimensionLT_one.mp hProjP
      have hP_lt : HasProjectiveDimensionLT P (m + 1) :=
        hasProjectiveDimensionLT_of_ge P 1 (m + 1) (by omega)
      exact ih (hSE.hasProjectiveDimensionLT_X₁ (m + 1) hP_lt hsucc)

lemma main_disproof : ¬ (type_of% @OMA.S_mo_393697.main) := by
  intro h
  have hCM : OMA.S_mo_393697.IsCohenMacaulayLocalRing R := by
    unfold OMA.S_mo_393697.IsCohenMacaulayLocalRing
    rw [depth_zmod4_self, ringKrullDim_R]
    rfl
  have hMCM : OMA.S_mo_393697.IsMaximalCohenMacaulay R (ZMod 2) := by
    refine ⟨Module.Finite.of_finite, ?_, ?_⟩
    · rw [depth_zmod4_mod, supportDim_mod]; rfl
    · rw [supportDim_mod, ringKrullDim_R]
  rcases h R hCM (ZMod 2) hMCM with ⟨n, hn⟩
  exact not_hasProjectiveDimensionLT n hn

end OMA.P_mo_393697

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393697.main) :=
  OMA.P_mo_393697.main_disproof
