import OMAStatements.S_mo_491587

namespace OMA_mo_491587

open OMA.S_mo_491587

section Helpers

private lemma add_zero (C : CurvePic) (a : C.Pic) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private lemma add_neg_cancel_left (C : CurvePic) (a b : C.Pic) :
    C.add a (C.add (C.neg a) b) = b := by
  rw [← C.add_assoc, C.add_neg, C.zero_add]

private lemma bundleDeg_twist {C : CurvePic} (E : Rank2Bundle C) (N : C.Pic) :
    bundleDeg (twist E N) = bundleDeg E + 2 * C.deg N := by
  simp only [bundleDeg, twist, C.deg_add]
  ring

private lemma hartshorneInv_twist {C : CurvePic} (E : Rank2Bundle C) (N : C.Pic) :
    hartshorneInv (twist E N) = -bundleDeg E - 2 * C.deg N := by
  simp only [hartshorneInv, bundleDeg_twist]
  ring

private lemma deg_le_of_normalized_hasSec {C : CurvePic} {E : Rank2Bundle C} {N₁ N₂ : C.Pic}
    (h1 : E.HasTwistSec N₁) (h2 : IsNormalized (twist E N₂)) :
    C.deg N₂ ≤ C.deg N₁ := by
  have hnotlt : ¬ C.deg (C.add (C.neg N₂) N₁) < 0 := by
    intro hlt
    have hsec : (twist E N₂).HasTwistSec (C.add (C.neg N₂) N₁) := by
      simp only [twist]
      rw [add_neg_cancel_left]
      exact h1
    exact h2.2 _ hlt hsec
  rw [C.deg_add, C.deg_neg] at hnotlt
  omega

private lemma decomp_normalized_of_le {C : CurvePic} (L₁ L₂ : C.Pic)
    (hle : C.deg L₂ ≤ C.deg L₁) :
    IsNormalized (twist (decompBundle L₁ L₂) (C.neg L₁)) := by
  constructor
  · simp only [twist, decompBundle]
    left
    rw [add_zero, C.add_neg]
    exact C.hasSec_zero
  · intro M hM hsec
    simp only [twist, decompBundle] at hsec
    rcases hsec with h1 | h2
    · have hnn := C.deg_nonneg_of_hasSec _ h1
      rw [C.deg_add, C.deg_add, C.deg_neg] at hnn
      omega
    · have hnn := C.deg_nonneg_of_hasSec _ h2
      rw [C.deg_add, C.deg_add, C.deg_neg] at hnn
      omega

private lemma add_four_swap (C : CurvePic) (a b c d : C.Pic) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc, C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc]

end Helpers

theorem prove_part1 : Part1 := by
  intro C E
  refine ⟨?_, ?_, ?_⟩
  · -- Uniqueness of deg N and hartshorneInv across normalized twists
    intro N₁ N₂ h1 h2
    have h1sec : E.HasTwistSec N₁ := by
      have h := h1.1
      simp only [twist] at h
      rwa [add_zero] at h
    have h2sec : E.HasTwistSec N₂ := by
      have h := h2.1
      simp only [twist] at h
      rwa [add_zero] at h
    have hle1 : C.deg N₂ ≤ C.deg N₁ := deg_le_of_normalized_hasSec h1sec h2
    have hle2 : C.deg N₁ ≤ C.deg N₂ := deg_le_of_normalized_hasSec h2sec h1
    have hdeg : C.deg N₁ = C.deg N₂ := le_antisymm hle2 hle1
    refine ⟨hdeg, ?_⟩
    rw [hartshorneInv_twist, hartshorneInv_twist, hdeg]
  · -- Twist invariance under E ↦ E ⊗ M
    intro N M hN
    refine ⟨C.add (C.neg M) N, ?_, ?_⟩
    · constructor
      · simp only [twist]
        rw [add_zero, add_neg_cancel_left]
        have h := hN.1
        simp only [twist] at h
        rwa [add_zero] at h
      · intro L hL hsec
        simp only [twist] at hsec
        rw [← C.add_assoc, add_neg_cancel_left] at hsec
        exact hN.2 L hL hsec
    · rw [hartshorneInv_twist, hartshorneInv_twist, bundleDeg_twist, C.deg_add, C.deg_neg]
      ring
  · -- Maximal destabilizing subbundle characterization
    intro N hN
    constructor
    · rw [hartshorneInv_twist, C.deg_neg]
      ring
    · intro L hL
      have hle : C.deg N ≤ C.deg (C.neg L) := deg_le_of_normalized_hasSec hL hN
      rw [C.deg_neg] at hle
      rw [hartshorneInv_twist]
      omega

theorem prove_part2 : Part2 := by
  intro C B f E₀ E_B hE₀ ⟨hdet, hpull⟩
  have hEB0 : E_B.HasTwistSec B.zero := by
    rw [← f.pull_zero]
    exact hpull C.zero hE₀.1
  refine ⟨hEB0, ?_⟩
  intro M hM
  have hMle : B.deg M ≤ 0 := by
    have h := deg_le_of_normalized_hasSec hEB0 hM
    rwa [B.deg_zero] at h
  have hdegB : bundleDeg E_B = (f.degMap : ℤ) * bundleDeg E₀ := by
    simp only [bundleDeg, hdet, f.deg_pull]
  have hformula :
      hartshorneInv (twist E_B M) =
        (f.degMap : ℤ) * hartshorneInv E₀ + 2 * (-B.deg M) := by
    rw [hartshorneInv_twist, hdegB]
    simp only [hartshorneInv]
    ring
  refine ⟨hMle, hformula, ?_, ?_, ?_⟩
  · -- Lower bound d * e ≤ e(E'_0)
    omega
  · -- Mod-2 parity conservation
    refine ⟨-B.deg M, ?_⟩
    rw [hformula]
    ring
  · -- Equality criterion
    constructor
    · intro heq
      have hdegM : B.deg M = 0 := by omega
      refine ⟨hEB0, ?_⟩
      intro L hL hsec
      have hL' : B.deg (B.add (B.neg M) L) < 0 := by
        rw [B.deg_add, B.deg_neg, hdegM]
        omega
      have hsec' : (twist E_B M).HasTwistSec (B.add (B.neg M) L) := by
        simp only [twist]
        rw [add_neg_cancel_left]
        exact hsec
      exact hM.2 _ hL' hsec'
    · intro hnormB
      have hnorm0 : IsNormalized (twist E_B B.zero) := by
        constructor
        · simp only [twist, B.zero_add]
          exact hnormB.1
        · intro L hL hsec
          simp only [twist, B.zero_add] at hsec
          exact hnormB.2 L hL hsec
      have huniq := (prove_part1 B E_B).1 M B.zero hM hnorm0
      have hdegM : B.deg M = 0 := by
        rw [huniq.1, B.deg_zero]
      rw [hformula, hdegM]
      ring

theorem prove_part3 : Part3 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Every decomposable bundle has a normalized twist with e = |deg L₁ - deg L₂|
    intro C L₁ L₂
    by_cases h : C.deg L₂ ≤ C.deg L₁
    · refine ⟨C.neg L₁, decomp_normalized_of_le L₁ L₂ h, ?_⟩
      rw [hartshorneInv_twist]
      simp only [bundleDeg, decompBundle, C.deg_add, C.deg_neg]
      have habs : |C.deg L₁ - C.deg L₂| = C.deg L₁ - C.deg L₂ := abs_of_nonneg (by omega)
      omega
    · have h' : C.deg L₁ ≤ C.deg L₂ := by omega
      refine ⟨C.neg L₂, ?_, ?_⟩
      · constructor
        · simp only [twist, decompBundle]
          right
          rw [add_zero, C.add_neg]
          exact C.hasSec_zero
        · intro M hM hsec
          simp only [twist, decompBundle] at hsec
          rcases hsec with h1 | h2
          · have hnn := C.deg_nonneg_of_hasSec _ h1
            rw [C.deg_add, C.deg_add, C.deg_neg] at hnn
            omega
          · have hnn := C.deg_nonneg_of_hasSec _ h2
            rw [C.deg_add, C.deg_add, C.deg_neg] at hnn
            omega
      · rw [hartshorneInv_twist]
        simp only [bundleDeg, decompBundle, C.deg_add, C.deg_neg]
        have habs : |C.deg L₁ - C.deg L₂| = -(C.deg L₁ - C.deg L₂) := abs_of_nonpos (by omega)
        omega
  · -- Pullback of normalized decomposable bundle stays normalized with e' = d * e
    intro C B f L₁ L₂ hle
    dsimp only
    have hnorm0 : IsNormalized (twist (decompBundle L₁ L₂) (C.neg L₁)) :=
      decomp_normalized_of_le L₁ L₂ hle
    have hpull : IsPullbackBundle f
        (twist (decompBundle L₁ L₂) (C.neg L₁))
        (decompBundle (f.pull (C.add L₁ (C.neg L₁))) (f.pull (C.add L₂ (C.neg L₁)))) := by
      constructor
      · simp only [twist, decompBundle, f.pull_add]
        exact add_four_swap B _ _ _ _
      · intro M hM
        simp only [twist, decompBundle] at hM ⊢
        rcases hM with h1 | h2
        · left
          rw [← f.pull_add, C.add_assoc]
          exact f.hasSec_pull _ h1
        · right
          rw [← f.pull_add, C.add_assoc]
          exact f.hasSec_pull _ h2
    have hnormB : IsNormalized
        (decompBundle (f.pull (C.add L₁ (C.neg L₁))) (f.pull (C.add L₂ (C.neg L₁)))) := by
      constructor
      · simp only [decompBundle]
        left
        rw [add_zero, C.add_neg, f.pull_zero]
        exact B.hasSec_zero
      · intro M hM hsec
        simp only [decompBundle] at hsec
        rcases hsec with h1 | h2
        · have hnn := B.deg_nonneg_of_hasSec _ h1
          rw [B.deg_add, f.deg_pull, C.deg_add, C.deg_neg] at hnn
          omega
        · have hnn := B.deg_nonneg_of_hasSec _ h2
          rw [B.deg_add, f.deg_pull, C.deg_add, C.deg_neg] at hnn
          have hdpos : (0 : ℤ) ≤ (f.degMap : ℤ) := Int.natCast_nonneg _
          have hnonpos : (f.degMap : ℤ) * (C.deg L₂ + -C.deg L₁) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos hdpos (by omega)
          omega
    refine ⟨hnorm0, hpull, hnormB, ?_⟩
    simp only [hartshorneInv, bundleDeg, twist, decompBundle,
      B.deg_add, f.deg_pull, C.deg_add, C.deg_neg]
    ring
  · -- Hirzebruch surfaces F_e over P^1 and degree-2 elliptic double cover
    intro B f e he
    dsimp only
    have hnormF : IsNormalized (hirzebruchBundle e) := by
      constructor
      · simp only [hirzebruchBundle, decompBundle, projLineO, projLinePic]
        left
        omega
      · intro M hM hsec
        simp only [hirzebruchBundle, decompBundle, projLineO, projLinePic] at hM hsec
        rcases hsec with h1 | h2 <;> omega
    have hinvF : hartshorneInv (hirzebruchBundle e) = e := by
      simp only [hartshorneInv, bundleDeg, hirzebruchBundle, decompBundle, projLineO, projLinePic]
      ring
    have hpullF : IsPullbackBundle f (hirzebruchBundle e)
        (decompBundle (f.pull (projLineO 0)) (f.pull (projLineO (-e)))) := by
      constructor
      · simp only [hirzebruchBundle, decompBundle, f.pull_add]
      · intro M hM
        simp only [hirzebruchBundle, decompBundle] at hM ⊢
        rcases hM with h1 | h2
        · left
          rw [← f.pull_add]
          exact f.hasSec_pull _ h1
        · right
          rw [← f.pull_add]
          exact f.hasSec_pull _ h2
    have hnormB : IsNormalized (decompBundle (f.pull (projLineO 0)) (f.pull (projLineO (-e)))) := by
      constructor
      · simp only [decompBundle]
        left
        rw [add_zero]
        exact f.hasSec_pull (projLineO 0) projLinePic.hasSec_zero
      · intro M hM hsec
        simp only [decompBundle] at hsec
        rcases hsec with h1 | h2
        · have hnn := B.deg_nonneg_of_hasSec _ h1
          rw [B.deg_add, f.deg_pull] at hnn
          simp only [projLineO, projLinePic] at hnn
          omega
        · have hnn := B.deg_nonneg_of_hasSec _ h2
          rw [B.deg_add, f.deg_pull] at hnn
          simp only [projLineO, projLinePic] at hnn
          have hdpos : (0 : ℤ) ≤ (f.degMap : ℤ) := Int.natCast_nonneg _
          have hnonpos : (f.degMap : ℤ) * (-e) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos hdpos (by omega)
          omega
    have hinvB : hartshorneInv (decompBundle (f.pull (projLineO 0)) (f.pull (projLineO (-e)))) =
        (f.degMap : ℤ) * e := by
      simp only [hartshorneInv, bundleDeg, decompBundle, B.deg_add, f.deg_pull]
      simp only [projLineO, projLinePic]
      ring
    refine ⟨hnormF, hinvF, hpullF, hnormB, hinvB, ?_⟩
    intro hd2
    rw [hinvB, hd2]
    ring

theorem prove_part4 : Part4 := by
  constructor
  · -- Numerical intersection theory and projection formula
    intro e d k D₁ D₂
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [numInter, numPull] <;> ring
  · -- Concrete witness of strict jump: e(E_0) = -1, d = 2, e(E'_0) = 0 > -2
    let f : CurveMorphism projLinePic projLinePic :=
      { degMap := 2
        degMap_pos := by omega
        pull := fun n => projLineO (2 * projLinePic.deg n)
        pull_zero := rfl
        pull_add := fun a b => by
          change (2 : ℤ) * (projLinePic.deg a + projLinePic.deg b) =
            2 * projLinePic.deg a + 2 * projLinePic.deg b
          ring
        pull_neg := fun a => by
          change (2 : ℤ) * (-projLinePic.deg a) = -(2 * projLinePic.deg a)
          ring
        deg_pull := fun a => rfl
        hasSec_pull := fun a ha => by
          change (0 : ℤ) ≤ 2 * projLinePic.deg a
          have h : (0 : ℤ) ≤ projLinePic.deg a := projLinePic.deg_nonneg_of_hasSec a ha
          omega }
    let E₀ : Rank2Bundle projLinePic :=
      { det := projLineO 1
        HasTwistSec := fun n => (0 : ℤ) ≤ projLinePic.deg n }
    let E_B : Rank2Bundle projLinePic :=
      decompBundle (projLineO 1) (projLineO 1)
    refine ⟨projLinePic, projLinePic, f, E₀, E_B, projLineO (-1), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- IsNormalized E₀
      refine ⟨le_refl 0, ?_⟩
      intro L hL hsec
      simp only [E₀] at hsec
      omega
    · -- hartshorneInv E₀ = -1
      rfl
    · -- IsPullbackBundle f E₀ E_B
      constructor
      · rfl
      · intro L hL
        simp only [E₀, E_B, f, decompBundle, projLineO, projLinePic] at hL ⊢
        left
        omega
    · -- ¬ IsNormalized E_B
      intro hnorm
      have hbad := hnorm.2 (projLineO (-1)) (by decide)
      apply hbad
      simp only [E_B, decompBundle, projLineO, projLinePic]
      left
      omega
    · -- IsNormalized (twist E_B (projLineO (-1)))
      constructor
      · simp only [twist, E_B, decompBundle, projLineO, projLinePic]
        left
        omega
      · intro L hL hsec
        simp only [twist, E_B, decompBundle, projLineO, projLinePic] at hL hsec
        rcases hsec with h1 | h2 <;> omega
    · -- hartshorneInv (twist E_B (projLineO (-1))) = 0
      rfl
    · -- 2 * (-1) < 0
      decide

end OMA_mo_491587

theorem OMA.solution : type_of% @OMA.S_mo_491587.main :=
  ⟨OMA_mo_491587.prove_part1, OMA_mo_491587.prove_part2,
   OMA_mo_491587.prove_part3, OMA_mo_491587.prove_part4⟩
