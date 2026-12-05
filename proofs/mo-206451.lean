import OMAStatements.S_mo_206451
import Mathlib

namespace OMA.S_mo_206451_Proof

open OMA.S_mo_206451

private lemma irreducible_X_sub_C {R : Type*} [CommRing R] [IsDomain R] (c : R) :
    Irreducible (Polynomial.X - Polynomial.C c) := by
  have hmonic : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
  have hdeg : (Polynomial.X - Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_sub_C c
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hmonic.ne_zero hab
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hmonic.ne_zero hab
    have hsum : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hmonic.leadingCoeff]
    rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha | hb
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      have hunit : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
      rw [Polynomial.leadingCoeff, ha] at hunit
      exact hunit.map Polynomial.C
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      have hunit : IsUnit b.leadingCoeff :=
        isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by rw [mul_comm, hlc]⟩
      rw [Polynomial.leadingCoeff, hb] at hunit
      exact hunit.map Polynomial.C

private lemma irreducible_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {x : A} (hx : Irreducible (e x)) : Irreducible x := by
  refine ⟨fun hu => hx.not_isUnit (hu.map e), fun a b hab => ?_⟩
  rcases hx.isUnit_or_isUnit (by rw [hab, map_mul]) with ha | hb
  · left
    have := ha.map e.symm
    simpa using this
  · right
    have := hb.map e.symm
    simpa using this

private lemma main_proof (n : ℕ) (hn : 3 ≤ n) :
    ∃ (F : MvPolynomial (Fin 3) ℂ) (L : Set (Fin 3 → ℂ))
      (lines : ℂ → Set (Fin 3 → ℂ)),
      F.totalDegree = n ∧ Irreducible F ∧
      (∀ p : Fin 3 → ℂ, MvPolynomial.eval p F = 0 →
        ∃ i : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv i F) ≠ 0) ∧
      IsAffineLine L ∧ L ⊆ {p | MvPolynomial.eval p F = 0} ∧
      Function.Injective lines ∧
      ∀ a : ℂ, IsAffineLine (lines a) ∧ lines a ≠ L ∧
        lines a ⊆ {p | MvPolynomial.eval p F = 0} ∧ (lines a ∩ L).Nonempty := by
  let F : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 - MvPolynomial.X 1 * (MvPolynomial.X 2) ^ (n - 1)
  let vL : Fin 3 → ℂ := ![0, 0, 1]
  let L : Set (Fin 3 → ℂ) := Set.range (fun t : ℂ => (0 : Fin 3 → ℂ) + t • vL)
  let lines : ℂ → Set (Fin 3 → ℂ) := fun a =>
    Set.range (fun t : ℂ => (![0, 0, a] : Fin 3 → ℂ) + t • (![a ^ (n - 1), 1, 0] : Fin 3 → ℂ))
  refine ⟨F, L, lines, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- F.totalDegree = n
    let m₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1
    let m₂ : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 (n - 1)
    have hF_eq : F = MvPolynomial.monomial m₁ (1 : ℂ) - MvPolynomial.monomial m₂ (1 : ℂ) := by
      dsimp [F, m₁, m₂]
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow,
        one_pow, MvPolynomial.monomial_mul, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hm_ne : m₁ ≠ m₂ := by
      intro h
      have h0 := congrFun (congrArg DFunLike.coe h) 0
      simp [m₁, m₂] at h0
    have hle : F.totalDegree ≤ n := by
      rw [hF_eq, sub_eq_add_neg, ← map_neg (MvPolynomial.monomial m₂) (1 : ℂ)]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_monomial_le m₁ (1 : ℂ)) ?_
        change m₁.sum (fun _ k => k) ≤ n
        dsimp [m₁]
        rw [Finsupp.sum_single_index rfl]
        omega
      · refine le_trans (MvPolynomial.totalDegree_monomial_le m₂ (-1 : ℂ)) ?_
        change m₂.sum (fun _ k => k) ≤ n
        dsimp [m₂]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
        omega
    have hge : n ≤ F.totalDegree := by
      have hcoeff : MvPolynomial.coeff m₂ F = -1 := by
        rw [hF_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        simp [hm_ne]
      have hmem : m₂ ∈ F.support := MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
      have hsum : m₂.sum (fun _ k => k) = n := by
        dsimp [m₂]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
        omega
      rw [← hsum]
      exact MvPolynomial.le_totalDegree hmem
    exact le_antisymm hle hge
  · -- Irreducible F
    apply irreducible_of_ringEquiv (MvPolynomial.finSuccEquiv ℂ 2).toRingEquiv
    have hmap : (MvPolynomial.finSuccEquiv ℂ 2).toRingEquiv F =
        Polynomial.X - Polynomial.C (MvPolynomial.X 0 * (MvPolynomial.X 1) ^ (n - 1)) := by
      change MvPolynomial.finSuccEquiv ℂ 2
        (MvPolynomial.X 0 - MvPolynomial.X 1 * (MvPolynomial.X 2) ^ (n - 1)) = _
      rw [map_sub, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero]
      have h1 : MvPolynomial.finSuccEquiv ℂ 2 (MvPolynomial.X (1 : Fin 3)) =
          Polynomial.C (MvPolynomial.X (0 : Fin 2)) := by
        change MvPolynomial.finSuccEquiv ℂ 2 (MvPolynomial.X (Fin.succ (0 : Fin 2))) =
          Polynomial.C (MvPolynomial.X (0 : Fin 2))
        exact MvPolynomial.finSuccEquiv_X_succ
      have h2 : MvPolynomial.finSuccEquiv ℂ 2 (MvPolynomial.X (2 : Fin 3)) =
          Polynomial.C (MvPolynomial.X (1 : Fin 2)) := by
        change MvPolynomial.finSuccEquiv ℂ 2 (MvPolynomial.X (Fin.succ (1 : Fin 2))) =
          Polynomial.C (MvPolynomial.X (1 : Fin 2))
        exact MvPolynomial.finSuccEquiv_X_succ
      rw [h1, h2, ← map_pow, ← map_mul]
    rw [hmap]
    exact irreducible_X_sub_C _
  · -- Smooth
    intro p _
    refine ⟨0, ?_⟩
    have hpd : MvPolynomial.pderiv (0 : Fin 3) F = 1 := by
      dsimp [F]
      rw [map_sub, Derivation.leibniz, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      have hp2 : MvPolynomial.pderiv (0 : Fin 3)
          ((MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ (n - 1)) = 0 := by
        rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
        simp
      rw [hp2]
      simp
    rw [hpd, map_one]
    exact one_ne_zero
  · -- IsAffineLine L
    refine ⟨0, vL, ?_, rfl⟩
    intro h
    have h2 := congrFun h 2
    simp [vL] at h2
  · -- L ⊆ {F = 0}
    rintro p ⟨t, rfl⟩
    change MvPolynomial.eval ((0 : Fin 3 → ℂ) + t • vL) F = 0
    simp [F, vL]
  · -- Function.Injective lines
    intro a b hab
    have ha : (![0, 0, a] : Fin 3 → ℂ) ∈ lines a := ⟨0, by simp⟩
    rw [hab] at ha
    rcases ha with ⟨t, ht⟩
    have h2 := congrFun ht 2
    simpa using h2.symm
  · -- Properties of lines a
    intro a
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨![0, 0, a], ![a ^ (n - 1), 1, 0], ?_, rfl⟩
      intro h
      have h1 := congrFun h 1
      simp at h1
    · intro hEq
      have hmem : (![a ^ (n - 1), 1, a] : Fin 3 → ℂ) ∈ lines a := by
        refine ⟨1, ?_⟩
        ext i; fin_cases i <;> simp
      rw [hEq] at hmem
      rcases hmem with ⟨t, ht⟩
      have h1 := congrFun ht 1
      simp [vL] at h1
    · rintro p ⟨t, rfl⟩
      change MvPolynomial.eval ((![0, 0, a] : Fin 3 → ℂ) + t • (![a ^ (n - 1), 1, 0] : Fin 3 → ℂ)) F = 0
      simp [F]
    · refine ⟨![0, 0, a], ⟨0, by simp⟩, ⟨a, ?_⟩⟩
      ext i; fin_cases i <;> simp [vL]

end OMA.S_mo_206451_Proof

theorem OMA.solution : type_of% @OMA.S_mo_206451.main :=
  OMA.S_mo_206451_Proof.main_proof
