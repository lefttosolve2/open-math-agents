import OMAStatements.S_mo_233632
import Mathlib

open OMA.S_mo_233632

theorem OMA.card233632 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hA hv
  have h := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin n))
    (LinearMap.range A.mulVecLin)
    ((Pi.basisFun ℤ (Fin n)).map (LinearEquiv.ofInjective A.mulVecLin hinj))
  rw [← h, Pi.basisFun_det_apply]
  have hmat : (Matrix.of (Subtype.val ∘
      ⇑((Pi.basisFun ℤ (Fin n)).map (LinearEquiv.ofInjective A.mulVecLin hinj))))
      = A.transpose := by
    ext i j
    simp [Matrix.mulVec_single_one]
  rw [hmat, Matrix.det_transpose]

theorem OMA.solution : type_of% @OMA.S_mo_233632.main := by
  intro n A T hA
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ (Fin n → ℤ), N = LinearMap.range A.mulVecLin := ⟨_, rfl⟩
  have hmem : ∀ x : Fin n → ℤ, x ∈ N ↔ x ∈ Set.range A.mulVec := by
    intro x
    rw [hN]
    exact Iff.rfl
  have hcard : Nat.card ((Fin n → ℤ) ⧸ N) = A.det.natAbs := by
    rw [hN]
    exact OMA.card233632 n A hA
  haveI : Finite ((Fin n → ℤ) ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.2 hA)
  have hπ : ∀ u v : Fin n → ℤ, (Submodule.Quotient.mk u : (Fin n → ℤ) ⧸ N)
      = Submodule.Quotient.mk v ↔ u - v ∈ Set.range A.mulVec := by
    intro u v
    rw [Submodule.Quotient.eq, hmem]
  have hinjOf : (∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec) →
      Function.Injective (fun u : ↥T => (Submodule.Quotient.mk u.1 : (Fin n → ℤ) ⧸ N)) := by
    intro hinjT u v huv
    by_contra hne
    exact hinjT u.1 u.2 v.1 v.2 (fun h => hne (Subtype.ext h)) ((hπ _ _).1 huv)
  constructor
  · rintro ⟨hdisj, hcov⟩
    have hinjT : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec := by
      intro u hu v hv huv hmemr
      have h0 : (0 : Fin n → ℤ) ∈ Set.range A.mulVec := ⟨0, by simp⟩
      exact hdisj 0 h0 (u - v) hmemr (fun h => huv (sub_eq_zero.1 h.symm)) u hu v hv (by abel)
    refine ⟨?_, hinjT⟩
    rw [← hcard]
    have hbij : Function.Bijective
        (fun u : ↥T => (Submodule.Quotient.mk u.1 : (Fin n → ℤ) ⧸ N)) := by
      refine ⟨hinjOf hinjT, ?_⟩
      intro q
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective N q
      obtain ⟨u, hu, l, hl, rfl⟩ := hcov z
      refine ⟨⟨u, hu⟩, ?_⟩
      show (Submodule.Quotient.mk u : (Fin n → ℤ) ⧸ N) = Submodule.Quotient.mk (u + l)
      rw [hπ]
      have e : u - (u + l) = -l := by abel
      rw [e]
      exact (hmem _).1 (N.neg_mem ((hmem l).2 hl))
    have hc := Nat.card_congr (Equiv.ofBijective _ hbij)
    rw [← hc, Nat.card_eq_fintype_card, Fintype.card_coe]
  · rintro ⟨hTc, hinjT⟩
    have hbij := (hinjOf hinjT).bijective_of_nat_card_le
      (by rw [hcard, Nat.card_eq_fintype_card, Fintype.card_coe, hTc])
    constructor
    · intro l1 hl1 l2 hl2 hne u hu v hv heq
      by_cases huv : u = v
      · rw [huv] at heq
        exact hne (add_left_cancel heq)
      · apply hinjT u hu v hv huv
        have e : u - v = l2 - l1 := by
          rw [sub_eq_sub_iff_add_eq_add, heq, add_comm]
        rw [e]
        exact (hmem _).1 (N.sub_mem ((hmem l2).2 hl2) ((hmem l1).2 hl1))
    · intro z
      obtain ⟨⟨u, hu⟩, huz⟩ := hbij.2 (Submodule.Quotient.mk z)
      have h1 : u - z ∈ Set.range A.mulVec := (hπ u z).1 huz
      refine ⟨u, hu, z - u, ?_, by abel⟩
      have e : z - u = -(u - z) := by abel
      rw [e]
      exact (hmem _).1 (N.neg_mem ((hmem _).2 h1))
