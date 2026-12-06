import OMAStatements.S_mo_346972
import Mathlib

namespace P11j0V346972
open OMA.S_mo_346972


theorem generic (K : Type) [CommRing K] [Fintype K] [DecidableEq K] (n0 c0 : ℕ) (k0 : K)
    (hlow : ∀ c : K, (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => A.det = c)).card ≥ c0)
    (hk0 : (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => A.det = k0)).card = c0)
    (htot : Fintype.card (Matrix (Fin 2) (Fin 2) K) = n0) (hc0 : c0 ≤ n0) :
    IsLeast {m : ℕ | Covers K 2 m} (n0 - c0 + 1) := by
  constructor
  · intro Q hQ c
    by_contra h
    push Not at h
    have hsub : Q ⊆ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => ¬ A.det = c) := by
      intro A hA; simp [h A hA]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K))) (fun A => A.det = c)
    rw [Finset.card_univ, htot] at h2
    have h3 := hlow c
    have hQ' : n0 - c0 + 1 ≤ Q.card := hQ
    omega
  · intro m hm
    by_contra hlt
    push Not at hlt
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K))) (fun A => A.det = k0)
    rw [Finset.card_univ, htot, hk0] at h2
    obtain ⟨A, hA, hdet⟩ := hm (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => ¬ A.det = k0))
      (by omega) k0
    simp [hdet] at hA

theorem det2 {K : Type} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A

theorem low3 : ∀ c : ZMod 3, (Finset.univ.filter
    (fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) => A 0 0 * A 1 1 - A 0 1 * A 1 0 = c)).card ≥ 24 := by
  decide +kernel
theorem eq3 : (Finset.univ.filter
    (fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) => A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1)).card = 24 := by
  decide +kernel
theorem low2 : ∀ c : ZMod 2, (Finset.univ.filter
    (fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A 0 0 * A 1 1 - A 0 1 * A 1 0 = c)).card ≥ 6 := by
  decide +kernel
theorem eq2 : (Finset.univ.filter
    (fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1)).card = 6 := by
  decide +kernel

theorem mainP :
    IsLeast {m : ℕ | Covers (ZMod 2) 2 m} (N 2 2) ∧
    IsLeast {m : ℕ | Covers (ZMod 3) 2 m} (N 3 2) := by
  have n2 : N 2 2 = 16 - 6 + 1 := by decide
  have n3 : N 3 2 = 81 - 24 + 1 := by decide
  rw [n2, n3]
  refine ⟨generic (ZMod 2) 16 6 1 (by simpa only [det2] using low2) (by simpa only [det2] using eq2)
      (by rw [show Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = Fintype.card (Fin 2 → Fin 2 → ZMod 2) from rfl]; simp) (by norm_num),
    generic (ZMod 3) 81 24 1 (by simpa only [det2] using low3) (by simpa only [det2] using eq3)
      (by rw [show Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 3)) = Fintype.card (Fin 2 → Fin 2 → ZMod 3) from rfl]; simp) (by norm_num)⟩

end P11j0V346972

theorem OMA.solution : type_of% @OMA.S_mo_346972.main := P11j0V346972.mainP
