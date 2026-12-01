import OMAStatements.S_mo_346489
import Mathlib

namespace OMA.P346489

def E1 : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3)]
def E2 : List (ℕ × ℕ) := [(0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3)]

def G1 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun i j => (i.val, j.val) ∈ E1)
def G2 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun i j => (i.val, j.val) ∈ E2)

instance dec1 : DecidableRel G1.Adj := fun a b =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ a b).symm
instance dec2 : DecidableRel G2.Adj := fun a b =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ a b).symm

def P : Matrix (Fin 6) (Fin 6) ℚ := !![0, -1, -2, -1, 1, 1; -1, 1, -1, -1, 0, 0; 1, -3, -1, 1, 0, 0; 0, -3, 4, 3, -3, -3; -1, 2, -1, -2, 1, -1; -1, 2, -1, -2, -1, 1]
def Q : Matrix (Fin 6) (Fin 6) ℚ := !![(-3/4 : ℚ), (-5/4 : ℚ), (3/4 : ℚ), (-1/4 : ℚ), (1/2 : ℚ), (1/2 : ℚ); (-3/4 : ℚ), (1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), 0, 0; (3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (1/4 : ℚ), 0, 0; (-3/4 : ℚ), (5/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ); (1/2 : ℚ), 0, (-1/2 : ℚ), 0, 0, (-1/2 : ℚ); (1/2 : ℚ), 0, (-1/2 : ℚ), 0, (-1/2 : ℚ), 0]

theorem hPQ : P * Q = 1 := by decide +kernel
theorem hQP : Q * P = 1 := by decide +kernel
theorem hconj : G2.lapMatrix ℚ = P * G1.lapMatrix ℚ * Q := by decide +kernel

def U : (Matrix (Fin 6) (Fin 6) ℚ)ˣ := ⟨P, Q, hPQ, hQP⟩

theorem cp : (G1.lapMatrix ℚ).charpoly = (G2.lapMatrix ℚ).charpoly := by
  have hinv : (U.val)⁻¹ = Q := Matrix.inv_eq_left_inv hQP
  rw [hconj, ← Matrix.charpoly_units_conj U (G1.lapMatrix ℚ), hinv]
  rfl

theorem two : ∀ v : Fin 6, ∃ u w : Fin 6, u ≠ w ∧ G1.Adj v u ∧ G1.Adj v w := by decide +kernel

theorem one : ∀ x y : Fin 6, G2.Adj 3 x → G2.Adj 3 y → x = y := by decide +kernel

theorem noiso : IsEmpty (G1 ≃g G2) := by
  constructor
  intro e
  obtain ⟨u, w, huw, hu, hw⟩ := two (e.symm 3)
  have h1 : G2.Adj 3 (e u) := by
    have := e.map_adj_iff.mpr hu
    rwa [RelIso.apply_symm_apply] at this
  have h2 : G2.Adj 3 (e w) := by
    have := e.map_adj_iff.mpr hw
    rwa [RelIso.apply_symm_apply] at this
  exact huw (e.injective (one _ _ h1 h2))

end OMA.P346489

theorem OMA.solution : type_of% @OMA.S_mo_346489.main :=
  ⟨OMA.P346489.G1, OMA.P346489.G2, inferInstance, inferInstance, OMA.P346489.cp,
    OMA.P346489.noiso⟩
