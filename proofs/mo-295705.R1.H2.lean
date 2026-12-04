import OMAReductions.R_mo_295705_R1

-- Credit: @eltociear
-- Witness graph: V₁ = V₂ = Fin 2 with edges {(0,0),(1,0)} (2 ≤ 4/2 edges). Each edge has degree sum 1 + 2 = 3, so the left side is 6 while the right side is (1 - c)·4·2; admissibility forces 6 ≤ 8(1 - c), i.e. c ≤ 1/4.

namespace EltQ_mo_295705_R1

open OMA.S_mo_295705

theorem keyD : ∀ c ∈ {c : ℝ | 0 < c ∧ Admissible c}, c ≤ (1 / 4 : ℝ) := by
  rintro c ⟨-, hc⟩
  have h := hc (Fin 2) (Fin 2) {((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} rfl
    (by norm_num [Finset.card_pair])
  have hs : (∑ e ∈ ({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)),
      ((((({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)).filter
        fun f => f.1 = e.1).card + (({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} :
          Finset (Fin 2 × Fin 2)).filter fun f => f.2 = e.2).card : ℕ) : ℝ))) = 6 := by
    rw [← Nat.cast_sum]; norm_cast
  rw [hs] at h
  norm_num [Finset.card_pair] at h
  linarith

end EltQ_mo_295705_R1

theorem OMA.solution : OMA.R_mo_295705_R1.H2 := EltQ_mo_295705_R1.keyD
