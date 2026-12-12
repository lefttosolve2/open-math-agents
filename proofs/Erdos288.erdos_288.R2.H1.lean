import OMAReductions.R_Erdos288_erdos_288_R2
import Mathlib

open Erdos288

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R2.H1 := by
  intro h2
  have key : ∀ (k : ℕ) (N : ℕ) (S : Set (Fin k → ℕ+ × ℕ+)),
      (∀ I ∈ S, ∀ j, (I j).1 ≤ (I j).2 ∧ ((I j).2 : ℕ) < N) → S.Finite := by
    intro k N S hS
    have hB : ((fun x : ℕ+ × ℕ+ => ((x.1 : ℕ), (x.2 : ℕ))) ⁻¹'
        ({a : ℕ | a < N} ×ˢ {a : ℕ | a < N})).Finite :=
      ((Set.finite_lt_nat N).prod (Set.finite_lt_nat N)).preimage
        (fun a _ b _ h => Prod.ext (PNat.coe_injective (congrArg Prod.fst h))
          (PNat.coe_injective (congrArg Prod.snd h)))
    refine (Set.Finite.pi (t := fun _ : Fin k => _) (fun _ => hB)).subset ?_
    intro I hI j _
    obtain ⟨h1, h2⟩ := hS I hI j
    have h1' : ((I j).1 : ℕ) ≤ (I j).2 := PNat.coe_le_coe _ _ |>.mpr h1
    exact ⟨show ((I j).1 : ℕ) < N by omega, h2⟩
  obtain ⟨N, hN⟩ := h2
  exact key 2 N _ (fun I hI j => ⟨(hI j).1, hN I hI j⟩)
