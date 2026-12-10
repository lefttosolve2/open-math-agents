import OMAStatements.S_mo_295285
import Mathlib

open OMA.S_mo_295285 Equiv

theorem fc_gen {α : Type} (s : Finset α) (F : α → ℕ) (k : ℕ) :
    (s.filter (fun x => F x = k)).card = Multiset.count k (s.val.map F) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr (fun _ _ => eq_comm))

theorem fc_eq (p : Perm (Fin 5)) (k : ℕ) :
    factCount p k = Multiset.count k (Finset.univ.val.map (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * p))) :=
  fc_gen Finset.univ (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * p)) k

theorem row0 : Finset.univ.val.map (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * rep 0)) =
    Multiset.replicate 24 1 + Multiset.replicate 50 2 + Multiset.replicate 35 3 + Multiset.replicate 10 4 + Multiset.replicate 1 5 := by
  decide +kernel

theorem row1 : Finset.univ.val.map (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * rep 1)) =
    Multiset.replicate 48 1 + Multiset.replicate 52 2 + Multiset.replicate 18 3 + Multiset.replicate 2 4 := by
  decide +kernel

theorem row2 : Finset.univ.val.map (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * rep 2)) =
    Multiset.replicate 80 1 + Multiset.replicate 36 2 + Multiset.replicate 4 3 := by
  decide +kernel

theorem row3 : Finset.univ.val.map (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * rep 3)) =
    Multiset.replicate 72 1 + Multiset.replicate 42 2 + Multiset.replicate 6 3 := by
  decide +kernel

theorem row4 : Finset.univ.val.map (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * rep 4)) =
    Multiset.replicate 108 1 + Multiset.replicate 12 2 := by
  decide +kernel

theorem row5 : Finset.univ.val.map (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * rep 5)) =
    Multiset.replicate 96 1 + Multiset.replicate 24 2 := by
  decide +kernel

theorem row6 : Finset.univ.val.map (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * rep 6)) =
    Multiset.replicate 120 1 := by
  decide +kernel

theorem tab0 : ∀ k : Fin 5, factCount (rep 0) (k.val + 1) = table 0 k := by
  intro k
  rw [fc_eq, row0]
  fin_cases k <;> decide +kernel

theorem tab1 : ∀ k : Fin 5, factCount (rep 1) (k.val + 1) = table 1 k := by
  intro k
  rw [fc_eq, row1]
  fin_cases k <;> decide +kernel

theorem tab2 : ∀ k : Fin 5, factCount (rep 2) (k.val + 1) = table 2 k := by
  intro k
  rw [fc_eq, row2]
  fin_cases k <;> decide +kernel

theorem tab3 : ∀ k : Fin 5, factCount (rep 3) (k.val + 1) = table 3 k := by
  intro k
  rw [fc_eq, row3]
  fin_cases k <;> decide +kernel

theorem tab4 : ∀ k : Fin 5, factCount (rep 4) (k.val + 1) = table 4 k := by
  intro k
  rw [fc_eq, row4]
  fin_cases k <;> decide +kernel

theorem tab5 : ∀ k : Fin 5, factCount (rep 5) (k.val + 1) = table 5 k := by
  intro k
  rw [fc_eq, row5]
  fin_cases k <;> decide +kernel

theorem tab6 : ∀ k : Fin 5, factCount (rep 6) (k.val + 1) = table 6 k := by
  intro k
  rw [fc_eq, row6]
  fin_cases k <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_295285.main := by
  intro r
  fin_cases r
  · exact tab0
  · exact tab1
  · exact tab2
  · exact tab3
  · exact tab4
  · exact tab5
  · exact tab6
