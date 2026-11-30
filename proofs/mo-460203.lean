import OMAStatements.S_mo_460203

-- Problem: Kreisel-Putnam and Mints rule in finite sets (MathOverflow 460203)
-- Credit: @yhay81
-- Proof: evaluate at sizes 0 and 1. A sum with an empty summand forces the side of the value,
-- functions out of an empty type are unique, and naturality along Fin 0 -> Fin 1 carries both
-- forced sides to the same element, giving Sum.inl = Sum.inr.

namespace OMA.P460203

open OMA.S_mo_460203

theorem kp (η : KPType) (hη : KPNatural η) : False := by
  obtain ⟨hA, hB, hC⟩ := hη
  set g0 : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
  obtain ⟨k1, hk1⟩ : ∃ k, η 0 0 1 g0 = Sum.inr k := by
    rcases h : η 0 0 1 g0 with k | k
    · exact (k id).elim0
    · exact ⟨k, rfl⟩
  set g1 : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
  obtain ⟨k2, hk2⟩ : ∃ k, η 0 1 0 g1 = Sum.inl k := by
    rcases h : η 0 1 0 g1 with k | k
    · exact ⟨k, rfl⟩
    · exact (k id).elim0
  have A1 := hA 0 1 0 1 Fin.elim0 g0
  rw [hk1, Sum.map_inr] at A1
  have B1 := hB 1 0 1 1 Fin.elim0 (fun h => g0 (h ∘ Fin.elim0))
  rw [A1, Sum.map_inr] at B1
  have A2 := hA 0 1 1 0 Fin.elim0 g1
  rw [hk2, Sum.map_inl] at A2
  have C2 := hC 1 1 0 1 Fin.elim0 (fun h => g1 (h ∘ Fin.elim0))
  rw [A2, Sum.map_inl] at C2
  have e : (fun h : Fin 1 → Fin 0 => Sum.map (Fin.elim0 : Fin 0 → Fin 1) id (g0 (h ∘ Fin.elim0))) =
      (fun h => Sum.map id (Fin.elim0 : Fin 0 → Fin 1) (g1 (h ∘ Fin.elim0))) :=
    funext fun h => (h 0).elim0
  rw [e, C2] at B1
  exact Sum.inl_ne_inr B1

theorem mints (η : MintsType) (hη : MintsNatural η) : False := by
  obtain ⟨hA, hB, hC⟩ := hη
  set g0 : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
  obtain ⟨k1, hk1⟩ : ∃ k, η 0 0 1 g0 = Sum.inr k := by
    rcases h : η 0 0 1 g0 with k | k
    · exact (k id).elim0
    · exact ⟨k, rfl⟩
  have A1 := hA 0 1 0 1 Fin.elim0 g0
  rw [hk1, Sum.map_inr] at A1
  -- η 1 0 1 x = inr; transport along c from (1,0,0)
  set y : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 0 := fun h => (h 0).elim0
  have C1 := hC 1 0 0 1 Fin.elim0 y
  have e1 : (fun h : Fin 1 → Fin 0 => Sum.map id (Fin.elim0 : Fin 0 → Fin 1) (y h)) =
      (fun h => Sum.map (Fin.elim0 : Fin 0 → Fin 1) id (g0 (h ∘ Fin.elim0))) :=
    funext fun h => (h 0).elim0
  rw [e1, A1] at C1
  set g1 : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
  obtain ⟨k2, hk2⟩ : ∃ k, η 1 1 0 g1 = Sum.inl k := by
    rcases h : η 1 1 0 g1 with k | k
    · exact ⟨k, rfl⟩
    · exact (k id).elim0
  have B2 := hB 1 0 1 0 Fin.elim0 g1
  rw [hk2, Sum.map_inl] at B2
  have e2 : (fun h : Fin 1 → Fin 0 => g1 ((Fin.elim0 : Fin 0 → Fin 1) ∘ h)) = y :=
    funext fun h => (h 0).elim0
  rw [e2] at B2
  rw [B2, Sum.map_inl] at C1
  exact Sum.inr_ne_inl C1

end OMA.P460203

theorem OMA.solution : type_of% @OMA.S_mo_460203.main :=
  ⟨fun η h => OMA.P460203.kp η h, fun η h => OMA.P460203.mints η h⟩
