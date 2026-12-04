import OMAStatements.S_mo_331815

namespace OMA.P_mo_331815

open OMA.S_mo_331815
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_331815.main := by
  have hmem_radius : ∀ (m : ℕ) (a : ℤ), a ∈ radiusCoords m ↔ a.natAbs ^ 2 ≤ m := by
    intro m a
    unfold radiusCoords
    simp only [Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have habs : ((i : ℤ) - (m.sqrt : ℤ)).natAbs ≤ m.sqrt := by omega
      calc ((i : ℤ) - (m.sqrt : ℤ)).natAbs ^ 2 ≤ m.sqrt ^ 2 := Nat.pow_le_pow_left habs 2
        _ = m.sqrt * m.sqrt := sq _
        _ ≤ m := Nat.sqrt_le m
    · intro hsq
      have habs : a.natAbs ≤ m.sqrt := by
        rw [Nat.le_sqrt, ← sq]
        exact hsq
      have ha_lo : -(m.sqrt : ℤ) ≤ a := by omega
      have ha_hi : a ≤ (m.sqrt : ℤ) := by omega
      refine ⟨(a + (m.sqrt : ℤ)).toNat, ?_, ?_⟩
      · omega
      · change ((a + (m.sqrt : ℤ)).toNat : ℤ) - (m.sqrt : ℤ) = a
        omega
  intro n
  induction n with
  | zero =>
    intro m
    have huniq : Unique (latticeBall 0 m) :=
      { default := ⟨Fin.elim0, by simp⟩
        uniq := fun ⟨x, _⟩ => Subtype.ext (funext fun i => i.elim0) }
    let _ : Unique (latticeBall 0 m) := huniq
    refine ⟨⟨inferInstance⟩, ?_⟩
    rw [Nat.card_unique]
    rfl
  | succ n ih =>
    intro m
    -- Equivalence latticeBall (n + 1) m ≃ Σ a : radiusCoords m, latticeBall n (m - a.1.natAbs ^ 2)!
    let e : latticeBall (n + 1) m ≃ Σ a : radiusCoords m, latticeBall n (m - a.1.natAbs ^ 2) :=
      { toFun := fun ⟨x, hx⟩ =>
          have hx_split : (x 0).natAbs ^ 2 + ∑ i : Fin n, (x i.succ).natAbs ^ 2 ≤ m := by
            rwa [Fin.sum_univ_succ] at hx
          have ha_mem : x 0 ∈ radiusCoords m := (hmem_radius m (x 0)).mpr (by omega)
          ⟨⟨x 0, ha_mem⟩, ⟨Fin.tail x, by
            change (∑ i : Fin n, (x i.succ).natAbs ^ 2) ≤ m - (x 0).natAbs ^ 2
            omega⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨y, hy⟩⟩ =>
          ⟨Fin.cons a y, by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have ha_sq : a.natAbs ^ 2 ≤ m := (hmem_radius m a).mp ha
            dsimp only at hy
            omega⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (Fin.cons_self_tail x)
        right_inv := fun ⟨⟨a, _⟩, ⟨y, _⟩⟩ => by
          ext
          · simp
          · simp [Fin.tail_cons] }
    have hft_fiber : ∀ a : radiusCoords m, Nonempty (Fintype (latticeBall n (m - a.1.natAbs ^ 2))) :=
      fun a => (ih (m - a.1.natAbs ^ 2)).1
    let _ : ∀ a : radiusCoords m, Fintype (latticeBall n (m - a.1.natAbs ^ 2)) :=
      fun a => (hft_fiber a).some
    let ft_sigma : Fintype (Σ a : radiusCoords m, latticeBall n (m - a.1.natAbs ^ 2)) :=
      inferInstance
    refine ⟨⟨Fintype.ofEquiv _ e.symm⟩, ?_⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    rw [Finset.univ_eq_attach]
    unfold ballCount
    rw [← Finset.sum_attach (radiusCoords m)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Nat.card_eq_fintype_card]
    exact (ih (m - a.1.natAbs ^ 2)).2

end OMA.P_mo_331815

theorem OMA.solution : type_of% @OMA.S_mo_331815.main :=
  OMA.P_mo_331815.solution
