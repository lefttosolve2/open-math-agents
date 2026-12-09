import OMAStatements.S_mo_87146
import Mathlib

namespace OMA.P_mo_87146

open OMA.S_mo_87146 Finsupp Submodule

private theorem submodules_supremumFounded (R : Type*) [Ring R] [IsArtinianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] :
    SupremumFounded (Submodule R M) := by
  intro X Y hXY
  obtain ⟨m, hmY, hmX⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hXY)
  let C := span R ({m} : Set M)
  let : IsArtinian R C := isArtinian_span_of_finite R (Set.finite_singleton m)
  let e := MapSubtype.orderIso C
  obtain ⟨S, hS, hmin⟩ := IsArtinian.set_has_minimal {S | ¬ (e S).val ≤ X}
    ⟨e.symm ⟨C, le_rfl⟩, by simpa [C, span_singleton_le_iff_mem] using hmX⟩
  refine ⟨(e S).val, minimal_iff_forall_lt.mpr
    ⟨⟨(e S).property.trans ((span_singleton_le_iff_mem m Y).mpr hmY), hS⟩, ?_⟩⟩
  intro T hTS hT
  let T' : {T : Submodule R M // T ≤ C} := ⟨T, hTS.le.trans (e S).property⟩
  exact hmin (e.symm T') (by simpa [T'] using hT.2)
    (by simpa using e.symm.strictMono (show T' < e S from hTS))

private theorem bot_not_dually_compact (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsCompactElement (OrderDual.toDual (⊥ : Submodule R (ℕ →₀ R))) := by
  intro h
  let T (n : ℕ) := supported R R (Set.Ici n)
  let U (n : ℕ) := OrderDual.toDual (T n)
  have hd : Directed (· ≤ ·) U := fun i j => ⟨max i j,
    supported_mono (Set.Ici_subset_Ici.mpr (le_max_left i j)),
    supported_mono (Set.Ici_subset_Ici.mpr (le_max_right i j))⟩
  have hempty : (⋂ n : ℕ, Set.Ici n) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_succ_le_self i (Set.mem_iInter.mp hi (i + 1))
  have hsup : OrderDual.toDual (⊥ : Submodule R (ℕ →₀ R)) ≤ sSup (Set.range U) := by
    change (⨅ n : ℕ, supported R R (Set.Ici n)) ≤ ⊥
    rw [← supported_iInter, hempty, supported_empty]
  obtain ⟨_, ⟨n, rfl⟩, hle⟩ :=
    (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).mp h
      (Set.range U) (Set.range_nonempty _) (directedOn_range.mpr hd) hsup
  have hn : T n ≤ ⊥ := hle
  have hz := (Submodule.mem_bot R).mp (hn (single_mem_supported R (1 : R) (Set.mem_Ici.mpr (le_refl n))))
  simpa using congrArg (fun f : ℕ →₀ R => f n) hz

theorem solve : type_of% @OMA.S_mo_87146.main := by
  intro R _ _ _
  let m : ℕ →₀ R := single 0 1
  refine ⟨submodules_supremumFounded R _, ⟨m, ?_⟩, ⊥, bot_not_dually_compact R⟩
  let emb (r : R) : span R ({m} : Set (ℕ →₀ R)) :=
    ⟨r • m, smul_mem _ r (subset_span (Set.mem_singleton m))⟩
  refine Infinite.of_injective emb fun a b h => ?_
  simpa [emb, m] using congrArg (fun f : span R ({m} : Set (ℕ →₀ R)) => (f.val : ℕ →₀ R) 0) h

end OMA.P_mo_87146

theorem OMA.solution : type_of% @OMA.S_mo_87146.main := OMA.P_mo_87146.solve
