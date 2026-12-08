import OMAStatements.S_mo_164532

open OMA.S_mo_164532

namespace OMA.P_mo_164532

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m n : ℕ}

lemma row_apply (x : Fin m → Module.End K V) (w : Fin m → V) :
    operatorRow x w = ∑ i, x i (w i) := by
  simp [operatorRow, LinearMap.lsum_apply, LinearMap.sum_apply]

lemma block_apply (M : Matrix (Fin m) (Fin n) (Module.End K V)) (w : Fin n → V) (i : Fin m) :
    operatorBlock M w i = ∑ j, M i j (w j) := by
  simp [operatorBlock, row_apply]

lemma block_single (M : Matrix (Fin m) (Fin n) (Module.End K V)) (j : Fin n) (v : V) :
    operatorBlock M (Pi.single j v) = fun i => M i j v := by
  funext i
  rw [block_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma row_of (g : (Fin m → V) →ₗ[K] V) (w : Fin m → V) :
    ∑ i, g (Pi.single i (w i)) = g w := by
  rw [← map_sum, Finset.univ_sum_single]

lemma sol_ker (M : Matrix (Fin m) (Fin n) (Module.End K V)) (x : LeftSolutions M) :
    LinearMap.range (operatorBlock M) ≤ LinearMap.ker (operatorRow x.1) := by
  rintro y ⟨w, rfl⟩
  rw [LinearMap.mem_ker, row_apply]
  simp only [block_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun j _ => x.2 j (w j))

end OMA.P_mo_164532

theorem OMA.solution : type_of% @OMA.S_mo_164532.main := by
  intro K V _ _ _ m n M
  refine ⟨⟨fun x => (LinearMap.range (operatorBlock M)).liftQ (operatorRow x.1)
      (OMA.P_mo_164532.sol_ker M x),
    fun f => ⟨fun i => (f.comp (LinearMap.range (operatorBlock M)).mkQ).comp
      (LinearMap.single K (fun _ => V) i), ?_⟩, ?_, ?_⟩, ?_⟩
  · intro j v
    change ∑ i, (f.comp (LinearMap.range (operatorBlock M)).mkQ) (Pi.single i (M i j v)) = 0
    rw [OMA.P_mo_164532.row_of (f.comp (LinearMap.range (operatorBlock M)).mkQ)
      (fun i => M i j v)]
    rw [LinearMap.comp_apply, ← OMA.P_mo_164532.block_single, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _), map_zero]
  · intro x
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro v
    change (LinearMap.range (operatorBlock M)).liftQ (operatorRow x.1)
      (OMA.P_mo_164532.sol_ker M x) ((LinearMap.range (operatorBlock M)).mkQ (Pi.single i v))
      = x.1 i v
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, OMA.P_mo_164532.row_apply,
      Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro f
    apply Submodule.linearMap_qext
    rw [Submodule.liftQ_mkQ]
    refine LinearMap.ext fun w => ?_
    rw [OMA.P_mo_164532.row_apply]
    exact OMA.P_mo_164532.row_of (f.comp (LinearMap.range (operatorBlock M)).mkQ) w
  · intro x
    exact Submodule.liftQ_mkQ _ _ _
