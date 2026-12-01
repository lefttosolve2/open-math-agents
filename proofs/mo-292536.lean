import OMAStatements.S_mo_292536

/-- Counterexample to MO 292536: the dihedral group `D_4` (order 8) acting on `Fin 4` is
transitive, the stabiliser of the last point has order 2 (hence is cyclic), but `2 ∤ 3`. -/

def r : Equiv.Perm (Fin 4) := finRotate 4
def s : Equiv.Perm (Fin 4) := Equiv.swap 1 3

def L : Finset (Equiv.Perm (Fin 4)) :=
  {1, r, r ^ 2, r ^ 3, s, s * r, s * r ^ 2, s * r ^ 3}

def K : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := ↑L
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

instance (g : Equiv.Perm (Fin 4)) : Decidable (g ∈ K) :=
  decidable_of_iff (g ∈ L) (by simp [K])

instance : DecidablePred (· ∈ MulAction.stabilizer ↥K (Fin.last 3)) :=
  fun g => decidable_of_iff (g • (Fin.last 3) = Fin.last 3) (MulAction.mem_stabilizer_iff).symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292536.main) := by
  have hpre' : ∀ x y : Fin 4, ∃ g : Equiv.Perm (Fin 4), g ∈ K ∧ g • x = y := by decide
  have hpre : MulAction.IsPretransitive ↥K (Fin 4) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, hg, h⟩ := hpre' x y
    exact ⟨⟨g, hg⟩, h⟩
  have hcard : Nat.card ↥(MulAction.stabilizer ↥K (Fin.last 3)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic ↥(MulAction.stabilizer ↥K (Fin.last 3)) := isCyclic_of_prime_card hcard
  intro h
  have h2 := h 3 K hpre hcyc
  rw [hcard] at h2
  norm_num at h2

