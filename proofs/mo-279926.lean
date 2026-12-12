import OMAStatements.S_mo_279926
import Mathlib

-- Problem: mo-279926
-- Upstream: https://mathoverflow.net/questions/279926
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_279926

open OMA.S_mo_279926

variable {k : ℕ}

abbrev ParityVec (k : ℕ) := Coord k → ZMod 2

def modRow (w : Walk k) : ParityVec k := fun j => (row w j : ZMod 2)

def arcVec (a : Arc k) : ParityVec k :=
  match a.2 with
  | .z => Pi.single (a.1, false) 1
  | .prime => Pi.single (a.1, false) 1 + Pi.single (a.1, true) 1
  | .doublePrime => Pi.single (a.1, true) 1

lemma cast_powers (a : Arc k) (j : Coord k) :
    (powers a j : ZMod 2) = arcVec a j := by
  obtain ⟨i, s⟩ := a
  cases s <;>
    simp only [powers, arcVec, Pi.add_apply, Pi.neg_apply, Int.cast_neg, Int.cast_add,
      ZMod.neg_eq_self_mod_two, Pi.single_apply] <;>
    split_ifs <;> simp

lemma modRow_nil : modRow ([] : Walk k) = 0 := by
  ext j
  simp [modRow, row]

lemma modRow_cons (a : Arc k) (s : Bool) (w : Walk k) :
    modRow ((a, s) :: w) = arcVec a + modRow w := by
  ext j
  cases s <;> simp [modRow, row, cast_powers]

lemma modRow_triangle (i : Fin k) : modRow (triangle i) = 0 := by
  have hadd (x : ParityVec k) : x + x = 0 := by
    calc
      x + x = -x + x := congrArg (· + x) (ZModModule.neg_eq_self x).symm
      _ = 0 := neg_add_cancel x
  change modRow [((i, .z), true), ((i, .prime), true), ((i, .doublePrime), true)] = 0
  simp only [modRow_cons, modRow_nil, arcVec, add_zero]
  rw [add_assoc (Pi.single (i, false) 1) (Pi.single (i, true) 1)
    (Pi.single (i, true) 1), hadd, add_zero, hadd]

lemma transport (f : Module.Dual (ZMod 2) (ParityVec k)) (t : Arc k → ZMod 2)
    (ht : ∀ a, f (arcVec a) = t a) (w : Walk k) (b : ZMod 2) :
    liftSheet t w b = b + f (modRow w) := by
  induction w generalizing b with
  | nil => simp [liftSheet, modRow_nil]
  | cons p w ih =>
    obtain ⟨a, s⟩ := p
    rw [liftSheet, ih, modRow_cons, map_add, ht, add_assoc]

lemma transition_as_dual (t : Arc k → ZMod 2)
    (ht : ∀ i b, liftSheet t (triangle i) b = b) :
    ∃ f : Module.Dual (ZMod 2) (ParityVec k), ∀ a, f (arcVec a) = t a := by
  let v : Coord k → ZMod 2 := fun j => if j.2 then t (j.1, .doublePrime) else t (j.1, .z)
  let f := (Pi.basisFun (ZMod 2) (Coord k)).constr (ZMod 2) v
  have hf (j : Coord k) : f (Pi.single j 1) = v j := by
    rw [← Pi.basisFun_apply]
    exact Module.Basis.constr_basis _ _ _ _
  refine ⟨f, ?_⟩
  rintro ⟨i, s⟩
  have hp : t (i, .prime) + (t (i, .z) + t (i, .doublePrime)) = 0 := by
    simpa [triangle, around, liftSheet, add_assoc, add_comm, add_left_comm] using ht i 0
  rw [← eq_neg_iff_add_eq_zero, ZMod.neg_eq_self_mod_two] at hp
  cases s <;> simp [arcVec, hf, v, hp]

def edgeSpan (edges : Fin k → List (Arc k)) : Submodule (ZMod 2) (ParityVec k) :=
  Submodule.span (ZMod 2) (Set.range fun i => modRow (around (edges i)))

lemma parity_balance (edges : Fin k → List (Arc k)) (m : Walk k) (n : Fin k → ℤ)
    (j : Coord k) :
    (2 ∣ row m j + ∑ i, n i * row (around (edges i)) j) ↔
      (∑ i, (n i : ZMod 2) • modRow (around (edges i))) j = modRow m j := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm.trans ?_
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, modRow]
  rw [add_comm, ← eq_neg_iff_add_eq_zero, ZMod.neg_eq_self_mod_two]

lemma adjustable_iff_mem (edges : Fin k → List (Arc k)) (m : Walk k) :
    adjustable edges m ↔ modRow m ∈ edgeSpan edges := by
  rw [edgeSpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨fun i => (n i : ZMod 2), funext fun j => (parity_balance edges m n j).mp (hn j)⟩
  · rintro ⟨c, hc⟩
    let n : Fin k → ℤ := fun i => (c i).val
    have hn (i : Fin k) : (n i : ZMod 2) = c i := by
      exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (c i))
    refine ⟨n, fun j => (parity_balance edges m n j).mpr ?_⟩
    simpa only [hn] using congrFun hc j

lemma edge_row_mem (edges : Fin k → List (Arc k)) (i : Fin k) :
    modRow (around (edges i)) ∈ edgeSpan edges :=
  Submodule.subset_span ⟨i, rfl⟩

end OMA.Aux_mo_279926

theorem OMA.solution : type_of% @OMA.S_mo_279926.main := by
  open OMA.S_mo_279926 OMA.Aux_mo_279926 in
  intro k edges m
  rw [adjustable_iff_mem, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  constructor
  · intro hm t ht b
    obtain ⟨f, hf⟩ := transition_as_dual t ht.1
    have hker : edgeSpan edges ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hi := ht.2 i 0
      rw [transport f t hf, zero_add] at hi
      exact LinearMap.mem_ker.mpr hi
    have hann : f ∈ (edgeSpan edges).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator f).mpr fun _ hw => LinearMap.mem_ker.mp (hker hw)
    rw [transport f t hf, hm f hann, add_zero]
  · intro hm f hf
    let t : Arc k → ZMod 2 := fun a => f (arcVec a)
    have htransport (w : Walk k) (b : ZMod 2) :
        liftSheet t w b = b + f (modRow w) :=
      transport f t (fun _ => rfl) w b
    have ht : coversLink edges t := by
      constructor
      · intro i b
        rw [htransport, modRow_triangle, map_zero, add_zero]
      · intro i b
        rw [htransport, (Submodule.mem_dualAnnihilator f).mp hf _ (edge_row_mem edges i),
          add_zero]
    simpa only [htransport, zero_add] using hm t ht 0
