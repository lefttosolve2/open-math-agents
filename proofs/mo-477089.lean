import OMAStatements.S_mo_477089
import Mathlib

open OMA.S_mo_477089

private def residue {n : ℕ} (coefficient : ZMod n) : (ℤ × ℤ) →+ ZMod n where
  toFun p := (p.1 : ZMod n) + coefficient * (p.2 : ZMod n)
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add]
    abel

/-- A cluster with one representative of each residue tiles by the kernel. -/
private theorem tiles_of_residues {n : ℕ} (f : (ℤ × ℤ) →+ ZMod n)
    (cluster : Finset (ℤ × ℤ))
    (representatives : ∀ a : ZMod n, (cluster.filter fun p => f p = a).card = 1) :
    ∃ L : AddSubgroup (ℤ × ℤ), ∀ z : ℤ × ℤ,
      ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ L ∧ q.2 ∈ cluster ∧ q.1 + q.2 = z := by
  refine ⟨f.ker, fun z => ?_⟩
  have h : ∃! p, p ∈ cluster ∧ f p = f z := by
    simpa only [Finset.mem_filter] using
      Finset.card_eq_one_iff_existsUnique.mp (representatives (f z))
  obtain ⟨p, hp, unique⟩ := h
  refine ⟨(z - p, p), ⟨?_, hp.1, sub_add_cancel z p⟩, ?_⟩
  · change f (z - p) = 0
    rw [map_sub, hp.2, sub_self]
  · rintro q ⟨hq, hcluster, hsum⟩
    have hzero : f q.1 = 0 := hq
    have hresidue : f q.2 = f z := by rw [← hsum, map_add, hzero, zero_add]
    have hpoint : q.2 = p := unique q.2 ⟨hcluster, hresidue⟩
    apply Prod.ext _ hpoint
    change q.1 = z - p
    calc
      q.1 = (q.1 + q.2) - q.2 := (add_sub_cancel_right q.1 q.2).symm
      _ = z - p := by rw [hsum, hpoint]

theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  constructor
  · exact tiles_of_residues (residue (3 : ZMod 5)) plus (by decide)
  · exact tiles_of_residues (residue (2 : ZMod 7)) rosette (by decide)
