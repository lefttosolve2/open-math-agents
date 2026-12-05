import OMAStatements.S_mo_77617
import Mathlib

open OMA.S_mo_77617 FirstOrder FirstOrder.Language

namespace OMA.P_mo_77617

def memR : L.Relations 2 := Rel.mem

def phi : L.Sentence :=
  (BoundedFormula.ex (Term.bdEqual (&0) (&0))) ⊓
  (BoundedFormula.all (BoundedFormula.ex
    (memR.boundedFormula₂ (&0) (&1))))

theorem holds_phi.{u} (a : Ordinal.{u}) (R : Set Ordinal.{u}) : Holds phi a R ↔
    ((Set.Iio a).Nonempty ∧ ∀ x < a, ∃ y < a, x < y) := by
  let _ := structureOn a R
  have hm : ∀ v : Fin 2 → Set.Iio a, Structure.RelMap memR v ↔ v 0 < v 1 := fun v => Iff.rfl
  simp only [Holds, phi, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual]
  simp only [BoundedFormula.realize_rel₂, hm]
  simp [Fin.snoc]
  intro _
  constructor
  · rintro ⟨b, hb⟩
    exact ((zero_le (a := b)).trans_lt hb).ne'
  · intro h
    exact ⟨0, pos_iff_ne_zero.2 h⟩

end OMA.P_mo_77617

open OMA.P_mo_77617 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77617.main) := by
  intro h
  have hW := (h Cardinal.aleph0).2 Cardinal.isRegular_aleph0
  have hω : Holds phi (Cardinal.aleph0).ord ∅ := by
    rw [holds_phi, Cardinal.ord_aleph0]
    refine ⟨⟨0, Ordinal.omega0_pos⟩, fun x hx => ?_⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hx
    refine ⟨((n + 1 : ℕ) : Ordinal), Ordinal.nat_lt_omega0 _, ?_⟩
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨a, ha, hφ⟩ := hW phi ∅ (Set.empty_subset _) hω
  rw [Cardinal.ord_aleph0] at ha
  rw [holds_phi] at hφ
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
  obtain ⟨⟨b, hb⟩, hmax⟩ := hφ
  cases n with
  | zero =>
    simp at hb
  | succ m =>
    obtain ⟨y, hy, hmy⟩ := hmax (m : Ordinal) (by exact_mod_cast Nat.lt_succ_self m)
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (hy.trans (Ordinal.nat_lt_omega0 _))
    have h1 : k < m + 1 := by exact_mod_cast hy
    have h2 : m < k := by exact_mod_cast hmy
    omega
