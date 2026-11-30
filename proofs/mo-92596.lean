import OMAStatements.S_mo_92596
import Mathlib

namespace OMA.P92596

open OMA.S_mo_92596

/-- The edges of the counterexample: triples over `ℤ/2` with sum zero. -/
def E0 : Finset (Fin 3 → ZMod 2) := Finset.univ.filter fun e => e 0 + e 1 + e 2 = 0

/-- Rotate the parts by `k`, then translate part `i` by `t i`. -/
def sigma (k : Fin 3) (t : Fin 3 → ZMod 2) : Equiv.Perm (Fin 3 × ZMod 2) :=
  (Equiv.prodCongr ((finRotate 3) ^ (k : ℕ)) (Equiv.refl _)).trans
    (Equiv.prodShear (Equiv.refl _) fun i => Equiv.addRight (t i))

set_option maxRecDepth 100000 in
theorem sigma_sym : ∀ k : Fin 3, ∀ t : Fin 3 → ZMod 2, t 0 + t 1 + t 2 = 0 →
    ∀ e ∈ E0, ∃ e' ∈ E0, (edgeVerts e).image (sigma k t) = edgeVerts e' := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sigma_trans : ∀ x y : Fin 3 × ZMod 2, ∃ k : Fin 3, ∃ t : Fin 3 → ZMod 2,
    t 0 + t 1 + t 2 = 0 ∧ sigma k t x = y := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem no_pm : ∀ M ⊆ E0, ¬ ∀ x : Fin 3 × ZMod 2,
    (M.filter fun e => e x.1 = x.2).card = 1 := by
  decide +kernel

end OMA.P92596

open OMA.P92596 OMA.S_mo_92596 Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92596.main) := by
  intro h
  have hne : (↑E0 : Set (Fin 3 → ZMod 2)).Nonempty := ⟨fun _ => 0, by decide⟩
  have hvt : VertexTransitive (↑E0 : Set (Fin 3 → ZMod 2)) := by
    intro x y
    obtain ⟨k, t, ht, hxy⟩ := sigma_trans x y
    refine ⟨sigma k t, fun e he => ?_, hxy⟩
    obtain ⟨e', he', heq⟩ := sigma_sym k t ht e (Finset.mem_coe.mp he)
    exact ⟨e', Finset.mem_coe.mpr he', heq⟩
  obtain ⟨M, hM, hpm⟩ := h 3 (ZMod 2) (↑E0) hne hvt
  apply no_pm (E0.filter fun e => e ∈ M) (Finset.filter_subset _ _)
  intro x
  obtain ⟨e, ⟨heM, hex⟩, huniq⟩ := hpm x
  rw [Finset.card_eq_one]
  refine ⟨e, ?_⟩
  ext e'
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact huniq e' ⟨h1, h2⟩
  · rintro rfl
    exact ⟨⟨Finset.mem_coe.mp (hM heM), heM⟩, hex⟩
