import OMAStatements.S_mo_66473
import Mathlib

-- Each row is a coset c + B² of the coboundaries inside the cocycles, so sending the class of c
-- to row c is a bijection from H² onto the set of rows; the elementwise sum of two cosets is the
-- coset of the sum because d1 is additive. The hypothesis on the action is not needed.

namespace OMA.Proof_mo_66473

open OMA.S_mo_66473

section
variable {G : Type*} {A : Type*} [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
  [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A]

theorem mem_row (c z : C2 G A) : z ∈ row G A c ↔ ∃ b, c + d1 G A b = z := by
  simp [row]

theorem row_eq {c c' : C2 G A} (b : G → A) (h : c' = c + d1 G A b) : row G A c = row G A c' := by
  ext z
  rw [mem_row, mem_row]
  constructor
  · rintro ⟨b0, rfl⟩
    refine ⟨b0 - b, ?_⟩
    rw [h, map_sub]; abel
  · rintro ⟨b0, rfl⟩
    refine ⟨b + b0, ?_⟩
    rw [h, map_add]; abel

theorem self_mem_row (c : C2 G A) : c ∈ row G A c := (mem_row c c).2 ⟨0, by simp⟩

theorem add_rows (c c' : C2 G A) :
    addRows G A (row G A c) (row G A c') = row G A (c + c') := by
  ext z
  simp only [addRows, Finset.mem_biUnion, Finset.mem_image]
  rw [mem_row]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨b, rfl⟩ := (mem_row c x).1 hx
    obtain ⟨b', rfl⟩ := (mem_row c' y).1 hy
    exact ⟨b + b', by rw [map_add]; abel⟩
  · rintro ⟨b, rfl⟩
    refine ⟨c + d1 G A b, (mem_row _ _).2 ⟨b, rfl⟩, c', self_mem_row c', ?_⟩
    abel

theorem row_mem (c : (d2 G A).ker) : row G A c.1 ∈ rows G A := by
  simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨c.1, c.2, rfl⟩

/-- The class of a cocycle goes to its row. -/
def F : H2 G A → ↥(rows G A) := fun x =>
  Quotient.liftOn' x (fun c => ⟨row G A c.1, row_mem c⟩) (fun a b hab => by
    apply Subtype.ext
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨b0, hb0⟩ := hab
    apply row_eq b0
    have := congrArg Subtype.val hb0
    change d1 G A b0 = -a.1 + b.1 at this
    rw [this]; abel)

theorem F_mk (c : (d2 G A).ker) : (F (QuotientAddGroup.mk c : H2 G A)).val = row G A c.1 := rfl

end

theorem main_proof :
    ∀ (G : Type*) (A : Type*) [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
      [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A],
      (∃ (g : G) (a : A), g • a ≠ a) →
      ∃ e : H2 G A ≃ ↥(rows G A), ∀ x y : H2 G A,
        (e (x + y)).val = addRows G A (e x).val (e y).val := by
  intro G A _ _ _ _ _ _ _ _
  have inj : Function.Injective (F (G := G) (A := A)) := by
    intro x y h
    induction x using QuotientAddGroup.induction_on with | H c => ?_
    induction y using QuotientAddGroup.induction_on with | H c' => ?_
    have h' := congrArg Subtype.val h
    rw [F_mk, F_mk] at h'
    have hm : c'.1 ∈ row G A c.1 := h' ▸ self_mem_row c'.1
    obtain ⟨b, hb⟩ := (mem_row _ _).1 hm
    rw [QuotientAddGroup.eq]
    refine ⟨b, Subtype.ext ?_⟩
    change d1 G A b = -c.1 + c'.1
    rw [← hb]; abel
  have surj : Function.Surjective (F (G := G) (A := A)) := by
    rintro ⟨s, hs⟩
    simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨c, hc, rfl⟩ := hs
    exact ⟨QuotientAddGroup.mk ⟨c, hc⟩, rfl⟩
  refine ⟨Equiv.ofBijective F ⟨inj, surj⟩, fun x y => ?_⟩
  induction x using QuotientAddGroup.induction_on with | H c => ?_
  induction y using QuotientAddGroup.induction_on with | H c' => ?_
  show (F (QuotientAddGroup.mk c + QuotientAddGroup.mk c' : H2 G A)).val =
    addRows G A (F (QuotientAddGroup.mk c : H2 G A)).val (F (QuotientAddGroup.mk c' : H2 G A)).val
  rw [← QuotientAddGroup.mk_add, F_mk, F_mk, F_mk, add_rows]
  rfl

end OMA.Proof_mo_66473

open OMA.Proof_mo_66473 in
theorem OMA.solution : type_of% @OMA.S_mo_66473.main := main_proof
