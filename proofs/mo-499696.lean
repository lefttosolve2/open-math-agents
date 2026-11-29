import OMAStatements.S_mo_499696
import Mathlib

open OMA.S_mo_499696

namespace OMA.P499696

open unitInterval

lemma clopen_of_open_compact {W : Set I} (ho : IsOpen W) (hc : IsCompact W) :
    W = ∅ ∨ W = Set.univ :=
  isClopen_iff.mp ⟨hc.isClosed, ho⟩

/-- In a proper open subspace of `[0,1]`, the only quasi-compact open is `∅`. -/
lemma sub_open_compact {U : Set I} (hU : IsOpen U) (hne : U ≠ Set.univ) (W : Set U)
    (ho : IsOpen W) (hc : IsCompact W) : W = ∅ := by
  have h1 : IsCompact ((Subtype.val : U → I) '' W) := hc.image continuous_subtype_val
  have h2 : IsOpen ((Subtype.val : U → I) '' W) := hU.isOpenMap_subtype_val W ho
  rcases clopen_of_open_compact h2 h1 with h | h
  · exact Set.image_eq_empty.mp h
  · exfalso
    apply hne
    ext y
    simp only [Set.mem_univ, iff_true]
    have : y ∈ (Subtype.val : U → I) '' W := by rw [h]; trivial
    obtain ⟨z, -, rfl⟩ := this
    exact z.2

lemma sub_retro {U : Set I} (hU : IsOpen U) (hne : U ≠ Set.univ) (S : Set U) :
    RetroCompact S := by
  intro W ho hc
  rw [sub_open_compact hU hne W ho hc, Set.inter_empty]
  exact isCompact_empty

def C0 : Set I := {x | (x : ℝ) < 1 / 2}

lemma C0_open : IsOpen C0 := isOpen_lt continuous_subtype_val continuous_const

lemma sub_gc {U : Set I} (hU : IsOpen U) (hne : U ≠ Set.univ) :
    GloballyConstructible ((Subtype.val : U → I) ⁻¹' C0) := by
  refine ⟨1, fun _ => (Subtype.val : U → I) ⁻¹' C0, fun _ => ∅, ?_, ?_, ?_⟩
  · intro i
    exact ⟨C0_open.preimage continuous_subtype_val, sub_retro hU hne _⟩
  · intro i
    exact ⟨isOpen_empty, sub_retro hU hne _⟩
  · ext y
    simp

lemma C0_constructible : Constructible C0 := by
  intro x
  by_cases hx : x = 1
  · refine ⟨{y | y ≠ 0}, isOpen_ne, by rw [hx]; exact one_ne_zero, ?_⟩
    apply sub_gc isOpen_ne
    intro h
    have : (0 : I) ∈ ({y | y ≠ 0} : Set I) := by rw [h]; trivial
    exact this rfl
  · refine ⟨{y | y ≠ 1}, isOpen_ne, hx, ?_⟩
    apply sub_gc isOpen_ne
    intro h
    have : (1 : I) ∈ ({y | y ≠ 1} : Set I) := by rw [h]; trivial
    exact this rfl

lemma retro_open {V : Set I} (ho : IsOpen V) (hr : RetroCompact V) : V = ∅ ∨ V = Set.univ := by
  have := hr Set.univ isOpen_univ isCompact_univ
  rw [Set.inter_univ] at this
  exact clopen_of_open_compact ho this

lemma piece {U V : Set I} (hU : U = ∅ ∨ U = Set.univ) (hV : V = ∅ ∨ V = Set.univ) :
    ((0 : I) ∈ U ∩ (Set.univ \ V) ↔ (1 : I) ∈ U ∩ (Set.univ \ V)) := by
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;> simp

lemma C0_not_gc : ¬ GloballyConstructible C0 := by
  rintro ⟨n, U, V, hU, hV, hC⟩
  have key : ((0 : I) ∈ C0 ↔ (1 : I) ∈ C0) := by
    rw [hC, Set.mem_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (piece (retro_open (hU i).1 (hU i).2) (retro_open (hV i).1 (hV i).2)).mp hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, (piece (retro_open (hU i).1 (hU i).2) (retro_open (hV i).1 (hV i).2)).mpr hi⟩
  have h0 : (0 : I) ∈ C0 := by show ((0 : I) : ℝ) < 1 / 2; norm_num
  have h1 : (1 : I) ∉ C0 := by show ¬ (((1 : I) : ℝ) < 1 / 2); norm_num
  exact h1 (key.mp h0)

end OMA.P499696

open OMA.P499696 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro hmain
  exact C0_not_gc ((hmain unitInterval inferInstance C0).mp C0_constructible)
