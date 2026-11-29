import OMAStatements.S_mo_235376
import Mathlib

-- Problem mo-235376: a subnormal series that cycles with period 2 and has no two consecutive
-- isomorphic terms.
-- Construction (after a comment by Derek Holt on the question): G is the group of all sequences in
-- Z/4 (written multiplicatively). H (2m) is the set of sequences vanishing below m, and H (2m+1)
-- additionally has its m-th entry in the subgroup of order 2. Shifting by one place gives
-- H (n+2) ≅ H n. The even terms have the property that every element of order dividing 2 is a
-- square, while the odd terms do not (the sequence with a single entry 2 at place m), so
-- consecutive terms are not isomorphic.

namespace OMA.P_mo_235376

abbrev C4 := Multiplicative (ZMod 4)

abbrev G := ℕ → C4

def H (n : ℕ) : Subgroup G where
  carrier := {f | ∀ j, (2 * j + 2 ≤ n → f j = 1) ∧ (2 * j + 1 = n → f j ^ 2 = 1)}
  one_mem' := by intro j; simp
  mul_mem' := by
    intro a b ha hb j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [(ha j).1 h, (hb j).1 h]
    · simp [mul_pow, (ha j).2 h, (hb j).2 h]
  inv_mem' := by
    intro a ha j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [(ha j).1 h]
    · simp [inv_pow, (ha j).2 h]

theorem mem_H {n : ℕ} {f : G} :
    f ∈ H n ↔ ∀ j, (2 * j + 2 ≤ n → f j = 1) ∧ (2 * j + 1 = n → f j ^ 2 = 1) := Iff.rfl

theorem H_zero : H 0 = ⊤ := by
  ext f
  simp only [mem_H, Subgroup.mem_top, iff_true]
  intro j
  constructor <;> intro h <;> omega

theorem H_le (n : ℕ) : H (n + 1) ≤ H n := by
  intro f hf j
  refine ⟨fun h => (hf j).1 (by omega), fun h => ?_⟩
  rw [(hf j).1 (by omega), one_pow]

theorem c4_facts :
    (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1 ∧ (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1 ∧
      Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 ∧
      (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = Multiplicative.ofAdd (2 : ZMod 4) := by
  decide

theorem c4_sq_one (a : C4) (h : a ^ 2 = 1) (h1 : a ≠ 1) : a = Multiplicative.ofAdd (2 : ZMod 4) := by
  revert a; decide

theorem H_lt (n : ℕ) : H (n + 1) < H n := by
  refine lt_of_le_of_ne (H_le n) ?_
  intro heq
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- n = 2m: the sequence with entry 1 at m lies in H (2m) but not in H (2m+1)
    have hmem : Pi.mulSingle m (Multiplicative.ofAdd (1 : ZMod 4)) ∈ H (2 * m) := by
      intro j
      refine ⟨fun h => ?_, fun h => by omega⟩
      rw [Pi.mulSingle_eq_of_ne (by omega)]
    rw [← heq] at hmem
    have := (hmem m).2 rfl
    rw [Pi.mulSingle_eq_same] at this
    exact c4_facts.1 this
  · have hmem : Pi.mulSingle m (Multiplicative.ofAdd (2 : ZMod 4)) ∈ H (2 * m + 1) := by
      intro j
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [Pi.mulSingle_eq_of_ne (by omega)]
      · have : j = m := by omega
        subst this
        rw [Pi.mulSingle_eq_same]
        exact c4_facts.2.1
    rw [← heq] at hmem
    have := (hmem m).1 (by omega)
    rw [Pi.mulSingle_eq_same] at this
    exact c4_facts.2.2.1 this

/-- Shift right by one place, inserting `1` at place `0`. -/
def shiftR (f : G) : G := fun j => Nat.casesOn j 1 f

/-- Shift left by one place. -/
def shiftL (g : G) : G := fun j => g (j + 1)

def shiftEquiv (n : ℕ) : H (n + 2) ≃* H n where
  toFun g := ⟨shiftL g.1, by
    intro j
    obtain ⟨g, hg⟩ := g
    exact ⟨fun h => (hg (j + 1)).1 (by omega), fun h => (hg (j + 1)).2 (by omega)⟩⟩
  invFun f := ⟨shiftR f.1, by
    intro j
    obtain ⟨f, hf⟩ := f
    cases j with
    | zero => exact ⟨fun _ => rfl, fun _ => by simp [shiftR]⟩
    | succ j => exact ⟨fun h => (hf j).1 (by omega), fun h => (hf j).2 (by omega)⟩⟩
  left_inv g := by
    obtain ⟨g, hg⟩ := g
    apply Subtype.ext
    funext j
    cases j with
    | zero => exact ((hg 0).1 (by omega)).symm
    | succ j => rfl
  right_inv f := rfl
  map_mul' a b := rfl

/-- Every element of order dividing two is a square. -/
def SqProp (K : Type) [Group K] : Prop := ∀ x : K, x ^ 2 = 1 → ∃ y : K, x = y ^ 2

theorem SqProp.transfer {K L : Type} [Group K] [Group L] (e : K ≃* L) (h : SqProp K) : SqProp L := by
  intro x hx
  obtain ⟨y, hy⟩ := h (e.symm x) (by rw [← map_pow, hx, map_one])
  exact ⟨e y, by rw [← map_pow, ← hy, MulEquiv.apply_symm_apply]⟩

theorem sq_even (m : ℕ) : SqProp (H (2 * m)) := by
  rintro ⟨x, hx⟩ hx2
  have hx2' : ∀ j, x j ^ 2 = 1 := fun j => by
    have := congrArg (fun z : H (2 * m) => (z : G) j) hx2
    simpa using this
  let y : G := fun j => if x j = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 4)
  have hy : y ∈ H (2 * m) := by
    intro j
    refine ⟨fun h => ?_, fun h => by omega⟩
    simp [y, (hx j).1 h]
  refine ⟨⟨y, hy⟩, ?_⟩
  apply Subtype.ext
  funext j
  show x j = y j ^ 2
  by_cases h : x j = 1
  · simp [y, h]
  · simp only [y, h, if_false]
    rw [c4_facts.2.2.2, c4_sq_one _ (hx2' j) h]

theorem not_sq_odd (m : ℕ) : ¬ SqProp (H (2 * m + 1)) := by
  intro hP
  have hmem : Pi.mulSingle m (Multiplicative.ofAdd (2 : ZMod 4)) ∈ H (2 * m + 1) := by
    intro j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Pi.mulSingle_eq_of_ne (by omega)]
    · have : j = m := by omega
      subst this
      rw [Pi.mulSingle_eq_same]
      exact c4_facts.2.1
  obtain ⟨⟨y, hy⟩, hxy⟩ := hP ⟨_, hmem⟩ (by
    apply Subtype.ext
    funext j
    show ((Pi.mulSingle m (Multiplicative.ofAdd (2 : ZMod 4)) : G) j) ^ 2 = 1
    by_cases hj : j = m
    · subst hj; rw [Pi.mulSingle_eq_same]; exact c4_facts.2.1
    · rw [Pi.mulSingle_eq_of_ne hj, one_pow])
  have h1 := congrArg (fun z : H (2 * m + 1) => (z : G) m) hxy
  simp only [Pi.mulSingle_eq_same] at h1
  have h2 : y m ^ 2 = 1 := (hy m).2 rfl
  have h3 : (Multiplicative.ofAdd (2 : ZMod 4)) = y m ^ 2 := by simpa using h1
  exact c4_facts.2.2.1 (h3.trans h2)

theorem not_iso (n : ℕ) : IsEmpty (H (n + 1) ≃* H n) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact not_sq_odd m ((sq_even m).transfer e.symm)
  · have : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [this] at e
    exact not_sq_odd m ((sq_even (m + 1)).transfer e)

end OMA.P_mo_235376

theorem OMA.solution : type_of% @OMA.S_mo_235376.main := by
  refine ⟨OMA.P_mo_235376.G, inferInstance, OMA.P_mo_235376.H, 2, by norm_num,
    OMA.P_mo_235376.H_zero, OMA.P_mo_235376.H_lt, fun i => Subgroup.normal_of_isMulCommutative _,
    fun i => ⟨OMA.P_mo_235376.shiftEquiv i⟩, OMA.P_mo_235376.not_iso⟩
