import OMAStatements.S_mo_180011

/-!
The statement is false for the field with three elements, where `PSL₂(𝔽₃)` is the alternating
group on four letters.

In `SL₂(𝔽₃)` let `a = !![0, -1; 1, 0]` and `b = !![1, 1; 0, 1]`. Their images `A`, `B` in
`PSL₂(𝔽₃)` have orders `2` and `3` (`a² = -1` is central, `b³ = 1`, and neither `a` nor `b` is
central). Every one of the `24` elements of `SL₂(𝔽₃)` is a word in `a` and `b`, so `A` and `B`
generate `PSL₂(𝔽₃)`.

But the elements `s` of `SL₂(𝔽₃)` with `s⁴ = 1` form a subgroup `Q` (the quaternion group) that
contains `a` and its conjugates by `b` and `b⁻¹ = b²`. So the three conjugates of `A` generate a
subgroup of the image of `Q`, and `B` is not in that image: the centre is `{1, a²}` and neither
`b` nor `b a²` has fourth power `1`.

All finite verifications are done by `decide` on the `24` elements of `SL₂(𝔽₃)`.
-/

namespace MO180011

abbrev G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def a : G := ⟨!![0, -1; 1, 0], by decide⟩

def b : G := ⟨!![1, 1; 0, 1], by decide⟩

/-- The value of a word in `a` (`true`) and `b` (`false`). -/
def ev (l : List Bool) : G := (l.map fun t => if t then a else b).prod

def words : List (List Bool) :=
  [[], [false], [true], [false, false], [false, true], [true, false], [true, true],
    [false, false, true], [false, true, false], [false, true, true], [true, false, false],
    [true, false, true], [true, true, true], [false, false, true, false],
    [false, false, true, true], [false, true, false, false], [false, true, true, true],
    [true, false, false, true], [true, false, true, true], [false, false, true, true, true],
    [false, true, false, false, true], [true, false, false, true, false],
    [true, false, false, true, true], [true, false, true, true, true]]

set_option maxRecDepth 100000 in
theorem all_words : ∀ s : G, ∃ l ∈ words, ev l = s := by decide

set_option maxRecDepth 100000 in
theorem center_char : ∀ z : G, (∀ g : G, g * z = z * g) → z = 1 ∨ z = a * a := by decide

set_option maxRecDepth 100000 in
theorem aa_central : ∀ g : G, g * (a * a) = a * a * g := by decide

set_option maxRecDepth 100000 in
theorem q_mul : ∀ s t : G, s ^ 4 = 1 → t ^ 4 = 1 → (s * t) ^ 4 = 1 := by decide

set_option maxRecDepth 100000 in
theorem b_not : ∀ s : G, s ^ 4 = 1 → b ≠ s ∧ b ≠ s * (a * a) := by decide

set_option maxRecDepth 100000 in
theorem ba_ne : b * a ≠ a * b := by decide

set_option maxRecDepth 100000 in
theorem b_cube : b ^ 3 = 1 := by decide

set_option maxRecDepth 100000 in
theorem b_bb : b * (b * b) = 1 := by decide

set_option maxRecDepth 100000 in
theorem a_four : a ^ 4 = 1 := by decide

set_option maxRecDepth 100000 in
theorem conj_four : (b * a * (b * b)) ^ 4 = 1 := by decide

set_option maxRecDepth 100000 in
theorem conj_four' : (b * b * a * b) ^ 4 = 1 := by decide

theorem b_inv : b⁻¹ = b * b := inv_eq_of_mul_eq_one_right b_bb

/-- The projection to `PSL₂(𝔽₃)`. -/
abbrev proj : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)

theorem ev_mem (l : List Bool) :
    proj (ev l) ∈ Subgroup.closure ({proj a, proj b} : Set (G ⧸ Subgroup.center G)) := by
  induction l with
  | nil =>
    have h : ev [] = 1 := rfl
    rw [h, map_one]
    exact Subgroup.one_mem _
  | cons t l ih =>
    have h : ev (t :: l) = (if t then a else b) * ev l := by
      simp [ev]
    rw [h, map_mul]
    refine Subgroup.mul_mem _ ?_ ih
    cases t
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)

/-- The elements of fourth power `1` (the quaternion group). -/
def Q : Subgroup G where
  carrier := {s | s ^ 4 = 1}
  mul_mem' := fun {s t} hs ht => q_mul s t hs ht
  one_mem' := one_pow 4
  inv_mem' := fun {s} hs => by
    show s⁻¹ ^ 4 = 1
    rw [inv_pow, show s ^ 4 = 1 from hs, inv_one]

theorem mem_Q {s : G} : s ∈ Q ↔ s ^ 4 = 1 := Iff.rfl

end MO180011

open MO180011 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180011.main) := by
  intro h
  have ha2 : a * a ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr aa_central
  have ha_not : a ∉ Subgroup.center G := fun hc =>
    ba_ne (Subgroup.mem_center_iff.mp hc b)
  have hb_not : b ∉ Subgroup.center G := fun hc =>
    ba_ne (Subgroup.mem_center_iff.mp hc a).symm
  have hA : orderOf (proj a) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · rw [pow_two, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr ha2
    · intro h1
      exact ha_not ((QuotientGroup.eq_one_iff _).mp h1)
  have hB : orderOf (proj b) = 3 := by
    refine orderOf_eq_prime ?_ ?_
    · rw [← map_pow, b_cube, map_one]
    · intro h1
      exact hb_not ((QuotientGroup.eq_one_iff _).mp h1)
  have hgen : Subgroup.closure ({proj a, proj b} : Set (G ⧸ Subgroup.center G)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨l, -, rfl⟩ := all_words s
    exact ev_mem l
  have hmain := (h (ZMod 3) (proj a) (proj b) hA hB).mpr hgen
  have hle : Subgroup.closure
      ({proj a, proj b * proj a * (proj b)⁻¹, (proj b)⁻¹ * proj a * proj b} :
        Set (G ⧸ Subgroup.center G)) ≤ Q.map proj := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Subgroup.mem_map_of_mem proj (mem_Q.mpr a_four)
    · have e : proj b * proj a * (proj b)⁻¹ = proj (b * a * (b * b)) := by
        rw [← map_inv, b_inv, ← map_mul, ← map_mul]
      rw [e]
      exact Subgroup.mem_map_of_mem proj (mem_Q.mpr conj_four)
    · have e : (proj b)⁻¹ * proj a * proj b = proj (b * b * a * b) := by
        rw [← map_inv, b_inv, ← map_mul, ← map_mul]
      rw [e]
      exact Subgroup.mem_map_of_mem proj (mem_Q.mpr conj_four')
  have hb_in : proj b ∈ Q.map proj := hle (by rw [hmain]; exact Subgroup.mem_top _)
  obtain ⟨s, hs, hsb⟩ := Subgroup.mem_map.mp hb_in
  have hc : s⁻¹ * b ∈ Subgroup.center G := QuotientGroup.eq.mp hsb
  have hbs : b = s * (s⁻¹ * b) := (mul_inv_cancel_left s b).symm
  have hn := b_not s (mem_Q.mp hs)
  rcases center_char _ (Subgroup.mem_center_iff.mp hc) with h1 | h1
  · rw [h1, mul_one] at hbs
    exact hn.1 hbs
  · rw [h1] at hbs
    exact hn.2 hbs
