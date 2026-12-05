import OMAStatements.S_mo_24011
import Mathlib
open OMA.S_mo_24011

theorem OMA.solution : type_of% @OMA.S_mo_24011.main := by
  classical
  intro G Q _ _ p hp
  constructor
  · refine ⟨fun x => if x = 1 then 1 else (hp x).choose, ?_, ?_⟩
    · simp
    · intro x
      by_cases h : x = 1
      · simp [h]
      · simp [h, (hp x).choose_spec]
  intro s hs
  obtain ⟨hs1, hs⟩ := hs
  have rep : ∀ t, Normalized p t → ∃ b : Q → p.ker, b 1 = 1 ∧ t = changed p s b := by
    intro t ht
    obtain ⟨ht1, ht⟩ := ht
    let b (x : Q) : p.ker := ⟨t x * (s x)⁻¹, by simp [MonoidHom.mem_ker, ht, hs]⟩
    refine ⟨b, Subtype.ext ?_, ?_⟩
    · simp [b, ht1, hs1]
    · funext x
      simp [changed, b]
  have trans (b : Q → p.ker) (x y : Q) : defect (changed p s b) x y =
      (b x : G) * twist s x (b y) * defect s x y * (b (x*y) : G)⁻¹ := by
    unfold defect changed twist
    group
  refine ⟨?_, ?_, ?_, ?_, ?_, rep, trans, ?_⟩
  · intro x a ha
    simpa [twist, MonoidHom.mem_ker, MonoidHom.mem_ker.mp ha]
  · intro x y
    simp [defect, MonoidHom.mem_ker, hs]
  · intro x
    simp [defect, hs1]
  · intro x y a
    unfold twist defect
    group
  · intro x y z
    unfold twist defect
    rw [mul_assoc x y z]
    group
  · constructor
    · rintro ⟨f, hf⟩
      obtain ⟨b, hb, he⟩ := rep f ⟨f.map_one, hf⟩
      refine ⟨b, hb, fun x y => ?_⟩
      rw [← trans, ← he]
      simp [defect]
    · rintro ⟨b, hb, h⟩
      let f : Q →* G := {
        toFun := changed p s b
        map_one' := by simp [changed, hb, hs1]
        map_mul' := by
          intro x y
          have e := (trans b x y).trans (h x y)
          exact (mul_inv_eq_one.mp e).symm }
      refine ⟨f, fun x => ?_⟩
      simp [f, changed, hs, MonoidHom.mem_ker.mp (b x).property]
