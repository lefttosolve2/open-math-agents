import OMAStatements.S_mo_260270

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  intro G _ _ g
  constructor
  · rintro ⟨P, hP, hp, hg⟩
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI := (P.nontrivial_iff_ne_bot).mpr hP
    let Z := center P
    letI : Nontrivial Z := hp.center_nontrivial
    let E : Subgroup G := {
      carrier := {x | x ∈ P ∧ (∀ y ∈ P, Commute y x) ∧ x^2 = 1}
      one_mem' := ⟨P.one_mem, fun y _ => by show y * 1 = 1 * y; simp, one_pow _⟩
      mul_mem' := by
        intro a b ha hb
        exact ⟨P.mul_mem ha.1 hb.1, fun y hy => (ha.2.1 y hy).mul_right (hb.2.1 y hy),
          by rw [(ha.2.1 b hb.1).symm.mul_pow, ha.2.2, hb.2.2, one_mul]⟩
      inv_mem' := by
        intro a ha
        exact ⟨P.inv_mem ha.1, fun y hy => (ha.2.1 y hy).inv_right,
          by rw [inv_pow, ha.2.2, inv_one]⟩ }
    have hE : E ≠ ⊥ := by
      obtain ⟨a, ha⟩ := exists_ne (1 : Z)
      have ha2 : 2 ∣ orderOf a := (hp.to_subgroup Z).dvd_orderOf ha
      let z := a ^ (orderOf a / 2)
      have hz : orderOf z = 2 := orderOf_pow_orderOf_div (orderOf_pos a).ne' ha2
      have hzn : z ≠ 1 := by intro h; simp [h] at hz
      have hzs : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
      apply (E.nontrivial_iff_ne_bot).mp
      refine E.nontrivial_iff_exists_ne_one.mpr ⟨((z : P) : G), ?_, ?_⟩
      · refine ⟨(z : P).property, ?_, congrArg (fun t : Z => ((t : P) : G)) hzs⟩
        intro y hy
        exact congrArg Subtype.val ((mem_center_iff.mp z.property) (⟨y,hy⟩ : P))
      · intro h
        apply hzn
        exact Subtype.ext (Subtype.ext h)
    have hmem (a : G) (h : a ∈ normalizer (P : Set G)) :
        ∀ x ∈ E, (MulAut.conj a) x ∈ E := by
      intro x hx
      have h' : ∀ y : G, y ∈ P ↔ MulAut.conj a y ∈ P := (mem_set_normalizer_iff.mp h)
      refine ⟨(h' x).mp hx.1, ?_, by rw [← map_pow, hx.2.2, map_one]⟩
      intro y hy
      obtain ⟨z,rfl⟩ := (MulAut.conj a).surjective y
      exact (hx.2.1 z ((h' z).mpr hy)).map (MulAut.conj a)
    refine ⟨E, hE, fun x hx => hx.2.2, ?_⟩
    rw [mem_set_normalizer_iff]
    intro x
    refine ⟨hmem g hg x, ?_⟩
    intro hx
    have h := hmem g⁻¹ (inv_mem hg) (MulAut.conj g x) hx
    simpa [MulAut.conj_apply, mul_assoc] using h
  · rintro ⟨E, hE, h2, hg⟩
    refine ⟨E, hE, fun x => ⟨1, ?_⟩, hg⟩
    apply Subtype.ext
    simpa using h2 (x : G) x.2
