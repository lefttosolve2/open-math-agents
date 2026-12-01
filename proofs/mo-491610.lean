import OMAStatements.S_mo_491610

open OMA.S_mo_491610

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_491610.main := by
  have char : ∀ S : Finset (Fin 3 → ZMod 3),
      InFlat S 1 ↔ (S.card ≤ 1 ∨ ∃ a ∈ S, ∃ b ∈ S,
        ∀ p ∈ (S : Set (Fin 3 → ZMod 3)), ∃ r : ZMod 3, p = r • (b -ᵥ a) +ᵥ a) := by
    intro S
    constructor
    · intro h
      by_cases hc : S.card ≤ 1
      · exact Or.inl hc
      · right
        have h2 : 1 < S.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
        refine ⟨a, ha, b, hb, ?_⟩
        have hcoll : Collinear (ZMod 3) (S : Set (Fin 3 → ZMod 3)) := h
        obtain ⟨v, hv⟩ := (collinear_iff_of_mem (k := ZMod 3) ha).1 hcoll
        obtain ⟨rb, hbv⟩ := hv b hb
        have hbva : b -ᵥ a = rb • v := (eq_vadd_iff_vsub_eq b (rb • v) a).1 hbv
        have hne : b -ᵥ a ≠ 0 := vsub_ne_zero.2 hab
        have hrb : rb ≠ 0 := by
          intro h0
          apply hne
          rw [hbva, h0, zero_smul]
        intro p hp
        obtain ⟨r, hpr⟩ := hv p hp
        have hpva : p -ᵥ a = r • v := (eq_vadd_iff_vsub_eq p (r • v) a).1 hpr
        refine ⟨r * rb⁻¹, (eq_vadd_iff_vsub_eq p (r * rb⁻¹ • (b -ᵥ a)) a).2 ?_⟩
        rw [hpva, hbva, smul_smul, mul_assoc, inv_mul_cancel₀ hrb, mul_one]
    · intro h
      rcases h with hc | ⟨a, ha, b, hb, h⟩
      · rcases Finset.eq_empty_or_nonempty S with rfl | ⟨a, ha⟩
        · exact collinear_empty _ _
        · have hsub : (S : Set (Fin 3 → ZMod 3)) ⊆ {a} := by
            intro x hx
            have hxa := Finset.card_le_one_iff.1 hc hx ha
            simp [hxa]
          exact (collinear_singleton (k := ZMod 3) a).subset hsub
      · exact (collinear_iff_of_mem (k := ZMod 3) ha).2 ⟨b -ᵥ a, h⟩
  let A : Finset (Fin 3 → ZMod 3) :=
    {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![1,0,0], ![1,0,1], ![1,1,2], ![1,2,2], ![2,1,2]}
  have hcard : A.card = 9 := by decide
  have hgen : (A.powerset.filter (fun S : Finset (Fin 3 → ZMod 3) => S.card = 3 ∧
      (S.card ≤ 1 ∨ ∃ a ∈ S, ∃ b ∈ S,
        ∀ p ∈ (S : Set (Fin 3 → ZMod 3)), ∃ r : ZMod 3, p = r • (b -ᵥ a) +ᵥ a))).card = 0 := by
    decide
  have hmult : ∀ p : Fin 3 → ZMod 3, p ∉ A →
      ((insert p A).powerset.filter (fun S : Finset (Fin 3 → ZMod 3) => S.card = 3 ∧
        (S.card ≤ 1 ∨ ∃ a ∈ S, ∃ b ∈ S,
          ∀ q ∈ (S : Set (Fin 3 → ZMod 3)), ∃ r : ZMod 3, q = r • (b -ᵥ a) +ᵥ a))).card = 2 := by
    decide
  refine ⟨3, 3, 3, 2, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · refine ⟨?_, ?_⟩
    · rw [hcard]; decide
    · intro S hS hcard3 hflat
      have hd := (char S).1 hflat
      have hmem : S ∈ A.powerset.filter (fun T : Finset (Fin 3 → ZMod 3) => T.card = 3 ∧
          (T.card ≤ 1 ∨ ∃ a ∈ T, ∃ b ∈ T,
            ∀ p ∈ (T : Set (Fin 3 → ZMod 3)), ∃ r : ZMod 3, p = r • (b -ᵥ a) +ᵥ a)) :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS, hcard3, hd⟩
      rw [Finset.card_eq_zero.1 hgen] at hmem
      exact Finset.not_mem_empty _ hmem
  · exact ⟨![0,0,2], by decide⟩
  · decide
  · intro p hp
    show ((insert p A).powerset.filter (fun S : Finset (Fin 3 → ZMod 3) =>
        S.card = 3 ∧ InFlat S 1)).card = 2
    rw [Finset.filter_congr (fun S _ => by simp only [char S])]
    exact hmult p hp
