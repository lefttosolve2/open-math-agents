import OMAStatements.S_mo_248906
import Mathlib

/-!
Part 1: given a totally real index-two overgroup, `g⁻¹ c g` lies in it but not in `H`, hence
`g⁻¹ c g c ∈ H`; conversely `H ∪ H c` is a subgroup because `c H c = H` (a consequence of
`g⁻¹ c g c ∈ H`), and it has the required properties.  Part 2 applies Part 1: `c` is central,
so `g⁻¹ c g c = 1`, and `c` does not preserve a CM type.  Part 3 is a direct computation of
`g⁻¹ c g` in the generalized dihedral group, again with Part 1.  Part 4 uses `ZMod 3` and the
trivial group.
-/

open OMA.S_mo_248906 in
theorem OMA.solution : type_of% @OMA.S_mo_248906.main := by
  have part1 : ∀ {G : Type} [Group G] (c : G), c * c = 1 → ∀ (H : Subgroup' G),
      IsCMSubfield c H ↔ (¬ H.carrier c ∧ ∀ g : G, H.carrier (g⁻¹ * c * g * c)) := by
    intro G _ c hc H
    unfold IsCMSubfield
    constructor
    · rintro ⟨Hp, _, hreal, himag, hidx⟩
      have hc' : ¬ H.carrier c := by
        have h1 := himag 1
        have e : (1 : G)⁻¹ * c * 1 = c := by group
        rw [e] at h1
        exact h1
      refine ⟨hc', fun g => ?_⟩
      rcases hidx _ (hreal g) with h | h
      · exact absurd h (himag g)
      · exact h
    · rintro ⟨hc', hg⟩
      have hconj : ∀ h, H.carrier h → H.carrier (c * h * c) := by
        intro h hh
        have h1 := H.mul_mem hh (hg h)
        have e : h * (h⁻¹ * c * h * c) = c * h * c := by group
        rw [e] at h1
        exact h1
      refine ⟨{ carrier := fun h => H.carrier h ∨ H.carrier (h * c)
                one_mem := Or.inl H.one_mem
                mul_mem := fun {a b} ha hb => ?_
                inv_mem := fun {a} ha => ?_ }, fun h hh => Or.inl hh, ?_, ?_, fun h hh => hh⟩
      · rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (H.mul_mem ha hb)
        · refine Or.inr ?_
          have h1 := H.mul_mem ha hb
          have e : a * (b * c) = a * b * c := by group
          rw [e] at h1
          exact h1
        · refine Or.inr ?_
          have h1 := H.mul_mem ha (hconj b hb)
          have e : a * c * (c * b * c) = a * b * c := by
            calc a * c * (c * b * c) = a * (c * c) * b * c := by group
              _ = a * b * c := by rw [hc, mul_one]
          rw [e] at h1
          exact h1
        · refine Or.inl ?_
          have h1 := H.mul_mem ha (hconj (b * c) hb)
          have e : a * c * (c * (b * c) * c) = a * b := by
            calc a * c * (c * (b * c) * c) = a * (c * c) * b * (c * c) := by group
              _ = a * b := by rw [hc, mul_one, mul_one]
          rw [e] at h1
          exact h1
      · rcases ha with ha | ha
        · exact Or.inl (H.inv_mem ha)
        · refine Or.inr ?_
          have h1 := hconj _ (H.inv_mem ha)
          have e : c * (a * c)⁻¹ * c = a⁻¹ * c := by group
          rw [e] at h1
          exact h1
      · intro g
        exact Or.inr (hg g)
      · intro g hgm
        have h1 := H.mul_mem (H.inv_mem hgm) (hg g)
        have e : (g⁻¹ * c * g)⁻¹ * (g⁻¹ * c * g * c) = c := by group
        rw [e] at h1
        exact hc' h1
  have part2 : ∀ {G Φ : Type} [Group G] (S : CMTypeSystem G Φ) (Ψ : Φ → Prop),
      Nonempty Φ → IsCMType S Ψ →
      IsCMSubfield S.c (reflexSubgroup S Ψ) ∧
      (∀ {X : Type} (conj : X → X) (x : X), cmPairConj S conj (Ψ, x) ≠ (Ψ, x)) := by
    intro G Φ _ S Ψ hne hΨ
    obtain ⟨φ₀⟩ := hne
    refine ⟨(part1 S.c S.c_sq _).2 ⟨?_, ?_⟩, ?_⟩
    · intro h
      have h1 : Ψ (S.act S.c φ₀) ↔ Ψ φ₀ := h φ₀
      have h2 : Ψ φ₀ ↔ ¬ Ψ (S.act S.c φ₀) := hΨ φ₀
      tauto
    · intro g
      have e : g⁻¹ * S.c * g * S.c = 1 := by
        calc g⁻¹ * S.c * g * S.c = g⁻¹ * (S.c * g) * S.c := by group
          _ = g⁻¹ * (g * S.c) * S.c := by rw [S.c_central g]
          _ = S.c * S.c := by group
          _ = 1 := S.c_sq
      rw [e]
      exact (reflexSubgroup S Ψ).one_mem
    · intro X conj x h
      have h1 := congrArg Prod.fst h
      have h2 : Ψ (S.act S.c φ₀) = Ψ φ₀ := congrFun h1 φ₀
      have h3 : Ψ φ₀ ↔ ¬ Ψ (S.act S.c φ₀) := hΨ φ₀
      rw [h2] at h3
      tauto
  have part3 : ∀ (C : Type) [AddCommGroup C],
      IsReal (dihConj C) (dihNoEndSubgroup C) ∧
      (IsTotallyReal (dihConj C) (dihNoEndSubgroup C) ↔ ∀ x : C, x + x = 0) ∧
      (IsCMSubfield (dihConj C) (dihEndSubgroup C) ↔ ∀ x : C, x + x = 0) := by
    intro C _
    have hneg : ∀ a : C, (-a + 0 - a = 0) ↔ a + a = 0 := by
      intro a
      constructor
      · intro h
        have e : a + a = -(-a + 0 - a) := by abel
        rw [e, h, neg_zero]
      · intro h
        have e : -a + 0 - a = -(a + a) := by abel
        rw [e, h, neg_zero]
    have hpos : ∀ a : C, (a - 0 + a = 0) ↔ a + a = 0 := by
      intro a
      rw [sub_zero]
    have hcc : dihConj C * dihConj C = 1 :=
      Prod.ext (sub_self (0 : C) : (0 : C) - 0 = 0) rfl
    refine ⟨Or.inr rfl, ?_, ?_⟩
    · constructor
      · intro h a
        have h1 : ((a - 0 + a, true) : GenDihedral C) = (0, false) ∨
            ((a - 0 + a, true) : GenDihedral C) = (0, true) := h (a, true)
        rcases h1 with h1 | h1
        · exact absurd (Prod.mk.inj h1).2 (by decide)
        · exact (hpos a).1 (Prod.mk.inj h1).1
      · intro h g
        obtain ⟨a, s⟩ := g
        cases s
        · exact Or.inr (Prod.ext ((hneg a).2 (h a)) rfl)
        · exact Or.inr (Prod.ext ((hpos a).2 (h a)) rfl)
    · rw [part1 (dihConj C) hcc (dihEndSubgroup C)]
      constructor
      · rintro ⟨_, h⟩ a
        have h1 : ((-a + 0 - a - 0, false) : GenDihedral C) = (0, false) := h (a, false)
        have h2 : -a + 0 - a - 0 = 0 := (Prod.mk.inj h1).1
        rw [sub_zero] at h2
        exact (hneg a).1 h2
      · intro h
        refine ⟨?_, ?_⟩
        · intro hc
          exact absurd (Prod.mk.inj (hc : ((0 : C), true) = ((0 : C), false))).2 (by decide)
        · rintro ⟨a, s⟩
          cases s
          · exact Prod.ext (by
              show -a + 0 - a - 0 = (0 : C)
              rw [sub_zero]
              exact (hneg a).2 (h a)) rfl
          · exact Prod.ext (by
              show a - 0 + a - 0 = (0 : C)
              rw [sub_zero, sub_zero]
              exact h a) rfl
  have n3 := @part3 (ZMod 3) inferInstance
  have p3 := @part3 PUnit inferInstance
  refine ⟨part1, part2, part3, ZMod 3, inferInstance, PUnit, inferInstance, n3.1, ?_, ?_,
    p3.2.1.2 (fun _ => rfl), p3.2.2.2 (fun _ => rfl)⟩
  · exact fun h => absurd (n3.2.1.1 h 1) (by decide)
  · exact fun h => absurd (n3.2.2.1 h 1) (by decide)
