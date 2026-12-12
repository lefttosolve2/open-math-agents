import OMAStatements.S_mo_248906
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_248906

namespace OMA.P_mo_248906

theorem cm_iff {G : Type} [Group G] (c : G) (hc : c * c = 1) (H : Subgroup' G) :
    IsCMSubfield c H ↔ (¬ H.carrier c ∧ ∀ g : G, H.carrier (g⁻¹ * c * g * c)) := by
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  constructor
  · rintro ⟨K, _, hr, hi, hcoset⟩
    refine ⟨?_, fun g => (hcoset _ (hr g)).resolve_left (hi g)⟩
    simpa using hi 1
  · rintro ⟨hn, hconj⟩
    have hstable (a : G) (ha : H.carrier a) : H.carrier (c * a * c) := by
      have h := H.mul_mem ha (hconj a)
      rwa [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h
    have hcancel (a b : G) : (a * c) * (c * b) = a * b := by
      rw [mul_assoc, ← mul_assoc c c b, hc, one_mul]
    let K : Subgroup' G :=
      { carrier := fun a => H.carrier a ∨ H.carrier (a * c)
        one_mem := Or.inl H.one_mem
        mul_mem := by
          intro a b ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact Or.inl (H.mul_mem ha hb)
          · exact Or.inr (by simpa only [mul_assoc] using H.mul_mem ha hb)
          · apply Or.inr
            rw [mul_assoc, ← hcancel a (b * c), ← mul_assoc c b c]
            exact H.mul_mem ha (hstable b hb)
          · apply Or.inl
            have h := hstable (b * c) hb
            rw [mul_assoc, mul_assoc, hc, mul_one] at h
            rw [← hcancel a b]
            exact H.mul_mem ha h
        inv_mem := by
          intro a ha
          rcases ha with ha | ha
          · exact Or.inl (H.inv_mem ha)
          · apply Or.inr
            have h := H.inv_mem ha
            rw [mul_inv_rev, hcinv] at h
            have h' := hstable _ h
            rwa [← mul_assoc c c a⁻¹, hc, one_mul] at h' }
    refine ⟨K, fun _ h => Or.inl h, fun g => Or.inr (hconj g), ?_, fun _ h => h⟩
    intro g hg
    have h := H.mul_mem (H.inv_mem hg) (hconj g)
    rw [← mul_assoc ((g⁻¹ * c * g)⁻¹) (g⁻¹ * c * g) c, inv_mul_cancel, one_mul] at h
    exact hn h

theorem reflex_cm {G Φ : Type} [Group G] (S : CMTypeSystem G Φ) (Ψ : Φ → Prop)
    (hne : Nonempty Φ) (ht : IsCMType S Ψ) :
    IsCMSubfield S.c (reflexSubgroup S Ψ) ∧
      (∀ {X : Type} (conj : X → X) (x : X), cmPairConj S conj (Ψ, x) ≠ (Ψ, x)) := by
  have hn : ¬ (reflexSubgroup S Ψ).carrier S.c := by
    intro hs
    obtain ⟨φ⟩ := hne
    have h := (hs φ).trans (ht φ)
    exact (fun hp => (h.mp hp) hp) (h.mpr (fun hp => (h.mp hp) hp))
  refine ⟨(cm_iff S.c S.c_sq _).mpr ⟨hn, fun g => ?_⟩, ?_⟩
  · rw [mul_assoc g⁻¹, ← S.c_central g, ← mul_assoc, inv_mul_cancel, one_mul,
      S.c_sq]
    exact (reflexSubgroup S Ψ).one_mem
  · intro X conj x heq
    apply hn
    intro φ
    exact Iff.of_eq (congrArg (fun p : (Φ → Prop) × X => p.1 φ) heq)

theorem dih_sq (C : Type) [AddCommGroup C] : dihConj C * dihConj C = 1 := by
  exact Prod.ext (sub_self (0 : C)) rfl

theorem dih_fixed_iff {C : Type} [AddCommGroup C] (g : GenDihedral C) :
    g⁻¹ * dihConj C * g = dihConj C ↔ g.1 + g.1 = 0 := by
  obtain ⟨a, b⟩ := g
  cases b
  · change ((-a + 0 - a, true) : C × Bool) = (0, true) ↔ a + a = 0
    have h : -a + 0 - a = -(a + a) := by abel
    rw [h]
    constructor
    · intro he
      exact neg_eq_zero.mp (congrArg Prod.fst he)
    · intro he
      exact Prod.ext (by rw [he, neg_zero]) rfl
  · change ((a - 0 + a, true) : C × Bool) = (0, true) ↔ a + a = 0
    rw [sub_zero]
    exact ⟨congrArg Prod.fst, fun h => Prod.ext h rfl⟩

theorem dih_parts (C : Type) [AddCommGroup C] :
    IsReal (dihConj C) (dihNoEndSubgroup C) ∧
      (IsTotallyReal (dihConj C) (dihNoEndSubgroup C) ↔ ∀ x : C, x + x = 0) ∧
      (IsCMSubfield (dihConj C) (dihEndSubgroup C) ↔ ∀ x : C, x + x = 0) := by
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · constructor
    · intro hr a
      have hg := hr (a, false)
      rcases hg with h | h
      · have hb : true = false := congrArg Prod.snd h
        cases hb
      · exact (dih_fixed_iff (a, false)).mp h
    · intro hexp g
      exact Or.inr ((dih_fixed_iff g).mpr (hexp g.1))
  · rw [cm_iff _ (dih_sq C)]
    have hn : ¬ (dihEndSubgroup C).carrier (dihConj C) := by
      intro h
      have hb : true = false := congrArg Prod.snd h
      cases hb
    refine ⟨fun h a => ?_, fun hexp => ⟨hn, fun g => ?_⟩⟩
    · have he := h.2 (a, false)
      change _ * dihConj C = 1 at he
      have he' := congrArg (fun k : GenDihedral C => k * dihConj C) he
      rw [mul_assoc, dih_sq, mul_one, one_mul] at he'
      exact (dih_fixed_iff (a, false)).mp he'
    · change _ * dihConj C = 1
      rw [(dih_fixed_iff g).mpr (hexp g.1), dih_sq]

end OMA.P_mo_248906

open OMA.P_mo_248906

theorem OMA.solution : type_of% @OMA.S_mo_248906.main := by
  refine ⟨fun c hc H => cm_iff c hc H, fun S Ψ hn ht => reflex_cm S Ψ hn ht, dih_parts, ?_⟩
  have hneg : ¬ (∀ x : ZMod 3, x + x = 0) := by
    intro h
    exact (by decide +kernel : (1 : ZMod 3) + 1 ≠ 0) (h 1)
  have hpos : ∀ x : ZMod 2, x + x = 0 := by decide +kernel
  obtain ⟨hr, htr, hcm⟩ := dih_parts (ZMod 3)
  obtain ⟨_, hp, hc⟩ := dih_parts (ZMod 2)
  exact ⟨ZMod 3, inferInstance, ZMod 2, inferInstance, hr,
    fun h => hneg (htr.mp h), fun h => hneg (hcm.mp h), hp.mpr hpos, hc.mpr hpos⟩
