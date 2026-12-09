import OMAStatements.S_mo_515405
import Mathlib

namespace OrbitCounterexample

abbrev G := ZMod 2 × ZMod 8

abbrev groupOf (s : Finset G) (hs : (0 : G) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x+y ∈ s) ∧
    (∀ x ∈ s, -x ∈ s)) : AddSubgroup G where
  carrier := ↑s
  zero_mem' := hs.1
  add_mem' := fun ha hb => hs.2.1 _ ha _ hb
  neg_mem' := hs.2.2 _

abbrev as : Finset G := Finset.univ.filter (fun x => x.1 = 0)
abbrev bs : Finset G := {0, (1,0)}
abbrev cs : Finset G := {0, (1,2), (0,4), (1,6)}
abbrev fs : Finset G := {0, (0,4)}
abbrev A := groupOf as (by decide)
abbrev B := groupOf bs (by decide)
abbrev C := groupOf cs (by decide)
abbrev F := groupOf fs (by decide)
abbrev e : G := (0,2)
abbrev E := AddSubgroup.zmultiples e
abbrev Double (x : G) := ∃ t : G, t+t = x

lemma mapDouble (f : G ≃+ G) (x : G) : Double (f x) ↔ Double x := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨f.symm v, by simpa using congrArg f.symm h⟩
  · rintro ⟨v,rfl⟩
    exact ⟨f v, (map_add f _ _).symm⟩

end OrbitCounterexample

open OrbitCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515405.main) := by
  intro h
  obtain ⟨L, _, q, onto, cmp⟩ := h 2 Nat.prime_two G 4 (by
    rw [Nat.card_prod]; norm_num [Nat.card_eq_fintype_card, ZMod.card])
  have mono {U V : AddSubgroup G} (hu : U ≤ V) : q U ≤ q V :=
    (cmp U V).mpr ⟨AddEquiv.refl _, hu⟩
  have torsion (φ : G ≃+ G) (n : ℕ) (z : G) : n • φ z = 0 ↔ n • z = 0 := by
    rw [← map_nsmul]
    exact ⟨fun h => φ.injective (h.trans (map_zero φ).symm), fun h => h ▸ map_zero φ⟩
  have lower (V : AddSubgroup G) (h4 : ∀ z ∈ V, (4 : ℕ) • z = 0)
      (hf : ∀ z ∈ V, Double z → z ∈ fs) : q A ⊓ q V ≤ q F := by
    obtain ⟨U, hu⟩ := onto (q A ⊓ q V)
    obtain ⟨f, hfa⟩ := (cmp U A).mp (hu ▸ inf_le_left)
    obtain ⟨g, hgv⟩ := (cmp U V).mp (hu ▸ inf_le_right)
    rw [← hu]
    refine (cmp U F).mpr ⟨g, fun u hx => hf _ (hgv u hx) ?_⟩
    have ha : ∀ z ∈ as, (4 : ℕ) • z = 0 → Double z := by decide
    exact (mapDouble g u).2 ((mapDouble f u).1 (ha _ (hfa u hx)
      ((torsion f 4 u).2 ((torsion g 4 u).1 (h4 _ (hgv u hx))))))
  have ab := lower B (show ∀ z ∈ bs, (4 : ℕ) • z = 0 by decide)
    (show ∀ z ∈ bs, Double z → z ∈ fs by decide)
  have ac := lower C (show ∀ z ∈ cs, (4 : ℕ) • z = 0 by decide)
    (show ∀ z ∈ cs, Double z → z ∈ fs by decide)
  have right : q E ≤ q B ⊔ q C := by
    obtain ⟨U, hu⟩ := onto (q B ⊔ q C)
    obtain ⟨f, hb⟩ := (cmp B U).mp (hu ▸ le_sup_left)
    obtain ⟨g, hc⟩ := (cmp C U).mp (hu ▸ le_sup_right)
    let b : G := (1,0)
    let c : G := (1,2)
    have calcSum : ∀ u v : G, (2 : ℕ) • u = 0 → ¬Double u → (4 : ℕ) • v = 0 →
        (2 : ℕ) • v ≠ 0 → ¬Double v → u+v = e ∨ u+v = -e := by decide
    have he := calcSum (f b) (g c) ((torsion f 2 b).2 (by decide))
      ((mapDouble f b).not.mpr (by decide)) ((torsion g 4 c).2 (by decide))
      ((torsion g 2 c).not.mpr (by decide)) ((mapDouble g c).not.mpr (by decide))
    have hy := U.add_mem (hb b (show b ∈ bs by decide)) (hc c (show c ∈ cs by decide))
    rw [← hu]
    apply mono
    apply AddSubgroup.zmultiples_le.mpr
    rcases he with he | he
    · rwa [he] at hy
    · exact U.neg_mem_iff.mp (he ▸ hy)
  have left : q E ≤ q A := mono (AddSubgroup.zmultiples_le.mpr (show e ∈ as by decide))
  have hf := le_inf left right
  rw [inf_sup_left] at hf
  obtain ⟨f, hmem⟩ := (cmp E F).mp (hf.trans (sup_le ab ac))
  have hf2 : ∀ z ∈ fs, z+z = 0 := by decide
  have hz := hf2 _ (hmem e (AddSubgroup.mem_zmultiples e))
  exact (show e+e ≠ 0 by decide) (f.injective (by rw [map_add, map_zero]; exact hz))
