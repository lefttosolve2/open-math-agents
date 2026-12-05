import OMAStatements.S_mo_264305
import Mathlib

/-!
Build the tree whose nodes at level `i` are the good assignments on `{j // j ≤ i}`, ordered by
restriction. It satisfies the hypotheses of the tree property, so it has a cofinal branch; gluing
the branch gives one assignment realizing every formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264305.main := by
  intro I _ _ _ hTP L M _ C stage φ Good hex hcard
  have hTP' := hTP (Σ i : I, {a : {j // j ≤ i} → M // Good i a}) (fun t => t.1)
    (fun s t => ∃ h : s.1 ≤ t.1, ∀ (j : I) (hj : j ≤ s.1), s.2.1 ⟨j, hj⟩ = t.2.1 ⟨j, hj.trans h⟩)
  obtain ⟨b, hb, hbr⟩ := hTP' (fun _ => ⟨le_rfl, fun _ _ => rfl⟩)
    (fun ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨h1.trans h2, fun j hj => (e1 j hj).trans (e2 j (hj.trans h1))⟩)
    (fun ⟨h, _⟩ => h)
    (by
      rintro ⟨i, a, _⟩ ⟨i', a', _⟩ ⟨h, e⟩ (hl : i = i')
      subst hl
      have : a = a' := funext fun j => e j.1 j.2
      subst this
      rfl)
    (fun t i hik => ⟨⟨i, fun j => t.2.1 ⟨j.1, j.2.trans hik⟩, fun c h => t.2.2 c (h.trans hik)⟩,
      rfl, hik, fun _ _ => rfl⟩)
    (by
      rintro ⟨i, a, _⟩ ⟨i', a', _⟩ ⟨_, _, _⟩ ⟨_, e1⟩ ⟨_, e2⟩ (hl : i = i')
      subst hl
      have : a = a' := funext fun j => (e1 j.1 j.2).trans (e2 j.1 j.2).symm
      subst this
      rfl)
    (fun i => (hex i).elim fun a ha => ⟨⟨⟨i, a, ha⟩, rfl⟩⟩)
    (fun i => (Cardinal.mk_congr
      (Equiv.sigmaSubtype (β := fun i => {a : {j // j ≤ i} → M // Good i a}) i)).trans_lt
      (hcard i))
  refine ⟨fun j => (b j).2.1 ⟨j, (hb j).ge⟩, fun c => ?_⟩
  have hi : stage c ≤ (b (stage c)).1 := (hb (stage c)).ge
  have key := (b (stage c)).2.2 c hi
  have e : (fun j : {j // j ≤ stage c} => (b j.1).2.1 ⟨j.1, (hb j.1).ge⟩) =
      fun j => (b (stage c)).2.1 ⟨j.1, j.2.trans hi⟩ := funext fun j => by
    obtain ⟨_, e'⟩ := hbr j.1 (stage c) j.2
    exact e' j.1 (hb j.1).ge
  show (φ c).Realize (fun j : {j // j ≤ stage c} => (b j.1).2.1 ⟨j.1, (hb j.1).ge⟩)
  rw [e]
  exact key
