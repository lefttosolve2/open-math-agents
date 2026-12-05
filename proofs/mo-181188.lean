import OMAStatements.S_mo_181188
import Mathlib

/-!
Disproof. Let S be the fence poset made of the sets {k} and {k, k+1} of naturals, ordered by
inclusion, and X n its nerve for every n. Put a n = {0} and b n = {n}: in each factor they are
joined by the zigzag {0} ≤ {0,1} ≥ {1} ≤ ... ≥ {n}. Measure a vertex by the least element of its
set: along an edge of the product, every coordinate changes by at most 1, so vertices joined by
edges stay at bounded coordinatewise distance. But a and b are at distance n in coordinate n.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) := by
  intro h
  have key : ∀ (S : Type) [PartialOrder S] (F : S → ℕ) (u p : ℕ → S),
      (∀ x y : S, x ≤ y → F x ≤ F y + 1 ∧ F y ≤ F x + 1) →
      (∀ n, u n ≤ p n ∧ u (n + 1) ≤ p n) → (∀ n, F (u n) = n) → False := by
    intro S _ F u p hF hp hu
    have hE : ∀ x y : S, x ≤ y → OMA.S_mo_181188.Edge (nerve S)
        (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y) := fun x y hxy =>
      ⟨ComposableArrows.mk₁ (homOfLE hxy), ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩
    have hconn := h (fun _ => nerve S) (fun _ => ComposableArrows.mk₀ (u 0))
      (fun n => ComposableArrows.mk₀ (u n)) (fun n => by
        induction n with
        | zero => exact Relation.EqvGen.refl _
        | succ n ih =>
          exact Relation.EqvGen.trans _ _ _ ih
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (hE _ _ (hp n).1))
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hE _ _ (hp n).2)))))
    let V : ComposableArrows S 0 → ℕ := fun v => F (v.obj 0)
    have hEdge : ∀ e : ComposableArrows S 1, e.obj 0 ≤ e.obj 1 :=
      fun e => leOfHom (e.map (homOfLE (by decide)))
    have hR : ∀ v w, Relation.EqvGen (OMA.S_mo_181188.Edge
        (OMA.S_mo_181188.degreewiseProduct (fun _ => nerve S))) v w →
        ∃ C : ℕ, ∀ n, V (v n) ≤ V (w n) + C ∧ V (w n) ≤ V (v n) + C := by
      intro v w hvw
      induction hvw with
      | rel x y hxy =>
        obtain ⟨e, rfl, rfl⟩ := hxy
        exact ⟨1, fun n => hF _ _ (hEdge (e n))⟩
      | refl => exact ⟨0, fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩⟩
      | symm x y _ ih =>
        obtain ⟨C, hC⟩ := ih
        exact ⟨C, fun n => (hC n).symm⟩
      | trans x y z _ _ ih1 ih2 =>
        obtain ⟨C1, h1⟩ := ih1
        obtain ⟨C2, h2⟩ := ih2
        refine ⟨C1 + C2, fun n => ?_⟩
        obtain ⟨h1a, h1b⟩ := h1 n
        obtain ⟨h2a, h2b⟩ := h2 n
        constructor <;> omega
    obtain ⟨C, hC⟩ := hR _ _ hconn
    have h' : F (u (C + 1)) ≤ F (u 0) + C := (hC (C + 1)).2
    rw [hu, hu] at h'
    omega
  refine key {s : Set ℕ // ∃ k, s = {k} ∨ s = {k, k + 1}} (fun s => sInf s.1)
    (fun n => ⟨{n}, n, Or.inl rfl⟩) (fun n => ⟨{n, n + 1}, n, Or.inr rfl⟩) ?_
    (fun n => ⟨Set.singleton_subset_iff.mpr (by simp), Set.singleton_subset_iff.mpr (by simp)⟩)
    (fun n => csInf_singleton n)
  rintro ⟨s, k, hs⟩ ⟨t, j, ht⟩ hxy
  have hxy' : s ⊆ t := hxy
  have hk : k ∈ t := hxy' (by rcases hs with rfl | rfl <;> simp)
  have hsk : sInf s = k := by rcases hs with rfl | rfl <;> simp
  have htj : sInf t = j := by rcases ht with rfl | rfl <;> simp
  have hkj : k = j ∨ k = j + 1 := by rcases ht with rfl | rfl <;> simp at hk <;> omega
  show sInf s ≤ sInf t + 1 ∧ sInf t ≤ sInf s + 1
  rw [hsk, htj]
  omega
