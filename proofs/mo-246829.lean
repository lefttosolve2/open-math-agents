import OMAStatements.S_mo_246829
import Mathlib

open OMA.S_mo_246829

lemma mo246829_part1 {n : ℕ} [NeZero n] (p : ZMod n → ZMod n) (r : ZMod n → Bool)
    (θ : ZMod n → ℝ) (hθ : ∀ i, 0 < θ i) (hs : (∑ i, θ i) = 2 * Real.pi) :
    (∀ i, ConeAngle p r θ i = 2 * Real.pi) ↔ ∀ i j, Vertex p r i j := by
  classical
  constructor
  · intro h i j
    by_contra hij
    have hA := h i
    have hB := h j
    unfold ConeAngle at hA hB
    have hdisj : Disjoint (Finset.univ.filter (Vertex p r i))
        (Finset.univ.filter (Vertex p r j)) := by
      rw [Finset.disjoint_filter]
      intro k _ hik hjk
      exact hij (Relation.EqvGen.trans _ _ _ hik (Relation.EqvGen.symm _ _ hjk))
    have hu := Finset.sum_union hdisj (f := θ)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ((Finset.univ.filter (Vertex p r i)) ∪
        (Finset.univ.filter (Vertex p r j)))) (fun k _ _ => (hθ k).le)
    have hA' : ∑ k ∈ Finset.univ.filter (Vertex p r i), θ k = 2 * Real.pi := by
      convert hA
    have hB' : ∑ k ∈ Finset.univ.filter (Vertex p r j), θ k = 2 * Real.pi := by
      convert hB
    linarith [Real.pi_pos]
  · intro h i
    unfold ConeAngle
    rw [Finset.filter_true_of_mem (fun j _ => h i j)]
    exact hs

theorem OMA.solution : type_of% @OMA.S_mo_246829.main := by
  intro g _ θ hθ hs
  refine ⟨fun p r _ _ _ => mo246829_part1 p r θ hθ hs, ?_⟩
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  set c : ZMod (4 * g) := ((2 * g : ℕ) : ZMod (4 * g)) with hc
  have h2c : c + c = 0 := by
    rw [hc, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact ⟨1, by ring⟩
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  let p : ZMod (4 * g) → ZMod (4 * g) := fun i => i + c
  have hconn : ∀ i j, Vertex p (fun _ => true) i j := by
    have h1 : ∀ x, Vertex p (fun _ => true) x (x + c + 1) := fun x =>
      Relation.EqvGen.rel _ _ ⟨x, Or.inl ⟨rfl, by simp [p]⟩⟩
    have h2 : ∀ x, Vertex p (fun _ => true) x (x + c - 1) := fun x =>
      Relation.EqvGen.rel _ _ ⟨x - 1, Or.inr ⟨by ring, by simp [p]; ring⟩⟩
    have h3 : ∀ y, Vertex p (fun _ => true) y (y + 2) := by
      intro y
      have a1 := h1 (y - c + 1)
      have a2 := h2 (y - c + 1)
      rw [show y - c + 1 + c - 1 = y by ring] at a2
      rw [show y - c + 1 + c + 1 = y + 2 by ring] at a1
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ a2) a1
    have h4 : ∀ y (m : ℕ), Vertex p (fun _ => true) y (y + 2 * (m : ZMod (4 * g))) := by
      intro y m
      induction m with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact Relation.EqvGen.refl _
      | succ m ih =>
        have := h3 (y + 2 * (m : ZMod (4 * g)))
        rw [show y + 2 * (m : ZMod (4 * g)) + 2 = y + 2 * ((m + 1 : ℕ) : ZMod (4 * g)) by
          push_cast; ring] at this
        exact Relation.EqvGen.trans _ _ _ ih this
    have h5 : ∀ z, Vertex p (fun _ => true) z (z + 1) := by
      intro z
      have a1 := h4 (z - c) g
      rw [show z - c + 2 * (g : ZMod (4 * g)) = z by rw [hc]; push_cast; ring] at a1
      have a2 := h1 (z - c)
      rw [show z - c + c + 1 = z + 1 by ring] at a2
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ a1) a2
    have h6 : ∀ m : ℕ, Vertex p (fun _ => true) 0 (m : ZMod (4 * g)) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero]
        exact Relation.EqvGen.refl _
      | succ m ih =>
        have := h5 (m : ZMod (4 * g))
        push_cast
        exact Relation.EqvGen.trans _ _ _ ih this
    intro i j
    have hi := h6 i.val
    have hj := h6 j.val
    rw [ZMod.natCast_zmod_val] at hi hj
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hi) hj
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [p, add_assoc, h2c, add_zero]
  · intro i h
    apply hc0
    simpa [p] using h
  · intro i
    simp only [p, add_sub_cancel_left, hc, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  · intro i
    exact (mo246829_part1 p (fun _ => true) θ hθ hs).mpr hconn i
