import OMAStatements.S_arxiv_2511_22346
import Mathlib

/-!
Every permutation is a product of transpositions, so two placements with the same footprint are
related by switches. Hence the switching classes correspond bijectively to the footprints, and a
placement is a footprint together with one of the k factorial permutations.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_22346.main := by
  intro m n k _ _
  have hone : ∀ (F : OMA.S_arxiv_2511_22346.Footprint m n k) (σ : Equiv.Perm (Fin k)),
      Quot.mk (OMA.S_arxiv_2511_22346.Switch m n k) (F, σ) = Quot.mk _ (F, 1) := by
    intro F σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => rfl
    | swap_mul f x y hxy ih =>
      have hsw : OMA.S_arxiv_2511_22346.Switch m n k (F, f) (F, Equiv.swap x y * f) :=
        ⟨rfl, x, y, hxy, rfl⟩
      exact (Quot.sound hsw).symm.trans ih
  have hbij : Function.Bijective
      (Quot.lift (fun p : OMA.S_arxiv_2511_22346.Placement m n k => p.1)
        (fun p q (h : OMA.S_arxiv_2511_22346.Switch m n k p q) => h.1)) := by
    constructor
    · intro a b
      refine Quot.inductionOn a (fun p => ?_)
      refine Quot.inductionOn b (fun q => ?_)
      intro hab
      obtain ⟨F, σ⟩ := p
      obtain ⟨F', σ'⟩ := q
      have hFF : F = F' := hab
      subst hFF
      exact (hone F σ).trans (hone F σ').symm
    · intro F
      exact ⟨Quot.mk _ (F, 1), rfl⟩
  have hcard : Nat.card (Quot (OMA.S_arxiv_2511_22346.Switch m n k))
      = Nat.card (OMA.S_arxiv_2511_22346.Footprint m n k) :=
    Nat.card_congr (Equiv.ofBijective _ hbij)
  have h1 : Nat.card (OMA.S_arxiv_2511_22346.Placement m n k)
      = Nat.card (OMA.S_arxiv_2511_22346.Footprint m n k) * Nat.card (Equiv.Perm (Fin k)) :=
    Nat.card_prod _ _
  rw [h1, hcard, Nat.card_perm, Nat.card_fin, mul_comm]
