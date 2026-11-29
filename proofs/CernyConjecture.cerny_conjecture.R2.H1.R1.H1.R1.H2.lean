import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1
import Mathlib

/-!
# Averaging identity for Eulerian automata

Credit: @mht77

Kari (2003) proved the Černý bound for Eulerian automata; this is a known result, and this file
proves the averaging identity used in the argument as presented by Steinberg (2010).

For one letter, `∑ a, |T a⁻¹|` counts the transitions `(q, a)` ending in `T`, which is
`|α| |T|` when every state has in-degree `|α|`. Peeling off the first letter of a word of
length `m + 1` and applying this to `T = S v⁻¹` gives the identity by induction on `m`.
-/

namespace OMA.CernyAveraging

theorem one_letter {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (eulerian : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (T : Set σ) :
    ∑ a : α, Nat.card {q : σ // M.step q a ∈ T} = Fintype.card α * Nat.card T := by
  classical
  have pairs : ∑ a : α, Nat.card {q : σ // M.step q a ∈ T} =
      (Finset.univ.filter fun t : σ × α => M.step t.1 t.2 ∈ T).card := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · rintro ⟨a, q⟩ _ ⟨b, p⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · rintro ⟨q, a⟩ h
      refine ⟨⟨a, q⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp [h]
  have fibres : (Finset.univ.filter fun t : σ × α => M.step t.1 t.2 ∈ T).card =
      ∑ q ∈ Finset.univ.filter (· ∈ T),
        (Finset.univ.filter fun t : σ × α => M.step t.1 t.2 = q).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : σ × α => M.step t.1 t.2)
      (t := Finset.univ.filter (· ∈ T))]
    · refine Finset.sum_congr rfl fun q hq => ?_
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hq, h⟩
    · intro t ht
      simpa using ht
  rw [pairs, fibres]
  have each (q : σ) : (Finset.univ.filter fun t : σ × α => M.step t.1 t.2 = q).card =
      Fintype.card α := by
    rw [← eulerian q, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [each, Finset.sum_const, smul_eq_mul]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype (p := (· ∈ T)), mul_comm]

end OMA.CernyAveraging

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro α σ _ _ M eulerian m
  classical
  induction m with
  | zero =>
    intro S
    simp only [Finset.univ_unique, Finset.sum_singleton, pow_zero, one_mul, List.ofFn_zero,
      DFA.evalFrom_nil]
  | succ m ih =>
    intro S
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      DFA.evalFrom_cons]
    have step (v : Fin m → α) :
        ∑ a : α, Nat.card {q : σ // M.evalFrom (M.step q a) (List.ofFn fun i => v i) ∈ S} =
          Fintype.card α * Nat.card {p : σ // M.evalFrom p (List.ofFn v) ∈ S} :=
      OMA.CernyAveraging.one_letter M eulerian {p | M.evalFrom p (List.ofFn v) ∈ S}
    simp only [step, ← Finset.mul_sum, ih S, pow_succ]
    ring
