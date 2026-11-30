import OMAStatements.S_mo_306379
import Mathlib

namespace OMA.P_mo_306379

open scoped Classical
open OMA.S_mo_306379

private lemma finite_quot {V E : Type} [Fintype V] (u v : E → V) (A : Finset E) :
    Finite (Quot (EdgeRel u v A)) :=
  Finite.of_surjective (Quot.mk (EdgeRel u v A)) Quot.exists_rep

private lemma components_pos {V E : Type} [Fintype V] [Nonempty V] (u v : E → V) (A : Finset E) :
    0 < components u v A := by
  have : Finite (Quot (EdgeRel u v A)) := finite_quot u v A
  have : Nonempty (Quot (EdgeRel u v A)) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

private lemma components_univ_le {V E : Type} [Fintype V] [Fintype E] (u v : E → V)
    (A : Finset E) : components u v Finset.univ ≤ components u v A := by
  have : Finite (Quot (EdgeRel u v A)) := finite_quot u v A
  let f : Quot (EdgeRel u v A) → Quot (EdgeRel u v Finset.univ) :=
    Quot.lift (Quot.mk (EdgeRel u v Finset.univ)) (fun x y h => by
      rcases h with ⟨e, _, h1, h2⟩
      exact Quot.sound ⟨e, Finset.mem_univ e, h1, h2⟩)
  have hf : Function.Surjective f := fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact ⟨Quot.mk _ x, rfl⟩
  exact Nat.card_le_card_of_surjective f hf

private lemma two_pow_mod_four_eq_zero {n : ℕ} (hn : 2 ≤ n) : 2 ^ n % 4 = 0 := by
  have h : n = (n - 2) + 2 := (Nat.sub_add_cancel hn).symm
  rw [h, pow_add]
  omega

private lemma two_pow_mod_two_eq_zero {n : ℕ} (hn : 1 ≤ n) : 2 ^ n % 2 = 0 := by
  have h : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [h, pow_add]
  omega

end OMA.P_mo_306379

open scoped Classical in
open OMA.S_mo_306379 OMA.P_mo_306379 in
theorem OMA.solution : type_of% @OMA.S_mo_306379.main := by
  intro V E _ _ _ u v
  dsimp only
  constructor
  · rw [Finset.sum_nat_mod]
    have hsum : ∑ A : Finset E, 2 ^ components u v A % 4 = 2 * connectedSpans u v := by
      have hterm : ∀ A : Finset E,
          2 ^ components u v A % 4 = if components u v A = 1 then 2 else 0 := by
        intro A
        by_cases h1 : components u v A = 1
        · simp [h1]
        · rw [if_neg h1]
          have hpos := components_pos u v A
          exact two_pow_mod_four_eq_zero (by omega)
      simp [hterm, connectedSpans, Finset.sum_ite, mul_comm]
    rw [hsum]
  · split_ifs with hk
    · rw [tutte32, hk, Finset.sum_nat_mod]
      have hsum : ∑ A : Finset E, 2 ^ (components u v A - 1) % 2 = connectedSpans u v := by
        have hterm : ∀ A : Finset E,
            2 ^ (components u v A - 1) % 2 = if components u v A = 1 then 1 else 0 := by
          intro A
          by_cases h1 : components u v A = 1
          · simp [h1]
          · rw [if_neg h1]
            have hpos := components_pos u v A
            exact two_pow_mod_two_eq_zero (by omega)
        simp [hterm, connectedSpans]
      rw [hsum]
    · have hzero : connectedSpans u v = 0 := by
        rw [connectedSpans, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ hA
        have hpos := components_pos u v Finset.univ
        have hle := components_univ_le u v A
        omega
      simp [hzero]
