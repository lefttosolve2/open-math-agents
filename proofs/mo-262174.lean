import OMAStatements.S_mo_262174
import Mathlib

open Polynomial Filter Topology

namespace Aux262174

open OMA.S_mo_262174

lemma natDegree_poly (N : ℕ) : ∀ (m : ℕ) (a : Fin m → Fin (2*N+1)), (poly N m a).natDegree ≤ m
  | 0, _ => by simp [poly]
  | m+1, a => by
    unfold poly
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C _).le.trans (Nat.zero_le _)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_poly N m (fun i => a i.succ)
      have h2 : (X : ℚ[X]).natDegree ≤ 1 := natDegree_X_le
      omega

lemma card_gal_le (q : ℚ[X]) : Nat.card q.Gal ≤ (q.natDegree).factorial := by
  have : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) := ⟨SplittingField.splits q⟩
  have h1 : Nat.card q.Gal ≤ Nat.card (Equiv.Perm (q.rootSet q.SplittingField)) :=
    Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective q q.SplittingField)
  rw [Nat.card_perm] at h1
  refine h1.trans (Nat.factorial_le ?_)
  have := Polynomial.ncard_rootSet_le q q.SplittingField
  simpa [Set.ncard] using this

lemma not_sym (N m : ℕ) (hm : 1 ≤ m) (a : Fin (m+1) → Fin (2*N+1)) (ha : (a 0).val = N) :
    ¬ Nonempty ((poly N (m+1) a).Gal ≃* Equiv.Perm (Fin (m+1))) := by
  rintro ⟨e⟩
  have hc : Nat.card (poly N (m+1) a).Gal = (m+1).factorial := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  have hp : poly N (m+1) a = X * poly N m (fun i => a i.succ) := by
    conv_lhs => unfold poly
    simp [ha]
  rw [hp] at hc
  have h1 : Nat.card (X * poly N m (fun i => a i.succ)).Gal ≤
      Nat.card ((X : ℚ[X]).Gal × (poly N m (fun i => a i.succ)).Gal) :=
    Nat.card_le_card_of_injective _ (Polynomial.Gal.restrictProd_injective _ _)
  have hX : Nat.card (X : ℚ[X]).Gal = 1 := Nat.card_unique
  rw [Nat.card_prod, hX, one_mul] at h1
  have h2 := card_gal_le (poly N m (fun i => a i.succ))
  have h3 := Nat.factorial_le (natDegree_poly N m (fun i => a i.succ))
  have h4 : m.factorial < (m+1).factorial := Nat.factorial_lt_of_lt (by omega) (by omega)
  omega

lemma count_le (N m : ℕ) (hm : 1 ≤ m) :
    count N (m+1) + (2*N+1)^m ≤ (2*N+1)^(m+1) := by
  let f : {a : Fin (m+1) → Fin (2*N+1) //
      Nonempty ((poly N (m+1) a).Gal ≃* Equiv.Perm (Fin (m+1)))} ⊕ (Fin m → Fin (2*N+1)) →
      (Fin (m+1) → Fin (2*N+1)) :=
    Sum.elim Subtype.val (fun b => Fin.cons ⟨N, by omega⟩ b)
  have hf : Function.Injective f := by
    rintro (x | x) (y | y) h
    · simp only [f, Sum.elim_inl] at h
      rw [Subtype.ext h]
    · exfalso
      simp only [f, Sum.elim_inl, Sum.elim_inr] at h
      refine not_sym N m hm x.1 ?_ x.2
      rw [h]; simp
    · exfalso
      simp only [f, Sum.elim_inl, Sum.elim_inr] at h
      refine not_sym N m hm y.1 ?_ y.2
      rw [← h]; simp
    · simp only [f, Sum.elim_inr] at h
      rw [(Fin.cons_right_injective _) h]
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum] at this
  simpa [count] using this

end Aux262174

theorem OMA.solution : type_of% @OMA.S_mo_262174.main := by
  intro N hN h
  have hD : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have key : ∀ᶠ m : ℕ in atTop,
      (OMA.S_mo_262174.count N m : ℝ) / (2 * (N : ℝ) + 1)^m ≤ 1 - 1 / (2 * (N : ℝ) + 1) := by
    refine eventually_atTop.2 ⟨2, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := Aux262174.count_le N k (by omega)
    have h2 : (OMA.S_mo_262174.count N (k+1) : ℝ) + (2 * (N : ℝ) + 1)^k ≤
        (2 * (N : ℝ) + 1)^(k+1) := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity)]
    have h3 : (1 - 1 / (2 * (N : ℝ) + 1)) * (2 * (N : ℝ) + 1)^(k+1) =
        (2 * (N : ℝ) + 1)^(k+1) - (2 * (N : ℝ) + 1)^k := by
      rw [pow_succ]; field_simp
    rw [h3]; linarith
  have := le_of_tendsto h key
  have h5 : (0 : ℝ) < 1 / (2 * (N : ℝ) + 1) := by positivity
  linarith
