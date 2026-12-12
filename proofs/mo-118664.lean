import OMAStatements.S_mo_118664
import Mathlib

namespace OMA.Sol118664
open OMA.S_mo_118664 Finset

theorem cycEq {r : ℕ} (σ : Equiv.Perm (Fin r)) (T : Finset (Fin (r - 1))) :
    cyclePowerSumCoord σ T = fixedWords σ T := by
  classical
  unfold cyclePowerSumCoord fixedWords
  congr 1
  apply Finset.filter_congr
  intro w _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (h1 i (σ i) (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))).symm, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => ?_, h2⟩
    obtain ⟨k, -, rfl⟩ := hij.exists_pow_eq'
    have : ∀ k : ℕ, w ((σ ^ k) i) = w i := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
    exact (this k).symm

theorem inner {α : Type*} [DecidableEq α] (U T : Finset α) (hU : U ⊆ T) :
    ∑ D ∈ T.powerset.filter (fun D => U ⊆ D), (-1 : ℂ) ^ (D \ U).card = if U = T then 1 else 0 := by
  have : ∑ D ∈ T.powerset.filter (fun D => U ⊆ D), (-1 : ℂ) ^ (D \ U).card =
      ∑ E ∈ (T \ U).powerset, (-1 : ℂ) ^ E.card := by
    apply Finset.sum_nbij' (fun D => D \ U) (fun E => U ∪ E)
    · intro D hD
      simp only [mem_filter, mem_powerset] at hD ⊢
      exact sdiff_subset_sdiff hD.1 le_rfl
    · intro E hE
      simp only [mem_filter, mem_powerset] at hE ⊢
      exact ⟨union_subset hU (hE.trans sdiff_subset), subset_union_left⟩
    · intro D hD
      simp only [mem_coe, mem_filter, mem_powerset] at hD
      exact union_sdiff_of_subset hD.2
    · intro E hE
      simp only [mem_coe, mem_powerset] at hE
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hE disjoint_sdiff_self_left)
    · intro D _; rfl
  have h2 := congrArg (Int.cast : ℤ → ℂ) (Finset.sum_powerset_neg_one_pow_card (x := T \ U))
  push_cast at h2
  rw [this, h2]
  congr 1
  apply propext
  rw [sdiff_eq_empty_iff_subset]
  exact ⟨fun h => (subset_antisymm hU h).symm ▸ rfl, fun h => h ▸ subset_refl _⟩

theorem inversion {α : Type*} [DecidableEq α] (f : Finset α → ℂ) (T : Finset α) :
    ∑ D ∈ T.powerset, ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * f U = f T := by
  rw [Finset.sum_comm' (t' := T.powerset) (s' := fun U => T.powerset.filter (fun D => U ⊆ D))]
  · simp_rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun U hU => by rw [inner U T (mem_powerset.mp hU)])]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  · intro D U
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩

theorem fundSum {α : Type} [DecidableEq α] [Fintype α] (x : Finset α → ℂ) (T : Finset α) :
    ∑ D : Finset α, x D * fundamental D T = ∑ D ∈ T.powerset, x D := by
  simp only [fundamental, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext D; simp

theorem fw0 (σ : Equiv.Perm (Fin 0)) (T : Finset (Fin (0 - 1))) : fixedWords σ T = 1 := by
  classical
  unfold fixedWords
  rw [Finset.filter_true_of_mem (fun w _ => ⟨fun i => i.elim0, funext fun a => a.elim0⟩)]
  simp

end OMA.Sol118664

/-- `cyclePowerSumCoord = fixedWords` (constancy on cycles ⇔ σ-invariance); the expansion is
subset-lattice Möbius inversion (swap sums, inner alternating sum over `(T \ U).powerset`), and
uniqueness is strong induction on `T`; the `r = 0` values are direct counts. -/
theorem OMA.solution : type_of% @OMA.S_mo_118664.main := by
  open OMA.S_mo_118664 OMA.Sol118664 Finset in
  have expand : ∀ (r : ℕ) (χ ψ : Equiv.Perm (Fin r) → ℂ) (T : Finset (Fin (r - 1))),
      characteristic (χ * ψ) T = ∑ D ∈ T.powerset, coefficient χ ψ D := by
    intro r χ ψ T
    unfold characteristic coefficient
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, Pi.mul_apply, cycEq]
    congr 1
    exact (inversion (fun U => (fixedWords σ U : ℂ)) T).symm
  refine ⟨fun r χ ψ => ⟨fun T => by rw [fundSum, expand], fun c hc => ?_⟩, ?_, ?_⟩
  · have h0 : ∀ T : Finset (Fin (r - 1)), ∑ D ∈ T.powerset, (c D - coefficient χ ψ D) = 0 := by
      intro T
      rw [Finset.sum_sub_distrib, ← expand, ← fundSum, ← hc, sub_self]
    funext T
    induction T using Finset.strongInduction with
    | H T ih =>
      have := h0 T
      rw [Finset.sum_eq_single T] at this
      · exact sub_eq_zero.mp this
      · intro D hD hne
        rw [sub_eq_zero.mpr (ih D (ssubset_of_subset_of_ne (mem_powerset.mp hD) hne))]
      · intro h; exact absurd (mem_powerset_self T) h
  · simp [characteristic, cycEq, fw0]
  · simp [coefficient, fw0]
