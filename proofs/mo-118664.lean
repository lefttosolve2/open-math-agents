import OMAStatements.S_mo_118664

open OMA.S_mo_118664 Finset

namespace OMA.P_mo_118664

theorem cycle_eq_fixed {r : ℕ} (σ : Equiv.Perm (Fin r)) (T : Finset (Fin (r - 1))) :
    cyclePowerSumCoord σ T = fixedWords σ T := by
  classical
  unfold cyclePowerSumCoord fixedWords
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · intro h i
    exact h (σ i) i (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))
  · intro h i j hij
    obtain ⟨n, rfl⟩ := hij.exists_nat_pow_eq
    clear hij
    symm
    induction n with
    | zero => simp [Equiv.Perm.one_apply]
    | succ n ih => simpa only [pow_succ', Equiv.Perm.mul_apply] using
        (h ((σ ^ n) i)).trans ih

theorem interval_sign {α : Type*} [DecidableEq α] {U T : Finset α} (h : U ⊆ T) :
    (∑ D ∈ Icc U T, (-1 : ℂ) ^ (D \ U).card) = if U = T then 1 else 0 := by
  classical
  have heq : U = T ↔ T \ U = ∅ :=
    ⟨fun e => by simp [e], fun e => Subset.antisymm h (sdiff_eq_empty_iff_subset.mp e)⟩
  simp only [heq]
  calc
    _ = ∑ V ∈ (T \ U).powerset, (-1 : ℂ) ^ V.card := by
      refine sum_nbij' (fun D => D \ U) (fun V => V ∪ U) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro D hD
        exact mem_powerset.mpr (sdiff_subset_sdiff_left U (mem_Icc.mp hD).2)
      · intro V hV
        exact mem_Icc.mpr ⟨subset_union_right,
          union_subset ((mem_powerset.mp hV).trans sdiff_subset) h⟩
      · intro D hD
        exact sdiff_union_of_subset (mem_Icc.mp hD).1
      · intro V hV
        exact union_sdiff_cancel_right
          (disjoint_sdiff_self_left.mono_left (mem_powerset.mp hV))
    _ = _ := by
      by_cases e : T \ U = ∅
      · simp [e]
      · simp only [e, if_false]
        exact_mod_cast (sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.mpr e))

theorem signed_expansion {α : Type*} [DecidableEq α] (f : Finset α → ℂ)
    (T : Finset α) :
    (∑ D ∈ T.powerset, ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * f U) = f T := by
  classical
  calc
    _ = ∑ U ∈ T.powerset, ∑ D ∈ Icc U T, (-1 : ℂ) ^ (D \ U).card * f U := by
      refine sum_comm' ?_
      intro D U
      simp only [mem_powerset, mem_Icc]
      exact ⟨fun ⟨hDT, hUD⟩ => ⟨⟨hUD, hDT⟩, hUD.trans hDT⟩,
        fun ⟨⟨hUD, hDT⟩, _⟩ => ⟨hDT, hUD⟩⟩
    _ = f T := by
      simp_rw [← sum_mul]
      refine (sum_eq_single T ?_ ?_).trans ?_
      · intro U hU hne
        rw [interval_sign (mem_powerset.mp hU), if_neg hne, zero_mul]
      · simp
      · rw [interval_sign (Subset.refl T), if_pos rfl, one_mul]

theorem restrict_sum {α : Type} [Fintype α] [DecidableEq α]
    (f : Finset α → ℂ) (T : Finset α) :
    (∑ D, f D * fundamental D T) = ∑ D ∈ T.powerset, f D := by
  classical
  simp only [fundamental, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext D
  simp

theorem subset_sums_injective {α : Type*} [DecidableEq α] {f g : Finset α → ℂ}
    (h : ∀ T : Finset α, (∑ D ∈ T.powerset, f D) = ∑ D ∈ T.powerset, g D) : f = g := by
  classical
  funext T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have he : (∑ D ∈ T.powerset.erase T, f D) = ∑ D ∈ T.powerset.erase T, g D := by
      refine sum_congr rfl fun D hD => ih D ?_
      obtain ⟨hne, hmem⟩ := mem_erase.mp hD
      exact lt_of_le_of_ne (mem_powerset.mp hmem) hne
    have ht := h T
    rw [← sum_erase_add _ f (mem_powerset_self T),
      ← sum_erase_add _ g (mem_powerset_self T), he] at ht
    exact add_left_cancel ht

theorem coefficient_eq {r : ℕ} (χ ψ : Equiv.Perm (Fin r) → ℂ) (D : Finset (Fin (r - 1))) :
    coefficient χ ψ D =
      ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * characteristic (χ * ψ) U := by
  classical
  simp only [coefficient, characteristic, Pi.mul_apply, cycle_eq_fixed]
  simp_rw [← mul_div_assoc, mul_sum, ← sum_div]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun U _ => sum_congr rfl fun σ _ => by ring

theorem full_expansion {r : ℕ} (χ ψ : Equiv.Perm (Fin r) → ℂ) (T : Finset (Fin (r - 1))) :
    characteristic (χ * ψ) T = ∑ D, coefficient χ ψ D * fundamental D T := by
  classical
  rw [restrict_sum]
  simp_rw [coefficient_eq]
  exact (signed_expansion _ _).symm

end OMA.P_mo_118664

open OMA.P_mo_118664

theorem OMA.solution : type_of% @OMA.S_mo_118664.main := by
  classical
  refine ⟨fun r χ ψ => ⟨full_expansion χ ψ, ?_⟩, ?_⟩
  · intro c hc
    apply subset_sums_injective
    intro T
    rw [← restrict_sum, ← restrict_sum, ← hc T, ← full_expansion χ ψ T]
  · have hw (σ : Equiv.Perm (Fin 0)) : fixedWords σ ∅ = 1 := by
      have hp (w : Fin 0 → Fin 0) :
          (∀ i, w (σ i) = w i) ∧ OMA.S_mo_118664.multiplicity w = OMA.S_mo_118664.multiplicity (cutWord ∅) :=
        ⟨fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩
      simp [fixedWords, hp, Fintype.card_fun]
    simp [characteristic, coefficient, cycle_eq_fixed, hw, Fintype.card_perm, Pi.mul_apply]
