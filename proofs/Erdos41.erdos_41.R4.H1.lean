import OMAReductions.R_Erdos41_erdos_41_R4
import Mathlib

/-!
# Proof of Erdos41.erdos_41.R4.H1

Proves both components of `Erdos41.erdos_41.R4.H1`:
1. **Classical `B₃` volume bound (`(A ∩ Set.Icc 1 M).ncard ^ 3 ≤ 18 * M`)**:
   Let `S` be the finite set `(A ∩ Set.Icc 1 M).toFinset`. Every ordered triple
   `(a, b, c) ∈ S ×ˢ S ×ˢ S` sums to `a + b + c ∈ Finset.Icc 3 (3 * M)`.
   By `Erdos41.NtupleCondition A 3`, any two triples `(a, b, c)` and `(a₀, b₀, c₀)`
   with the same sum determine the same 3-element multiset `{a, b, c} = {a₀, b₀, c₀}`,
   so `(a, b, c)` is one of the at most `6` permutations of `(a₀, b₀, c₀)`.
   Summing over `s ∈ Finset.Icc 3 (3 * M)` gives
   `S.card ^ 3 = (S ×ˢ S ×ˢ S).card ≤ 6 * (3 * M) = 18 * M`.
2. **Cube-scale `liminf = 0` bridge**:
   The volume bound guarantees `f N = |A ∩ [1, N]| / N^(1/3)` is bounded below by `0`
   and above by `18^(1/3)` (`IsBoundedUnder`), so `liminf f atTop` is well-behaved in `ℝ`:
   - `0 ≤ liminf f atTop` since `0 ≤ f N` for all `N`.
   - For every `ε > 0`, picking `D > 1 / ε` and infinitely many `m` with
     `D * |A ∩ [1, m³]| ≤ m` gives `f (m³) ≤ 1 / D < ε` frequently, hence
     `liminf f atTop ≤ ε`. Letting `ε → 0` yields `liminf f atTop = 0`.
-/

open Filter Set Finset
open scoped Classical

namespace OMA.P_Erdos41_erdos_41_R4_H1

private lemma triple_perms_of_multiset_eq {a b c a₀ b₀ c₀ : ℕ}
    (h : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) = a₀ ::ₘ b₀ ::ₘ c₀ ::ₘ 0) :
    (a, b, c) ∈ ({(a₀, b₀, c₀), (a₀, c₀, b₀), (b₀, a₀, c₀),
      (b₀, c₀, a₀), (c₀, a₀, b₀), (c₀, b₀, a₀)} : Finset (ℕ × ℕ × ℕ)) := by
  have ha : a ∈ (a₀ ::ₘ b₀ ::ₘ c₀ ::ₘ 0 : Multiset ℕ) := h ▸ by simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · have hbc : (b ::ₘ c ::ₘ 0 : Multiset ℕ) = b₀ ::ₘ c₀ ::ₘ 0 :=
      (Multiset.cons_inj_right a).mp h
    have hb : b ∈ (b₀ ::ₘ c₀ ::ₘ 0 : Multiset ℕ) := hbc ▸ by simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hb
    rcases hb with rfl | rfl
    · have hc : c = c₀ := (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right b).mp hbc)
      subst hc; simp
    · have hc : c = b₀ := by
        have h1 : (b ::ₘ c ::ₘ 0 : Multiset ℕ) = b ::ₘ b₀ ::ₘ 0 := by
          rw [hbc, Multiset.cons_swap]
        exact (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right b).mp h1)
      subst hc; simp
  · have hbc : (b ::ₘ c ::ₘ 0 : Multiset ℕ) = a₀ ::ₘ c₀ ::ₘ 0 := by
      have h1 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) = a ::ₘ a₀ ::ₘ c₀ ::ₘ 0 := by
        rw [h, Multiset.cons_swap]
      exact (Multiset.cons_inj_right a).mp h1
    have hb : b ∈ (a₀ ::ₘ c₀ ::ₘ 0 : Multiset ℕ) := hbc ▸ by simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hb
    rcases hb with rfl | rfl
    · have hc : c = c₀ := (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right b).mp hbc)
      subst hc; simp
    · have hc : c = a₀ := by
        have h1 : (b ::ₘ c ::ₘ 0 : Multiset ℕ) = b ::ₘ a₀ ::ₘ 0 := by
          rw [hbc, Multiset.cons_swap]
        exact (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right b).mp h1)
      subst hc; simp
  · have hbc : (b ::ₘ c ::ₘ 0 : Multiset ℕ) = a₀ ::ₘ b₀ ::ₘ 0 := by
      have h1 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) = a ::ₘ a₀ ::ₘ b₀ ::ₘ 0 := by
        rw [h, Multiset.cons_swap b₀ a, Multiset.cons_swap a₀ a]
      exact (Multiset.cons_inj_right a).mp h1
    have hb : b ∈ (a₀ ::ₘ b₀ ::ₘ 0 : Multiset ℕ) := hbc ▸ by simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hb
    rcases hb with rfl | rfl
    · have hc : c = b₀ := (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right b).mp hbc)
      subst hc; simp
    · have hc : c = a₀ := by
        have h1 : (b ::ₘ c ::ₘ 0 : Multiset ℕ) = b ::ₘ a₀ ::ₘ 0 := by
          rw [hbc, Multiset.cons_swap]
        exact (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right b).mp h1)
      subst hc; simp

end OMA.P_Erdos41_erdos_41_R4_H1

theorem OMA.solution : OMA.R_Erdos41_erdos_41_R4.H1 := by
  classical
  unfold OMA.R_Erdos41_erdos_41_R4.H1
  constructor
  · -- Part 1: Classical `B₃` volume bound `|A ∩ [1, M]|³ ≤ 18 * M`.
    intro A hB3 M
    have hfin : (A ∩ Set.Icc 1 M).Finite := (Set.finite_Icc 1 M).inter_of_right A
    let S : Finset ℕ := hfin.toFinset
    rw [Set.ncard_eq_toFinset_card _ hfin]
    change S.card ^ 3 ≤ 18 * M
    by_cases hM : M = 0
    · subst hM
      have hS0 : S = ∅ := by
        ext x; simp [S]
      rw [hS0]; simp
    · let T : Finset (ℕ × ℕ × ℕ) := S ×ˢ (S ×ˢ S)
      let f : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
      have hmaps : ∀ p ∈ T, f p ∈ Finset.Icc 3 (3 * M) := by
        intro ⟨a, b, c⟩ hp
        have h1 := Finset.mem_product.mp hp
        have h2 := Finset.mem_product.mp h1.2
        have ha : a ∈ A ∩ Set.Icc 1 M := hfin.mem_toFinset.mp h1.1
        have hb : b ∈ A ∩ Set.Icc 1 M := hfin.mem_toFinset.mp h2.1
        have hc : c ∈ A ∩ Set.Icc 1 M := hfin.mem_toFinset.mp h2.2
        dsimp only [f]
        exact Finset.mem_Icc.mpr ⟨by have := ha.2.1; have := hb.2.1; have := hc.2.1; omega,
          by have := ha.2.2; have := hb.2.2; have := hc.2.2; omega⟩
      have hfib : ∀ s ∈ Finset.Icc 3 (3 * M), (T.filter (fun p => f p = s)).card ≤ 6 := by
        intro s _
        by_cases hne : (T.filter (fun p => f p = s)).Nonempty
        · obtain ⟨⟨a₀, b₀, c₀⟩, hp₀⟩ := hne
          have hp₀T := (Finset.mem_filter.mp hp₀).1
          have hp₀s : a₀ + b₀ + c₀ = s := (Finset.mem_filter.mp hp₀).2
          have h0_1 := Finset.mem_product.mp hp₀T
          have h0_2 := Finset.mem_product.mp h0_1.2
          have ha₀A : a₀ ∈ A := (hfin.mem_toFinset.mp h0_1.1).1
          have hb₀A : b₀ ∈ A := (hfin.mem_toFinset.mp h0_2.1).1
          have hc₀A : c₀ ∈ A := (hfin.mem_toFinset.mp h0_2.2).1
          let P6 : Finset (ℕ × ℕ × ℕ) :=
            {(a₀, b₀, c₀), (a₀, c₀, b₀), (b₀, a₀, c₀), (b₀, c₀, a₀), (c₀, a₀, b₀), (c₀, b₀, a₀)}
          have hsub : T.filter (fun p => f p = s) ⊆ P6 := by
            intro ⟨a, b, c⟩ hp
            have hpT := (Finset.mem_filter.mp hp).1
            have hps : a + b + c = s := (Finset.mem_filter.mp hp).2
            have h1 := Finset.mem_product.mp hpT
            have h2 := Finset.mem_product.mp h1.2
            have haA : a ∈ A := (hfin.mem_toFinset.mp h1.1).1
            have hbA : b ∈ A := (hfin.mem_toFinset.mp h2.1).1
            have hcA : c ∈ A := (hfin.mem_toFinset.mp h2.2).1
            have hmeq : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) = a₀ ::ₘ b₀ ::ₘ c₀ ::ₘ 0 := by
              apply hB3 (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) (a₀ ::ₘ b₀ ::ₘ c₀ ::ₘ 0 : Multiset ℕ)
              · intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              · intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              · rfl
              · rfl
              · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]; omega
            exact OMA.P_Erdos41_erdos_41_R4_H1.triple_perms_of_multiset_eq hmeq
          have hP6 : P6.card ≤ 6 := by
            dsimp only [P6]
            refine (Finset.card_insert_le _ _).trans ?_
            refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
            refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
            refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
            refine Nat.add_le_add_right Finset.card_le_two 1
          exact (Finset.card_le_card hsub).trans hP6
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le 6
      have hTcard : T.card = S.card ^ 3 := by
        simp [T, Finset.card_product, pow_succ, mul_assoc]
      calc S.card ^ 3 = T.card := hTcard.symm
        _ = ∑ s ∈ Finset.Icc 3 (3 * M), (T.filter (fun p => f p = s)).card :=
            (Finset.card_eq_sum_card_fiberwise hmaps)
        _ ≤ ∑ _s ∈ Finset.Icc 3 (3 * M), 6 := Finset.sum_le_sum hfib
        _ = (Finset.Icc 3 (3 * M)).card * 6 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (3 * M) * 6 := by
            rw [Nat.card_Icc]
            exact Nat.mul_le_mul_right 6 (by omega)
        _ = 18 * M := by ring
  · -- Part 2: Cube-scale `liminf = 0` bridge.
    intro A hvol hcube
    let g : ℕ → ℝ := fun N => ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)
    have hg_nonneg : ∀ N : ℕ, 0 ≤ g N := fun N =>
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hg_le : ∀ N : ℕ, g N ≤ 18 := by
      intro N
      by_cases hN0 : N = 0
      · subst hN0
        simp [g]
      · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
        have hden_pos : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN_pos _
        rw [div_le_iff₀ hden_pos]
        have hvol_R : ((A ∩ Set.Icc 1 N).ncard : ℝ) ^ 3 ≤ 18 * (N : ℝ) := by
          exact_mod_cast hvol N
        have hrhs_cube : (18 * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 18 ^ 3 * (N : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hN_pos.le]
          norm_num
        have hcube_le : ((A ∩ Set.Icc 1 N).ncard : ℝ) ^ 3 ≤ (18 * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
          rw [hrhs_cube]
          nlinarith
        nlinarith [sq_nonneg ((A ∩ Set.Icc 1 N).ncard : ℝ),
          sq_nonneg (18 * (N : ℝ) ^ (1 / 3 : ℝ)),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) (A ∩ Set.Icc 1 N).ncard)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) hden_pos.le)]
    have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop g :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall hg_nonneg)⟩
    have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) atTop g :=
      ⟨18, Filter.eventually_map.mpr (Eventually.of_forall hg_le)⟩
    have hge0 : 0 ≤ Filter.atTop.liminf g :=
      Filter.le_liminf_of_le hbdd_above.isCoboundedUnder_ge (Eventually.of_forall hg_nonneg)
    have hle0 : Filter.atTop.liminf g ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨D, hD⟩ := exists_nat_gt (1 / ε)
      have hD1 : 1 ≤ D := by
        have hpos : (0 : ℝ) < (D : ℝ) := lt_trans (by positivity) hD
        exact_mod_cast (by exact_mod_cast hpos : (0 : ℕ) < D)
      have hfreq : ∃ᶠ N : ℕ in atTop, g N ≤ ε := by
        rw [Filter.frequently_atTop]
        intro N₀
        obtain ⟨m, hm_ge, hm_bound⟩ := hcube D (max N₀ 1) hD1
        have hm1 : 1 ≤ m := (le_max_right N₀ 1).trans hm_ge
        have hmN0 : N₀ ≤ m := (le_max_left N₀ 1).trans hm_ge
        have hm3_ge : N₀ ≤ m ^ 3 := by
          have : m ≤ m ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) m
          omega
        refine ⟨m ^ 3, hm3_ge, ?_⟩
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hpow_eq : ((m ^ 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = (m : ℝ) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul hm_pos.le]
          norm_num
        dsimp only [g]
        rw [hpow_eq, div_le_iff₀ hm_pos]
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
        have h1_lt : 1 < (D : ℝ) * ε := (div_lt_iff₀ hε).mp hD
        have hbd_R : (D : ℝ) * ((A ∩ Set.Icc 1 (m ^ 3)).ncard : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hm_bound
        have hmulD : (D : ℝ) * ((A ∩ Set.Icc 1 (m ^ 3)).ncard : ℝ) ≤ (D : ℝ) * (ε * (m : ℝ)) := by
          calc (D : ℝ) * ((A ∩ Set.Icc 1 (m ^ 3)).ncard : ℝ)
              ≤ (m : ℝ) := hbd_R
            _ = 1 * (m : ℝ) := (one_mul _).symm
            _ ≤ ((D : ℝ) * ε) * (m : ℝ) := mul_le_mul_of_nonneg_right h1_lt.le hm_pos.le
            _ = (D : ℝ) * (ε * (m : ℝ)) := by ring
        exact le_of_mul_le_mul_left hmulD hD_pos
      exact Filter.liminf_le_of_frequently_le hfreq hbdd_below
    exact le_antisymm hle0 hge0
