import OMAReductions.R_Erdos895_erdos_895_variants_hindman_R1
import Mathlib

-- Proof of Erdos895.erdos_895.variants.hindman.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos895.erdos_895.variants.hindman.R1.H1`

Discharges `k = 0` (`Fin.elim0`, `I = ∅`) and `k = 1` (`fun _ => 1`, `I = {1}` for `n ≥ 1`), and
for `k ≥ 2` establishes the bijection between independent Hindman sets `I` and pairwise
non-adjacent nonempty subset sums of `a : Fin k → ℕ` with `1 ≤ a 0` and `∑ i, a i ≤ n`.
-/

namespace OMA.P_Erdos895_erdos_895_variants_hindman_R1_H1

open Filter Erdos895

theorem proof : OMA.R_Erdos895_erdos_895_variants_hindman_R1.H1 := by
  constructor
  · intro h k hk
    filter_upwards [h k] with n hn G hG
    obtain ⟨a, ha, I, hIindep, hIeq⟩ := hn G hG
    have h0_mem : a ⟨0, by omega⟩ ∈ Subtype.val '' I := by
      rw [hIeq]
      exact ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, by simp⟩
    obtain ⟨x₀, _, hx₀⟩ := h0_mem
    have ha0 : 1 ≤ a ⟨0, by omega⟩ := by
      rw [← hx₀]
      exact x₀.2.1
    have huniv_mem : (∑ i : Fin k, a i) ∈ Subtype.val '' I := by
      rw [hIeq]
      exact ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩, rfl⟩
    obtain ⟨xU, _, hxU⟩ := huniv_mem
    have hsum_le : (∑ i : Fin k, a i) ≤ n := by
      rw [← hxU]
      exact xU.2.2
    refine ⟨a, ha, ha0, hsum_le, fun S T hS_ne hT_ne hS hT hadj => ?_⟩
    have hSm : (∑ i ∈ S, a i) ∈ Subtype.val '' I := by
      rw [hIeq]; exact ⟨S, hS_ne, rfl⟩
    have hTm : (∑ i ∈ T, a i) ∈ Subtype.val '' I := by
      rw [hIeq]; exact ⟨T, hT_ne, rfl⟩
    obtain ⟨u, huI, huval⟩ := hSm
    obtain ⟨v, hvI, hvval⟩ := hTm
    have hu_eq : u = ⟨∑ i ∈ S, a i, hS⟩ := Subtype.ext huval
    have hv_eq : v = ⟨∑ i ∈ T, a i, hT⟩ := Subtype.ext hvval
    rw [← hu_eq, ← hv_eq] at hadj
    have huv : u ≠ v := G.ne_of_adj hadj
    exact hIindep huI hvI huv hadj
  · intro h k
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · interval_cases k
      · refine Eventually.of_forall fun n G _ => ?_
        refine ⟨Fin.elim0, fun i => Fin.elim0 i, ∅, by simp [SimpleGraph.IsIndepSet], ?_⟩
        ext m
        simp only [Set.image_empty, Set.mem_empty_iff_false, Set.mem_setOf_eq, false_iff,
          not_exists, not_and]
        intro S hS
        obtain ⟨i, _⟩ := hS
        exact Fin.elim0 i
      · filter_upwards [eventually_ge_atTop 1] with n hn G _
        refine ⟨fun _ => 1, fun i j hij => by omega, {⟨1, ⟨le_rfl, hn⟩⟩},
          by simp [SimpleGraph.IsIndepSet], ?_⟩
        ext m
        simp only [Set.image_singleton, Set.mem_singleton_iff, Set.mem_setOf_eq]
        constructor
        · rintro rfl
          exact ⟨Finset.univ, Finset.univ_nonempty, by simp⟩
        · rintro ⟨S, hSne, rfl⟩
          have hS : S = Finset.univ := by
            ext i
            simp only [Finset.mem_univ, iff_true]
            obtain ⟨j, hj⟩ := hSne
            have : i = j := Subsingleton.elim i j
            rwa [this]
          rw [hS]
          simp
    · filter_upwards [h k hge] with n hn G hG
      obtain ⟨a, ha, ha0, hsum_le, hnadj⟩ := hn G hG
      set I : Set (Set.Icc 1 n) :=
        {x | ∃ S : Finset (Fin k), S.Nonempty ∧ (x : ℕ) = ∑ i ∈ S, a i}
      refine ⟨a, ha, I, ?_, ?_⟩
      · intro x hx y hy _ hadj
        obtain ⟨S, hSne, hxval⟩ := hx
        obtain ⟨T, hTne, hyval⟩ := hy
        have hS : ∑ i ∈ S, a i ∈ Set.Icc 1 n := by rw [← hxval]; exact x.2
        have hT : ∑ i ∈ T, a i ∈ Set.Icc 1 n := by rw [← hyval]; exact y.2
        have hx_eq : x = ⟨∑ i ∈ S, a i, hS⟩ := Subtype.ext hxval
        have hy_eq : y = ⟨∑ i ∈ T, a i, hT⟩ := Subtype.ext hyval
        rw [hx_eq, hy_eq] at hadj
        exact hnadj S T hSne hTne hS hT hadj
      · ext m
        simp only [Set.mem_image, Set.mem_setOf_eq, I]
        constructor
        · rintro ⟨x, ⟨S, hSne, hxval⟩, rfl⟩
          exact ⟨S, hSne, hxval⟩
        · rintro ⟨S, hSne, rfl⟩
          obtain ⟨i₀, hi₀⟩ := hSne
          have h1 : 1 ≤ ∑ i ∈ S, a i := by
            have hle1 : a ⟨0, by omega⟩ ≤ a i₀ :=
              ha.monotone (show (⟨0, by omega⟩ : Fin k) ≤ i₀ from Nat.zero_le i₀.val)
            have hle2 : a i₀ ≤ ∑ i ∈ S, a i :=
              Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi₀
            omega
          have h2 : ∑ i ∈ S, a i ≤ n := by
            have hle : ∑ i ∈ S, a i ≤ ∑ i : Fin k, a i :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ S)
            omega
          exact ⟨⟨∑ i ∈ S, a i, ⟨h1, h2⟩⟩, ⟨S, ⟨i₀, hi₀⟩, rfl⟩, rfl⟩

end OMA.P_Erdos895_erdos_895_variants_hindman_R1_H1

theorem OMA.solution : OMA.R_Erdos895_erdos_895_variants_hindman_R1.H1 :=
  OMA.P_Erdos895_erdos_895_variants_hindman_R1_H1.proof
