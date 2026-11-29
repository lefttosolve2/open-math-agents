import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R5
import Mathlib
open Finset
namespace Desk5Alt
lemma key (A S : Finset ℕ) (hS : S ⊆ A) (m : ℕ) (hm : 0 < m) :
    m ^ S.card * ∑ T ∈ A.powerset.filter (fun T => S ⊆ T), (m-1) ^ (A.card - T.card)
      = m ^ A.card := by
  have h1 : A.powerset.filter (fun T => S ⊆ T) = (A \ S).powerset.image (fun U => S ∪ U) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hTA, hST⟩
      exact ⟨T \ S, sdiff_subset_sdiff hTA le_rfl, union_sdiff_of_subset hST⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨union_subset hS (hU.trans sdiff_subset), subset_union_left⟩
  have hinj : ∀ U ∈ (A \ S).powerset, ∀ V ∈ (A \ S).powerset, S ∪ U = S ∪ V → U = V := by
    intro U hU V hV h
    rw [mem_powerset] at hU hV
    have eU : (S ∪ U) \ S = U := by
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hU sdiff_disjoint)
    have eV : (S ∪ V) \ S = V := by
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hV sdiff_disjoint)
    rw [← eU, ← eV, h]
  rw [h1, sum_image hinj]
  have h2 : ∀ U ∈ (A \ S).powerset, (m-1) ^ (A.card - (S ∪ U).card)
      = 1 ^ U.card * (m-1) ^ ((A \ S).card - U.card) := by
    intro U hU
    rw [mem_powerset] at hU
    have hdisj : Disjoint S U := disjoint_of_subset_right hU disjoint_sdiff
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hS, one_pow, one_mul]
    congr 1
    omega
  rw [sum_congr rfl h2, sum_pow_mul_eq_add_pow, card_sdiff_of_subset hS]
  have h3 : 1 + (m - 1) = m := by omega
  rw [h3, ← pow_add]
  congr 1
  have := card_le_card hS
  omega
def tri (p : ℕ × ℕ) : Finset ℕ := {p.1, p.1+p.2, p.1+2*p.2}
lemma tri_card (p : ℕ × ℕ) (hp : 0 < p.2) : (tri p).card = 3 := by
  unfold tri
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton]; omega
  · simp only [mem_insert, mem_singleton]; omega
lemma exists_good {ι : Type*} (P : Finset ι) (c W B : ι → ℕ) (i0 : ι) (hi0 : i0 ∈ P)
    (hc : c i0 = 1) (m M WA SE : ℕ) (hm : 0 < m)
    (h0 : ∑ T ∈ P, c T = M) (hW : m * ∑ T ∈ P, c T * W T = M * WA)
    (hB : m^3 * ∑ T ∈ P, c T * B T = M * SE) :
    ∃ T ∈ P, m^2 * WA + m^3 * B T ≤ m^3 * W T + SE := by
  by_contra! hcon
  have hlt : ∑ T ∈ P, c T * (m^3 * W T + SE) < ∑ T ∈ P, c T * (m^2 * WA + m^3 * B T) := by
    apply sum_lt_sum
    · intro T hT
      exact Nat.mul_le_mul_left _ (hcon T hT).le
    · refine ⟨i0, hi0, ?_⟩
      rw [hc, one_mul, one_mul]
      exact hcon i0 hi0
  have eL : ∑ T ∈ P, c T * (m^3 * W T + SE)
      = m^3 * ∑ T ∈ P, c T * W T + SE * ∑ T ∈ P, c T := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    ring
  have eR : ∑ T ∈ P, c T * (m^2 * WA + m^3 * B T)
      = m^2 * WA * ∑ T ∈ P, c T + m^3 * ∑ T ∈ P, c T * B T := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    ring
  rw [eL, eR, h0] at hlt
  have hlt2 := Nat.mul_lt_mul_of_pos_left hlt hm
  have fL : m * (m^3 * ∑ T ∈ P, c T * W T + SE * M) = m^3 * (M * WA) + m * (M * SE) := by
    rw [← hW]
    ring
  have fR : m * (m^2 * WA * M + m^3 * ∑ T ∈ P, c T * B T) = m^3 * (M * WA) + m * (M * SE) := by
    rw [← hB]
    ring
  rw [fL, fR] at hlt2
  exact lt_irrefl _ hlt2
theorem alteration (A : Finset ℕ) (E : Finset (ℕ × ℕ)) (w : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (hE : ∀ p ∈ E, 0 < p.2 ∧ p.1 ∈ A ∧ p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A) :
    ∃ C ⊆ A, (∀ p ∈ E, p.1 ∈ C → p.1+p.2 ∈ C → p.1+2*p.2 ∉ C) ∧
      m^2 * (∑ x ∈ A, w x) ≤ m^3 * (∑ x ∈ C, w x) +
        ∑ p ∈ E, min (w p.1) (min (w (p.1+p.2)) (w (p.1+2*p.2))) := by
  classical
  have cheap : ∀ p : ℕ × ℕ, ∃ v ∈ tri p,
      w v = min (w p.1) (min (w (p.1+p.2)) (w (p.1+2*p.2))) := by
    intro p
    rcases min_choice (w p.1) (min (w (p.1+p.2)) (w (p.1+2*p.2))) with h' | h'
    · exact ⟨p.1, by simp [tri], by rw [h']⟩
    · rcases min_choice (w (p.1+p.2)) (w (p.1+2*p.2)) with h | h
      · exact ⟨p.1+p.2, by simp [tri], by rw [h', h]⟩
      · exact ⟨p.1+2*p.2, by simp [tri], by rw [h', h]⟩
  choose v hv hvw using cheap
  have htriA : ∀ p ∈ E, tri p ⊆ A := by
    intro p hp
    obtain ⟨_, h0, h1, h2⟩ := hE p hp
    simp only [tri, insert_subset_iff, singleton_subset_iff]
    exact ⟨h0, h1, h2⟩
  let mn : ℕ × ℕ → ℕ := fun p => min (w p.1) (min (w (p.1+p.2)) (w (p.1+2*p.2)))
  let W : Finset ℕ → ℕ := fun T => ∑ x ∈ T, w x
  let B : Finset ℕ → ℕ := fun T => ∑ p ∈ E.filter (fun p => tri p ⊆ T), mn p
  have step1 : ∀ T ⊆ A, ∃ C ⊆ A, (∀ p ∈ E, p.1 ∈ C → p.1+p.2 ∈ C → p.1+2*p.2 ∉ C) ∧
      W T ≤ W C + B T := by
    intro T hT
    let D := (E.filter (fun p => tri p ⊆ T)).image v
    have hDT : D ⊆ T := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hp).2 (hv p)
    refine ⟨T \ D, sdiff_subset.trans hT, ?_, ?_⟩
    · intro p hp h0 h1 h2
      have hsub : tri p ⊆ T := by
        simp only [tri, insert_subset_iff, singleton_subset_iff]
        exact ⟨(mem_sdiff.mp h0).1, (mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩
      have hvD : v p ∈ D := mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hsub⟩, rfl⟩
      have hvp := hv p
      simp only [tri, mem_insert, mem_singleton] at hvp
      rcases hvp with h | h | h
      · exact (mem_sdiff.mp h0).2 (h ▸ hvD)
      · exact (mem_sdiff.mp h1).2 (h ▸ hvD)
      · exact (mem_sdiff.mp h2).2 (h ▸ hvD)
    · have e1 : W T = W (T \ D) + ∑ x ∈ D, w x := (sum_sdiff hDT).symm
      have e2 : ∑ x ∈ D, w x ≤ ∑ p ∈ E.filter (fun p => tri p ⊆ T), w (v p) :=
        sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      have e3 : ∑ p ∈ E.filter (fun p => tri p ⊆ T), w (v p) = B T :=
        sum_congr rfl (fun p _ => hvw p)
      omega
  let P := A.powerset
  let c : Finset ℕ → ℕ := fun T => (m-1) ^ (A.card - T.card)
  have hc0 : ∑ T ∈ P, c T = m ^ A.card := by
    have := key A ∅ (empty_subset _) m hm
    rw [card_empty, pow_zero, one_mul] at this
    rw [← this]
    apply sum_congr _ (fun _ _ => rfl)
    rw [filter_true_of_mem (fun T _ => empty_subset T)]
  have hcW : m * ∑ T ∈ P, c T * W T = m ^ A.card * W A := by
    have e1 : ∑ T ∈ P, c T * W T
        = ∑ x ∈ A, ∑ T ∈ P.filter (fun T => {x} ⊆ T), c T * w x := by
      simp only [W, mul_sum]
      apply sum_comm'
      intro T x
      simp only [P, mem_filter, mem_powerset, singleton_subset_iff]
      constructor
      · rintro ⟨hTA, hx⟩
        exact ⟨⟨hTA, hx⟩, hTA hx⟩
      · rintro ⟨⟨hTA, hx⟩, _⟩
        exact ⟨hTA, hx⟩
    rw [e1]
    simp only [W]
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [← sum_mul, ← mul_assoc]
    have := key A {x} (singleton_subset_iff.mpr hx) m hm
    rw [card_singleton, pow_one] at this
    rw [this]
  have hcB : m ^ 3 * ∑ T ∈ P, c T * B T = m ^ A.card * ∑ p ∈ E, mn p := by
    have e1 : ∑ T ∈ P, c T * B T
        = ∑ p ∈ E, ∑ T ∈ P.filter (fun T => tri p ⊆ T), c T * mn p := by
      simp only [B, mul_sum]
      apply sum_comm'
      intro T p
      simp only [P, mem_filter, mem_powerset]
      tauto
    rw [e1, mul_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [← sum_mul, ← mul_assoc]
    have := key A (tri p) (htriA p hp) m hm
    rw [tri_card p (hE p hp).1] at this
    rw [this]
  have hexists : ∃ T ∈ P, m^2 * W A + m^3 * B T ≤ m^3 * W T + ∑ p ∈ E, mn p :=
    exists_good P c W B A (mem_powerset_self A) (by simp [c]) m (m ^ A.card) (W A)
      (∑ p ∈ E, mn p) hm hc0 hcW hcB
  obtain ⟨T, hTP, hT⟩ := hexists
  obtain ⟨C, hCA, hCfree, hC⟩ := step1 T (mem_powerset.mp hTP)
  refine ⟨C, hCA, hCfree, ?_⟩
  have h3 : m^3 * W T ≤ m^3 * W C + m^3 * B T := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ hC
  change m^2 * W A ≤ m^3 * W C + ∑ p ∈ E, mn p
  omega
end Desk5Alt
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R5.H2 := by
  intro A E w m hm hE
  exact Desk5Alt.alteration A E w m hm hE
