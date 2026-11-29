import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1
import Mathlib

open Finset
open scoped BigOperators

namespace OMAProofLagTransfer

/-- Ordered pairs `x < y` in a finset number at most half its square. -/
theorem pairs_lt (U : Finset ℕ) :
    2 * ((U ×ˢ U).filter (fun p : ℕ × ℕ => p.1 < p.2)).card ≤ U.card ^ 2 := by
  have hsw : ((U ×ˢ U).filter (fun p : ℕ × ℕ => p.1 < p.2)).card =
      ((U ×ˢ U).filter (fun p : ℕ × ℕ => p.2 < p.1)).card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p hp
      rw [mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _; rfl
    · intro p _; rfl
  have hdisj : Disjoint ((U ×ˢ U).filter (fun p : ℕ × ℕ => p.1 < p.2))
      ((U ×ˢ U).filter (fun p : ℕ × ℕ => p.2 < p.1)) := by
    rw [disjoint_left]
    intro p h1 h2
    rw [mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hsub : (U ×ˢ U).filter (fun p : ℕ × ℕ => p.1 < p.2) ∪
      (U ×ˢ U).filter (fun p : ℕ × ℕ => p.2 < p.1) ⊆ U ×ˢ U :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_product] at this
  rw [sq]; omega

/-- Summing the number of shifts `x ↦ x + d` that stay in `U` over positive lags. -/
theorem sum_shift (U D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) :
    2 * ∑ d ∈ D, (U.filter (fun x => x + d ∈ U)).card ≤ U.card ^ 2 := by
  refine le_trans ?_ (pairs_lt U)
  apply Nat.mul_le_mul_left
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p : (Σ _ : ℕ, ℕ) => (p.2, p.2 + p.1)) ?_ ?_
  · intro p hp
    rw [mem_coe, mem_sigma, mem_filter] at hp
    rw [mem_coe, mem_filter, mem_product]
    dsimp only
    have := hD _ hp.1
    exact ⟨⟨hp.2.1, hp.2.2⟩, by omega⟩
  · rintro ⟨d1, x1⟩ _ ⟨d2, x2⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    have : d1 = d2 := by omega
    subst this
    rfl

end OMAProofLagTransfer

open OMAProofLagTransfer in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro A Q Z T h
  obtain ⟨P, q, G, S, R, hq, hqQ, hQP, hG, hGne, hZ, hS, hR, hsum⟩ := h
  set D := (Icc 1 Q).filter (fun d => (d-1)%q∈G) with hDdef
  have hP : 0 < P := by omega
  have hDmem : ∀ d ∈ D, 1 ≤ d ∧ d ≤ Q := by
    intro d hd
    rw [hDdef, mem_filter, mem_Icc] at hd
    exact hd.1
  -- the five-point count is the shifted count in `T s`
  have key1 : ∀ s d, (A.filter (fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧
        x+d+s∈A ∧ x+d+2*s∈A)) = (T s).filter (fun x => x + d ∈ T s) := by
    intro s d
    ext x
    simp only [T, mem_filter]
    tauto
  -- screened lags
  have key2 : ∀ d ∈ D, ∀ s ∈ S, ((T s).filter (fun x => x + d ∈ T s)).card ≤
      2 * ((T s).filter fun x => x%q∉R s (x/P)).card := by
    intro d hd s hs
    obtain ⟨hd1, hdQ⟩ := hDmem d hd
    set F := (T s).filter (fun x => x + d ∈ T s) with hF
    rw [← card_filter_add_card_filter_not (s := F) (fun x => x%q∉R s (x/P))]
    have hA : (F.filter (fun x => x%q∉R s (x/P))).card ≤
        ((T s).filter fun x => x%q∉R s (x/P)).card := by
      apply card_le_card
      intro x hx
      rw [mem_filter] at hx ⊢
      rw [hF, mem_filter] at hx
      exact ⟨hx.1.1, hx.2⟩
    have hB : (F.filter (fun x => ¬ (x%q∉R s (x/P)))).card ≤
        ((T s).filter fun x => x%q∉R s (x/P)).card := by
      refine card_le_card_of_injOn (fun x => x + d) ?_ ?_
      · intro x hx
        rw [mem_coe, mem_filter] at hx
        rw [hF, mem_filter] at hx
        rw [mem_coe, mem_filter]
        refine ⟨hx.1.2, ?_⟩
        have hin : x % q ∈ R s (x / P) := not_not.mp hx.2
        have hRx := hR d hd s hs (x / P) (x % q) hin
        rw [Nat.mod_add_mod] at hRx
        have hx' : x + d = (x % P + d) + P * (x / P) := by
          have := Nat.mod_add_div x P; omega
        have hlt : (x % P + d) / P < 2 := by
          rw [Nat.div_lt_iff_lt_mul hP]
          have := Nat.mod_lt x hP
          omega
        have hdiv : (x + d) / P = x / P + (x % P + d) / P := by
          rw [hx', Nat.add_mul_div_left _ _ hP]; ring
        rcases (show (x % P + d) / P = 0 ∨ (x % P + d) / P = 1 by
          generalize (x % P + d) / P = t at hlt ⊢; omega) with h0 | h1
        · rw [hdiv, h0, add_zero]; exact hRx.1
        · rw [hdiv, h1]; exact hRx.2
      · intro x _ y _ hxy
        simp only at hxy
        omega
    omega
  -- size of the lag set
  have key4 : (Q/q) * G.card ≤ D.card := by
    have hc : (Q/q) * G.card = (range (Q/q) ×ˢ G).card := by
      rw [card_product, card_range]
    rw [hc]
    refine card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 + p.1 * q + 1) ?_ ?_
    · intro p hp
      rw [mem_coe, mem_product, mem_range] at hp
      have hg : p.2 < q := mem_range.mp (hG hp.2)
      have hj : p.1 + 1 ≤ Q / q := hp.1
      have hm : (p.1 + 1) * q ≤ (Q / q) * q := Nat.mul_le_mul hj le_rfl
      have hm2 : (Q / q) * q ≤ Q := Nat.div_mul_le_self Q q
      rw [add_mul, one_mul] at hm
      rw [mem_coe, hDdef, mem_filter, mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have : p.2 + p.1 * q + 1 - 1 = p.2 + p.1 * q := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
      exact hp.2
    · rintro ⟨j1, g1⟩ h1 ⟨j2, g2⟩ h2 hh
      rw [mem_coe, mem_product] at h1 h2
      have hg1 : g1 < q := mem_range.mp (hG h1.2)
      have hg2 : g2 < q := mem_range.mp (hG h2.2)
      simp only at hh
      have he : g1 + j1 * q = g2 + j2 * q := by omega
      have hmod := congrArg (· % q) he
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg1, Nat.mod_eq_of_lt hg2] at hmod
      subst hmod
      have : j1 * q = j2 * q := by omega
      have := Nat.eq_of_mul_eq_mul_right hq this
      subst this
      rfl
  have hDne : D.Nonempty := by
    rw [← card_pos]
    have h1 : 0 < Q / q := Nat.div_pos hqQ hq
    have h2 : 0 < G.card := card_pos.mpr hGne
    exact lt_of_lt_of_le (Nat.mul_pos h1 h2) key4
  set cnt : ℕ → ℕ → ℕ := fun s d => ((T s).filter (fun x => x + d ∈ T s)).card with hcnt
  have hZ1 : (0:ℝ) ≤ Z - 1 := by linarith
  have hpig : ∑ d ∈ D, ∑ s ∈ Icc 1 4 \ S, (2 * (cnt s d : ℝ)) ≤ ∑ d ∈ D, 2 * (Z - 1) := by
    rw [sum_comm, sum_const, nsmul_eq_mul]
    calc ∑ s ∈ Icc 1 4 \ S, ∑ d ∈ D, 2 * (cnt s d : ℝ)
        ≤ ∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ) := by
          apply sum_le_sum
          intro s _
          have := sum_shift (T s) D (fun d hd => (hDmem d hd).1)
          rw [← mul_sum]
          exact_mod_cast this
      _ ≤ 2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1) := hsum
      _ ≤ 2 * (D.card : ℝ) * (Z - 1) := by
          have : (((Q/q)*G.card : ℕ):ℝ) ≤ (D.card : ℝ) := by exact_mod_cast key4
          nlinarith
      _ = (D.card : ℝ) * (2 * (Z - 1)) := by ring
  obtain ⟨d, hdD, hd⟩ := exists_le_of_sum_le hDne hpig
  obtain ⟨hd1, hdQ⟩ := hDmem d hdD
  refine ⟨d, hd1, hdQ, ?_⟩
  intro s hs0 hs4
  rw [key1 s d]
  change 1 + (cnt s d : ℝ) ≤ Z
  by_cases hsS : s ∈ S
  · have h2 := key2 d hdD s hsS
    have h3 := hS s hsS
    have h2' : (cnt s d : ℝ) ≤ ((2 * ((T s).filter fun x => x%q∉R s (x/P)).card : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3 h2'
    linarith
  · have hmem : s ∈ Icc 1 4 \ S := by
      rw [mem_sdiff, mem_Icc]; exact ⟨⟨hs0, hs4⟩, hsS⟩
    have hle : 2 * (cnt s d : ℝ) ≤ ∑ s ∈ Icc 1 4 \ S, (2 * (cnt s d : ℝ)) :=
      single_le_sum (f := fun s => 2 * (cnt s d : ℝ)) (fun i _ => by positivity) hmem
    linarith
