import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R2
import Mathlib

-- Proof of Erdos101.erdos_101.R4.H2.R4.H2.R2.H1
-- Credit: @joffewilliam

/-!
# Proof of Iterative 4-Partite Rainbow Minimum-Degree Peeling

Original proof of `OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2.H1`:

1. **Invariant-preserving iterative peeling (`peel_rainbow_ind`)**: let `M = |V|` and
   `τ = (c / 4) * M`. By strong induction on `|A0| + |A1| + |A2| + |A3|`, whenever some vertex
   `p ∈ A_i` lies on strictly fewer than `τ` lines of `F`, erasing `p` from `A_i` and removing all
   lines through `p` from `F` preserves exact 1-point intersections on all four parts and maintains
   `|L0| - |F| ≤ τ * (M - (|A0| + |A1| + |A2| + |A3|))`.
2. **Surviving density and minimum-degree core**: upon termination,
   `|F| ≥ c * M^2 - (c / 4) * M^2 = (3 * c / 4) * M^2 ≥ (c / 4) * M^2`, and every surviving vertex
   in each part lies on at least `τ` lines of `F`.
3. **Linear part-size lower bounds**: applying `rainbow_card_le_mul_parts` to pairs of surviving
   parts gives `|F| ≤ |U_i| * |U_j| ≤ |U_i| * M`, forcing `(c / 4) * M ≤ |U_i|` for every part.
-/

namespace OMA.Proof_Erdos101_R4_H2_R4_H2_R2_H1

open EuclideanGeometry Finset
open scoped Classical

lemma erase_filter_card_eq_one {X : Finset ℝ²} {p₀ : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h1 : (X.filter (fun q => q ∈ L)).card = 1) (hnot : p₀ ∉ L) :
    ((X.erase p₀).filter (fun q => q ∈ L)).card = 1 := by
  have heq : (X.erase p₀).filter (fun q => q ∈ L) = X.filter (fun q => q ∈ L) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hqX⟩, hqL⟩; exact ⟨hqX, hqL⟩
    · rintro ⟨hqX, hqL⟩; exact ⟨⟨fun h => hnot (h ▸ hqL), hqX⟩, hqL⟩
  rw [heq]
  exact h1

lemma peel_rainbow_ind (W0 W1 W2 W3 : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²)) (M τ : ℝ) :
    ∀ m : ℕ, ∀ (A0 A1 A2 A3 : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
      A0.card + A1.card + A2.card + A3.card = m →
      A0 ⊆ W0 → A1 ⊆ W1 → A2 ⊆ W2 → A3 ⊆ W3 → F ⊆ L0 →
      (∀ L ∈ F,
        (A0.filter (fun p => p ∈ L)).card = 1 ∧
        (A1.filter (fun p => p ∈ L)).card = 1 ∧
        (A2.filter (fun p => p ∈ L)).card = 1 ∧
        (A3.filter (fun p => p ∈ L)).card = 1) →
      (L0.card : ℝ) - (F.card : ℝ) ≤
        τ * (M - ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ)) →
      ∃ (U0 U1 U2 U3 : Finset ℝ²) (F' : Finset (AffineSubspace ℝ ℝ²)),
        U0 ⊆ A0 ∧ U1 ⊆ A1 ∧ U2 ⊆ A2 ∧ U3 ⊆ A3 ∧ F' ⊆ F ∧
        (∀ L ∈ F',
          (U0.filter (fun p => p ∈ L)).card = 1 ∧
          (U1.filter (fun p => p ∈ L)).card = 1 ∧
          (U2.filter (fun p => p ∈ L)).card = 1 ∧
          (U3.filter (fun p => p ∈ L)).card = 1) ∧
        (L0.card : ℝ) - (F'.card : ℝ) ≤
          τ * (M - ((U0.card + U1.card + U2.card + U3.card : ℕ) : ℝ)) ∧
        (∀ p ∈ U0, τ ≤ ((F'.filter (fun L => p ∈ L)).card : ℝ)) ∧
        (∀ p ∈ U1, τ ≤ ((F'.filter (fun L => p ∈ L)).card : ℝ)) ∧
        (∀ p ∈ U2, τ ≤ ((F'.filter (fun L => p ∈ L)).card : ℝ)) ∧
        (∀ p ∈ U3, τ ≤ ((F'.filter (fun L => p ∈ L)).card : ℝ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A0 A1 A2 A3 F hm hA0 hA1 hA2 hA3 hF hfib hinv
    by_cases h0 : ∃ p ∈ A0, ((F.filter (fun L => p ∈ L)).card : ℝ) < τ
    · obtain ⟨p₀, hp₀, hlt⟩ := h0
      set A0' := A0.erase p₀
      set F' := F.filter (fun L => p₀ ∉ L)
      have hcard_drop : A0'.card + 1 = A0.card := Finset.card_erase_add_one hp₀
      have hm' : A0'.card + A1.card + A2.card + A3.card < m := by omega
      have hF_split : (F.filter (fun L => p₀ ∈ L)).card + F'.card = F.card :=
        Finset.card_filter_add_card_filter_not (s := F) (p := fun L => p₀ ∈ L)
      have hF_splitR : ((F.filter (fun L => p₀ ∈ L)).card : ℝ) + (F'.card : ℝ) = (F.card : ℝ) := by
        exact_mod_cast hF_split
      have hsumR : ((A0'.card + A1.card + A2.card + A3.card : ℕ) : ℝ) + 1 =
          ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
        exact_mod_cast (show A0'.card + A1.card + A2.card + A3.card + 1 =
          A0.card + A1.card + A2.card + A3.card by omega)
      have hinv' : (L0.card : ℝ) - (F'.card : ℝ) ≤
          τ * (M - ((A0'.card + A1.card + A2.card + A3.card : ℕ) : ℝ)) := by
        rw [← hsumR] at hinv
        linarith
      obtain ⟨U0, U1, U2, U3, R', hU0, hU1, hU2, hU3, hR', hRfib, hRinv, d0, d1, d2, d3⟩ :=
        ih _ hm' A0' A1 A2 A3 F' rfl ((Finset.erase_subset p₀ A0).trans hA0) hA1 hA2 hA3
          ((Finset.filter_subset _ F).trans hF)
          (fun L hL => by
            obtain ⟨hLF, hnot⟩ := Finset.mem_filter.mp hL
            obtain ⟨f0, f1, f2, f3⟩ := hfib L hLF
            exact ⟨erase_filter_card_eq_one f0 hnot, f1, f2, f3⟩)
          hinv'
      exact ⟨U0, U1, U2, U3, R', hU0.trans (Finset.erase_subset p₀ A0), hU1, hU2, hU3,
        hR'.trans (Finset.filter_subset _ F), hRfib, hRinv, d0, d1, d2, d3⟩
    · by_cases h1 : ∃ p ∈ A1, ((F.filter (fun L => p ∈ L)).card : ℝ) < τ
      · obtain ⟨p₀, hp₀, hlt⟩ := h1
        set A1' := A1.erase p₀
        set F' := F.filter (fun L => p₀ ∉ L)
        have hcard_drop : A1'.card + 1 = A1.card := Finset.card_erase_add_one hp₀
        have hm' : A0.card + A1'.card + A2.card + A3.card < m := by omega
        have hF_split : (F.filter (fun L => p₀ ∈ L)).card + F'.card = F.card :=
          Finset.card_filter_add_card_filter_not (s := F) (p := fun L => p₀ ∈ L)
        have hF_splitR : ((F.filter (fun L => p₀ ∈ L)).card : ℝ) + (F'.card : ℝ) = (F.card : ℝ) := by
          exact_mod_cast hF_split
        have hsumR : ((A0.card + A1'.card + A2.card + A3.card : ℕ) : ℝ) + 1 =
            ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
          exact_mod_cast (show A0.card + A1'.card + A2.card + A3.card + 1 =
            A0.card + A1.card + A2.card + A3.card by omega)
        have hinv' : (L0.card : ℝ) - (F'.card : ℝ) ≤
            τ * (M - ((A0.card + A1'.card + A2.card + A3.card : ℕ) : ℝ)) := by
          rw [← hsumR] at hinv
          linarith
        obtain ⟨U0, U1, U2, U3, R', hU0, hU1, hU2, hU3, hR', hRfib, hRinv, d0, d1, d2, d3⟩ :=
          ih _ hm' A0 A1' A2 A3 F' rfl hA0 ((Finset.erase_subset p₀ A1).trans hA1) hA2 hA3
            ((Finset.filter_subset _ F).trans hF)
            (fun L hL => by
              obtain ⟨hLF, hnot⟩ := Finset.mem_filter.mp hL
              obtain ⟨f0, f1, f2, f3⟩ := hfib L hLF
              exact ⟨f0, erase_filter_card_eq_one f1 hnot, f2, f3⟩)
            hinv'
        exact ⟨U0, U1, U2, U3, R', hU0, hU1.trans (Finset.erase_subset p₀ A1), hU2, hU3,
          hR'.trans (Finset.filter_subset _ F), hRfib, hRinv, d0, d1, d2, d3⟩
      · by_cases h2 : ∃ p ∈ A2, ((F.filter (fun L => p ∈ L)).card : ℝ) < τ
        · obtain ⟨p₀, hp₀, hlt⟩ := h2
          set A2' := A2.erase p₀
          set F' := F.filter (fun L => p₀ ∉ L)
          have hcard_drop : A2'.card + 1 = A2.card := Finset.card_erase_add_one hp₀
          have hm' : A0.card + A1.card + A2'.card + A3.card < m := by omega
          have hF_split : (F.filter (fun L => p₀ ∈ L)).card + F'.card = F.card :=
            Finset.card_filter_add_card_filter_not (s := F) (p := fun L => p₀ ∈ L)
          have hF_splitR : ((F.filter (fun L => p₀ ∈ L)).card : ℝ) + (F'.card : ℝ) = (F.card : ℝ) := by
            exact_mod_cast hF_split
          have hsumR : ((A0.card + A1.card + A2'.card + A3.card : ℕ) : ℝ) + 1 =
              ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
            exact_mod_cast (show A0.card + A1.card + A2'.card + A3.card + 1 =
              A0.card + A1.card + A2.card + A3.card by omega)
          have hinv' : (L0.card : ℝ) - (F'.card : ℝ) ≤
              τ * (M - ((A0.card + A1.card + A2'.card + A3.card : ℕ) : ℝ)) := by
            rw [← hsumR] at hinv
            linarith
          obtain ⟨U0, U1, U2, U3, R', hU0, hU1, hU2, hU3, hR', hRfib, hRinv, d0, d1, d2, d3⟩ :=
            ih _ hm' A0 A1 A2' A3 F' rfl hA0 hA1 ((Finset.erase_subset p₀ A2).trans hA2) hA3
              ((Finset.filter_subset _ F).trans hF)
              (fun L hL => by
                obtain ⟨hLF, hnot⟩ := Finset.mem_filter.mp hL
                obtain ⟨f0, f1, f2, f3⟩ := hfib L hLF
                exact ⟨f0, f1, erase_filter_card_eq_one f2 hnot, f3⟩)
              hinv'
          exact ⟨U0, U1, U2, U3, R', hU0, hU1, hU2.trans (Finset.erase_subset p₀ A2), hU3,
            hR'.trans (Finset.filter_subset _ F), hRfib, hRinv, d0, d1, d2, d3⟩
        · by_cases h3 : ∃ p ∈ A3, ((F.filter (fun L => p ∈ L)).card : ℝ) < τ
          · obtain ⟨p₀, hp₀, hlt⟩ := h3
            set A3' := A3.erase p₀
            set F' := F.filter (fun L => p₀ ∉ L)
            have hcard_drop : A3'.card + 1 = A3.card := Finset.card_erase_add_one hp₀
            have hm' : A0.card + A1.card + A2.card + A3'.card < m := by omega
            have hF_split : (F.filter (fun L => p₀ ∈ L)).card + F'.card = F.card :=
              Finset.card_filter_add_card_filter_not (s := F) (p := fun L => p₀ ∈ L)
            have hF_splitR : ((F.filter (fun L => p₀ ∈ L)).card : ℝ) + (F'.card : ℝ) = (F.card : ℝ) := by
              exact_mod_cast hF_split
            have hsumR : ((A0.card + A1.card + A2.card + A3'.card : ℕ) : ℝ) + 1 =
                ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
              exact_mod_cast (show A0.card + A1.card + A2.card + A3'.card + 1 =
                A0.card + A1.card + A2.card + A3.card by omega)
            have hinv' : (L0.card : ℝ) - (F'.card : ℝ) ≤
                τ * (M - ((A0.card + A1.card + A2.card + A3'.card : ℕ) : ℝ)) := by
              rw [← hsumR] at hinv
              linarith
            obtain ⟨U0, U1, U2, U3, R', hU0, hU1, hU2, hU3, hR', hRfib, hRinv, d0, d1, d2, d3⟩ :=
              ih _ hm' A0 A1 A2 A3' F' rfl hA0 hA1 hA2 ((Finset.erase_subset p₀ A3).trans hA3)
                ((Finset.filter_subset _ F).trans hF)
                (fun L hL => by
                  obtain ⟨hLF, hnot⟩ := Finset.mem_filter.mp hL
                  obtain ⟨f0, f1, f2, f3⟩ := hfib L hLF
                  exact ⟨f0, f1, f2, erase_filter_card_eq_one f3 hnot⟩)
                hinv'
            exact ⟨U0, U1, U2, U3, R', hU0, hU1, hU2, hU3.trans (Finset.erase_subset p₀ A3),
              hR'.trans (Finset.filter_subset _ F), hRfib, hRinv, d0, d1, d2, d3⟩
          · push Not at h0 h1 h2 h3
            exact ⟨A0, A1, A2, A3, F, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
              Finset.Subset.rfl, Finset.Subset.rfl, hfib, hinv, h0, h1, h2, h3⟩

end OMA.Proof_Erdos101_R4_H2_R4_H2_R2_H1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2.H1 := by
  intro c hc _ V W0 W1 W2 W3 A0 hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hA0 hA0card
  have hsum_le : W0.card + W1.card + W2.card + W3.card ≤ V.card := by
    have h012 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have h0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint h012,
      ← Finset.card_union_of_disjoint h0123]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3)
  have hsum_leR : ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast hsum_le
  have hτnn : (0 : ℝ) ≤ (c / 4) * (V.card : ℝ) := by positivity
  have hinv0 : (A0.card : ℝ) - (A0.card : ℝ) ≤
      (c / 4) * (V.card : ℝ) *
        ((V.card : ℝ) - ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ)) := by
    nlinarith
  obtain ⟨U0, U1, U2, U3, A', hU0, hU1, hU2, hU3, hA'sub, hA'fib, hA'inv, d0, d1, d2, d3⟩ :=
    OMA.Proof_Erdos101_R4_H2_R4_H2_R2_H1.peel_rainbow_ind W0 W1 W2 W3 A0 (V.card : ℝ)
      ((c / 4) * (V.card : ℝ)) (W0.card + W1.card + W2.card + W3.card)
      W0 W1 W2 W3 A0 rfl Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl
      Finset.Subset.rfl (fun L hL => (hA0 L hL).2) hinv0
  have hA'card : (c / 4) * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) := by
    have hprod_nn : (0 : ℝ) ≤ (c / 4) * (V.card : ℝ) *
        ((U0.card + U1.card + U2.card + U3.card : ℕ) : ℝ) :=
      mul_nonneg hτnn (Nat.cast_nonneg _)
    have hV2 : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hpart_of_le : ∀ (X : Finset ℝ²), A'.card ≤ X.card * V.card →
      (c / 4) * (V.card : ℝ) ≤ (X.card : ℝ) := by
    intro X hle
    by_cases hV0 : V.card = 0
    · rw [hV0]; simp
    · have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
      have hleR : (A'.card : ℝ) ≤ (X.card : ℝ) * (V.card : ℝ) := by exact_mod_cast hle
      nlinarith
  have h01 : A'.card ≤ U0.card * U1.card :=
    OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2.rainbow_card_le_mul_parts
      (Disjoint.mono hU0 hU1 hd01)
      (fun L hL => ⟨(hA0 L (hA'sub hL)).1, (hA'fib L hL).1, (hA'fib L hL).2.1⟩)
  have h20 : A'.card ≤ U2.card * U0.card :=
    OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2.rainbow_card_le_mul_parts
      (Disjoint.mono hU2 hU0 hd02.symm)
      (fun L hL => ⟨(hA0 L (hA'sub hL)).1, (hA'fib L hL).2.2.1, (hA'fib L hL).1⟩)
  have h30 : A'.card ≤ U3.card * U0.card :=
    OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2.rainbow_card_le_mul_parts
      (Disjoint.mono hU3 hU0 hd03.symm)
      (fun L hL => ⟨(hA0 L (hA'sub hL)).1, (hA'fib L hL).2.2.2, (hA'fib L hL).1⟩)
  have hU0c : (c / 4) * (V.card : ℝ) ≤ (U0.card : ℝ) :=
    hpart_of_le U0 (h01.trans (Nat.mul_le_mul_left U0.card (Finset.card_le_card (hU1.trans hW1))))
  have hU1c : (c / 4) * (V.card : ℝ) ≤ (U1.card : ℝ) :=
    hpart_of_le U1 ((show A'.card ≤ U1.card * U0.card by rw [mul_comm]; exact h01).trans
      (Nat.mul_le_mul_left U1.card (Finset.card_le_card (hU0.trans hW0))))
  have hU2c : (c / 4) * (V.card : ℝ) ≤ (U2.card : ℝ) :=
    hpart_of_le U2 (h20.trans (Nat.mul_le_mul_left U2.card (Finset.card_le_card (hU0.trans hW0))))
  have hU3c : (c / 4) * (V.card : ℝ) ≤ (U3.card : ℝ) :=
    hpart_of_le U3 (h30.trans (Nat.mul_le_mul_left U3.card (Finset.card_le_card (hU0.trans hW0))))
  exact ⟨U0, U1, U2, U3, A', hU0, hU1, hU2, hU3, hA'sub, hA'fib, hA'card,
    hU0c, hU1c, hU2c, hU3c, d0, d1, d2, d3⟩
