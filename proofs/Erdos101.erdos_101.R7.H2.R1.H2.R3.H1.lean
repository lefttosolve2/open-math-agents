import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R3

/-!
# Iterative complete-4-line minimum-degree core peeling for oblique cores

Let `L` be a finite family of four-point lines of `W` (`(3 * ρ) * |W|^2 ≤ |L|`). Repeatedly deleting
any vertex `p ∈ A` incident to fewer than `T = ρ * |W|` surviving lines and discarding those lines
preserves `l ∈ linesWithPointsFor 4 A`, preserves `L' ⊆ L`, and loses strictly fewer than `T`
lines per deleted vertex (`≤ T * |W| = ρ * |W|^2` total). Hence the surviving core `(W', L')`
retains at least `(2 * ρ) * |W|^2` lines, has minimum degree at least `ρ * |W|` on `W'`, and
`four_line_pair_packing` yields `(24 * ρ) * |W|^2 ≤ 12 * |L'| ≤ |W'|^2`.
-/

namespace ObliqueCorePeeling

open EuclideanGeometry Finset
open scoped Classical BigOperators

lemma line_mem_four_of_subset {V S : Finset ℝ²} (hVS : V ⊆ S)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ V) :
    L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  have hcardS : (S.filter (fun p => p ∈ L)).card = 4 :=
    OMA.R_Erdos101_erdos_101_R7.four_points hL
  have hflt : V.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpV, hpL⟩
      exact ⟨hVS hpV, hpL⟩
    · rintro ⟨hpS, hpL⟩
      exact ⟨hsub (Finset.mem_filter.mpr ⟨hpS, hpL⟩), hpL⟩
  have hgt : 1 < (S.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp hgt
  have hpV : p ∈ V := hsub hp
  have hqV : q ∈ V := hsub hq
  have hpL : p ∈ L := (Finset.mem_filter.mp hp).2
  have hqL : q ∈ L := (Finset.mem_filter.mp hq).2
  refine ⟨⟨p, hpV, q, hqV, hne, OMA.R_Erdos101_erdos_101_R7.line_through hL hpL hqL hne⟩, ?_⟩
  have he : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext r
    simp [and_comm]
  rw [← he, Set.ncard_coe_finset, hflt, hcardS]

lemma filter_split_card {α : Type*} (S : Finset α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (hPN : ∀ x, N x ↔ ¬ P x) :
    (S.filter N).card + (S.filter P).card = S.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ S, ((if N x then 1 else 0) + if P x then 1 else 0)
      = ∑ _x ∈ S, 1 := Finset.sum_congr rfl fun x _ => by
          have := hPN x
          split_ifs <;> tauto
    _ = S.card := by simp

lemma peel_step_ineq {α : Type*} (L0 L : Finset α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (hPN : ∀ x, N x ↔ ¬ P x)
    (T : ℝ) (k n : ℕ) (hk : 0 < k)
    (hdrop : ((L.filter P).card : ℝ) < T)
    (hinv : (L0.card : ℝ) + T * (k : ℝ) ≤ (L.card : ℝ) + T * (n : ℝ)) :
    (L0.card : ℝ) + T * ((k - 1 : ℕ) : ℝ) ≤
      ((L.filter N).card : ℝ) + T * (n : ℝ) := by
  have hsplit : ((L.filter N).card : ℝ) + ((L.filter P).card : ℝ) = (L.card : ℝ) := by
    exact_mod_cast filter_split_card L P N hPN
  have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1 : ℕ) + 1 = k := by omega
    exact_mod_cast this
  nlinarith

lemma peel_core (W : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²)) (T : ℝ) (k : ℕ) :
    ∀ (A : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      A.card = k →
      A ⊆ W →
      L ⊆ L0 →
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (A : Set ℝ²)) →
      (L0.card : ℝ) + T * (A.card : ℝ) ≤ (L.card : ℝ) + T * (W.card : ℝ) →
      ∃ (W' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        W' ⊆ W ∧
        L' ⊆ L0 ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (W' : Set ℝ²)) ∧
        (L0.card : ℝ) + T * (W'.card : ℝ) ≤ (L'.card : ℝ) + T * (W.card : ℝ) ∧
        (∀ p ∈ W', T ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A L hk hAW hLL0 hL hinv
    by_cases hdeg : ∀ p ∈ A, T ≤ ((L.filter (fun l => p ∈ l)).card : ℝ)
    · exact ⟨A, L, hAW, hLL0, hL, hinv, hdeg⟩
    · push Not at hdeg
      obtain ⟨p, hpA, hlt⟩ := hdeg
      have hcard_er : (A.erase p).card + 1 = A.card := Finset.card_erase_add_one hpA
      have hk' : (A.erase p).card = k - 1 := by omega
      let L' : Finset (AffineSubspace ℝ ℝ²) := L.filter (fun l => p ∉ l)
      have hL' : ∀ l ∈ L', l ∈ linesWithPointsFor 4 ((A.erase p : Finset ℝ²) : Set ℝ²) := by
        intro l hl'
        obtain ⟨hlL, hpnot⟩ := Finset.mem_filter.mp hl'
        refine line_mem_four_of_subset (Finset.erase_subset p A) (hL l hlL) ?_
        intro q hq
        obtain ⟨hqA, hql⟩ := Finset.mem_filter.mp hq
        have hqp : q ≠ p := fun heq => hpnot (heq ▸ hql)
        exact Finset.mem_erase.mpr ⟨hqp, hqA⟩
      have hinv' : (L0.card : ℝ) + T * ((A.erase p).card : ℝ) ≤ (L'.card : ℝ) + T * (W.card : ℝ) := by
        rw [hk']
        exact peel_step_ineq L0 L (fun l => p ∈ l) (fun l => p ∉ l)
          (fun _ => Iff.rfl) T k W.card (by omega) hlt (hk ▸ hinv)
      exact ih (k - 1) (by omega) (A.erase p) L' hk'
        ((Finset.erase_subset p A).trans hAW)
        ((Finset.filter_subset _ L).trans hLL0) hL' hinv'

end ObliqueCorePeeling

open EuclideanGeometry Finset ObliqueCorePeeling
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.H1 := by
  intro ρ hρ _ W L _ hL hDense
  let T : ℝ := ρ * (W.card : ℝ)
  obtain ⟨W', L', hW'W, hL'L, hL', hinv, hdegW'⟩ :=
    peel_core W L T W.card W L rfl Subset.rfl Subset.rfl hL le_rfl
  have hT_nonneg : 0 ≤ T := by dsimp [T]; positivity
  have hL'_dense : (2 * ρ) * (W.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hTW' : 0 ≤ T * (W'.card : ℝ) := mul_nonneg hT_nonneg (Nat.cast_nonneg _)
    have hTW : T * (W.card : ℝ) = ρ * (W.card : ℝ) ^ 2 := by dsimp [T]; ring
    nlinarith
  have hW'_dense : (24 * ρ) * (W.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ^ 2 := by
    have hpack : 12 * L'.card ≤ W'.card * (W'.card - 1) :=
      OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.four_line_pair_packing hL'
    have hsq : W'.card * (W'.card - 1) ≤ W'.card ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left W'.card (Nat.sub_le W'.card 1)
    have hcast : ((12 * L'.card : ℕ) : ℝ) ≤ ((W'.card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hpack.trans hsq
    push_cast at hcast
    linarith
  exact ⟨W', L', hW'W, hL'L, hL', hL'_dense, hW'_dense, hdegW'⟩
