import OMAReductions.R_Erdos102_erdos_102_R2

namespace OMA.R_Erdos102_erdos_102_R2_H2_R1

open Filter EuclideanGeometry Erdos102
open scoped Classical

/-- Independent random labels (discard or one of four colors) suffice.
On each rich line prescribe distinct colors on four points and discard the rest.
This event has probability at least 5^(-M). -/
def H1 : Prop :=
  ∀ (M : ℕ) (P : Finset ℝ²), maxCollinear P < M →
    ∃ (Q : Finset ℝ²) (f : ℝ² → Fin 4) (S : Finset (AffineSubspace ℝ ℝ²)),
      Q ⊆ P ∧ richLineCount P ≤ 5 ^ M * S.card ∧
      ∀ L ∈ S, IsLine L ∧ ∀ i : Fin 4, ∃! x : ℝ², x ∈ Q ∧ x ∈ L ∧ f x = i

/-- Weak point conjecture for exact rainbow lines. Only one point needs to
have small degree, and a constant error covers small configurations. -/
def H2 : Prop :=
  ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Q : Finset ℝ²) (f : ℝ² → Fin 4) (S : Finset (AffineSubspace ℝ ℝ²)),
      Q.Nonempty → maxCollinear Q < M →
      (∀ L ∈ S, IsLine L ∧ ∀ i : Fin 4, ∃! x : ℝ², x ∈ Q ∧ x ∈ L ∧ f x = i) →
      ∃ x ∈ Q, ((S.filter fun L => x ∈ L).card : ℝ) ≤ ε * Q.card + C

theorem main : H1 → H2 → OMA.R_Erdos102_erdos_102_R2.H2 := by
  intro sample weak k M
  let c : ℝ := 1 / ((k : ℝ) + 1)
  let d : ℝ := 5 ^ M
  let ε := c / (2 * d)
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C, hC, hw⟩ := weak M ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (le_h_iff c n M).2
  intro P hp
  apply (le_maxCollinear_iff P M).1
  by_contra! hM
  obtain ⟨Q, f, S, hQ, hs, hr⟩ := sample M P hM
  have bound (A : Finset ℝ²) (T : Finset (AffineSubspace ℝ ℝ²))
      (ha : A ⊆ P)
      (ht : ∀ L ∈ T, IsLine L ∧ ∀ i : Fin 4, ∃! x : ℝ², x ∈ A ∧ x ∈ L ∧ f x = i) :
      (T.card : ℝ) ≤ (ε * n + C) * A.card := by
    induction A using Finset.strongInductionOn generalizing T with
    | _ A ih =>
      by_cases h : A.Nonempty
      · have hm : maxCollinear A < M := by
          by_contra! hle
          obtain ⟨L, hl, hl'⟩ := (le_maxCollinear_iff A M).1 hle
          exact hM.not_ge ((le_maxCollinear_iff P M).2
            ⟨L, hl, hl'.trans (Finset.card_le_card (Finset.filter_subset_filter _ ha))⟩)
        obtain ⟨x, hx, hx'⟩ := hw A f T h hm ht
        have recBound := ih (A.erase x) (Finset.erase_ssubset hx)
          (T.filter fun L => x ∉ L) ((Finset.erase_subset _ _).trans ha) (by
            intro L hL
            obtain ⟨hl, hnL⟩ := Finset.mem_filter.mp hL
            refine ⟨(ht L hl).1, fun i => ?_⟩
            obtain ⟨y, ⟨hy, hyL, hyi⟩, hu⟩ := (ht L hl).2 i
            exact ⟨y, ⟨Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, hy⟩, hyL, hyi⟩,
              fun z hz => hu z ⟨(Finset.mem_erase.mp hz.1).2, hz.2⟩⟩)
        have heq : ((A.erase x).card : ℝ) + 1 = A.card := by
          exact_mod_cast Finset.card_erase_add_one hx
        have hcard : (A.card : ℝ) ≤ n := by
          exact_mod_cast (Finset.card_le_card ha).trans_eq hp.1
        have split := Finset.card_filter_add_card_filter_not (s := T) (fun L => x ∈ L)
        rw [← split, Nat.cast_add]
        calc
          _ ≤ (ε * n + C) + (ε * n + C) * (A.erase x).card :=
            add_le_add (hx'.trans (add_le_add (mul_le_mul_of_nonneg_left hcard he.le) le_rfl)) recBound
          _ = _ := by rw [← heq]; ring
      · have ht0 : T = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro L hl
          obtain ⟨x, hx, _⟩ := (ht L hl).2 0
          exact h ⟨x, hx.1⟩
        rw [ht0, Finset.not_nonempty_iff_eq_empty.mp h]
        simp
  have hqn : (Q.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card hQ).trans_eq hp.1
  have hn' : C < ε * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hn))
  have hn0 : 0 < (n : ℝ) := pos_of_mul_pos_right (hC.trans_lt hn') he.le
  have hsc : (richLineCount P : ℝ) ≤ d * S.card := by
    unfold d
    exact_mod_cast hs
  have hid : d * (2 * ε * n * n) = c * n ^ 2 := by
    unfold ε
    field_simp
  exact (lt_irrefl (c * n ^ 2)) (calc
    c * n ^ 2 ≤ (richLineCount P : ℝ) := hp.2
    _ ≤ d * S.card := hsc
    _ ≤ d * ((ε * n + C) * n) := mul_le_mul_of_nonneg_left
      ((bound Q S hQ hr).trans (mul_le_mul_of_nonneg_left hqn (by positivity))) hd.le
    _ < d * (2 * ε * n * n) := by gcongr; linarith
    _ = _ := hid)

end OMA.R_Erdos102_erdos_102_R2_H2_R1
