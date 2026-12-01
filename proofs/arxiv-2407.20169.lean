import OMAStatements.S_arxiv_2407_20169
import Mathlib

namespace AX2

theorem alg_step (R' ρ m' a : ℝ) (hR : 0 < R') (hρ : 0 < ρ)
    (fa : m' - R' ≤ a + ρ) (fb : a + ρ ≤ m' + R') :
    let m := (R' * m' + ρ * a) / (R' + ρ)
    (∀ e, a + ρ ≤ e → e ≤ m' + R' → e ≤ m + (R' + ρ)) ∧
    (∀ d, m' - R' ≤ d → m - (R' + ρ) ≤ d) ∧
    (a + ρ ≤ m + (R' + ρ)) ∧ (m - (R' + ρ) ≤ a - ρ) := by
  intro m
  have hpos : 0 < R' + ρ := by linarith
  have hm : m * (R' + ρ) = R' * m' + ρ * a := by
    show (R' * m' + ρ * a) / (R' + ρ) * (R' + ρ) = _
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he1 he2
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hpos, mul_le_mul_of_nonneg_left fa hρ.le]
  · intro d hd
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hpos, mul_le_mul_of_nonneg_left fb hρ.le,
      mul_le_mul_of_nonneg_left hd hR.le]
  · by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hpos, mul_le_mul_of_nonneg_left fb hρ.le]
  · by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hpos, mul_le_mul_of_nonneg_left fa hρ.le]


theorem core {ι : Type*} [DecidableEq ι] (a ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) :
    ∀ (k : ℕ) (S : Finset ι), S.card = k + 1 →
    (∀ c : ℝ, (∃ i ∈ S, a i + ρ i < c) → (∃ j ∈ S, c < a j - ρ j) →
      ∃ l ∈ S, a l - ρ l ≤ c ∧ c ≤ a l + ρ l) →
    ∀ i ∈ S, a i + ρ i ≤ (∑ j ∈ S, ρ j * a j) / (∑ j ∈ S, ρ j) + ∑ j ∈ S, ρ j ∧
      (∑ j ∈ S, ρ j * a j) / (∑ j ∈ S, ρ j) - ∑ j ∈ S, ρ j ≤ a i - ρ i := by
  intro k
  induction k with
  | zero =>
    intro S hS _ i hi
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hS
    have : i = b := by simpa using hi
    subst this
    have h0 := hρ i
    simp only [Finset.sum_singleton]
    have e : ρ i * a i / ρ i = a i := by field_simp
    rw [e]
    constructor <;> linarith
  | succ k ih =>
    intro S hS H i hi
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S (fun j => a j + ρ j) hne
    set S' := S.erase i0 with hS'
    have hcard : S'.card = k + 1 := by
      rw [hS', Finset.card_erase_of_mem hi0]; omega
    have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
    have H' : ∀ c : ℝ, (∃ i ∈ S', a i + ρ i < c) → (∃ j ∈ S', c < a j - ρ j) →
        ∃ l ∈ S', a l - ρ l ≤ c ∧ c ≤ a l + ρ l := by
      intro c ⟨j, hj, hjc⟩ ⟨l, hl, hlc⟩
      obtain ⟨q, hq, hq1, hq2⟩ := H c ⟨j, Finset.mem_of_mem_erase hj, hjc⟩
        ⟨l, Finset.mem_of_mem_erase hl, hlc⟩
      by_cases hqi : q = i0
      · subst hqi
        exfalso
        have := hmin j (Finset.mem_of_mem_erase hj)
        linarith
      · exact ⟨q, Finset.mem_erase.mpr ⟨hqi, hq⟩, hq1, hq2⟩
    have IH := ih S' hcard H'
    set R' := ∑ j ∈ S', ρ j with hR'
    set W' := ∑ j ∈ S', ρ j * a j with hW'
    have hR'pos : 0 < R' := Finset.sum_pos (fun j _ => hρ j) hne'
    have hRS : ∑ j ∈ S, ρ j = R' + ρ i0 := by
      rw [hR', hS', add_comm]; exact (Finset.add_sum_erase S ρ hi0).symm
    have hWS : ∑ j ∈ S, ρ j * a j = W' + ρ i0 * a i0 := by
      rw [hW', hS', add_comm]; exact (Finset.add_sum_erase S (fun j => ρ j * a j) hi0).symm
    rw [hRS, hWS]
    set m' := W' / R' with hm'
    have hmm : (W' + ρ i0 * a i0) / (R' + ρ i0) = (R' * m' + ρ i0 * a i0) / (R' + ρ i0) := by
      rw [hm']; congr 1; field_simp
    rw [hmm]
    obtain ⟨j0, hj0⟩ := hne'
    have fb : a i0 + ρ i0 ≤ m' + R' :=
      le_trans (hmin j0 (Finset.mem_of_mem_erase hj0)) (IH j0 hj0).1
    have fa : m' - R' ≤ a i0 + ρ i0 := by
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨q, hq, hq1, hq2⟩ := H ((a i0 + ρ i0 + (m' - R')) / 2)
        ⟨i0, hi0, by linarith⟩ ⟨j0, Finset.mem_of_mem_erase hj0, by
          have := (IH j0 hj0).2; linarith⟩
      by_cases hqi : q = i0
      · subst hqi; linarith
      · have := (IH q (Finset.mem_erase.mpr ⟨hqi, hq⟩)).2
        linarith
    obtain ⟨g1, g2, g3, g4⟩ := alg_step R' (ρ i0) m' (a i0) hR'pos (hρ i0) fa fb
    by_cases hii : i = i0
    · subst hii; exact ⟨g3, g4⟩
    · have hiS' : i ∈ S' := Finset.mem_erase.mpr ⟨hii, hi⟩
      exact ⟨g1 _ (hmin i hi) (IH i hiS').1, g2 _ (IH i hiS').2⟩

end AX2

open Metric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169.main := by
  intro n x τ hτ hns
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨0, fun i => i.elim0⟩
  have hT : 0 < ∑ j, τ j :=
    Finset.sum_pos (fun j _ => hτ j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set T := ∑ j, τ j with hTdef
  refine ⟨T⁻¹ • ∑ j, τ j • x j, fun i p hp => ?_⟩
  set z := T⁻¹ • ∑ j, τ j • x j with hz
  rw [mem_closedBall]
  by_cases hpz : p = z
  · rw [hpz, dist_self]; exact hT.le
  have hu : p - z ≠ 0 := sub_ne_zero.mpr hpz
  set u := p - z with hudef
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hup : ∀ j, ∀ q ∈ closedBall (x j) (τ j),
      |inner ℝ u q - inner ℝ u (x j)| ≤ τ j * ‖u‖ := by
    intro j q hq
    rw [← inner_sub_right]
    refine le_trans (abs_real_inner_le_norm _ _) ?_
    have hd : ‖q - x j‖ ≤ τ j := by
      have h := mem_closedBall.mp hq
      rwa [dist_eq_norm] at h
    have := mul_le_mul_of_nonneg_left hd (norm_nonneg u)
    linarith
  have H : ∀ c : ℝ, (∃ i ∈ (Finset.univ : Finset (Fin n)), inner ℝ u (x i) + τ i * ‖u‖ < c) →
      (∃ j ∈ (Finset.univ : Finset (Fin n)), c < inner ℝ u (x j) - τ j * ‖u‖) →
      ∃ l ∈ (Finset.univ : Finset (Fin n)), inner ℝ u (x l) - τ l * ‖u‖ ≤ c ∧
        c ≤ inner ℝ u (x l) + τ l * ‖u‖ := by
    intro c ⟨j, _, hj⟩ ⟨l, _, hl⟩
    by_contra hcon
    apply hns
    refine ⟨u, c, hu, ?_, ⟨j, ?_⟩, ⟨l, ?_⟩⟩
    · intro k
      by_cases hk : c < inner ℝ u (x k) - τ k * ‖u‖
      · right
        intro q hq
        have := hup k q hq
        rw [abs_le] at this
        linarith
      · left
        have hk2 : inner ℝ u (x k) + τ k * ‖u‖ < c := by
          by_contra hk2
          exact hcon ⟨k, Finset.mem_univ _, by linarith, by linarith⟩
        intro q hq
        have := hup k q hq
        rw [abs_le] at this
        linarith
    · intro q hq
      have := hup j q hq
      rw [abs_le] at this
      linarith
    · intro q hq
      have := hup l q hq
      rw [abs_le] at this
      linarith
  have hcard : (Finset.univ : Finset (Fin n)).card = (n - 1) + 1 := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have key := AX2.core (fun j => inner ℝ u (x j)) (fun j => τ j * ‖u‖)
    (fun j => mul_pos (hτ j) hnu) (n - 1) Finset.univ hcard H i (Finset.mem_univ _)
  have hR : ∑ j, τ j * ‖u‖ = T * ‖u‖ := by rw [← Finset.sum_mul]
  have hW : ∑ j, τ j * ‖u‖ * inner ℝ u (x j) = ‖u‖ * inner ℝ u (∑ j, τ j • x j) := by
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [inner_smul_right]; ring
  have hm : (∑ j, τ j * ‖u‖ * inner ℝ u (x j)) / (∑ j, τ j * ‖u‖) = inner ℝ u z := by
    rw [hR, hW, hz, inner_smul_right]
    field_simp
  rw [hm, hR] at key
  have h1 := hup i p hp
  rw [abs_le] at h1
  have h2 : inner ℝ u p - inner ℝ u z = ‖u‖ ^ 2 := by
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  have h3 : ‖u‖ ^ 2 ≤ ‖u‖ * T := by
    nlinarith [key.1, h1.2]
  have h4 : ‖u‖ ≤ T := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  rw [dist_eq_norm]
  exact h4
