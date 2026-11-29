import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1
import Mathlib
namespace OMAProof88444H1
open EuclideanGeometry
open scoped Classical
lemma line_unique {a b a' b' x1 x2 y1 y2 : ℝ} (hx : x1 ≠ x2)
    (h1 : y1 = a * x1 + b) (h2 : y2 = a * x2 + b)
    (h3 : y1 = a' * x1 + b') (h4 : y2 = a' * x2 + b') : a = a' ∧ b = b' := by
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have ha : (a - a') * (x1 - x2) = 0 := by linear_combination h3 - h4 - h1 + h2
  have ha' : a = a' := by
    rcases mul_eq_zero.mp ha with h | h
    · linarith
    · exact absurd h hd
  refine ⟨ha', ?_⟩
  rw [ha'] at h1; linarith

theorem main : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1.H1 := by
  intro P T d hTP hdeg
  classical
  let F : ℝ × ℝ → Finset (ℝ × ℝ) := fun l => P.filter (fun w => w.2 = l.1 * w.1 + l.2)
  have hFeq : ∀ (a : ℝ × ℝ) (m : ℝ), P.filter (fun w => w.2 - a.2 = m * (w.1 - a.1)) =
      F (m, a.2 - m * a.1) := by
    intro a m
    apply Finset.filter_congr
    intro w _
    constructor <;> intro h <;> simp only at h ⊢ <;> linarith
  have hFx : ∀ l, ∀ a ∈ F l, ∀ b ∈ F l, a ≠ b → a.1 ≠ b.1 := by
    intro l a ha b hb hab hx
    apply hab
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    exact Prod.ext hx (by rw [h1, h2, hx])
  have hFline : ∀ l l', ∀ a ∈ F l, ∀ b ∈ F l, a ∈ F l' → b ∈ F l' → a ≠ b → l = l' := by
    intro l l' a ha b hb ha' hb' hab
    obtain ⟨u1, u2⟩ := line_unique (hFx l a ha b hb hab) (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2
    exact Prod.ext u1 u2
  let Mv : ℝ × ℝ → Finset ℝ := fun v =>
    if h : ∃ M : Finset ℝ, d ≤ M.card ∧ ∀ m ∈ M,
      (P.filter (fun w => w.2 - v.2 = m * (w.1 - v.1))).card = 4 then h.choose else ∅
  have hMv : ∀ v ∈ T, d ≤ (Mv v).card ∧ ∀ m ∈ Mv v, (F (m, v.2 - m * v.1)).card = 4 := by
    intro v hv
    have h := hdeg v hv
    simp only [Mv, dif_pos h]
    refine ⟨h.choose_spec.1, fun m hm => ?_⟩
    rw [← hFeq]; exact h.choose_spec.2 m hm
  set Pi := T.sigma Mv with hPi
  let key : (Σ _ : ℝ × ℝ, ℝ) → ℝ × ℝ := fun x => (x.2, x.1.2 - x.2 * x.1.1)
  set Λ := Pi.image key with hΛ
  have hΛ4 : ∀ l ∈ Λ, (F l).card = 4 ∧ ∃ v ∈ T, v ∈ F l := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hv, hm⟩ := Finset.mem_sigma.mp hx
    refine ⟨(hMv x.1 hv).2 x.2 hm, x.1, hv, Finset.mem_filter.mpr ⟨hTP hv, ?_⟩⟩
    show x.1.2 = x.2 * x.1.1 + (x.1.2 - x.2 * x.1.1); ring
  have hPiΛ : Pi.card ≤ 4 * Λ.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := key) (t := Λ)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    calc _ ≤ ∑ l ∈ Λ, 4 := Finset.sum_le_sum (fun l hl => ?_)
      _ = 4 * Λ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← (hΛ4 l hl).1]
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨hv, -⟩ := Finset.mem_sigma.mp hx1
      refine Finset.mem_filter.mpr ⟨hTP hv, ?_⟩
      rw [← hx2]
      show x.1.2 = x.2 * x.1.1 + (x.1.2 - x.2 * x.1.1); ring
    · intro x hx x' hx' h
      have e1 := (Finset.mem_filter.mp hx).2
      have e2 := (Finset.mem_filter.mp hx').2
      have hm : x.2 = x'.2 := by
        have := congrArg Prod.fst (e1.trans e2.symm); exact this
      simp only at h
      exact Sigma.ext h (heq_of_eq hm)
  have hsumd : (T.card : ℝ) * d ≤ Pi.card := by
    rw [hPi, Finset.card_sigma]
    push_cast
    calc (T.card : ℝ) * d = ∑ v ∈ T, d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ T, ((Mv v).card : ℝ) := Finset.sum_le_sum (fun v hv => (hMv v hv).1)
  -- choose a triple on each line
  have htrip : ∀ l ∈ Λ, ∃ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), u.1 ∈ T ∧ u.1 ∈ F l ∧
      u.2.1 ∈ F l ∧ u.2.2 ∈ F l ∧ u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2 := by
    intro l hl
    obtain ⟨h4, v, hvT, hvF⟩ := hΛ4 l hl
    have h3 : ((F l).erase v).card = 3 := by rw [Finset.card_erase_of_mem hvF, h4]
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((F l).erase v).card)
    exact ⟨(v, w1, w2), hvT, hvF, Finset.mem_of_mem_erase hw1, Finset.mem_of_mem_erase hw2,
      (Finset.ne_of_mem_erase hw1).symm, (Finset.ne_of_mem_erase hw2).symm, hw12⟩
  let trip : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun l =>
    if h : ∃ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), u.1 ∈ T ∧ u.1 ∈ F l ∧
      u.2.1 ∈ F l ∧ u.2.2 ∈ F l ∧ u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2 then h.choose
    else ((0, 0), (0, 0), (0, 0))
  have htr : ∀ l ∈ Λ, (trip l).1 ∈ T ∧ (trip l).1 ∈ F l ∧ (trip l).2.1 ∈ F l ∧
      (trip l).2.2 ∈ F l ∧ (trip l).1 ≠ (trip l).2.1 ∧ (trip l).1 ≠ (trip l).2.2 ∧
      (trip l).2.1 ≠ (trip l).2.2 := by
    intro l hl
    have h := htrip l hl
    simp only [trip, dif_pos h]
    exact h.choose_spec
  have htrinj : Set.InjOn trip (Λ : Set (ℝ × ℝ)) := by
    intro l hl l' hl' h
    obtain ⟨-, a1, a2, -, a12, -, -⟩ := htr l hl
    obtain ⟨-, b1, b2, -, -, -, -⟩ := htr l' hl'
    rw [h] at a1 a2 a12
    exact (hFline l' l _ b1 _ b2 a1 a2 a12).symm
  have hE : ∀ l ∈ Λ, ∀ a ∈ F l, ∀ b ∈ F l, a ≠ b → (a ≠ b ∧ ∃ m : ℝ,
      b.2 - a.2 = m * (b.1 - a.1) ∧
      (P.filter (fun w => w.2 - a.2 = m * (w.1 - a.1))).card = 4) := by
    intro l hl a ha b hb hab
    refine ⟨hab, l.1, ?_, ?_⟩
    · have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      rw [h1, h2]; ring
    · rw [hFeq]
      have h1 := (Finset.mem_filter.mp ha).2
      have : (l.1, a.2 - l.1 * a.1) = l := by
        refine Prod.ext rfl ?_
        show a.2 - l.1 * a.1 = l.2
        rw [h1]; ring
      rw [this]; exact (hΛ4 l hl).1
  refine ⟨Λ.image trip, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn htrinj]
    have : (Pi.card : ℝ) ≤ 4 * Λ.card := by exact_mod_cast hPiΛ
    linarith
  · intro u hu v hv huv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hv
    have hll : l ≠ l' := fun h => huv (by rw [h])
    obtain ⟨-, a0, a1, a2, a01, a02, a12⟩ := htr l hl
    obtain ⟨-, b0, b1, b2, -, -, -⟩ := htr l' hl'
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [← h1] at b0; rw [← h2] at b1; exact hll (hFline l l' _ a0 _ a1 b0 b1 a01)
    · rw [← h1] at b0; rw [← h2] at b2; exact hll (hFline l l' _ a0 _ a2 b0 b2 a02)
    · rw [← h1] at b1; rw [← h2] at b2; exact hll (hFline l l' _ a1 _ a2 b1 b2 a12)
  · intro u hu
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hT0, a0, a1, a2, a01, a02, a12⟩ := htr l hl
    exact ⟨hT0, (Finset.mem_filter.mp a1).1, (Finset.mem_filter.mp a2).1,
      hE l hl _ a0 _ a1 a01, hE l hl _ a0 _ a2 a02, hE l hl _ a1 _ a2 a12⟩

end OMAProof88444H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1.H1 := OMAProof88444H1.main
