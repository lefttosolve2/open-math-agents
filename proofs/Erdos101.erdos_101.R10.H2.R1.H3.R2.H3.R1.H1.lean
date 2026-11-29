import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1
import Mathlib
namespace OMAProof85750H1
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

theorem main : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1.H1 := by
  intro S T B hinj hBS hord hT
  classical
  let y : ℝ → ℝ := fun x => if h : ∃ p ∈ S, p.1 = x then h.choose.2 else 0
  have hy : ∀ p ∈ S, y p.1 = p.2 := by
    intro p hp
    have h : ∃ q ∈ S, q.1 = p.1 := ⟨p, hp, rfl⟩
    simp only [y, dif_pos h]
    have := hinj h.choose_spec.1 hp h.choose_spec.2
    rw [this]
  have hex : ∀ l ∈ T, ∀ i, ∃ p ∈ B i, p.2 = l.1 * p.1 + l.2 := hT
  let pt : ℝ × ℝ → Fin 4 → ℝ × ℝ := fun l i =>
    if h : ∃ p ∈ B i, p.2 = l.1 * p.1 + l.2 then h.choose else 0
  have hpt : ∀ l ∈ T, ∀ i, pt l i ∈ B i ∧ (pt l i).2 = l.1 * (pt l i).1 + l.2 := by
    intro l hl i
    have h := hex l hl i
    simp only [pt, dif_pos h]
    exact h.choose_spec
  let e : ℝ × ℝ → Finset ℝ := fun l => Finset.univ.image (fun i => (pt l i).1)
  have hxinj : ∀ l ∈ T, Function.Injective (fun i => (pt l i).1) := by
    intro l hl i j h
    by_contra hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · have := hord i j h' _ (hpt l hl i).1 _ (hpt l hl j).1
      simp only at h; linarith
    · have := hord j i h' _ (hpt l hl j).1 _ (hpt l hl i).1
      simp only at h; linarith
  have hecard : ∀ l ∈ T, (e l).card = 4 := by
    intro l hl
    rw [Finset.card_image_of_injective _ (hxinj l hl)]; simp
  have hon : ∀ l ∈ T, ∀ x ∈ e l, y x = l.1 * x + l.2 := by
    intro l hl x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hy _ (hBS i (hpt l hl i).1)]
    exact (hpt l hl i).2
  have hsub : ∀ l ∈ T, e l ⊆ S.image Prod.fst := by
    intro l hl x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (hBS i (hpt l hl i).1)
  -- two shared abscissas force the same line
  have htwo : ∀ l ∈ T, ∀ l' ∈ T, 2 ≤ (e l ∩ e l').card → l = l' := by
    intro l hl l' hl' h2
    obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp h2
    have a1 := hon l hl x1 (Finset.mem_inter.mp hx1).1
    have a2 := hon l hl x2 (Finset.mem_inter.mp hx2).1
    have b1 := hon l' hl' x1 (Finset.mem_inter.mp hx1).2
    have b2 := hon l' hl' x2 (Finset.mem_inter.mp hx2).2
    obtain ⟨u1, u2⟩ := line_unique hne a1 a2 b1 b2
    exact Prod.ext u1 u2
  have heinj : Set.InjOn e (T : Set (ℝ × ℝ)) := by
    intro l hl l' hl' h
    apply htwo l hl l' hl'
    rw [h, Finset.inter_self, hecard l' hl']; norm_num
  refine ⟨S.image Prod.fst, y, T.image e, Finset.card_image_of_injOn hinj,
    Finset.card_image_of_injOn heinj, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [hy p hp]; exact hp
  · intro f hf
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨hsub l hl, hecard l hl⟩
  · intro f hf g hg hfg
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hg
    by_contra hc
    push_neg at hc
    exact hfg (by rw [htwo l hl l' hl' (by omega)])
  · intro f hf
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨l.1, l.2, hon l hl⟩

end OMAProof85750H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1.H1 := OMAProof85750H1.main
