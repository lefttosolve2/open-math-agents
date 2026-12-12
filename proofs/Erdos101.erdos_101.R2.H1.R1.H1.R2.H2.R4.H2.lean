import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R4

-- Credit: @NathanNT
open EuclideanGeometry Finset
open scoped Classical

namespace DenseGrid

-- Choose a row whose neighboring columns carry many edges. Summing
-- over candidate rows counts the sum of squared column degrees.
private lemma popular {E X : Type} (S : Finset X) (A : Finset E) (x y : E → X)
    (ends : ∀ e ∈ A, x e ∈ S ∧ y e ∈ S)
    (inj : Set.InjOn (fun e => (x e, y e)) ↑A)
    (hs : 0 < S.card) {d : ℝ} (hd : 0 < d) (large : d * (S.card : ℝ)^2 ≤ A.card) :
    ∃ r ∈ S, ∃ B ⊆ A, d^2 * (S.card : ℝ)^2 ≤ B.card ∧
      ∀ e ∈ B, ∃ f ∈ A, x f = r ∧ y f = y e := by
  let C (q : X) := A.filter fun e => y e = q
  let R (e : E) := (C (y e)).image x
  let B (r : X) := A.filter fun e => r ∈ R e
  have maps (e) (he : e ∈ A) := (ends e he).2
  have cols : (∑ q ∈ S, ((C q).card : ℝ)) = A.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise maps).symm
  have total : (∑ r ∈ S, ((B r).card : ℝ)) = ∑ q ∈ S, ((C q).card : ℝ)^2 := by
    calc
      _ = ∑ r ∈ S, ∑ e ∈ A, if r ∈ R e then (1:ℝ) else 0 := by
        refine sum_congr rfl fun r _ => ?_
        rw [← sum_filter]
        simp [B]
      _ = ∑ e ∈ A, ((C (y e)).card : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        have hR : S.filter (fun r => r ∈ R e) = R e := by
          ext r
          rw [mem_filter, and_iff_right_iff_imp]
          intro h
          obtain ⟨f, hf, rfl⟩ := mem_image.mp h
          exact (ends f (mem_filter.mp hf).1).1
        have hI : Set.InjOn x ↑(C (y e)) := by
          intro f hf g hg he
          obtain ⟨hf', fy⟩ := mem_filter.mp hf
          obtain ⟨hg', gy⟩ := mem_filter.mp hg
          exact inj hf' hg' (Prod.ext he (fy.trans gy.symm))
        rw [← sum_filter, hR]
        simp [R, card_image_of_injOn hI]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' maps (fun q => ((C q).card : ℝ))]
        exact sum_congr rfl fun q _ => by simp [C, sq]
  have low : (S.card : ℝ) * (d^2 * (S.card : ℝ)^2) ≤ ∑ r ∈ S, ((B r).card : ℝ) := by
    rw [total]
    have h := sum_le_sum (s := S) (f := fun q =>
      2 * d * (S.card : ℝ) * ((C q).card : ℝ) - (d * (S.card : ℝ))^2)
      (g := fun q => ((C q).card : ℝ)^2)
      (fun q _ => by nlinarith [sq_nonneg (((C q).card : ℝ) - d * S.card)])
    rw [sum_sub_distrib, ← mul_sum, cols, sum_const, nsmul_eq_mul] at h
    have aux := mul_le_mul_of_nonneg_left large (show 0 ≤ 2 * d * (S.card : ℝ) by positivity)
    exact le_trans (by nlinarith only [aux]) h
  have ex : ∃ r ∈ S, d^2 * (S.card : ℝ)^2 ≤ (B r).card := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty (card_pos.mp hs) h
    simp only [sum_const, nsmul_eq_mul] at hh
    exact (not_lt_of_ge low) hh
  obtain ⟨r, hr, hB⟩ := ex
  refine ⟨r, hr, B r, filter_subset _ _, hB, ?_⟩
  intro e he
  obtain ⟨f,hf,hrf⟩ := mem_image.mp (mem_filter.mp he).2
  exact ⟨f, (mem_filter.mp hf).1, hrf, (mem_filter.mp hf).2⟩

private lemma three {X : Type} (f : X → ℝ) (a b c : X)
    (hba : f b ≠ f a) (hca : f c ≠ f a) (hcb : f c ≠ f b) :
    Function.Injective (f ∘ ![a,b,c]) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hba, hca, hcb, Ne.symm hba, Ne.symm hca, Ne.symm hcb]

end DenseGrid
open DenseGrid

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R4.H2 := by
  intro ρ hρ
  let d := ρ^2 / 2
  let g := d^2 / 2
  let δ := min d (min g (g^2 / 6))
  have hd : 0 < d := by unfold d; positivity
  have hg : 0 < g := by unfold g; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro S E T x y u v hs hT ends inj
  by_cases heavy : ∃ U ⊆ T, δ * (S.card : ℝ)^2 ≤ U.card ∧
      ∃ c : ℝ, (∀ e ∈ U, u (x e) = c) ∨ (∀ e ∈ U, v (y e) = c)
  · exact Or.inl heavy
  right
  let N := (S.card : ℝ)^2
  have hn : 0 < N := by unfold N; positivity
  have nonempty (A : Finset E) {t : ℝ} (ht : 0 < t) (ha : t * N ≤ A.card) : A.Nonempty :=
    card_pos.mp (by exact_mod_cast (mul_pos ht hn).trans_le ha)
  have prune (A : Finset E) (sub : A ⊆ T) (f : E → ℝ)
      (side : f = u ∘ x ∨ f = v ∘ y) (c : ℝ) :
      ∃ B ⊆ A, (A.card : ℝ) - δ * N ≤ B.card ∧ ∀ e ∈ B, f e ≠ c := by
    have small : ((A.filter (fun e => f e = c)).card : ℝ) < δ * N := by
      by_contra! h
      apply heavy
      refine ⟨_, (filter_subset _ A).trans sub, h, c, ?_⟩
      rcases side with rfl | rfl
      · exact Or.inl fun e he => (mem_filter.mp he).2
      · exact Or.inr fun e he => (mem_filter.mp he).2
    refine ⟨A.filter (fun e => f e ≠ c), filter_subset _ _, ?_,
      fun e he => (mem_filter.mp he).2⟩
    have h := congrArg (Nat.cast : ℕ → ℝ)
      (card_filter_add_card_filter_not (s := A) (fun e => f e = c))
    rw [Nat.cast_add] at h
    linarith
  have step (A : Finset E) (sub : A ⊆ T) (t : ℝ) (ht : 0 < t)
      (ha : t * N ≤ A.card) (hsmall : δ ≤ t^2 / 2) :
      ∃ r, (∃ f ∈ A, x f = r) ∧ ∃ B ⊆ A, t^2 / 2 * N ≤ B.card ∧
        ∀ e ∈ B, u (x e) ≠ u r ∧ ∃ f ∈ T, x f = r ∧ y f = y e := by
    obtain ⟨r, _, C, hC, hc, near⟩ := popular S A x y (fun e he => ends e (sub he))
      (fun _ hf _ he => inj (sub hf) (sub he)) hs ht ha
    obtain ⟨B,hB,hb,avoid⟩ := prune C (hC.trans sub) (u ∘ x) (Or.inl rfl) (u r)
    have bound : t^2 / 2 * N ≤ B.card := by
      change t^2 * N ≤ C.card at hc
      linarith [mul_le_mul_of_nonneg_right hsmall hn.le]
    obtain ⟨z,hz⟩ := nonempty B (by positivity) bound
    obtain ⟨a,ha',hax,_⟩ := near z (hB hz)
    refine ⟨r, ⟨a,ha',hax⟩, B, hB.trans hC, bound, ?_⟩
    intro e he
    obtain ⟨f,hf,fx,fy⟩ := near e (hB he)
    exact ⟨avoid e he, f, sub hf, fx, fy⟩
  have h1 : δ ≤ d := min_le_left _ _
  have h2 : δ ≤ g := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ ≤ g^2 / 6 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r, _, A, aT, a, ra⟩ := step T (Subset.refl _) ρ hρ hT h1
  obtain ⟨s, ⟨z,hz,rfl⟩, B, bA, b, sb⟩ := step A aT d hd a h2
  obtain ⟨t, ⟨w,hw,rfl⟩, C, cB, c, tc⟩ := step B (bA.trans aT) g hg b (by linarith)
  have cT := (cB.trans bA).trans aT
  obtain ⟨i,hi⟩ := nonempty C (by positivity) c
  obtain ⟨D,dC,dh,da⟩ := prune C cT (v ∘ y) (Or.inr rfl) (v (y i))
  have dd : 2 * δ * N ≤ D.card := by linarith [mul_le_mul_of_nonneg_right h3 hn.le]
  obtain ⟨j,hj⟩ := nonempty D (by positivity) dd
  obtain ⟨U,uD,uh,ua⟩ := prune D (dC.trans cT) (v ∘ y) (Or.inr rfl) (v (y j))
  obtain ⟨k,hk⟩ := nonempty U hδ (by linarith)
  refine ⟨![r,x z,x w], ![y i,y j,y k],
    three u _ _ _ (ra z hz).1 (ra w (bA hw)).1 (sb w hw).1,
    three v _ _ _ (da j hj) (da k (uD hk)) (ua k hk), ?_⟩
  intro l m
  have hit (e : E) (he : e ∈ C) :
      ∃ f ∈ T, x f = ![r,x z,x w] l ∧ y f = y e := by
    fin_cases l
    · exact (ra e (bA (cB he))).2
    · exact (sb e (cB he)).2
    · exact (tc e he).2
  fin_cases m
  · exact hit i hi
  · exact hit j (dC hj)
  · exact hit k (dC (uD hk))
