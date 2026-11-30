import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1

open EuclideanGeometry
open scoped Classical

/-- Normalize the three centers, keeping all affine points outside the exceptional
side and excluding the bounded set of spoiled third-center rays from the witnesses. -/
def H1 : Prop :=
  ∀ S W Q : Finset ℝ², W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    Q ⊆ S → Q.card = 3 → ¬ Collinear ℝ (Q : Set ℝ²) →
    (∀ p ∈ W, ∀ q ∈ Q, p ≠ q ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (D T : Finset ℝ²) (M : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ² → ℝ²),
      D ⊆ S ∧ S.card ≤ D.card + 4 ∧ T ⊆ W ∧ T ⊆ D ∧ W.card ≤ T.card + 32 ∧
      M.det ≠ 0 ∧ Set.InjOn f (↑D) ∧
      (∀ p ∈ D, let v := M.mulVec ![p 0, p 1, 1]
                v 2 ≠ 0 ∧ f p 0 = v 0 / v 2 ∧ f p 1 = v 1 / v 2) ∧
      let U := D.image f
      ∀ p ∈ T.image f, 3 ≤ (U.filter (fun z => z 0 = p 0)).card ∧
        3 ≤ (U.filter (fun z => z 1 = p 1)).card ∧
        p ≠ 0 ∧ 4 ≤ (U.filter (fun z => z 0 * p 1 = z 1 * p 0)).card

/-- A projectivity on a retained subset preserves the collinearity cap.
Each deleted point can spoil at most one rich line in a retained pencil. -/
def H2 : Prop :=
  ∀ (S D : Finset ℝ²) (M : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ² → ℝ²),
    D ⊆ S → NonCollinearFor 5 (S : Set ℝ²) → M.det ≠ 0 → Set.InjOn f (↑D) →
    (∀ p ∈ D, let v := M.mulVec ![p 0, p 1, 1]
              v 2 ≠ 0 ∧ f p 0 = v 0 / v 2 ∧ f p 1 = v 1 / v 2) →
    let U := D.image f
    NonCollinearFor 5 (U : Set ℝ²) ∧
    ∀ p ∈ D, ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ B : Finset (AffineSubspace ℝ ℝ²), A.card + D.card ≤ B.card + S.card ∧
        ∀ L ∈ B, f p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro chart transfer η hη
  obtain ⟨n, hn⟩ := exists_nat_ge (64 / η)
  refine ⟨η / 2, by positivity, max 8 n, ?_⟩
  intro S W hs hw cap mass rich Q hq hthree hnc hp
  obtain ⟨D,T,M,f,ds,loss,tw,td,miss,hm,inj,coords,fib⟩ :=
    chart S W Q hw cap hq hthree hnc hp
  obtain ⟨uc,pencils⟩ := transfer S D M f ds cap hm inj coords
  have dc := Finset.card_le_card ds
  have hc : (D.image f).card = D.card := Finset.card_image_of_injOn inj
  have it := inj.mono (show (T : Set ℝ²) ⊆ D from td)
  have tc : (T.image f).card = T.card := Finset.card_image_of_injOn it
  have hn' : n ≤ S.card := (le_max_right ..).trans hs
  have large : 64 ≤ (S.card : ℝ) * η := (div_le_iff₀ hη).mp
    (hn.trans (by exact_mod_cast hn'))
  have scale := mul_le_mul_of_nonneg_left (show (D.card : ℝ) ≤ S.card by exact_mod_cast dc) hη.le
  refine ⟨T,D.image f,M,f,hm,it,tw,fun p h => coords p (td h),?_,?_,
    Finset.image_subset_image td,?_,uc,fib,?_⟩
  · rw [hc]
    omega
  · simpa only [hc] using dc
  · rw [hc,tc]
    have m : (W.card : ℝ) ≤ T.card + 32 := by exact_mod_cast miss
    nlinarith
  · intro z hz
    obtain ⟨p,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨A,hA,ha⟩ := rich p (tw ht)
    obtain ⟨B,hB,hb⟩ := pencils p (td ht) A ha
    refine ⟨B,?_,hb⟩
    rw [hc]
    have l : (S.card : ℝ) ≤ D.card + 4 := by exact_mod_cast loss
    have k : (A.card : ℝ) + D.card ≤ B.card + S.card := by exact_mod_cast hB
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
