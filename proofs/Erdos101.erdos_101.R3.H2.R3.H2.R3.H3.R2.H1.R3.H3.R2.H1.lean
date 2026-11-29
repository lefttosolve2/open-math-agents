import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2
import Mathlib
namespace OMAProof98082H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma mem_line_iff {u v w : ℝ²} (h : u ≠ v) : w ∈ line[ℝ, u, v] ↔ ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, lineMap_coord]; ring
  · intro hD
    have hne : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
      by_contra hc; push Not at hc; exact h (r2_ext hc.1 hc.2)
    rcases hne with h0 | h1
    · have hne' : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      have hr : (w 0 - u 0) / (v 0 - u 0) * (v 0 - u 0) = w 0 - u 0 := div_mul_cancel₀ _ hne'
      refine ⟨(w 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]; linarith
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 1 - u 1) * hr - hD
    · have hne' : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hr : (w 1 - u 1) / (v 1 - u 1) * (v 1 - u 1) = w 1 - u 1 := div_mul_cancel₀ _ hne'
      refine ⟨(w 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 0 - u 0) * hr + hD
      · rw [lineMap_coord]; linarith

lemma line_collinear (u v : ℝ²) : Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ u v)]
  refine ⟨v -ᵥ u, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

lemma cap5 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (P : ℝ² → Prop) [DecidablePred P]
    (hP : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → P u → P v → P w → u ≠ v → ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0) :
    (S.filter P).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG, hG5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter P).card by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  have hGS : ∀ x ∈ G, x ∈ S ∧ P x := fun x hx => Finset.mem_filter.mp (hG hx)
  apply hS (G : Set ℝ²) (fun x hx => (hGS x hx).1) G.finite_toSet (by rw [Set.ncard_coe_finset, hG5])
  apply (line_collinear u v).subset
  intro w hw
  exact (mem_line_iff huv).mpr (hP u v w (hGS u hu).1 (hGS v hv).1 (hGS w hw).1 (hGS u hu).2
    (hGS v hv).2 (hGS w hw).2 huv)

lemma zero_D (α β γ : ℝ) (hab : α ≠ 0 ∨ β ≠ 0) (u v w : ℝ²) (hu : α * u 0 + β * u 1 + γ = 0)
    (hv : α * v 0 + β * v 1 + γ = 0) (hw : α * w 0 + β * w 1 + γ = 0) : ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  have e1 : α * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (w 1 - u 1) * (hv - hu) - (v 1 - u 1) * (hw - hu)
  have e2 : β * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (v 0 - u 0) * (hw - hu) - (w 0 - u 0) * (hv - hu)
  rcases hab with h | h
  · exact (mul_eq_zero.mp e1).resolve_left h
  · exact (mul_eq_zero.mp e2).resolve_left h

lemma line_D {u v x y z : ℝ²} (huv : u ≠ v) (hx : x ∈ line[ℝ, u, v]) (hy : y ∈ line[ℝ, u, v])
    (hz : z ∈ line[ℝ, u, v]) (hxy : x ≠ y) : ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
  have e : line[ℝ, x, y] = line[ℝ, u, v] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
  rw [← e] at hz
  exact (mem_line_iff hxy).mp hz

lemma line_cap4 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) {u v : ℝ²} (huv : u ≠ v) :
    (S.filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 :=
  cap5 hS _ (fun x y z _ _ _ hx hy hz hxy => line_D huv hx hy hz hxy)


theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H1 := by
  intro T B A W hT hBT hA hW
  classical
  let good : Finset ℝ² → Prop := fun Q => ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (W p) (W q)
  have h0 : (∅ : Finset ℝ²) ∈ A.powerset.filter good :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset A, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  obtain ⟨Q, hQ, hmax⟩ := Finset.exists_max_image (A.powerset.filter good) Finset.card ⟨∅, h0⟩
  obtain ⟨hQA, hQg⟩ := Finset.mem_filter.mp hQ
  have hQA' : Q ⊆ A := Finset.mem_powerset.mp hQA
  have hcover : ∀ p ∈ A, ∃ q ∈ Q, ∃ b ∈ W q, b ∈ W p := by
    intro p hp
    by_cases hpQ : p ∈ Q
    · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [(hW p hp).1]; norm_num)
      exact ⟨p, hpQ, b, hb, hb⟩
    · by_contra hno
      push Not at hno
      have hg : insert p Q ∈ A.powerset.filter good := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hQA'), ?_⟩
        intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact Finset.disjoint_left.mpr (fun b hbx hby => hno y hy b hby hbx)
        · exact Finset.disjoint_left.mpr (fun b hbx hby => hno x hx b hbx hby)
        · exact hQg x hx y hy hxy
      have := hmax _ hg
      rw [Finset.card_insert_of_notMem hpQ] at this
      omega
  have hdeg : ∀ b ∈ B, (A.filter (fun p => b ∈ W p)).card ≤ 2 * B.card := by
    intro b hb
    have hsub : A.filter (fun p => b ∈ W p) ⊆ (B.erase b).biUnion
        (fun d => (T.filter (fun x => x ∈ line[ℝ, b, d])).filter (fun x => x ∉ B)) := by
      intro p hp
      obtain ⟨hpA, hbp⟩ := Finset.mem_filter.mp hp
      obtain ⟨d, hdB, hdb, hpl⟩ := ((hW p hpA).2 b hbp).2
      have hpTB := Finset.mem_sdiff.mp (hA hpA)
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_erase.mpr ⟨hdb, hdB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpTB.1, hpl⟩, hpTB.2⟩⟩
    have hle2 : ∀ d ∈ B.erase b,
        ((T.filter (fun x => x ∈ line[ℝ, b, d])).filter (fun x => x ∉ B)).card ≤ 2 := by
      intro d hd
      obtain ⟨hdb, hdB⟩ := Finset.mem_erase.mp hd
      have h4 : (T.filter (fun x => x ∈ line[ℝ, b, d])).card ≤ 4 := line_cap4 hT (Ne.symm hdb)
      have hbX : b ∈ T.filter (fun x => x ∈ line[ℝ, b, d]) :=
        Finset.mem_filter.mpr ⟨hBT hb, left_mem_affineSpan_pair ℝ b d⟩
      have hdX : d ∈ (T.filter (fun x => x ∈ line[ℝ, b, d])).erase b :=
        Finset.mem_erase.mpr ⟨hdb, Finset.mem_filter.mpr ⟨hBT hdB, right_mem_affineSpan_pair ℝ b d⟩⟩
      have hs : (T.filter (fun x => x ∈ line[ℝ, b, d])).filter (fun x => x ∉ B) ⊆
          ((T.filter (fun x => x ∈ line[ℝ, b, d])).erase b).erase d := by
        intro x hx
        obtain ⟨hxX, hxB⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ hdB),
          Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ hb), hxX⟩⟩
      have := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem hdX, Finset.card_erase_of_mem hbX] at this
      omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ B.erase b, ((T.filter (fun x => x ∈ line[ℝ, b, d])).filter (fun x => x ∉ B)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ B.erase b, 2 := Finset.sum_le_sum hle2
      _ = 2 * (B.erase b).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * B.card := Nat.mul_le_mul_left _ Finset.card_erase_le
  refine ⟨Q, hQA', hQg, ?_⟩
  have hsubA : A ⊆ Q.biUnion (fun q => (W q).biUnion (fun b => A.filter (fun p => b ∈ W p))) := by
    intro p hp
    obtain ⟨q, hq, b, hbq, hbp⟩ := hcover p hp
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨b, hbq, Finset.mem_filter.mpr ⟨hp, hbp⟩⟩⟩
  have hin : ∀ q ∈ Q, ((W q).biUnion (fun b => A.filter (fun p => b ∈ W p))).card ≤ 8 * B.card := by
    intro q hq
    have hqA := hQA' hq
    calc _ ≤ ∑ b ∈ W q, (A.filter (fun p => b ∈ W p)).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ W q, 2 * B.card := Finset.sum_le_sum (fun b hb => hdeg b ((hW q hqA).2 b hb).1)
      _ = 8 * B.card := by rw [Finset.sum_const, smul_eq_mul, (hW q hqA).1]; ring
  calc A.card ≤ _ := Finset.card_le_card hsubA
    _ ≤ ∑ q ∈ Q, ((W q).biUnion (fun b => A.filter (fun p => b ∈ W p))).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, 8 * B.card := Finset.sum_le_sum hin
    _ = 8 * B.card * Q.card := by rw [Finset.sum_const, smul_eq_mul]; ring

end OMAProof98082H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H1 := OMAProof98082H1.main
