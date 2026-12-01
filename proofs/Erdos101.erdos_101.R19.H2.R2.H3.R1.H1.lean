import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R1

namespace DenseCommonNeighborsR19

open scoped Classical BigOperators

lemma sum_card_filter_swap {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop) :
    ∑ x ∈ s, (t.filter (fun y => P x y)).card =
      ∑ y ∈ t, (s.filter (fun x => P x y)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

end DenseCommonNeighborsR19

open DenseCommonNeighborsR19
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1.H1 := by
  intro η hη
  let κ : ℝ := min (η / 2) (η ^ 3 / 16)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ η / 2 := min_le_left _ _
  have hκ2 : κ ≤ η ^ 3 / 16 := min_le_right _ _
  obtain ⟨N0, hN0⟩ := exists_nat_gt (16 / η)
  refine ⟨κ, hκ, max N0 1, ?_⟩
  intro X _inst S A B hN hAS hBS F hF E hE hEcard
  let n : ℝ := (S.card : ℝ)
  have hS1 : 1 ≤ S.card := (le_max_right N0 1).trans hN
  have hn_pos : 0 < n := Nat.cast_pos.mpr hS1
  have hn_nonneg : 0 ≤ n := hn_pos.le
  have hN0_le : (N0 : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N0 1).trans hN)
  have h16 : 16 < η * n := by
    have hlt := (div_lt_iff₀ hη).mp (hN0.trans_le hN0_le)
    linarith
  have hA_le : (A.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_card hAS)
  have hB_le : (B.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_card hBS)
  let deg : X → ℕ := fun z => (A.filter (fun y => (y, z) ∈ E)).card
  have hE_eq : E = (A ×ˢ B).filter (fun e => e ∈ E) := by
    ext e
    simp only [Finset.mem_filter]
    exact (and_iff_right_of_imp (fun he => hE he)).symm
  have hE_sum : E.card = ∑ z ∈ B, deg z := by
    conv_lhs => rw [hE_eq]
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [deg]
    rw [Finset.card_filter]
  have hE_sumR : (E.card : ℝ) = ∑ z ∈ B, (deg z : ℝ) := by exact_mod_cast hE_sum
  let Bhi : Finset X := B.filter (fun z => (η / 2) * n ≤ (deg z : ℝ))
  let Blo : Finset X := B.filter (fun z => ¬ (η / 2) * n ≤ (deg z : ℝ))
  have hB_split := Finset.sum_filter_add_sum_filter_not B
    (fun z => (η / 2) * n ≤ (deg z : ℝ)) (fun z => (deg z : ℝ))
  change (∑ z ∈ Bhi, (deg z : ℝ)) + (∑ z ∈ Blo, (deg z : ℝ)) = ∑ z ∈ B, (deg z : ℝ) at hB_split
  have hBlo_sum : ∑ z ∈ Blo, (deg z : ℝ) ≤ (η / 2) * n ^ 2 := by
    have h1 : ∑ z ∈ Blo, (deg z : ℝ) ≤ ∑ _z ∈ Blo, (η / 2) * n := by
      refine Finset.sum_le_sum fun z hz => ?_
      exact (lt_of_not_ge (Finset.mem_filter.mp hz).2).le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hBlo_le : (Blo.card : ℝ) ≤ n :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hB_le
    have hmul : (Blo.card : ℝ) * ((η / 2) * n) ≤ n * ((η / 2) * n) :=
      mul_le_mul_of_nonneg_right hBlo_le (mul_nonneg (div_nonneg hη.le (by norm_num)) hn_nonneg)
    linarith [h1, hmul]
  have hBhi_sum : (η / 2) * n ^ 2 ≤ ∑ z ∈ Bhi, (deg z : ℝ) := by
    linarith [hEcard, hE_sumR, hB_split, hBlo_sum]
  have hBhi_ub : ∑ z ∈ Bhi, (deg z : ℝ) ≤ (Bhi.card : ℝ) * n := by
    have h1 : ∑ z ∈ Bhi, (deg z : ℝ) ≤ ∑ _z ∈ Bhi, n := by
      refine Finset.sum_le_sum fun z _ => ?_
      exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hA_le
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hBhi_card : (η / 2) * n ≤ (Bhi.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hn_pos
    calc
      (η / 2) * n * n = (η / 2) * n ^ 2 := by ring
      _ ≤ ∑ z ∈ Bhi, (deg z : ℝ) := hBhi_sum
      _ ≤ (Bhi.card : ℝ) * n := hBhi_ub
  let Comp : Finset (X × X) := (A ×ˢ A).filter (fun ab => ab.2 ∉ F ab.1)
  have hComp_fib : ∀ z ∈ Bhi,
      (η ^ 2 / 8) * n ^ 2 ≤
        ((Comp.filter (fun ab => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E)).card : ℝ) := by
    intro z hz
    have hz_deg : (η / 2) * n ≤ (deg z : ℝ) := (Finset.mem_filter.mp hz).2
    let Nz : Finset X := A.filter (fun y => (y, z) ∈ E)
    have hfib_eq : Comp.filter (fun ab => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E) =
        (Nz ×ˢ Nz).filter (fun ab => ab.2 ∉ F ab.1) := by
      ext ⟨a, b⟩
      simp only [Comp, Nz, Finset.mem_filter, Finset.mem_product]
      tauto
    have hfib_card :
        (Comp.filter (fun ab => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E)).card =
          ∑ a ∈ Nz, (Nz.filter (fun b => b ∉ F a)).card := by
      rw [hfib_eq, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_filter]
    have hrow : ∀ a ∈ Nz, (Nz.card : ℝ) - 4 ≤ ((Nz.filter (fun b => b ∉ F a)).card : ℝ) := by
      intro a ha
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      have hbad : (Nz.filter (fun b => b ∈ F a)).card ≤ 4 := by
        have hsub : Nz.filter (fun b => b ∈ F a) ⊆ F a := fun b hb => (Finset.mem_filter.mp hb).2
        exact (Finset.card_le_card hsub).trans (hF a haA)
      have hsplit : (Nz.filter (fun b => b ∈ F a)).card + (Nz.filter (fun b => b ∉ F a)).card = Nz.card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have h1 : ∀ x ∈ Nz, (if x ∈ F a then 1 else 0) + (if x ∉ F a then 1 else 0) = 1 := by
          intro x _
          by_cases hx : x ∈ F a <;> simp [hx]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      have hnat : Nz.card ≤ 4 + (Nz.filter (fun b => b ∉ F a)).card := by omega
      have hreal : (Nz.card : ℝ) ≤ 4 + ((Nz.filter (fun b => b ∉ F a)).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hsumR :
        (Nz.card : ℝ) * ((Nz.card : ℝ) - 4) ≤
          ((Comp.filter (fun ab => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E)).card : ℝ) := by
      have hcast :
          ((Comp.filter (fun ab => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E)).card : ℝ) =
            ∑ a ∈ Nz, ((Nz.filter (fun b => b ∉ F a)).card : ℝ) := by exact_mod_cast hfib_card
      rw [hcast]
      have hle := Finset.sum_le_sum hrow
      rw [Finset.sum_const, nsmul_eq_mul] at hle
      exact hle
    have hNzR : (η / 2) * n ≤ (Nz.card : ℝ) := by
      change (η / 2) * n ≤ (deg z : ℝ)
      exact hz_deg
    have hquad : (η ^ 2 / 8) * n ^ 2 ≤ (Nz.card : ℝ) * ((Nz.card : ℝ) - 4) := by
      have h1 : 8 < (η / 2) * n := by linarith
      nlinarith
    exact hquad.trans hsumR
  let g : (X × X) → ℕ := fun ab => (Bhi.filter (fun z => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E)).card
  have hswapN :
      ∑ ab ∈ Comp, g ab =
        ∑ z ∈ Bhi, (Comp.filter (fun ab => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E)).card := by
    dsimp only [g]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hswapR :
      ∑ ab ∈ Comp, (g ab : ℝ) =
        ∑ z ∈ Bhi, ((Comp.filter (fun ab => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E)).card : ℝ) := by
    exact_mod_cast hswapN
  have htotal : (η ^ 3 / 16) * n ^ 3 ≤ ∑ ab ∈ Comp, (g ab : ℝ) := by
    rw [hswapR]
    have h1 :
        ∑ _z ∈ Bhi, (η ^ 2 / 8) * n ^ 2 ≤
          ∑ z ∈ Bhi, ((Comp.filter (fun ab => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E)).card : ℝ) :=
      Finset.sum_le_sum hComp_fib
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((η / 2) * n) * ((η ^ 2 / 8) * n ^ 2) ≤ (Bhi.card : ℝ) * ((η ^ 2 / 8) * n ^ 2) :=
      mul_le_mul_of_nonneg_right hBhi_card
        (mul_nonneg (div_nonneg (pow_nonneg hη.le 2) (by norm_num)) (sq_nonneg n))
    linarith [h1, h2]
  have hComp_ne : Comp.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    rw [hmt, Finset.sum_empty] at htotal
    have hpos : 0 < (η ^ 3 / 16) * n ^ 3 :=
      mul_pos (div_pos (pow_pos hη 3) (by norm_num)) (pow_pos hn_pos 3)
    linarith
  obtain ⟨ab, habComp, hmax⟩ := Comp.exists_max_image g hComp_ne
  have hub : ∑ x ∈ Comp, (g x : ℝ) ≤ n ^ 2 * (g ab : ℝ) := by
    have h1 : ∑ x ∈ Comp, (g x : ℝ) ≤ ∑ _x ∈ Comp, (g ab : ℝ) :=
      Finset.sum_le_sum fun x hx => Nat.cast_le.mpr (hmax x hx)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hComp_le : (Comp.card : ℝ) ≤ n ^ 2 := by
      have h1_nat : Comp.card ≤ (A ×ˢ A).card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2_nat : (A ×ˢ A).card = A.card * A.card := Finset.card_product A A
      have h1_real : (Comp.card : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) := by
        exact_mod_cast h1_nat.trans_eq h2_nat
      have hsq : (A.card : ℝ) * (A.card : ℝ) ≤ n * n :=
        mul_le_mul hA_le hA_le (Nat.cast_nonneg _) hn_nonneg
      linarith [h1_real, hsq]
    have hmul : (Comp.card : ℝ) * (g ab : ℝ) ≤ n ^ 2 * (g ab : ℝ) :=
      mul_le_mul_of_nonneg_right hComp_le (Nat.cast_nonneg _)
    exact h1.trans hmul
  have hab_deg : (η ^ 3 / 16) * n ≤ (g ab : ℝ) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn_pos)
    calc
      n ^ 2 * ((η ^ 3 / 16) * n) = (η ^ 3 / 16) * n ^ 3 := by ring
      _ ≤ ∑ x ∈ Comp, (g x : ℝ) := htotal
      _ ≤ n ^ 2 * (g ab : ℝ) := hub
  have habA := (Finset.mem_filter.mp habComp).1
  have hab_mem := Finset.mem_product.mp habA
  let Q : Finset X := Bhi.filter (fun z => (ab.1, z) ∈ E ∧ (ab.2, z) ∈ E)
  refine ⟨ab.1, hab_mem.1, ab.2, hab_mem.2, (Finset.mem_filter.mp habComp).2, Q, ?_, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · have hQ_ge : (η ^ 3 / 16) * n ≤ (Q.card : ℝ) := hab_deg
    have hkmul : κ * n ≤ (η ^ 3 / 16) * n := mul_le_mul_of_nonneg_right hκ2 hn_nonneg
    exact hkmul.trans hQ_ge
  · intro z hz
    have hzQ := Finset.mem_filter.mp hz
    have hzBhi := Finset.mem_filter.mp hzQ.1
    refine ⟨hzQ.2.1, hzQ.2.2, ?_⟩
    have hkmul : κ * n ≤ (η / 2) * n := mul_le_mul_of_nonneg_right hκ1 hn_nonneg
    exact hkmul.trans hzBhi.2
