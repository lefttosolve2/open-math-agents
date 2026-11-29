import OMAReductions.R_Erdos101_erdos_101_R15_H2_R1
import Mathlib

/-! Cauchy-Schwarz and pigeonhole proof of two-center common-neighbor pencil extraction
for `Erdos101.erdos_101.R15.H2.R1.H1`. -/

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R15_H2_R1
open scoped Classical BigOperators

private lemma nbhd_card_eq_three_mul_deg {S : Finset ℝ²} {b : ℝ²} (hb : b ∈ S) :
    (S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card =
      3 * ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card := by
  let L4 := (four_lines_finite S).toFinset
  let Lb := L4.filter (fun L => b ∈ L)
  let fib (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (S.filter (fun p => p ∈ L)).erase b
  have heq : S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²)) =
      Lb.biUnion fib := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Lb, L4, fib]
    constructor
    · rintro ⟨hxS, hxb, hL⟩
      refine ⟨line[ℝ, b, x], ⟨(four_lines_finite S).mem_toFinset.mpr hL,
        left_mem_affineSpan_pair ℝ b x⟩, hxb, hxS, right_mem_affineSpan_pair ℝ b x⟩
    · rintro ⟨L, ⟨hL, hbL⟩, hxb, hxS, hxL⟩
      have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (four_lines_finite S).mem_toFinset.mp hL
      have hline : line[ℝ, b, x] = L := line_eq_of_mem_of_mem hL4 hbL hxL hxb.symm
      exact ⟨hxS, hxb, hline.symm ▸ hL4⟩
  have hdisj : Set.PairwiseDisjoint (Lb : Set (AffineSubspace ℝ ℝ²)) fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨hpb, hp1'⟩ := Finset.mem_erase.mp hp1
    obtain ⟨-, hp2'⟩ := Finset.mem_erase.mp hp2
    have h1 := (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL1).1
    have h2 := (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL2).1
    have e1 := line_eq_of_mem_of_mem h1 (Finset.mem_filter.mp hp1').2 (Finset.mem_filter.mp hL1).2 hpb
    have e2 := line_eq_of_mem_of_mem h2 (Finset.mem_filter.mp hp2').2 (Finset.mem_filter.mp hL2).2 hpb
    exact hne (e1.symm.trans e2)
  have hcard : ∀ L ∈ Lb, (fib L).card = 3 := by
    intro L hL
    have hL4 := (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1
    have hbm : b ∈ S.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp hL).2⟩
    rw [Finset.card_erase_of_mem hbm, line_card_eq_four hL4]
  rw [heq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    mul_comm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R15_H2_R1.H1 := by
  intro η hη
  refine ⟨η ^ 2, sq_pos_of_pos hη,
    max (Nat.ceil (2 / η ^ 3) + 1) (max (Nat.ceil (4 / η ^ 2) + 1) (Nat.ceil (2 / η) + 2)), ?_⟩
  intro S H hN _ hHS hHcard hHdeg
  have hS_eta : 2 / η ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / η) ≤ S.card))
  have hS_eta2 : 4 / η ^ 2 ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / η ^ 2) ≤ S.card))
  have hS_eta3 : 2 / η ^ 3 ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / η ^ 3) ≤ S.card))
  have hS2 : 2 ≤ η * (S.card : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hS_eta
  have hS4 : 4 ≤ η ^ 2 * (S.card : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ (sq_pos_of_pos hη)).mp hS_eta2
  have hS3 : 2 ≤ η ^ 3 * (S.card : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ (pow_pos hη 3)).mp hS_eta3
  have hSpos : (0 : ℝ) < S.card := by nlinarith
  have hH2_real : (2 : ℝ) ≤ H.card := hS2.trans hHcard
  have hH2 : 2 ≤ H.card := by exact_mod_cast hH2_real
  have hHpos : (0 : ℝ) < H.card := by linarith
  let N : ℝ² → Finset ℝ² := fun b =>
    S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let dH : ℝ² → ℕ := fun x => (H.filter (fun b => x ∈ N b)).card
  have hsum_eq : ∑ x ∈ S, dH x = ∑ b ∈ H, (N b).card := by
    have h1 : ∑ x ∈ S, dH x = ∑ b ∈ H, (S.filter (fun x => x ∈ N b)).card := by
      simp only [dH, Finset.card_filter]; exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : S.filter (fun x => x ∈ N b) = N b := by
      ext x; simp only [Finset.mem_filter, N]; tauto
    rw [this]
  have hsum_ge : 3 * η * (H.card : ℝ) * (S.card : ℝ) ≤ ∑ x ∈ S, (dH x : ℝ) := by
    have hcast : ∑ x ∈ S, (dH x : ℝ) = ∑ b ∈ H, ((N b).card : ℝ) := by exact_mod_cast hsum_eq
    rw [hcast]
    have hterm : ∀ b ∈ H, 3 * η * (S.card : ℝ) ≤ ((N b).card : ℝ) := by
      intro b hb
      rw [nbhd_card_eq_three_mul_deg (hHS hb), Nat.cast_mul, Nat.cast_ofNat]
      have hdeg := hHdeg b hb
      rw [deg_ncard_eq_filter_card] at hdeg
      linarith
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hcs : 9 * η ^ 2 * (H.card : ℝ) ^ 2 * (S.card : ℝ) ≤ ∑ x ∈ S, (dH x : ℝ) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => (dH x : ℝ))
    have hsq : (3 * η * (H.card : ℝ) * (S.card : ℝ)) ^ 2 ≤ (∑ x ∈ S, (dH x : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_ge 2
    nlinarith
  let C : ℝ² × ℝ² → Finset ℝ² := fun uv => S.filter (fun x => x ∈ N uv.1 ∧ x ∈ N uv.2)
  have hpair_eq : ∑ uv ∈ H.offDiag, (C uv).card = ∑ x ∈ S, (H.filter (fun b => x ∈ N b)).offDiag.card := by
    have h1 : ∑ uv ∈ H.offDiag, (C uv).card =
        ∑ x ∈ S, (H.offDiag.filter (fun uv => x ∈ N uv.1 ∧ x ∈ N uv.2)).card := by
      simp only [C, Finset.card_filter]; exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => congrArg Finset.card ?_
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    tauto
  have hoff_add : ∑ x ∈ S, ((H.filter (fun b => x ∈ N b)).offDiag.card : ℝ) +
      ∑ x ∈ S, (dH x : ℝ) = ∑ x ∈ S, (dH x : ℝ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hnat : (H.filter (fun b => x ∈ N b)).offDiag.card + dH x = dH x * dH x := by
      rw [Finset.offDiag_card]
      exact Nat.sub_add_cancel (Nat.le_mul_self _)
    have hcast : ((H.filter (fun b => x ∈ N b)).offDiag.card : ℝ) + (dH x : ℝ) =
        ((dH x * dH x : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [sq] using hcast
  have hsum_le : ∑ x ∈ S, (dH x : ℝ) ≤ (S.card : ℝ) * (H.card : ℝ) := by
    have hterm : ∀ x ∈ S, (dH x : ℝ) ≤ (H.card : ℝ) := fun x _ => by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ H)
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have hpair_ge : 8 * η ^ 2 * (H.card : ℝ) ^ 2 * (S.card : ℝ) ≤
      ∑ uv ∈ H.offDiag, ((C uv).card : ℝ) := by
    have hcast : ∑ uv ∈ H.offDiag, ((C uv).card : ℝ) =
        ∑ x ∈ S, ((H.filter (fun b => x ∈ N b)).offDiag.card : ℝ) := by exact_mod_cast hpair_eq
    rw [hcast]
    have h1 : (H.card : ℝ) * (S.card : ℝ) ≤ η ^ 2 * (H.card : ℝ) ^ 2 * (S.card : ℝ) := by
      have h2 : 2 ≤ η ^ 2 * (H.card : ℝ) := by nlinarith
      nlinarith
    linarith
  have hoff_ne : H.offDiag.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩⟩
  obtain ⟨⟨u, v⟩, huv_mem, hmax⟩ := H.offDiag.exists_max_image (fun uv => (C uv).card) hoff_ne
  obtain ⟨huH, hvH, huv⟩ := Finset.mem_offDiag.mp huv_mem
  have hC_ge : 8 * η ^ 2 * (S.card : ℝ) ≤ ((C (u, v)).card : ℝ) := by
    have hle : ∑ uv ∈ H.offDiag, ((C uv).card : ℝ) ≤ (H.offDiag.card : ℝ) * ((C (u, v)).card : ℝ) := by
      have hnat : ∑ uv ∈ H.offDiag, (C uv).card ≤ ∑ _uv ∈ H.offDiag, (C (u, v)).card :=
        Finset.sum_le_sum fun uv h => hmax uv h
      simpa [Finset.sum_const, nsmul_eq_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hoff_le : (H.offDiag.card : ℝ) ≤ (H.card : ℝ) ^ 2 := by
      have hnat : H.offDiag.card ≤ H.card * H.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hnn : (0 : ℝ) ≤ ((C (u, v)).card : ℝ) := Nat.cast_nonneg _
    have hHsq : (0 : ℝ) < (H.card : ℝ) ^ 2 := sq_pos_of_pos hHpos
    nlinarith
  let T : Finset ℝ² := (C (u, v)).filter (fun x => line[ℝ, u, x] ≠ line[ℝ, v, x])
  let B : Finset ℝ² := (C (u, v)).filter (fun x => ¬ (line[ℝ, u, x] ≠ line[ℝ, v, x]))
  have hB_le : B.card ≤ 4 := by
    by_cases hBne : B.Nonempty
    · obtain ⟨x0, hx0⟩ := hBne
      obtain ⟨hx0C, hx0eq⟩ := Finset.mem_filter.mp hx0
      have hline_eq : line[ℝ, u, x0] = line[ℝ, v, x0] := not_not.mp hx0eq
      obtain ⟨-, hx0u, hx0v⟩ := Finset.mem_filter.mp hx0C
      have hL4 : line[ℝ, u, x0] ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Finset.mem_filter.mp hx0u).2.2
      have hLuv : line[ℝ, u, v] = line[ℝ, u, x0] := by
        refine line_eq_of_mem_of_mem hL4 (left_mem_affineSpan_pair ℝ u x0) ?_ huv
        rw [hline_eq]
        exact left_mem_affineSpan_pair ℝ v x0
      have hBsub : B ⊆ S.filter (fun x => x ∈ line[ℝ, u, v]) := by
        intro x hx
        obtain ⟨hxC, hxeq⟩ := Finset.mem_filter.mp hx
        have heq : line[ℝ, u, x] = line[ℝ, v, x] := not_not.mp hxeq
        obtain ⟨hxS, hxu, -⟩ := Finset.mem_filter.mp hxC
        have hLx : line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Finset.mem_filter.mp hxu).2.2
        have heq_uv : line[ℝ, u, v] = line[ℝ, u, x] := by
          refine line_eq_of_mem_of_mem hLx (left_mem_affineSpan_pair ℝ u x) ?_ huv
          rw [heq]
          exact left_mem_affineSpan_pair ℝ v x
        exact Finset.mem_filter.mpr ⟨hxS, heq_uv.symm ▸ right_mem_affineSpan_pair ℝ u x⟩
      exact (Finset.card_le_card hBsub).trans (le_of_eq (line_card_eq_four (hLuv.symm ▸ hL4)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]; simp
  have hT_add : T.card + B.card = (C (u, v)).card := by
    simpa [T, B] using Finset.sum_filter_add_sum_filter_not (C (u, v))
      (fun x => line[ℝ, u, x] ≠ line[ℝ, v, x]) (fun _ => (1 : ℕ))
  have hT_ge : η ^ 2 * (S.card : ℝ) ≤ (T.card : ℝ) := by
    have hcast : (T.card : ℝ) + (B.card : ℝ) = ((C (u, v)).card : ℝ) := by exact_mod_cast hT_add
    have hB_r : (B.card : ℝ) ≤ 4 := by exact_mod_cast hB_le
    linarith
  refine ⟨u, huH, v, hvH, huv, T, fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, hT_ge, ?_⟩
  intro x hx
  obtain ⟨hxC, hne⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, hxu, hxv⟩ := Finset.mem_filter.mp hxC
  obtain ⟨-, hxu_ne, hLux⟩ := Finset.mem_filter.mp hxu
  obtain ⟨-, hxv_ne, hLvx⟩ := Finset.mem_filter.mp hxv
  exact ⟨hxu_ne, hxv_ne, hLux, hLvx, hne⟩
