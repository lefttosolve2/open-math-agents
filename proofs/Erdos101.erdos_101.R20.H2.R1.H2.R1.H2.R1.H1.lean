import OMAReductions.R_Erdos101_erdos_101_R20_H2_R1_H2_R1_H2_R1

-- Proof of Erdos101.erdos_101.R20.H2.R1.H2.R1.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Two-Center Common-Neighbor Pencil Extraction (`R20.H2.R1.H2.R1.H2.R1.H1`)
-/

namespace OMA.R_Erdos101_R20_H2_R1_H2_R1_H2_R1_H1Helper


open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma four_lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma card_line_le_four {S : Finset ℝ²} (hNC : NonCollinearFor 5 (S : Set ℝ²))
    {u v : ℝ²} (_huv : u ≠ v) :
    (S.filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ (S.filter (fun x => x ∈ line[ℝ, u, v])).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge5
  apply hNC (T : Set ℝ²)
    (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset _ _)))
    T.finite_toSet (by simpa using hTcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨u, v -ᵥ u, fun p hp => ?_⟩
  have hpL : p ∈ line[ℝ, u, v] := (Finset.mem_filter.mp (hTsub (Finset.mem_coe.mp hp))).2
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

theorem two_center_pencil :
    ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
      ∀ S H : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
        H ⊆ S → η * (S.card : ℝ) ≤ (H.card : ℝ) →
        (∀ b ∈ H, η * (S.card : ℝ) ≤
          (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard : ℝ)) →
        ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ ∃ T : Finset ℝ², T ⊆ S ∧ ρ * (S.card : ℝ) ≤ (T.card : ℝ) ∧
          ∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
            line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, u, x] ≠ line[ℝ, v, x] := by
  intro η hη
  refine ⟨η ^ 4 / 4, by positivity, Nat.ceil (16 / η ^ 4) + 1, ?_⟩
  intro S H hSN hNC hHS hHcard hHdeg
  have hSpos_nat : 0 < S.card := by omega
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos_nat
  have h16_le : 16 / η ^ 4 ≤ (S.card : ℝ) := by
    have h1 : 16 / η ^ 4 ≤ (Nat.ceil (16 / η ^ 4) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (16 / η ^ 4) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (16 / η ^ 4) ≤ S.card)
    exact h1.trans h2
  have hη4S : 16 ≤ η ^ 4 * (S.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h16_le (by positivity : (0 : ℝ) ≤ η ^ 4)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  let Nset : ℝ² → Finset ℝ² := fun b =>
    S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  -- For each b ∈ H, |Nset b| ≥ |{L ∈ L4(S) | b ∈ L}| (in fact = 3 * that)
  have hNcard : ∀ b ∈ H, η * (S.card : ℝ) ≤ ((Nset b).card : ℝ) := by
    intro b hb
    let Lb_set : Set (AffineSubspace ℝ ℝ²) := {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}
    have hLb_fin : Lb_set.Finite := (four_lines_finite S).subset (fun _ h => h.1)
    let Lb : Finset (AffineSubspace ℝ ℝ²) := hLb_fin.toFinset
    have hLb_card : (Lb.card : ℝ) = (Lb_set.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_eq_toFinset_card Lb_set hLb_fin).symm
    have hex_pt : ∀ L ∈ Lb, ∃ x ∈ S, x ≠ b ∧ x ∈ L := by
      intro L hL
      have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hLb_fin.mem_toFinset.mp hL).1
      have h4 : (S.filter (fun p => p ∈ L)).card = 4 := four_points hL4
      have hgt1 : 1 < (S.filter (fun p => p ∈ L)).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
      by_cases hxb : x = b
      · exact ⟨y, (Finset.mem_filter.mp hy).1, by rwa [← hxb, ne_comm], (Finset.mem_filter.mp hy).2⟩
      · exact ⟨x, (Finset.mem_filter.mp hx).1, hxb, (Finset.mem_filter.mp hx).2⟩
    let f : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ Lb then (hex_pt L h).choose else 0
    have himg : Lb.image f ⊆ Nset b := by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
      simp only [f, dif_pos hL]
      have hspec := (hex_pt L hL).choose_spec
      have hLmem := hLb_fin.mem_toFinset.mp hL
      have hline : line[ℝ, b, (hex_pt L hL).choose] = L :=
        line_through hLmem.1 hLmem.2 hspec.2.2 hspec.2.1.symm
      exact Finset.mem_filter.mpr ⟨hspec.1, hspec.2.1, hline.symm ▸ hLmem.1⟩
    have hinj : Set.InjOn f (Lb : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 hL1 L2 hL2 heq
      have hL1' : L1 ∈ Lb := Finset.mem_coe.mp hL1
      have hL2' : L2 ∈ Lb := Finset.mem_coe.mp hL2
      simp only [f, dif_pos hL1', dif_pos hL2'] at heq
      set x := (hex_pt L1 hL1').choose
      have hx_ne : x ≠ b := (hex_pt L1 hL1').choose_spec.2.1
      have hx1 : x ∈ L1 := (hex_pt L1 hL1').choose_spec.2.2
      have hx2 : x ∈ L2 := by rw [heq]; exact (hex_pt L2 hL2').choose_spec.2.2
      have hL1m := hLb_fin.mem_toFinset.mp hL1'
      have hL2m := hLb_fin.mem_toFinset.mp hL2'
      exact (line_through hL1m.1 hL1m.2 hx1 hx_ne.symm).symm.trans
        (line_through hL2m.1 hL2m.2 hx2 hx_ne.symm)
    have hle_nat : Lb.card ≤ (Nset b).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    have hle_real : (Lb.card : ℝ) ≤ ((Nset b).card : ℝ) := Nat.cast_le.mpr hle_nat
    rw [hLb_card] at hle_real
    exact (hHdeg b hb).trans hle_real
  -- Double count deg_H(x) over x ∈ S
  let degH : ℝ² → ℕ := fun x => (H.filter (fun b => x ∈ Nset b)).card
  have hsum_deg : ∑ x ∈ S, degH x = ∑ b ∈ H, (Nset b).card := by
    calc ∑ x ∈ S, degH x
        = ∑ x ∈ S, ∑ b ∈ H, if x ∈ Nset b then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => by dsimp only [degH]; rw [Finset.card_filter]
      _ = ∑ b ∈ H, ∑ x ∈ S, if x ∈ Nset b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ H, (S.filter (fun x => x ∈ Nset b)).card :=
          Finset.sum_congr rfl fun b _ => by rw [Finset.card_filter]
      _ = ∑ b ∈ H, (Nset b).card :=
          Finset.sum_congr rfl fun b _ => by
            congr 1; ext x; simp only [Finset.mem_filter, Nset]; tauto
  have hsum_ge : η ^ 2 * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, (degH x : ℝ) := by
    rw [← Nat.cast_sum, hsum_deg, Nat.cast_sum]
    have h1 : ∑ _b ∈ H, (η * (S.card : ℝ)) ≤ ∑ b ∈ H, ((Nset b).card : ℝ) :=
      Finset.sum_le_sum fun b hb => hNcard b hb
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (η * (S.card : ℝ)) * (η * (S.card : ℝ)) ≤ (H.card : ℝ) * (η * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hHcard (by positivity)
    nlinarith
  have hsum_le_sq : ∑ x ∈ S, (degH x : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have h1 : ∑ x ∈ S, degH x ≤ ∑ _x ∈ S, S.card :=
      Finset.sum_le_sum fun x _ => (Finset.card_filter_le _ _).trans (Finset.card_le_card hHS)
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h2 : ((∑ x ∈ S, degH x : ℕ) : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa [Nat.cast_sum, sq] using h2
  -- Cauchy-Schwarz: (∑ degH x)^2 ≤ |S| * ∑ (degH x)^2
  have hcs : (∑ x ∈ S, (degH x : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (degH x : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq_ge : η ^ 4 * (S.card : ℝ) ^ 3 ≤ ∑ x ∈ S, (degH x : ℝ) ^ 2 := by
    have h1 : (η ^ 2 * (S.card : ℝ) ^ 2) ^ 2 ≤ (∑ x ∈ S, (degH x : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_ge 2
    have h2 : (η ^ 2 * (S.card : ℝ) ^ 2) ^ 2 = (S.card : ℝ) * (η ^ 4 * (S.card : ℝ) ^ 3) := by ring
    apply le_of_mul_le_mul_left _ hSpos
    linarith
  -- Double count ordered pairs (u, v) ∈ H.offDiag
  have hpair_eq : ∑ uv ∈ H.offDiag, (Nset uv.1 ∩ Nset uv.2).card =
      ∑ x ∈ S, degH x * (degH x - 1) := by
    calc ∑ uv ∈ H.offDiag, (Nset uv.1 ∩ Nset uv.2).card
        = ∑ uv ∈ H.offDiag, ∑ x ∈ S, if x ∈ Nset uv.1 ∧ x ∈ Nset uv.2 then 1 else 0 :=
          Finset.sum_congr rfl fun uv _ => by
            rw [← Finset.card_filter]; congr 1; ext x
            simp only [Finset.mem_inter, Finset.mem_filter, Nset]; tauto
      _ = ∑ x ∈ S, ∑ uv ∈ H.offDiag, if x ∈ Nset uv.1 ∧ x ∈ Nset uv.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ S, (H.filter (fun b => x ∈ Nset b)).offDiag.card :=
          Finset.sum_congr rfl fun x _ => by
            rw [← Finset.card_filter]; congr 1; ext ⟨u, v⟩
            simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
      _ = ∑ x ∈ S, degH x * (degH x - 1) :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.offDiag_card]
            dsimp only [degH]
            generalize (H.filter (fun b => x ∈ Nset b)).card = d
            cases d with
            | zero => simp
            | succ m =>
              simp only [Nat.add_sub_cancel]
              rw [Nat.mul_succ, Nat.add_sub_cancel]
  have hpair_ge : (η ^ 4 / 2) * (S.card : ℝ) ^ 3 ≤
      ∑ uv ∈ H.offDiag, ((Nset uv.1 ∩ Nset uv.2).card : ℝ) := by
    rw [← Nat.cast_sum, hpair_eq, Nat.cast_sum]
    have hsub_eq : ∑ x ∈ S, ((degH x * (degH x - 1) : ℕ) : ℝ) =
        ∑ x ∈ S, (degH x : ℝ) ^ 2 - ∑ x ∈ S, (degH x : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      set d := degH x
      cases d with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
    rw [hsub_eq]
    have hS2_le : (S.card : ℝ) ^ 2 ≤ (η ^ 4 / 2) * (S.card : ℝ) ^ 3 := by nlinarith
    linarith
  -- Pigeonhole over H.offDiag
  have hHod_ne : H.offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpair_ge
    have hpos : (0 : ℝ) < (η ^ 4 / 2) * (S.card : ℝ) ^ 3 := by positivity
    linarith
  have hHod_le : (H.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have h1 : H.offDiag.card ≤ H.card * H.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : H.card ≤ S.card := Finset.card_le_card hHS
    have h3 : H.offDiag.card ≤ S.card * S.card := h1.trans (Nat.mul_le_mul h2 h2)
    have h4 : (H.offDiag.card : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := Nat.cast_le.mpr h3
    simpa [sq] using h4
  have hex_uv : ∃ uv ∈ H.offDiag, (η ^ 4 / 2) * (S.card : ℝ) ≤ ((Nset uv.1 ∩ Nset uv.2).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hHod_ne hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hmul : (H.offDiag.card : ℝ) * ((η ^ 4 / 2) * (S.card : ℝ)) ≤
        (S.card : ℝ) ^ 2 * ((η ^ 4 / 2) * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hHod_le (by positivity)
    linarith
  obtain ⟨⟨u, v⟩, huv_mem, huv_card⟩ := hex_uv
  obtain ⟨huH, hvH, huv⟩ := Finset.mem_offDiag.mp huv_mem
  let T : Finset ℝ² := (Nset u ∩ Nset v).filter (fun x => x ∉ line[ℝ, u, v])
  refine ⟨u, huH, v, hvH, huv, T, ?_, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1).1
  · have hsplit : ((Nset u ∩ Nset v).filter (fun x => x ∈ line[ℝ, u, v])).card + T.card =
        (Nset u ∩ Nset v).card := by
      have hdisj : Disjoint ((Nset u ∩ Nset v).filter (fun x => x ∈ line[ℝ, u, v])) T :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, T]
      by_cases hx : x ∈ line[ℝ, u, v] <;> tauto
    have hline_le : ((Nset u ∩ Nset v).filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 := by
      have hsub : (Nset u ∩ Nset v).filter (fun x => x ∈ line[ℝ, u, v]) ⊆
          S.filter (fun x => x ∈ line[ℝ, u, v]) := fun x hx =>
        Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1).1,
            (Finset.mem_filter.mp hx).2⟩
      exact (Finset.card_le_card hsub).trans (card_line_le_four hNC huv)
    have hT_ge : ((Nset u ∩ Nset v).card : ℝ) - 4 ≤ (T.card : ℝ) := by
      have hnat : (Nset u ∩ Nset v).card ≤ T.card + 4 := by omega
      have hreal : ((Nset u ∩ Nset v).card : ℝ) ≤ (T.card : ℝ) + 4 := by exact_mod_cast hnat
      linarith
    nlinarith
  · intro x hx
    obtain ⟨hx_inter, hx_notL⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxNu, hxNv⟩ := Finset.mem_inter.mp hx_inter
    obtain ⟨_, hxu, hLu⟩ := Finset.mem_filter.mp hxNu
    obtain ⟨_, hxv, hLv⟩ := Finset.mem_filter.mp hxNv
    refine ⟨hxu, hxv, hLu, hLv, ?_⟩
    intro heq
    have hv_in : v ∈ line[ℝ, u, x] := by rw [heq]; exact left_mem_affineSpan_pair ℝ v x
    have hu_in : u ∈ line[ℝ, u, x] := left_mem_affineSpan_pair ℝ u x
    have hux_eq : line[ℝ, u, v] = line[ℝ, u, x] :=
      line_through hLu hu_in hv_in huv
    exact hx_notL (hux_eq ▸ right_mem_affineSpan_pair ℝ u x)


end OMA.R_Erdos101_R20_H2_R1_H2_R1_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos101_R20_H2_R1_H2_R1_H2_R1_H1Helper.two_center_pencil
