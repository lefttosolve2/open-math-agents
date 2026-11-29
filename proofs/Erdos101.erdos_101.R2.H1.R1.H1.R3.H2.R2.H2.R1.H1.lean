import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W14P_R2H1R1H1R3H2R2H2R1H1

open EuclideanGeometry Finset
open scoped Classical

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ {a, b}) (hq : q ∈ affineSpan ℝ {a, b}) :
    affineSpan ℝ {p, q} = affineSpan ℝ {a, b} := by
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have ht12 : t₁ ≠ t₂ := by rintro rfl; exact hpq (ht₁.symm.trans ht₂)
  have htne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht12.symm
  apply SetLike.coe_injective
  ext u
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨t₁ + s * (t₂ - t₁), ?_⟩
    rw [← ht₁, ← ht₂]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rintro ⟨t, rfl⟩
    refine ⟨(t - t₁) / (t₂ - t₁), ?_⟩
    rw [← ht₁, ← ht₂]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiv : (t - t₁) / (t₂ - t₁) * (t₂ - t₁) = t - t₁ := div_mul_cancel₀ _ htne
    linear_combination (b i - a i) * hdiv

private lemma card_sdiff_on_line_le_two {W B : Finset ℝ²} (hnc : NonCollinearFor 5 (W : Set ℝ²))
    (hBW : B ⊆ W) {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((W \ B).filter (· ∈ line[ℝ, a, b])).card ≤ 2 := by
  by_contra hgt
  push_neg at hgt
  have h3 : 3 ≤ ((W \ B).filter (· ∈ line[ℝ, a, b])).card := hgt
  obtain ⟨T3, hT3_sub, hT3_card⟩ := Finset.exists_subset_card_eq h3
  let T5 := insert a (insert b T3)
  have ha_not : a ∉ T3 := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hT3_sub h)).1).2 ha
  have hb_not : b ∉ T3 := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hT3_sub h)).1).2 hb
  have hT5_card : T5.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hb_not, hT3_card]
    intro h
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact hab rfl
    · exact ha_not h'
  have hT5_sub : (T5 : Set ℝ²) ⊆ (W : Set ℝ²) := by
    intro x hx
    simp only [Finset.mem_coe, T5, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx3
    · exact hBW ha
    · exact hBW hb
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hT3_sub hx3)).1).1
  have hT5_col : Collinear ℝ (T5 : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, fun x hx => ?_⟩
    have hxL : x ∈ line[ℝ, a, b] := by
      simp only [Finset.mem_coe, T5, Finset.mem_insert] at hx
      rcases hx with hxa | hxb | hx3
      · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
      · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
      · exact (Finset.mem_filter.mp (hT3_sub hx3)).2
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
    exact ⟨t, rfl⟩
  have hncard : (T5 : Set ℝ²).ncard = 5 := by rw [Set.ncard_coe_finset, hT5_card]
  exact hnc (T5 : Set ℝ²) hT5_sub T5.finite_toSet hncard hT5_col

theorem sol : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R1.H1 := by
  intro W B A hnc hBW hA
  have hchoice : ∀ L ∈ A, ∃ (P : Finset ((ℝ² × ℝ²) × ℝ²)),
      P ⊆ (B ×ˢ B) ×ˢ W ∧ P.card = 48 ∧
      ∀ x ∈ P, x.1.1 ≠ x.1.2 ∧ x.2 ∈ L ∧
        ∃ p ∈ (W \ B).filter (· ∈ line[ℝ, x.1.1, x.1.2]), p ≠ x.2 ∧ line[ℝ, p, x.2] = L := by
    intro L hLA
    obtain ⟨hL4, hBnot, p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hpcard,
      hp₁L, hp₂L, hp₃L, hp₄L,
      a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄,
      h16sub, h16card,
      hln₁, hp₁ab, hp₁cd, hln₂, hp₂ab, hp₂cd, hln₃, hp₃ab, hp₃cd, hln₄, hp₄ab, hp₄cd⟩ := hA L hLA
    obtain ⟨⟨u₀, _, v₀, _, huv₀, hL_eq⟩, _⟩ := hL4
    let ps : Fin 4 → ℝ² := ![p₁, p₂, p₃, p₄]
    have hps_set : Finset.univ.image ps = {p₁, p₂, p₃, p₄} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [ps]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hps_inj : Function.Injective ps := by
      intro i j hij
      have hcard_eq : (Finset.univ.image ps).card = (Finset.univ : Finset (Fin 4)).card := by
        rw [hps_set, hpcard, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_image_iff.mp hcard_eq) (Finset.mem_univ i) (Finset.mem_univ j) hij
    let bs : Fin 16 → ℝ² := ![a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄]
    have hbs_set : Finset.univ.image bs = {a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [bs]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨9, rfl⟩
        · exact ⟨10, rfl⟩
        · exact ⟨11, rfl⟩
        · exact ⟨12, rfl⟩
        · exact ⟨13, rfl⟩
        · exact ⟨14, rfl⟩
        · exact ⟨15, rfl⟩
    have hbs_inj : Function.Injective bs := by
      intro i j hij
      have hcard_eq : (Finset.univ.image bs).card = (Finset.univ : Finset (Fin 16)).card := by
        rw [hbs_set, h16card, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_image_iff.mp hcard_eq) (Finset.mem_univ i) (Finset.mem_univ j) hij
    let pairOf : Fin 4 → Fin 4 → ℝ² × ℝ²
      | 0, 0 => (a₁, b₁) | 0, 1 => (b₁, a₁) | 0, 2 => (c₁, d₁) | 0, 3 => (d₁, c₁)
      | 1, 0 => (a₂, b₂) | 1, 1 => (b₂, a₂) | 1, 2 => (c₂, d₂) | 1, 3 => (d₂, c₂)
      | 2, 0 => (a₃, b₃) | 2, 1 => (b₃, a₃) | 2, 2 => (c₃, d₃) | 2, 3 => (d₃, c₃)
      | 3, 0 => (a₄, b₄) | 3, 1 => (b₄, a₄) | 3, 2 => (c₄, d₄) | 3, 3 => (d₄, c₄)
    let idxPair : Fin 4 → Fin 4 → Fin 16 × Fin 16
      | 0, 0 => (0, 1)   | 0, 1 => (1, 0)   | 0, 2 => (2, 3)   | 0, 3 => (3, 2)
      | 1, 0 => (4, 5)   | 1, 1 => (5, 4)   | 1, 2 => (6, 7)   | 1, 3 => (7, 6)
      | 2, 0 => (8, 9)   | 2, 1 => (9, 8)   | 2, 2 => (10, 11) | 2, 3 => (11, 10)
      | 3, 0 => (12, 13) | 3, 1 => (13, 12) | 3, 2 => (14, 15) | 3, 3 => (15, 14)
    have hpair_bs : ∀ i k : Fin 4, pairOf i k = (bs (idxPair i k).1, bs (idxPair i k).2) := by
      intro i k; fin_cases i <;> fin_cases k <;> rfl
    have hidx_inj : Function.Injective (fun ik : Fin 4 × Fin 4 => idxPair ik.1 ik.2) := by
      decide
    have hidx_ne : ∀ i k : Fin 4, (idxPair i k).1 ≠ (idxPair i k).2 := by
      decide
    let dom := (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter (fun t => t.1 ≠ t.2.1)
    have hdom_card : dom.card = 48 := by decide
    let φ : Fin 4 × Fin 4 × Fin 4 → (ℝ² × ℝ²) × ℝ² := fun t => (pairOf t.1 t.2.2, ps t.2.1)
    have hφ_inj : Function.Injective φ := by
      intro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
      simp only [φ, Prod.mk.injEq, hpair_bs] at h
      have hj : j₁ = j₂ := hps_inj h.2
      have h1 : (idxPair i₁ k₁).1 = (idxPair i₂ k₂).1 := hbs_inj h.1.1
      have h2 : (idxPair i₁ k₁).2 = (idxPair i₂ k₂).2 := hbs_inj h.1.2
      have hpair_eq : (fun ik : Fin 4 × Fin 4 => idxPair ik.1 ik.2) (i₁, k₁)
          = (fun ik : Fin 4 × Fin 4 => idxPair ik.1 ik.2) (i₂, k₂) := Prod.ext h1 h2
      have hik : (i₁, k₁) = (i₂, k₂) := hidx_inj hpair_eq
      simp only [Prod.mk.injEq] at hik
      exact Prod.ext hik.1 (Prod.ext hj hik.2)
    refine ⟨dom.image φ, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨i, j, k⟩, _, rfl⟩ := Finset.mem_image.mp hx
      simp only [φ, hpair_bs, Finset.mem_product]
      have hbs_mem : ∀ r : Fin 16, bs r ∈ B := fun r =>
        h16sub (by rw [← hbs_set]; exact Finset.mem_image_of_mem bs (Finset.mem_univ r))
      have hps_W : ∀ r : Fin 4, ps r ∈ W := fun r => by
        fin_cases r
        · exact (Finset.mem_sdiff.mp hp₁).1
        · exact (Finset.mem_sdiff.mp hp₂).1
        · exact (Finset.mem_sdiff.mp hp₃).1
        · exact (Finset.mem_sdiff.mp hp₄).1
      exact ⟨⟨hbs_mem _, hbs_mem _⟩, hps_W j⟩
    · rw [Finset.card_image_of_injective _ hφ_inj, hdom_card]
    · intro x hx
      obtain ⟨⟨i, j, k⟩, hdom, rfl⟩ := Finset.mem_image.mp hx
      have hij : i ≠ j := (Finset.mem_filter.mp hdom).2
      simp only [φ]
      have hne_ab : (pairOf i k).1 ≠ (pairOf i k).2 := by
        rw [hpair_bs]; exact fun h => hidx_ne i k (hbs_inj h)
      have hps_L : ∀ r : Fin 4, ps r ∈ L := fun r => by
        fin_cases r <;> assumption
      have hps_WB : ∀ r : Fin 4, ps r ∈ W \ B := fun r => by
        fin_cases r <;> assumption
      have hpi_on : ps i ∈ line[ℝ, (pairOf i k).1, (pairOf i k).2] := by
        fin_cases i <;> fin_cases k <;> simp only [pairOf, ps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        all_goals first | exact hp₁ab | exact hp₁cd | exact hp₂ab | exact hp₂cd | exact hp₃ab | exact hp₃cd | exact hp₄ab | exact hp₄cd | (rw [Set.pair_comm]; assumption)
      have hpij : ps i ≠ ps j := fun h => hij (hps_inj h)
      refine ⟨hne_ab, hps_L j, ps i, Finset.mem_filter.mpr ⟨hps_WB i, hpi_on⟩, hpij, ?_⟩
      rw [← hL_eq]
      exact affineSpan_pair_eq_of_mem huv₀ hpij (hL_eq ▸ hps_L i) (hL_eq ▸ hps_L j)
  choose P hP_sub hP_card hP_prop using hchoice
  have hsum_eq : ∑ L ∈ A.attach, (P L.1 L.2).card
      = ∑ x ∈ (B ×ˢ B) ×ˢ W, (A.attach.filter (fun L => x ∈ P L.1 L.2)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro L _
    rw [← Finset.sum_filter]
    have hfilt : (((B ×ˢ B) ×ˢ W).filter (fun x => x ∈ P L.1 L.2)) = P L.1 L.2 := by
      ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hP_sub L.1 L.2 hx
    rw [hfilt]
  have hlhs : ∑ L ∈ A.attach, (P L.1 L.2).card = 48 * A.card := by
    calc ∑ L ∈ A.attach, (P L.1 L.2).card = ∑ _L ∈ A.attach, 48 := Finset.sum_congr rfl fun L _ => hP_card L.1 L.2
      _ = 48 * A.card := by simp [mul_comm]
  have hrhs_le : ∀ x ∈ (B ×ˢ B) ×ˢ W, (A.attach.filter (fun L => x ∈ P L.1 L.2)).card ≤ 2 := by
    intro x hx
    set F := A.attach.filter (fun L => x ∈ P L.1 L.2)
    by_cases hF0 : F.card = 0
    · omega
    obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hF0)
    have hx_ne : x.1.1 ≠ x.1.2 := (hP_prop L₀.1 L₀.2 x (Finset.mem_filter.mp hL₀).2).1
    have hx1B : x.1.1 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp hx).1).1
    have hx2B : x.1.2 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp hx).1).2
    let Q := (W \ B).filter (· ∈ line[ℝ, x.1.1, x.1.2])
    have hQ_le : Q.card ≤ 2 := card_sdiff_on_line_le_two hnc hBW hx1B hx2B hx_ne
    have hmap : ∀ L ∈ F, ∃ p ∈ Q, line[ℝ, p, x.2] = L.1 := fun L hL => by
      obtain ⟨_, _, p, hpQ, _, hline⟩ := hP_prop L.1 L.2 x (Finset.mem_filter.mp hL).2
      exact ⟨p, hpQ, hline⟩
    choose g hgQ hgL using hmap
    have hF_le_Q : F.card ≤ Q.card :=
      Finset.card_le_card_of_injOn (fun L => if h : L ∈ F then g L h else 0)
        (fun L hL => by
          have hL' : L ∈ F := Finset.mem_coe.mp hL
          simp only [Finset.mem_coe, dif_pos hL']
          exact hgQ L hL')
        (fun L₁ h₁ L₂ h₂ heq => by
          have h₁' : L₁ ∈ F := Finset.mem_coe.mp h₁
          have h₂' : L₂ ∈ F := Finset.mem_coe.mp h₂
          dsimp only at heq
          rw [dif_pos h₁', dif_pos h₂'] at heq
          apply Subtype.ext
          rw [← hgL L₁ h₁', ← hgL L₂ h₂', heq])
    exact hF_le_Q.trans hQ_le
  have hrhs : ∑ x ∈ (B ×ˢ B) ×ˢ W, (A.attach.filter (fun L => x ∈ P L.1 L.2)).card
      ≤ 2 * (B.card ^ 2 * W.card) := by
    calc ∑ x ∈ (B ×ˢ B) ×ˢ W, (A.attach.filter (fun L => x ∈ P L.1 L.2)).card
        ≤ ∑ _x ∈ (B ×ˢ B) ×ˢ W, 2 := Finset.sum_le_sum hrhs_le
      _ = 2 * ((B ×ˢ B) ×ˢ W).card := by simp [mul_comm]
      _ = 2 * (B.card ^ 2 * W.card) := by simp [Finset.card_product, sq]
  omega

end W14P_R2H1R1H1R3H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R1.H1 :=
  W14P_R2H1R1H1R3H2R2H2R1H1.sol
