import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R8.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R8.H2.R3
-- Credit: @k-sandhu

open EuclideanGeometry
open scoped Classical

def mk4 (x0 x1 x2 x3 : ℝ²) : Fin 4 → ℝ²
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3

def mkPair (p : ℝ² × ℝ²) : Fin 2 → ℝ²
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2

def toF (t : ((ℝ² × ℝ²) × (ℝ² × ℝ²) × (ℝ² × ℝ²)) × (ℝ² × ℝ²)) : Fin 4 → Fin 2 → ℝ²
  | ⟨0, _⟩ => mkPair t.1.1
  | ⟨1, _⟩ => mkPair t.1.2.1
  | ⟨2, _⟩ => mkPair t.1.2.2
  | ⟨3, _⟩ => mkPair t.2

lemma mkPair_injective {p : ℝ² × ℝ²} (h : p.1 ≠ p.2) : Function.Injective (mkPair p) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [mkPair] at hij ⊢
  · exact absurd hij h
  · exact absurd hij.symm h

lemma toF_injective : Function.Injective toF := by
  intro t₁ t₂ h
  have h00 : t₁.1.1.1 = t₂.1.1.1 := congrFun (congrFun h 0) 0
  have h01 : t₁.1.1.2 = t₂.1.1.2 := congrFun (congrFun h 0) 1
  have h10 : t₁.1.2.1.1 = t₂.1.2.1.1 := congrFun (congrFun h 1) 0
  have h11 : t₁.1.2.1.2 = t₂.1.2.1.2 := congrFun (congrFun h 1) 1
  have h20 : t₁.1.2.2.1 = t₂.1.2.2.1 := congrFun (congrFun h 2) 0
  have h21 : t₁.1.2.2.2 = t₂.1.2.2.2 := congrFun (congrFun h 2) 1
  have h30 : t₁.2.1 = t₂.2.1 := congrFun (congrFun h 3) 0
  have h31 : t₁.2.2 = t₂.2.2 := congrFun (congrFun h 3) 1
  exact Prod.ext
    (Prod.ext (Prod.ext h00 h01) (Prod.ext (Prod.ext h10 h11) (Prod.ext h20 h21)))
    (Prod.ext h30 h31)

lemma double_coord {α β : Type*}
    (X : Finset α) (Y : Finset β) (S : Finset (α × β)) (hS : S ⊆ X ×ˢ Y)
    (c : ℕ) (hc : 0 < c) (hY : 2 * c ≤ Y.card)
    (hdens : X.card * Y.card ≤ c * S.card) :
    X.card * Y.card ^ 2 ≤
      (2 * c ^ 2) *
        ((X ×ˢ Y.offDiag).filter fun p => (p.1, p.2.1) ∈ S ∧ (p.1, p.2.2) ∈ S).card := by
  rcases Nat.eq_zero_or_pos X.card with hX0 | hX
  · simp [hX0]
  let deg : α → ℕ := fun x => (Y.filter (fun y => (x, y) ∈ S)).card
  have hS_sum : S.card = ∑ x ∈ X, deg x := by
    have h1 : S = (X ×ˢ Y).filter (fun p => p ∈ S) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun hp => ⟨hS hp, hp⟩, fun h => h.2⟩
    rw [h1, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [deg]
    rw [Finset.card_filter]
  let S2 := (X ×ˢ Y.offDiag).filter fun p => (p.1, p.2.1) ∈ S ∧ (p.1, p.2.2) ∈ S
  have hS2_sum : S2.card = ∑ x ∈ X, (Y.filter (fun y => (x, y) ∈ S)).offDiag.card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hsub : (Y.filter (fun y => (x, y) ∈ S)).offDiag =
        Y.offDiag.filter (fun yz => (x, yz.1) ∈ S ∧ (x, yz.2) ∈ S) := by
      ext ⟨y₁, y₂⟩
      simp only [Finset.mem_offDiag, Finset.mem_filter]
      tauto
    rw [hsub, Finset.card_filter]
  have hsum_sq : S2.card + S.card = ∑ x ∈ X, (deg x) ^ 2 := by
    rw [hS2_sum, hS_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [deg]
    rw [Finset.offDiag_card, sq]
    have hle : (Y.filter (fun y => (x, y) ∈ S)).card ≤
        (Y.filter (fun y => (x, y) ∈ S)).card * (Y.filter (fun y => (x, y) ∈ S)).card :=
      Nat.le_mul_self _
    omega
  have hCS : S.card ^ 2 ≤ X.card * (S2.card + S.card) := by
    rw [hsum_sq, hS_sum]
    exact sq_sum_le_card_mul_sum_sq (s := X) (f := deg)
  have h2X : 2 * X.card ≤ S.card := by nlinarith
  have hS2_lb : S.card ^ 2 ≤ 2 * X.card * S2.card := by nlinarith
  have hsq : X.card * (X.card * Y.card ^ 2) ≤ X.card * (2 * c ^ 2 * S2.card) := by
    have h1 : (X.card * Y.card) ^ 2 ≤ (c * S.card) ^ 2 := Nat.pow_le_pow_left hdens 2
    have h2 : c ^ 2 * S.card ^ 2 ≤ c ^ 2 * (2 * X.card * S2.card) :=
      Nat.mul_le_mul_left (c ^ 2) hS2_lb
    nlinarith
  exact Nat.le_of_mul_le_mul_left hsq hX

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R3.H1 := by
  intro d hd
  let c0 : ℕ := d
  let c1 : ℕ := 2 * c0 ^ 2
  let c2 : ℕ := 2 * c1 ^ 2
  let c3 : ℕ := 2 * c2 ^ 2
  let c4 : ℕ := 2 * c3 ^ 2
  have hc0 : 0 < c0 := hd
  have hc1 : 0 < c1 := by dsimp only [c1]; positivity
  have hc2 : 0 < c2 := by dsimp only [c2]; positivity
  have hc3 : 0 < c3 := by dsimp only [c3]; positivity
  have hc4 : 0 < c4 := by dsimp only [c4]; positivity
  refine ⟨c4, 2 * c3, hc4, ?_⟩
  intro B hB E hEB hdens
  have hY3 : 2 * c3 ≤ B.card := hB
  have hY2 : 2 * c2 ≤ B.card := by dsimp only [c3] at hY3; nlinarith
  have hY1 : 2 * c1 ≤ B.card := by dsimp only [c2] at hY2; nlinarith
  have hY0 : 2 * c0 ≤ B.card := by dsimp only [c1] at hY1; nlinarith
  let P2 := B ×ˢ B
  -- Step 0 -> Step 1 (double coordinate 0)
  let X0 := B ×ˢ B ×ˢ B
  let S0 := (X0 ×ˢ B).filter fun p => mk4 p.2 p.1.1 p.1.2.1 p.1.2.2 ∈ E
  have hE_le_S0 : E.card ≤ S0.card := by
    apply Finset.card_le_card_of_injOn (fun e => ((e 1, e 2, e 3), e 0))
    · intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hEB e he 1, Finset.mem_product.mpr ⟨hEB e he 2, hEB e he 3⟩⟩,
          hEB e he 0⟩, ?_⟩
      have heq : mk4 (e 0) (e 1) (e 2) (e 3) = e := by
        funext i; fin_cases i <;> rfl
      simpa [heq] using he
    · intro e₁ _ e₂ _ h
      dsimp only at h
      funext i
      fin_cases i
      · exact congrArg Prod.snd h
      · exact congrArg (fun p => p.1.1) h
      · exact congrArg (fun p => p.1.2.1) h
      · exact congrArg (fun p => p.1.2.2) h
  have hdens0 : X0.card * B.card ≤ c0 * S0.card := by
    have hcard : X0.card * B.card = B.card ^ 4 := by
      simp only [X0, Finset.card_product]; ring
    rw [hcard]
    exact hdens.trans (Nat.mul_le_mul_left c0 hE_le_S0)
  let T1 := (X0 ×ˢ B.offDiag).filter fun p => (p.1, p.2.1) ∈ S0 ∧ (p.1, p.2.2) ∈ S0
  have hT1 : X0.card * B.card ^ 2 ≤ c1 * T1.card := by
    convert double_coord X0 B S0 (Finset.filter_subset _ _) c0 hc0 hY0 hdens0
  -- Step 1 -> Step 2 (double coordinate 1)
  let X1 := P2 ×ˢ B ×ˢ B
  let S1 := (X1 ×ˢ B).filter fun p =>
    p.1.1.1 ≠ p.1.1.2 ∧ ∀ i0 : Fin 2, mk4 (mkPair p.1.1 i0) p.2 p.1.2.1 p.1.2.2 ∈ E
  have hT1_le_S1 : T1.card ≤ S1.card := by
    apply Finset.card_le_card_of_injOn (fun p => ((p.2, p.1.2.1, p.1.2.2), p.1.1))
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpX, hp1, hp2⟩
      rcases Finset.mem_product.mp hpX with ⟨hp0, hp_off⟩
      rcases Finset.mem_product.mp hp0 with ⟨hx1, hx23⟩
      rcases Finset.mem_product.mp hx23 with ⟨hx2, hx3⟩
      rcases Finset.mem_offDiag.mp hp_off with ⟨ha0, ha1, hne⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha0, ha1⟩,
          Finset.mem_product.mpr ⟨hx2, hx3⟩⟩, hx1⟩, hne, ?_⟩
      intro i0
      fin_cases i0
      · exact (Finset.mem_filter.mp hp1).2
      · exact (Finset.mem_filter.mp hp2).2
    · intro p₁ _ p₂ _ h
      dsimp only at h
      have ha : p₁.2 = p₂.2 := congrArg (fun q => q.1.1) h
      have hx1 : p₁.1.1 = p₂.1.1 := congrArg (fun q => q.2) h
      have hx2 : p₁.1.2.1 = p₂.1.2.1 := congrArg (fun q => q.1.2.1) h
      have hx3 : p₁.1.2.2 = p₂.1.2.2 := congrArg (fun q => q.1.2.2) h
      exact Prod.ext (Prod.ext hx1 (Prod.ext hx2 hx3)) ha
  have hdens1 : X1.card * B.card ≤ c1 * S1.card := by
    have hcard : X1.card * B.card = X0.card * B.card ^ 2 := by
      simp only [X1, X0, P2, Finset.card_product]; ring
    rw [hcard]
    exact hT1.trans (Nat.mul_le_mul_left c1 hT1_le_S1)
  let T2 := (X1 ×ˢ B.offDiag).filter fun p => (p.1, p.2.1) ∈ S1 ∧ (p.1, p.2.2) ∈ S1
  have hT2 : X1.card * B.card ^ 2 ≤ c2 * T2.card := by
    convert double_coord X1 B S1 (Finset.filter_subset _ _) c1 hc1 hY1 hdens1
  -- Step 2 -> Step 3 (double coordinate 2)
  let X2 := P2 ×ˢ P2 ×ˢ B
  let S2 := (X2 ×ˢ B).filter fun p =>
    p.1.1.1 ≠ p.1.1.2 ∧ p.1.2.1.1 ≠ p.1.2.1.2 ∧
    ∀ i0 i1 : Fin 2, mk4 (mkPair p.1.1 i0) (mkPair p.1.2.1 i1) p.2 p.1.2.2 ∈ E
  have hT2_le_S2 : T2.card ≤ S2.card := by
    apply Finset.card_le_card_of_injOn (fun p => ((p.1.1, p.2, p.1.2.2), p.1.2.1))
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpX, hp1, hp2⟩
      rcases Finset.mem_product.mp hpX with ⟨hp1', hp_off⟩
      rcases Finset.mem_product.mp hp1' with ⟨ha, hx23⟩
      rcases Finset.mem_product.mp hx23 with ⟨hx2, hx3⟩
      rcases Finset.mem_offDiag.mp hp_off with ⟨hb0, hb1, hneB⟩
      rcases (Finset.mem_filter.mp hp1).2 with ⟨hneA, hE1⟩
      rcases (Finset.mem_filter.mp hp2).2 with ⟨_, hE2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb0, hb1⟩, hx3⟩⟩,
          hx2⟩, hneA, hneB, ?_⟩
      intro i0 i1
      fin_cases i1
      · exact hE1 i0
      · exact hE2 i0
    · intro p₁ _ p₂ _ h
      dsimp only at h
      have ha : p₁.1.1 = p₂.1.1 := congrArg (fun q => q.1.1) h
      have hb : p₁.2 = p₂.2 := congrArg (fun q => q.1.2.1) h
      have hx2 : p₁.1.2.1 = p₂.1.2.1 := congrArg (fun q => q.2) h
      have hx3 : p₁.1.2.2 = p₂.1.2.2 := congrArg (fun q => q.1.2.2) h
      exact Prod.ext (Prod.ext ha (Prod.ext hx2 hx3)) hb
  have hdens2 : X2.card * B.card ≤ c2 * S2.card := by
    have hcard : X2.card * B.card = X1.card * B.card ^ 2 := by
      simp only [X2, X1, P2, Finset.card_product]; ring
    rw [hcard]
    exact hT2.trans (Nat.mul_le_mul_left c2 hT2_le_S2)
  let T3 := (X2 ×ˢ B.offDiag).filter fun p => (p.1, p.2.1) ∈ S2 ∧ (p.1, p.2.2) ∈ S2
  have hT3 : X2.card * B.card ^ 2 ≤ c3 * T3.card := by
    convert double_coord X2 B S2 (Finset.filter_subset _ _) c2 hc2 hY2 hdens2
  -- Step 3 -> Step 4 (double coordinate 3)
  let X3 := P2 ×ˢ P2 ×ˢ P2
  let S3 := (X3 ×ˢ B).filter fun p =>
    p.1.1.1 ≠ p.1.1.2 ∧ p.1.2.1.1 ≠ p.1.2.1.2 ∧ p.1.2.2.1 ≠ p.1.2.2.2 ∧
    ∀ i0 i1 i2 : Fin 2,
      mk4 (mkPair p.1.1 i0) (mkPair p.1.2.1 i1) (mkPair p.1.2.2 i2) p.2 ∈ E
  have hT3_le_S3 : T3.card ≤ S3.card := by
    apply Finset.card_le_card_of_injOn (fun p => ((p.1.1, p.1.2.1, p.2), p.1.2.2))
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpX, hp1, hp2⟩
      rcases Finset.mem_product.mp hpX with ⟨hp2', hp_off⟩
      rcases Finset.mem_product.mp hp2' with ⟨ha, hbx3⟩
      rcases Finset.mem_product.mp hbx3 with ⟨hb, hx3⟩
      rcases Finset.mem_offDiag.mp hp_off with ⟨hc0, hc1, hneC⟩
      rcases (Finset.mem_filter.mp hp1).2 with ⟨hneA, hneB, hE1⟩
      rcases (Finset.mem_filter.mp hp2).2 with ⟨_, _, hE2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨hc0, hc1⟩⟩⟩,
          hx3⟩, hneA, hneB, hneC, ?_⟩
      intro i0 i1 i2
      fin_cases i2
      · exact hE1 i0 i1
      · exact hE2 i0 i1
    · intro p₁ _ p₂ _ h
      dsimp only at h
      have ha : p₁.1.1 = p₂.1.1 := congrArg (fun q => q.1.1) h
      have hb : p₁.1.2.1 = p₂.1.2.1 := congrArg (fun q => q.1.2.1) h
      have hc : p₁.2 = p₂.2 := congrArg (fun q => q.1.2.2) h
      have hx3 : p₁.1.2.2 = p₂.1.2.2 := congrArg (fun q => q.2) h
      exact Prod.ext (Prod.ext ha (Prod.ext hb hx3)) hc
  have hdens3 : X3.card * B.card ≤ c3 * S3.card := by
    have hcard : X3.card * B.card = X2.card * B.card ^ 2 := by
      simp only [X3, X2, P2, Finset.card_product]; ring
    rw [hcard]
    exact hT3.trans (Nat.mul_le_mul_left c3 hT3_le_S3)
  let T4 := (X3 ×ˢ B.offDiag).filter fun p => (p.1, p.2.1) ∈ S3 ∧ (p.1, p.2.2) ∈ S3
  have hT4 : X3.card * B.card ^ 2 ≤ c4 * T4.card := by
    convert double_coord X3 B S3 (Finset.filter_subset _ _) c3 hc3 hY3 hdens3
  let F := T4.image toF
  refine ⟨F, ?_, ?_⟩
  · have hFcard : F.card = T4.card := Finset.card_image_of_injective T4 toF_injective
    have hcard8 : B.card ^ 8 = X3.card * B.card ^ 2 := by
      simp only [X3, P2, Finset.card_product]; ring
    rw [hcard8, hFcard]
    exact hT4
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
    rcases Finset.mem_filter.mp ht with ⟨htX, ht1, ht2⟩
    rcases Finset.mem_product.mp htX with ⟨_, ht_off⟩
    rcases Finset.mem_offDiag.mp ht_off with ⟨_, _, hneD⟩
    rcases (Finset.mem_filter.mp ht1).2 with ⟨hneA, hneB, hneC, hE1⟩
    rcases (Finset.mem_filter.mp ht2).2 with ⟨_, _, _, hE2⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact mkPair_injective hneA
      · exact mkPair_injective hneB
      · exact mkPair_injective hneC
      · exact mkPair_injective hneD
    · intro v
      have hfun : (fun i => toF t i (v i)) =
          mk4 (mkPair t.1.1 (v 0)) (mkPair t.1.2.1 (v 1))
            (mkPair t.1.2.2 (v 2)) (mkPair t.2 (v 3)) := by
        funext i
        fin_cases i <;> rfl
      rw [hfun]
      generalize hv3 : v 3 = j3
      fin_cases j3
      · exact hE1 (v 0) (v 1) (v 2)
      · exact hE2 (v 0) (v 1) (v 2)
