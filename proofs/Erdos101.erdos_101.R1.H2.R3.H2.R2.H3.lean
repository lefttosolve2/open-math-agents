import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2

-- Problem: Erdos101.erdos_101.R1.H2.R3.H2.R2.H3
-- Credit: @mijuny

namespace Aux_46545_H3

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.card_union_of_disjoint (s := s.filter p) (t := s.filter (fun x => ¬ p x))
    (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))
  rw [← h]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

private lemma exists_core (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (t : ℝ) (ht : 0 ≤ t) :
    ∃ B ⊆ A,
      (A.card : ℝ) - t * (V.card : ℝ) ≤ (B.card : ℝ) ∧
      ∀ p ∈ V.filter (fun p => ∃ L ∈ B, p ∈ L), t ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
  let Act : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun X => V.filter (fun p => ∃ L ∈ X, p ∈ L)
  let phi : Finset (AffineSubspace ℝ ℝ²) → ℝ :=
    fun X => (X.card : ℝ) - t * ((Act X).card : ℝ)
  have hne : A.powerset.Nonempty := ⟨A, Finset.mem_powerset_self A⟩
  obtain ⟨B, hBmem, hmax⟩ := Finset.exists_max_image A.powerset phi hne
  have hBsub : B ⊆ A := Finset.mem_powerset.mp hBmem
  have hphiA_le : phi A ≤ phi B := hmax A (Finset.mem_powerset_self A)
  have hActA_le : ((Act A).card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ V)
  have hBcard : (A.card : ℝ) - t * (V.card : ℝ) ≤ (B.card : ℝ) := by
    have h1 : phi B ≤ (B.card : ℝ) := by
      dsimp only [phi]
      have hnn : (0 : ℝ) ≤ ((Act B).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : t * ((Act A).card : ℝ) ≤ t * (V.card : ℝ) :=
      mul_le_mul_of_nonneg_left hActA_le ht
    dsimp only [phi] at hphiA_le
    linarith
  refine ⟨B, hBsub, hBcard, ?_⟩
  intro p hp
  by_contra hlt
  have hlt' : ((B.filter (fun L => p ∈ L)).card : ℝ) < t := lt_of_not_ge hlt
  let B' := B.filter (fun L => p ∉ L)
  have hB'sub : B' ⊆ B := Finset.filter_subset _ _
  have hB'mem : B' ∈ A.powerset := Finset.mem_powerset.mpr (hB'sub.trans hBsub)
  have hphiB' : phi B' ≤ phi B := hmax B' hB'mem
  have hcard_eq : ((B.filter (fun L => p ∈ L)).card : ℝ) + (B'.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast card_filter_add_not B (fun L => p ∈ L)
  have hActB'_sub : Act B' ⊆ (Act B).erase p := by
    intro q hq
    obtain ⟨hqV, L, hLB', hqL⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqV, L, hB'sub hLB', hqL⟩⟩
    rintro rfl
    exact (Finset.mem_filter.mp hLB').2 hqL
  have hAct_lt : ((Act B').card : ℝ) + 1 ≤ ((Act B).card : ℝ) := by
    have h1 := Finset.card_le_card hActB'_sub
    have h2 : ((Act B).erase p).card + 1 = (Act B).card := Finset.card_erase_add_one hp
    exact_mod_cast (show (Act B').card + 1 ≤ (Act B).card by omega)
  dsimp only [phi] at hphiB'
  nlinarith

private lemma pigeonhole_fiber {α β : Type*} [DecidableEq β]
    (A : Finset α) (K : Finset β) (hKne : K.Nonempty) (f : α → β)
    (hf : ∀ a ∈ A, f a ∈ K) :
    ∃ b ∈ K, A.card ≤ K.card * (A.filter (fun a => f a = b)).card := by
  obtain ⟨b₀, hb₀K, hmax⟩ := Finset.exists_max_image K
    (fun b => (A.filter (fun a => f a = b)).card) hKne
  refine ⟨b₀, hb₀K, ?_⟩
  have hsum : A.card = ∑ b ∈ K, (A.filter (fun a => f a = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ha => ⟨f a, hf a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    · intro b1 _ b2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsum]
  calc ∑ b ∈ K, (A.filter (fun a => f a = b)).card
      ≤ ∑ _b ∈ K, (A.filter (fun a => f a = b₀)).card := Finset.sum_le_sum hmax
    _ = K.card * (A.filter (fun a => f a = b₀)).card := by simp

end Aux_46545_H3

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2.H3 := by
  intro d n hd ρ hρ S V0 V1 V2 V3 hSn hSne hV0 hV1 hV2 hV3 _h01 _h02 _h03 _h12 _h13 _h23
    C hCd hCcov A hAdense hArain
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨Gdef, hGdefC, _⟩ := hCcov s₀ hs₀
  have hCne : C.Nonempty := ⟨Gdef, hGdefC⟩
  let g : ℝ² → MvPolynomial (Fin 2) ℝ := fun p =>
    if h : ∃ G ∈ C, eval (fun i => p i) G = 0 then Classical.choose h else Gdef
  have hgC : ∀ p ∈ S, g p ∈ C ∧ eval (fun i => p i) (g p) = 0 := by
    intro p hp
    have h := hCcov p hp
    dsimp only [g]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let pick : Finset ℝ² → AffineSubspace ℝ ℝ² → ℝ² := fun Vi L =>
    if h : ∃ p ∈ Vi, p ∈ L then Classical.choose h else s₀
  have hpick : ∀ (Vi : Finset ℝ²) (L : AffineSubspace ℝ ℝ²),
      (Vi.filter (fun p => p ∈ L)).card = 1 →
      pick Vi L ∈ Vi ∧ pick Vi L ∈ L := by
    intro Vi L h1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hp' : p ∈ Vi.filter (fun q => q ∈ L) := by rw [hp]; simp
    have hex : ∃ q ∈ Vi, q ∈ L := ⟨p, (Finset.mem_filter.mp hp').1, (Finset.mem_filter.mp hp').2⟩
    dsimp only [pick]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let C4 := C ×ˢ (C ×ˢ (C ×ˢ C))
  have hC4ne : C4.Nonempty := hCne.product (hCne.product (hCne.product hCne))
  have hC4card : C4.card ≤ d ^ 4 := by
    have h1 : C4.card = C.card * (C.card * (C.card * C.card)) := by
      simp only [C4, Finset.card_product]
    rw [h1]
    have h2 : C.card ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left hCd 4
    linarith [show C.card * (C.card * (C.card * C.card)) = C.card ^ 4 by ring]
  let tag : AffineSubspace ℝ ℝ² →
      MvPolynomial (Fin 2) ℝ × (MvPolynomial (Fin 2) ℝ × (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ)) :=
    fun L => (g (pick V0 L), (g (pick V1 L), (g (pick V2 L), g (pick V3 L))))
  have htag : ∀ L ∈ A, tag L ∈ C4 := by
    intro L hL
    have h0 := hpick V0 L (hArain L hL).2.1
    have h1 := hpick V1 L (hArain L hL).2.2.1
    have h2 := hpick V2 L (hArain L hL).2.2.2.1
    have h3 := hpick V3 L (hArain L hL).2.2.2.2
    exact Finset.mem_product.mpr ⟨(hgC _ (hV0 h0.1)).1,
      Finset.mem_product.mpr ⟨(hgC _ (hV1 h1.1)).1,
      Finset.mem_product.mpr ⟨(hgC _ (hV2 h2.1)).1, (hgC _ (hV3 h3.1)).1⟩⟩⟩
  obtain ⟨⟨G0, G1, G2, G3⟩, hGC4, hfib⟩ := Aux_46545_H3.pigeonhole_fiber A C4 hC4ne tag htag
  have hG0C : G0 ∈ C := (Finset.mem_product.mp hGC4).1
  have hG1C : G1 ∈ C := (Finset.mem_product.mp (Finset.mem_product.mp hGC4).2).1
  have hG2C : G2 ∈ C := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hGC4).2).2).1
  have hG3C : G3 ∈ C := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hGC4).2).2).2
  let A1 := A.filter (fun L => tag L = (G0, G1, G2, G3))
  have hA1sub : A1 ⊆ A := Finset.filter_subset _ _
  have hA1card_nat : A.card ≤ d ^ 4 * A1.card := hfib.trans (Nat.mul_le_mul_right _ hC4card)
  have hd4_pos : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
  have hA1dense : (ρ / (d : ℝ) ^ 4) * (n : ℝ) ^ 2 ≤ (A1.card : ℝ) := by
    have hR : (A.card : ℝ) ≤ (d : ℝ) ^ 4 * (A1.card : ℝ) := by exact_mod_cast hA1card_nat
    have hle : ρ * (n : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 * (A1.card : ℝ) := hAdense.trans hR
    rw [div_mul_eq_mul_div, div_le_iff₀ hd4_pos]
    linarith
  let V0' := V0.filter (fun p => eval (fun i => p i) G0 = 0)
  let V1' := V1.filter (fun p => eval (fun i => p i) G1 = 0)
  let V2' := V2.filter (fun p => eval (fun i => p i) G2 = 0)
  let V3' := V3.filter (fun p => eval (fun i => p i) G3 = 0)
  let V' := V0' ∪ V1' ∪ V2' ∪ V3'
  have hV'S : V' ⊆ S := by
    intro p hp
    simp only [V', V0', V1', V2', V3', Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with ((h | h) | h) | h
    · exact hV0 h.1
    · exact hV1 h.1
    · exact hV2 h.1
    · exact hV3 h.1
  have hV'n : (V'.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card hV'S).trans hSn
  let thresh : ℝ := (ρ / (16 * (d : ℝ) ^ 4)) * (n : ℝ)
  have hthresh_nn : 0 ≤ thresh := by positivity
  obtain ⟨B, hBA1, hBcard0, hBdeg0⟩ := Aux_46545_H3.exists_core V' A1 thresh hthresh_nn
  have hBcard : (ρ / (2 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    have h1 : thresh * (V'.card : ℝ) ≤ thresh * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hV'n hthresh_nn
    have h2 : thresh * (n : ℝ) = (ρ / (16 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 := by
      dsimp only [thresh]; ring
    have h3 : (ρ / (d : ℝ) ^ 4) * (n : ℝ) ^ 2 - (ρ / (16 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 =
        (15 / 16) * ((ρ / (d : ℝ) ^ 4) * (n : ℝ) ^ 2) := by ring
    have h4 : (ρ / (2 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 =
        (1 / 2) * ((ρ / (d : ℝ) ^ 4) * (n : ℝ) ^ 2) := by ring
    have hnn : 0 ≤ (ρ / (d : ℝ) ^ 4) * (n : ℝ) ^ 2 := by positivity
    linarith
  let U0 := V0'.filter (fun p => ∃ L ∈ B, p ∈ L)
  let U1 := V1'.filter (fun p => ∃ L ∈ B, p ∈ L)
  let U2 := V2'.filter (fun p => ∃ L ∈ B, p ∈ L)
  let U3 := V3'.filter (fun p => ∃ L ∈ B, p ∈ L)
  have hUunion : U0 ∪ U1 ∪ U2 ∪ U3 = V'.filter (fun p => ∃ L ∈ B, p ∈ L) := by
    ext p
    simp only [U0, U1, U2, U3, V', Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨h, hex⟩ | ⟨h, hex⟩) | ⟨h, hex⟩) | ⟨h, hex⟩)
      · exact ⟨Or.inl (Or.inl (Or.inl h)), hex⟩
      · exact ⟨Or.inl (Or.inl (Or.inr h)), hex⟩
      · exact ⟨Or.inl (Or.inr h), hex⟩
      · exact ⟨Or.inr h, hex⟩
    · rintro ⟨(((h | h) | h) | h), hex⟩
      · exact Or.inl (Or.inl (Or.inl ⟨h, hex⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hex⟩))
      · exact Or.inl (Or.inr ⟨h, hex⟩)
      · exact Or.inr ⟨h, hex⟩
  have hU_eq_V : ∀ (Vi : Finset ℝ²) (Gi : MvPolynomial (Fin 2) ℝ)
      (hViS : Vi ⊆ S) (L : AffineSubspace ℝ ℝ²),
      L ∈ B → (Vi.filter (fun p => p ∈ L)).card = 1 → g (pick Vi L) = Gi →
      ((Vi.filter (fun p => eval (fun i => p i) Gi = 0)).filter (fun p => ∃ L' ∈ B, p ∈ L')).filter
        (fun p => p ∈ L) = Vi.filter (fun p => p ∈ L) := by
    intro Vi Gi hViS L hLB hcard1 htagi
    have hp := hpick Vi L hcard1
    have hpeval : eval (fun i => (pick Vi L) i) Gi = 0 := by
      rw [← htagi]
      exact (hgC (pick Vi L) (hViS hp.1)).2
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
    have hp_eq_q : pick Vi L = q := by
      have hm : pick Vi L ∈ Vi.filter (fun p => p ∈ L) := Finset.mem_filter.mpr hp
      rw [hq] at hm
      exact Finset.mem_singleton.mp hm
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hpV, _⟩, _⟩, hpL⟩
      exact ⟨hpV, hpL⟩
    · rintro ⟨hpV, hpL⟩
      have hp_eq : p = pick Vi L := by
        have hm : p ∈ Vi.filter (fun r => r ∈ L) := Finset.mem_filter.mpr ⟨hpV, hpL⟩
        rw [hq] at hm
        exact (Finset.mem_singleton.mp hm).trans hp_eq_q.symm
      exact ⟨⟨⟨hpV, hp_eq ▸ hpeval⟩, ⟨L, hLB, hpL⟩⟩, hpL⟩
  refine ⟨G0, hG0C, G1, hG1C, G2, hG2C, G3, hG3C,
    U0, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    U1, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    U2, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    U3, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
    fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
    fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
    fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
    B, hBA1.trans hA1sub, hBcard, ?_, ?_⟩
  · intro L hLB
    have hLA1 := hBA1 hLB
    have hLA := hA1sub hLA1
    have htagL : tag L = (G0, G1, G2, G3) := (Finset.mem_filter.mp hLA1).2
    have ht0 : g (pick V0 L) = G0 := congrArg Prod.fst htagL
    have ht1 : g (pick V1 L) = G1 := congrArg (fun x => x.2.1) htagL
    have ht2 : g (pick V2 L) = G2 := congrArg (fun x => x.2.2.1) htagL
    have ht3 : g (pick V3 L) = G3 := congrArg (fun x => x.2.2.2) htagL
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show U0.filter (fun p => p ∈ L) = V0.filter (fun p => p ∈ L) from
        hU_eq_V V0 G0 hV0 L hLB (hArain L hLA).2.1 ht0]
      exact (hArain L hLA).2.1
    · rw [show U1.filter (fun p => p ∈ L) = V1.filter (fun p => p ∈ L) from
        hU_eq_V V1 G1 hV1 L hLB (hArain L hLA).2.2.1 ht1]
      exact (hArain L hLA).2.2.1
    · rw [show U2.filter (fun p => p ∈ L) = V2.filter (fun p => p ∈ L) from
        hU_eq_V V2 G2 hV2 L hLB (hArain L hLA).2.2.2.1 ht2]
      exact (hArain L hLA).2.2.2.1
    · rw [show U3.filter (fun p => p ∈ L) = V3.filter (fun p => p ∈ L) from
        hU_eq_V V3 G3 hV3 L hLB (hArain L hLA).2.2.2.2 ht3]
      exact (hArain L hLA).2.2.2.2
  · intro p hp
    rw [hUunion] at hp
    exact hBdeg0 p hp
