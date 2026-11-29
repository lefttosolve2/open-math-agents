import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R3

/-!
# Four-coloring rainbow partition extraction for four-point lines

Given a finite point set `W ⊆ ℝ²` and a family `Lob` of four-point lines of `W`, consider a
uniformly random coloring `c : ↥W → Fin 4`. For any fixed four-point line `L ∈ Lob`, all four points
of `L ∩ W` receive distinct colors `{0, 1, 2, 3}` in exactly `4! * 4 ^ (|W| - 4) ≥ 4 ^ (|W| - 4)`
colorings (fix a bijection between `L ∩ W` and `Fin 4` and vary the coloring arbitrarily on `W \ L`).
Double counting shows some coloring captures at least `|Lob| / 256` rainbow lines.
-/

open EuclideanGeometry Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R3.H1 := by
  intro δ hδ _ W Lob hLob hDense
  let part (c : ↥W → Fin 4) (i : Fin 4) : Finset ℝ² :=
    W.filter (fun p => ∃ h : p ∈ W, c ⟨p, h⟩ = i)
  have hpart_union : ∀ c : ↥W → Fin 4, part c 0 ∪ part c 1 ∪ part c 2 ∪ part c 3 = W := by
    intro c
    ext p
    simp only [Finset.mem_union, part, Finset.mem_filter]
    constructor
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hi : c ⟨p, hp⟩ = 0 ∨ c ⟨p, hp⟩ = 1 ∨ c ⟨p, hp⟩ = 2 ∨ c ⟨p, hp⟩ = 3 := by
        have hlt : (c ⟨p, hp⟩).1 < 4 := (c ⟨p, hp⟩).2
        simp only [Fin.ext_iff]
        change (c ⟨p, hp⟩).1 = 0 ∨ (c ⟨p, hp⟩).1 = 1 ∨ (c ⟨p, hp⟩).1 = 2 ∨ (c ⟨p, hp⟩).1 = 3
        omega
      rcases hi with hi | hi | hi | hi
      · exact Or.inl (Or.inl (Or.inl ⟨hp, hp, hi⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hp, hp, hi⟩))
      · exact Or.inl (Or.inr ⟨hp, hp, hi⟩)
      · exact Or.inr ⟨hp, hp, hi⟩
  have hpart_disj : ∀ c : ↥W → Fin 4, ∀ i j : Fin 4, i ≠ j → Disjoint (part c i) (part c j) := by
    intro c i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨hp, _, hci⟩ := Finset.mem_filter.mp hpi
    obtain ⟨_, _, hcj⟩ := Finset.mem_filter.mp hpj
    rw [hci] at hcj
    exact hij hcj
  let good (c : ↥W → Fin 4) : Finset (AffineSubspace ℝ ℝ²) :=
    Lob.filter (fun L => ∀ i : Fin 4, ((part c i).filter (fun p => p ∈ L)).card = 1)
  have hline_count : ∀ L ∈ Lob,
      4 ^ W.card ≤ 256 * (Finset.univ.filter (fun c : ↥W → Fin 4 => L ∈ good c)).card := by
    intro L hL
    let S : Finset ℝ² := W.filter (fun p => p ∈ L)
    have hSW : S ⊆ W := Finset.filter_subset _ _
    have hS4 : S.card = 4 := OMA.R_Erdos101_erdos_101_R7.four_points (hLob L hL)
    let Rest : Finset ℝ² := W \ S
    have hRest : Rest.card + 4 = W.card := by
      have hunion : Rest ∪ S = W := Finset.sdiff_union_of_subset hSW
      have hdisjRS : Disjoint Rest S := Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
      have hcard : Rest.card + S.card = W.card := by
        rw [← Finset.card_union_of_disjoint hdisjRS, hunion]
      omega
    let eS : ↥S ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hS4])
    let extC (g : ↥Rest → Fin 4) : ↥W → Fin 4 := fun x =>
      if h : x.1 ∈ S then eS ⟨x.1, h⟩ else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩
    have hext_inj : Function.Injective extC := by
      intro g₁ g₂ hEq
      ext x
      have hx := congrFun hEq ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
      dsimp only [extC] at hx
      rw [dif_neg (Finset.mem_sdiff.mp x.2).2, dif_neg (Finset.mem_sdiff.mp x.2).2] at hx
      exact congrArg Fin.val hx
    have hext_good : ∀ g : ↥Rest → Fin 4, L ∈ good (extC g) := by
      intro g
      refine Finset.mem_filter.mpr ⟨hL, fun i => ?_⟩
      let p₀ : ℝ² := (eS.symm i).1
      have hp₀S : p₀ ∈ S := (eS.symm i).2
      have hp₀W : p₀ ∈ W := (Finset.mem_filter.mp hp₀S).1
      have hp₀L : p₀ ∈ L := (Finset.mem_filter.mp hp₀S).2
      have hflt : (part (extC g) i).filter (fun p => p ∈ L) = {p₀} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton, part]
        constructor
        · rintro ⟨⟨hpW, _, hci⟩, hpL⟩
          have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpW, hpL⟩
          dsimp only [extC] at hci
          rw [dif_pos hpS] at hci
          have heq : (⟨p, hpS⟩ : ↥S) = eS.symm i := eS.injective (by simpa using hci)
          exact congrArg Subtype.val heq
        · intro hp0
          subst hp0
          refine ⟨⟨hp₀W, hp₀W, ?_⟩, hp₀L⟩
          dsimp only [extC]
          rw [dif_pos hp₀S]
          exact eS.apply_symm_apply i
      rw [hflt, Finset.card_singleton]
    have hcard_le : (Finset.univ : Finset (↥Rest → Fin 4)).card ≤
        (Finset.univ.filter (fun c : ↥W → Fin 4 => L ∈ good c)).card := by
      refine Finset.card_le_card_of_injOn extC ?_ ?_
      · intro g _
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_good g⟩)
      · intro g₁ _ g₂ _ hEq
        exact hext_inj hEq
    have huniv_card : (Finset.univ : Finset (↥Rest → Fin 4)).card = 4 ^ Rest.card := by
      simp [Fintype.card_fin]
    have hpow : 4 ^ W.card = 256 * 4 ^ Rest.card := by
      rw [← hRest, pow_add]
      norm_num
      ring
    rw [hpow]
    exact Nat.mul_le_mul_left 256 (huniv_card ▸ hcard_le)
  have hsum_eq : ∑ c : ↥W → Fin 4, (good c).card =
      ∑ L ∈ Lob, (Finset.univ.filter (fun c : ↥W → Fin 4 => L ∈ good c)).card := by
    calc ∑ c : ↥W → Fin 4, (good c).card
        = ∑ c : ↥W → Fin 4, ∑ L ∈ Lob,
            if ∀ i : Fin 4, ((part c i).filter (fun p => p ∈ L)).card = 1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [good, Finset.card_filter]
      _ = ∑ L ∈ Lob, ∑ c : ↥W → Fin 4,
            if ∀ i : Fin 4, ((part c i).filter (fun p => p ∈ L)).card = 1 then 1 else 0 := Finset.sum_comm
      _ = ∑ L ∈ Lob, (Finset.univ.filter (fun c : ↥W → Fin 4 => L ∈ good c)).card := by
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hmem : L ∈ good c ↔ ∀ i : Fin 4, ((part c i).filter (fun p => p ∈ L)).card = 1 := by
              simp [good, hL]
            simp [hmem]
  have htotal_nat : Lob.card * 4 ^ W.card ≤ 256 * ∑ c : ↥W → Fin 4, (good c).card := by
    calc Lob.card * 4 ^ W.card
        = ∑ _L ∈ Lob, 4 ^ W.card := by simp
      _ ≤ ∑ L ∈ Lob, 256 * (Finset.univ.filter (fun c : ↥W → Fin 4 => L ∈ good c)).card :=
            Finset.sum_le_sum fun L hL => hline_count L hL
      _ = 256 * ∑ L ∈ Lob, (Finset.univ.filter (fun c : ↥W → Fin 4 => L ∈ good c)).card := by
            rw [Finset.mul_sum]
      _ = 256 * ∑ c : ↥W → Fin 4, (good c).card := by rw [← hsum_eq]
  have htotal_real : (Lob.card : ℝ) * ((Finset.univ : Finset (↥W → Fin 4)).card : ℝ) ≤
      256 * ∑ c : ↥W → Fin 4, ((good c).card : ℝ) := by
    have hunivW : (Finset.univ : Finset (↥W → Fin 4)).card = 4 ^ W.card := by
      simp [Fintype.card_fin]
    have hcast : ((Lob.card * 4 ^ W.card : ℕ) : ℝ) ≤
        ((256 * ∑ c : ↥W → Fin 4, (good c).card : ℕ) : ℝ) := by exact_mod_cast htotal_nat
    push_cast [hunivW] at hcast ⊢
    exact hcast
  have hex_c : ∃ c : ↥W → Fin 4, (Lob.card : ℝ) ≤ 256 * ((good c).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hne : (Finset.univ : Finset (↥W → Fin 4)).Nonempty := Finset.univ_nonempty
    have hsum_lt : ∑ c : ↥W → Fin 4, 256 * ((good c).card : ℝ) <
        ∑ _c : ↥W → Fin 4, (Lob.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun c _ => hno c
    have hmul_lt : 256 * ∑ c : ↥W → Fin 4, ((good c).card : ℝ) <
        (Lob.card : ℝ) * ((Finset.univ : Finset (↥W → Fin 4)).card : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ c : ↥W → Fin 4, 256 * ((good c).card : ℝ)
          < ∑ _c : ↥W → Fin 4, (Lob.card : ℝ) := hsum_lt
        _ = (Lob.card : ℝ) * ((Finset.univ : Finset (↥W → Fin 4)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  obtain ⟨c, hc⟩ := hex_c
  refine ⟨part c 0, part c 1, part c 2, part c 3, good c, hpart_union c,
    hpart_disj c 0 1 (by decide), hpart_disj c 0 2 (by decide), hpart_disj c 0 3 (by decide),
    hpart_disj c 1 2 (by decide), hpart_disj c 1 3 (by decide), hpart_disj c 2 3 (by decide),
    Finset.filter_subset _ _, by linarith, fun L hL => ?_⟩
  have hmem := (Finset.mem_filter.mp hL).2
  exact ⟨hmem 0, hmem 1, hmem 2, hmem 3⟩
