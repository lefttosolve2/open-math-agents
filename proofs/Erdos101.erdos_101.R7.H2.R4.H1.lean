import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4

/-!
# Proof of `Erdos101.erdos_101.R7.H2.R4.H1`

Proves rainbow 4-web extraction (via first-moment 4-coloring averaging with constant `3 / 32`)
and minimum-degree vertex peeling for dense 4-uniform hypergraphs.
-/

-- Step Erdos101.erdos_101.R7.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R7.H2.R4
-- Credit: @mjsechrest2

open EuclideanGeometry
open scoped Classical Finset

private lemma rainbow_coloring_count (U F : Finset ℝ²) (hFU : F ⊆ U) (hF4 : F.card = 4) :
    (Finset.univ.filter (fun c : ↥U → Fin 4 =>
      ∀ i : Fin 4, (F.filter (fun x => ∃ hx : x ∈ U, c ⟨x, hx⟩ = i)).card = 1)).card =
    24 * 4 ^ (U.card - 4) := by
  let P (c : ↥U → Fin 4) : Prop :=
    ∀ i : Fin 4, (F.filter (fun x => ∃ hx : x ∈ U, c ⟨x, hx⟩ = i)).card = 1
  have hcard : (Finset.univ.filter P).card = Fintype.card {c : ↥U → Fin 4 // P c} := by
    rw [Fintype.card_subtype]
  rw [hcard]
  let e1 : (↥U → Fin 4) ≃ (↥F → Fin 4) × (↥(U \ F) → Fin 4) :=
    { toFun := fun c => (fun x => c ⟨x.1, hFU x.2⟩, fun y => c ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      invFun := fun ⟨c1, c2⟩ x =>
        if hx : x.1 ∈ F then c1 ⟨x.1, hx⟩ else c2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      left_inv := fun c => by
        ext x
        by_cases hx : x.1 ∈ F <;> simp [hx]
      right_inv := fun ⟨c1, c2⟩ => by
        ext x
        · simp [x.2]
        · have hx : x.1 ∉ F := (Finset.mem_sdiff.mp x.2).2
          simp [hx] }
  have hP_iff : ∀ c : ↥U → Fin 4, P c ↔ Function.Bijective (e1 c).1 := by
    intro c
    constructor
    · intro hc
      have hsurj : Function.Surjective (e1 c).1 := by
        intro i
        have h1 : (F.filter (fun x => ∃ hx : x ∈ U, c ⟨x, hx⟩ = i)).card = 1 := hc i
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [h1]; decide : 0 < (F.filter _).card)
        rw [Finset.mem_filter] at hx
        obtain ⟨hxF, hxU, hcx⟩ := hx
        exact ⟨⟨x, hxF⟩, hcx⟩
      exact (Fintype.bijective_iff_surjective_and_card (e1 c).1).mpr
        ⟨hsurj, by simp [Fintype.card_coe, hF4]⟩
    · intro hbij i
      rw [Finset.card_eq_one]
      obtain ⟨x, hx⟩ := hbij.surjective i
      refine ⟨x.1, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨x.2, hFU x.2, hx⟩
      · intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨hyF, hyU, hcy⟩ := hy
        have heq : (⟨y, hyF⟩ : ↥F) = x := hbij.injective (hcy.trans hx.symm)
        exact congrArg Subtype.val heq
  let e2 : {c : ↥U → Fin 4 // P c} ≃ (↥F ≃ Fin 4) × (↥(U \ F) → Fin 4) :=
    { toFun := fun ⟨c, hc⟩ =>
        ⟨Equiv.ofBijective (e1 c).1 ((hP_iff c).mp hc), (e1 c).2⟩
      invFun := fun ⟨g, c2⟩ =>
        ⟨e1.symm (g, c2), (hP_iff _).mpr (by simpa using g.bijective)⟩
      left_inv := fun ⟨c, hc⟩ => Subtype.ext (e1.symm_apply_apply c)
      right_inv := fun ⟨g, c2⟩ => by
        ext x
        · simp [Equiv.apply_symm_apply]
        · simp [Equiv.apply_symm_apply] }
  rw [Fintype.card_congr e2, Fintype.card_prod,
      Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [hF4]))]
  simp [Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr hFU, hF4]
  norm_num

private lemma exists_rainbow_subcollection (U : Finset ℝ²) (Q : Finset (Finset ℝ²))
    (hQ : ∀ F ∈ Q, F ⊆ U ∧ F.card = 4) :
    ∃ c : ℝ² → Fin 4,
      (3 / 32 : ℝ) * (Q.card : ℝ) ≤
        ((Q.filter (fun F => ∀ i : Fin 4, (F.filter (fun x => c x = i)).card = 1)).card : ℝ) := by
  let good (c : ↥U → Fin 4) (F : Finset ℝ²) : Prop :=
    ∀ i : Fin 4, (F.filter (fun x => ∃ hx : x ∈ U, c ⟨x, hx⟩ = i)).card = 1
  let total : ℕ := ∑ c : ↥U → Fin 4, (Q.filter (fun F => good c F)).card
  have hsum : total = Q.card * (24 * 4 ^ (U.card - 4)) := by
    dsimp [total]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ F ∈ Q, (∑ c : ↥U → Fin 4, if good c F then 1 else 0) = 24 * 4 ^ (U.card - 4) := by
      intro F hFQ
      rw [← Finset.card_filter]
      exact rainbow_coloring_count U F (hQ F hFQ).1 (hQ F hFQ).2
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  by_cases hQ0 : Q.card = 0
  · refine ⟨fun _ => 0, ?_⟩
    simp [hQ0]
  · have hU4 : 4 ≤ U.card := by
      obtain ⟨F, hFQ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hQ0)
      have h1 := (hQ F hFQ).1
      have h2 := (hQ F hFQ).2
      have := Finset.card_le_card h1
      omega
    have hpow : 4 ^ U.card = 256 * 4 ^ (U.card - 4) := by
      have : U.card = 4 + (U.card - 4) := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    have havg : ∃ c : ↥U → Fin 4,
        (24 * 4 ^ (U.card - 4)) * Q.card ≤ 4 ^ U.card * (Q.filter (fun F => good c F)).card := by
      by_contra! hlt
      have hlt_sum : ∑ c : ↥U → Fin 4, 4 ^ U.card * (Q.filter (fun F => good c F)).card <
          ∑ _c : ↥U → Fin 4, (24 * 4 ^ (U.card - 4)) * Q.card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hlt c)
      have hLHS : (∑ c : ↥U → Fin 4, 4 ^ U.card * (Q.filter (fun F => good c F)).card) =
          4 ^ U.card * total := by
        rw [← Finset.mul_sum]
      have hRHS : (∑ _c : ↥U → Fin 4, (24 * 4 ^ (U.card - 4)) * Q.card) =
          4 ^ U.card * (24 * 4 ^ (U.card - 4) * Q.card) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_fin, smul_eq_mul]
      rw [hLHS, hRHS, hsum] at hlt_sum
      linarith
    obtain ⟨c0, hc0⟩ := havg
    refine ⟨fun x => if hx : x ∈ U then c0 ⟨x, hx⟩ else 0, ?_⟩
    have hc0R : (3 : ℝ) * (Q.card : ℝ) ≤ 32 * ((Q.filter (fun F => good c0 F)).card : ℝ) := by
      have hnat : 3 * Q.card ≤ 32 * (Q.filter (fun F => good c0 F)).card := by
        rw [hpow] at hc0
        have hpos : 0 < 8 * 4 ^ (U.card - 4) := by positivity
        nlinarith
      exact_mod_cast hnat
    have heq_filter : Q.filter (fun F => ∀ i : Fin 4,
        (F.filter (fun x => (if hx : x ∈ U then c0 ⟨x, hx⟩ else 0) = i)).card = 1) =
        Q.filter (fun F => good c0 F) := by
      ext F
      simp only [Finset.mem_filter, good]
      constructor <;> rintro ⟨hFQ, hF⟩ <;> refine ⟨hFQ, fun i => ?_⟩
      · convert hF i using 2
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxF, hxU, hcx⟩
          exact ⟨hxF, by simp [hxU, hcx]⟩
        · rintro ⟨hxF, hcx⟩
          have hxU : x ∈ U := (hQ F hFQ).1 hxF
          exact ⟨hxF, hxU, by simpa [hxU] using hcx⟩
      · convert hF i using 2
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxF, hcx⟩
          have hxU : x ∈ U := (hQ F hFQ).1 hxF
          exact ⟨hxF, hxU, by simpa [hxU] using hcx⟩
        · rintro ⟨hxF, hxU, hcx⟩
          exact ⟨hxF, by simp [hxU, hcx]⟩
    rw [heq_filter]
    linarith

private lemma peeling_step (U : Finset ℝ²) (c : ℝ² → Fin 4) (η ρ : ℝ) (hρ : 0 < ρ)
    (hρ_le : 2 * ρ ≤ 3 * η / 32)
    (W : Finset ℝ²) (hWU : W ⊆ U) (Q' : Finset (Finset ℝ²))
    (hQ' : ∀ F ∈ Q', F ⊆ W ∧ ∀ i : Fin 4, (F.filter (fun x => c x = i)).card = 1)
    (hmass : (3 * η / 32) * (U.card : ℝ) ^ 2 ≤
      (Q'.card : ℝ) + ρ * (U.card : ℝ) * ((U.card - W.card : ℕ) : ℝ)) :
    ∃ (W' : Finset ℝ²) (Q'' : Finset (Finset ℝ²)),
      W' ⊆ W ∧ Q'' ⊆ Q' ∧
      ρ * (U.card : ℝ) ^ 2 ≤ (Q''.card : ℝ) ∧
      (∀ F ∈ Q'', F ⊆ W' ∧ ∀ i : Fin 4, (F.filter (fun x => c x = i)).card = 1) ∧
      ∀ p ∈ W', ρ * (U.card : ℝ) ≤ (Q''.filter (fun F => p ∈ F)).card := by
  induction W using Finset.strongInductionOn generalizing Q' with
  | _ W ih =>
    by_cases hdeg : ∀ p ∈ W, ρ * (U.card : ℝ) ≤ (Q'.filter (fun F => p ∈ F)).card
    · refine ⟨W, Q', Finset.Subset.rfl, Finset.Subset.rfl, ?_, hQ', hdeg⟩
      have hsub_le : ((U.card - W.card : ℕ) : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast Nat.sub_le U.card W.card
      have h1 : ρ * (U.card : ℝ) * ((U.card - W.card : ℕ) : ℝ) ≤ ρ * (U.card : ℝ) ^ 2 := by
        calc ρ * (U.card : ℝ) * ((U.card - W.card : ℕ) : ℝ)
            ≤ ρ * (U.card : ℝ) * (U.card : ℝ) := by gcongr
          _ = ρ * (U.card : ℝ) ^ 2 := by ring
      have h2 : 2 * ρ * (U.card : ℝ) ^ 2 ≤ (3 * η / 32) * (U.card : ℝ) ^ 2 := by nlinarith
      linarith
    · push Not at hdeg
      obtain ⟨p, hpW, hpdeg⟩ := hdeg
      let W1 := W.erase p
      let Q1 := Q'.filter (fun F => p ∉ F)
      have hW1_ssub : W1 ⊂ W := Finset.erase_ssubset hpW
      have hW1U : W1 ⊆ U := (Finset.erase_subset p W).trans hWU
      have hQ1 : ∀ F ∈ Q1, F ⊆ W1 ∧ ∀ i : Fin 4, (F.filter (fun x => c x = i)).card = 1 := by
        intro F hF
        rw [Finset.mem_filter] at hF
        obtain ⟨hFW, hFc⟩ := hQ' F hF.1
        exact ⟨Finset.subset_erase.mpr ⟨hFW, hF.2⟩, hFc⟩
      have hcard_Q : (Q'.card : ℝ) ≤ (Q1.card : ℝ) + ρ * (U.card : ℝ) := by
        have hpart : (Q'.filter (fun F => p ∈ F)).card + Q1.card = Q'.card := by
          dsimp [Q1]
          rw [add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hn h => hn h)]
          congr 1
          ext F
          by_cases hp : p ∈ F <;> simp [hp]
        have hpartR : ((Q'.filter (fun F => p ∈ F)).card : ℝ) + (Q1.card : ℝ) = (Q'.card : ℝ) := by
          exact_mod_cast hpart
        linarith
      have hcard_W : ((U.card - W1.card : ℕ) : ℝ) = ((U.card - W.card : ℕ) : ℝ) + 1 := by
        have h1 : W1.card + 1 = W.card := Finset.card_erase_add_one hpW
        have h2 : W.card ≤ U.card := Finset.card_le_card hWU
        have hpos : 0 < W.card := Finset.card_pos.mpr ⟨p, hpW⟩
        have hnat : U.card - W1.card = U.card - W.card + 1 := by omega
        exact_mod_cast hnat
      have hmass1 : (3 * η / 32) * (U.card : ℝ) ^ 2 ≤
          (Q1.card : ℝ) + ρ * (U.card : ℝ) * ((U.card - W1.card : ℕ) : ℝ) := by
        rw [hcard_W]
        linarith
      obtain ⟨W', Q'', hW'W1, hQ''Q1, hmass', hQ'', hdeg'⟩ :=
        ih W1 hW1_ssub hW1U Q1 hQ1 hmass1
      exact ⟨W', Q'', hW'W1.trans (Finset.erase_subset p W),
        hQ''Q1.trans (Finset.filter_subset _ _), hmass', hQ'', hdeg'⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4.H1 := by
  intro η hη
  refine ⟨η / 32, by positivity, ?_⟩
  intro U Q hQ hQmass
  obtain ⟨c, hc⟩ := exists_rainbow_subcollection U Q hQ
  let Q0 := Q.filter (fun F => ∀ i : Fin 4, (F.filter (fun x => c x = i)).card = 1)
  have hQ0 : ∀ F ∈ Q0, F ⊆ U ∧ ∀ i : Fin 4, (F.filter (fun x => c x = i)).card = 1 := by
    intro F hF
    rw [Finset.mem_filter] at hF
    exact ⟨(hQ F hF.1).1, hF.2⟩
  have hmass0 : (3 * η / 32) * (U.card : ℝ) ^ 2 ≤
      (Q0.card : ℝ) + (η / 32) * (U.card : ℝ) * ((U.card - U.card : ℕ) : ℝ) := by
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    have h1 : (3 / 32 : ℝ) * (η * (U.card : ℝ) ^ 2) ≤ (3 / 32 : ℝ) * (Q.card : ℝ) := by gcongr
    linarith
  obtain ⟨W', Q', hW'U, hQ'Q0, hQ'mass, hQ'prop, hdeg⟩ :=
    peeling_step U c η (η / 32) (by positivity) (by linarith) U Finset.Subset.rfl Q0 hQ0 hmass0
  let U0 := W'.filter (fun x => c x = 0)
  let U1 := W'.filter (fun x => c x = 1)
  let U2 := W'.filter (fun x => c x = 2)
  let U3 := W'.filter (fun x => c x = 3)
  have hUnion : U0 ∪ U1 ∪ U2 ∪ U3 = W' := by
    ext x
    simp only [U0, U1, U2, U3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      generalize hi : c x = i
      fin_cases i <;> simp [hx]
  refine ⟨U0, U1, U2, U3, Q',
    (Finset.filter_subset _ _).trans hW'U,
    (Finset.filter_subset _ _).trans hW'U,
    (Finset.filter_subset _ _).trans hW'U,
    (Finset.filter_subset _ _).trans hW'U,
    hQ'Q0.trans (Finset.filter_subset _ _),
    ?_, ?_, ?_, ?_, ?_, ?_, hQ'mass, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun x h0 h1 => by
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      omega
  · exact Finset.disjoint_left.mpr fun x h0 h2 => by
      have e0 := (Finset.mem_filter.mp h0).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
  · exact Finset.disjoint_left.mpr fun x h0 h3 => by
      have e0 := (Finset.mem_filter.mp h0).2
      have e3 := (Finset.mem_filter.mp h3).2
      omega
  · exact Finset.disjoint_left.mpr fun x h1 h2 => by
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
  · exact Finset.disjoint_left.mpr fun x h1 h3 => by
      have e1 := (Finset.mem_filter.mp h1).2
      have e3 := (Finset.mem_filter.mp h3).2
      omega
  · exact Finset.disjoint_left.mpr fun x h2 h3 => by
      have e2 := (Finset.mem_filter.mp h2).2
      have e3 := (Finset.mem_filter.mp h3).2
      omega
  · intro F hF
    obtain ⟨hFW', hFc⟩ := hQ'prop F hF
    have hinter (i : Fin 4) : F ∩ W'.filter (fun x => c x = i) = F.filter (fun x => c x = i) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨hxF, _, hcx⟩ => ⟨hxF, hcx⟩, fun ⟨hxF, hcx⟩ => ⟨hxF, hFW' hxF, hcx⟩⟩
    rw [hUnion]
    refine ⟨hFW', ?_, ?_, ?_, ?_⟩
    · rw [hinter 0]; exact hFc 0
    · rw [hinter 1]; exact hFc 1
    · rw [hinter 2]; exact hFc 2
    · rw [hinter 3]; exact hFc 3
  · rw [hUnion]
    exact hdeg
