import OMAReductions.R_Erdos101_erdos_101_R14_H2_R3
import Mathlib.Tactic

/-! Proof of `Erdos101.erdos_101.R14.H2.R3.H1` (four-partite minimum-degree 4-tuple extraction). -/

open EuclideanGeometry
open scoped Classical Finset BigOperators

private lemma count_four_colorings {S : Finset ℝ²} {a b x d : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hbx : b ≠ x) (hxd : x ≠ d) (hda : d ≠ a) (hax : a ≠ x) (hbd : b ≠ d) :
    256 * (Finset.univ.filter (fun f : {p // p ∈ S} → Fin 4 =>
      f ⟨a, ha⟩ = 0 ∧ f ⟨b, hb⟩ = 1 ∧ f ⟨x, hx⟩ = 2 ∧ f ⟨d, hd⟩ = 3)).card =
      4 ^ S.card := by
  let B : Finset ℝ² := {a, b, x, d}
  have hBS : B ⊆ S := by
    intro p hp
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hB4 : B.card = 4 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hxd]
    · simp [hbx, hbd]
    · simp [hab, hax, hda.symm]
  let T := S \ B
  let lift : ({p // p ∈ T} → Fin 4) → ({p // p ∈ S} → Fin 4) := fun g p =>
    if h1 : p.1 = a then 0
    else if h2 : p.1 = b then 1
    else if h3 : p.1 = x then 2
    else if h4 : p.1 = d then 3
    else g ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, by
      simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1, h2, h3, h4⟩⟩⟩
  have hlift_inj : Function.Injective lift := by
    intro g1 g2 heq
    funext ⟨p, hp⟩
    obtain ⟨hpS, hpB⟩ := Finset.mem_sdiff.mp hp
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hpB
    have hval := congrFun heq ⟨p, hpS⟩
    simp only [lift, dif_neg hpB.1, dif_neg hpB.2.1, dif_neg hpB.2.2.1, dif_neg hpB.2.2.2] at hval
    exact hval
  let Good := Finset.univ.filter (fun f : {p // p ∈ S} → Fin 4 =>
    f ⟨a, ha⟩ = 0 ∧ f ⟨b, hb⟩ = 1 ∧ f ⟨x, hx⟩ = 2 ∧ f ⟨d, hd⟩ = 3)
  have himg : (Finset.univ : Finset ({p // p ∈ T} → Fin 4)).image lift = Good := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Good, Finset.mem_filter]
    constructor
    · rintro ⟨g, rfl⟩
      simp [lift, hab.symm, hax.symm, hbx.symm, hda, hbd.symm, hxd.symm]
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨fun p => f ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩, ?_⟩
      funext ⟨p, hp⟩
      by_cases hpa : p = a
      · subst hpa; simp [lift, h0]
      · by_cases hpb : p = b
        · subst hpb; simp [lift, hpa, h1]
        · by_cases hpx : p = x
          · subst hpx; simp [lift, hpa, hpb, h2]
          · by_cases hpd : p = d
            · subst hpd; simp [lift, hpa, hpb, hpx, h3]
            · simp [lift, hpa, hpb, hpx, hpd]
  have hcard : Good.card = 4 ^ (S.card - 4) := by
    rw [← himg, Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hBS, hB4]
  have h4le : 4 ≤ S.card := hB4 ▸ Finset.card_le_card hBS
  change 256 * Good.card = 4 ^ S.card
  rw [hcard]
  calc
    256 * 4 ^ (S.card - 4) = 4 ^ 4 * 4 ^ (S.card - 4) := by norm_num
    _ = 4 ^ (4 + (S.card - 4)) := (pow_add 4 4 (S.card - 4)).symm
    _ = 4 ^ S.card := by rw [Nat.add_sub_of_le h4le]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14_H2_R3.H1 := by
  intro c hc
  refine ⟨c / 512, by positivity, ?_⟩
  intro S Q hQdist hQdense
  let ρ : ℝ := c / 512
  let Colors := Finset.univ (α := {p // p ∈ S} → Fin 4)
  let ok : ({p // p ∈ S} → Fin 4) → (ℝ² × ℝ² × ℝ² × ℝ²) → Prop := fun f q =>
    (∃ h : q.1 ∈ S, f ⟨q.1, h⟩ = 0) ∧ (∃ h : q.2.1 ∈ S, f ⟨q.2.1, h⟩ = 1) ∧
    (∃ h : q.2.2.1 ∈ S, f ⟨q.2.2.1, h⟩ = 2) ∧ (∃ h : q.2.2.2 ∈ S, f ⟨q.2.2.2, h⟩ = 3)
  have hdouble : (∑ f ∈ Colors, (Q.filter (ok f)).card) =
      ∑ q ∈ Q, (Colors.filter (fun f => ok f q)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hsum : 256 * (∑ f ∈ Colors, (Q.filter (ok f)).card) = 4 ^ S.card * Q.card := by
    rw [hdouble, Finset.mul_sum]
    calc
      ∑ q ∈ Q, 256 * (Colors.filter (fun f => ok f q)).card
          = ∑ _q ∈ Q, 4 ^ S.card := by
            refine Finset.sum_congr rfl fun q hq => ?_
            obtain ⟨ha, hb, hx, hd, hab, hbx, hxd, hda, hax, hbd⟩ := hQdist q hq
            have hflt : Colors.filter (fun f => ok f q) =
                Finset.univ.filter (fun f : {p // p ∈ S} → Fin 4 =>
                  f ⟨q.1, ha⟩ = 0 ∧ f ⟨q.2.1, hb⟩ = 1 ∧
                  f ⟨q.2.2.1, hx⟩ = 2 ∧ f ⟨q.2.2.2, hd⟩ = 3) := by
              ext f
              simp only [Colors, ok, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ => ⟨h0, h1, h2, h3⟩,
                fun ⟨h0, h1, h2, h3⟩ => ⟨⟨ha, h0⟩, ⟨hb, h1⟩, ⟨hx, h2⟩, ⟨hd, h3⟩⟩⟩
            rw [hflt]
            exact count_four_colorings ha hb hx hd hab hbx hxd hda hax hbd
      _ = 4 ^ S.card * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hCcard : Colors.card = 4 ^ S.card := by simp [Colors, Fintype.card_fin]
  have hCne : Colors.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hex : ∃ f ∈ Colors, Q.card ≤ 256 * (Q.filter (ok f)).card := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty hCne hall
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hCcard, hsum] at hlt
    omega
  obtain ⟨f, _, hfcard⟩ := hex
  let part (j : Fin 4) : Finset ℝ² := S.filter (fun p => ∃ h : p ∈ S, f ⟨p, h⟩ = j)
  let A0 := part 0
  let B0 := part 1
  let C0 := part 2
  let D0 := part 3
  let Q0 := Q.filter (ok f)
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (part i) (part j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
    obtain ⟨_, _, hi⟩ := Finset.mem_filter.mp hpi
    obtain ⟨_, _, hj⟩ := Finset.mem_filter.mp hpj
    exact hij (hi.symm.trans hj)
  have hQ0_dense : 2 * ρ * (S.card : ℝ) ^ 4 ≤ Q0.card := by
    have hnat : (Q.card : ℝ) ≤ 256 * (Q0.card : ℝ) := by exact_mod_cast hfcard
    dsimp [ρ]; linarith
  have hQ0_mem : ∀ q ∈ Q0, q.1 ∈ A0 ∧ q.2.1 ∈ B0 ∧ q.2.2.1 ∈ C0 ∧ q.2.2.2 ∈ D0 := by
    intro q hq
    obtain ⟨hqQ, h0, h1, h2, h3⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, hb, hx, hd, _⟩ := hQdist q hqQ
    exact ⟨Finset.mem_filter.mpr ⟨ha, h0⟩, Finset.mem_filter.mpr ⟨hb, h1⟩,
      Finset.mem_filter.mpr ⟨hx, h2⟩, Finset.mem_filter.mpr ⟨hd, h3⟩⟩
  let Qof (V : Finset ℝ²) : Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    Q0.filter (fun q => q.1 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2.1 ∈ V ∧ q.2.2.2 ∈ V)
  let valid := S.powerset.filter (fun V =>
    ρ * (S.card : ℝ) ^ 4 + (V.card : ℝ) * (ρ * (S.card : ℝ) ^ 3) ≤ (Qof V).card)
  have hS_valid : S ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    have hQofS : Qof S = Q0 := by
      ext q
      simp only [Qof, Finset.mem_filter, and_iff_left_iff_imp]
      intro hq
      obtain ⟨ha, hb, hx, hd, _⟩ := hQdist q (Finset.mem_filter.mp hq).1
      exact ⟨ha, hb, hx, hd⟩
    rw [hQofS]
    have hring : ρ * (S.card : ℝ) ^ 4 + (S.card : ℝ) * (ρ * (S.card : ℝ) ^ 3) =
        2 * ρ * (S.card : ℝ) ^ 4 := by ring
    linarith
  obtain ⟨V, hVmem, hVmin⟩ := Finset.exists_min_image valid Finset.card ⟨S, hS_valid⟩
  obtain ⟨hVpow, hVfeas⟩ := Finset.mem_filter.mp hVmem
  have hVS : V ⊆ S := Finset.mem_powerset.mp hVpow
  have hpeel : ∀ v ∈ V,
      ρ * (S.card : ℝ) ^ 3 ≤
        ((Qof V).filter (fun q => q.1 = v ∨ q.2.1 = v ∨ q.2.2.1 = v ∨ q.2.2.2 = v)).card := by
    intro v hv
    let V' := V.erase v
    have hV'card : V'.card + 1 = V.card := Finset.card_erase_add_one hv
    have hV'not : V' ∉ valid := fun h => by have := hVmin V' h; omega
    have hV'lt : ((Qof V').card : ℝ) <
        ρ * (S.card : ℝ) ^ 4 + (V'.card : ℝ) * (ρ * (S.card : ℝ) ^ 3) :=
      lt_of_not_ge fun hge => hV'not (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v V).trans hVS), hge⟩)
    let Qhit := (Qof V).filter (fun q => q.1 = v ∨ q.2.1 = v ∨ q.2.2.1 = v ∨ q.2.2.2 = v)
    have hcov : Qof V ⊆ Qhit ∪ Qof V' := by
      intro q hq
      by_cases hh : q.1 = v ∨ q.2.1 = v ∨ q.2.2.1 = v ∨ q.2.2.2 = v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hh⟩)
      · push Not at hh
        obtain ⟨hq0, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq0,
          Finset.mem_erase.mpr ⟨hh.1, h1⟩, Finset.mem_erase.mpr ⟨hh.2.1, h2⟩,
          Finset.mem_erase.mpr ⟨hh.2.2.1, h3⟩, Finset.mem_erase.mpr ⟨hh.2.2.2, h4⟩⟩)
    have hcard_le : ((Qof V).card : ℝ) ≤ (Qhit.card : ℝ) + ((Qof V').card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hV'R : (V'.card : ℝ) + 1 = (V.card : ℝ) := by exact_mod_cast hV'card
    nlinarith
  have hdAB : Disjoint A0 B0 := hdisj 0 1 (by decide)
  have hdAC : Disjoint A0 C0 := hdisj 0 2 (by decide)
  have hdAD : Disjoint A0 D0 := hdisj 0 3 (by decide)
  have hdBC : Disjoint B0 C0 := hdisj 1 2 (by decide)
  have hdBD : Disjoint B0 D0 := hdisj 1 3 (by decide)
  have hdCD : Disjoint C0 D0 := hdisj 2 3 (by decide)
  refine ⟨A0 ∩ V, B0 ∩ V, C0 ∩ V, D0 ∩ V, Qof V,
    Finset.inter_subset_right.trans hVS, Finset.inter_subset_right.trans hVS,
    Finset.inter_subset_right.trans hVS, Finset.inter_subset_right.trans hVS,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    hdAB.mono Finset.inter_subset_left Finset.inter_subset_left,
    hdAC.mono Finset.inter_subset_left Finset.inter_subset_left,
    hdAD.mono Finset.inter_subset_left Finset.inter_subset_left,
    hdBC.mono Finset.inter_subset_left Finset.inter_subset_left,
    hdBD.mono Finset.inter_subset_left Finset.inter_subset_left,
    hdCD.mono Finset.inter_subset_left Finset.inter_subset_left,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ (V.card : ℝ) * (ρ * (S.card : ℝ) ^ 3) := by dsimp [ρ]; positivity
    dsimp [ρ] at hVfeas hnn
    linarith
  · intro q hq
    obtain ⟨hq0, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hq
    obtain ⟨m1, m2, m3, m4⟩ := hQ0_mem q hq0
    exact ⟨Finset.mem_inter.mpr ⟨m1, h1⟩, Finset.mem_inter.mpr ⟨m2, h2⟩,
      Finset.mem_inter.mpr ⟨m3, h3⟩, Finset.mem_inter.mpr ⟨m4, h4⟩⟩
  · intro a ha
    obtain ⟨haA, haV⟩ := Finset.mem_inter.mp ha
    have hsub : (Qof V).filter (fun q => q.1 = a ∨ q.2.1 = a ∨ q.2.2.1 = a ∨ q.2.2.2 = a) ⊆
        (Qof V).filter (fun q => q.1 = a) := by
      intro q hq
      obtain ⟨hqV, hor⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, m2, m3, m4⟩ := hQ0_mem q (Finset.mem_filter.mp hqV).1
      refine Finset.mem_filter.mpr ⟨hqV, ?_⟩
      rcases hor with h | h | h | h
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hdAB haA (h ▸ m2))
      · exact False.elim (Finset.disjoint_left.mp hdAC haA (h ▸ m3))
      · exact False.elim (Finset.disjoint_left.mp hdAD haA (h ▸ m4))
    exact (hpeel a haV).trans (by exact_mod_cast Finset.card_le_card hsub)
  · intro b hb
    obtain ⟨hbB, hbV⟩ := Finset.mem_inter.mp hb
    have hsub : (Qof V).filter (fun q => q.1 = b ∨ q.2.1 = b ∨ q.2.2.1 = b ∨ q.2.2.2 = b) ⊆
        (Qof V).filter (fun q => q.2.1 = b) := by
      intro q hq
      obtain ⟨hqV, hor⟩ := Finset.mem_filter.mp hq
      obtain ⟨m1, _, m3, m4⟩ := hQ0_mem q (Finset.mem_filter.mp hqV).1
      refine Finset.mem_filter.mpr ⟨hqV, ?_⟩
      rcases hor with h | h | h | h
      · exact False.elim (Finset.disjoint_left.mp hdAB (h ▸ m1) hbB)
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hdBC hbB (h ▸ m3))
      · exact False.elim (Finset.disjoint_left.mp hdBD hbB (h ▸ m4))
    exact (hpeel b hbV).trans (by exact_mod_cast Finset.card_le_card hsub)
  · intro x hx
    obtain ⟨hxC, hxV⟩ := Finset.mem_inter.mp hx
    have hsub : (Qof V).filter (fun q => q.1 = x ∨ q.2.1 = x ∨ q.2.2.1 = x ∨ q.2.2.2 = x) ⊆
        (Qof V).filter (fun q => q.2.2.1 = x) := by
      intro q hq
      obtain ⟨hqV, hor⟩ := Finset.mem_filter.mp hq
      obtain ⟨m1, m2, _, m4⟩ := hQ0_mem q (Finset.mem_filter.mp hqV).1
      refine Finset.mem_filter.mpr ⟨hqV, ?_⟩
      rcases hor with h | h | h | h
      · exact False.elim (Finset.disjoint_left.mp hdAC (h ▸ m1) hxC)
      · exact False.elim (Finset.disjoint_left.mp hdBC (h ▸ m2) hxC)
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hdCD hxC (h ▸ m4))
    exact (hpeel x hxV).trans (by exact_mod_cast Finset.card_le_card hsub)
  · intro d hd
    obtain ⟨hdD, hdV⟩ := Finset.mem_inter.mp hd
    have hsub : (Qof V).filter (fun q => q.1 = d ∨ q.2.1 = d ∨ q.2.2.1 = d ∨ q.2.2.2 = d) ⊆
        (Qof V).filter (fun q => q.2.2.2 = d) := by
      intro q hq
      obtain ⟨hqV, hor⟩ := Finset.mem_filter.mp hq
      obtain ⟨m1, m2, m3, _⟩ := hQ0_mem q (Finset.mem_filter.mp hqV).1
      refine Finset.mem_filter.mpr ⟨hqV, ?_⟩
      rcases hor with h | h | h | h
      · exact False.elim (Finset.disjoint_left.mp hdAD (h ▸ m1) hdD)
      · exact False.elim (Finset.disjoint_left.mp hdBD (h ▸ m2) hdD)
      · exact False.elim (Finset.disjoint_left.mp hdCD (h ▸ m3) hdD)
      · exact h
    exact (hpeel d hdV).trans (by exact_mod_cast Finset.card_le_card hsub)
