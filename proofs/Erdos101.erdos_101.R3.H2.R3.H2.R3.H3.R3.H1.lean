import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R3
-- Credit: @heftystepon123-bit

namespace Erdos101Thin81

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma line_card (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U, hs, hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u, hu.symm⟩

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ affineSpan ℝ ({p, q} : Set ℝ²)) (hb : b ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    affineSpan ℝ ({a, b} : Set ℝ²) = affineSpan ℝ ({p, q} : Set ℝ²) := by
  have hle : affineSpan ℝ ({a, b} : Set ℝ²) ≤ affineSpan ℝ ({p, q} : Set ℝ²) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hdir_le : (affineSpan ℝ ({a, b} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hfin2 : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (affineSpan ℝ ({a, b} : Set ℝ²)).direction =
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfin1.trans hfin2.symm)
  refine le_antisymm hle fun x hx => ?_
  have hmem : x -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    rw [hdir_eq]
    exact AffineSubspace.vsub_mem_direction hx ha
  simpa [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hmem
      (subset_affineSpan ℝ ({a, b} : Set ℝ²) (Set.mem_insert a {b}))

private lemma thin_three_four {α β ι : Type*} (T : Finset α) (key : α → β) (C : Finset ι)
    (w : C → Fin 4 → α)
    (hfib : ∀ k, (T.filter (fun t => key t = k)).card ≤ 3)
    (hw : ∀ e j, w e j ∈ T)
    (hinj : ∀ e, Function.Injective (fun j => key (w e j))) :
    ∃ M ⊆ T, Set.InjOn key (M : Set α) ∧ ∃ D ⊆ C,
      C.card ≤ 81 * D.card ∧ ∀ e : C, (e : ι) ∈ D → ∀ j, w e j ∈ M := by
  let K : Finset β := T.image key
  have hFne : ∀ k : K, (T.filter (fun t => key t = k.1)).Nonempty := by
    intro k
    obtain ⟨t, htT, htk⟩ := Finset.mem_image.mp k.2
    exact ⟨t, Finset.mem_filter.mpr ⟨htT, htk⟩⟩
  have hFpos : ∀ k : K, 0 < (T.filter (fun t => key t = k.1)).toList.length := by
    intro k
    rw [Finset.length_toList]
    exact Finset.card_pos.mpr (hFne k)
  let pick : K → Fin 3 → α := fun k i =>
    (T.filter (fun t => key t = k.1)).toList[i.1 % (T.filter (fun t => key t = k.1)).toList.length]'(
      Nat.mod_lt _ (hFpos k))
  have hpick_mem : ∀ k i, pick k i ∈ T ∧ key (pick k i) = k.1 := by
    intro k i
    have hmem : pick k i ∈ (T.filter (fun t => key t = k.1)).toList := List.getElem_mem _
    exact Finset.mem_filter.mp (Finset.mem_toList.mp hmem)
  have hpick_cov : ∀ (k : K) (t : α), t ∈ T → key t = k.1 → ∃ i : Fin 3, pick k i = t := by
    intro k t htT htk
    have htL : t ∈ (T.filter (fun x => key x = k.1)).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨htT, htk⟩)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem htL
    have hlen3 : (T.filter (fun x => key x = k.1)).toList.length ≤ 3 := by
      rw [Finset.length_toList]
      exact hfib k.1
    refine ⟨⟨idx, by omega⟩, ?_⟩
    dsimp only [pick]
    have hmod : idx % (T.filter (fun x => key x = k.1)).toList.length = idx := Nat.mod_eq_of_lt hidx
    simp only [hmod, hget]
  let M : (K → Fin 3) → Finset α := fun σ => K.attach.image (fun k => pick k (σ k))
  let Dsub : (K → Fin 3) → Finset C := fun σ =>
    C.attach.filter (fun e => ∀ j : Fin 4, w e j ∈ M σ)
  have hcount : ∀ e : C,
      Fintype.card (K → Fin 3) ≤
        81 * (Finset.univ.filter (fun σ : K → Fin 3 => ∀ j : Fin 4, w e j ∈ M σ)).card := by
    intro e
    let kj : Fin 4 → K := fun j => ⟨key (w e j), Finset.mem_image_of_mem key (hw e j)⟩
    have hkj_inj : Function.Injective kj := by
      intro j1 j2 h
      exact hinj e (congrArg Subtype.val h)
    have hbj_ex : ∀ j : Fin 4, ∃ i : Fin 3, pick (kj j) i = w e j :=
      fun j => hpick_cov (kj j) (w e j) (hw e j) rfl
    let bj : Fin 4 → Fin 3 := fun j => (hbj_ex j).choose
    have hbj : ∀ j : Fin 4, pick (kj j) (bj j) = w e j := fun j => (hbj_ex j).choose_spec
    let Good : Finset (K → Fin 3) :=
      Finset.univ.filter (fun σ : K → Fin 3 => ∀ j : Fin 4, σ (kj j) = bj j)
    let ψ : (K → Fin 3) → (Fin 4 → Fin 3) × (K → Fin 3) := fun σ =>
      (fun j => σ (kj j), fun k => if h : ∃ j : Fin 4, kj j = k then bj h.choose else σ k)
    have hψ_maps : ∀ σ ∈ (Finset.univ : Finset (K → Fin 3)),
        ψ σ ∈ (Finset.univ : Finset (Fin 4 → Fin 3)) ×ˢ Good := by
      intro σ _
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
      dsimp only [ψ]
      have hex : ∃ j' : Fin 4, kj j' = kj j := ⟨j, rfl⟩
      rw [dif_pos hex]
      have : hex.choose = j := hkj_inj hex.choose_spec
      rw [this]
    have hψ_inj : Set.InjOn ψ (Finset.univ : Finset (K → Fin 3)) := by
      intro σ1 _ σ2 _ h
      have h1 : (ψ σ1).1 = (ψ σ2).1 := congrArg Prod.fst h
      have h2 : (ψ σ1).2 = (ψ σ2).2 := congrArg Prod.snd h
      funext k
      by_cases hex : ∃ j : Fin 4, kj j = k
      · obtain ⟨j, rfl⟩ := hex
        exact congrFun h1 j
      · have hk := congrFun h2 k
        dsimp only [ψ] at hk
        rwa [dif_neg hex, dif_neg hex] at hk
    have hle1 : (Finset.univ : Finset (K → Fin 3)).card ≤
        ((Finset.univ : Finset (Fin 4 → Fin 3)) ×ˢ Good).card :=
      Finset.card_le_card_of_injOn ψ hψ_maps hψ_inj
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ] at hle1
    have h81 : Fintype.card (Fin 4 → Fin 3) = 81 := by decide
    rw [h81] at hle1
    have hsub : Good ⊆ Finset.univ.filter (fun σ : K → Fin 3 => ∀ j : Fin 4, w e j ∈ M σ) := by
      intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      refine Finset.mem_image.mpr ⟨kj j, Finset.mem_attach _ _, ?_⟩
      rw [hσ' j, hbj j]
    exact hle1.trans (Nat.mul_le_mul_left 81 (Finset.card_le_card hsub))
  have hsum_le : C.card * Fintype.card (K → Fin 3) ≤ 81 * ∑ σ : K → Fin 3, (Dsub σ).card := by
    have h1 : C.card * Fintype.card (K → Fin 3) = ∑ _e ∈ C.attach, Fintype.card (K → Fin 3) := by
      rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
    have h2 : ∑ e ∈ C.attach,
        (Finset.univ.filter (fun σ : K → Fin 3 => ∀ j : Fin 4, w e j ∈ M σ)).card =
        ∑ σ : K → Fin 3, (Dsub σ).card := by
      simp only [Dsub, Finset.card_filter]
      exact Finset.sum_comm
    calc C.card * Fintype.card (K → Fin 3)
        = ∑ _e ∈ C.attach, Fintype.card (K → Fin 3) := h1
      _ ≤ ∑ e ∈ C.attach, 81 * (Finset.univ.filter (fun σ : K → Fin 3 => ∀ j : Fin 4, w e j ∈ M σ)).card :=
          Finset.sum_le_sum fun e _ => hcount e
      _ = 81 * ∑ e ∈ C.attach, (Finset.univ.filter (fun σ : K → Fin 3 => ∀ j : Fin 4, w e j ∈ M σ)).card :=
          (Finset.mul_sum _ _ _).symm
      _ = 81 * ∑ σ : K → Fin 3, (Dsub σ).card := by rw [h2]
  have hex_σ : ∃ σ : K → Fin 3, C.card ≤ 81 * (Dsub σ).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ σ : K → Fin 3, 81 * (Dsub σ).card < ∑ _σ : K → Fin 3, C.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨fun _ => 0⟩)
        fun σ _ => hno σ
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [Nat.mul_comm] at hsum_le
    omega
  obtain ⟨σ, hσ⟩ := hex_σ
  refine ⟨M σ, ?_, ?_, (Dsub σ).image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick_mem k (σ k)).1
  · intro x hx y hy hxy
    obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp hy
    have hk : k1 = k2 := Subtype.ext (by
      rw [← (hpick_mem k1 (σ k1)).2, ← (hpick_mem k2 (σ k2)).2, hxy])
    rw [hk]
  · intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact e.2
  · have hcardD : ((Dsub σ).image Subtype.val).card = (Dsub σ).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [hcardD]
    exact hσ
  · intro e he j
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp he
    have hee : e' = e := Subtype.ext heq
    rw [← hee]
    exact (Finset.mem_filter.mp he').2 j

private lemma thin_step (T X₀ : Finset ℝ²) (hcap : NonCollinearFor 5 (T : Set ℝ²))
    (hX₀T : X₀ ⊆ T) (v : ℝ²) (hvT : v ∈ T) (hvX₀ : v ∉ X₀)
    (D₀ : Finset (Finset ℝ²))
    (hD₀ : ∀ e ∈ D₀, e.card = 2 ∧
      (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
      T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X₀ ∧
      v ∉ affineSpan ℝ (e : Set ℝ²)) :
    ∃ X₁ ⊆ X₀, Set.InjOn (fun x : ℝ² => line[ℝ, v, x]) (X₁ : Set ℝ²) ∧
      D₀.card ≤ 81 * (D₀.filter (fun (e : Finset ℝ²) =>
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X₁)).card := by
  let L : Finset ℝ² → Finset ℝ² := fun e => T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))
  have hfib : ∀ K : AffineSubspace ℝ ℝ², (X₀.filter (fun x => line[ℝ, v, x] = K)).card ≤ 3 := by
    intro K
    set F := X₀.filter (fun x => line[ℝ, v, x] = K)
    by_cases hne : F.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hK : K = line[ℝ, v, x₀] := (Finset.mem_filter.mp hx₀).2.symm
      have hvF : v ∉ F := fun h => hvX₀ (Finset.mem_filter.mp h).1
      have hsub : insert v F ⊆ T.filter (fun p => p ∈ line[ℝ, v, x₀]) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with hpv | hpF
        · rw [hpv]
          exact Finset.mem_filter.mpr ⟨hvT, left_mem_affineSpan_pair ℝ v x₀⟩
        · obtain ⟨hpX, hpK⟩ := Finset.mem_filter.mp hpF
          refine Finset.mem_filter.mpr ⟨hX₀T hpX, ?_⟩
          rw [← hK, ← hpK]
          exact right_mem_affineSpan_pair ℝ v p
      have hle4 := line_card T hcap v x₀
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvF] at hcard
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  let w : D₀ → Fin 4 → ℝ² := fun e j =>
    (L e.1).toList[j.1]'(by rw [Finset.length_toList, (hD₀ e.1 e.2).2.1]; exact j.2)
  have hw_mem_L : ∀ (e : D₀) (j : Fin 4), w e j ∈ L e.1 := fun e j =>
    Finset.mem_toList.mp (List.getElem_mem _)
  have hw_X₀ : ∀ (e : D₀) (j : Fin 4), w e j ∈ X₀ := fun e j =>
    (hD₀ e.1 e.2).2.2.1 (hw_mem_L e j)
  have hw_inj : ∀ e : D₀, Function.Injective (fun j : Fin 4 => line[ℝ, v, w e j]) := by
    intro e j1 j2 hline
    dsimp only at hline
    by_contra hne
    have hnodup : (L e.1).toList.Nodup := Finset.nodup_toList _
    have hxy : w e j1 ≠ w e j2 := by
      intro heq
      have hidx : j1.1 = j2.1 :=
        (List.Nodup.getElem_inj_iff hnodup).mp heq
      exact hne (Fin.ext hidx)
    obtain ⟨a, b, hab, heq_ab⟩ := Finset.card_eq_two.mp (hD₀ e.1 e.2).1
    have hspan_e : affineSpan ℝ (e.1 : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
      rw [heq_ab, Finset.coe_pair]
    have hx_mem : w e j1 ∈ affineSpan ℝ ({a, b} : Set ℝ²) :=
      hspan_e ▸ (Finset.mem_filter.mp (hw_mem_L e j1)).2
    have hy_mem : w e j2 ∈ affineSpan ℝ ({a, b} : Set ℝ²) :=
      hspan_e ▸ (Finset.mem_filter.mp (hw_mem_L e j2)).2
    have hxy_span : affineSpan ℝ ({w e j1, w e j2} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) :=
      affineSpan_pair_eq_of_mem hab hxy hx_mem hy_mem
    have hvx : v ≠ w e j1 := fun h =>
      (hD₀ e.1 e.2).2.2.2 (h ▸ (Finset.mem_filter.mp (hw_mem_L e j1)).2)
    have hxy_line : affineSpan ℝ ({w e j1, w e j2} : Set ℝ²) = line[ℝ, v, w e j1] :=
      affineSpan_pair_eq_of_mem hvx hxy
        (right_mem_affineSpan_pair ℝ v (w e j1))
        (hline ▸ right_mem_affineSpan_pair ℝ v (w e j2))
    have hv_in : v ∈ affineSpan ℝ (e.1 : Set ℝ²) := by
      rw [hspan_e, ← hxy_span, hxy_line]
      exact left_mem_affineSpan_pair ℝ v (w e j1)
    exact (hD₀ e.1 e.2).2.2.2 hv_in
  obtain ⟨X₁, hX₁sub, hX₁inj, D₁, hD₁sub, hD₁card, hD₁mem⟩ :=
    thin_three_four X₀ (fun x : ℝ² => line[ℝ, v, x]) D₀ w hfib hw_X₀ hw_inj
  refine ⟨X₁, hX₁sub, hX₁inj, ?_⟩
  have hD₁filt : D₁ ⊆ D₀.filter (fun e => L e ⊆ X₁) := by
    intro e he
    refine Finset.mem_filter.mpr ⟨hD₁sub he, fun z hz => ?_⟩
    have hzL : z ∈ (L e).toList := Finset.mem_toList.mpr hz
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hzL
    have hidx4 : idx < 4 := by
      rw [Finset.length_toList, (hD₀ e (hD₁sub he)).2.1] at hidx
      exact hidx
    have := hD₁mem ⟨e, hD₁sub he⟩ he ⟨idx, hidx4⟩
    simpa only [w, hget] using this
  exact hD₁card.trans (Nat.mul_le_mul_left 81 (Finset.card_le_card hD₁filt))

end Erdos101Thin81

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H1 := by
  classical
  intro T R hcap hRT D hD
  induction R using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨T, by simp, fun v hv => by simp at hv, ?_⟩
    have hfilt : D.filter (fun (e : Finset ℝ²) => T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ T) = D :=
      Finset.filter_true_of_mem fun _ _ => Finset.filter_subset _ _
    simp [hfilt]
  | insert v R' hvR' ih =>
    have hR'T : R' ⊆ T := (Finset.subset_insert v R').trans hRT
    have hvT : v ∈ T := hRT (Finset.mem_insert_self v R')
    have hD' : ∀ e ∈ D, e.card = 2 ∧
        (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
        ∀ u ∈ R', u ∉ affineSpan ℝ (e : Set ℝ²) := fun e he =>
      ⟨(hD e he).1, (hD e he).2.1, fun u hu => (hD e he).2.2 u (Finset.mem_insert_of_mem hu)⟩
    obtain ⟨X₀, hX₀sub, hX₀inj, hX₀card⟩ := ih hR'T D hD'
    let D₀ := D.filter (fun (e : Finset ℝ²) => T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X₀)
    let X₀' := X₀.erase v
    have hX₀'sub : X₀' ⊆ T \ insert v R' := by
      intro x hx
      obtain ⟨hxv, hxX₀⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxT, hxR'⟩ := Finset.mem_sdiff.mp (hX₀sub hxX₀)
      exact Finset.mem_sdiff.mpr ⟨hxT, fun h => by
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact hxv rfl
        · exact hxR' h'⟩
    have hX₀'T : X₀' ⊆ T := hX₀'sub.trans Finset.sdiff_subset
    have hD₀_ok : ∀ e ∈ D₀, e.card = 2 ∧
        (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X₀' ∧
        v ∉ affineSpan ℝ (e : Set ℝ²) := by
      intro e he
      obtain ⟨heD, hLeX₀⟩ := Finset.mem_filter.mp he
      have hv_not : v ∉ affineSpan ℝ (e : Set ℝ²) :=
        (hD e heD).2.2 v (Finset.mem_insert_self v R')
      refine ⟨(hD e heD).1, (hD e heD).2.1, ?_, hv_not⟩
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun hzv => hv_not (hzv ▸ (Finset.mem_filter.mp hz).2), hLeX₀ hz⟩
    obtain ⟨X₁, hX₁X₀', hX₁v, hX₁card⟩ :=
      Erdos101Thin81.thin_step T X₀' hcap hX₀'T v hvT (Finset.notMem_erase v X₀) D₀ hD₀_ok
    have hX₁X₀ : X₁ ⊆ X₀ := hX₁X₀'.trans (Finset.erase_subset v X₀)
    have hD₁eq : D₀.filter (fun (e : Finset ℝ²) => T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X₁) =
        D.filter (fun (e : Finset ℝ²) => T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X₁) := by
      ext e
      simp only [D₀, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.trans hX₁X₀⟩, h3⟩⟩
    refine ⟨X₁, hX₁X₀'.trans hX₀'sub, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huR'
      · exact hX₁v
      · exact (hX₀inj u huR').mono (Finset.coe_subset.mpr hX₁X₀)
    · rw [Finset.card_insert_of_notMem hvR', pow_succ, mul_assoc]
      rw [hD₁eq] at hX₁card
      exact hX₀card.trans (Nat.mul_le_mul_left (81 ^ R'.card) hX₁card)
