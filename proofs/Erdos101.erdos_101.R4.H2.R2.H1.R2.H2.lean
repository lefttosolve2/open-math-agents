import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2

-- Step Erdos101.erdos_101.R4.H2.R2.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R4.H2.R2.H1.R2
-- Credit: @tarnhold

open scoped Classical in
private noncomputable def greedySubspace {ι α β : Type} (B : Finset α)
    (allowed : α → β → Prop) (v : β → ι → ℝ) :
    ∀ k : ℕ, (Fin k → ↥B) → Submodule ℝ (ι → ℝ)
  | 0, _ => ⊥
  | k + 1, pre =>
    let U := greedySubspace B allowed v k (fun j => pre j.castSucc)
    if h : ∃ p : β, allowed (pre (Fin.last k)).val p ∧ v p ∉ U then
      U ⊔ Submodule.span ℝ {v (Classical.choose h)}
    else
      U

private lemma finrank_greedySubspace_le {ι α β : Type} [Fintype ι] (B : Finset α)
    (allowed : α → β → Prop) (v : β → ι → ℝ) :
    ∀ (k : ℕ) (pre : Fin k → ↥B), Module.finrank ℝ (greedySubspace B allowed v k pre) ≤ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro pre
    change Module.finrank ℝ (⊥ : Submodule ℝ (ι → ℝ)) ≤ 0
    rw [finrank_bot]
  | succ k ih =>
    intro pre
    set U := greedySubspace B allowed v k (fun j => pre j.castSucc)
    by_cases h : ∃ p : β, allowed (pre (Fin.last k)).val p ∧ v p ∉ U
    · set W := Submodule.span ℝ {v (Classical.choose h)}
      have heq : greedySubspace B allowed v (k + 1) pre = U ⊔ W := by
        dsimp [greedySubspace, U, W]
        exact dif_pos h
      rw [heq]
      have hU : Module.finrank ℝ U ≤ k := ih _
      have hW : Module.finrank ℝ W ≤ 1 := by
        calc
          Module.finrank ℝ W ≤ ({v (Classical.choose h)} : Set (ι → ℝ)).toFinset.card := finrank_span_le_card _
          _ = 1 := by simp
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq U W
      omega
    · have heq : greedySubspace B allowed v (k + 1) pre = U := by
        dsimp [greedySubspace, U]
        exact dif_neg h
      rw [heq]
      exact (ih _).trans (Nat.le_succ k)

private lemma greedy_extend {ι α β : Type} (B : Finset α) (allowed : α → β → Prop)
    (v : β → ι → ℝ) {m : ℕ} (s : Fin m → ↥B) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (∀ (j : ℕ) (hj : j < k),
        ∃ p : β, allowed (s ⟨j, lt_of_lt_of_le hj hk⟩).val p ∧
          v p ∉ greedySubspace B allowed v j
            (fun i => s ⟨i.val, lt_of_lt_of_le (lt_trans i.isLt hj) hk⟩)) →
      ∃ q : Fin k → β,
        (∀ i : Fin k, allowed (s ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val (q i)) ∧
        LinearIndependent ℝ (fun i : Fin k => v (q i)) ∧
        Submodule.span ℝ (Set.range (fun i : Fin k => v (q i))) =
          greedySubspace B allowed v k (fun i => s ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type, ?_⟩
    simp [greedySubspace]
  | succ k ih =>
    intro hk hstep
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    obtain ⟨q, hq_all, hq_ind, hq_span⟩ := ih hk' (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    let pre : Fin (k + 1) → ↥B := fun i => s ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    have hpre_cast : (fun j : Fin k => pre j.castSucc) =
        (fun i : Fin k => s ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) := by
      funext j; rfl
    have hex : ∃ p : β, allowed (pre (Fin.last k)).val p ∧
        v p ∉ greedySubspace B allowed v k (fun j => pre j.castSucc) := by
      rw [hpre_cast]
      exact hstep k (Nat.lt_succ_self k)
    let pLast : β := Classical.choose hex
    have hpLast_all : allowed (pre (Fin.last k)).val pLast := (Classical.choose_spec hex).1
    have hpLast_nmem : v pLast ∉ greedySubspace B allowed v k (fun j => pre j.castSucc) :=
      (Classical.choose_spec hex).2
    let q' : Fin (k + 1) → β := Fin.snoc q pLast
    refine ⟨q', ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [q', pre] using hpLast_all
      · intro j
        simpa [q'] using hq_all j
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : (∑ i : Fin k, g i.castSucc • v (q i)) + g (Fin.last k) • v pLast = 0 := by
        simpa [q', Fin.sum_univ_castSucc] using hg
      have hlast0 : g (Fin.last k) = 0 := by
        by_contra hne
        have hmem : v pLast ∈ Submodule.span ℝ (Set.range (fun i : Fin k => v (q i))) := by
          have heq : v pLast = -(g (Fin.last k))⁻¹ • (∑ i : Fin k, g i.castSucc • v (q i)) := by
            have h1 : g (Fin.last k) • v pLast = -(∑ i : Fin k, g i.castSucc • v (q i)) :=
              eq_neg_of_add_eq_zero_right hsum
            calc
              v pLast = (g (Fin.last k))⁻¹ • (g (Fin.last k) • v pLast) := by
                rw [inv_smul_smul₀ hne]
              _ = (g (Fin.last k))⁻¹ • (-(∑ i : Fin k, g i.castSucc • v (q i))) := by rw [h1]
              _ = -(g (Fin.last k))⁻¹ • (∑ i : Fin k, g i.castSucc • v (q i)) := by
                rw [smul_neg, neg_smul]
          rw [heq]
          apply Submodule.smul_mem
          apply Submodule.sum_mem
          intro i _
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [hq_span, ← hpre_cast] at hmem
        exact hpLast_nmem hmem
      have hsum0 : ∑ i : Fin k, g i.castSucc • v (q i) = 0 := by
        simpa [hlast0] using hsum
      have hinit0 := Fintype.linearIndependent_iff.mp hq_ind (fun i => g i.castSucc) hsum0
      intro i
      refine Fin.lastCases hlast0 hinit0 i
    · have hgd : greedySubspace B allowed v (k + 1) pre =
          greedySubspace B allowed v k (fun j => pre j.castSucc) ⊔ Submodule.span ℝ {v pLast} := by
        dsimp [greedySubspace]
        rw [dif_pos hex]
      rw [hgd, hpre_cast, ← hq_span]
      have hrange : Set.range (fun i : Fin (k + 1) => v (q' i)) =
          Set.range (fun i : Fin k => v (q i)) ∪ {v pLast} := by
        ext x
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.lastCases ?_ ?_ i
          · right; simp [q']
          · intro j; left; exact ⟨j, by simp [q']⟩
        · rintro (⟨j, rfl⟩ | rfl)
          · exact ⟨j.castSucc, by simp [q']⟩
          · exact ⟨Fin.last k, by simp [q']⟩
      rw [hrange, Submodule.span_union]

private lemma exists_nonzero_annihilator {ι : Type} [DecidableEq ι] [Fintype ι]
    (U : Submodule ℝ (ι → ℝ)) (hU : Module.finrank ℝ U < Fintype.card ι) :
    ∃ w : ι → ℝ, w ≠ 0 ∧ ∀ x ∈ U, ∑ j : ι, w j * x j = 0 := by
  have htop : U ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_pi] at hU
    exact lt_irrefl _ hU
  have : Nontrivial ((ι → ℝ) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr htop
  let b := Module.Basis.ofVectorSpace ℝ ((ι → ℝ) ⧸ U)
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ ((ι → ℝ) ⧸ U)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsub : Subsingleton ((ι → ℝ) ⧸ U) := b.repr.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton ((ι → ℝ) ⧸ U)
  let i0 := Classical.arbitrary (Module.Basis.ofVectorSpaceIndex ℝ ((ι → ℝ) ⧸ U))
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ := (b.coord i0).comp U.mkQ
  let w : ι → ℝ := fun j => φ (Pi.single j 1)
  have hφ_eq : ∀ x : ι → ℝ, φ x = ∑ j : ι, w j * x j := by
    intro x
    have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective U (b i0)
    have h1 : φ y = 1 := by
      change b.coord i0 (Submodule.Quotient.mk y) = 1
      rw [hy, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    have h0 : φ y = 0 := by
      rw [hφ_eq, hw0]
      simp
    linarith
  refine ⟨w, hw_ne, ?_⟩
  intro x hxU
  rw [← hφ_eq]
  change b.coord i0 (U.mkQ x) = 0
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hxU, map_zero]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2.H2 := by
  classical
  intro ι α β _ _ _ B allowed v ρ hρ hbad
  let m : ℕ := Fintype.card ι
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  by_cases hB0 : B.card = 0
  · let i0 : ι := Classical.arbitrary ι
    refine ⟨Pi.single i0 (1 : ℝ), ?_, ?_⟩
    · intro h0
      have := congrFun h0 i0
      simp at this
    · simp [hB0]
  have hBpos : 0 < B.card := Nat.pos_of_ne_zero hB0
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let BadI : Finset (ι → ↥B) :=
    Finset.univ.filter (fun t : ι → ↥B =>
      ∀ p : ι → β, (∀ i, allowed (t i).val (p i)) → ¬ LinearIndependent ℝ (fun i => v (p i)))
  let BadF : Finset (Fin m → ↥B) :=
    Finset.univ.filter (fun s : Fin m → ↥B =>
      ∀ p : Fin m → β, (∀ k, allowed (s k).val (p k)) → ¬ LinearIndependent ℝ (fun k => v (p k)))
  have hBad_card : BadI.card = BadF.card := by
    let eqv : (ι → ↥B) ≃ (Fin m → ↥B) := Equiv.arrowCongr e.symm (Equiv.refl ↥B)
    refine Finset.card_bij (fun t _ => t ∘ e) ?_ ?_ ?_
    · intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro p hp hind
      have hbadt := (Finset.mem_filter.mp ht).2
      refine hbadt (fun i => p (e.symm i)) (fun i => ?_) ?_
      · simpa using hp (e.symm i)
      · exact hind.comp e.symm e.symm.injective
    · intro t1 _ t2 _ h12
      funext i
      have := congrFun h12 (e.symm i)
      simpa using this
    · intro s hs
      refine ⟨s ∘ e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro p hp hind
        have hbads := (Finset.mem_filter.mp hs).2
        refine hbads (fun k => p (e k)) (fun k => ?_) ?_
        · simpa using hp (e k)
        · exact hind.comp e e.injective
      · funext k
        simp
  let BadAt : Fin m → Finset (Fin m → ↥B) := fun r =>
    Finset.univ.filter (fun s : Fin m → ↥B =>
      ∀ p : β, allowed (s r).val p →
        v p ∈ greedySubspace B allowed v r.val
          (fun j => s ⟨j.val, lt_trans j.isLt r.isLt⟩))
  have hcover : BadF ⊆ Finset.univ.biUnion BadAt := by
    intro s hs
    by_contra hnot
    simp only [BadAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists] at hnot
    have hstep : ∀ (j : ℕ) (hj : j < m),
        ∃ p : β, allowed (s ⟨j, hj⟩).val p ∧
          v p ∉ greedySubspace B allowed v j
            (fun i => s ⟨i.val, lt_trans i.isLt hj⟩) := by
      intro j hj
      have := hnot ⟨j, hj⟩
      push Not at this
      exact this
    obtain ⟨q, hq_all, hq_ind, _⟩ := greedy_extend B allowed v s m le_rfl hstep
    exact (Finset.mem_filter.mp hs).2 q hq_all hq_ind
  have hsum_r : ρ * (B.card : ℝ) ^ m ≤ ∑ r : Fin m, ((BadAt r).card : ℝ) := by
    have hleN : BadF.card ≤ ∑ r : Fin m, (BadAt r).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hleR : (BadF.card : ℝ) ≤ ∑ r : Fin m, ((BadAt r).card : ℝ) := by
      exact_mod_cast hleN
    have hbad' : ρ * (B.card : ℝ) ^ m ≤ (BadF.card : ℝ) := by
      rw [← hBad_card]
      exact hbad
    exact hbad'.trans hleR
  obtain ⟨r, _, hr_bd⟩ : ∃ r ∈ (Finset.univ : Finset (Fin m)),
      (ρ / (m : ℝ)) * (B.card : ℝ) ^ m ≤ ((BadAt r).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ r : Fin m, ((BadAt r).card : ℝ)) <
        ∑ _r : Fin m, (ρ / (m : ℝ)) * (B.card : ℝ) ^ m :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r hr => hno r hr)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hring : (m : ℝ) * ((ρ / (m : ℝ)) * (B.card : ℝ) ^ m) = ρ * (B.card : ℝ) ^ m := by
      field_simp
    linarith
  let Other := {k : Fin m // k ≠ r} → ↥B
  let combine : Other × ↥B → (Fin m → ↥B) := fun ⟨o, b⟩ k =>
    if h : k = r then b else o ⟨k, h⟩
  let split : (Fin m → ↥B) → Other × ↥B := fun s =>
    (fun k => s k.val, s r)
  have hcombine_split : ∀ s, combine (split s) = s := by
    intro s
    funext k
    dsimp [combine, split]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hsplit_combine : ∀ x, split (combine x) = x := by
    rintro ⟨o, b⟩
    apply Prod.ext
    · funext k
      dsimp [combine, split]
      rw [dif_neg k.property]
    · dsimp [combine, split]
      rw [dif_pos rfl]
  let prefOf : Other → (Fin r.val → ↥B) := fun o j =>
    o ⟨⟨j.val, lt_trans j.isLt r.isLt⟩, fun h => by
      have : j.val = r.val := congrArg Fin.val h
      exact (ne_of_lt j.isLt) this⟩
  let goodB : Other → Finset α := fun o =>
    B.filter (fun b => ∀ p : β, allowed b p →
      v p ∈ greedySubspace B allowed v r.val (prefOf o))
  have hBadAt_sum : (BadAt r).card = ∑ o : Other, (goodB o).card := by
    have h1 : (BadAt r).card =
        ((Finset.univ : Finset (Other × ↥B)).filter (fun x =>
          ∀ p : β, allowed x.2.val p →
            v p ∈ greedySubspace B allowed v r.val (prefOf x.1))).card := by
      refine Finset.card_bij (fun s _ => split s) ?_ ?_ ?_
      · intro s hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hs).2
      · intro s1 _ s2 _ h12
        rw [← hcombine_split s1, ← hcombine_split s2, h12]
      · intro x hx
        refine ⟨combine x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsplit_combine x⟩
        have hx' := (Finset.mem_filter.mp hx).2
        have hpref : (fun j : Fin r.val => combine x ⟨j.val, lt_trans j.isLt r.isLt⟩) = prefOf x.1 := by
          funext j
          dsimp [combine, prefOf]
          have hne : (⟨j.val, lt_trans j.isLt r.isLt⟩ : Fin m) ≠ r := fun h =>
            (ne_of_lt j.isLt) (congrArg Fin.val h)
          rw [dif_neg hne]
        have hsr : combine x r = x.2 := by simp [combine]
        simpa [hpref, hsr] using hx'
    rw [h1]
    have h2 : ((Finset.univ : Finset (Other × ↥B)).filter (fun x =>
        ∀ p : β, allowed x.2.val p →
          v p ∈ greedySubspace B allowed v r.val (prefOf x.1))).card =
        ∑ o : Other, ((Finset.univ : Finset ↥B).filter (fun b =>
          ∀ p : β, allowed b.val p →
            v p ∈ greedySubspace B allowed v r.val (prefOf o))).card := by
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.card_filter]
    rw [h2]
    refine Finset.sum_congr rfl fun o _ => ?_
    refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨b.property, (Finset.mem_filter.mp hb).2⟩
    · intro b1 _ b2 _ h12
      exact Subtype.ext h12
    · intro b hb
      obtain ⟨hbB, hbp⟩ := Finset.mem_filter.mp hb
      exact ⟨⟨b, hbB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp⟩, rfl⟩
  have hOther_card : Fintype.card Other = B.card ^ (m - 1) := by
    have hc : Fintype.card {k : Fin m // k ≠ r} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [Fintype.card_fun, hc, Fintype.card_coe]
  have hOther_ne : (Finset.univ : Finset Other).Nonempty := by
    have : Nonempty ↥B := ⟨⟨Classical.choose (Finset.card_pos.mp hBpos),
      Classical.choose_spec (Finset.card_pos.mp hBpos)⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨o, _, ho_bd⟩ : ∃ o ∈ (Finset.univ : Finset Other),
      (ρ / (m : ℝ)) * (B.card : ℝ) ≤ ((goodB o).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ o : Other, ((goodB o).card : ℝ)) <
        ∑ _o : Other, (ρ / (m : ℝ)) * (B.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hOther_ne (fun o ho => hno o ho)
    rw [Finset.sum_const, Finset.card_univ, hOther_card, nsmul_eq_mul] at hlt
    have hpow : ((B.card ^ (m - 1) : ℕ) : ℝ) * ((ρ / (m : ℝ)) * (B.card : ℝ)) =
        (ρ / (m : ℝ)) * (B.card : ℝ) ^ m := by
      push_cast
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      calc
        (B.card : ℝ) ^ (m - 1) * ((ρ / (m : ℝ)) * (B.card : ℝ))
            = (ρ / (m : ℝ)) * ((B.card : ℝ) ^ (m - 1) * (B.card : ℝ)) := by ring
        _ = (ρ / (m : ℝ)) * (B.card : ℝ) ^ (m - 1 + 1) := by rw [pow_succ]
        _ = (ρ / (m : ℝ)) * (B.card : ℝ) ^ m := by rw [hm1]
    have hBadAtR : ((BadAt r).card : ℝ) = ∑ o : Other, ((goodB o).card : ℝ) := by
      exact_mod_cast hBadAt_sum
    linarith
  have hfinrank : Module.finrank ℝ (greedySubspace B allowed v r.val (prefOf o)) < Fintype.card ι :=
    lt_of_le_of_lt (finrank_greedySubspace_le B allowed v r.val (prefOf o)) r.isLt
  obtain ⟨w, hw_ne, hw_ann⟩ := exists_nonzero_annihilator (greedySubspace B allowed v r.val (prefOf o)) hfinrank
  refine ⟨w, hw_ne, ?_⟩
  have hsub : goodB o ⊆ B.filter (fun b => ∀ p, allowed b p → ∑ j, w j * v p j = 0) := by
    intro b hb
    obtain ⟨hbB, hbp⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hbB, fun p hp => hw_ann (v p) (hbp p hp)⟩
  have hcard_le : ((goodB o).card : ℝ) ≤
      ((B.filter (fun b => ∀ p, allowed b p → ∑ j, w j * v p j = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact ho_bd.trans hcard_le
