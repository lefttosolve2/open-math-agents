import OMAReductions.R_mo_478719_R1

/-!
# Proof of `OMA.R_mo_478719_R1.H2`

We construct a finite-output prediction strategy `g : List X → Finset X` achieving win
guarantee `(n - k : ℕ) / (n + 1)` whenever `Cardinal.mk X = Cardinal.aleph k`.

By induction on `k`, any type `X` with `Cardinal.mk X ≤ Cardinal.aleph k` admits a map
`G : Finset X → Finset X` such that `S ⊆ G S` for all `S` and at most `k + 1` elements `y ∈ S`
satisfy `y ∉ G (S.erase y)`. Symmetrizing `win s w (fun l => G l.toFinset) n []` over swaps
of coordinate `0` with `i : Fin (n + 1)` gives at least `n - k` winning coordinates per tuple.
-/

namespace OMA.P_mo_478719_R1_H2

open OMA.S_mo_478719
open scoped Cardinal
open Classical

private lemma finset_max_r {X : Type} (r : X → X → Prop) [hr : IsWellOrder X r] :
    ∀ S : Finset X, S.Nonempty → ∃ m ∈ S, ∀ z ∈ S, r z m ∨ z = m := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro h
      exact (Finset.not_nonempty_empty h).elim
  | @insert a S ha ih =>
      intro _
      by_cases hS : S.Nonempty
      · obtain ⟨m, hmS, hm⟩ := ih hS
        by_cases ham : r a m
        · refine ⟨m, Finset.mem_insert_of_mem hmS, fun z hz => ?_⟩
          rcases Finset.mem_insert.mp hz with rfl | hzS
          · exact Or.inl ham
          · exact hm z hzS
        · by_cases hma : r m a
          · refine ⟨a, Finset.mem_insert_self a S, fun z hz => ?_⟩
            rcases Finset.mem_insert.mp hz with rfl | hzS
            · exact Or.inr rfl
            · rcases hm z hzS with hzm | rfl
              · exact Or.inl (IsTrans.trans z m a hzm hma)
              · exact Or.inl hma
          · have heq : a = m := hr.trichotomous a m ham hma
            subst heq
            refine ⟨a, Finset.mem_insert_self a S, fun z hz => ?_⟩
            rcases Finset.mem_insert.mp hz with rfl | hzS
            · exact Or.inr rfl
            · exact hm z hzS
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        refine ⟨a, Finset.mem_singleton_self a, fun z hz => ?_⟩
        rw [Finset.mem_singleton.mp hz]
        exact Or.inr rfl

private lemma exists_finset_predictor :
    ∀ (k : ℕ) (X : Type), Cardinal.mk X ≤ Cardinal.aleph k →
      ∃ G : Finset X → Finset X,
        (∀ S : Finset X, S ⊆ G S) ∧
        (∀ S : Finset X, (S.filter (fun y => y ∉ G (S.erase y))).card ≤ k + 1)
  | 0, X, hcard => by
      have hle : Cardinal.mk X ≤ Cardinal.aleph0 := by simpa [Cardinal.aleph_zero] using hcard
      have : Countable X := Cardinal.mk_le_aleph0_iff.mp hle
      obtain ⟨f, hf⟩ := exists_injective_nat X
      let G : Finset X → Finset X := fun S =>
        if h : S.Nonempty then
          ((Finset.finite_toSet (Finset.range (S.sup' h f + 1))).preimage hf.injOn).toFinset
        else ∅
      refine ⟨G, ?_, ?_⟩
      · intro S y hy
        have hne : S.Nonempty := ⟨y, hy⟩
        dsimp only [G]
        rw [dif_pos hne, Set.Finite.mem_toFinset]
        simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
        exact Finset.le_sup' f hy
      · intro S
        by_cases hne : S.Nonempty
        · obtain ⟨m, hmS, hm⟩ := Finset.exists_mem_eq_sup' hne f
          have hsub : S.filter (fun y => y ∉ G (S.erase y)) ⊆ {m} := by
            intro y hy
            rw [Finset.mem_filter] at hy
            rcases hy with ⟨hyS, hynot⟩
            rw [Finset.mem_singleton]
            by_contra hym
            have hmem_erase : m ∈ S.erase y := Finset.mem_erase.mpr ⟨Ne.symm hym, hmS⟩
            have hne' : (S.erase y).Nonempty := ⟨m, hmem_erase⟩
            apply hynot
            dsimp only [G]
            rw [dif_pos hne', Set.Finite.mem_toFinset]
            simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
            calc
              f y ≤ S.sup' hne f := Finset.le_sup' f hyS
              _ = f m := hm
              _ ≤ (S.erase y).sup' hne' f := Finset.le_sup' f hmem_erase
          exact (Finset.card_le_card hsub).trans (by simp)
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne
          simp
  | k + 1, X, hcard => by
      obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq X
      have : IsWellOrder X r := hr
      have hseg : ∀ m : X, Cardinal.mk {y : X // r y m} ≤ Cardinal.aleph k := by
        intro m
        have hlt_ord : Ordinal.type (Subrel r (fun y => r y m)) < (Cardinal.aleph (k + 1)).ord := by
          change (Ordinal.typein r).toRelEmbedding m < (Cardinal.aleph (k + 1)).ord
          exact (Ordinal.typein_lt_type r m).trans_le (hord ▸ Cardinal.ord_le_ord.mpr hcard)
        have hlt_card : Cardinal.mk {y : X // r y m} < Cardinal.aleph (↑k + 1 : Ordinal) := by
          have hc := Cardinal.lt_ord.mp hlt_ord
          rw [Ordinal.card_type] at hc
          simpa [Nat.cast_add, Nat.cast_one] using hc
        rw [← Cardinal.succ_aleph] at hlt_card
        exact Order.lt_succ_iff.mp hlt_card
      choose Gm hGm using fun m : X => exists_finset_predictor k {y : X // r y m} (hseg m)
      let G : Finset X → Finset X := fun S =>
        if h : S.Nonempty then
          let m := (finset_max_r r S h).choose
          insert m ((Gm m (S.subtype (fun y => r y m))).image Subtype.val)
        else ∅
      refine ⟨G, ?_, ?_⟩
      · intro S y hy
        have hne : S.Nonempty := ⟨y, hy⟩
        dsimp only [G]
        rw [dif_pos hne]
        set m := (finset_max_r r S hne).choose
        have hm_max := (finset_max_r r S hne).choose_spec.2
        rcases hm_max y hy with hym | rfl
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨y, hym⟩, ?_, rfl⟩)
          exact (hGm m).1 (S.subtype (fun z => r z m)) (Finset.mem_subtype.mpr hy)
        · exact Finset.mem_insert_self _ _
      · intro S
        by_cases hne : S.Nonempty
        · set m := (finset_max_r r S hne).choose
          have hmS : m ∈ S := (finset_max_r r S hne).choose_spec.1
          have hm_max : ∀ z ∈ S, r z m ∨ z = m := (finset_max_r r S hne).choose_spec.2
          let U : Finset {y : X // r y m} := S.subtype (fun z => r z m)
          let B : Finset {y : X // r y m} := U.filter (fun z => z ∉ Gm m (U.erase z))
          have hBcard : B.card ≤ k + 1 := by
            convert (hGm m).2 U
          have hsub : S.filter (fun y => y ∉ G (S.erase y)) ⊆ insert m (B.image Subtype.val) := by
            intro y hy
            rw [Finset.mem_filter] at hy
            rcases hy with ⟨hyS, hynot⟩
            rcases hm_max y hyS with hym | hym
            · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨y, hym⟩, ?_, rfl⟩)
              have hne_ym : y ≠ m := fun h => by subst h; exact irrefl (r := r) m hym
              have hm_erase : m ∈ S.erase y := Finset.mem_erase.mpr ⟨hne_ym.symm, hmS⟩
              have hne' : (S.erase y).Nonempty := ⟨m, hm_erase⟩
              set m' := (finset_max_r r (S.erase y) hne').choose
              have hm'_mem : m' ∈ S.erase y := (finset_max_r r (S.erase y) hne').choose_spec.1
              have hm'_max : ∀ z ∈ S.erase y, r z m' ∨ z = m' :=
                (finset_max_r r (S.erase y) hne').choose_spec.2
              have hm'_eq : m' = m := by
                rcases hm_max m' (Finset.mem_of_mem_erase hm'_mem) with h1 | h1
                · rcases hm'_max m hm_erase with h2 | h2
                  · exact (irrefl (r := r) m' (IsTrans.trans m' m m' h1 h2)).elim
                  · exact h2.symm
                · exact h1
              have herase_sub : (S.erase y).subtype (fun z => r z m) = U.erase ⟨y, hym⟩ := by
                ext ⟨z, hz⟩
                simp [U, Finset.mem_erase, Subtype.ext_iff]
              have hynot' : ⟨y, hym⟩ ∉ Gm m (U.erase ⟨y, hym⟩) := by
                intro hmem
                apply hynot
                dsimp only [G]
                rw [dif_pos hne']
                change y ∈ insert m' ((Gm m' ((S.erase y).subtype (fun z => r z m'))).image Subtype.val)
                rw [hm'_eq, herase_sub]
                refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨y, hym⟩, ?_, rfl⟩)
                convert hmem
              exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr hyS, hynot'⟩
            · rw [hym]
              exact Finset.mem_insert_self _ _
          calc
            (S.filter (fun y => y ∉ G (S.erase y))).card
              ≤ (insert m (B.image Subtype.val)).card := Finset.card_le_card hsub
            _ ≤ (B.image Subtype.val).card + 1 := Finset.card_insert_le _ _
            _ ≤ B.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ ≤ (k + 1) + 1 := Nat.add_le_add_right hBcard 1
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne
          simp

private lemma win_eq {X : Type} (s : Finset X) (w : X → ℝ) (G : Finset X → Finset X) :
    ∀ (m : ℕ) (l : List X),
      win s w (fun lst => G lst.toFinset) m l =
        ∑ f : Fin (m + 1) → s, (∏ j : Fin (m + 1), w (f j)) *
          if (f 0 : X) ∈ G (((Finset.univ.erase (0 : Fin (m + 1))).image (fun j => (f j : X))) ∪ l.toFinset)
          then (1 : ℝ) else 0
  | 0, l => by
      simp only [win]
      let e : (Fin 1 → s) ≃ s :=
        { toFun := fun f => f 0
          invFun := fun y _ => y
          left_inv := fun f => by ext i; fin_cases i; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e _ (fun y => w y * if (y : X) ∈ G l.toFinset then (1 : ℝ) else 0)]
      · rw [Finset.sum_coe_sort s (fun y => w y * if y ∈ G l.toFinset then (1 : ℝ) else 0)]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · intro f
        simp [e]
  | m + 1, l => by
      simp only [win]
      have ih := fun x : X => win_eq s w G m (x :: l)
      calc
        ∑ x ∈ s, w x * win s w (fun lst => G lst.toFinset) m (x :: l)
          = ∑ x : s, w x * ∑ f : Fin (m + 1) → s, (∏ j : Fin (m + 1), w (f j)) *
              if (f 0 : X) ∈ G (((Finset.univ.erase (0 : Fin (m + 1))).image (fun j => (f j : X))) ∪ (x.1 :: l).toFinset)
              then (1 : ℝ) else 0 := by
              rw [← Finset.sum_coe_sort s]
              refine Finset.sum_congr rfl fun x _ => by rw [ih x.1]
        _ = ∑ p : s × (Fin (m + 1) → s),
              (w p.1 * ∏ j : Fin (m + 1), w (p.2 j)) *
                if (p.2 0 : X) ∈ G (((Finset.univ.erase (0 : Fin (m + 1))).image (fun j => (p.2 j : X))) ∪ (p.1.1 :: l).toFinset)
                then (1 : ℝ) else 0 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => by ring
        _ = ∑ f : Fin (m + 2) → s, (∏ j : Fin (m + 2), w (f j)) *
              if (f 0 : X) ∈ G (((Finset.univ.erase (0 : Fin (m + 2))).image (fun j => (f j : X))) ∪ l.toFinset)
              then (1 : ℝ) else 0 := by
              let e : (Fin (m + 2) → s) ≃ s × (Fin (m + 1) → s) :=
                { toFun := fun f => (f (Fin.last (m + 1)), fun j => f j.castSucc)
                  invFun := fun p => Fin.snoc p.2 p.1
                  left_inv := fun f => by
                    ext i
                    induction i using Fin.lastCases with
                    | last => simp
                    | cast j => simp
                  right_inv := fun p => Prod.ext (by simp) (by ext j; simp) }
              symm
              refine Fintype.sum_equiv e _ _ fun f => ?_
              have hprod : ∏ j : Fin (m + 2), w (f j) =
                  w (f (Fin.last (m + 1))) * ∏ j : Fin (m + 1), w (f j.castSucc) := by
                rw [Fin.prod_univ_castSucc, mul_comm]
              have hzero : (f 0 : X) = (f (0 : Fin (m + 1)).castSucc : X) := by
                simp [Fin.castSucc_zero]
              have hset : ((Finset.univ.erase (0 : Fin (m + 2))).image (fun j => (f j : X))) ∪ l.toFinset =
                  ((Finset.univ.erase (0 : Fin (m + 1))).image (fun j => (f j.castSucc : X))) ∪
                    ((f (Fin.last (m + 1)) : X) :: l).toFinset := by
                ext z
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
                  List.toFinset_cons, Finset.mem_insert, and_true]
                constructor
                · rintro (⟨j, hj0, hfz⟩ | hzl)
                  · induction j using Fin.lastCases with
                    | last => exact Or.inr (Or.inl hfz.symm)
                    | cast k =>
                      refine Or.inl ⟨k, ?_, hfz⟩
                      intro hk0
                      exact hj0 (by rw [hk0, Fin.castSucc_zero])
                  · exact Or.inr (Or.inr hzl)
                · rintro (⟨k, hk0, hfz⟩ | hzl | hzl)
                  · refine Or.inl ⟨k.castSucc, ?_, hfz⟩
                    intro h0
                    apply hk0
                    exact Fin.castSucc_inj.mp (h0.trans Fin.castSucc_zero.symm)
                  · refine Or.inl ⟨Fin.last (m + 1), ?_, hzl.symm⟩
                    intro h0
                    have := congrArg Fin.val h0
                    simp at this
                  · exact Or.inr hzl
              simp only [e, Equiv.coe_fn_mk, hprod, hzero, hset]

private lemma prod_sum_eq_pow {α : Type*} (s : Finset α) (w : α → ℝ) (n : ℕ) :
    ∑ f : Fin n → s, (∏ j : Fin n, w (f j)) = (∑ x ∈ s, w x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      let e : (Fin (n + 1) → s) ≃ s × (Fin n → s) :=
        { toFun := fun f => (f 0, fun j => f j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext i; induction i using Fin.cases <;> simp
          right_inv := fun p => Prod.ext (by simp) (by ext j; simp) }
      rw [Fintype.sum_equiv e _ (fun p => w p.1 * ∏ j : Fin n, w (p.2 j))
        (fun f => by simp [e, Fin.prod_univ_succ])]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ih, ← Finset.sum_mul, Finset.sum_coe_sort, pow_succ']

private lemma tuple_good_count {X : Type} {k n : ℕ} {G : Finset X → Finset X}
    (hGsub : ∀ S : Finset X, S ⊆ G S)
    (hGcard : ∀ S : Finset X, (S.filter (fun y => y ∉ G (S.erase y))).card ≤ k + 1)
    (x : Fin (n + 1) → X) :
    n - k ≤ (Finset.univ.filter (fun i : Fin (n + 1) =>
      x i ∈ G ((Finset.univ.erase i).image x))).card := by
  let S : Finset X := Finset.univ.image x
  let badI : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun i : Fin (n + 1) => x i ∉ G ((Finset.univ.erase i).image x))
  have hbad : badI.card ≤ k + 1 := by
    refine (Finset.card_le_card_of_injOn x ?_ ?_).trans (hGcard S)
    · intro i hi
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hi
      have hiNot : x i ∉ G ((Finset.univ.erase i).image x) := hi.2
      have hnot_in : x i ∉ (Finset.univ.erase i).image x :=
        fun h => hiNot (hGsub _ h)
      have heq : (Finset.univ.erase i).image x = S.erase (x i) := by
        ext y
        simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          refine ⟨fun h => hnot_in (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, h⟩), j, rfl⟩
        · rintro ⟨hy, j, hxj⟩
          exact ⟨j, fun h => hy (by rw [← hxj, h]), hxj⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), by simpa [heq] using hiNot⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hi₁
      by_contra hne
      have hmem : x i₁ ∈ (Finset.univ.erase i₁).image x :=
        Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩, heq.symm⟩
      exact hi₁.2 (hGsub _ hmem)
  have hsum :
      (Finset.univ.filter (fun i : Fin (n + 1) => x i ∈ G ((Finset.univ.erase i).image x))).card +
        badI.card = n + 1 := by
    simpa [badI, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
        (p := fun i => x i ∈ G ((Finset.univ.erase i).image x))
  omega

end OMA.P_mo_478719_R1_H2

theorem OMA.solution : OMA.R_mo_478719_R1.H2 := by
  classical
  intro k n X hcard
  obtain ⟨G, hGsub, hGcard⟩ :=
    OMA.P_mo_478719_R1_H2.exists_finset_predictor k X (le_of_eq hcard)
  refine ⟨fun l => G l.toFinset, ?_⟩
  intro s w hw0 hw1
  have hwin (i : Fin (n + 1)) :
      OMA.S_mo_478719.win s w (fun l => G l.toFinset) n [] =
        ∑ f : Fin (n + 1) → s, (∏ j : Fin (n + 1), w (f j)) *
          if (f i : X) ∈ G ((Finset.univ.erase i).image (fun j => (f j : X)))
          then (1 : ℝ) else 0 := by
    rw [OMA.P_mo_478719_R1_H2.win_eq]
    let e : (Fin (n + 1) → s) ≃ (Fin (n + 1) → s) :=
      { toFun := fun f j => f (Equiv.swap (0 : Fin (n + 1)) i j)
        invFun := fun f j => f (Equiv.swap (0 : Fin (n + 1)) i j)
        left_inv := fun f => by ext j; simp
        right_inv := fun f => by ext j; simp }
    refine Fintype.sum_equiv e _ _ fun f => ?_
    have hprod : ∏ j : Fin (n + 1), w (f j) =
        ∏ j : Fin (n + 1), w (f (Equiv.swap (0 : Fin (n + 1)) i j)) :=
      (Equiv.prod_comp (Equiv.swap (0 : Fin (n + 1)) i) (fun j => w (f j))).symm
    have hset : ((Finset.univ.erase (0 : Fin (n + 1))).image (fun j => (f j : X))) ∪ ([] : List X).toFinset =
        (Finset.univ.erase i).image (fun j => (f (Equiv.swap (0 : Fin (n + 1)) i j) : X)) := by
      ext z
      simp only [List.toFinset_nil, Finset.union_empty, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨j, hj0, hfz⟩
        refine ⟨Equiv.swap 0 i j, ?_, by simpa using hfz⟩
        intro hswap
        apply hj0
        have := congrArg (Equiv.swap (0 : Fin (n + 1)) i) hswap
        simpa using this
      · rintro ⟨j, hji, hfz⟩
        refine ⟨Equiv.swap 0 i j, ?_, hfz⟩
        intro hswap
        apply hji
        have := congrArg (Equiv.swap (0 : Fin (n + 1)) i) hswap
        simpa using this
    simp only [e, Equiv.coe_fn_mk, Equiv.swap_apply_right, hprod, hset]
  have hsum :
      ((n + 1 : ℕ) : ℝ) * OMA.S_mo_478719.win s w (fun l => G l.toFinset) n [] =
        ∑ f : Fin (n + 1) → s, (∏ j : Fin (n + 1), w (f j)) *
          ((Finset.univ.filter (fun i : Fin (n + 1) =>
            (f i : X) ∈ G ((Finset.univ.erase i).image (fun j => (f j : X))))).card : ℝ) := by
    calc
      ((n + 1 : ℕ) : ℝ) * OMA.S_mo_478719.win s w (fun l => G l.toFinset) n []
        = ∑ _i : Fin (n + 1), OMA.S_mo_478719.win s w (fun l => G l.toFinset) n [] := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin (n + 1), ∑ f : Fin (n + 1) → s, (∏ j : Fin (n + 1), w (f j)) *
            if (f i : X) ∈ G ((Finset.univ.erase i).image (fun j => (f j : X)))
            then (1 : ℝ) else 0 := Finset.sum_congr rfl fun i _ => hwin i
      _ = ∑ f : Fin (n + 1) → s, ∑ i : Fin (n + 1), (∏ j : Fin (n + 1), w (f j)) *
            if (f i : X) ∈ G ((Finset.univ.erase i).image (fun j => (f j : X)))
            then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ f : Fin (n + 1) → s, (∏ j : Fin (n + 1), w (f j)) *
            ((Finset.univ.filter (fun i : Fin (n + 1) =>
              (f i : X) ∈ G ((Finset.univ.erase i).image (fun j => (f j : X))))).card : ℝ) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            simp
  have hlower :
      ((n - k : ℕ) : ℝ) ≤
        ((n : ℝ) + 1) * OMA.S_mo_478719.win s w (fun l => G l.toFinset) n [] := by
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, hsum]
    calc
      ((n - k : ℕ) : ℝ)
        = (∑ f : Fin (n + 1) → s, ∏ j : Fin (n + 1), w (f j)) * ((n - k : ℕ) : ℝ) := by
            rw [OMA.P_mo_478719_R1_H2.prod_sum_eq_pow, hw1, one_pow, one_mul]
      _ = ∑ f : Fin (n + 1) → s, (∏ j : Fin (n + 1), w (f j)) * ((n - k : ℕ) : ℝ) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ f : Fin (n + 1) → s, (∏ j : Fin (n + 1), w (f j)) *
            ((Finset.univ.filter (fun i : Fin (n + 1) =>
              (f i : X) ∈ G ((Finset.univ.erase i).image (fun j => (f j : X))))).card : ℝ) := by
            refine Finset.sum_le_sum fun f _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ ?_
            · exact_mod_cast OMA.P_mo_478719_R1_H2.tuple_good_count hGsub hGcard (fun j => (f j : X))
            · exact Finset.prod_nonneg fun j _ => hw0 (f j).1 (f j).2
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  simpa [mul_comm] using hlower
