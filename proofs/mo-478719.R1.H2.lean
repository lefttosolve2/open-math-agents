import OMAReductions.R_mo_478719_R1

/-!
# Proof of H2 for MathOverflow 478719 R1

Proves that for every `k, n : ℕ` and type `X` with `Cardinal.mk X = Cardinal.aleph k`,
`((n - k : ℕ) : ℝ) / (n + 1) ∈ guarantees X n`.

The proof has two parts:
1. Kuratowski free-set lemma by induction on `k`: whenever `Cardinal.mk X ≤ Cardinal.aleph k`,
   there exists `f : Finset X → Finset X` such that every finite set `A : Finset X` has at most
   `k + 1` elements `a ∈ A` with `a ∉ f (A.erase a)`.
2. Exchangeability: setting `g l := l.toFinset ∪ f l.toFinset`, every `(n + 1)`-tuple of draws
   from `s` wins for at least `n - k` of the `n + 1` coordinate swaps `Equiv.swap 0 j`, so
   averaging over `j : Fin (n + 1)` gives `win s w g n [] ≥ (n - k) / (n + 1)`.
-/

namespace Mo478719R1H2

open OMA.S_mo_478719 Finset
open scoped Cardinal Classical

private lemma kuratowski_pullback {X Y : Type} (e : X ↪ Y) {k : ℕ}
    (f : Finset Y → Finset Y)
    (hf : ∀ B : Finset Y, (B.filter (fun b => b ∉ f (B.erase b))).card ≤ k + 1) :
    ∃ g : Finset X → Finset X,
      ∀ A : Finset X, (A.filter (fun a => a ∉ g (A.erase a))).card ≤ k + 1 := by
  let g : Finset X → Finset X := fun S => (f (S.map e)).preimage e e.injective.injOn
  refine ⟨g, fun A => ?_⟩
  have hsub : (A.filter (fun a => a ∉ g (A.erase a))).map e ⊆
      (A.map e).filter (fun b => b ∉ f ((A.map e).erase b)) := by
    intro b hb
    rcases mem_map.mp hb with ⟨a, ha, rfl⟩
    rw [mem_filter] at ha ⊢
    refine ⟨mem_map_of_mem e ha.1, ?_⟩
    intro hmem
    apply ha.2
    simp only [g, mem_preimage]
    have herase : (A.erase a).map e = (A.map e).erase (e a) := by
      ext y
      simp only [mem_map, mem_erase]
      constructor
      · rintro ⟨x, ⟨hxne, hxA⟩, rfl⟩
        exact ⟨fun h => hxne (e.injective h), ⟨x, hxA, rfl⟩⟩
      · rintro ⟨hyne, ⟨x, hxA, rfl⟩⟩
        exact ⟨x, ⟨fun h => hyne (congrArg e h), hxA⟩, rfl⟩
    rwa [herase]
  calc (A.filter (fun a => a ∉ g (A.erase a))).card
      = ((A.filter (fun a => a ∉ g (A.erase a))).map e).card := (card_map e).symm
    _ ≤ ((A.map e).filter (fun b => b ∉ f ((A.map e).erase b))).card := card_le_card hsub
    _ ≤ k + 1 := hf (A.map e)

private lemma kuratowski : ∀ (k : ℕ) (X : Type), Cardinal.mk X ≤ Cardinal.aleph k →
    ∃ f : Finset X → Finset X,
      ∀ A : Finset X, (A.filter (fun a => a ∉ f (A.erase a))).card ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro X hX
    have hle : Cardinal.mk X ≤ Cardinal.mk ℕ := by
      simpa [Cardinal.aleph_zero, Cardinal.mk_nat] using hX
    rcases (show Nonempty (X ↪ ℕ) from hle) with ⟨e⟩
    let f : Finset ℕ → Finset ℕ := fun S =>
      if hS : S.Nonempty then Finset.range (S.max' hS + 1) else ∅
    have hf : ∀ B : Finset ℕ, (B.filter (fun b => b ∉ f (B.erase b))).card ≤ 1 := by
      intro B
      by_cases hB : B.Nonempty
      · let m := B.max' hB
        have hsub : B.filter (fun b => b ∉ f (B.erase b)) ⊆ {m} := by
          intro b hb
          rw [mem_filter] at hb
          rw [mem_singleton]
          by_contra hne
          apply hb.2
          have hm_mem : m ∈ B.erase b := mem_erase.mpr ⟨Ne.symm hne, max'_mem B hB⟩
          have hne' : (B.erase b).Nonempty := ⟨m, hm_mem⟩
          simp only [f, hne', ↓reduceDIte, mem_range]
          have hbm : b ≤ m := le_max' B b hb.1
          have hmle : m ≤ (B.erase b).max' hne' := le_max' (B.erase b) m hm_mem
          omega
        exact (card_le_card hsub).trans (by simp)
      · rw [not_nonempty_iff_eq_empty.mp hB]
        simp
    exact kuratowski_pullback e f (by convert hf)
  | succ k ih =>
    intro X hX
    let α : Type := (Cardinal.aleph (k + 1 : ℕ)).ord.ToType
    have hα_card : Cardinal.mk α = Cardinal.aleph (k + 1 : ℕ) := by
      simp [α, Cardinal.mk_toType, Cardinal.card_ord]
    have hle : Cardinal.mk X ≤ Cardinal.mk α := by rwa [hα_card]
    rcases (show Nonempty (X ↪ α) from hle) with ⟨e⟩
    have hIio : ∀ m : α, Cardinal.mk (Set.Iio m) ≤ Cardinal.aleph k := by
      intro m
      let a : Ordinal := (Ordinal.ToType.mk.symm m).1
      have ha_lt : a < (Cardinal.aleph (k + 1 : ℕ)).ord := (Ordinal.ToType.mk.symm m).2
      have hcard_lt : a.card < Cardinal.aleph (k + 1 : ℕ) := Cardinal.lt_ord.mp ha_lt
      have hequiv : Set.Iio m ≃ a.ToType :=
        { toFun := fun ⟨x, hx⟩ =>
            Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x).1,
              (Ordinal.ToType.mk.symm.lt_iff_lt).mpr hx⟩
          invFun := fun y =>
            ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1,
              Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp (Ordinal.ToType.mk.symm y).2) ha_lt)⟩,
              by
                change Ordinal.ToType.mk ⟨_, _⟩ < m
                rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
                exact Set.mem_Iio.mp (Ordinal.ToType.mk.symm y).2⟩
          left_inv := fun ⟨x, hx⟩ => by ext; simp
          right_inv := fun y => by simp }
      have hmk : Cardinal.mk (Set.Iio m) = a.card := by
        rw [Cardinal.mk_congr hequiv, Cardinal.mk_toType]
      rw [hmk]
      have hsucc : Cardinal.aleph (k + 1 : ℕ) = Order.succ (Cardinal.aleph k) := by
        rw [Nat.cast_add, Nat.cast_one, Cardinal.succ_aleph]
      exact Order.lt_succ_iff.mp (lt_of_lt_of_eq hcard_lt hsucc)
    choose f_seg hf_seg using fun m : α => ih (Set.Iio m) (hIio m)
    let restrict (m : α) (S : Finset α) : Finset (Set.Iio m) :=
      S.attach.filterMap (fun x => if h : x.1 < m then some ⟨x.1, h⟩ else none)
        (by
          intro a b y ha hb
          split_ifs at ha hb with ha' hb'
          · rcases Option.some.inj ha with rfl
            rcases Option.some.inj hb with heq
            exact Subtype.ext (congrArg (fun z : Set.Iio m => z.1) heq.symm)
          · cases hb
          · cases ha
          · cases ha)
    have hmem_restrict : ∀ (m : α) (S : Finset α) (x : Set.Iio m),
        x ∈ restrict m S ↔ x.1 ∈ S := by
      intro m S x
      simp only [restrict, mem_filterMap, mem_attach, true_and]
      constructor
      · rintro ⟨⟨y, hy⟩, h⟩
        split_ifs at h with hlt
        · rcases Option.some.inj h with rfl
          exact hy
      · intro hx
        refine ⟨⟨x.1, hx⟩, ?_⟩
        have hlt : x.1 < m := x.2
        simp [hlt]
    let f : Finset α → Finset α := fun S =>
      if hS : S.Nonempty then
        let m := S.max' hS
        (f_seg m (restrict m (S.erase m))).map ⟨Subtype.val, Subtype.val_injective⟩
      else ∅
    have hf : ∀ B : Finset α, (B.filter (fun b => b ∉ f (B.erase b))).card ≤ (k + 1) + 1 := by
      intro B
      by_cases hB : B.Nonempty
      · let m := B.max' hB
        let Bm : Finset (Set.Iio m) := restrict m (B.erase m)
        have hsub : B.filter (fun b => b ∉ f (B.erase b)) ⊆
            insert m ((Bm.filter (fun x => x ∉ f_seg m (Bm.erase x))).map
              ⟨Subtype.val, Subtype.val_injective⟩) := by
          intro b hb
          rw [mem_filter] at hb
          by_cases hbm : b = m
          · subst hbm; exact mem_insert_self m _
          · apply mem_insert_of_mem
            have hblt : b < m := lt_of_le_of_ne (le_max' B b hb.1) hbm
            rw [mem_map]
            refine ⟨⟨b, hblt⟩, ?_, rfl⟩
            rw [mem_filter]
            refine ⟨(hmem_restrict m (B.erase m) ⟨b, hblt⟩).mpr (mem_erase.mpr ⟨hbm, hb.1⟩), ?_⟩
            intro hmem
            apply hb.2
            have hm_mem : m ∈ B.erase b := mem_erase.mpr ⟨Ne.symm hbm, max'_mem B hB⟩
            have hne' : (B.erase b).Nonempty := ⟨m, hm_mem⟩
            have hmax' : (B.erase b).max' hne' = m := by
              apply le_antisymm
              · exact max'_le (B.erase b) hne' m fun x hx => le_max' B x (mem_of_mem_erase hx)
              · exact le_max' (B.erase b) m hm_mem
            simp only [f, hne', ↓reduceDIte]
            rw [mem_map]
            have hmem' : ∃ x ∈ f_seg ((B.erase b).max' hne')
                (restrict ((B.erase b).max' hne') ((B.erase b).erase ((B.erase b).max' hne'))),
                x.1 = b := by
              generalize hmx : (B.erase b).max' hne' = m'
              have hm' : m' = m := hmx ▸ hmax'
              subst hm'
              refine ⟨⟨b, hblt⟩, ?_, rfl⟩
              have hrest_eq : restrict m ((B.erase b).erase m) = Bm.erase ⟨b, hblt⟩ := by
                ext x
                simp only [Bm, mem_erase, hmem_restrict]
                constructor
                · rintro ⟨hxm, hxb, hxB⟩
                  exact ⟨fun h => hxb (congrArg Subtype.val h), hxm, hxB⟩
                · rintro ⟨hxb, hxm, hxB⟩
                  exact ⟨hxm, fun h => hxb (Subtype.ext h), hxB⟩
              rw [hrest_eq]
              exact hmem
            rcases hmem' with ⟨x, hx, hxb⟩
            exact ⟨x, hx, hxb⟩
        calc (B.filter (fun b => b ∉ f (B.erase b))).card
            ≤ (insert m ((Bm.filter (fun x => x ∉ f_seg m (Bm.erase x))).map
                ⟨Subtype.val, Subtype.val_injective⟩)).card := card_le_card hsub
          _ ≤ ((Bm.filter (fun x => x ∉ f_seg m (Bm.erase x))).map
                ⟨Subtype.val, Subtype.val_injective⟩).card + 1 := card_insert_le _ _
          _ = (Bm.filter (fun x => x ∉ f_seg m (Bm.erase x))).card + 1 := by rw [card_map]
          _ ≤ (k + 1) + 1 := by convert Nat.add_le_add_right (hf_seg m Bm) 1
      · rw [not_nonempty_iff_eq_empty.mp hB]
        simp
    exact kuratowski_pullback e f (by convert hf)

private lemma win_eq_sum_pi {X : Type} (s : Finset X) (w : X → ℝ) (g : List X → Finset X) :
    ∀ (n : ℕ) (l : List X),
      win s w g n l =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s),
          (∏ i : Fin (n + 1), w (x i)) *
            (if x 0 ∈ g (List.ofFn (fun i : Fin n => x i.succ) ++ l) then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro l
    simp only [win, List.ofFn_zero, List.nil_append]
    refine Finset.sum_bij (fun y _ => fun _ : Fin 1 => y) ?_ ?_ ?_ ?_
    · intro y hy
      exact Fintype.mem_piFinset.mpr fun _ => hy
    · intro y₁ _ y₂ _ h
      exact congrFun h 0
    · intro x hx
      refine ⟨x 0, Fintype.mem_piFinset.mp hx 0, ?_⟩
      ext i
      rw [Fin.eq_zero i]
    · intro y _
      simp
  | succ n ih =>
    intro l
    simp only [win]
    conv_lhs =>
      arg 2
      ext x₀
      rw [ih (x₀ :: l), Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun p _ => Fin.snoc (α := fun _ => X) p.2 p.1)
      ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Fintype.mem_piFinset] at hp2 ⊢
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hp1
      · intro j
        simpa using hp2 j
    · intro p₁ _ p₂ _ heq
      refine Prod.ext ?_ ?_
      · have := congrFun heq (Fin.last (n + 1))
        simpa using this
      · ext i
        have := congrFun heq i.castSucc
        simpa using this
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      refine ⟨(x (Fin.last (n + 1)), fun i => x i.castSucc),
        mem_product.mpr ⟨hx _, Fintype.mem_piFinset.mpr fun i => hx _⟩, ?_⟩
      ext i
      refine Fin.lastCases ?_ ?_ i <;> simp
    · intro p _
      have hprod : ∏ i : Fin (n + 2), w (Fin.snoc (α := fun _ => X) p.2 p.1 i) =
          w p.1 * ∏ i : Fin (n + 1), w (p.2 i) := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring
      have h0 : Fin.snoc (α := fun _ => X) p.2 p.1 0 = p.2 0 := by
        change Fin.snoc (α := fun _ => X) p.2 p.1 (0 : Fin (n + 1)).castSucc = p.2 0
        simp
      have hlist : List.ofFn (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => X) p.2 p.1 i.succ) ++ l =
          List.ofFn (fun i : Fin n => p.2 i.succ) ++ (p.1 :: l) := by
        have hof : List.ofFn (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => X) p.2 p.1 i.succ) =
            List.ofFn (fun i : Fin n => p.2 i.succ) ++ [p.1] := by
          rw [List.ofFn_succ', List.concat_eq_append]
          simp only [Fin.succ_last, Fin.snoc_last]
          congr 1
          congr 1
          funext i
          have : i.castSucc.succ = i.succ.castSucc := rfl
          rw [this, Fin.snoc_castSucc]
        rw [hof, List.append_assoc]
        rfl
      rw [hprod, h0, hlist]
      ring

private lemma win_symm_eq {X : Type} (s : Finset X) (w : X → ℝ) (G : Finset X → Finset X)
    (n : ℕ) (j : Fin (n + 1)) :
    win s w (fun l => G l.toFinset) n [] =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s),
        (∏ i : Fin (n + 1), w (x i)) *
          (if x j ∈ G ((univ.erase j).image x) then 1 else 0) := by
  rw [win_eq_sum_pi s w (fun l => G l.toFinset) n []]
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
  refine Finset.sum_bij (fun x _ => x ∘ σ) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro i
    exact hx (σ i)
  · intro x₁ _ x₂ _ h
    ext i
    have := congrFun h (σ i)
    simpa [σ] using this
  · intro y hy
    refine ⟨y ∘ σ, ?_, ?_⟩
    · rw [Fintype.mem_piFinset] at hy ⊢
      intro i
      exact hy (σ i)
    · ext i
      simp [σ]
  · intro x _
    have hprod : ∏ i : Fin (n + 1), w (x i) = ∏ i : Fin (n + 1), w ((x ∘ σ) i) := by
      exact (Equiv.prod_comp σ (fun i => w (x i))).symm
    have h0 : x 0 = (x ∘ σ) j := by simp [σ]
    have hset : (List.ofFn (fun i : Fin n => x i.succ) ++ []).toFinset =
        (univ.erase j).image (x ∘ σ) := by
      ext y
      simp only [List.append_nil, List.mem_toFinset, List.mem_ofFn,
        mem_image, mem_erase, mem_univ, and_true, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨σ i.succ, ?_, by simp [σ]⟩
        intro h
        have h1 : i.succ = 0 := by
          have := congrArg σ h
          simpa [σ] using this
        exact Fin.succ_ne_zero i h1
      · rintro ⟨i, hij, rfl⟩
        have hne0 : σ i ≠ 0 := by
          intro h
          have := congrArg σ h
          simp [σ] at this
          exact hij this
        obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hne0
        exact ⟨k, by rw [← hk]⟩
    rw [hprod, h0, hset]

private lemma sum_pi_prod {X : Type} (s : Finset X) (w : X → ℝ) (m : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin m => s), (∏ i : Fin m, w (x i)) =
      (∑ y ∈ s, w y) ^ m := by
  have h := Finset.prod_univ_sum (t := fun _ : Fin m => s) (f := fun _ y => w y)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h.symm

end Mo478719R1H2

open OMA.S_mo_478719 Finset Mo478719R1H2
open scoped Classical

theorem OMA.solution : OMA.R_mo_478719_R1.H2 := by
  intro k n X hcard
  obtain ⟨f, hf⟩ := kuratowski k X (le_of_eq hcard)
  let G : Finset X → Finset X := fun S => S ∪ f S
  refine ⟨fun l => G l.toFinset, fun s w hw hsum1 => ?_⟩
  have hpointwise : ∀ x : Fin (n + 1) → X,
      ((n - k : ℕ) : ℝ) ≤
        ∑ j : Fin (n + 1), (if x j ∈ G ((univ.erase j).image x) then (1 : ℝ) else 0) := by
    intro x
    let A : Finset X := univ.image x
    let badJ : Finset (Fin (n + 1)) := univ.filter (fun j => x j ∉ G ((univ.erase j).image x))
    have hbad_le : badJ.card ≤ k + 1 := by
      have hinj : Set.InjOn x (badJ : Set (Fin (n + 1))) := by
        intro j₁ hj₁ j₂ hj₂ hEq
        by_contra hne
        simp only [badJ, mem_coe, mem_filter, mem_univ, true_and] at hj₁
        apply hj₁
        refine mem_union_left _ ?_
        exact mem_image.mpr ⟨j₂, mem_erase.mpr ⟨Ne.symm hne, mem_univ j₂⟩, hEq.symm⟩
      have hmaps : Set.MapsTo x (badJ : Set (Fin (n + 1)))
          (A.filter (fun a => a ∉ f (A.erase a)) : Set X) := by
        intro j hj
        simp only [badJ, mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
        refine ⟨mem_image_of_mem x (mem_univ j), ?_⟩
        have herase : (univ.erase j).image x = A.erase (x j) := by
          ext a
          simp only [A, mem_image, mem_erase, mem_univ, true_and, and_true]
          constructor
          · rintro ⟨i, hij, rfl⟩
            refine ⟨?_, ⟨i, rfl⟩⟩
            intro hEq
            apply hj
            refine mem_union_left _ ?_
            exact mem_image.mpr ⟨i, mem_erase.mpr ⟨hij, mem_univ i⟩, hEq⟩
          · rintro ⟨hane, ⟨i, rfl⟩⟩
            exact ⟨i, fun h => hane (congrArg x h), rfl⟩
        intro hmem
        apply hj
        rw [herase]
        exact mem_union_right _ hmem
      calc badJ.card
          ≤ (A.filter (fun a => a ∉ f (A.erase a))).card :=
            Finset.card_le_card_of_injOn x hmaps hinj
        _ ≤ k + 1 := hf A
    have hgood_card : (n - k : ℕ) ≤
        (univ.filter (fun j : Fin (n + 1) => x j ∈ G ((univ.erase j).image x))).card := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin (n + 1))))
        (p := fun j => x j ∈ G ((univ.erase j).image x))
      rw [card_univ, Fintype.card_fin] at hadd
      change (univ.filter (fun j => x j ∈ G ((univ.erase j).image x))).card + badJ.card = n + 1 at hadd
      omega
    have hsum_eq : (∑ j : Fin (n + 1), (if x j ∈ G ((univ.erase j).image x) then (1 : ℝ) else 0)) =
        ((univ.filter (fun j : Fin (n + 1) => x j ∈ G ((univ.erase j).image x))).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum_eq]
    exact_mod_cast hgood_card
  have hmul_le : ((n - k : ℕ) : ℝ) ≤ (n + 1 : ℝ) * win s w (fun l => G l.toFinset) n [] := by
    have hLHS : (n + 1 : ℝ) * win s w (fun l => G l.toFinset) n [] =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s),
          (∏ i : Fin (n + 1), w (x i)) *
            ∑ j : Fin (n + 1), (if x j ∈ G ((univ.erase j).image x) then (1 : ℝ) else 0) := by
      calc (n + 1 : ℝ) * win s w (fun l => G l.toFinset) n []
          = ∑ _j : Fin (n + 1), win s w (fun l => G l.toFinset) n [] := by
              rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              rfl
        _ = ∑ j : Fin (n + 1), ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s),
              (∏ i : Fin (n + 1), w (x i)) *
                (if x j ∈ G ((univ.erase j).image x) then 1 else 0) :=
              sum_congr rfl fun j _ => win_symm_eq s w G n j
        _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s),
              ∑ j : Fin (n + 1), (∏ i : Fin (n + 1), w (x i)) *
                (if x j ∈ G ((univ.erase j).image x) then 1 else 0) := Finset.sum_comm
        _ = _ := sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hLHS]
    calc ((n - k : ℕ) : ℝ)
        = (∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s), (∏ i : Fin (n + 1), w (x i))) *
            ((n - k : ℕ) : ℝ) := by
            rw [sum_pi_prod, hsum1, one_pow, one_mul]
      _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s),
            (∏ i : Fin (n + 1), w (x i)) * ((n - k : ℕ) : ℝ) := Finset.sum_mul _ _ _
      _ ≤ _ := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hprod_nn : 0 ≤ ∏ i : Fin (n + 1), w (x i) :=
              Finset.prod_nonneg fun i _ => hw (x i) (Fintype.mem_piFinset.mp hx i)
            exact mul_le_mul_of_nonneg_left (hpointwise x) hprod_nn
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (by linarith)
