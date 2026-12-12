import OMAReductions.R_Erdos86_erdos_86_R5

-- Proof of Erdos86.erdos_86.R5.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos86.erdos_86.R5.H1`

Proves the canonical-edge bijection and exact 2-face classification of 4-cycles in any subgraph
`H ≤ SimpleGraph.hypercube n`:
1. Every edge `{u, v}` of `H` differs in a unique coordinate `i : Fin n`, with `false` at one
   endpoint and `true` at the other, giving an explicit bijection with `E(H)` and hence
   `H.edgeSet.ncard = E(H).card`.
2. Every copy of `cycleGraph 4` in `H` is a 2-face `{u, u⊕e_i, u⊕e_i⊕e_j, u⊕e_j}`, and conversely
   every full 2-face in `E(H)` embeds `cycleGraph 4 ⊑ H`.
-/

namespace OMA.P_Erdos86_erdos_86_R5_H1

open SimpleGraph Finset
open scoped Classical

lemma diff_card_eq_one_iff {n : ℕ} {u v : Fin n → Bool} :
    (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card = 1 ↔
      ∃ i : Fin n, u i ≠ v i ∧ ∀ j : Fin n, j ≠ i → u j = v j := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hi_mem : i ∈ Finset.univ.filter (fun k : Fin n => u k ≠ v k) := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hi_mem).2, fun j hj => ?_⟩
    by_contra hne
    have hj_mem : j ∈ Finset.univ.filter (fun k : Fin n => u k ≠ v k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    rw [hi, Finset.mem_singleton] at hj_mem
    exact hj hj_mem
  · rintro ⟨i, hne, hall⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      exact hj (hall j hji)
    · rintro rfl
      exact hne

lemma adj_hypercube_iff {n : ℕ} {u v : Fin n → Bool} :
    (hypercube n).Adj u v ↔
      ∃ i : Fin n, (u i = false ∧ v = Function.update u i true) ∨
        (v i = false ∧ u = Function.update v i true) := by
  rw [hypercube_adj, diff_card_eq_one_iff]
  constructor
  · rintro ⟨i, hne, hall⟩
    refine ⟨i, ?_⟩
    cases hui : u i <;> cases hvi : v i
    · exact absurd (hui.trans hvi.symm) hne
    · left
      refine ⟨rfl, ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji; simp [hvi]
      · simp [Function.update_of_ne hji, hall j hji]
    · right
      refine ⟨rfl, ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji; simp [hui]
      · simp [Function.update_of_ne hji, (hall j hji).symm]
    · exact absurd (hui.trans hvi.symm) hne
  · rintro ⟨i, ⟨hui, rfl⟩ | ⟨hvi, rfl⟩⟩
    · refine ⟨i, ?_, fun j hj => by simp [Function.update_of_ne hj]⟩
      simp [hui]
    · refine ⟨i, ?_, fun j hj => by simp [Function.update_of_ne hj]⟩
      simp [hvi]

lemma edge_count_eq {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n) :
    H.edgeSet.ncard =
      (Finset.univ.filter (fun p : (Fin n → Bool) × Fin n =>
        p.1 p.2 = false ∧ H.Adj p.1 (Function.update p.1 p.2 true))).card := by
  set E := Finset.univ.filter (fun p : (Fin n → Bool) × Fin n =>
    p.1 p.2 = false ∧ H.Adj p.1 (Function.update p.1 p.2 true))
  let φ : (Fin n → Bool) × Fin n → Sym2 (Fin n → Bool) :=
    fun p => s(p.1, Function.update p.1 p.2 true)
  have himg : E.image φ = H.edgeFinset := by
    ext e
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨⟨u, i⟩, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2.2
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := he
        obtain ⟨i, ⟨hui, rfl⟩ | ⟨hvi, rfl⟩⟩ := adj_hypercube_iff.mp (hH huv)
        · exact ⟨(u, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui, huv⟩, rfl⟩
        · exact ⟨(v, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi, huv.symm⟩,
            Sym2.eq_swap⟩
  have hinj : Set.InjOn φ (E : Set ((Fin n → Bool) × Fin n)) := by
    rintro ⟨u, i⟩ hu ⟨v, j⟩ hv heq
    have hui : u i = false := (Finset.mem_filter.mp hu).2.1
    have hvj : v j = false := (Finset.mem_filter.mp hv).2.1
    have hpair := Sym2.eq_iff.mp heq
    rcases hpair with ⟨rfl, hupd⟩ | ⟨hu_eq, hv_eq⟩
    · have hij : i = j := by
        by_contra hne
        have hval := congrFun hupd i
        simp [Function.update_of_ne hne, hui] at hval
      subst hij
      rfl
    · exfalso
      have hij : i = j := by
        by_contra hne
        have h1 : v i = true := by
          have := congrFun hv_eq i
          simpa using this.symm
        have h2 : u i = v i := by
          have := congrFun hu_eq i
          simpa [Function.update_of_ne hne] using this
        rw [hui, h1] at h2
        exact Bool.noConfusion h2
      subst hij
      have hval := congrFun hu_eq i
      simp [hui] at hval
  rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset, ← himg,
    Finset.card_image_of_injOn hinj]

lemma adj_of_mem_E {n : ℕ} {H : SimpleGraph (Fin n → Bool)}
    {E : Finset ((Fin n → Bool) × Fin n)}
    (hE : E = Finset.univ.filter (fun p : (Fin n → Bool) × Fin n =>
      p.1 p.2 = false ∧ H.Adj p.1 (Function.update p.1 p.2 true)))
    {u : Fin n → Bool} {i : Fin n} (hmem : (u, i) ∈ E) :
    H.Adj u (Function.update u i true) := by
  rw [hE] at hmem
  exact (Finset.mem_filter.mp hmem).2.2

lemma c4_of_two_face {n : ℕ} {H : SimpleGraph (Fin n → Bool)}
    (u : Fin n → Bool) (i j : Fin n) (hij : i ≠ j)
    (hui : u i = false) (huj : u j = false)
    (he1 : H.Adj u (Function.update u i true))
    (he2 : H.Adj u (Function.update u j true))
    (he3 : H.Adj (Function.update u i true) (Function.update (Function.update u i true) j true))
    (he4 : H.Adj (Function.update u j true) (Function.update (Function.update u j true) i true)) :
    cycleGraph 4 ⊑ H := by
  let v0 : Fin n → Bool := u
  let v1 : Fin n → Bool := Function.update u i true
  let v2 : Fin n → Bool := Function.update (Function.update u i true) j true
  let v3 : Fin n → Bool := Function.update u j true
  have hv2_eq : Function.update (Function.update u j true) i true = v2 := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [v2, Function.update_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [v2, Function.update_of_ne hki]
      · simp [v2, Function.update_of_ne hki, Function.update_of_ne hkj]
  rw [hv2_eq] at he4
  let f : Fin 4 → (Fin n → Bool) := fun x =>
    if x.val = 0 then v0 else if x.val = 1 then v1 else if x.val = 2 then v2 else v3
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f, v0, v1, v2, v3] at hab
    · rfl
    · exfalso; have := congrFun hab i; simp [hui] at this
    · exfalso; have := congrFun hab i; simp [hui, Function.update_of_ne hij] at this
    · exfalso; have := congrFun hab j; simp [huj] at this
    · exfalso; have := congrFun hab i; simp [hui] at this
    · rfl
    · exfalso; have := congrFun hab j; simp [huj, Function.update_of_ne hij.symm] at this
    · exfalso; have := congrFun hab i; simp [hui, Function.update_of_ne hij] at this
    · exfalso; have := congrFun hab i; simp [hui, Function.update_of_ne hij] at this
    · exfalso; have := congrFun hab j; simp [huj, Function.update_of_ne hij.symm] at this
    · rfl
    · exfalso; have := congrFun hab i; simp [hui, Function.update_of_ne hij] at this
    · exfalso; have := congrFun hab j; simp [huj] at this
    · exfalso; have := congrFun hab i; simp [hui, Function.update_of_ne hij] at this
    · exfalso; have := congrFun hab i; simp [hui, Function.update_of_ne hij] at this
    · rfl
  have hmap : ∀ {a b : Fin 4}, (cycleGraph 4).Adj a b → H.Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact he1 | exact he2 | exact he3 | exact he4
            | exact he1.symm | exact he2.symm | exact he3.symm | exact he4.symm
            | (exfalso; revert hab; decide)
  exact ⟨⟨⟨f, fun {a b} h => hmap h⟩, hinj⟩⟩

lemma two_face_of_c4 {n : ℕ} {H : SimpleGraph (Fin n → Bool)} (hH : H ≤ hypercube n)
    (hc4 : cycleGraph 4 ⊑ H) :
    ∃ (u : Fin n → Bool) (i j : Fin n), i ≠ j ∧ u i = false ∧ u j = false ∧
      H.Adj u (Function.update u i true) ∧
      H.Adj u (Function.update u j true) ∧
      H.Adj (Function.update u i true) (Function.update (Function.update u i true) j true) ∧
      H.Adj (Function.update u j true) (Function.update (Function.update u j true) i true) := by
  obtain ⟨c⟩ := hc4
  let v0 := c 0
  let v1 := c 1
  let v2 := c 2
  let v3 := c 3
  have ha01 : H.Adj v0 v1 := c.toHom.map_rel (by decide : (cycleGraph 4).Adj 0 1)
  have ha12 : H.Adj v1 v2 := c.toHom.map_rel (by decide : (cycleGraph 4).Adj 1 2)
  have ha23 : H.Adj v2 v3 := c.toHom.map_rel (by decide : (cycleGraph 4).Adj 2 3)
  have ha30 : H.Adj v3 v0 := c.toHom.map_rel (by decide : (cycleGraph 4).Adj 3 0)
  have hne02 : v0 ≠ v2 := fun h => by
    have := c.injective h; exact (by decide : (0 : Fin 4) ≠ 2) this
  have hne13 : v1 ≠ v3 := fun h => by
    have := c.injective h; exact (by decide : (1 : Fin 4) ≠ 3) this
  obtain ⟨i, hi_ne, hi_eq⟩ := diff_card_eq_one_iff.mp (hypercube_adj.mp (hH ha01))
  obtain ⟨j, hj_ne, hj_eq⟩ := diff_card_eq_one_iff.mp (hypercube_adj.mp (hH ha12))
  obtain ⟨k, hk_ne, hk_eq⟩ := diff_card_eq_one_iff.mp (hypercube_adj.mp (hH ha30))
  obtain ⟨l, hl_ne, hl_eq⟩ := diff_card_eq_one_iff.mp (hypercube_adj.mp (hH ha23))
  have hij : i ≠ j := by
    rintro rfl
    apply hne02
    funext x
    by_cases hxi : x = i
    · subst hxi
      cases hv0 : v0 x <;> cases hv1 : v1 x <;> cases hv2 : v2 x <;>
        first | rfl | exact absurd (hv0.trans hv1.symm) hi_ne | exact absurd (hv1.trans hv2.symm) hj_ne
    · exact (hi_eq x hxi).trans (hj_eq x hxi)
  have hkj : k = j := by
    by_contra hkj_ne
    by_cases hki : k = i
    · subst k
      apply hne13
      funext x
      by_cases hxi : x = i
      · subst hxi
        cases hv0 : v0 x <;> cases hv1 : v1 x <;> cases hv3 : v3 x <;>
          first | rfl | exact absurd (hv0.trans hv1.symm) hi_ne | exact absurd (hv3.trans hv0.symm) hk_ne
      · exact (hi_eq x hxi).symm.trans (hk_eq x hxi).symm
    · -- k ∉ {i, j}, so v3 and v2 differ in at least 3 coordinates {i, j, k}, contradicting l
      have hdiff_i : v2 i ≠ v3 i := by
        have h1 : v1 i = v2 i := hj_eq i hij
        have h2 : v3 i = v0 i := hk_eq i (Ne.symm hki)
        rw [← h1, h2]; exact Ne.symm hi_ne
      have hdiff_j : v2 j ≠ v3 j := by
        have h1 : v0 j = v1 j := hi_eq j hij.symm
        have h2 : v3 j = v0 j := hk_eq j (Ne.symm hkj_ne)
        rw [h2, h1]; exact Ne.symm hj_ne
      have hli : l = i := by
        by_contra hne; exact hdiff_i (hl_eq i (Ne.symm hne))
      have hlj : l = j := by
        by_contra hne; exact hdiff_j (hl_eq j (Ne.symm hne))
      exact hij (hli.symm.trans hlj)
  subst k
  -- Now v0, v1, v2, v3 form the 2-face on coordinates {i, j}.
  -- Define u as the unique corner of this 2-face with u i = false and u j = false.
  let u : Fin n → Bool := Function.update (Function.update v0 i false) j false
  have hui : u i = false := by simp [u, Function.update_of_ne hij]
  have huj : u j = false := by simp [u]
  have hagree : ∀ w ∈ ({v0, v1, v2, v3} : Finset (Fin n → Bool)),
      ∀ x : Fin n, x ≠ i → x ≠ j → w x = u x := by
    intro w hw x hxi hxj
    have hux : u x = v0 x := by simp [u, Function.update_of_ne hxi, Function.update_of_ne hxj]
    rw [hux]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rfl
    · exact (hi_eq x hxi).symm
    · exact (hj_eq x hxj).symm.trans (hi_eq x hxi).symm
    · exact hk_eq x hxj
  have hmatch : ∀ a b : Bool,
      Function.update (Function.update u i a) j b ∈ ({v0, v1, v2, v3} : Finset (Fin n → Bool)) := by
    intro a b
    have hnot_of_ne : ∀ {x y : Bool}, x ≠ y → x = !y := by
      intro x y hxy; cases x <;> cases y <;> first | rfl | exact absurd rfl hxy
    have h01_j : v1 j = v0 j := (hi_eq j hij.symm).symm
    have h12_i : v2 i = v1 i := (hj_eq i hij).symm
    have h30_i : v3 i = v0 i := hk_eq i hij
    have hneq_i : v1 i = !v0 i := hnot_of_ne hi_ne.symm
    have hneq_j2 : v2 j = !v0 j := by rw [← h01_j]; exact hnot_of_ne hj_ne.symm
    have hneq_j3 : v3 j = !v0 j := hnot_of_ne hk_ne
    by_cases ha : a = v0 i <;> by_cases hb : b = v0 j
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      funext x
      by_cases hxj : x = j
      · subst hxj; simp [hb]
      · by_cases hxi : x = i
        · subst hxi; simp [Function.update_of_ne hij, ha]
        · simp [u, Function.update_of_ne hxi, Function.update_of_ne hxj]
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))))))
      have hb' : b = !v0 j := hnot_of_ne hb
      funext x
      by_cases hxj : x = j
      · subst hxj; simp [hb', hneq_j3]
      · by_cases hxi : x = i
        · subst hxi; simp [Function.update_of_ne hij, ha, h30_i]
        · simp [u, Function.update_of_ne hxi, Function.update_of_ne hxj, hk_eq x hxj]
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl ?_)))
      have ha' : a = !v0 i := hnot_of_ne ha
      funext x
      by_cases hxj : x = j
      · subst hxj; simp [hb, h01_j]
      · by_cases hxi : x = i
        · subst hxi; simp [Function.update_of_ne hij, ha', hneq_i]
        · simp [u, Function.update_of_ne hxi, Function.update_of_ne hxj, hi_eq x hxi]
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl ?_)))))
      have ha' : a = !v0 i := hnot_of_ne ha
      have hb' : b = !v0 j := hnot_of_ne hb
      funext x
      by_cases hxj : x = j
      · subst hxj; simp [hb', hneq_j2]
      · by_cases hxi : x = i
        · subst hxi; simp [Function.update_of_ne hij, ha', h12_i, hneq_i]
        · simp [u, Function.update_of_ne hxi, Function.update_of_ne hxj, hi_eq x hxi, hj_eq x hxj]
  -- Every two corners differing in exactly one of {i, j} are adjacent in H
  have hcorner_adj : ∀ w1 w2 : Fin n → Bool,
      w1 ∈ ({v0, v1, v2, v3} : Finset (Fin n → Bool)) →
      w2 ∈ ({v0, v1, v2, v3} : Finset (Fin n → Bool)) →
      (w1 i = w2 i ∧ w1 j ≠ w2 j) ∨ (w1 i ≠ w2 i ∧ w1 j = w2 j) →
      H.Adj w1 w2 := by
    have h01_j : v1 j = v0 j := (hi_eq j hij.symm).symm
    have h12_i : v2 i = v1 i := (hj_eq i hij).symm
    have h30_i : v3 i = v0 i := hk_eq i hij
    have hneq_i : v1 i ≠ v0 i := hi_ne.symm
    have hneq_j2 : v2 j ≠ v0 j := by rw [← h01_j]; exact hj_ne.symm
    have hneq_j3 : v3 j ≠ v0 j := hk_ne
    intro w1 w2 hw1 hw2 hdiff
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl | rfl | rfl <;> rcases hw2 with rfl | rfl | rfl | rfl
    · rcases hdiff with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd rfl h
    · exact ha01
    · exfalso; rcases hdiff with ⟨hi', _⟩ | ⟨_, hj'⟩
      · exact hneq_i (h12_i.symm.trans hi'.symm)
      · exact hneq_j2 hj'.symm
    · exact ha30.symm
    · exact ha01.symm
    · rcases hdiff with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd rfl h
    · exact ha12
    · exfalso; rcases hdiff with ⟨hi', _⟩ | ⟨_, hj'⟩
      · exact hneq_i (hi'.trans h30_i)
      · exact hneq_j3 (hj'.symm.trans h01_j)
    · exfalso; rcases hdiff with ⟨hi', _⟩ | ⟨_, hj'⟩
      · exact hneq_i (h12_i.symm.trans hi')
      · exact hneq_j2 hj'
    · exact ha12.symm
    · rcases hdiff with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd rfl h
    · exact ha23
    · exact ha30
    · exfalso; rcases hdiff with ⟨hi', _⟩ | ⟨_, hj'⟩
      · exact hneq_i (hi'.symm.trans h30_i)
      · exact hneq_j3 (hj'.trans h01_j)
    · exact ha23.symm
    · rcases hdiff with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd rfl h
  have hu_mem : u ∈ ({v0, v1, v2, v3} : Finset (Fin n → Bool)) := by
    have h := hmatch false false
    have heq : Function.update (Function.update u i false) j false = u := by
      funext x
      by_cases hxj : x = j
      · subst hxj; simp [huj]
      · by_cases hxi : x = i
        · subst hxi; simp [Function.update_of_ne hij, hui]
        · simp [Function.update_of_ne hxi, Function.update_of_ne hxj]
    rwa [heq] at h
  have hui_mem : Function.update u i true ∈ ({v0, v1, v2, v3} : Finset (Fin n → Bool)) := by
    have h := hmatch true false
    have heq : Function.update (Function.update u i true) j false = Function.update u i true := by
      funext x
      by_cases hxj : x = j
      · subst hxj; simp [Function.update_of_ne hij.symm, huj]
      · simp [Function.update_of_ne hxj]
    rwa [heq] at h
  have huj_mem : Function.update u j true ∈ ({v0, v1, v2, v3} : Finset (Fin n → Bool)) := by
    have h := hmatch false true
    have heq : Function.update (Function.update u i false) j true = Function.update u j true := by
      funext x
      by_cases hxj : x = j
      · subst hxj; simp
      · by_cases hxi : x = i
        · subst hxi; simp [Function.update_of_ne hij, hui]
        · simp [Function.update_of_ne hxi, Function.update_of_ne hxj]
    rwa [heq] at h
  have huij_mem : Function.update (Function.update u i true) j true ∈
      ({v0, v1, v2, v3} : Finset (Fin n → Bool)) := hmatch true true
  have hcomm : Function.update (Function.update u j true) i true =
      Function.update (Function.update u i true) j true := by
    funext x
    by_cases hxi : x = i
    · subst hxi; simp [Function.update_of_ne hij]
    · by_cases hxj : x = j
      · subst hxj; simp [Function.update_of_ne hxi]
      · simp [Function.update_of_ne hxi, Function.update_of_ne hxj]
  refine ⟨u, i, j, hij, hui, huj, ?_, ?_, ?_, ?_⟩
  · exact hcorner_adj _ _ hu_mem hui_mem (Or.inr ⟨by simp [hui], by simp [Function.update_of_ne hij.symm]⟩)
  · exact hcorner_adj _ _ hu_mem huj_mem (Or.inl ⟨by simp [Function.update_of_ne hij], by simp [huj]⟩)
  · exact hcorner_adj _ _ hui_mem huij_mem
      (Or.inl ⟨by simp [Function.update_of_ne hij], by simp [Function.update_of_ne hij.symm, huj]⟩)
  · rw [hcomm]
    exact hcorner_adj _ _ huj_mem huij_mem
      (Or.inr ⟨by simp [Function.update_of_ne hij, hui], by simp⟩)

end OMA.P_Erdos86_erdos_86_R5_H1

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R5.H1 := by
  intro n H hH
  classical
  dsimp only
  refine ⟨OMA.P_Erdos86_erdos_86_R5_H1.edge_count_eq H hH, ?_⟩
  set E := Finset.univ.filter (fun p : (Fin n → Bool) × Fin n =>
    p.1 p.2 = false ∧ H.Adj p.1 (Function.update p.1 p.2 true))
  constructor
  · intro hc4
    obtain ⟨u, i, j, hij, hui, huj, h1, h2, h3, h4⟩ :=
      OMA.P_Erdos86_erdos_86_R5_H1.two_face_of_c4 hH hc4
    refine ⟨u, i, j, hij, hui, huj,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj, h2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Function.update_of_ne hij.symm, huj], h3⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Function.update_of_ne hij, hui], h4⟩⟩
  · rintro ⟨u, i, j, hij, hui, huj, h1, h2, h3, h4⟩
    exact OMA.P_Erdos86_erdos_86_R5_H1.c4_of_two_face u i j hij hui huj
      (Finset.mem_filter.mp h1).2.2
      (Finset.mem_filter.mp h2).2.2
      (Finset.mem_filter.mp h3).2.2
      (Finset.mem_filter.mp h4).2.2
