import FormalConjectures.ErdosProblems.«611»

open Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos611.erdos_611.variants.bollobas_erdos_sharp := by
  classical
  intro m hm
  have : NeZero m := ⟨by omega⟩
  let e : Fin m × Fin m ≃ Fin (m ^ 2) := finProdFinEquiv.trans (finCongr (sq m).symm)
  let pt (v : Fin (m ^ 2)) := (e.symm v).1
  let lf (v : Fin (m ^ 2)) := (e.symm v).2 ≠ 0
  let ct (i : Fin m) := e (i, 0)
  let G : SimpleGraph (Fin (m ^ 2)) := fromRel fun x y => lf x ∧ (lf y ∨ pt x ≠ pt y)
  have adj (x y) : G.Adj x y ↔ x ≠ y ∧ ((lf x ∧ lf y) ∨ (pt x ≠ pt y ∧ (lf x ∨ lf y))) := by
    simp only [G, fromRel_adj]; grind
  have cadj (i x) : G.Adj (ct i) x ↔ pt x ≠ i ∧ lf x := by
    rw [adj]; have : pt (ct i) = i := by simp [pt, ct]
    have : ¬ lf (ct i) := by simp [lf, ct]
    grind
  let lv (I : Finset (Fin m)) := (I ×ˢ univ.erase (0 : Fin m)).image e
  have mlv (I x) : x ∈ lv I ↔ pt x ∈ I ∧ lf x := by
    simp only [lv, mem_image, mem_product, mem_erase, mem_univ, and_true, pt, lf]
    exact ⟨by rintro ⟨⟨a, b⟩, h, rfl⟩; simpa using h, fun h => ⟨e.symm x, h, e.apply_symm_apply x⟩⟩
  have clv (I) : (lv I).card = I.card * (m - 1) := by
    simp [lv, card_image_of_injective _ e.injective, card_erase_of_mem]
  let L := lv univ
  let K (i : Fin m) := insert (ct i) (lv (univ.erase i))
  have mK (i x) : x ∈ K i ↔ x = ct i ∨ (pt x ≠ i ∧ lf x) := by simp [K, mlv]
  have hKc (i) : (K i).card = (m - 1) * (m - 1) + 1 := by
    rw [card_insert_of_notMem (by simp [mlv, lf, ct]), clv, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, add_comm]
  have cL : G.IsClique (L : Set (Fin (m ^ 2))) := fun x hx y hy hne => by
    simp only [mem_coe, L, mlv, mem_univ, true_and] at hx hy; rw [adj]; grind
  have cK (i) : G.IsClique (K i : Set (Fin (m ^ 2))) := fun x hx y hy hne => by
    simp only [mem_coe, mK] at hx hy
    have : pt (ct i) = i := by simp [pt, ct]
    have : ¬ lf (ct i) := by simp [lf, ct]
    rw [adj]; grind
  have cs {S : Finset (Fin (m ^ 2))} (hS : G.IsClique (S : Set _)) {i} (hi : ct i ∈ S) :
      S ⊆ K i := fun x hx => (mK i x).2 <|
    if he : x = ct i then .inl he else .inr ((cadj i x).1 (hS hi hx (Ne.symm he)))
  have eqc (v) (hv : (e.symm v).2 = 0) : ct (pt v) = v :=
    e.symm.injective (by simp [ct, pt, Prod.ext_iff, hv])
  let u1 : Fin m := ⟨1, hm⟩
  have hu1 : u1 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [u1] at this
  have bL : G.IsBigMaximalClique L := ⟨⟨cL, fun S hS hsub x hx => by
    rw [show x ∈ L ↔ lf x by simp [L, mlv]]; by_contra! hn
    have hy := hsub (by simp [L, mlv, lf, hu1] : e (pt x, u1) ∈ L)
    have hc : ct (pt x) ∈ S := by rwa [eqc x hn]
    have := (cadj (pt x) _).1 (hS hc hy fun h => hu1 (Prod.ext_iff.1 (e.injective h)).2.symm)
    simp [pt] at this⟩, by
      rw [clv, card_univ, Fintype.card_fin]
      have := Nat.mul_le_mul hm (show 1 ≤ m - 1 by omega); omega⟩
  have bK (i) : G.IsBigMaximalClique (K i) :=
    ⟨⟨cK i, fun S hS h => cs hS (h (mem_insert_self _ _))⟩, by rw [hKc]; nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩
  refine ⟨G, ?_, le_csInf ⟨_, univ, fun S hS => (card_pos.1 (by have := hS.2; omega)).imp
    fun v hv => ⟨hv, mem_univ v⟩, rfl⟩ ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    by_cases h : ∃ i, ct i ∈ S
    · obtain ⟨i, hi⟩ := h
      rw [le_antisymm (cs hS.1 hi) (hS.2 (cK i) (cs hS.1 hi)), hKc]
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; nlinarith
    · have hs : S ⊆ L := fun x hx => by
        rw [show x ∈ L ↔ lf x by simp [L, mlv]]
        by_contra! hn; exact h ⟨pt x, by rwa [eqc x hn]⟩
      rw [le_antisymm hs (hS.2 cL hs), clv, card_univ, Fintype.card_fin]
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  · rintro _ ⟨T, hT, rfl⟩
    by_contra! hs
    obtain ⟨v, hv, hvT⟩ := hT _ bL
    obtain ⟨w, hw, hwT⟩ := hT _ (bK (pt v))
    obtain rfl := card_le_one_iff.1 (by omega : T.card ≤ 1) hvT hwT
    rcases (mK _ _).1 hw with h | h
    · exact (by simp [lf, ct] : ¬ lf (ct (pt v))) (h ▸ (by simpa [L, mlv] using hv))
    · exact h.1 rfl
