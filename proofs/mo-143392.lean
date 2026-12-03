import OMAStatements.S_mo_143392

namespace OMA.S_mo_143392

open Finset

private abbrev Symbol := Fin 32
private abbrev BitBlock := Fin 5 → ZMod 2

private def code : BitBlock ≃ Symbol := by
  change (Fin 5 → Fin 2) ≃ Fin (2^5)
  exact finFunctionFinEquiv

private def xr (a b : Symbol) : Symbol :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt⟩

private theorem xr_comm (a b : Symbol) : xr a b = xr b a :=
  Fin.ext (Nat.xor_comm _ _)

private theorem xr_assoc (a b c : Symbol) : xr (xr a b) c = xr a (xr b c) :=
  Fin.ext (Nat.xor_assoc _ _ _)

private theorem xr_shift (a b t : Symbol) : xr (xr a t) (xr b t) = xr a b := by
  apply Fin.ext
  change (a.val ^^^ t.val) ^^^ (b.val ^^^ t.val) = a.val ^^^ b.val
  rw [Nat.xor_comm b.val t.val, ← Nat.xor_assoc, Nat.xor_assoc a.val t.val t.val,
    Nat.xor_self, Nat.xor_zero]

private theorem xr_self (a : Symbol) : xr a a = 0 := Fin.ext (Nat.xor_self _)

private theorem xr_zero (a : Symbol) : xr a 0 = a := Fin.ext (Nat.xor_zero _)

private theorem xr_cancel (a t : Symbol) : xr (xr a t) t = a := by
  rw [xr_assoc, xr_self, xr_zero]

private abbrev cycleAdj (i j : Fin 5) : Prop :=
  j.val = (i.val + 1)%5 ∨ i.val = (j.val + 1)%5

private def choices : Finset Symbol := {3,6,7,12,14,15,17,19,23,24,25,27,28,29,30,31}

private def goodPair (a b : Symbol) : Bool :=
  decide (xr a b ∈ insert 0 choices)

set_option maxHeartbeats 1500000 in
private theorem pair_correct (a : Symbol) :
    ∀ b : Symbol, goodPair a b = true ↔
      ∀ i : Fin 5, code.symm a i + code.symm b i = 1 →
        ∃ j : Fin 5, cycleAdj i j ∧ code.symm a j + code.symm b j = 1 := by
  fin_cases a <;> decide +kernel

private theorem goodPair_shift (a b t : Symbol) : goodPair (xr a t) (xr b t) = goodPair a b := by
  simp only [goodPair, xr_shift]

private def GoodBlock (S : Finset Symbol) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, goodPair a b = true

private theorem goodBlock_mono {S T : Finset Symbol} (hST : S ⊆ T) (hT : GoodBlock T) :
    GoodBlock S := fun a ha b hb => hT a (hST ha) b (hST hb)

private def prototypeList : List Symbol := [0,12,15,17,23]

private def prototype : Finset Symbol := prototypeList.toFinset

private def shifted (t : Symbol) (S : Finset Symbol) : Finset Symbol :=
  S.image (fun a => xr a t)

private def big : Finset (Finset Symbol) := univ.image (fun t : Symbol => shifted t prototype)

private theorem shifted_good {S : Finset Symbol} (h : GoodBlock S) (t : Symbol) :
    GoodBlock (shifted t S) := by
  intro x hx y hy
  obtain ⟨a,ha,hax⟩ := mem_image.mp hx
  obtain ⟨b,hb,hby⟩ := mem_image.mp hy
  change xr a t = x at hax
  change xr b t = y at hby
  rw [← hax, ← hby, goodPair_shift]
  exact h a ha b hb

private theorem shifted_card (S : Finset Symbol) (t : Symbol) :
    (shifted t S).card = S.card := by
  apply card_image_of_injective
  intro a b h
  change xr a t = xr b t at h
  rw [← xr_cancel a t, ← xr_cancel b t, h]

private theorem shifted_comp (r t : Symbol) (S : Finset Symbol) :
    shifted r (shifted t S) = shifted (xr t r) S := by
  simp only [shifted, image_image, Function.comp_def, xr_assoc]

private theorem shifted_zero (S : Finset Symbol) : shifted 0 S = S := by
  simp [shifted, xr_zero]

private theorem mem_big_card {X : Finset Symbol} (hx : X ∈ big) : X.card = 5 := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  rw [shifted_card]
  decide

private theorem mem_big_stable {X : Finset Symbol} (hx : X ∈ big) (t : Symbol) :
    shifted t X ∈ big := by
  obtain ⟨r,_,rfl⟩ := mem_image.mp hx
  rw [shifted_comp]
  exact mem_image.mpr ⟨xr r t,mem_univ _,rfl⟩

private def goodCheck (L : List Symbol) : Bool :=
  L.all fun a => L.all fun b => goodPair a b

private theorem goodCheck_iff (L : List Symbol) : goodCheck L = true ↔ GoodBlock L.toFinset := by
  simp only [goodCheck, GoodBlock, List.all_eq_true, List.mem_toFinset]

private theorem prototype_good : GoodBlock prototype :=
  (goodCheck_iff prototypeList).mp (by decide)

private theorem zero_options {S : Finset Symbol} (hS : GoodBlock S) (h0 : 0 ∈ S) :
    S.erase 0 ⊆ choices := by
  intro b hb
  have hcase := hS b (mem_erase.mp hb).2 0 h0
  simp only [goodPair, xr_zero, decide_eq_true_eq, mem_insert] at hcase
  exact hcase.resolve_left (mem_erase.mp hb).1

private def choicesList : List Symbol := [3,6,7,12,14,15,17,19,23,24,25,27,28,29,30,31]

private def testLists (k : ℕ) : List (List Symbol) := choicesList.sublistsLen k

private theorem mem_testLists {R : Finset Symbol} {k : ℕ} (hr : R ∈ choices.powersetCard k) :
    ∃ L ∈ testLists k, L.toFinset = R := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hr
  let W := choicesList.filter (fun a => decide (a ∈ R))
  have hchoices : choicesList.toFinset = choices := by decide
  have he : W.toFinset = R := by
    ext a
    simp only [List.mem_toFinset, W, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun ha => ⟨List.mem_toFinset.mp (hchoices.symm ▸ hs ha),ha⟩⟩
  have hnodup : W.Nodup := (show choicesList.Nodup by decide).filter _
  have hlen : W.length = k := by
    rw [← List.toFinset_card_of_nodup hnodup, he, hc]
  exact ⟨W,List.mem_sublistsLen.mpr ⟨List.filter_sublist,hlen⟩,he⟩

private def audit4 : Bool :=
  (testLists 4).all fun S =>
    !goodCheck (0::S) || decide ((0::S).toFinset ∈ big)

private def audit5 : Bool :=
  (testLists 5).all fun S => !goodCheck (0::S)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 20000000 in
private theorem audit4_ok : audit4 = true := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 20000000 in
private theorem audit5_ok : audit5 = true := by decide +kernel

private theorem no_six {S : Finset Symbol} (hS : GoodBlock S) : S.card ≤ 5 := by
  by_contra! h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  let T := shifted a S
  have hT := shifted_good hS a
  have h0 : 0 ∈ T := mem_image.mpr ⟨a,ha,xr_self _⟩
  have hcard : 5 ≤ (T.erase 0).card := by
    rw [card_erase_of_mem h0, shifted_card]
    omega
  obtain ⟨R,hsub,hR⟩ := exists_subset_card_eq hcard
  have hm : R ∈ choices.powersetCard 5 := mem_powersetCard.mpr ⟨hsub.trans (zero_options hT h0),hR⟩
  obtain ⟨L,hL,he⟩ := mem_testLists hm
  have hbad := List.all_eq_true.mp audit5_ok L hL
  have hgood : goodCheck (0::L) = true := (goodCheck_iff _).mpr (by
    rw [List.toFinset_cons,he]
    exact goodBlock_mono (insert_subset h0 (hsub.trans (erase_subset _ _))) hT)
  simp [hgood] at hbad

private theorem all_big {S : Finset Symbol} (hS : GoodBlock S) (hs : S.card = 5) : S ∈ big := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  let T := shifted a S
  have hT := shifted_good hS a
  have h0 : 0 ∈ T := mem_image.mpr ⟨a,ha,xr_self _⟩
  have hcard : (T.erase 0).card = 4 := by rw [card_erase_of_mem h0, shifted_card,hs]
  have hm : T.erase 0 ∈ choices.powersetCard 4 := mem_powersetCard.mpr ⟨zero_options hT h0,hcard⟩
  obtain ⟨L,hL,he⟩ := mem_testLists hm
  have hEq : (0::L).toFinset = T := by rw [List.toFinset_cons,he,insert_erase h0]
  have hgood : goodCheck (0::L) = true := (goodCheck_iff _).mpr (hEq.symm ▸ hT)
  have ht := List.all_eq_true.mp audit4_ok L hL
  simp [hgood, hEq] at ht
  have hs' := mem_big_stable ht a
  rwa [show shifted a T = S by simp [T,shifted_comp,xr_self,shifted_zero]] at hs'

/-- Exactly the translations obtained by sending a point of the prototype to the pivot. -/
private def options (x : Symbol) : List (Finset Symbol) :=
  prototypeList.map fun p => shifted (xr x p) prototype

private theorem option_complete {S : Finset Symbol} {x : Symbol} (hS : S ∈ big) (hx : x ∈ S) :
    S ∈ options x := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp hS
  obtain ⟨p,hp,hpx⟩ := mem_image.mp hx
  apply List.mem_map.mpr
  refine ⟨p,List.mem_toFinset.mp hp,?_⟩
  have ht : xr x p = t := by rw [← hpx, xr_comm p t, xr_cancel]
  rw [ht]

private def coverSearch : ℕ → List Symbol → Bool
  | _, [] => true
  | 0, _::_ => false
  | fuel+1, x::xs =>
    if (x::xs).length > 5*(fuel+1) then false
    else (options x).any fun S => coverSearch fuel ((x::xs).filter fun y => decide (y ∉ S))

private theorem coverSearch_complete (fuel : ℕ) (R : List Symbol) (hR : R.Nodup)
    (family : Finset (Finset Symbol)) (hfamily : family ⊆ big)
    (hcount : family.card ≤ fuel) (hcover : ∀ x ∈ R, ∃ S ∈ family, x ∈ S) :
    coverSearch fuel R = true := by
  induction fuel generalizing R family with
  | zero =>
      cases R with
      | nil => rfl
      | cons x xs =>
          have hempty : family = ∅ := card_eq_zero.mp (by omega)
          obtain ⟨S,hS,_⟩ := hcover x (List.mem_cons_self)
          simp [hempty] at hS
  | succ fuel ih =>
      cases R with
      | nil => rfl
      | cons x xs =>
          have hg : (x::xs).length ≤ 5*(fuel+1) := by
            have hsub : (x::xs).toFinset ⊆ family.biUnion id := by
              intro y hy
              exact mem_biUnion.mpr (hcover y (List.mem_toFinset.mp hy))
            calc
              _ = (x::xs).toFinset.card := (List.toFinset_card_of_nodup hR).symm
              _ ≤ (family.biUnion id).card := card_le_card hsub
              _ ≤ ∑ S ∈ family, S.card := card_biUnion_le
              _ = 5*family.card := by
                have hs (S) (hS : S ∈ family) : S.card = 5 := mem_big_card (hfamily hS)
                rw [sum_congr rfl hs]
                simp [Nat.mul_comm]
              _ ≤ 5*(fuel+1) := Nat.mul_le_mul_left _ hcount
          rw [coverSearch, if_neg (not_lt_of_ge hg)]
          obtain ⟨S,hS,hp⟩ := hcover x (List.mem_cons_self)
          apply List.any_eq_true.mpr
          refine ⟨S,option_complete (hfamily hS) hp,
            ih ((x::xs).filter fun y => decide (y ∉ S)) (hR.filter _) (family.erase S)
              ((erase_subset S family).trans hfamily) ?_ ?_⟩
          · rw [card_erase_of_mem hS]
            omega
          · intro y hy
            obtain ⟨hy,hyS⟩ := List.mem_filter.mp hy
            have hns : y ∉ S := of_decide_eq_true hyS
            obtain ⟨T,hT,hyt⟩ := hcover y hy
            exact ⟨T,mem_erase.mpr ⟨fun h => hns (h ▸ hyt),hT⟩,hyt⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem cover7_fails : coverSearch 7 (List.finRange 32) = false := by decide +kernel

private theorem eight_required (family : Finset (Finset Symbol)) (hfamily : family ⊆ big)
    (hcover : ∀ x : Symbol, ∃ S ∈ family, x ∈ S) : 8 ≤ family.card := by
  by_contra! h
  have hc := coverSearch_complete 7 (List.finRange 32) (List.nodup_finRange 32) family hfamily
    (by omega) (fun x _ => hcover x)
  rw [cover7_fails] at hc
  contradiction

private def required : ℕ → ℕ
  | 0 => 1
  | 1 => 8
  | k+2 => (32 * required (k+1) + 4) / 5

private theorem sum_slice {I : Type} [Fintype I] (A : I → Finset Symbol) :
    (∑ a : Symbol, Fintype.card {j : I // a ∈ A j}) = ∑ j : I, (A j).card := by
  classical
  calc
    _ = ∑ a : Symbol, ∑ j : I, if a ∈ A j then 1 else 0 := by
      apply sum_congr rfl
      intro a _
      rw [Fintype.card_subtype, ← sum_filter]
      simp
    _ = ∑ j : I, ∑ a : Symbol, if a ∈ A j then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp

/-- Each slice gives a covering in one fewer coordinate, and each box is counted in five slices. -/
private theorem required_le (d : ℕ) :
    ∀ {I : Type} [Fintype I] (B : I → Fin d → Finset Symbol),
      (∀ j i, B j i ∈ big) → (∀ w : Fin d → Symbol, ∃ j, ∀ i, w i ∈ B j i) →
      required d ≤ Fintype.card I := by
  induction d with
  | zero =>
      intro I inst B _ hc
      obtain ⟨j,_⟩ := hc (fun _ => 0)
      haveI : Nonempty I := ⟨j⟩
      exact Fintype.card_pos
  | succ d ih =>
      intro I inst B hB hc
      cases d with
      | zero =>
          classical
          let family := (univ : Finset I).image (fun j => B j 0)
          have hf : family ⊆ big := by
            intro S hs
            obtain ⟨j,_,rfl⟩ := mem_image.mp hs
            exact hB j 0
          apply (eight_required family hf ?_).trans
          simpa [family] using (card_image_le (s := (univ : Finset I)) (f := fun j => B j 0))
          intro a
          obtain ⟨j,hj⟩ := hc (fun _ => a)
          exact ⟨B j 0,mem_image.mpr ⟨j,mem_univ _,rfl⟩,hj 0⟩
      | succ k =>
          classical
          have hLower (a : Symbol) : required (k+1) ≤ Fintype.card {j : I // a ∈ B j 0} := by
            let Q (j : {j : I // a ∈ B j 0}) (i : Fin (k+1)) := B j.1 i.succ
            apply ih Q (fun j i => hB j.1 i.succ)
            intro w
            obtain ⟨j,hj⟩ := hc (Fin.cons a w)
            refine ⟨⟨j,by simpa using hj 0⟩, fun i => ?_⟩
            simpa [Q] using hj i.succ
          have h := sum_le_sum (fun a (_ : a ∈ (univ : Finset Symbol)) => hLower a)
          rw [sum_slice (fun j => B j 0)] at h
          have he : (∑ j : I, (B j 0).card) = 5 * Fintype.card I := by
            rw [sum_congr rfl (fun j _ => mem_big_card (hB j 0))]
            simp [Nat.mul_comm]
          rw [he] at h
          have h' : 32 * required (k+1) ≤ 5 * Fintype.card I := by simpa using h
          change (32 * required (k+1) + 4) / 5 ≤ Fintype.card I
          omega

private def place : Fin 4 × Fin 5 ≃ Fin 20 := by
  change Fin 4 × Fin 5 ≃ Fin (4 * 5)
  exact finProdFinEquiv

private def graph : SimpleGraph (Fin 20) where
  Adj v w := (place.symm v).1 = (place.symm w).1 ∧ cycleAdj (place.symm v).2 (place.symm w).2
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with he | he
    · exact Or.inr he
    · exact Or.inl he⟩
  loopless := ⟨fun v h => by
    have hi := (place.symm v).2.isLt
    rcases h.2 with he | he <;> omega⟩

private theorem adj_place (r s : Fin 4) (i j : Fin 5) :
    graph.Adj (place (r,i)) (place (s,j)) ↔ r = s ∧ cycleAdj i j := by
  change ((place.symm (place (r,i))).1 = (place.symm (place (s,j))).1 ∧
    cycleAdj (place.symm (place (r,i))).2 (place.symm (place (s,j))).2) ↔ _
  simp

private def codeWord : (Fin 20 → ZMod 2) ≃ (Fin 4 → Symbol) where
  toFun z r := code (fun i => z (place (r,i)))
  invFun z i := code.symm (z (place.symm i).1) (place.symm i).2
  left_inv z := by
    funext i
    simp
  right_inv z := by
    funext r
    change code (fun i => code.symm (z (place.symm (place (r,i))).1) (place.symm (place (r,i))).2) = z r
    simp

private theorem codeWord_apply (z : Fin 20 → ZMod 2) (r : Fin 4) (i : Fin 5) :
    code.symm (codeWord z r) i = z (place (r,i)) := by
  change code.symm (code (fun j => z (place (r,j)))) i = _
  rw [code.symm_apply_apply]

private def GoodWords (W : Finset (Fin 4 → Symbol)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, ∀ r, goodPair (u r) (v r) = true

private theorem good_words (S : Finset (Fin 20 → ZMod 2)) :
    Good graph S ↔ GoodWords (S.map codeWord.toEmbedding) := by
  constructor
  · intro h u hu v hv r
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    change goodPair (codeWord x r) (codeWord y r) = true
    by_cases hxy : x = y
    · subst y
      simp [goodPair,xr_self]
    · apply (pair_correct _ _).mpr
      intro i hi
      simp only [codeWord_apply] at hi
      obtain ⟨w,hw,hwbits⟩ := h x hx y hy hxy (place (r,i)) hi
      let s := (place.symm w).1
      let j := (place.symm w).2
      have he : place (s,j) = w := place.apply_symm_apply w
      rw [← he, adj_place] at hw
      rw [← he, ← hw.1] at hwbits
      exact ⟨j,hw.2,by simpa only [codeWord_apply, Pi.add_apply] using hwbits⟩
  · intro h x hx y hy _ v hv
    have hm (z : Fin 20 → ZMod 2) (hz : z ∈ S) :
        codeWord z ∈ S.map codeWord.toEmbedding := mem_map.mpr ⟨z,hz,rfl⟩
    let r := (place.symm v).1
    let i := (place.symm v).2
    have he : place (r,i) = v := place.apply_symm_apply v
    rw [← he] at hv ⊢
    have hbit : code.symm (codeWord x r) i + code.symm (codeWord y r) i = 1 := by
      simpa only [codeWord_apply, Pi.add_apply] using hv
    obtain ⟨j,hj,hbit'⟩ := (pair_correct _ _).mp (h _ (hm x hx) _ (hm y hy) r) i hbit
    exact ⟨place (r,j),(adj_place r r i j).mpr ⟨rfl,hj⟩,by simpa only [codeWord_apply, Pi.add_apply] using hbit'⟩

private theorem large_good : ∃ S : Finset (Fin 20 → ZMod 2), Good graph S ∧ S.card = 2^9 := by
  let pool : Finset (Fin 4 → Symbol) := Fintype.piFinset (fun _ => prototype)
  have hp : pool.card = 625 := by
    rw [show pool = Fintype.piFinset (fun _ : Fin 4 => prototype) from rfl, Fintype.card_piFinset]
    have hcard : prototype.card = 5 := by decide
    simp [hcard]
  obtain ⟨W,hW,hc⟩ := exists_subset_card_eq (s := pool) (show 2^9 ≤ pool.card by norm_num [hp])
  let S := W.map codeWord.symm.toEmbedding
  refine ⟨S,(good_words _).mpr ?_,by rw [show S = W.map codeWord.symm.toEmbedding from rfl,card_map,hc]⟩
  have he : S.map codeWord.toEmbedding = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz,hze⟩ := mem_map.mp hx
      obtain ⟨w,hw,hwz⟩ := mem_map.mp hz
      change codeWord z = x at hze
      change codeWord.symm w = z at hwz
      rw [← hwz, codeWord.apply_symm_apply] at hze
      exact hze ▸ hw
    · intro hx
      exact mem_map.mpr ⟨codeWord.symm x,mem_map.mpr ⟨x,hx,rfl⟩,codeWord.apply_symm_apply x⟩
  rw [he]
  exact fun u hu v hv r => prototype_good _ (Fintype.mem_piFinset.mp (hW hu) r)
    _ (Fintype.mem_piFinset.mp (hW hv) r)

private theorem projection_card (W : Finset (Fin 4 → Symbol)) (hW : GoodWords W)
    (hc : W.card = 512) (t : Fin 4) : ((W.image (fun w => w t))).card = 5 := by
  classical
  let Q (r : Fin 4) := W.image (fun w => w r)
  have allGood (r : Fin 4) : GoodBlock (Q r) := by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact hW x hx y hy r
  have allLe (r : Fin 4) : (Q r).card ≤ 5 := no_six (allGood r)
  change (Q t).card = 5
  by_contra hn
  have hsmall : (Q t).card ≤ 4 := by have := allLe t; omega
  have hsub : W ⊆ Fintype.piFinset Q := by
    intro x hx
    exact Fintype.mem_piFinset.mpr (fun r => mem_image.mpr ⟨x,hx,rfl⟩)
  have hle := card_le_card hsub
  rw [Fintype.card_piFinset, hc] at hle
  have hProd : (∏ r : Fin 4, (Q r).card) ≤ 500 := by
    calc
      _ ≤ ∏ r : Fin 4, if r=t then 4 else 5 := by
        apply prod_le_prod'
        intro r _
        by_cases hr : r=t
        · simpa [hr] using hsmall
        · simpa [hr] using allLe r
      _ = 500 := by fin_cases t <;> decide
  omega

set_option maxRecDepth 12000 in
private theorem no_partition (P : Fin 2048 → Finset (Fin 20 → ZMod 2))
    (hP : ∀ j, Good graph (P j) ∧ (P j).card = 512) (hdis : Pairwise fun i j => Disjoint (P i) (P j)) :
    False := by
  classical
  let C (j : Fin 2048) := (P j).map codeWord.toEmbedding
  have hc (j : Fin 2048) : (C j).card = 512 := by exact (card_map _).trans (hP j).2
  have hg (j : Fin 2048) : GoodWords (C j) := (good_words _).mp (hP j).1
  have hd : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,he⟩ := mem_map.mp hy
    have he' : b = a := codeWord.injective he
    exact disjoint_left.mp (hdis hij) ha (he' ▸ hb)
  have hcover : (univ : Finset (Fin 2048)).biUnion C = univ := by
    apply eq_univ_of_card
    rw [card_biUnion (fun i _ j _ hij => hd hij)]
    simp only [hc, sum_const, smul_eq_mul, card_univ, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const] <;> decide
  let B (j : Fin 2048) (r : Fin 4) := (C j).image (fun w => w r)
  have hb (j : Fin 2048) (r : Fin 4) : B j r ∈ big := by
    have hgood : GoodBlock (B j r) := by
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact hg j x hx y hy r
    exact all_big hgood (projection_card _ (hg j) (hc j) r)
  have hbound := required_le 4 B hb (fun w => by
    have hw : w ∈ (univ : Finset (Fin 2048)).biUnion C := by rw [hcover]; exact mem_univ _
    simp only [mem_biUnion] at hw
    obtain ⟨j,_,hj⟩ := hw
    exact ⟨j,fun r => mem_image.mpr ⟨w,hj,rfl⟩⟩)
  have he : required 4 = 2132 := by decide
  rw [he,Fintype.card_fin] at hbound
  omega

theorem counterexample : ¬ (type_of% @OMA.S_mo_143392.main) := by
  intro h
  obtain ⟨P,hP,hdis⟩ := h 20 9 graph large_good
  exact no_partition P hP hdis

end OMA.S_mo_143392

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143392.main) :=
  OMA.S_mo_143392.counterexample
