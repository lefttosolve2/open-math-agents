import OMAStatements.S_mo_365434

open OMA.S_mo_365434

namespace P_mo_365434

private abbrev FDL3 : Type :=
  {f : (Fin 3 → Bool) → Bool //
    Monotone f ∧ f (fun _ => false) = false ∧ f (fun _ => true) = true}

private instance : DistribLattice FDL3 where
  le a b := a.1 ≤ b.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm a b h1 h2 := Subtype.ext (le_antisymm h1 h2)
  sup a b := ⟨a.1 ⊔ b.1,
    fun _ _ h => sup_le_sup (a.2.1 h) (b.2.1 h),
    by simp [a.2.2.1, b.2.2.1],
    by simp [a.2.2.2, b.2.2.2]⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf a b := ⟨a.1 ⊓ b.1,
    fun _ _ h => inf_le_inf (a.2.1 h) (b.2.1 h),
    by simp [a.2.2.1, b.2.2.1],
    by simp [a.2.2.2, b.2.2.2]⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf a b c := le_sup_inf (x := a.1) (y := b.1) (z := c.1)

private lemma eq_true_of_true_le {b : Bool} (h : true ≤ b) : b = true := by
  cases b
  · exact absurd h (by decide)
  · rfl

private lemma my_inf_sup'_left {M ι : Type} [DistribLattice M] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → M) (a : M) : a ⊓ s.sup' hs f = s.sup' hs (fun i => a ⊓ f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp
  | cons x t hx ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, inf_sup_left, ih]

private lemma my_inf_sup'_right {M ι : Type} [DistribLattice M] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → M) (a : M) : s.sup' hs f ⊓ a = s.sup' hs (fun i => f i ⊓ a) := by
  rw [inf_comm, my_inf_sup'_left]
  refine Finset.sup'_congr hs rfl fun i _ => inf_comm _ _

private def gen3 (i : Fin 3) : FDL3 :=
  ⟨fun v => v i, fun _ _ h => h i, rfl, rfl⟩

private def suppSet (v : Fin 3 → Bool) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => v i = true)

private lemma suppSet_nonempty {u : FDL3} {v : Fin 3 → Bool} (hv : u.1 v = true) :
    (suppSet v).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hfalse : v = fun _ => false := by
    ext i
    by_contra hi
    have htrue : v i = true := by cases hvi : v i <;> simp_all
    have hmem : i ∈ suppSet v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
    rw [h] at hmem
    exact Finset.notMem_empty i hmem
  rw [hfalse, u.2.2.1] at hv
  exact Bool.false_ne_true hv

private def trueSet (u : FDL3) : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun v => u.1 v = true)

private lemma trueSet_nonempty (u : FDL3) : (trueSet u).Nonempty :=
  ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2.2.2⟩⟩

private def termOf {M : Type} [DistribLattice M] (f : Fin 3 → M) (v : Fin 3 → Bool)
    (hv : (suppSet v).Nonempty) : M :=
  (suppSet v).inf' hv f

private lemma termOf_sup {M : Type} [DistribLattice M] (f : Fin 3 → M)
    {v w : Fin 3 → Bool} (hv : (suppSet v).Nonempty) (hw : (suppSet w).Nonempty)
    (hvw : (suppSet (v ⊔ w)).Nonempty) :
    termOf f v hv ⊓ termOf f w hw = termOf f (v ⊔ w) hvw := by
  unfold termOf
  have hunion : suppSet (v ⊔ w) = suppSet v ∪ suppSet w := by
    ext i
    simp [suppSet]
  rw [← Finset.inf'_union hv hw f]
  congr 1
  exact hunion.symm

private def evalDNF {M : Type} [DistribLattice M] (f : Fin 3 → M) (u : FDL3) : M :=
  (trueSet u).sup' (trueSet_nonempty u) fun v =>
    if h : (suppSet v).Nonempty then termOf f v h else f 0

private lemma evalDNF_eq_sup' {M : Type} [DistribLattice M] (f : Fin 3 → M) (u : FDL3) :
    evalDNF f u = (trueSet u).sup' (trueSet_nonempty u) (fun v =>
      if h : (suppSet v).Nonempty then (suppSet v).inf' h f else f 0) := rfl

private lemma evalDNF_map_sup {M : Type} [DistribLattice M] (f : Fin 3 → M) (u1 u2 : FDL3) :
    evalDNF f (u1 ⊔ u2) = evalDNF f u1 ⊔ evalDNF f u2 := by
  unfold evalDNF
  have hunion : trueSet (u1 ⊔ u2) = trueSet u1 ∪ trueSet u2 := by
    ext v
    simp only [trueSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    change (u1.1 v || u2.1 v) = true ↔ u1.1 v = true ∨ u2.1 v = true
    simp [Bool.or_eq_true]
  rw [← Finset.sup'_union (trueSet_nonempty u1) (trueSet_nonempty u2)]
  congr 1

private lemma evalDNF_map_inf {M : Type} [DistribLattice M] (f : Fin 3 → M) (u1 u2 : FDL3) :
    evalDNF f (u1 ⊓ u2) = evalDNF f u1 ⊓ evalDNF f u2 := by
  let g : (Fin 3 → Bool) → M := fun v =>
    if h : (suppSet v).Nonempty then termOf f v h else f 0
  have hle1 : evalDNF f (u1 ⊓ u2) ≤ evalDNF f u1 ⊓ evalDNF f u2 := by
    apply le_inf
    · unfold evalDNF
      apply Finset.sup'_le
      intro v hv
      have hv1 : v ∈ trueSet u1 := by
        simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have : (u1.1 v && u2.1 v) = true := hv
        exact (Bool.and_eq_true _ _).mp this |>.1
      exact Finset.le_sup' g hv1
    · unfold evalDNF
      apply Finset.sup'_le
      intro v hv
      have hv2 : v ∈ trueSet u2 := by
        simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have : (u1.1 v && u2.1 v) = true := hv
        exact (Bool.and_eq_true _ _).mp this |>.2
      exact Finset.le_sup' g hv2
  have hle2 : evalDNF f u1 ⊓ evalDNF f u2 ≤ evalDNF f (u1 ⊓ u2) := by
    change ((trueSet u1).sup' (trueSet_nonempty u1) g) ⊓
      ((trueSet u2).sup' (trueSet_nonempty u2) g) ≤ evalDNF f (u1 ⊓ u2)
    rw [my_inf_sup'_right]
    apply Finset.sup'_le
    intro v hv
    rw [my_inf_sup'_left]
    apply Finset.sup'_le
    intro w hw
    have hv' : u1.1 v = true := (Finset.mem_filter.mp hv).2
    have hw' : u2.1 w = true := (Finset.mem_filter.mp hw).2
    have hsv : (suppSet v).Nonempty := suppSet_nonempty hv'
    have hsw : (suppSet w).Nonempty := suppSet_nonempty hw'
    have hvw1 : u1.1 (v ⊔ w) = true := by
      have hm := u1.2.1 (le_sup_left : v ≤ v ⊔ w)
      rw [hv'] at hm
      exact eq_true_of_true_le hm
    have hvw2 : u2.1 (v ⊔ w) = true := by
      have hm := u2.2.1 (le_sup_right : w ≤ v ⊔ w)
      rw [hw'] at hm
      exact eq_true_of_true_le hm
    have hvw_mem : v ⊔ w ∈ trueSet (u1 ⊓ u2) := by
      simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and]
      change (u1.1 (v ⊔ w) && u2.1 (v ⊔ w)) = true
      rw [hvw1, hvw2]; rfl
    have hsvw : (suppSet (v ⊔ w)).Nonempty := suppSet_nonempty hvw1
    have hgeq : g v ⊓ g w = g (v ⊔ w) := by
      dsimp only [g]
      rw [dif_pos hsv, dif_pos hsw, dif_pos hsvw]
      exact termOf_sup f hsv hsw hsvw
    rw [hgeq]
    exact Finset.le_sup' g hvw_mem
  exact le_antisymm hle1 hle2

private lemma evalDNF_gen3 {M : Type} [DistribLattice M] (f : Fin 3 → M) (i : Fin 3) :
    evalDNF f (gen3 i) = f i := by
  let g : (Fin 3 → Bool) → M := fun v =>
    if h : (suppSet v).Nonempty then termOf f v h else f 0
  apply le_antisymm
  · unfold evalDNF
    apply Finset.sup'_le
    intro v hv
    have hvi : v i = true := (Finset.mem_filter.mp hv).2
    have hne : (suppSet v).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩⟩
    rw [dif_pos hne]
    exact Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
  · let vi : Fin 3 → Bool := fun j => decide (j = i)
    have hvi_mem : vi ∈ trueSet (gen3 i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gen3, vi]⟩
    have hsupp : suppSet vi = {i} := by
      ext j; simp [suppSet, vi]
    have hne : (suppSet vi).Nonempty := by rw [hsupp]; exact Finset.singleton_nonempty i
    have hg : g vi = f i := by
      dsimp only [g]
      rw [dif_pos hne]
      unfold termOf
      simp [hsupp]
    rw [← hg]
    exact Finset.le_sup' g hvi_mem

private lemma evalDNF_self (u : FDL3) : evalDNF gen3 u = u := by
  apply Subtype.ext
  funext v
  have h1 : (evalDNF gen3 u).1 v = true ↔ u.1 v = true := by
    constructor
    · intro h
      have hle : ∀ w ∈ trueSet u,
          (if hw : (suppSet w).Nonempty then (termOf gen3 w hw).1 v else (gen3 0).1 v) = true →
          u.1 v = true := by
        intro w hw hterm
        have hwu : u.1 w = true := (Finset.mem_filter.mp hw).2
        have hne := suppSet_nonempty hwu
        rw [dif_pos hne] at hterm
        have hle_wv : w ≤ v := by
          intro i
          cases hwi : w i
          · exact Bool.false_le _
          · have himem : i ∈ suppSet w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
            have hle_i : termOf gen3 w hne ≤ gen3 i := Finset.inf'_le gen3 himem
            have hvi := hle_i v
            rw [hterm] at hvi
            exact hvi
        have hm := u.2.1 hle_wv
        rw [hwu] at hm
        exact eq_true_of_true_le hm
      -- Since evalDNF is a finite sup, at least one term evaluates to true at v
      by_contra hfalse
      have hbot : ∀ w ∈ trueSet u,
          (if hw : (suppSet w).Nonempty then (termOf gen3 w hw).1 v else (gen3 0).1 v) = false := by
        intro w hw
        cases ht : (if hw : (suppSet w).Nonempty then (termOf gen3 w hw).1 v else (gen3 0).1 v)
        · rfl
        · exact absurd (hle w hw ht) hfalse
      have hev_eq : (evalDNF gen3 u).1 v = false := by
        have hsup_false : ∀ (s : Finset (Fin 3 → Bool)) (hs : s.Nonempty) (F : (Fin 3 → Bool) → FDL3),
            (∀ w ∈ s, (F w).1 v = false) → (s.sup' hs F).1 v = false := by
          intro s hs F hF
          induction hs using Finset.Nonempty.cons_induction with
          | singleton a => simpa using hF a (Finset.mem_singleton_self a)
          | cons a t ha ht ih =>
            rw [Finset.sup'_cons ht]
            change ((F a).1 v || (t.sup' ht F).1 v) = false
            rw [hF a (Finset.mem_cons_self a t), ih (fun w hw => hF w (Finset.mem_cons_of_mem hw))]
            rfl
        exact hsup_false (trueSet u) (trueSet_nonempty u) _ (fun w hw => by
          have := hbot w hw
          split_ifs at this ⊢ <;> exact this)
      rw [h] at hev_eq
      exact Bool.false_ne_true hev_eq.symm
    · intro hvu
      have hvmem : v ∈ trueSet u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩
      have hne := suppSet_nonempty hvu
      have hterm_true : (termOf gen3 v hne).1 v = true := by
        have : ∀ (s : Finset (Fin 3)) (hs : s.Nonempty),
            (∀ i ∈ s, v i = true) → (s.inf' hs gen3).1 v = true := by
          intro s hs hvs
          induction hs using Finset.Nonempty.cons_induction with
          | singleton a => simpa [gen3] using hvs a (Finset.mem_singleton_self a)
          | cons a t ha ht ih =>
            rw [Finset.inf'_cons ht]
            change ((gen3 a).1 v && (t.inf' ht gen3).1 v) = true
            rw [show (gen3 a).1 v = true from hvs a (Finset.mem_cons_self a t),
                ih (fun i hi => hvs i (Finset.mem_cons_of_mem hi))]
            rfl
        exact this (suppSet v) hne (fun i hi => (Finset.mem_filter.mp hi).2)
      have hle : (if h : (suppSet v).Nonempty then termOf gen3 v h else gen3 0) ≤ evalDNF gen3 u :=
        Finset.le_sup' (fun w => if h : (suppSet w).Nonempty then termOf gen3 w h else gen3 0) hvmem
      have hle_v := hle v
      rw [dif_pos hne, hterm_true] at hle_v
      exact eq_true_of_true_le hle_v
  cases hL : (evalDNF gen3 u).1 v <;> cases hR : u.1 v <;> simp_all

private lemma map_evalDNF {M : Type} [DistribLattice M] (φ : LatticeHom FDL3 M) (u : FDL3) :
    φ (evalDNF gen3 u) = evalDNF (fun i => φ (gen3 i)) u := by
  unfold evalDNF
  rw [map_finset_sup']
  refine Finset.sup'_congr (trueSet_nonempty u) rfl ?_
  intro v _
  dsimp only [Function.comp_apply]
  split_ifs with h
  · unfold termOf
    exact map_finset_inf' φ h gen3
  · rfl

private def evalDNFHom {M : Type} [DistribLattice M] (f : Fin 3 → M) : LatticeHom FDL3 M where
  toFun := evalDNF f
  map_sup' := evalDNF_map_sup f
  map_inf' := evalDNF_map_inf f

private lemma FDL3_isFree : IsFree FDL3 gen3 := by
  intro M _ f
  refine ⟨evalDNFHom f, fun i => evalDNF_gen3 f i, fun φ hφ => ?_⟩
  ext u
  conv_lhs => rw [← evalDNF_self u]
  rw [map_evalDNF]
  have hfun : (fun i => φ (gen3 i)) = f := funext hφ
  rw [hfun]
  rfl

private def swap3 : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2

private def swapFDL : FDL3 ≃o FDL3 where
  toFun u := ⟨fun v => u.1 (v ∘ swap3),
    fun _ _ h => u.2.1 (fun i => h (swap3 i)),
    by simpa using u.2.2.1,
    by simpa using u.2.2.2⟩
  invFun u := ⟨fun v => u.1 (v ∘ swap3),
    fun _ _ h => u.2.1 (fun i => h (swap3 i)),
    by simpa using u.2.2.1,
    by simpa using u.2.2.2⟩
  left_inv u := Subtype.ext <| funext fun v => by
    change u.1 (v ∘ swap3 ∘ swap3) = u.1 v
    have : swap3 ∘ swap3 = id := funext fun i => Equiv.swap_apply_self 1 2 i
    rw [this]; rfl
  right_inv u := Subtype.ext <| funext fun v => by
    change u.1 (v ∘ swap3 ∘ swap3) = u.1 v
    have : swap3 ∘ swap3 = id := funext fun i => Equiv.swap_apply_self 1 2 i
    rw [this]; rfl
  map_rel_iff' := by
    intro a b
    constructor
    · intro h v
      have hv := h (v ∘ swap3)
      have hss : (v ∘ swap3) ∘ swap3 = v := funext fun i => by
        simp [Function.comp, swap3, Equiv.swap_apply_self]
      simpa [hss] using hv
    · intro h v
      exact h (v ∘ swap3)

private lemma swapFDL_gen3 (i : Fin 3) : swapFDL (gen3 i) = gen3 (swap3 i) := by
  apply Subtype.ext; funext v; rfl

private def vec3Idx (v : Fin 3 → Bool) : Fin 8 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0), by
    cases v 0 <;> cases v 1 <;> cases v 2 <;> decide⟩

private def idxToVec3 (k : Fin 8) : Fin 3 → Bool :=
  fun i => k.val.testBit i.val

private lemma vec3Idx_idxToVec3 (k : Fin 8) : vec3Idx (idxToVec3 k) = k := by
  have h : ∀ k : Fin 8, vec3Idx (idxToVec3 k) = k := by decide +kernel
  exact h k

private lemma idxToVec3_vec3Idx (v : Fin 3 → Bool) : idxToVec3 (vec3Idx v) = v := by
  funext i
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> fin_cases i <;>
    simp [idxToVec3, vec3Idx, h0, h1, h2] <;> decide

private def isFDL3Mask (m : Fin 256) : Bool :=
  !(m.val.testBit 0) && m.val.testBit 7 &&
    (List.finRange 8).all fun a =>
      (List.finRange 8).all fun b =>
        if (a.val &&& b.val) == a.val then
          !(m.val.testBit a.val) || m.val.testBit b.val
        else true

private def swapMask (m : Fin 256) : Fin 256 :=
  ⟨(List.finRange 8).foldl
      (fun acc k =>
        let k' := (if k.val.testBit 0 then 1 else 0) +
                  (if k.val.testBit 2 then 2 else 0) +
                  (if k.val.testBit 1 then 4 else 0)
        if m.val.testBit k' then acc + 2 ^ k.val else acc) 0,
    by
      have h : ∀ m : Fin 256,
        (List.finRange 8).foldl
          (fun acc k =>
            let k' := (if k.val.testBit 0 then 1 else 0) +
                      (if k.val.testBit 2 then 2 else 0) +
                      (if k.val.testBit 1 then 4 else 0)
            if m.val.testBit k' then acc + 2 ^ k.val else acc) 0 < 256 := by decide +kernel
      exact h m⟩

private def funToMask (f : (Fin 3 → Bool) → Bool) : Fin 256 :=
  ⟨(if f (idxToVec3 0) then 1 else 0) + (if f (idxToVec3 1) then 2 else 0) +
   (if f (idxToVec3 2) then 4 else 0) + (if f (idxToVec3 3) then 8 else 0) +
   (if f (idxToVec3 4) then 16 else 0) + (if f (idxToVec3 5) then 32 else 0) +
   (if f (idxToVec3 6) then 64 else 0) + (if f (idxToVec3 7) then 128 else 0), by
    cases f (idxToVec3 0) <;> cases f (idxToVec3 1) <;> cases f (idxToVec3 2) <;>
    cases f (idxToVec3 3) <;> cases f (idxToVec3 4) <;> cases f (idxToVec3 5) <;>
    cases f (idxToVec3 6) <;> cases f (idxToVec3 7) <;> decide⟩

private lemma testBit_funToMask (f : (Fin 3 → Bool) → Bool) (k : Fin 8) :
    (funToMask f).val.testBit k.val = f (idxToVec3 k) := by
  have hdec : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Fin 8),
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
       (if b6 then 64 else 0) + (if b7 then 128 else 0)).testBit k.val =
      match k with
      | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
      | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 := by decide +kernel
  unfold funToMask
  dsimp only
  rw [hdec]
  fin_cases k <;> rfl

private lemma mask_le_iff (a b : Fin 8) :
    idxToVec3 a ≤ idxToVec3 b ↔ (a.val &&& b.val) == a.val := by
  have h : ∀ a b : Fin 8,
      (∀ i : Fin 3, idxToVec3 a i ≤ idxToVec3 b i) ↔ ((a.val &&& b.val) == a.val) = true := by
    decide +kernel
  exact h a b

private lemma isFDL3Mask_iff (m : Fin 256) :
    isFDL3Mask m = true ↔
      Monotone (fun v => m.val.testBit (vec3Idx v).val) ∧
      m.val.testBit (vec3Idx (fun _ => false)).val = false ∧
      m.val.testBit (vec3Idx (fun _ => true)).val = true := by
  constructor
  · intro hm
    simp only [isFDL3Mask, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_finRange, true_implies] at hm
    rcases hm with ⟨⟨h0, h7⟩, hmono⟩
    refine ⟨?_, h0, h7⟩
    intro v w hvw
    have hab : (vec3Idx v).val &&& (vec3Idx w).val == (vec3Idx v).val := by
      rw [← mask_le_iff, idxToVec3_vec3Idx, idxToVec3_vec3Idx]
      exact hvw
    have hm' := hmono (vec3Idx v) (vec3Idx w)
    rw [if_pos hab] at hm'
    cases hv : m.val.testBit (vec3Idx v).val <;> cases hw : m.val.testBit (vec3Idx w).val <;>
      simp_all
  · rintro ⟨hmono, h0, h7⟩
    simp only [isFDL3Mask, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_finRange, true_implies]
    refine ⟨⟨h0, h7⟩, fun a b => ?_⟩
    split_ifs with hab
    · have hle : idxToVec3 a ≤ idxToVec3 b := (mask_le_iff a b).mpr hab
      have hmb := hmono hle
      dsimp only at hmb
      rw [vec3Idx_idxToVec3, vec3Idx_idxToVec3] at hmb
      cases ha : m.val.testBit a.val <;> cases hb : m.val.testBit b.val <;> simp_all
      exact absurd hmb (by decide)
    · rfl

private lemma fin256_eq_of_testBit {x y : Fin 256}
    (h : ∀ k : Fin 8, x.val.testBit k.val = y.val.testBit k.val) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 8
  · exact h ⟨n, hn⟩
  · have h256 : 256 ≤ 2 ^ n :=
      (show (256 : ℕ) = 2 ^ 8 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have hx : x.val < 2 ^ n := lt_of_lt_of_le x.isLt h256
    have hy : y.val < 2 ^ n := lt_of_lt_of_le y.isLt h256
    rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

private def fdl3Equiv : FDL3 ≃ {m : Fin 256 // isFDL3Mask m = true} where
  toFun u := ⟨funToMask u.1, by
    rw [isFDL3Mask_iff]
    have hfun : ∀ v : Fin 3 → Bool, (funToMask u.1).val.testBit (vec3Idx v).val = u.1 v := fun v => by
      rw [testBit_funToMask, idxToVec3_vec3Idx]
    have hfun' : (fun v => (funToMask u.1).val.testBit (vec3Idx v).val) = u.1 := funext hfun
    rw [hfun', hfun, hfun]
    exact u.2⟩
  invFun m := ⟨fun v => m.1.val.testBit (vec3Idx v).val, (isFDL3Mask_iff m.1).mp m.2⟩
  left_inv u := Subtype.ext <| funext fun v => by
    change (funToMask u.1).val.testBit (vec3Idx v).val = u.1 v
    rw [testBit_funToMask, idxToVec3_vec3Idx]
  right_inv m := Subtype.ext <| by
    apply fin256_eq_of_testBit
    intro k
    change (funToMask (fun v => m.1.val.testBit (vec3Idx v).val)).val.testBit k.val = m.1.val.testBit k.val
    rw [testBit_funToMask, vec3Idx_idxToVec3]

private lemma fdl3Equiv_swap (u : FDL3) :
    (fdl3Equiv (swapFDL u)).1 = swapMask (fdl3Equiv u).1 := by
  apply fin256_eq_of_testBit
  intro k
  change (funToMask (swapFDL u).1).val.testBit k.val = (swapMask (funToMask u.1)).val.testBit k.val
  rw [testBit_funToMask]
  change u.1 (idxToVec3 k ∘ swap3) = (swapMask (funToMask u.1)).val.testBit k.val
  have hswap : ∀ m : Fin 256, ∀ k : Fin 8,
      (swapMask m).val.testBit k.val = m.val.testBit (vec3Idx (idxToVec3 k ∘ swap3)).val := by
    decide +kernel
  rw [hswap, testBit_funToMask, idxToVec3_vec3Idx]

private def fixedEquiv :
    {u : FDL3 // swapFDL u = u} ≃ {m : Fin 256 // isFDL3Mask m = true ∧ swapMask m = m} where
  toFun u := ⟨(fdl3Equiv u.1).1, (fdl3Equiv u.1).2, by
    rw [← fdl3Equiv_swap u.1, u.2]⟩
  invFun m := ⟨fdl3Equiv.symm ⟨m.1, m.2.1⟩, by
    apply fdl3Equiv.injective
    apply Subtype.ext
    rw [fdl3Equiv_swap, fdl3Equiv.apply_symm_apply]
    exact m.2.2⟩
  left_inv u := Subtype.ext (fdl3Equiv.symm_apply_apply u.1)
  right_inv m := Subtype.ext <| by
    change (fdl3Equiv (fdl3Equiv.symm ⟨m.1, m.2.1⟩)).1 = m.1
    rw [fdl3Equiv.apply_symm_apply]

private lemma card_FDL3_mask :
    Fintype.card {m : Fin 256 // isFDL3Mask m = true} = 18 := by decide +kernel

private lemma card_fixed_mask :
    Fintype.card {m : Fin 256 // isFDL3Mask m = true ∧ swapMask m = m} = 8 := by decide +kernel

/-! ### 4-element concrete distributive lattice `Bool × Bool` for `|X| = 2` -/

private def evalB2 {M : Type} [DistribLattice M] (a b : M) (p : Bool × Bool) : M :=
  match p with
  | (true, true) => a ⊔ b
  | (true, false) => a
  | (false, true) => b
  | (false, false) => a ⊓ b

private def evalB2Hom {M : Type} [DistribLattice M] (a b : M) : LatticeHom (Bool × Bool) M where
  toFun := evalB2 a b
  map_sup' p q := by
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    have h1 : a ⊓ b ≤ a := inf_le_left
    have h2 : a ⊓ b ≤ b := inf_le_right
    have h3 : a ≤ a ⊔ b := le_sup_left
    have h4 : b ≤ a ⊔ b := le_sup_right
    have h5 : a ⊓ b ≤ a ⊔ b := h1.trans h3
    change evalB2 a b (p1 || q1, p2 || q2) = evalB2 a b (p1, p2) ⊔ evalB2 a b (q1, q2)
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
      simp only [Bool.or_true, Bool.or_false, evalB2] <;>
      apply le_antisymm <;>
      (try simp only [sup_le_iff, le_inf_iff]) <;>
      (repeat (any_goals apply And.intro)) <;>
      first | exact le_rfl | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
            | exact le_sup_left | exact le_sup_right | exact inf_le_left | exact inf_le_right
            | exact h1.trans le_sup_left | exact h2.trans le_sup_left
            | exact h1.trans le_sup_right | exact h2.trans le_sup_right
            | exact h3.trans le_sup_left | exact h4.trans le_sup_left
            | exact h3.trans le_sup_right | exact h4.trans le_sup_right
  map_inf' p q := by
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    have h1 : a ⊓ b ≤ a := inf_le_left
    have h2 : a ⊓ b ≤ b := inf_le_right
    have h3 : a ≤ a ⊔ b := le_sup_left
    have h4 : b ≤ a ⊔ b := le_sup_right
    have h5 : a ⊓ b ≤ a ⊔ b := h1.trans h3
    change evalB2 a b (p1 && q1, p2 && q2) = evalB2 a b (p1, p2) ⊓ evalB2 a b (q1, q2)
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
      simp only [Bool.and_true, Bool.and_false, evalB2] <;>
      apply le_antisymm <;>
      (try simp only [sup_le_iff, le_inf_iff]) <;>
      (repeat (any_goals apply And.intro)) <;>
      first | exact le_rfl | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
            | exact le_sup_left | exact le_sup_right | exact inf_le_left | exact inf_le_right
            | exact h1.trans le_sup_left | exact h2.trans le_sup_left
            | exact h1.trans le_sup_right | exact h2.trans le_sup_right
            | exact h3.trans le_sup_left | exact h4.trans le_sup_left
            | exact h3.trans le_sup_right | exact h4.trans le_sup_right
            | exact inf_le_left.trans h1 | exact inf_le_left.trans h2
            | exact inf_le_right.trans h1 | exact inf_le_right.trans h2

private instance : DistribLattice Empty where
  le a _ := a.elim
  lt a _ := a.elim
  le_refl a := a.elim
  le_trans a := a.elim
  lt_iff_le_not_ge a := a.elim
  le_antisymm a := a.elim
  sup a _ := a.elim
  le_sup_left a := a.elim
  le_sup_right a := a.elim
  sup_le a := a.elim
  inf a _ := a.elim
  inf_le_left a := a.elim
  inf_le_right a := a.elim
  le_inf a := a.elim
  le_sup_inf a := a.elim

private lemma not_isFree_of_card_eight {F : Type} [DistribLattice F]
    (eF : F ≃ {u : FDL3 // swapFDL u = u}) {X : Type} (h : X → F) (hfree : IsFree F h) :
    False := by
  let eMask : F ≃ {m : Fin 256 // isFDL3Mask m = true ∧ swapMask m = m} := eF.trans fixedEquiv
  letI : Fintype F := Fintype.ofEquiv _ eMask.symm
  letI : Fintype FDL3 := Fintype.ofEquiv _ (Equiv.symm fdl3Equiv)
  have hcardF : Fintype.card F = 8 := by
    rw [Fintype.card_congr eMask, card_fixed_mask]
  have hcard3 : Fintype.card FDL3 = 18 := by
    rw [Fintype.card_congr fdl3Equiv, card_FDL3_mask]
  by_cases hne : Nonempty X
  · rcases hne with ⟨x0⟩
    by_cases hsub : ∀ x : X, x = x0
    · -- |X| = 1: F is subsingleton, contradicting |F| = 8
      let cnst : LatticeHom F F :=
        { toFun := fun _ => h x0
          map_sup' := fun _ _ => (sup_idem _).symm
          map_inf' := fun _ _ => (inf_idem _).symm }
      have heq : cnst = LatticeHom.id F := (hfree F h).unique
        (fun x => by rw [hsub x]; rfl) (fun _ => rfl)
      have hsubF : Subsingleton F := ⟨fun a b => by
        have ha := congrArg (fun φ : LatticeHom F F => φ a) heq
        have hb := congrArg (fun φ : LatticeHom F F => φ b) heq
        exact ha.symm.trans hb⟩
      have hle1 : Fintype.card F ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsubF
      omega
    · push Not at hsub
      rcases hsub with ⟨x1, hx10⟩
      by_cases htwo : ∀ x : X, x = x0 ∨ x = x1
      · -- |X| = 2: F embeds into Bool × Bool, contradicting 8 ≤ 4
        classical
        let f2 : X → Bool × Bool := fun x => if x = x0 then (true, false) else (false, true)
        rcases (hfree (Bool × Bool) f2).exists with ⟨φ, hφ⟩
        have hcomp : (evalB2Hom (h x0) (h x1)).comp φ = LatticeHom.id F := by
          apply (hfree F h).unique
          · intro x
            rw [LatticeHom.comp_apply, hφ x]
            rcases htwo x with hx | hx
            · rw [hx]; simp only [f2, if_pos rfl]; rfl
            · rw [hx]; simp only [f2, if_neg hx10]; rfl
          · intro _; rfl
        have hinj : Function.Injective φ := fun a b hab => by
          have ha := congrArg (fun ξ : LatticeHom F F => ξ a) hcomp
          have hb := congrArg (fun ξ : LatticeHom F F => ξ b) hcomp
          change evalB2Hom (h x0) (h x1) (φ a) = a at ha
          change evalB2Hom (h x0) (h x1) (φ b) = b at hb
          rw [← ha, ← hb, hab]
        have hle4 : Fintype.card F ≤ Fintype.card (Bool × Bool) :=
          Fintype.card_le_of_injective φ hinj
        have hcardB2 : Fintype.card (Bool × Bool) = 4 := by decide
        omega
      · push Not at htwo
        rcases htwo with ⟨x2, hx20, hx21⟩
        -- |X| ≥ 3: surjection F → FDL3, contradicting 18 ≤ 8
        classical
        let f3 : X → FDL3 := fun x =>
          if x = x0 then gen3 0 else if x = x1 then gen3 1 else gen3 2
        rcases (hfree FDL3 f3).exists with ⟨φ, hφ⟩
        have hsurj : Function.Surjective φ := by
          intro u
          have h0 : φ (h x0) = gen3 0 := by simp [hφ, f3]
          have h1 : φ (h x1) = gen3 1 := by simp [hφ, f3, hx10]
          have h2 : φ (h x2) = gen3 2 := by simp [hφ, f3, hx20, hx21]
          let lift : Fin 3 → F := fun i =>
            match i with
            | ⟨0, _⟩ => h x0
            | ⟨1, _⟩ => h x1
            | ⟨2, _⟩ => h x2
          refine ⟨evalDNF lift u, ?_⟩
          have hmap : φ (evalDNF lift u) = evalDNF (fun i => φ (lift i)) u := by
            unfold evalDNF
            rw [map_finset_sup']
            refine Finset.sup'_congr (trueSet_nonempty u) rfl ?_
            intro v _
            dsimp only [Function.comp_apply]
            split_ifs with hv
            · unfold termOf; exact map_finset_inf' φ hv lift
            · rfl
          rw [hmap]
          have hfg : (fun i => φ (lift i)) = gen3 := by
            funext i
            fin_cases i
            · exact h0
            · exact h1
            · exact h2
          rw [hfg, evalDNF_self]
        have hle8 : Fintype.card FDL3 ≤ Fintype.card F :=
          Fintype.card_le_of_surjective φ hsurj
        omega
  · -- X is empty: map F → Empty, contradicting |F| = 8
    have hE : IsEmpty X := not_nonempty_iff.mp hne
    rcases (hfree Empty (fun x => hE.elim x)).exists with ⟨φ, _⟩
    have hneF : Nonempty F := Fintype.card_pos_iff.mp (by omega)
    exact (φ (Classical.arbitrary F)).elim

end P_mo_365434

theorem OMA.solution : type_of% @OMA.S_mo_365434.main := by
  intro L _ g hfree α hα ⟨X, h, hXfree⟩
  rcases (hfree P_mo_365434.FDL3 P_mo_365434.gen3).exists with ⟨toFDL, hto⟩
  rcases (P_mo_365434.FDL3_isFree L g).exists with ⟨fromFDL, hfrom⟩
  have hleft : fromFDL.comp toFDL = LatticeHom.id L :=
    (hfree L g).unique (fun i => by change fromFDL (toFDL (g i)) = g i; rw [hto, hfrom]) (fun _ => rfl)
  have hright : toFDL.comp fromFDL = LatticeHom.id P_mo_365434.FDL3 :=
    (P_mo_365434.FDL3_isFree P_mo_365434.FDL3 P_mo_365434.gen3).unique
      (fun i => by change toFDL (fromFDL (P_mo_365434.gen3 i)) = P_mo_365434.gen3 i; rw [hfrom, hto])
      (fun _ => rfl)
  have hL : ∀ y : L, fromFDL (toFDL y) = y := fun y =>
    congrArg (fun ξ : LatticeHom L L => ξ y) hleft
  have hR : ∀ y : P_mo_365434.FDL3, toFDL (fromFDL y) = y := fun y =>
    congrArg (fun ξ : LatticeHom P_mo_365434.FDL3 P_mo_365434.FDL3 => ξ y) hright
  have hcomm : ∀ x : L, toFDL (α x) = P_mo_365434.swapFDL (toFDL x) := by
    let αHom : LatticeHom L L :=
      { toFun := α
        map_sup' := fun a b => α.map_sup a b
        map_inf' := fun a b => α.map_inf a b }
    let sHom : LatticeHom P_mo_365434.FDL3 P_mo_365434.FDL3 :=
      { toFun := P_mo_365434.swapFDL
        map_sup' := fun a b => P_mo_365434.swapFDL.map_sup a b
        map_inf' := fun a b => P_mo_365434.swapFDL.map_inf a b }
    have heq : toFDL.comp αHom = sHom.comp toFDL :=
      (hfree P_mo_365434.FDL3 (fun i => P_mo_365434.gen3 (P_mo_365434.swap3 i))).unique
        (fun i => by
          change toFDL (α (g i)) = P_mo_365434.gen3 (P_mo_365434.swap3 i)
          rw [hα i, hto]
          rfl)
        (fun i => by
          change P_mo_365434.swapFDL (toFDL (g i)) = P_mo_365434.gen3 (P_mo_365434.swap3 i)
          rw [hto, P_mo_365434.swapFDL_gen3])
    intro x
    exact congrArg (fun ξ : LatticeHom L P_mo_365434.FDL3 => ξ x) heq
  let eF : ↥(fixedSublattice α) ≃ {u : P_mo_365434.FDL3 // P_mo_365434.swapFDL u = u} :=
    { toFun := fun x => ⟨toFDL x.1, by rw [← hcomm x.1, x.2]⟩
      invFun := fun u => ⟨fromFDL u.1, by
        have h1 : toFDL (α (fromFDL u.1)) = toFDL (fromFDL u.1) := by
          rw [hcomm, hR, u.2]
        have h2 := congrArg fromFDL h1
        rwa [hL, hL] at h2⟩
      left_inv := fun x => Subtype.ext (hL x.1)
      right_inv := fun u => Subtype.ext (hR u.1) }
  exact P_mo_365434.not_isFree_of_card_eight eF h hXfree
