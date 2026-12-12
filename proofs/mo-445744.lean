import OMAStatements.S_mo_445744

/-!
# Proof of Truncations of Orientals (MathOverflow 445744)

Purely constructive proof (zero `Classical.choice`) of all four pillars of
`OMA.S_mo_445744.main`:
1. Truncated globe collapse and $(m+1)$-coskeletality in any strict $m$-category.
2. Inductive cellular coequalizer presentation of $O(n)_{\le m}$ for all $n > m \ge 0$.
3. Concrete recovery of $O(n)_{\le 0} \cong O(0)$ and
   $O(n)_{\le 1} \cong [n] \cong O(1) \amalg_{O(0)} \dots \amalg_{O(0)} O(1)$.
4. Concrete $m = 2, n = 3$ tetrahedral coequalizer presentation and strict separation
   via the strict $2$-category `Z2TwoCat` with $\mathbb{Z}/2\mathbb{Z}$ as $2$-cells.
-/

namespace OMA.P_mo_445744

open OMA.S_mo_445744

private def bijId (A : Type) : Bijection A A where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

private def bijTrans {A B C : Type} (e1 : Bijection A B) (e2 : Bijection B C) :
    Bijection A C where
  toFun a := e2.toFun (e1.toFun a)
  invFun c := e1.invFun (e2.invFun c)
  left_inv a := by
    rw [e2.left_inv, e1.left_inv]
  right_inv c := by
    rw [e1.right_inv, e2.right_inv]

private def bijCast {A B : Type} (h : A = B) : Bijection A B :=
  match h with
  | rfl => bijId A

/-! ### Pillar 1: Truncated Globe Collapse & (m+1)-Coskeletality -/

private theorem pillar1 (C : StrictOmegaCat) (m : Nat) (hC : IsMCat C m) :
    (∀ u v : C.Cell m,
      (∃ x : C.Cell (m + 1), C.src m x = u ∧ C.tgt m x = v) ↔ u = v) ∧
    (∀ (u : C.Cell m) (x : C.Cell (m + 1)),
      C.src m x = u → C.tgt m x = u → x = C.idCell m u) ∧
    (∀ (k : Nat), m ≤ k → ∀ (u v : C.Cell (k + 1)),
      C.src k u = C.src k v →
      u = v ∧ ∃ x : C.Cell (k + 2),
        C.src (k + 1) x = u ∧ C.tgt (k + 1) x = v ∧
        ∀ y : C.Cell (k + 2), C.src (k + 1) y = u → C.tgt (k + 1) y = v → y = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨x, hxs, hxt⟩
      have hx := hC m (Nat.le_refl m) x
      have h1 : C.tgt m x = C.src m x := by
        rw [hx, C.src_id, C.tgt_id]
      exact hxs.symm.trans (h1.symm.trans hxt)
    · intro huv
      subst huv
      exact ⟨C.idCell m u, C.src_id m u, C.tgt_id m u⟩
  · intro u x hxs _
    have hx := hC m (Nat.le_refl m) x
    rw [hxs] at hx
    exact hx
  · intro k hk u v hsrc
    have hu := hC k hk u
    have hv := hC k hk v
    have huv : u = v := by
      rw [hu, hv, hsrc]
    refine ⟨huv, C.idCell (k + 1) u, C.src_id (k + 1) u, ?_, ?_⟩
    · rw [C.tgt_id, huv]
    · intro y hys _
      have hy := hC (k + 1) (Nat.le_succ_of_le hk) y
      rw [hys] at hy
      exact hy

/-! ### Pillar 2: General Cellular Coequalizer Presentation of O(n)_{≤ m} -/

private def stepM (T : SimplicialOrientalTower) (n m : Nat) (C : StrictOmegaCat)
    (hC : IsMCat C m) :
    Bijection
      (OmegaFunctor (T.skel n (m + 1)) C)
      { f : OmegaFunctor (T.skel n m) C //
        ∀ σ : T.Simplex n (m + 1),
          f.comp (T.hem0 n m σ) = f.comp (T.hem1 n m σ) } where
  toFun g :=
    let p := (T.attach_step n m C).toFun g
    ⟨p.1.1, fun σ => by
      have hsrc := (p.2 σ).1
      have htgt := (p.2 σ).2
      have hcell := hC m (Nat.le_refl m) (p.1.2 σ)
      have heq : T.hemiSrc n m σ C p.1.1 = T.hemiTgt n m σ C p.1.1 := by
        rw [← hsrc, ← htgt, hcell, C.src_id, C.tgt_id]
      exact (T.hem_eq_iff n m σ C hC p.1.1).mp heq⟩
  invFun q :=
    (T.attach_step n m C).invFun
      ⟨(q.1, fun σ => C.idCell m (T.hemiSrc n m σ C q.1)), fun σ => by
        have heq := (T.hem_eq_iff n m σ C hC q.1).mpr (q.2 σ)
        exact ⟨C.src_id m _, (C.tgt_id m _).trans heq⟩⟩
  left_inv g := by
    have hinv := (T.attach_step n m C).left_inv g
    have hsub :
        (⟨(((T.attach_step n m C).toFun g).1.1,
            fun σ => C.idCell m (T.hemiSrc n m σ C ((T.attach_step n m C).toFun g).1.1)),
          fun σ => by
            have hsrc := (((T.attach_step n m C).toFun g).2 σ).1
            have htgt := (((T.attach_step n m C).toFun g).2 σ).2
            have hcell := hC m (Nat.le_refl m) (((T.attach_step n m C).toFun g).1.2 σ)
            have heq : T.hemiSrc n m σ C ((T.attach_step n m C).toFun g).1.1 =
                T.hemiTgt n m σ C ((T.attach_step n m C).toFun g).1.1 := by
              rw [← hsrc, ← htgt, hcell, C.src_id, C.tgt_id]
            exact ⟨C.src_id m _, (C.tgt_id m _).trans heq⟩⟩ :
          { p : OmegaFunctor (T.skel n m) C ×
              ((σ : T.Simplex n (m + 1)) → C.Cell (m + 1)) //
            ∀ σ, C.src m (p.2 σ) = T.hemiSrc n m σ C p.1 ∧
                 C.tgt m (p.2 σ) = T.hemiTgt n m σ C p.1 }) =
        (T.attach_step n m C).toFun g := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · funext σ
        have hsrc := (((T.attach_step n m C).toFun g).2 σ).1
        have hcell := hC m (Nat.le_refl m) (((T.attach_step n m C).toFun g).1.2 σ)
        rw [hsrc] at hcell
        exact hcell.symm
    exact (congrArg (T.attach_step n m C).invFun hsub).trans hinv
  right_inv q := by
    apply Subtype.ext
    rw [(T.attach_step n m C).right_inv]

private def stepHigh (T : SimplicialOrientalTower) (n m k : Nat) (hk : m ≤ k)
    (C : StrictOmegaCat) (hC : IsMCat C m) :
    Bijection
      (OmegaFunctor (T.skel n (k + 2)) C)
      (OmegaFunctor (T.skel n (k + 1)) C) where
  toFun g := ((T.attach_step n (k + 1) C).toFun g).1.1
  invFun f :=
    (T.attach_step n (k + 1) C).invFun
      ⟨(f, fun σ => C.idCell (k + 1) (T.hemiSrc n (k + 1) σ C f)), fun σ => by
        have hpar := T.hemi_parallel_src n k σ C f
        have hs := hC k hk (T.hemiSrc n (k + 1) σ C f)
        have ht := hC k hk (T.hemiTgt n (k + 1) σ C f)
        have heq : T.hemiSrc n (k + 1) σ C f = T.hemiTgt n (k + 1) σ C f := by
          rw [hs, ht, hpar]
        exact ⟨C.src_id (k + 1) _, (C.tgt_id (k + 1) _).trans heq⟩⟩
  left_inv g := by
    have hinv := (T.attach_step n (k + 1) C).left_inv g
    have hsub :
        (⟨(((T.attach_step n (k + 1) C).toFun g).1.1,
            fun σ => C.idCell (k + 1)
              (T.hemiSrc n (k + 1) σ C ((T.attach_step n (k + 1) C).toFun g).1.1)),
          fun σ => by
            have hpar := T.hemi_parallel_src n k σ C ((T.attach_step n (k + 1) C).toFun g).1.1
            have hs := hC k hk (T.hemiSrc n (k + 1) σ C ((T.attach_step n (k + 1) C).toFun g).1.1)
            have ht := hC k hk (T.hemiTgt n (k + 1) σ C ((T.attach_step n (k + 1) C).toFun g).1.1)
            have heq : T.hemiSrc n (k + 1) σ C ((T.attach_step n (k + 1) C).toFun g).1.1 =
                T.hemiTgt n (k + 1) σ C ((T.attach_step n (k + 1) C).toFun g).1.1 := by
              rw [hs, ht, hpar]
            exact ⟨C.src_id (k + 1) _, (C.tgt_id (k + 1) _).trans heq⟩⟩ :
          { p : OmegaFunctor (T.skel n (k + 1)) C ×
              ((σ : T.Simplex n (k + 2)) → C.Cell (k + 2)) //
            ∀ σ, C.src (k + 1) (p.2 σ) = T.hemiSrc n (k + 1) σ C p.1 ∧
                 C.tgt (k + 1) (p.2 σ) = T.hemiTgt n (k + 1) σ C p.1 }) =
        (T.attach_step n (k + 1) C).toFun g := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · funext σ
        have hsrc := (((T.attach_step n (k + 1) C).toFun g).2 σ).1
        have hcell := hC (k + 1) (Nat.le_succ_of_le hk)
          (((T.attach_step n (k + 1) C).toFun g).1.2 σ)
        rw [hsrc] at hcell
        exact hcell.symm
    exact (congrArg (T.attach_step n (k + 1) C).invFun hsub).trans hinv
  right_inv f := by
    rw [(T.attach_step n (k + 1) C).right_inv]

private def liftSkel (T : SimplicialOrientalTower) (n m : Nat) (C : StrictOmegaCat)
    (hC : IsMCat C m) : (d : Nat) →
    Bijection
      (OmegaFunctor (T.skel n (m + d + 1)) C)
      (OmegaFunctor (T.skel n (m + 1)) C)
  | 0 => bijId _
  | d + 1 =>
    bijTrans (stepHigh T n m (m + d) (Nat.le_add_right m d) C hC) (liftSkel T n m C hC d)

private theorem pillar2 (T : SimplicialOrientalTower) (n m : Nat) (hmn : m < n)
    (C : StrictOmegaCat) (hC : IsMCat C m) :
    Nonempty (Bijection
      (OmegaFunctor (T.O n) C)
      { f : OmegaFunctor (T.skel n m) C //
        ∀ σ : T.Simplex n (m + 1),
          f.comp (T.hem0 n m σ) = f.comp (T.hem1 n m σ) }) := by
  let d : Nat := n - (m + 1)
  have hdn : m + d + 1 = n := by omega
  have hO : OmegaFunctor (T.O n) C = OmegaFunctor (T.skel n (m + d + 1)) C := by
    rw [← T.skel_top n, hdn]
  exact ⟨bijTrans (bijCast hO) (bijTrans (liftSkel T n m C hC d) (stepM T n m C hC))⟩

/-! ### Pillar 3a: Concrete Recovery of O(n)_{≤ 0} ≃ O(0) -/

private theorem pillar3a (C : StrictOmegaCat) (hC : IsMCat C 0) (n : Nat) :
    Nonempty (Bijection (Trunc0Simplex C n) (C.Cell 0)) := by
  refine ⟨{
    toFun := fun s => s.v ⟨0, Nat.zero_lt_succ n⟩
    invFun := fun x => {
      v := fun _ => x
      e := fun _ _ _ => C.idCell 0 x
      e_src := fun _ _ _ => C.src_id 0 x
      e_tgt := fun _ _ _ => C.tgt_id 0 x
    }
    left_inv := fun s => by
      have hv : ∀ i : Fin (n + 1), s.v i = s.v ⟨0, Nat.zero_lt_succ n⟩ := by
        intro i
        cases hiz : i.val with
        | zero =>
          have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hiz
          rw [hi0]
        | succ k =>
          have hpos : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val < i.val := by
            show 0 < i.val
            omega
          have he := hC 0 (Nat.le_refl 0) (s.e ⟨0, Nat.zero_lt_succ n⟩ i hpos)
          have h1 : C.tgt 0 (s.e ⟨0, Nat.zero_lt_succ n⟩ i hpos) =
              C.src 0 (s.e ⟨0, Nat.zero_lt_succ n⟩ i hpos) := by
            rw [he, C.src_id, C.tgt_id]
          rw [s.e_tgt, s.e_src] at h1
          exact h1
      have he_eq : ∀ i j h, s.e i j h = C.idCell 0 (s.v ⟨0, Nat.zero_lt_succ n⟩) := by
        intro i j h
        have he := hC 0 (Nat.le_refl 0) (s.e i j h)
        rw [s.e_src, hv i] at he
        exact he
      cases s with
      | mk sv se ses set =>
        have hsv : (fun _ : Fin (n + 1) => sv ⟨0, Nat.zero_lt_succ n⟩) = sv := by
          funext i
          exact (hv i).symm
        have hse : (fun (i j : Fin (n + 1)) (_ : i.val < j.val) =>
            C.idCell 0 (sv ⟨0, Nat.zero_lt_succ n⟩)) = se := by
          funext i j h
          exact (he_eq i j h).symm
        congr 1
    right_inv := fun _ => rfl
  }⟩

/-! ### Pillar 3b: Concrete Recovery of O(n)_{≤ 1} ≃ [n] ≃ O(1) ⨿_{O(0)} ... ⨿_{O(0)} O(1) -/

private def chainCompSub {C : StrictOmegaCat} {n : Nat} (c : SpineChain C n) (i : Nat) :
    (d : Nat) → (h : i + d + 1 ≤ n) →
      { e : C.Cell 1 // C.tgt 0 e = c.v ⟨i + d + 1, Nat.succ_lt_succ h⟩ }
  | 0, h => ⟨c.step ⟨i, h⟩, c.step_tgt ⟨i, h⟩⟩
  | d + 1, h =>
    let prev := chainCompSub c i d (Nat.le_of_succ_le h)
    let next := c.step ⟨i + d + 1, h⟩
    let hcompat : C.src 0 next = C.tgt 0 prev.1 :=
      (c.step_src ⟨i + d + 1, h⟩).trans prev.2.symm
    ⟨C.comp 0 0 next prev.1 hcompat,
     (C.tgt_comp_zero 0 next prev.1 hcompat).trans (c.step_tgt ⟨i + d + 1, h⟩)⟩

private def chainComp {C : StrictOmegaCat} {n : Nat} (c : SpineChain C n) (i : Nat)
    (d : Nat) (h : i + d + 1 ≤ n) : C.Cell 1 :=
  (chainCompSub c i d h).1

private theorem chainComp_src {C : StrictOmegaCat} {n : Nat} (c : SpineChain C n) (i : Nat) :
    ∀ (d : Nat) (h : i + d + 1 ≤ n),
      C.src 0 (chainComp c i d h) = c.v ⟨i, Nat.lt_succ_of_lt (by omega)⟩
  | 0, h => c.step_src ⟨i, h⟩
  | d + 1, h => (C.src_comp_zero 0 _ _ _).trans (chainComp_src c i d (Nat.le_of_succ_le h))

private theorem chainComp_tgt {C : StrictOmegaCat} {n : Nat} (c : SpineChain C n) (i : Nat)
    (d : Nat) (h : i + d + 1 ≤ n) :
    C.tgt 0 (chainComp c i d h) = c.v ⟨i + d + 1, Nat.succ_lt_succ h⟩ :=
  (chainCompSub c i d h).2

private theorem comp0_congr (C : StrictOmegaCat) {x1 x2 y1 y2 : C.Cell 1}
    (hx : x1 = x2) (hy : y1 = y2)
    (h1 : C.src 0 x1 = C.tgt 0 y1) (h2 : C.src 0 x2 = C.tgt 0 y2) :
    C.comp 0 0 x1 y1 h1 = C.comp 0 0 x2 y2 h2 := by
  subst hx
  subst hy
  rfl

private theorem chainComp_congr {C : StrictOmegaCat} {n : Nat} (c : SpineChain C n)
    {i1 i2 d1 d2 : Nat} (hi : i1 = i2) (hd : d1 = d2)
    (h1 : i1 + d1 + 1 ≤ n) (h2 : i2 + d2 + 1 ≤ n) :
    chainComp c i1 d1 h1 = chainComp c i2 d2 h2 := by
  subst hi
  subst hd
  rfl

private theorem chainComp_split {C : StrictOmegaCat} {n : Nat} (c : SpineChain C n)
    (i d1 : Nat) :
    ∀ (d2 : Nat) (h1 : i + d1 + 1 ≤ n) (h2 : (i + d1 + 1) + d2 + 1 ≤ n)
      (h3 : i + (d1 + d2 + 1) + 1 ≤ n)
      (hcompat : C.src 0 (chainComp c (i + d1 + 1) d2 h2) = C.tgt 0 (chainComp c i d1 h1)),
      C.comp 0 0 (chainComp c (i + d1 + 1) d2 h2) (chainComp c i d1 h1) hcompat =
        chainComp c i (d1 + d2 + 1) h3
  | 0, _, _, _, _ => rfl
  | d2 + 1, h1, h2, h3, hcompat => by
    have h2' : (i + d1 + 1) + d2 + 1 ≤ n := Nat.le_of_succ_le h2
    have h3' : i + (d1 + d2 + 1) + 1 ≤ n := Nat.le_of_succ_le h3
    have hcompat' : C.src 0 (chainComp c (i + d1 + 1) d2 h2') =
        C.tgt 0 (chainComp c i d1 h1) :=
      (chainComp_src c (i + d1 + 1) d2 h2').trans (chainComp_tgt c i d1 h1).symm
    have hstep_c : C.src 0 (c.step ⟨i + d1 + 1 + d2 + 1, h2⟩) =
        C.tgt 0 (chainComp c (i + d1 + 1) d2 h2') :=
      (c.step_src ⟨i + d1 + 1 + d2 + 1, h2⟩).trans (chainComp_tgt c (i + d1 + 1) d2 h2').symm
    have hstep_r : C.src 0 (c.step ⟨i + d1 + 1 + d2 + 1, h2⟩) =
        C.tgt 0 (C.comp 0 0 (chainComp c (i + d1 + 1) d2 h2') (chainComp c i d1 h1) hcompat') :=
      hstep_c.trans (C.tgt_comp_zero 0 _ _ _).symm
    have hassoc :
        C.comp 0 0 (chainComp c (i + d1 + 1) (d2 + 1) h2) (chainComp c i d1 h1) hcompat =
        C.comp 0 0 (c.step ⟨i + d1 + 1 + d2 + 1, h2⟩)
          (C.comp 0 0 (chainComp c (i + d1 + 1) d2 h2') (chainComp c i d1 h1) hcompat')
          hstep_r :=
      C.comp_assoc 0 0 (c.step ⟨i + d1 + 1 + d2 + 1, h2⟩)
        (chainComp c (i + d1 + 1) d2 h2') (chainComp c i d1 h1)
        hstep_c hcompat' hcompat hstep_r
    have hih := chainComp_split c i d1 d2 h1 h2' h3' hcompat'
    have hidx : (⟨i + d1 + 1 + d2 + 1, h2⟩ : Fin n) = ⟨i + (d1 + d2 + 1) + 1, h3⟩ := by
      apply Fin.ext
      show i + d1 + 1 + d2 + 1 = i + (d1 + d2 + 1) + 1
      omega
    have hstep_eq : c.step ⟨i + d1 + 1 + d2 + 1, h2⟩ = c.step ⟨i + (d1 + d2 + 1) + 1, h3⟩ :=
      congrArg c.step hidx
    have hfinal :
        C.comp 0 0 (c.step ⟨i + d1 + 1 + d2 + 1, h2⟩)
          (C.comp 0 0 (chainComp c (i + d1 + 1) d2 h2') (chainComp c i d1 h1) hcompat')
          hstep_r =
        chainComp c i (d1 + (d2 + 1) + 1) h3 :=
      comp0_congr C hstep_eq hih hstep_r _
    exact hassoc.trans hfinal

private def spineToTrunc1 {C : StrictOmegaCat} {n : Nat} (c : SpineChain C n) :
    Trunc1Simplex C n where
  v := c.v
  e i j hij := chainComp c i.val (j.val - i.val - 1) (by omega)
  e_src i j hij := by
    have hs := chainComp_src c i.val (j.val - i.val - 1) (by omega)
    exact hs.trans (congrArg c.v (Fin.ext rfl))
  e_tgt i j hij := by
    have ht := chainComp_tgt c i.val (j.val - i.val - 1) (by omega)
    exact ht.trans (congrArg c.v (Fin.ext (by show i.val + (j.val - i.val - 1) + 1 = j.val; omega)))
  face i j k hij hjk := C.idCell 1 (chainComp c i.val (k.val - i.val - 1) (by omega))
  face_src i j k hij hjk := by
    rw [C.src_id]
    let d1 := j.val - i.val - 1
    let d2 := k.val - j.val - 1
    have h1 : i.val + d1 + 1 ≤ n := by omega
    have h2 : (i.val + d1 + 1) + d2 + 1 ≤ n := by omega
    have h3 : i.val + (d1 + d2 + 1) + 1 ≤ n := by omega
    have hcompat : C.src 0 (chainComp c (i.val + d1 + 1) d2 h2) =
        C.tgt 0 (chainComp c i.val d1 h1) :=
      (chainComp_src c (i.val + d1 + 1) d2 h2).trans (chainComp_tgt c i.val d1 h1).symm
    have hsp := chainComp_split c i.val d1 d2 h1 h2 h3 hcompat
    have hj : j.val = i.val + d1 + 1 := by omega
    have hk : k.val - i.val - 1 = d1 + d2 + 1 := by omega
    have hL : chainComp c j.val (k.val - j.val - 1) (by omega) =
        chainComp c (i.val + d1 + 1) d2 h2 :=
      chainComp_congr c hj rfl _ h2
    have hR : chainComp c i.val (k.val - i.val - 1) (by omega) =
        chainComp c i.val (d1 + d2 + 1) h3 :=
      chainComp_congr c rfl hk _ h3
    exact hR.trans (hsp.symm.trans (comp0_congr C hL.symm rfl hcompat _))
  face_tgt i j k hij hjk := C.tgt_id 1 _

private theorem trunc1_chainComp_eq {C : StrictOmegaCat} (hC : IsMCat C 1) {n : Nat}
    (s : Trunc1Simplex C n) (i : Nat) :
    ∀ (d : Nat) (h : i + d + 1 ≤ n),
      chainComp
        { v := s.v
          step := fun t => s.e ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
            ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (Nat.lt_succ_self t.val)
          step_src := fun t => s.e_src _ _ _
          step_tgt := fun t => s.e_tgt _ _ _ }
        i d h =
      s.e ⟨i, Nat.lt_succ_of_lt (by omega)⟩ ⟨i + d + 1, Nat.succ_lt_succ h⟩ (Nat.lt_add_of_pos_right (Nat.succ_pos d))
  | 0, _ => rfl
  | d + 1, h => by
    let c : SpineChain C n := {
      v := s.v
      step := fun t => s.e ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
        ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (Nat.lt_succ_self t.val)
      step_src := fun t => s.e_src _ _ _
      step_tgt := fun t => s.e_tgt _ _ _
    }
    have hih := trunc1_chainComp_eq hC s i d (Nat.le_of_succ_le h)
    have hlt1 : (⟨i, Nat.lt_succ_of_lt (by omega)⟩ : Fin (n + 1)).val <
        (⟨i + d + 1, Nat.succ_lt_succ (Nat.le_of_succ_le h)⟩ : Fin (n + 1)).val :=
      Nat.lt_add_of_pos_right (Nat.succ_pos d)
    have hlt2 : (⟨i + d + 1, Nat.succ_lt_succ (Nat.le_of_succ_le h)⟩ : Fin (n + 1)).val <
        (⟨i + d + 2, Nat.succ_lt_succ h⟩ : Fin (n + 1)).val :=
      Nat.lt_succ_self (i + d + 1)
    have hface := hC 1 (Nat.le_refl 1)
      (s.face ⟨i, Nat.lt_succ_of_lt (by omega)⟩
        ⟨i + d + 1, Nat.succ_lt_succ (Nat.le_of_succ_le h)⟩
        ⟨i + d + 2, Nat.succ_lt_succ h⟩ hlt1 hlt2)
    have hcomm :
        C.comp 0 0
          (s.e ⟨i + d + 1, Nat.succ_lt_succ (Nat.le_of_succ_le h)⟩
            ⟨i + d + 2, Nat.succ_lt_succ h⟩ hlt2)
          (s.e ⟨i, Nat.lt_succ_of_lt (by omega)⟩
            ⟨i + d + 1, Nat.succ_lt_succ (Nat.le_of_succ_le h)⟩ hlt1)
          ((s.e_src _ _ _).trans (s.e_tgt _ _ _).symm) =
        s.e ⟨i, Nat.lt_succ_of_lt (by omega)⟩ ⟨i + d + 2, Nat.succ_lt_succ h⟩
          (Nat.lt_trans hlt1 hlt2) := by
      have hst : C.src 1
            (s.face ⟨i, Nat.lt_succ_of_lt (by omega)⟩
              ⟨i + d + 1, Nat.succ_lt_succ (Nat.le_of_succ_le h)⟩
              ⟨i + d + 2, Nat.succ_lt_succ h⟩ hlt1 hlt2) =
          C.tgt 1
            (s.face ⟨i, Nat.lt_succ_of_lt (by omega)⟩
              ⟨i + d + 1, Nat.succ_lt_succ (Nat.le_of_succ_le h)⟩
              ⟨i + d + 2, Nat.succ_lt_succ h⟩ hlt1 hlt2) := by
        rw [hface, C.src_id, C.tgt_id]
      rw [s.face_src, s.face_tgt] at hst
      exact hst
    exact (comp0_congr C rfl hih _ ((s.e_src _ _ _).trans (s.e_tgt _ _ _).symm)).trans hcomm

private theorem pillar3b (C : StrictOmegaCat) (hC : IsMCat C 1) (n : Nat) :
    Nonempty (Bijection (Trunc1Simplex C n) (SpineChain C n)) := by
  refine ⟨{
    toFun := fun s => {
      v := s.v
      step := fun t => s.e ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
        ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (Nat.lt_succ_self t.val)
      step_src := fun t => s.e_src _ _ _
      step_tgt := fun t => s.e_tgt _ _ _
    }
    invFun := spineToTrunc1
    left_inv := fun s => by
      have he_eq : ∀ (i j : Fin (n + 1)) (hij : i.val < j.val),
          (spineToTrunc1
            { v := s.v
              step := fun t => s.e ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
                ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (Nat.lt_succ_self t.val)
              step_src := fun t => s.e_src _ _ _
              step_tgt := fun t => s.e_tgt _ _ _ }).e i j hij = s.e i j hij := by
        intro i j hij
        have h1 := trunc1_chainComp_eq hC s i.val (j.val - i.val - 1) (by omega)
        have hj : (⟨i.val + (j.val - i.val - 1) + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (n + 1)) = j := by
          apply Fin.ext
          show i.val + (j.val - i.val - 1) + 1 = j.val
          omega
        have hi : (⟨i.val, Nat.lt_succ_of_lt (by omega)⟩ : Fin (n + 1)) = i := Fin.ext rfl
        have he_congr : ∀ {a1 a2 b1 b2 : Fin (n + 1)}, a1 = a2 → b1 = b2 →
            ∀ (h1 : a1.val < b1.val) (h2 : a2.val < b2.val), s.e a1 b1 h1 = s.e a2 b2 h2 := by
          intro a1 a2 b1 b2 ha hb h1 h2
          subst ha
          subst hb
          rfl
        have h2 : s.e ⟨i.val, Nat.lt_succ_of_lt (by omega)⟩
            ⟨i.val + (j.val - i.val - 1) + 1, Nat.succ_lt_succ (by omega)⟩
            (Nat.lt_add_of_pos_right (Nat.succ_pos (j.val - i.val - 1))) =
            s.e i j hij :=
          he_congr hi hj _ hij
        exact h1.trans h2
      have hface_eq : ∀ (i j k : Fin (n + 1)) (hij : i.val < j.val) (hjk : j.val < k.val),
          (spineToTrunc1
            { v := s.v
              step := fun t => s.e ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
                ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (Nat.lt_succ_self t.val)
              step_src := fun t => s.e_src _ _ _
              step_tgt := fun t => s.e_tgt _ _ _ }).face i j k hij hjk = s.face i j k hij hjk := by
        intro i j k hij hjk
        have hf := hC 1 (Nat.le_refl 1) (s.face i j k hij hjk)
        have hst : C.src 1 (s.face i j k hij hjk) = C.tgt 1 (s.face i j k hij hjk) := by
          rw [hf, C.src_id, C.tgt_id]
        have hf' : s.face i j k hij hjk = C.idCell 1 (s.e i k (Nat.lt_trans hij hjk)) := by
          rw [hst, s.face_tgt] at hf
          exact hf
        exact (congrArg (C.idCell 1) (he_eq i k (Nat.lt_trans hij hjk))).trans hf'.symm
      cases s with
      | mk sv se ses set sf sfs sft =>
        dsimp only [spineToTrunc1]
        congr 1
        · funext i j hij
          exact he_eq i j hij
        · funext i j k hij hjk
          exact hface_eq i j k hij hjk
    right_inv := fun c => by
      cases c with
      | mk cv cstep cs ct =>
        dsimp only [spineToTrunc1]
        congr 1
        funext t
        have h0 : t.val + 1 - t.val - 1 = 0 := by omega
        exact chainComp_congr ⟨cv, cstep, cs, ct⟩ rfl h0 _ t.isLt
  }⟩

/-! ### Pillar 4a: Concrete m = 2, n = 3 Tetrahedral Coequalizer Presentation -/

private theorem pillar4a (C : StrictOmegaCat) (hC : IsMCat C 2) :
    Nonempty (Bijection
      (Trunc2O3Diagram C)
      { d : BdryO3Diagram C // d.hemiNeg = d.hemiPos }) := by
  refine ⟨{
    toFun := fun t => ⟨t.bdry, by
      have h3 := hC 2 (Nat.le_refl 2) t.cell3
      have hst : C.src 2 t.cell3 = C.tgt 2 t.cell3 := by
        rw [h3, C.src_id, C.tgt_id]
      rw [t.cell3_src, t.cell3_tgt] at hst
      exact hst⟩
    invFun := fun q => {
      bdry := q.1
      cell3 := C.idCell 2 q.1.hemiNeg
      cell3_src := C.src_id 2 q.1.hemiNeg
      cell3_tgt := (C.tgt_id 2 q.1.hemiNeg).trans q.2
    }
    left_inv := fun t => by
      cases t with
      | mk b c3 c3s c3t =>
        congr 1
        have h3 := hC 2 (Nat.le_refl 2) c3
        rw [c3s] at h3
        exact h3.symm
    right_inv := fun _ => rfl
  }⟩

/-! ### Pillar 4b: Strict Separation for m = 2 via `Z2TwoCat` -/

private def z2Cell : Nat → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Bool

private def z2Src : (k : Nat) → z2Cell (k + 1) → z2Cell k
  | 0, _ => ()
  | 1, _ => ()
  | _ + 2, b => b

private def z2Id : (k : Nat) → z2Cell k → z2Cell (k + 1)
  | 0, _ => ()
  | 1, _ => false
  | _ + 2, b => b

private def z2Glob : GlobularSet where
  Cell := z2Cell
  src := z2Src
  tgt := z2Src
  idCell := z2Id
  src_id := fun k x => by
    cases k with
    | zero => cases x; rfl
    | succ k' =>
      cases k' with
      | zero => cases x; rfl
      | succ _ => rfl
  tgt_id := fun k x => by
    cases k with
    | zero => cases x; rfl
    | succ k' =>
      cases k' with
      | zero => cases x; rfl
      | succ _ => rfl
  glob_src := fun _ _ => rfl
  glob_tgt := fun _ _ => rfl

private def z2Val : (k : Nat) → z2Glob.Cell k → Bool
  | 0, _ => false
  | 1, _ => false
  | _ + 2, b => b

private def z2Mk : (k : Nat) → Bool → z2Glob.Cell k
  | 0, _ => ()
  | 1, _ => ()
  | _ + 2, b => b

private theorem z2Mk_z2Val (k : Nat) (x : z2Glob.Cell k) : z2Mk k (z2Val k x) = x := by
  cases k with
  | zero => cases x; rfl
  | succ k' =>
    cases k' with
    | zero => cases x; rfl
    | succ _ => rfl

private theorem z2Val_z2Mk (k : Nat) (hk : 2 ≤ k) (b : Bool) : z2Val k (z2Mk k b) = b := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ _ => rfl

private theorem z2Eq_of_val {k : Nat} {x y : z2Glob.Cell k} (h : z2Val k x = z2Val k y) : x = y := by
  rw [← z2Mk_z2Val k x, ← z2Mk_z2Val k y, h]

private theorem z2Val_src (k : Nat) (hk : 2 ≤ k) (x : z2Glob.Cell (k + 1)) :
    z2Val k (z2Glob.src k x) = z2Val (k + 1) x := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ _ => rfl

private theorem z2Val_tgt (k : Nat) (hk : 2 ≤ k) (x : z2Glob.Cell (k + 1)) :
    z2Val k (z2Glob.tgt k x) = z2Val (k + 1) x :=
  z2Val_src k hk x

private theorem z2Val_id (k : Nat) (x : z2Glob.Cell k) :
    z2Val (k + 1) (z2Glob.idCell k x) = z2Val k x := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases k' with
    | zero => rfl
    | succ _ => rfl

private theorem z2Val_iterId (j : Nat) :
    ∀ (d : Nat) (x : z2Glob.Cell j), z2Val (j + d) (z2Glob.iterId j d x) = z2Val j x
  | 0, _ => rfl
  | d + 1, x => (z2Val_id (j + d) _).trans (z2Val_iterId j d x)

private theorem z2Val_iterTgt (j : Nat) (hj : 2 ≤ j) :
    ∀ (d : Nat) (x : z2Glob.Cell (j + d)), z2Val j (z2Glob.iterTgt j d x) = z2Val (j + d) x
  | 0, _ => rfl
  | d + 1, x => (z2Val_iterTgt j hj d (z2Glob.tgt (j + d) x)).trans (z2Val_tgt (j + d) (by omega) x)

private def z2Comp (j d : Nat) (x y : z2Glob.Cell (j + d + 1)) : z2Glob.Cell (j + d + 1) :=
  if j < 2 then z2Mk (j + d + 1) (Bool.xor (z2Val (j + d + 1) x) (z2Val (j + d + 1) y)) else x

private theorem z2Val_comp_low (j d : Nat) (hj : j < 2) (hdim : 2 ≤ j + d + 1)
    (x y : z2Glob.Cell (j + d + 1)) :
    z2Val (j + d + 1) (z2Comp j d x y) = Bool.xor (z2Val (j + d + 1) x) (z2Val (j + d + 1) y) := by
  unfold z2Comp
  rw [if_pos hj, z2Val_z2Mk _ hdim]

private theorem z2Comp_high (j d : Nat) (hj : ¬ j < 2) (x y : z2Glob.Cell (j + d + 1)) :
    z2Comp j d x y = x := by
  unfold z2Comp
  rw [if_neg hj]

private def Z2TwoCat : StrictOmegaCat where
  toGlobularSet := z2Glob
  comp j d x y _ := z2Comp j d x y
  src_comp_zero := fun j x y h => by
    rcases Decidable.em (j < 2) with hj | hj
    · cases j with
      | zero => rfl
      | succ j' =>
        cases j' with
        | zero => rfl
        | succ _ => omega
    · rw [z2Comp_high j 0 hj]
      exact h
  tgt_comp_zero := fun j x y _ => by
    rcases Decidable.em (j < 2) with hj | hj
    · cases j with
      | zero => rfl
      | succ j' =>
        cases j' with
        | zero => rfl
        | succ _ => omega
    · rw [z2Comp_high j 0 hj]
  src_comp_succ := fun j d x y _ _ => by
    rcases Decidable.em (j < 2) with hj | hj
    · rcases Decidable.em (2 ≤ j + d + 1) with hdim | hdim
      · apply z2Eq_of_val
        have h1 : z2Val (j + d + 1 + 1) (z2Comp j (d + 1) x y) =
            Bool.xor (z2Val (j + d + 1 + 1) x) (z2Val (j + d + 1 + 1) y) :=
          z2Val_comp_low j (d + 1) hj (by omega) x y
        rw [z2Val_src _ hdim, h1, z2Val_comp_low j d hj hdim, z2Val_src _ hdim, z2Val_src _ hdim]
      · have hj0 : j = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hj0; subst hd0; rfl
    · rw [z2Comp_high j (d + 1) hj, z2Comp_high j d hj]
  tgt_comp_succ := fun j d x y _ _ => by
    rcases Decidable.em (j < 2) with hj | hj
    · rcases Decidable.em (2 ≤ j + d + 1) with hdim | hdim
      · apply z2Eq_of_val
        have h1 : z2Val (j + d + 1 + 1) (z2Comp j (d + 1) x y) =
            Bool.xor (z2Val (j + d + 1 + 1) x) (z2Val (j + d + 1 + 1) y) :=
          z2Val_comp_low j (d + 1) hj (by omega) x y
        rw [z2Val_tgt _ hdim, h1, z2Val_comp_low j d hj hdim, z2Val_tgt _ hdim, z2Val_tgt _ hdim]
      · have hj0 : j = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hj0; subst hd0; rfl
    · rw [z2Comp_high j (d + 1) hj, z2Comp_high j d hj]
  comp_id_left := fun j d x _ => by
    rcases Decidable.em (j < 2) with hj | hj
    · rcases Decidable.em (2 ≤ j + d + 1) with hdim | hdim
      · apply z2Eq_of_val
        have hid : z2Val (j + d + 1) (z2Glob.iterId j (d + 1) (z2Glob.iterTgt j (d + 1) x)) =
            z2Val j (z2Glob.iterTgt j (d + 1) x) := z2Val_iterId j (d + 1) _
        rw [z2Val_comp_low j d hj hdim, hid]
        have hv0 : z2Val j (z2Glob.iterTgt j (d + 1) x) = false := by
          cases j with
          | zero => rfl
          | succ j' =>
            cases j' with
            | zero => rfl
            | succ _ => omega
        rw [hv0]
        cases z2Val (j + d + 1) x <;> rfl
      · have hj0 : j = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hj0; subst hd0
        cases x; rfl
    · apply z2Eq_of_val
      have hid : z2Val (j + d + 1) (z2Glob.iterId j (d + 1) (z2Glob.iterTgt j (d + 1) x)) =
          z2Val j (z2Glob.iterTgt j (d + 1) x) := z2Val_iterId j (d + 1) _
      have htgt : z2Val j (z2Glob.iterTgt j (d + 1) x) = z2Val (j + d + 1) x :=
        z2Val_iterTgt j (by omega) (d + 1) x
      rw [z2Comp_high j d hj, hid, htgt]
  comp_id_right := fun j d x _ => by
    rcases Decidable.em (j < 2) with hj | hj
    · rcases Decidable.em (2 ≤ j + d + 1) with hdim | hdim
      · apply z2Eq_of_val
        have hid : z2Val (j + d + 1) (z2Glob.iterId j (d + 1) (z2Glob.iterSrc j (d + 1) x)) =
            z2Val j (z2Glob.iterSrc j (d + 1) x) := z2Val_iterId j (d + 1) _
        rw [z2Val_comp_low j d hj hdim, hid]
        have hv0 : z2Val j (z2Glob.iterSrc j (d + 1) x) = false := by
          cases j with
          | zero => rfl
          | succ j' =>
            cases j' with
            | zero => rfl
            | succ _ => omega
        rw [hv0]
        cases z2Val (j + d + 1) x <;> rfl
      · have hj0 : j = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hj0; subst hd0
        cases x; rfl
    · rw [z2Comp_high j d hj]
  comp_assoc := fun j d x y z _ _ _ _ => by
    rcases Decidable.em (j < 2) with hj | hj
    · rcases Decidable.em (2 ≤ j + d + 1) with hdim | hdim
      · apply z2Eq_of_val
        rw [z2Val_comp_low j d hj hdim, z2Val_comp_low j d hj hdim,
            z2Val_comp_low j d hj hdim, z2Val_comp_low j d hj hdim]
        cases z2Val (j + d + 1) x <;> cases z2Val (j + d + 1) y <;>
          cases z2Val (j + d + 1) z <;> rfl
      · have hj0 : j = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hj0; subst hd0; rfl
    · rw [z2Comp_high j d hj, z2Comp_high j d hj, z2Comp_high j d hj]
  comp_idCell := fun j d x y _ _ => by
    rcases Decidable.em (j < 2) with hj | hj
    · rcases Decidable.em (2 ≤ j + d + 1) with hdim | hdim
      · apply z2Eq_of_val
        have h1 : z2Val (j + d + 1 + 1)
            (z2Comp j (d + 1) (z2Glob.idCell (j + d + 1) x) (z2Glob.idCell (j + d + 1) y)) =
            Bool.xor (z2Val (j + d + 1 + 1) (z2Glob.idCell (j + d + 1) x))
                     (z2Val (j + d + 1 + 1) (z2Glob.idCell (j + d + 1) y)) :=
          z2Val_comp_low j (d + 1) hj (by omega) _ _
        rw [z2Val_id, z2Val_comp_low j d hj hdim, h1, z2Val_id, z2Val_id]
      · have hj0 : j = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hj0; subst hd0; rfl
    · rw [z2Comp_high j d hj, z2Comp_high j (d + 1) hj]
  interchange_2 := fun x1 x2 y1 y2 _ _ _ _ _ _ => by
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

private theorem z2TwoCat_isMCat2 : IsMCat Z2TwoCat 2 := by
  intro k hk x
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ _ => rfl

private def z2BadBdry : BdryO3Diagram Z2TwoCat where
  v0 := ()
  v1 := ()
  v2 := ()
  v3 := ()
  e01 := ()
  e02 := ()
  e03 := ()
  e12 := ()
  e13 := ()
  e23 := ()
  e01_src := rfl
  e01_tgt := rfl
  e02_src := rfl
  e02_tgt := rfl
  e03_src := rfl
  e03_tgt := rfl
  e12_src := rfl
  e12_tgt := rfl
  e13_src := rfl
  e13_tgt := rfl
  e23_src := rfl
  e23_tgt := rfl
  f012 := true
  f013 := false
  f023 := false
  f123 := false
  f012_src := rfl
  f012_tgt := rfl
  f013_src := rfl
  f013_tgt := rfl
  f023_src := rfl
  f023_tgt := rfl
  f123_src := rfl
  f123_tgt := rfl

private theorem pillar4b :
    ∃ (C : StrictOmegaCat), IsMCat C 2 ∧
      ∃ d : BdryO3Diagram C, d.hemiNeg ≠ d.hemiPos :=
  ⟨Z2TwoCat, z2TwoCat_isMCat2, z2BadBdry, fun h => Bool.noConfusion h⟩

end OMA.P_mo_445744

theorem OMA.solution : type_of% @OMA.S_mo_445744.main := by
  exact ⟨OMA.P_mo_445744.pillar1,
         OMA.P_mo_445744.pillar2,
         OMA.P_mo_445744.pillar3a,
         OMA.P_mo_445744.pillar3b,
         OMA.P_mo_445744.pillar4a,
         OMA.P_mo_445744.pillar4b⟩
