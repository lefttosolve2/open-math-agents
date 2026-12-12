import OMAStatements.S_mo_173313
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-
Crux:
∀ (R : GradedPointedRing) (n k l m : Nat)
  (dec : ∀ {d : Nat} (x : R.Level d), Decidable (x = R.pt d))
  (w : WedgeElem n (R.Level k) (R.pt k)) (y : R.Level l) (z : R.Level m),
    castWedge (R := R) (Nat.add_assoc k l m) (wedgeRight dec (wedgeRight dec w y) z) =
      wedgeRight dec w (R.mul y z).

Right extension preserves the basepoint. On a summand it multiplies the
coefficient on the right, preserving the index unless the product is the
basepoint. The cast transports the wedge element along degree associativity.
-/

open OMA.S_mo_173313
open scoped BigOperators

private abbrev WedgeAt (R : GradedPointedRing) (n k : Nat) :=
  WedgeElem n (R.Level k) (R.pt k)

private abbrev PointDec (R : GradedPointedRing) :=
  ∀ {k : Nat} (x : R.Level k), Decidable (x = R.pt k)

private def castWedge {R : GradedPointedRing} {n a b : Nat} (h : a = b)
    (w : WedgeAt R n a) : WedgeAt R n b :=
  cast (congrArg (WedgeAt R n) h) w

private theorem castPoint (R : GradedPointedRing) {a b : Nat} (h : a = b) :
    cast (congrArg R.Level h) (R.pt a) = R.pt b := by
  cases h
  rfl

private theorem castWedge_base (R : GradedPointedRing) (n : Nat)
    {a b : Nat} (h : a = b) :
    castWedge (R := R) (n := n) h WedgeElem.base = WedgeElem.base := by
  cases h
  rfl

private theorem castWedge_cancel {R : GradedPointedRing} {n a b : Nat}
    (h : a = b) (g : b = a) (w : WedgeAt R n a) :
    castWedge (R := R) g (castWedge (R := R) h w) = w := by
  cases h
  rfl

private def wedgeEntry {R : GradedPointedRing} {n k : Nat}
    (dec : PointDec R) (i : Fin n) (x : R.Level k) : WedgeAt R n k :=
  match dec x with
  | isTrue _ => WedgeElem.base
  | isFalse hx => WedgeElem.summand i x hx

private theorem wedgeEntry_eq_base {R : GradedPointedRing} {n k : Nat}
    (dec : PointDec R) (i : Fin n) {x : R.Level k} (hx : x = R.pt k) :
    wedgeEntry dec i x = WedgeElem.base := by
  unfold wedgeEntry
  split
  · rfl
  · contradiction

private theorem wedgeEntry_eq_summand {R : GradedPointedRing} {n k : Nat}
    (dec : PointDec R) (i : Fin n) {x : R.Level k} (hx : x ≠ R.pt k) :
    wedgeEntry dec i x = WedgeElem.summand i x hx := by
  unfold wedgeEntry
  split
  · contradiction
  · rfl

private theorem castWedge_entry {R : GradedPointedRing} {n a b : Nat}
    (dec : PointDec R) (h : a = b) (i : Fin n) (x : R.Level a) :
    castWedge (R := R) h (wedgeEntry dec i x) =
      wedgeEntry dec i (cast (congrArg R.Level h) x) := by
  cases h
  rfl

private def wedgeRight {R : GradedPointedRing} {n k l : Nat}
    (dec : PointDec R) (w : WedgeAt R n k) (y : R.Level l) :
    WedgeAt R n (k + l) :=
  match w with
  | WedgeElem.base => WedgeElem.base
  | WedgeElem.summand i x _ => wedgeEntry dec i (R.mul x y)

private theorem wedgeRight_entry {R : GradedPointedRing} {n k l : Nat}
    (dec : PointDec R) (i : Fin n) (x : R.Level k) (y : R.Level l) :
    wedgeRight dec (wedgeEntry dec i x) y = wedgeEntry dec i (R.mul x y) := by
  by_cases hx : x = R.pt k
  · rw [wedgeEntry_eq_base dec i hx]
    change WedgeElem.base = wedgeEntry dec i (R.mul x y)
    rw [hx, R.mul_pt_left, wedgeEntry_eq_base dec i rfl]
  · rw [wedgeEntry_eq_summand dec i hx]
    rfl

private theorem castWedge_right {R : GradedPointedRing} {n k l b : Nat}
    (dec : PointDec R) (h : k + l = b) (w : WedgeAt R n k) (y : R.Level l) :
    castWedge (R := R) h (wedgeRight dec w y) =
      match w with
      | WedgeElem.base => WedgeElem.base
      | WedgeElem.summand i x _ =>
          match dec (cast (congrArg R.Level h) (R.mul x y)) with
          | isTrue _ => WedgeElem.base
          | isFalse hne => WedgeElem.summand i (cast (congrArg R.Level h) (R.mul x y)) hne := by
  cases w with
  | base => exact castWedge_base R n h
  | summand i x _ =>
      change castWedge (R := R) h (wedgeEntry dec i (R.mul x y)) = _
      rw [castWedge_entry, wedgeEntry]
      simp only
      split <;> simp_all

private theorem wedgeRight_assoc {R : GradedPointedRing} {n k l m : Nat}
    (dec : PointDec R) (w : WedgeAt R n k) (y : R.Level l) (z : R.Level m) :
    castWedge (R := R) (Nat.add_assoc k l m) (wedgeRight dec (wedgeRight dec w y) z) =
      wedgeRight dec w (R.mul y z) := by
  cases w with
  | base => exact castWedge_base R n (Nat.add_assoc k l m)
  | summand i s _ =>
      change castWedge (R := R) (Nat.add_assoc k l m)
          (wedgeRight dec (wedgeEntry dec i (R.mul s y)) z) =
        wedgeEntry dec i (R.mul s (R.mul y z))
      rw [wedgeRight_entry, castWedge_entry, R.mul_assoc]

private def restrictToGenerators {R : GradedPointedRing} {n k : Nat}
    {dec : PointDec R} (h1 : R.unit ≠ R.pt 0) (φ : FreeModEnd R n k dec) :
    MonomialMat R n k :=
  fun j => φ.act (WedgeElem.summand j R.unit h1)

private def extendFromGenerators {R : GradedPointedRing} {n k : Nat}
    (dec : PointDec R) (f : MonomialMat R n k) : FreeModEnd R n k dec where
  act := fun w =>
    match w with
    | WedgeElem.base => WedgeElem.base
    | WedgeElem.summand i x _ => wedgeRight dec (f i) x
  map_base := by intro l; rfl
  right_linear := by
    intro l m i x hx y hxy
    refine (wedgeRight_assoc dec (f i) x y).symm.trans ?_
    dsimp only
    rw [castWedge_right]
    split <;> simp_all
    split <;> simp_all

private theorem castWedge_act {R : GradedPointedRing} {n k a b : Nat}
    {dec : PointDec R} (φ : FreeModEnd R n k dec) (h : a = b)
    (w : WedgeAt R n a) :
    castWedge (R := R) (congrArg (fun d => k + d) h) (φ.act w) =
      φ.act (castWedge (R := R) h w) := by
  cases h
  rfl

private theorem extend_restrict_act {R : GradedPointedRing} {n k l : Nat}
    {dec : PointDec R} (h1 : R.unit ≠ R.pt 0) (φ : FreeModEnd R n k dec)
    (w : WedgeAt R n l) :
    (extendFromGenerators dec (restrictToGenerators h1 φ)).act w = φ.act w := by
  cases w with
  | base => exact φ.map_base.symm
  | summand i x hx =>
      have hux : R.mul R.unit x ≠ R.pt (0 + l) := by
        intro hz
        apply hx
        rw [← R.unit_mul x, hz]
        exact castPoint R (Nat.zero_add l)
      have h : φ.act (WedgeElem.summand i (R.mul R.unit x) hux) =
          castWedge (R := R) (Nat.add_assoc k 0 l)
            (wedgeRight dec (φ.act (WedgeElem.summand i R.unit h1)) x) := by
        refine (φ.right_linear i R.unit h1 x hux).trans ?_
        rw [castWedge_right]
        split <;> simp_all
        split <;> simp_all
      have he := congrArg
        (castWedge (R := R) (n := n) (congrArg (fun d => k + d) (Nat.zero_add l))) h
      have hw : castWedge (R := R) (Nat.zero_add l)
          (WedgeElem.summand i (R.mul R.unit x) hux) = WedgeElem.summand i x hx := by
        rw [← wedgeEntry_eq_summand dec i hux, castWedge_entry, R.unit_mul,
          wedgeEntry_eq_summand dec i hx]
      rw [castWedge_act φ (Nat.zero_add l), hw,
        castWedge_cancel (Nat.add_assoc k 0 l) (congrArg (fun d => k + d) (Nat.zero_add l))] at he
      exact he.symm

private theorem freeModEnd_ext {R : GradedPointedRing} {n k : Nat}
    {dec : PointDec R} {φ ψ : FreeModEnd R n k dec}
    (h : ∀ {l : Nat} (w : WedgeAt R n l), φ.act w = ψ.act w) : φ = ψ := by
  have ha : @φ.act = @ψ.act := by
    funext l w
    exact h w
  cases φ
  cases ψ
  cases ha
  rfl

private theorem wedgeRight_unit {R : GradedPointedRing} {n k : Nat}
    (dec : PointDec R) (w : WedgeAt R n k) :
    wedgeRight dec w R.unit = w := by
  cases w with
  | base => rfl
  | summand i s hs =>
      change wedgeEntry dec i (R.mul s R.unit) = _
      rw [R.mul_unit, wedgeEntry_eq_summand dec i hs]

private theorem extend_mul {R : GradedPointedRing} {n k l : Nat}
    (dec : PointDec R) (f : MonomialMat R n k) (g : MonomialMat R n l) (j : Fin n) :
    (extendFromGenerators dec f).act (g j) = monomialMul R n dec f g j := by
  unfold monomialMul
  cases g j with
  | base => rfl
  | summand i r hr =>
      change wedgeRight dec (f i) r = _
      cases h : f i with
      | base => simp [wedgeRight, h]
      | summand j s hs =>
          simp only [wedgeRight, wedgeEntry, h]
          split <;> simp_all

private theorem intSumAux_eq_sum {n : Nat} (f : Fin n → Int) (m : Nat) (hm : m ≤ n) :
    intSumAux f m hm = ∑ i : Fin m, f (Fin.castLE hm i) := by
  induction m with
  | zero => simp [intSumAux]
  | succ m ih =>
      rw [intSumAux, Fin.sum_univ_castSucc, ih (Nat.le_of_succ_le hm)]
      rfl

private theorem intSumAux_all {n : Nat} (f : Fin n → Int) :
    intSumAux f n (Nat.le_refl n) = ∑ i : Fin n, f i := by
  simpa using intSumAux_eq_sum f n (Nat.le_refl n)

private def intBasis {n : Nat} (j : Fin n) : Fin n → Int :=
  fun i => if i = j then 1 else 0

private def endToMatrix {n : Nat} (T : IntVecEnd n) : Fin n → Fin n → Int :=
  fun i j => T.toFun (intBasis j) i

private def matrixToEnd {n : Nat} (A : Fin n → Fin n → Int) : IntVecEnd n where
  toFun := fun v i => ∑ j, A i j * v j
  map_add := by
    intro u v i
    simp only [Int.mul_add, Finset.sum_add_distrib]
  map_smul := by
    intro c u i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      change A i j * (c * u j) = c * (A i j * u j)
      ac_rfl

private theorem endToMatrix_matrixToEnd {n : Nat} (A : Fin n → Fin n → Int) :
    endToMatrix (matrixToEnd A) = A := by
  funext i j
  change (∑ k, A i k * intBasis j k) = A i j
  simp [intBasis, mul_ite]

private def intVecEndAddHom {n : Nat} (T : IntVecEnd n) :
    (Fin n → Int) →+ (Fin n → Int) where
  toFun := T.toFun
  map_zero' := by
    funext i
    change T.toFun (fun _ => 0) i = 0
    simpa [Int.zero_mul] using T.map_smul 0 (fun _ => 0) i
  map_add' := by
    intro u v
    funext i
    exact T.map_add u v i

private theorem intBasis_expansion {n : Nat} (v : Fin n → Int) :
    (∑ j : Fin n, fun i => v j * intBasis j i) = v := by
  funext i
  simp [Finset.sum_apply, intBasis, mul_ite]

private theorem intVecEnd_apply {n : Nat} (T : IntVecEnd n) (v : Fin n → Int) (i : Fin n) :
    T.toFun v i = ∑ j, endToMatrix T i j * v j := by
  calc
    T.toFun v i = intVecEndAddHom T (∑ j : Fin n, fun k => v j * intBasis j k) i := by
      rw [intBasis_expansion]
      rfl
    _ = ∑ j, endToMatrix T i j * v j := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change T.toFun (fun k => v j * intBasis j k) i = T.toFun (intBasis j) i * v j
      rw [T.map_smul, Int.mul_comm]

private theorem intVecEnd_ext {n : Nat} {S T : IntVecEnd n}
    (he : S.toFun = T.toFun) : S = T := by
  cases S
  cases T
  cases he
  rfl

private theorem matrixToEnd_endToMatrix {n : Nat} (T : IntVecEnd n) :
    matrixToEnd (endToMatrix T) = T := by
  apply intVecEnd_ext
  funext v i
  exact (intVecEnd_apply T v i).symm

theorem OMA.solution : type_of% @OMA.S_mo_173313.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R n dec h1
    refine ⟨fun φ => restrictToGenerators h1 φ, fun f => extendFromGenerators dec f,
      ?_, ?_, ?_, ?_⟩
    · intro k φ
      exact freeModEnd_ext (extend_restrict_act h1 φ)
    · intro k f
      funext j
      exact wedgeRight_unit dec (f j)
    · intro k l φ ψ
      funext j
      change φ.act (restrictToGenerators h1 ψ j) =
        monomialMul R n dec (restrictToGenerators h1 φ) (restrictToGenerators h1 ψ) j
      exact (extend_restrict_act h1 φ _).symm.trans (extend_mul dec _ _ j)
    · intro j
      exact wedgeEntry_eq_summand dec j (by rw [R.mul_unit]; exact h1)
  · intro R n k
    constructor
    · intro f g h
      funext j
      have hcol (i : Fin n) := congrFun (congrFun h i) j
      cases hf : f j with
      | base =>
          cases hg : g j with
          | base => rfl
          | summand i s hs =>
              exact (hs (by simpa [wedgeToFullMat, hf, hg] using (hcol i).symm)).elim
      | summand i r hr =>
          cases hg : g j with
          | base =>
              exact (hr (by simpa [wedgeToFullMat, hf, hg] using hcol i)).elim
          | summand i' s hs =>
              by_cases hi : i = i'
              · subst i'
                have hrs : r = s := by simpa [wedgeToFullMat, hf, hg] using hcol i
                subst s
                rfl
              · exact (hr (by simpa [wedgeToFullMat, hf, hg, hi] using hcol i)).elim
    · intro hn hr
      obtain ⟨r, hr⟩ := hr
      let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
      let i₁ : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hn⟩
      refine ⟨fun _ _ => r, ?_⟩
      intro f h
      have hcol (i : Fin n) := congrFun (congrFun h i) i₀
      cases hf : f i₀ with
      | base => exact hr (by simpa [wedgeToFullMat, hf] using (hcol i₀).symm)
      | summand j s hs =>
          have sameRow (i : Fin n) : i = j := by
            by_cases hij : i = j
            · exact hij
            · exact (hr (by simpa [wedgeToFullMat, hf, hij] using (hcol i).symm)).elim
          exact Nat.zero_ne_one (congrArg Fin.val ((sameRow i₀).trans (sameRow i₁).symm))
  · intro M W P j hj
    constructor
    · intro hCW hFW hCP hFP
      exact ⟨M.MapSpec W P, M.postMap j, M.preMap j,
        M.postMap_we j hCW hFW hFP hj, M.preMap_we j hCW hCP hFP hj⟩
    · intro Wf Pc j' l hCW hFWf hCPc hFP hj' hl
      exact ⟨M.MapSpec W P, M.postMap j', M.preMap l,
        M.postMap_we j' hCW hFWf hFP hj', M.preMap_we l hCW hCPc hFP hl⟩
  · intro n
    refine ⟨endToMatrix, matrixToEnd, matrixToEnd_endToMatrix, endToMatrix_matrixToEnd, ?_⟩
    intro T₁ T₂
    funext i j
    change T₁.toFun (T₂.toFun (intBasis j)) i =
      intSumAux (fun k => endToMatrix T₁ i k * endToMatrix T₂ k j) n (Nat.le_refl n)
    rw [intSumAux_all]
    exact intVecEnd_apply T₁ (T₂.toFun (intBasis j)) i
