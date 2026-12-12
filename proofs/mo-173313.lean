import OMAStatements.S_mo_173313
import Mathlib

open OMA.S_mo_173313
open scoped BigOperators

namespace OMA.P_mo_173313

variable {R : GradedPointedRing} {n k l m : Nat}

abbrev W (R : GradedPointedRing) (n d : Nat) := WedgeElem n (R.Level d) (R.pt d)
abbrev D (R : GradedPointedRing) := ∀ {d : Nat} (x : R.Level d), Decidable (x = R.pt d)

def norm (dec : D R) (i : Fin n) (x : R.Level k) : W R n k :=
  match dec x with
  | isTrue _ => .base
  | isFalse h => .summand i x h

theorem norm_ne (dec : D R) (i : Fin n) (x : R.Level k) (h : x ≠ R.pt k) :
    norm dec i x = .summand i x h := by
  unfold norm
  split
  · exact (h (by assumption)).elim
  · rfl

theorem norm_pt (dec : D R) (i : Fin n) : norm dec i (R.pt k) = .base := by
  unfold norm
  split
  · rfl
  · exact (show False from (by contradiction)).elim

def push (dec : D R) (a : W R n k) (x : R.Level l) : W R n (k + l) :=
  match a with
  | .base => .base
  | .summand i s _ => norm dec i (R.mul s x)

theorem cast_pt {d e : Nat} (p : d = e) :
    cast (congrArg R.Level p) (R.pt d) = R.pt e := by
  subst e
  rfl

theorem cast_base {d e : Nat} (p : d = e) :
    cast (congrArg (W R n) p) WedgeElem.base = WedgeElem.base := by
  subst e
  rfl

theorem cast_norm (dec : D R) {d e : Nat} (p : d = e) (i : Fin n) (x : R.Level d) :
    cast (congrArg (W R n) p) (norm dec i x) =
      norm dec i (cast (congrArg R.Level p) x) := by
  subst e
  rfl

theorem push_assoc (dec : D R) (a : W R n k) (x : R.Level l) (y : R.Level m) :
    cast (congrArg (W R n) (Nat.add_assoc k l m)) (push dec (push dec a x) y) =
      push dec a (R.mul x y) := by
  cases a with
  | base => exact cast_base (Nat.add_assoc k l m)
  | summand i s hs =>
    by_cases h : R.mul s x = R.pt (k + l)
    · have hp := R.mul_assoc s x y
      rw [h, R.mul_pt_left, cast_pt (Nat.add_assoc k l m)] at hp
      simp only [push, h, norm_pt, ← hp]
      exact cast_base (Nat.add_assoc k l m)
    · rw [show push dec (.summand i s hs) x = .summand i (R.mul s x) h from norm_ne dec i _ h]
      exact (cast_norm dec (Nat.add_assoc k l m) i (R.mul (R.mul s x) y)).trans
        (congrArg (norm dec i) (R.mul_assoc s x y))

theorem push_unit (dec : D R) (a : W R n k) : push dec a R.unit = a := by
  cases a with
  | base => rfl
  | summand i s hs => simpa [push, R.mul_unit] using norm_ne dec i s hs

theorem cast_push (dec : D R) (a : W R n (k + l)) (y : R.Level m) :
    cast (congrArg (W R n) (Nat.add_assoc k l m)) (push dec a y) =
      match a with
      | .base => .base
      | .summand i s _ =>
        match dec (cast (congrArg R.Level (Nat.add_assoc k l m)) (R.mul s y)) with
        | isTrue _ => .base
        | isFalse h => .summand i _ h := by
  cases a with
  | base => exact cast_base (Nat.add_assoc k l m)
  | summand i s hs =>
    have h := cast_norm dec (Nat.add_assoc k l m) i (R.mul s y)
    cases e : dec (cast (congrArg R.Level (Nat.add_assoc k l m)) (R.mul s y)) <;>
      simpa only [push, norm, e] using h

def eval (dec : D R) (h1 : R.unit ≠ R.pt 0) (φ : FreeModEnd R n k dec) :
    MonomialMat R n k := fun j => φ.act (l := 0) (.summand j R.unit h1)

def extend (dec : D R) (f : MonomialMat R n k) : FreeModEnd R n k dec where
  act := fun
    | .base => .base
    | .summand i x _ => push dec (f i) x
  map_base := rfl
  right_linear := by
    intro l m i x hx y hxy
    exact (push_assoc dec (f i) x y).symm.trans (cast_push dec (push dec (f i) x) y)

theorem act_cast (dec : D R) (φ : FreeModEnd R n k dec) {a b : Nat}
    (p : a = b) (x : W R n a) :
    cast (congrArg (W R n) (congrArg (k + ·) p)) (φ.act x) =
      φ.act (cast (congrArg (W R n) p) x) := by
  subst b
  rfl

theorem nested_cast (F : Nat → Type) {a b : Nat} (p : a = b) (q : b = a) (x : F a) :
    cast (congrArg F q) (cast (congrArg F p) x) = x := by
  subst b
  rfl

theorem eval_act (dec : D R) (h1 : R.unit ≠ R.pt 0) (φ : FreeModEnd R n k dec)
    (i : Fin n) (x : R.Level l) (hx : x ≠ R.pt l) :
    φ.act (.summand i x hx) = push dec (eval dec h1 φ i) x := by
  have hxy : R.mul R.unit x ≠ R.pt (0 + l) := by
    intro h
    apply hx
    rw [← R.unit_mul x, h, cast_pt (Nat.zero_add l)]
  have h : φ.act (.summand i (R.mul R.unit x) hxy) =
      cast (congrArg (W R n) (Nat.add_assoc k 0 l)) (push dec (eval dec h1 φ i) x) := by
    rw [cast_push (k := k) (l := 0)]
    exact φ.right_linear i R.unit h1 x hxy
  have hc := congrArg (cast (congrArg (W R n) (congrArg (k + ·) (Nat.zero_add l)))) h
  rw [act_cast dec φ (Nat.zero_add l), ← norm_ne dec i _ hxy, cast_norm dec (Nat.zero_add l), R.unit_mul,
    norm_ne dec i x hx] at hc
  exact hc.trans (nested_cast (W R n) (Nat.add_assoc k 0 l)
    (congrArg (k + ·) (Nat.zero_add l)) _)

theorem free_ext {dec : D R} (a b : FreeModEnd R n k dec)
    (h : (fun l x => a.act (l := l) x) = (fun l x => b.act (l := l) x)) :
    a = b := by
  cases a with
  | mk a ha hla =>
    cases b with
    | mk b hb hlb =>
      have hab : @a = @b := h
      cases hab
      rfl

theorem strict_part (R : GradedPointedRing) (n : Nat) (dec : D R)
    (h1 : R.unit ≠ R.pt 0) :
    ∃ (toMon : ∀ {k}, FreeModEnd R n k dec → MonomialMat R n k)
      (ofMon : ∀ {k}, MonomialMat R n k → FreeModEnd R n k dec),
      (∀ {k} (φ : FreeModEnd R n k dec), ofMon (toMon φ) = φ) ∧
      (∀ {k} (f : MonomialMat R n k), toMon (ofMon f) = f) ∧
      (∀ {k l} (φ : FreeModEnd R n k dec) (ψ : FreeModEnd R n l dec),
        freeModEndComp φ ψ h1 = monomialMul R n dec (toMon φ) (toMon ψ)) ∧
      (∀ j : Fin n, (ofMon (monomialOne R n h1)).act (.summand j R.unit h1) =
        .summand j (R.mul R.unit R.unit) (by rwa [R.mul_unit])) := by
  refine ⟨fun φ => eval dec h1 φ, fun f => extend dec f, ?_, ?_, ?_, ?_⟩
  · intro k φ
    apply free_ext
    funext l a
    cases a with
    | base => exact φ.map_base.symm
    | summand i x hx => exact (eval_act dec h1 φ i x hx).symm
  · intro k f
    funext i
    exact push_unit dec (f i)
  · intro k l φ ψ
    funext i
    change φ.act (l := l) (eval dec h1 ψ i) = monomialMul R n dec (eval dec h1 φ)
      (eval dec h1 ψ) i
    unfold monomialMul
    cases eval dec h1 ψ i with
    | base => exact φ.map_base
    | summand j x hx =>
      have h := eval_act dec h1 φ j x hx
      cases e : eval dec h1 φ j with
      | base => simpa only [e, push, norm] using h
      | summand t s hs =>
        cases ed : dec (R.mul s x) <;> simpa only [e, push, norm, ed] using h
  · intro i
    exact norm_ne dec i _ (by rwa [R.mul_unit])

theorem compare_inj (R : GradedPointedRing) (n k : Nat) (f g : MonomialMat R n k)
    (h : wedgeToFullMat R n k f = wedgeToFullMat R n k g) : f = g := by
  funext j
  have hh (i : Fin n) := congrFun (congrFun h i) j
  unfold wedgeToFullMat at hh
  cases hf : f j with
  | base =>
    cases hg : g j with
    | base => rfl
    | summand i s hs => exact (hs (by simpa [hf, hg] using (hh i).symm)).elim
  | summand i s hs =>
    cases hg : g j with
    | base => exact (hs (by simpa [hf, hg] using hh i)).elim
    | summand i' s' hs' =>
      by_cases hi : i = i'
      · subst i'
        have he : s = s' := by simpa [hf, hg] using hh i
        subst s'
        rfl
      · exact (hs (by simpa [hf, hg, hi] using hh i)).elim

theorem compare_missing (R : GradedPointedRing) (n k : Nat) (hn : 2 ≤ n)
    (hr : ∃ r : R.Level k, r ≠ R.pt k) :
    ∃ A : FullMat R n k, ∀ f : MonomialMat R n k, wedgeToFullMat R n k f ≠ A := by
  obtain ⟨r, hr⟩ := hr
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    contradiction
  refine ⟨fun _ _ => r, fun f h => ?_⟩
  have hh (i : Fin n) := congrFun (congrFun h i) a
  unfold wedgeToFullMat at hh
  cases hf : f a with
  | base => exact hr (by simpa [hf] using (hh a).symm)
  | summand i s hs =>
    by_cases hi : a = i
    · have hbi : b ≠ i := fun e => hab (hi.trans e.symm)
      exact hr (by simpa [hf, hbi] using (hh b).symm)
    · exact hr (by simpa [hf, hi] using (hh a).symm)

theorem sum_aux {n : Nat} (h : Fin n → Int) (m : Nat) (hm : m ≤ n) :
    intSumAux h m hm = ∑ j : Fin m, h ⟨j, Nat.lt_of_lt_of_le j.isLt hm⟩ := by
  induction m with
  | zero => simp [intSumAux]
  | succ m ih =>
    rw [intSumAux, Fin.sum_univ_castSucc, ih]
    rfl

def basis (j : Fin n) : Fin n → Int := fun k => if k = j then 1 else 0

def toMat (T : IntVecEnd n) : Fin n → Fin n → Int :=
  fun i j => T.toFun (basis j) i

def ofMat (A : Fin n → Fin n → Int) : IntVecEnd n where
  toFun v i := ∑ j, A i j * v j
  map_add u v i := by simp [mul_add, Finset.sum_add_distrib]
  map_smul c u i := by simp [Finset.mul_sum, mul_left_comm]

theorem int_action (T : IntVecEnd n) (v : Fin n → Int) (i : Fin n) :
    T.toFun v i = ∑ j, toMat T i j * v j := by
  let H : (Fin n → Int) →+ Int :=
    { toFun := fun u => T.toFun u i
      map_zero' := by
        change T.toFun (fun _ => 0) i = 0
        simpa using T.map_smul 0 (fun _ => 0) i
      map_add' := fun u v => T.map_add u v i }
  have hv : (∑ j : Fin n, fun k => v j * basis j k) = v := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [basis]
    · intro j _ hj
      simp [basis, Ne.symm hj]
    · simp
  change H v = _
  conv_lhs => rw [← hv, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (T.map_smul (v j) (basis j) i).trans (mul_comm _ _)

theorem int_inverse (T : IntVecEnd n) : ofMat (toMat T) = T := by
  cases T with
  | mk f ha hs =>
    have he : (ofMat (toMat ⟨f, ha, hs⟩)).toFun = f :=
      funext fun v => funext fun i => (int_action ⟨f, ha, hs⟩ v i).symm
    generalize ofMat (toMat ⟨f, ha, hs⟩) = T at he ⊢
    cases T
    cases he
    rfl

theorem mat_inverse (A : Fin n → Fin n → Int) : toMat (ofMat A) = A := by
  funext i j
  change (∑ k, A i k * basis j k) = _
  rw [Finset.sum_eq_single j]
  · simp [basis]
  · intro k _ hk
    simp [basis, hk]
  · simp

end OMA.P_mo_173313

open OMA.P_mo_173313

theorem OMA.solution : type_of% @OMA.S_mo_173313.main := by
  refine ⟨strict_part, fun R n k => ⟨compare_inj R n k, compare_missing R n k⟩, ?_, ?_⟩
  · intro M W P j hj
    refine ⟨?_, ?_⟩
    · intro hc hf hc' hf'
      exact ⟨M.MapSpec W P, M.postMap j, M.preMap j,
        M.postMap_we j hc hf hf' hj, M.preMap_we j hc hc' hf' hj⟩
    · intro Wf Pc j' l hc hf hc' hf' hj' hl
      exact ⟨M.MapSpec W P, M.postMap j', M.preMap l,
        M.postMap_we j' hc hf hf' hj', M.preMap_we l hc hc' hf' hl⟩
  · intro n
    refine ⟨toMat, ofMat, int_inverse, mat_inverse, ?_⟩
    intro T₁ T₂
    funext i j
    change T₁.toFun (T₂.toFun (basis j)) i =
      intSumAux (fun k => toMat T₁ i k * toMat T₂ k j) n _
    rw [int_action T₁, sum_aux]
    rfl
