import OMAStatements.S_mo_173313
import Mathlib

-- Problem: mo-173313
-- Upstream: https://mathoverflow.net/questions/173313
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_173313
namespace OMA.Aux_mo_173313
variable {R : GradedPointedRing} {n k l : Nat}
  {dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m)}

abbrev W (R : GradedPointedRing) (n k : Nat) := WedgeElem n (R.Level k) (R.pt k)

def pack (d : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
    (i : Fin n) (x : R.Level k) : W R n k :=
  match d x with
  | isTrue _ => .base
  | isFalse h => .summand i x h

theorem ptCast {a b : Nat} (e : a = b) :
    cast (congrArg R.Level e) (R.pt a) = R.pt b := by subst b; rfl

theorem cancelCast {A B : Type} (e : A = B) {x y : A}
    (h : cast e x = cast e y) : x = y := by subst B; exact h

def extend (d : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
    (f : MonomialMat R n k) : FreeModEnd R n k d where
  act w := match w with
    | .base => .base
    | .summand i x _ => match f i with
      | .base => .base
      | .summand j s _ => pack d j (R.mul s x)
  map_base := rfl
  right_linear := by
    intro a b i x hx y hxy
    cases e : f i with
    | base => simp [e]
    | summand j s hs =>
      simp only [e, pack]
      cases h : d (R.mul s x) with
      | isTrue hz =>
        have z := R.mul_assoc s x y
        rw [hz, R.mul_pt_left] at z
        have cp : cast (congrArg R.Level (Nat.add_assoc k a b)) (R.pt (k+a+b)) =
            R.pt (k+(a+b)) := ptCast (Nat.add_assoc k a b)
        rw [← z, cp]
        split <;> first | rfl | contradiction
      | isFalse hn =>
        simp only
        trans pack d j (cast (congrArg R.Level (Nat.add_assoc k a b)) (R.mul (R.mul s x) y))
        · rw [R.mul_assoc]; rfl
        · simp only [pack]
          cases d (cast (congrArg R.Level (Nat.add_assoc k a b)) (R.mul (R.mul s x) y)) <;> rfl

def ev (u : R.unit ≠ R.pt 0) (p : FreeModEnd R n k dec) : MonomialMat R n k :=
  fun i => p.act (.summand i R.unit u)

theorem recover (u : R.unit ≠ R.pt 0) (f : MonomialMat R n k) :
    ev u (extend dec f) = f := by
  funext i
  simp only [ev, extend]
  cases f i with
  | base => rfl
  | summand j s hs =>
    change pack dec j (R.mul s R.unit) = _
    rw [R.mul_unit]
    simp only [pack]
    split <;> first | rfl | contradiction

theorem transport (p : FreeModEnd R n k dec) (i : Fin n)
    {a b : Nat} (e : a = b) (x : R.Level a) (hx : x ≠ R.pt a)
    (y : R.Level b) (hy : y ≠ R.pt b) (h : cast (congrArg R.Level e) x = y) :
    p.act (.summand i x hx) =
      cast (congrArg (W R n) (congrArg (k + ·) e.symm)) (p.act (.summand i y hy)) := by
  subst b
  simp at h
  subst y
  rfl

theorem restore (u : R.unit ≠ R.pt 0) (p : FreeModEnd R n k dec) :
    extend dec (ev u p) = p := by
  have ha : @FreeModEnd.act R n k dec (extend dec (ev u p)) = @FreeModEnd.act R n k dec p := by
    funext a w
    cases w with
    | base => exact p.map_base.symm
    | summand i x hx =>
      have hn : R.mul R.unit x ≠ R.pt (0+a) := by
        intro h
        have t := R.unit_mul x
        rw [h] at t
        exact hx (t.symm.trans (ptCast (Nat.zero_add a)))
      have t := p.right_linear i R.unit u x hn
      rw [transport p i (Nat.zero_add a) _ hn x hx (R.unit_mul x)] at t
      simp only [extend, ev]
      cases e : p.act (.summand i R.unit u) with
      | base =>
        rw [e] at t
        have cb : ∀ {b : Nat} (e : k+a = b),
            cast (congrArg (W R n) e) WedgeElem.base = WedgeElem.base := by
          intro b e
          subst b
          rfl
        exact (cancelCast _ (t.trans (cb (Nat.add_assoc k 0 a)).symm)).symm
      | summand j s hs =>
        rw [e] at t
        change pack dec j (R.mul s x) = _
        simp only at t
        have tt : cast (congrArg (W R n) (Nat.add_assoc k 0 a)) (p.act (.summand i x hx)) = pack dec j (cast (congrArg R.Level (Nat.add_assoc k 0 a)) (R.mul s x)) := by
          refine t.trans ?_
          simp only [pack]
          cases dec (cast (congrArg R.Level (Nat.add_assoc k 0 a)) (R.mul s x)) <;> rfl
        have cp : ∀ {b : Nat} (e : k+a = b),
            cast (congrArg (W R n) e) (pack dec j (R.mul s x)) =
              pack dec j (cast (congrArg R.Level e) (R.mul s x)) := by
          intro b e
          subst b
          rfl
        rw [← cp (Nat.add_assoc k 0 a)] at tt
        exact (cancelCast _ tt).symm
  generalize extend dec (ev u p) = q at ha ⊢
  cases p
  cases q
  cases ha
  rfl

def basis (j : Fin n) : Fin n → ℤ := fun i => if j = i then 1 else 0

def mat (T : IntVecEnd n) (i j : Fin n) := T.toFun (basis j) i

def vec (A : Fin n → Fin n → ℤ) : IntVecEnd n where
  toFun v i := ∑ j, A i j * v j
  map_add := by intros; simp [mul_add, Finset.sum_add_distrib]
  map_smul := by
    intro c v i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem expansion (T : IntVecEnd n) (v : Fin n → ℤ) (i : Fin n) :
    (∑ j, mat T i j * v j) = T.toFun v i := by
  let L : (Fin n → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => T.toFun x i
      map_add' := fun x y => T.map_add x y i
      map_smul' := fun c x => T.map_smul c x i }
  have hv : ∑ j, v j • basis j = v := by
    funext a
    simp [Finset.sum_apply, basis]
  calc
    _ = ∑ j, L (v j • basis j) := by
      simp only [map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = _ := by rw [← map_sum, hv]; rfl

theorem sums (f : Fin n → ℤ) (m : ℕ) (h : m ≤ n) :
    intSumAux f m h = ∑ j : Fin n with j.val < m, f j := by
  induction m with
  | zero => simp [intSumAux]
  | succ m ih =>
    have e : (Finset.univ.filter fun j : Fin n => j.val < m+1) =
        insert (⟨m,h⟩ : Fin n) (Finset.univ.filter fun j => j.val < m) := by
      ext j
      simp [Fin.ext_iff]
      omega
    rw [intSumAux, ih, e, Finset.sum_insert (by simp), add_comm]

end OMA.Aux_mo_173313
open OMA.Aux_mo_173313

theorem OMA.solution : type_of% @OMA.S_mo_173313.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R n d u
    refine ⟨fun {_} => ev u, fun {_} => extend d, fun {_} => restore u,
      fun {_} => recover u, ?_, ?_⟩
    · intro k l p q
      funext j
      change p.act (ev u q j) = _
      conv_lhs => lhs; rw [← restore u p]
      simp only [extend, monomialMul]
      cases ev u q j with
      | base => rfl
      | summand i r hr =>
        simp only
        cases ev u p i with
        | base => rfl
        | summand a s hs =>
          simp only [pack]
          cases d (R.mul s r) <;> rfl
    · intro j
      have h := congrFun (recover (dec := d) u (monomialOne R n u)) j
      exact h.trans (by simp [monomialOne, R.mul_unit])
  · intro R n k
    constructor
    · intro f g h
      funext j
      have he := fun i => congrFun (congrFun h i) j
      unfold wedgeToFullMat at he
      cases hf : f j with
      | base =>
        cases hg : g j with
        | base => rfl
        | summand b y hy => have t := he b; simp [hf,hg] at t; exact (hy t.symm).elim
      | summand a x hx =>
        have t := he a
        cases hg : g j with
        | base => simp [hf,hg] at t; contradiction
        | summand b y hy =>
          by_cases e : a = b
          · subst b
            simp [hf,hg] at t
            subst y
            rfl
          · simp [hf,hg,e] at t; contradiction
    · rintro hn ⟨r, hr⟩
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, hn⟩
      refine ⟨fun _ _ => r, ?_⟩
      intro f h
      have he := fun i => congrFun (congrFun h i) a
      unfold wedgeToFullMat at he
      cases e : f a with
      | base => have t := he a; simp [e] at t; exact hr t.symm
      | summand i x hx =>
        have hi : ∀ j, j = i := by
          intro j
          by_contra ne
          have t := he j
          simp [e,ne] at t
          exact hr t.symm
        exact (show a ≠ b from by simp [a,b]) ((hi a).trans (hi b).symm)
  · intro M W P j hj
    constructor
    · intro cw fw cp fp
      exact ⟨M.MapSpec W P, _, _, M.postMap_we j cw fw fp hj, M.preMap_we j cw cp fp hj⟩
    · intro F C g l cw ff cc fp hg hl
      exact ⟨M.MapSpec W P, _, _, M.postMap_we g cw ff fp hg, M.preMap_we l cw cc fp hl⟩
  · intro n
    refine ⟨mat, vec, ?_, ?_, ?_⟩
    · intro T
      have e : (vec (mat T)).toFun = T.toFun := funext fun v => funext (expansion T v)
      generalize vec (mat T) = S at e ⊢
      cases S
      cases T
      cases e
      rfl
    · intro A
      funext i j
      simp [mat, vec, basis]
    · intro T U
      funext i j
      unfold intMatMul
      rw [sums, Finset.filter_true_of_mem (fun a _ => a.isLt)]
      exact (expansion T (U.toFun (basis j)) i).symm
