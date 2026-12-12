import OMAReductions.R_oeis_a393831_R2_H3_R1
import Mathlib

-- Credit: @Qwert-ly (adapting @manolosake, @minimumnz)

namespace SeatingH3

section

namespace SeatingFixedMoments
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def fixedIn (D : Finset α) (p : Equiv.Perm α) : Finset α := D.filter fun x => p x=x

theorem fixed_on (t : Finset α) :
    (univ.filter (fun p : Equiv.Perm α => ∀ x∈t, p x=x)).card =
      (Fintype.card α-t.card).factorial := by
  classical
  have eq : univ.filter (fun p : Equiv.Perm α => ∀ x∈t, p x=x) = permsOfFinset tᶜ := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_perms_of_finset_iff,mem_compl]
    constructor
    · intro h x moves inside
      exact moves (h x inside)
    · intro h x inside
      exact by_contra fun moves => h moves inside
  rw [eq,card_perms_of_finset,Finset.card_compl]

end SeatingFixedMoments
end

section
namespace SeatingObservationFibers
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A prescribed restriction on a set of vertices has exactly a factorial number of extensions. -/
theorem agreement (V : Finset α) (q : Equiv.Perm α) :
    (univ.filter fun p : Equiv.Perm α => ∀ x∈V, p x=q x).card =
      (Fintype.card α-V.card).factorial := by
  classical
  rw [←SeatingFixedMoments.fixed_on V]
  let e := Equiv.mulLeft q
  have eq : univ.filter (fun p : Equiv.Perm α => ∀ x∈V,p x=q x) =
       (univ.filter (fun p : Equiv.Perm α => ∀ x∈V,p x=x)).map e.toEmbedding := by
    ext p
    rw [mem_map,mem_filter]
    simp only [mem_univ,true_and,mem_filter,Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨q⁻¹*p,fun x hx => ?_,?_⟩
      · simp [Equiv.Perm.mul_apply,h x hx]
      · change q*(q⁻¹*p)=p
        simp
    · rintro ⟨r,hr,rfl⟩ x hx
      change q (r x)=q x
      rw [hr x hx]
  rw [eq,card_map]

end SeatingObservationFibers
end

section


section

namespace SeatingAffineGraph

variable {V E A : Type*}

def edgeRel (s t : E → V) (v w : V) : Prop := ∃ e, s e=v ∧ t e=w
abbrev Component (s t : E → V) := Quot (edgeRel s t)
def cls (s t : E → V) (v : V) : Component s t := Quot.mk _ v
lemma same_component (s t : E → V) (e : E) : cls s t (s e)=cls s t (t e) :=
  Quot.sound ⟨e,rfl,rfl⟩

instance finite_components [Finite V] (s t : E → V) : Finite (Component s t) :=
  Finite.of_surjective (cls s t) Quot.exists_rep

variable [AddCommGroup A]

def Solution (s t : E → V) (offset : E → A) := {f : V → A // ∀ e, f (t e)-f (s e)=offset e}

/-- For consistent equations of differences, each connected component contributes exactly one
free label, including isolated vertices. The edge family may contain parallel edges. -/
def component_values (s t : E → V) (offset : E → A) (base : Solution s t offset) :
    Solution s t offset ≃ (Component s t → A) where
  toFun x := Quot.lift (fun v => x.val v-base.val v) (by
    rintro _ _ ⟨e,rfl,rfl⟩
    have hx := x.property e
    have hb := base.property e
    abel_nf at hx hb ⊢
    grind [sub_eq_add_neg])
  invFun f := ⟨fun v => base.val v+f (cls s t v),fun e => by
    change base.val (t e)+f (cls s t (t e))-(base.val (s e)+f (cls s t (s e)))=offset e
    rw [same_component s t e]; simpa using base.property e⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    change base.val v+(x.val v-base.val v)=x.val v
    abel
  right_inv f := by
    funext z
    induction z using Quot.ind with
    | _ v => change base.val v+f (cls s t v)-base.val v=_; abel

theorem count (s t : E → V) (offset : E → A) (base : Solution s t offset) [Finite V] [Finite A] :
    Nat.card (Solution s t offset)=Nat.card A ^ Nat.card (Component s t) := by
  rw [Nat.card_congr (component_values s t offset base),Nat.card_fun]

theorem modular_count {n : ℕ} [NeZero n] [Finite V] (s t : E → V) (a : E → ℤ)
    (base : Solution s t a) :
    Nat.card (Solution s t (fun e => (a e:ZMod n)))=n^Nat.card (Component s t) := by
  have b : Solution s t (fun e => (a e:ZMod n)) := ⟨fun v => base.val v,fun e => by
    have h := congrArg (Int.castRingHom (ZMod n)) (base.property e)
    simpa only [map_sub,Int.coe_castRingHom] using h⟩
  rw [count s t _ b,Nat.card_zmod]

/-- If a system has a modular lift with residuals strictly inside one period, it already has an
integer solution. This is the consistency step in the circular hyperplane calculation. -/
theorem integer_lift {n : ℕ} (s t : E → V) (a : E → ℤ) (v : V → ℤ)
    (modular : ∀ e, (v (t e):ZMod n)-(v (s e):ZMod n)=(a e:ZMod n))
    (small : ∀ e, |v (t e)-v (s e)-a e| < (n:ℤ)) : ∀ e, v (t e)-v (s e)=a e := by
  intro e
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd _ (small e)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  exact sub_eq_zero.mpr (modular e)

end SeatingAffineGraph
end

section

namespace SeatingAffineGraph

variable {V E : Type*}

def links (s t : E → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((∃ e, s e = x ∧ t e = y) ∨ (∃ e, s e = y ∧ t e = x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma lift_edge {n : ℕ} {s t : E → V} {a : E → ℤ} {M : ℤ}
    (ha : ∀ e, |a e| ≤ M) (f : Solution s t (fun e => (a e : ZMod n))) {x y : V}
    (h : (links s t).Adj x y) :
    ∃ z : ℤ, (z : ZMod n) = f.val y - f.val x ∧ |z| ≤ M := by
  rcases h.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact ⟨a e, (f.property e).symm, ha e⟩
  · refine ⟨-a e, ?_, by simpa using ha e⟩
    simpa only [Int.cast_neg, neg_sub] using congrArg Neg.neg (f.property e).symm

lemma lift_walk {n : ℕ} {s t : E → V} {a : E → ℤ} {M : ℤ} (ha : ∀ e, |a e| ≤ M)
    (f : Solution s t (fun e => (a e : ZMod n))) {x y : V} (p : (links s t).Walk x y) :
    ∃ z : ℤ, (z : ZMod n) = f.val y - f.val x ∧ |z| ≤ (p.length : ℤ) * M := by
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons h q ih =>
    obtain ⟨u, hu, bu⟩ := lift_edge ha f h
    obtain ⟨v, hv, bv⟩ := ih
    refine ⟨u+v, by rw [Int.cast_add, hu, hv]; abel, ?_⟩
    simpa [add_mul, SimpleGraph.Walk.length_cons, add_comm] using
      (abs_add_le u v).trans (add_le_add bu bv)

/-- Once the period exceeds the largest possible residual along two simple paths and one edge,
integer and modular consistency are equivalent, including for graphs with loops and parallel edges. -/
theorem integral_iff_modular {n : ℕ} [Fintype V] (s t : E → V) (a : E → ℤ) (M : ℤ)
    (hM : 0 ≤ M) (ha : ∀ e, |a e| ≤ M)
    (hn : (2 * (Fintype.card V : ℤ) + 1) * M < (n : ℤ)) :
    Nonempty (Solution s t a) ↔ Nonempty (Solution s t (fun e => (a e : ZMod n))) := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨fun x => f.val x, fun e => ?_⟩⟩
    simpa only [map_sub, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod n)) (f.property e)
  · rintro ⟨f⟩
    let G := links s t
    let root := fun x : V => (G.connectedComponentMk x).out
    have hr (x : V) : G.connectedComponentMk (root x) = G.connectedComponentMk x :=
      Quot.out_eq _
    have lift (x : V) : ∃ z : ℤ, (z : ZMod n) = f.val x - f.val (root x) ∧
        |z| ≤ (Fintype.card V : ℤ) * M := by
      obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact (hr x)).exists_isPath
      obtain ⟨z, hz, hb⟩ := lift_walk ha f p
      exact ⟨z, hz, hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.length_lt.le) hM)⟩
    choose g hg bg using lift
    refine ⟨⟨g, integer_lift (n := n) s t a g (fun e => ?_) (fun e => ?_)⟩⟩
    · have cc : G.connectedComponentMk (s e) = G.connectedComponentMk (t e) := by
        by_cases he : s e = t e
        · rw [he]
        · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (G := G) (show G.Adj (s e) (t e) from ⟨he, Or.inl ⟨e,rfl,rfl⟩⟩)
      have roots : root (s e) = root (t e) := congrArg Quot.out cc
      calc
        _ = f.val (t e) - f.val (s e) := by rw [hg, hg, roots]; abel
        _ = _ := f.property e
    · calc
        |g (t e) - g (s e) - a e| ≤ |g (t e) - g (s e)| + |a e| := abs_sub _ _
        _ ≤ (|g (t e)| + |g (s e)|) + |a e| := by gcongr; exact abs_sub _ _
        _ ≤ ((Fintype.card V : ℤ) * M + (Fintype.card V : ℤ) * M) + M :=
          add_le_add (add_le_add (bg _) (bg _)) (ha _)
        _ = (2 * (Fintype.card V : ℤ) + 1) * M := by ring
        _ < n := hn

end SeatingAffineGraph
end

section

open Finset Polynomial

namespace SeatingAffineGraph

variable {V E : Type*} [Fintype V]

def subSrc (s : E → V) (S : Finset E) : S → V := fun i => s i.val
def subOff (a : E → ℤ) (S : Finset E) : S → ℤ := fun i => a i.val

noncomputable def characteristic (s t : E → V) (a : E → ℤ) (T : Finset E) : ℤ[X] := by
  classical
  exact ∑ S ∈ T.powerset, if Nonempty (Solution (subSrc s S) (subSrc t S) (subOff a S))
    then C ((-1 : ℤ)^S.card) * X ^ Nat.card (Component (subSrc s S) (subSrc t S)) else 0

noncomputable def avoided {n : ℕ} [NeZero n] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    Finset (V → ZMod n) := by
  classical
  exact univ.filter (fun f => ∀ e ∈ T, f (t e) - f (s e) ≠ (a e : ZMod n))

@[simp] theorem mem_avoided {n : ℕ} [NeZero n] (s t : E → V) (a : E → ℤ) (T : Finset E)
    (f : V → ZMod n) :
    f ∈ avoided s t a T ↔ ∀ e ∈ T, f (t e) - f (s e) ≠ (a e : ZMod n) := by
  classical
  simp [avoided]

/-- Exact count at each sufficiently large modulus, with a uniform explicit threshold for all
subfamilies of forbidden differences. The characteristic polynomial is independent of the modulus. -/
theorem eval_characteristic {n : ℕ} [NeZero n] (s t : E → V) (a : E → ℤ) (T : Finset E)
    (M : ℤ) (hM : 0 ≤ M) (ha : ∀ e ∈ T, |a e| ≤ M)
    (hn : (2 * (Fintype.card V : ℤ) + 1) * M < (n : ℤ)) :
    (characteristic s t a T).eval (n : ℤ) = ((avoided (n := n) s t a T).card : ℤ) := by
  classical
  let event := fun e : E => univ.filter (fun f : V → ZMod n => f (t e) - f (s e) = (a e : ZMod n))
  have av : avoided (n := n) s t a T = T.inf (fun e => (event e)ᶜ) := by
    ext f
    simp [event, Finset.mem_inf]
  rw [av, inclusion_exclusion_card_inf_compl]
  simp only [characteristic, eval_finsetSum]
  apply sum_congr rfl
  intro S hS
  let src := subSrc s S
  let dst := subSrc t S
  let off := subOff a S
  have hST := mem_powerset.mp hS
  have eqv : ↥(S.inf event) ≃ Solution src dst (fun i => (off i : ZMod n)) :=
    Equiv.subtypeEquivRight fun f => by simp [event, Finset.mem_inf, src, dst, off, subSrc, subOff]
  have cardEq : (S.inf event).card = Nat.card (Solution src dst (fun i => (off i : ZMod n))) := by
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [cardEq]
  by_cases consistent : Nonempty (Solution src dst off)
  · rw [if_pos consistent, modular_count src dst off consistent.some]
    simp [src, dst]
  · have noMod := (integral_iff_modular src dst off M hM (fun i => ha i.val (hST i.property)) hn).mpr.mt consistent
    let : IsEmpty (Solution src dst (fun i => (off i : ZMod n))) := not_nonempty_iff.mp noMod
    rw [if_neg consistent, Nat.card_of_isEmpty]
    simp

end SeatingAffineGraph
end

section

open Finset Polynomial Filter

namespace SeatingAffineGraph

variable {V E : Type*} [DecidableEq V]

def replace (x y : V) (h : x ≠ y) (v : V) : {u : V // u ≠ y} :=
  if hv : v = y then ⟨x,h⟩ else ⟨v,hv⟩

def shift (y : V) (c : ℤ) (v : V) : ℤ := if v = y then c else 0

def restricted (y : V) (c : ℤ) (s t : E → V) (a : E → ℤ) (e : E) : ℤ :=
  a e - shift y c (t e) + shift y c (s e)

def extend {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ) (f : {u : V // u ≠ y} → ZMod n)
    (v : V) : ZMod n := f (replace x y h v) + (shift y c v : ℤ)

lemma extend_base {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ)
    (f : {u : V // u ≠ y} → ZMod n) (v : {u : V // u ≠ y}) :
    extend x y h c f v.val = f v := by simp [extend, replace, shift, v.property]

lemma extend_hit {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ)
    (f : {u : V // u ≠ y} → ZMod n) :
    extend x y h c f y - extend x y h c f x = (c : ZMod n) := by
  simp [extend, replace, shift, h]

lemma extend_recover {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ) (f : V → ZMod n)
    (onEq : f y - f x = (c : ZMod n)) :
    extend x y h c (fun u => f u.val) = f := by
  funext v
  by_cases hv : v = y
  · subst v
    simp [extend, replace, shift]
    linear_combination -onEq
  · simpa using extend_base x y h c (fun u => f u.val) ⟨v,hv⟩

lemma extend_edge {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ) (s t : E → V) (a : E → ℤ)
    (f : {u : V // u ≠ y} → ZMod n) (e : E) :
    extend x y h c f (t e) - extend x y h c f (s e) = (a e : ZMod n) ↔
    f (replace x y h (t e)) - f (replace x y h (s e)) =
      (restricted y c s t a e : ZMod n) := by
  simp only [extend, restricted, Int.cast_add, Int.cast_sub]
  constructor <;> intro he <;> linear_combination he

variable [Fintype V]

noncomputable def onEdge {n : ℕ} [NeZero n] (x y : V) (c : ℤ) (s t : E → V) (a : E → ℤ)
    (T : Finset E) : Finset (V → ZMod n) := by
  classical exact (avoided s t a T).filter (fun f => f y - f x = (c : ZMod n))

omit [DecidableEq V] in
@[simp] lemma mem_onEdge {n : ℕ} [NeZero n] (x y : V) (c : ℤ) (s t : E → V) (a : E → ℤ)
    (T : Finset E) (f : V → ZMod n) :
    f ∈ onEdge x y c s t a T ↔ (∀ e ∈ T, f (t e) - f (s e) ≠ (a e : ZMod n)) ∧
      f y - f x = (c : ZMod n) := by simp [onEdge]

/-- On a hyperplane joining two distinct coordinates, deleting one coordinate and shifting
all incident integer offsets gives exactly the induced avoidance problem. -/
noncomputable def restrictionEquiv {n : ℕ} [NeZero n] (x y : V) (h : x ≠ y) (c : ℤ)
    (s t : E → V) (a : E → ℤ) (T : Finset E) :
    ↥(avoided (n := n) (replace x y h ∘ s) (replace x y h ∘ t) (restricted y c s t a) T) ≃
      ↥(onEdge (n := n) x y c s t a T) where
  toFun f := ⟨extend x y h c f.val, (mem_onEdge ..).mpr
    ⟨fun e he eq => (mem_avoided ..).mp f.property e he ((extend_edge ..).mp eq),
     extend_hit ..⟩⟩
  invFun f := ⟨fun u => f.val u.val, (mem_avoided ..).mpr (fun e he eq => by
    obtain ⟨hf, hh⟩ := (mem_onEdge ..).mp f.property
    have hit := (extend_edge x y h c s t a (fun u => f.val u.val) e).mpr eq
    rw [extend_recover x y h c f.val hh] at hit
    exact hf e he hit)⟩
  left_inv f := Subtype.ext (funext (extend_base x y h c f.val))
  right_inv f := Subtype.ext (extend_recover x y h c f.val ((mem_onEdge ..).mp f.property).2)

omit [DecidableEq V] in
theorem partition_count {n : ℕ} [NeZero n] [DecidableEq E] (s t : E → V) (a : E → ℤ) (T : Finset E)
    (i : E) :
    (avoided (n := n) s t a (insert i T)).card + (onEdge (n := n) (s i) (t i) (a i) s t a T).card =
    (avoided (n := n) s t a T).card := by
  classical
  have av : avoided (n := n) s t a (insert i T) =
      (avoided s t a T).filter (fun f => ¬ f (t i) - f (s i) = (a i : ZMod n)) := by
    ext f
    simp [and_comm]
  rw [av, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not ..

end SeatingAffineGraph
end

section

open Finset Polynomial Filter

namespace SeatingAffineGraph

variable {V E : Type*} [Fintype V]

lemma eventual_eval (s t : E → V) (a : E → ℤ) (T : Finset E) :
    ∀ᶠ n : ℕ in atTop, (characteristic s t a T).eval ((n:ℤ)+1) =
      ((avoided (n := n+1) s t a T).card : ℤ) := by
  classical
  let M : ℤ := ∑ e ∈ T, |a e|
  have hM : 0 ≤ M := Finset.sum_nonneg fun e _ => abs_nonneg _
  have bound (e : E) (he : e ∈ T) : |a e| ≤ M :=
    Finset.single_le_sum (fun i _ => abs_nonneg (a i)) he
  filter_upwards [eventually_ge_atTop ((2*(Fintype.card V:ℤ)+1)*M).toNat] with n hn
  apply eval_characteristic s t a T M hM bound
  have hm : 0 ≤ (2*(Fintype.card V:ℤ)+1)*M := by positivity
  have hn' : (((2*(Fintype.card V:ℤ)+1)*M).toNat : ℤ) ≤ n := by exact_mod_cast hn
  rw [Int.toNat_of_nonneg hm] at hn'
  simpa using (show (2*(Fintype.card V:ℤ)+1)*M < (n:ℤ)+1 by omega)

lemma polynomial_ext_eventual {p q : ℤ[X]}
    (h : ∀ᶠ n : ℕ in atTop, p.eval ((n:ℤ)+1) = q.eval ((n:ℤ)+1)) : p = q := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply p.eq_of_infinite_eval_eq q
  apply (Set.infinite_range_of_injective (f := fun k : ℕ => (k:ℤ)+N+1) (by
    intro i j eq; change (i:ℤ)+N+1=(j:ℤ)+N+1 at eq; omega)).mono
  rintro _ ⟨i,rfl⟩
  simpa using hN (i+N) (by omega)

theorem characteristic_empty (s t : E → V) (a : E → ℤ) :
    characteristic s t a ∅ = X ^ Fintype.card V := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a ∅] with n h
  rw [h]
  classical
  simp [avoided]

theorem characteristic_zero_loop [DecidableEq E] (s t : E → V) (a : E → ℤ) (T : Finset E) (i : E)
    (he : s i = t i) (h0 : a i = 0) : characteristic s t a (insert i T) = 0 := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (insert i T)] with n h
  rw [h]
  have empty : avoided (n := n+1) s t a (insert i T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    have impossible := (mem_avoided ..).mp hf i (mem_insert_self ..)
    simp [he,h0] at impossible
  simp [empty]

theorem characteristic_unequal_loop [DecidableEq E] (s t : E → V) (a : E → ℤ) (T : Finset E) (i : E)
    (he : s i = t i) (hne : a i ≠ 0) : characteristic s t a (insert i T) = characteristic s t a T := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (insert i T), eventual_eval s t a T,
    eventually_ge_atTop (a i).natAbs] with n hnew hold hn
  rw [hnew,hold]
  congr 2
  ext f
  have nz : (a i : ZMod (n+1)) ≠ 0 := by
    intro h
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
    apply hne
    apply Int.eq_zero_of_abs_lt_dvd hdvd
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_succ_of_le hn
  simp [he, nz.symm]

/-- Deletion and restriction for the actual integral polynomial, even with other parallel
or repeated constraints. The restriction has one fewer free coordinate. -/
theorem characteristic_deletion [DecidableEq E] [DecidableEq V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (i : E) (h : s i ≠ t i) :
    characteristic s t a (insert i T) = characteristic s t a T -
      characteristic (replace (s i) (t i) h ∘ s) (replace (s i) (t i) h ∘ t)
        (restricted (t i) (a i) s t a) T := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (insert i T), eventual_eval s t a T,
    eventual_eval (replace (s i) (t i) h ∘ s) (replace (s i) (t i) h ∘ t)
      (restricted (t i) (a i) s t a) T] with n hnew hold hres
  rw [eval_sub,hnew,hold,hres]
  have eq := Fintype.card_congr (restrictionEquiv (n := n+1) (s i) (t i) h (a i) s t a T)
  simp only [Fintype.card_coe] at eq
  have part := partition_count (n := n+1) s t a T i
  omega

end SeatingAffineGraph
end

section

open Finset Polynomial

namespace SeatingAffineGraph

def envelope (v m j : ℕ) : ℤ := if v < j then 0 else m.choose (v-j)

lemma envelope_nonneg (v m j : ℕ) : 0 ≤ envelope v m j := by
  unfold envelope
  split <;> positivity

lemma envelope_mono (v m j : ℕ) : envelope v m j ≤ envelope v (m+1) j := by
  unfold envelope
  split
  · rfl
  · exact_mod_cast Nat.choose_le_choose _ (Nat.le_succ m)

lemma pascal_envelope (v m j : ℕ) :
    envelope (v+1) m j + envelope v m j = envelope (v+1) (m+1) j := by
  by_cases hj : v+1 < j
  · simp [envelope,hj,show v<j by omega]
  by_cases heq : v+1=j
  · subst j; simp [envelope]
  have small : j ≤ v := by omega
  have shift : v+1-j=(v-j)+1 := by omega
  simp [envelope, hj, Nat.not_lt.mpr small, shift, Nat.choose_succ_succ',add_comm]

lemma envelope_empty (v j : ℕ) : |((X ^ v : ℤ[X]).coeff j)| ≤ envelope v 0 j := by
  by_cases eq : v=j
  · subst j; simp [envelope]
  · simpa [Polynomial.coeff_X_pow,Ne.symm eq] using envelope_nonneg v 0 j

/-- The codimension-h coefficient in the circular forbidden-difference count is bounded by
the number of h-element sets of constraints. This bound is uniform over all integer offsets. -/
theorem coefficient_envelope {E : Type*} (T : Finset E) {V : Type*} [Fintype V]
    (s t : E → V) (a : E → ℤ) (j : ℕ) :
    |(characteristic s t a T).coeff j| ≤ envelope (Fintype.card V) T.card j := by
  classical
  induction T using Finset.induction_on generalizing V a with
  | empty =>
    rw [characteristic_empty,card_empty]
    exact envelope_empty _ _
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi]
    by_cases eq : s i = t i
    · by_cases zero : a i = 0
      · rw [characteristic_zero_loop _ _ _ _ _ eq zero]
        simpa using envelope_nonneg (Fintype.card V) (T.card+1) j
      · rw [characteristic_unequal_loop _ _ _ _ _ eq zero]
        exact (ih s t a).trans (envelope_mono ..)
    · rw [characteristic_deletion _ _ _ _ _ eq, coeff_sub]
      let W := {u : V // u ≠ t i}
      have size : Fintype.card V = Fintype.card W + 1 := by
        have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t i⟩
        have wc : Fintype.card W = Fintype.card V - 1 := by
          simp [W, Fintype.card_subtype_compl]
        omega
      have bound := ih (replace (s i) (t i) eq ∘ s) (replace (s i) (t i) eq ∘ t)
        (restricted (t i) (a i) s t a)
      apply (abs_sub _ _).trans
      calc
        _ ≤ envelope (Fintype.card V) T.card j + envelope (Fintype.card W) T.card j :=
          add_le_add (ih s t a) bound
        _ = envelope (Fintype.card V) (T.card+1) j := by rw [size, pascal_envelope]

theorem codimension_bound {E V : Type*} [Fintype V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (h : ℕ) (hh : h ≤ Fintype.card V) :
    |(characteristic s t a T).coeff (Fintype.card V - h)| ≤ (T.card.choose h : ℤ) := by
  have b := coefficient_envelope T s t a (Fintype.card V - h)
  simpa [envelope,show ¬Fintype.card V < Fintype.card V-h by omega,
    show Fintype.card V - (Fintype.card V-h) = h by omega] using b

theorem top_coefficient {E V : Type*} [Fintype V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (proper : ∀ e ∈ T, s e ≠ t e ∨ a e ≠ 0) :
    (characteristic s t a T).coeff (Fintype.card V) = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [characteristic_empty]
  | @insert i T hi ih =>
    have main := ih (fun e he => proper e (mem_insert_of_mem he))
    by_cases eq : s i = t i
    · have hn := (proper i (mem_insert_self ..)).resolve_left (not_not.mpr eq)
      rw [characteristic_unequal_loop _ _ _ _ _ eq hn,main]
    · rw [characteristic_deletion _ _ _ _ _ eq, coeff_sub, main]
      let W := {u : V // u ≠ t i}
      have small : Fintype.card W < Fintype.card V := by
        have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t i⟩
        simp [W, Fintype.card_subtype_compl,hn]
      have b := coefficient_envelope T (replace (s i) (t i) eq ∘ s) (replace (s i) (t i) eq ∘ t)
        (restricted (t i) (a i) s t a) (Fintype.card V)
      change _ ≤ envelope (Fintype.card W) T.card (Fintype.card V) at b
      simp only [envelope,if_pos small,abs_nonpos_iff] at b
      simp [b]

end SeatingAffineGraph
end

end

section


section

open Finset

namespace SeatingProfileSeries

def Bounded (a : ℕ → ℝ) (A : ℝ) := ∀ k, |a k| ≤ A^k

noncomputable def convolution (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), a i * b (k-i)

theorem bounded_convolution {a b : ℕ → ℝ} {A B : ℝ} (a0 : 0 ≤ A) (b0 : 0 ≤ B)
    (ha : Bounded a A) (hb : Bounded b B) : Bounded (convolution a b) (A+B) := by
  intro k
  unfold convolution
  rw [add_pow]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have le : i ≤ k := by simpa only [mem_range,Nat.lt_succ_iff] using hi
  have pos : (1:ℝ) ≤ k.choose i := by exact_mod_cast Nat.choose_pos le
  rw [abs_mul]
  calc
    _ ≤ A^i * B^(k-i) := mul_le_mul (ha _) (hb _) (abs_nonneg _) (pow_nonneg a0 _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) pos

theorem norm_term {a : ℕ → ℝ} {A x : ℝ} (ha : Bounded a A) (hx : 0 ≤ x) (k : ℕ) :
    ‖a k * x^k‖ ≤ (A*x)^k := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hx,mul_pow]
  exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg hx _)

theorem summable_norm {a : ℕ → ℝ} {A x : ℝ} (ha : Bounded a A) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (small : A*x < 1) : Summable fun k : ℕ => ‖a k * x^k‖ :=
  (summable_geometric_of_lt_one (mul_nonneg hA hx) small).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_term ha hx)

theorem series_convolution {a b : ℕ → ℝ} {x u v : ℝ}
    (na : Summable fun k => ‖a k*x^k‖) (nb : Summable fun k => ‖b k*x^k‖)
    (sa : HasSum (fun k => a k*x^k) u) (sb : HasSum (fun k => b k*x^k) v) :
    HasSum (fun k => convolution a b k * x^k) (u*v) := by
  have h := hasSum_sum_range_mul_of_summable_norm na nb
  rw [sa.tsum_eq,sb.tsum_eq] at h
  apply h.congr_fun
  intro k
  rw [convolution,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have eq : i+(k-i)=k := by simp at hi; omega
  symm
  calc
    a i * x^i * (b (k-i) * x^(k-i)) = a i * b (k-i) * (x^i*x^(k-i)) := by ring
    _ = _ := by rw [←pow_add,eq]

/-- Successively divide the starting series by 1−iX, for 0 ≤ i < v. -/
noncomputable def divided (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => a
  | v+1 => convolution (divided a v) (fun j => (v:ℝ)^j)

noncomputable def radiusCost (A : ℝ) (v : ℕ) : ℝ := A + ∑ i ∈ range v, (i:ℝ)

@[simp] lemma cost_zero (A : ℝ) : radiusCost A 0 = A := by simp [radiusCost]
lemma cost_succ (A : ℝ) (v : ℕ) : radiusCost A (v+1)=radiusCost A v+v := by
  simp [radiusCost,sum_range_succ,add_assoc]

lemma cost_nonneg {A : ℝ} (hA : 0≤A) (v : ℕ) : 0≤radiusCost A v := by
  unfold radiusCost; positivity

lemma cost_bound (A : ℝ) (v : ℕ) : radiusCost A v ≤ A+(v:ℝ)^2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [cost_succ, Nat.cast_succ]
    nlinarith [show (0:ℝ) ≤ v by positivity]

theorem divided_bound {a : ℕ → ℝ} {A : ℝ} (hA : 0≤A) (ha : Bounded a A) (v : ℕ) :
    Bounded (divided a v) (radiusCost A v) := by
  induction v with
  | zero => simpa [divided] using ha
  | succ v ih =>
    rw [cost_succ]
    exact bounded_convolution (cost_nonneg hA v) (Nat.cast_nonneg v) ih (fun j => by simp)

theorem divided_series {a : ℕ → ℝ} {A x u : ℝ} (hA : 0≤A) (ha : Bounded a A) (hx : 0≤x)
    (sa : HasSum (fun k => a k*x^k) u) (v : ℕ) (small : radiusCost A v*x < 1) :
    HasSum (fun k => divided a v k * x^k) (u * ∏ i ∈ range v, (1-(i:ℝ)*x)⁻¹) := by
  induction v with
  | zero => simpa [divided] using sa
  | succ v ih =>
    rw [cost_succ,add_mul] at small
    have hxv : 0≤(v:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx
    have hcx : 0≤radiusCost A v*x := mul_nonneg (cost_nonneg hA _) hx
    have small1 : radiusCost A v*x<1 := by linarith
    have small2 : (v:ℝ)*x<1 := by linarith
    have geom : HasSum (fun k : ℕ => (v:ℝ)^k*x^k) (1-(v:ℝ)*x)⁻¹ := by
      simpa only [←mul_pow] using hasSum_geometric_of_lt_one hxv small2
    have ng := summable_norm (a := fun k : ℕ => (v:ℝ)^k) (A := v)
      (fun k => by simp) (Nat.cast_nonneg v) hx small2
    simpa only [divided,prod_range_succ,mul_assoc] using series_convolution
      (summable_norm (divided_bound hA ha v) (cost_nonneg hA _) hx small1) ng (ih small1) geom

/-- A uniform remainder after keeping orders strictly below L, valid across profiles. -/
theorem remainder {a : ℕ → ℝ} {A x u : ℝ} (hA : 0 ≤ A) (ha : Bounded a A) (hx : 0 ≤ x)
    (small : A*x ≤ 1/2) (hs : HasSum (fun k => a k * x^k) u) (L : ℕ) :
    |u - ∑ k ∈ range L, a k * x^k| ≤ 2*(A*x)^L := by
  let q := A*x
  have q0 : 0 ≤ q := mul_nonneg hA hx
  have q1 : q < 1 := lt_of_le_of_lt small (by norm_num)
  have geo := summable_geometric_of_lt_one q0 q1
  have bound (i : ℕ) : ‖a (i+L)*x^(i+L)‖ ≤ q^L*q^i := by
    simpa [q,pow_add,mul_comm] using norm_term ha hx (i+L)
  have major := geo.mul_left (q^L)
  have ns := major.of_nonneg_of_le (fun i => norm_nonneg _) bound
  have part := hs.summable.sum_add_tsum_nat_add L
  rw [hs.tsum_eq] at part
  calc
    _ = ‖∑' i : ℕ, a (i+L)*x^(i+L)‖ := by rw [←part,Real.norm_eq_abs]; simp
    _ ≤ ∑' i : ℕ, ‖a (i+L)*x^(i+L)‖ := norm_tsum_le_tsum_norm ns
    _ ≤ ∑' i : ℕ, q^L*q^i := ns.tsum_le_tsum bound major
    _ = q^L*(1-q)⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one q0 q1]
    _ ≤ 2*q^L := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg q0 L)
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      change (2:ℝ)⁻¹ ≤ 1 - A*x
      linarith

end SeatingProfileSeries
end

section

open Finset Polynomial SeatingAffineGraph SeatingProfileSeries

namespace SeatingRationalProfiles

noncomputable def normalized (p : ℤ[X]) (u : ℕ) (j : ℕ) : ℝ :=
  if j ≤ u then (p.coeff (u-j) : ℝ) else 0

theorem series_normalized (p : ℤ[X]) (u : ℕ) (hd : p.natDegree ≤ u) {r : ℝ} (hr : r ≠ 0) :
    HasSum (fun k => normalized p u k * r⁻¹^k) (p.eval₂ (Int.castRingHom ℝ) r / r^u) := by
  have sum : (∑ k ∈ range (u+1), normalized p u k*r⁻¹^k) =
      p.eval₂ (Int.castRingHom ℝ) r / r^u := by
    rw [eval₂_eq_sum_range' _ (by omega : p.natDegree<u+1), Finset.sum_div]
    rw [←Finset.sum_range_reflect (fun i => (Int.castRingHom ℝ) (p.coeff i) * r^i / r^u) (u+1)]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ u := by simpa only [mem_range,Nat.lt_succ_iff] using hi
    simp only [normalized,if_pos hi',Nat.add_sub_cancel,Int.coe_castRingHom,inv_pow]
    rw [show r^u = r^(u-i)*r^i from by rw [←pow_add, Nat.sub_add_cancel hi']]
    field_simp
  rw [←sum]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp [normalized, show ¬k≤u by simp at hk; omega]

theorem characteristic_degree {V E : Type*} [Fintype V] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    (characteristic s t a T).natDegree ≤ Fintype.card V := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have h := coefficient_envelope T s t a j
  simpa [envelope,hj] using h

theorem normalized_bound {V E : Type*} [Fintype V] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    Bounded (normalized (characteristic s t a T) (Fintype.card V)) (T.card : ℝ) := by
  intro j
  by_cases hj : j ≤ Fintype.card V
  · simp only [normalized,if_pos hj]
    have h := codimension_bound s t a T j hj
    have h' : |((characteristic s t a T).coeff (Fintype.card V-j) : ℤ)| ≤ (T.card : ℤ)^j :=
      h.trans (by exact_mod_cast Nat.choose_le_pow T.card j)
    exact_mod_cast h'
  · simp [normalized,hj]

/-- A single bound, depending on the number of forbidden equations and the number of prescribed
vertices, controls the expansion error uniformly over the integer offsets and the modulus. -/
theorem profile_remainder {V E : Type*} [Fintype V] {n : ℕ} [NeZero n]
    (s t : E → V) (a : E → ℤ) (T : Finset E) (M : ℤ) (hM : 0≤M) (ha : ∀ i∈T, |a i| ≤ M)
    (lift : (2*(Fintype.card V:ℤ)+1)*M < (n:ℤ)) (v L : ℕ)
    (small : radiusCost (T.card : ℝ) v / n ≤ 1/2) :
    let b := divided (normalized (characteristic s t a T) (Fintype.card V)) v
    let x := (n:ℝ)⁻¹
    |((avoided (n := n) s t a T).card : ℝ) / (n:ℝ)^Fintype.card V *
        (∏ i ∈ range v, (1-(i:ℝ)*x)⁻¹) - ∑ j ∈ range L, b j*x^j|
      ≤ 2 * (radiusCost (T.card : ℝ) v / n)^L := by
  let p := characteristic s t a T
  let A : ℝ := T.card
  let u := Fintype.card V
  let x := (n:ℝ)⁻¹
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have nr : 0 ≤ x := by dsimp [x]; positivity
  have bnd := normalized_bound s t a T
  have start := series_normalized p u (characteristic_degree s t a T) hn
  have cast : p.eval₂ (Int.castRingHom ℝ) (n:ℝ) = ((avoided (n := n) s t a T).card : ℝ) := by
    have h := congrArg (Int.castRingHom ℝ) (eval_characteristic s t a T M hM ha lift)
    rw [Polynomial.eval,Polynomial.hom_eval₂] at h
    simpa [p] using h
  rw [cast] at start
  have small' : radiusCost A v*x ≤ 1/2 := by simpa only [A,x,div_eq_mul_inv] using small
  have series := divided_series (Nat.cast_nonneg T.card) bnd nr start v (lt_of_le_of_lt small' (by norm_num))
  simpa only [A,x,div_eq_mul_inv] using remainder (cost_nonneg (Nat.cast_nonneg T.card) v)
    (divided_bound (Nat.cast_nonneg T.card) bnd v) nr small' series L

end SeatingRationalProfiles
end

section

open Finset SeatingAffineGraph

namespace SeatingPlacement

structure Point (V : Type*) where
  coordinate : V
  offset : ℤ

def place {n : ℕ} {V : Type*} (f : V → ZMod n) (p : Point V) : ZMod n :=
  f p.coordinate + (p.offset : ZMod n)

structure Pattern (D V : Type*) where
  domain : D → Point V
  image : D → Point V
  moving : Finset D

variable {D V : Type*} (P : Pattern D V)

abbrev Distinct (D : Type*) := {p : D × D // p.1 ≠ p.2}
abbrev Event := (Distinct D ⊕ Distinct D) ⊕ ↥P.moving

def ends : Event P → Point V × Point V
  | .inl (.inl ij) => (P.domain ij.val.1, P.domain ij.val.2)
  | .inl (.inr ij) => (P.image ij.val.1, P.image ij.val.2)
  | .inr i => (P.domain i.val, P.image i.val)

def source (e : Event P) := (ends P e).1.coordinate
def target (e : Event P) := (ends P e).2.coordinate
def offset (e : Event P) := (ends P e).1.offset - (ends P e).2.offset

def Valid {n : ℕ} (f : V → ZMod n) : Prop :=
  Function.Injective (fun i => place f (P.domain i)) ∧
  Function.Injective (fun i => place f (P.image i)) ∧
  ∀ i ∈ P.moving, place f (P.domain i) ≠ place f (P.image i)

theorem hit_iff {n : ℕ} (f : V → ZMod n) (e : Event P) :
    f (target P e) - f (source P e) = (offset P e : ZMod n) ↔
      place f (ends P e).1 = place f (ends P e).2 := by
  simp only [target,source,offset,place,Int.cast_sub]
  constructor <;> intro h <;> linear_combination -h

theorem valid_iff {n : ℕ} (f : V → ZMod n) :
    Valid P f ↔ ∀ e : Event P, f (target P e)-f (source P e) ≠ (offset P e : ZMod n) := by
  constructor
  · rintro ⟨hd,hi,hm⟩ (e|i) he
    · rcases e with ij|ij
      · exact ij.property (hd ((hit_iff ..).mp he))
      · exact ij.property (hi ((hit_iff ..).mp he))
    · exact hm i.val i.property ((hit_iff ..).mp he)
  · intro avoids
    refine ⟨fun {i j} eq => ?_, fun {i j} eq => ?_, fun i h e => ?_⟩
    · by_contra h
      exact avoids (.inl (.inl ⟨(i,j),h⟩)) ((hit_iff ..).mpr eq)
    · by_contra h
      exact avoids (.inl (.inr ⟨(i,j),h⟩)) ((hit_iff ..).mpr eq)
    · exact avoids (.inr ⟨i,h⟩) ((hit_iff ..).mpr e)

noncomputable def placements {n : ℕ} [NeZero n] [Fintype V] : Finset (V → ZMod n) := by
  classical exact univ.filter (Valid P)

theorem placements_eq {n : ℕ} [NeZero n] [Fintype D] [Fintype V] :
    placements (n := n) P = by
      classical exact avoided (n := n) (source P) (target P) (offset P) univ := by
  classical
  ext f
  simp [placements,valid_iff]

lemma event_bound [Fintype D] : Nat.card (Event P) ≤ 2*Fintype.card D^2+Fintype.card D := by
  classical
  have h := Fintype.card_le_of_injective (@Subtype.val (D×D) (fun e => e.1≠e.2)) Subtype.val_injective
  have c := P.moving.card_le_univ
  simp only [Fintype.card_prod] at h
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe,Event,pow_two]
  change Fintype.card (Distinct D) ≤ Fintype.card D * Fintype.card D at h
  omega

lemma offset_bound {M : ℤ} (hd : ∀ i, (P.domain i).offset ∈ Set.Icc 0 M)
    (hi : ∀ i, (P.image i).offset ∈ Set.Icc 0 M) (e : Event P) : |offset P e| ≤ M := by
  have difference {x y : ℤ} (a : x ∈ Set.Icc 0 M) (b : y ∈ Set.Icc 0 M) : |x-y| ≤ M :=
    abs_le.mpr ⟨by linarith [a.1,b.2], by linarith [a.2,b.1]⟩
  obtain (ij|ij)|i := e
  · exact difference (hd ij.val.1) (hd ij.val.2)
  · exact difference (hi ij.val.1) (hi ij.val.2)
  · exact difference (hd i.val) (hi i.val)

end SeatingPlacement
end

section

open Finset

namespace SeatingPlacement

theorem extend_injections {D K : Type*} [Fintype D] [Fintype K] (s t : D → K)
    (hs : Function.Injective s) (ht : Function.Injective t) :
    ∃ p : Equiv.Perm K, ∀ i, p (s i) = t i := by
  classical
  let l := Equiv.ofInjective s hs
  let r := Equiv.ofInjective t ht
  let left := l.symm.trans r
  let right : {x : K // x ∉ Set.range s} ≃ {x : K // x ∉ Set.range t} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype_compl]
      rw [←Fintype.card_congr l, ←Fintype.card_congr r])
  refine ⟨Equiv.subtypeCongr left right, fun i => ?_⟩
  have hi : (l i).val=s i := rfl
  rw [←hi]
  change (Equiv.sumCompl (fun x => x∈Set.range t))
    ((Equiv.sumCongr left right) ((Equiv.sumCompl (fun x => x∈Set.range s)).symm (l i).val)) = _
  rw [Equiv.sumCompl_symm_apply_of_pos (l i).property]
  simp [left,r,l]

/-- Any injective matching between two named lists of d positions has (n−d)! extensions. -/
theorem matching_count {D K : Type*} [Fintype D] [Fintype K] [DecidableEq K] (s t : D → K)
    (hs : Function.Injective s) (ht : Function.Injective t) :
    (by classical exact (univ.filter fun p : Equiv.Perm K => ∀ i, p (s i) = t i).card) =
      (Fintype.card K - Fintype.card D).factorial := by
  classical
  obtain ⟨q,hq⟩ := extend_injections s t hs ht
  let B := univ.image s
  have nB : B.card=Fintype.card D := by simp [B,card_image_of_injective _ hs]
  have same : (univ.filter fun p : Equiv.Perm K => ∀ i, p (s i) = t i) =
      univ.filter fun p : Equiv.Perm K => ∀ x∈B, p x=q x := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (h i).trans (hq i).symm
    · intro h i
      exact (h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).trans (hq i)
  rw [same,SeatingObservationFibers.agreement,nB]

variable {D V : Type*} [Fintype D] [Fintype V] (P : Pattern D V)

noncomputable def matched {n : ℕ} [NeZero n] :
    Finset ((V → ZMod n) × Equiv.Perm (ZMod n)) := by
  classical
  exact (placements P ×ˢ univ).filter (fun z => ∀ i : D,
    z.2 (place z.1 (P.domain i)) = place z.1 (P.image i))

theorem matched_card {n : ℕ} [NeZero n] :
    (matched (n := n) P).card = (placements (n := n) P).card * (n-Fintype.card D).factorial := by
  classical
  have maps : ∀ z ∈ matched (n := n) P, z.1 ∈ placements P :=
    fun z hz => (mem_product.mp (mem_filter.mp hz).1).1
  rw [card_eq_sum_card_fiberwise (t := placements P) (f := Prod.fst) maps]
  calc
    _ = ∑ _f ∈ placements (n := n) P, (n-Fintype.card D).factorial := by
      apply sum_congr rfl
      intro f hf
      let perms := univ.filter (fun p : Equiv.Perm (ZMod n) =>
        ∀ i, p (place f (P.domain i)) = place f (P.image i))
      let emb : Equiv.Perm (ZMod n) ↪ ((V → ZMod n) × Equiv.Perm (ZMod n)) :=
        ⟨fun p => (f,p), fun _ _ eq => congrArg Prod.snd eq⟩
      have fiber : ((matched P).filter fun z => z.1=f) = perms.map emb := by
        ext z
        obtain ⟨g,p⟩ := z
        by_cases hg : g = f
        · subst g
          simp [matched,perms,hf]
          constructor
          · intro hp; exact ⟨p,hp,rfl⟩
          · rintro ⟨q,hq,eq⟩
            have e : q=p := congrArg Prod.snd eq
            simpa [←e] using hq
        · simp [matched,perms,hg]
          intro q _ eq
          exact hg (congrArg Prod.fst eq).symm
      rw [fiber,card_map]
      have ok := (mem_filter.mp hf).2
      have c := matching_count (fun i => place f (P.domain i)) (fun i => place f (P.image i)) ok.1 ok.2.1
      simpa [perms,ZMod.card] using c
    _ = _ := by simp

end SeatingPlacement
end

section

open Finset SeatingPlacement SeatingAffineGraph

namespace SeatingRods

variable {F R : Type*}

abbrev Index (F R : Type*) (length : R → ℕ) := F ⊕ (i : R) × Fin (length i + 1)
abbrev Coord (F R : Type*) := F ⊕ (R × Bool)

def domain (F : Type*) (length : R → ℕ) : Index F R length → Point (Coord F R)
  | .inl f => ⟨.inl f,0⟩
  | .inr ⟨i,j⟩ => ⟨.inr (i,false),j.val⟩

def imagePt (F : Type*) (length : R → ℕ) (sign : R → Bool) : Index F R length → Point (Coord F R)
  | .inl f => ⟨.inl f,0⟩
  | .inr ⟨i,j⟩ => ⟨.inr (i,true),if sign i then (j.val:ℤ) else (length i:ℤ)-j.val⟩

variable [Fintype F] [Fintype R]

noncomputable def pattern (F : Type*) [Fintype F] (length : R → ℕ) (sign : R → Bool) :
    Pattern (Index F R length) (Coord F R) where
  domain := domain F length
  image := imagePt F length sign
  moving := univ.filter (fun i => i.isRight = true)

omit [Fintype F] in
lemma total_ge (length : R → ℕ) (i : R) : length i ≤ ∑ j, length j :=
  single_le_sum (fun j _ => Nat.zero_le (length j)) (mem_univ i)

lemma index_card (length : R → ℕ) :
    Fintype.card (Index F R length) = Fintype.card F + (∑ i, length i) + Fintype.card R := by
  classical
  simp [Index,Fintype.card_sigma,sum_add_distrib,add_assoc]

lemma coord_card : Fintype.card (Coord F R) = Fintype.card F + 2 * Fintype.card R := by
  simp [Coord,Fintype.card_prod,mul_comm]

lemma all_offsets (length : R → ℕ) (sign : R → Bool) (e : Event (pattern F length sign)) :
    |offset (pattern F length sign) e| ≤ ((∑ i, length i : ℕ) : ℤ) := by
  apply offset_bound
  · rintro (f|⟨i,j⟩)
    · exact ⟨le_rfl,by positivity⟩
    · change 0 ≤ (j.val:ℤ) ∧ (j.val:ℤ) ≤ _
      exact ⟨by positivity,by exact_mod_cast (Nat.le_of_lt_succ j.isLt).trans (total_ge length i)⟩
  · rintro (f|⟨i,j⟩)
    · exact ⟨le_rfl,by positivity⟩
    · change (if sign i then (j.val:ℤ) else (length i:ℤ)-j.val) ∈ Set.Icc _ _
      have h := total_ge length i
      have h' := j.isLt
      cases sign i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Set.mem_Icc] <;> omega

omit [Fintype F] [Fintype R] in
private theorem injective_domain (length : R → ℕ) :
    Function.Injective (domain F length) := by
  rintro (f|⟨i,j⟩) (g|⟨k,l⟩) eq
  · congr 1; exact Sum.inl.inj (congrArg Point.coordinate eq)
  · have h := congrArg Point.coordinate eq; simp [domain] at h
  · have h := congrArg Point.coordinate eq; simp [domain] at h
  · have r : i=k := congrArg Prod.fst (Sum.inr.inj (congrArg Point.coordinate eq))
    subst k
    have e : (j.val:ℤ) = l.val := congrArg Point.offset eq
    have same : j=l := Fin.ext (by exact_mod_cast e)
    subst l; rfl

omit [Fintype F] [Fintype R] in
private theorem injective_image (length : R → ℕ) (sign : R → Bool) :
    Function.Injective (imagePt F length sign) := by
  rintro (f|⟨i,j⟩) (g|⟨k,l⟩) eq
  · congr 1; exact Sum.inl.inj (congrArg Point.coordinate eq)
  · have h := congrArg Point.coordinate eq; simp [imagePt] at h
  · have h := congrArg Point.coordinate eq; simp [imagePt] at h
  · have r : i=k := congrArg Prod.fst (Sum.inr.inj (congrArg Point.coordinate eq))
    subst k
    have e := congrArg Point.offset eq
    change (if sign i then (j.val:ℤ) else (length i:ℤ)-j.val) =
      (if sign i then (l.val:ℤ) else (length i:ℤ)-l.val) at e
    have same : j=l := Fin.ext (by cases hb : sign i <;> simp [hb] at e <;> omega)
    subst l; rfl

theorem proper (length : R → ℕ) (sign : R → Bool) (e : Event (pattern F length sign)) :
    source (pattern F length sign) e ≠ target (pattern F length sign) e ∨
      offset (pattern F length sign) e ≠ 0 := by
  obtain (ij|ij)|i := e
  · by_contra! h
    have same : domain F length ij.val.1 = domain F length ij.val.2 := by
      cases h1 : domain F length ij.val.1 with | mk x a =>
        cases h2 : domain F length ij.val.2 with | mk y b =>
          change (domain F length ij.val.1).coordinate = (domain F length ij.val.2).coordinate ∧
            (domain F length ij.val.1).offset - (domain F length ij.val.2).offset=0 at h
          simpa [h1,h2,sub_eq_zero] using h
    exact ij.property (injective_domain length same)
  · by_contra! h
    have same : imagePt F length sign ij.val.1 = imagePt F length sign ij.val.2 := by
      cases h1 : imagePt F length sign ij.val.1 with | mk x a =>
        cases h2 : imagePt F length sign ij.val.2 with | mk y b =>
          change (imagePt F length sign ij.val.1).coordinate = (imagePt F length sign ij.val.2).coordinate ∧
            (imagePt F length sign ij.val.1).offset - (imagePt F length sign ij.val.2).offset=0 at h
          simpa [h1,h2,sub_eq_zero] using h
    exact ij.property (injective_image length sign same)
  · left
    obtain ⟨i,hi⟩ := i
    obtain f|⟨r,j⟩ := i
    · simp [pattern] at hi
    · simp [source,target,ends,pattern,domain,imagePt]

end SeatingRods
end

section

open Finset Polynomial SeatingPlacement SeatingAffineGraph SeatingProfileSeries SeatingRationalProfiles

namespace SeatingPlacement

theorem falling_ratio {n : ℕ} (hn : n ≠ 0) (v : ℕ) (hv : v≤n) :
    (n:ℝ)^v * (n-v).factorial / n.factorial = ∏ i ∈ range v, (1-(i:ℝ)*(n:ℝ)⁻¹)⁻¹ := by
  have fn : (n.factorial:ℝ) ≠ 0 := by positivity
  have rn : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  induction v with
  | zero => simp [fn]
  | succ v ih =>
    have hl : v<n := by omega
    have diff : (n:ℝ) - v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
    have fact : ((n-v).factorial:ℝ) = ((n:ℝ)-v)*(n-(v+1)).factorial := by
      have sub : n-v=(n-(v+1))+1 := by omega
      rw [sub, Nat.factorial_succ, Nat.cast_mul]
      congr 1
      rw [←sub,Nat.cast_sub (by omega)]
    rw [prod_range_succ,←ih hl.le,fact,pow_succ]
    field_simp [rn,fn,diff]

variable {D V : Type*} [Fintype D] [Fintype V] (P : Pattern D V)

noncomputable def polynomial : ℤ[X] := by
  classical exact characteristic (source P) (target P) (offset P) univ

noncomputable def jet (j : ℕ) : ℝ := divided (normalized (polynomial P) (Fintype.card V)) (Fintype.card D) j

noncomputable def cost : ℝ := radiusCost (Nat.card (Event P) : ℝ) (Fintype.card D)

omit [Fintype V] in
theorem cost_bound : cost P ≤ 3*(Fintype.card D:ℝ)^2 + Fintype.card D := by
  have h := SeatingProfileSeries.cost_bound (Nat.card (Event P):ℝ) (Fintype.card D)
  have b : (Nat.card (Event P):ℝ) ≤ 2*(Fintype.card D:ℝ)^2+Fintype.card D := by
    exact_mod_cast event_bound P
  unfold cost
  linarith

theorem match_remainder {n : ℕ} [NeZero n] (hv : Fintype.card D ≤ n)
    (M : ℤ) (hM : 0 ≤ M) (ha : ∀ e, |offset P e| ≤ M)
    (hn : (2*(Fintype.card V:ℤ)+1)*M < (n:ℤ)) (L : ℕ)
    (small : cost P / n ≤ 1/2) :
    |((matched (n := n) P).card:ℝ) / n.factorial * ((n:ℝ)^(Fintype.card D)/(n:ℝ)^(Fintype.card V)) -
        ∑ j ∈ range L, jet P j * (n:ℝ)⁻¹^j| ≤ 2*(cost P/n)^L := by
  classical
  have c : cost P = radiusCost ((univ : Finset (Event P)).card : ℝ) (Fintype.card D) := by
    simp [cost, Nat.card_eq_fintype_card]
  have exp := profile_remainder (n:=n) (source P) (target P) (offset P) univ M hM
    (fun e _ => ha e) hn (Fintype.card D) L (c ▸ small)
  rw [matched_card,Nat.cast_mul,placements_eq]
  have normeq (z : ℝ) : z*(n-Fintype.card D).factorial/n.factorial *
      ((n:ℝ)^(Fintype.card D)/(n:ℝ)^(Fintype.card V)) =
      z/(n:ℝ)^(Fintype.card V) * ∏ i ∈ range (Fintype.card D), (1-(i:ℝ)*(n:ℝ)⁻¹)⁻¹ := by
    rw [←falling_ratio (NeZero.ne n) _ hv]; ring
  rw [normeq,c]
  exact exp

end SeatingPlacement
end

end

section
section

open Finset Filter Polynomial SeatingAffineGraph

namespace SeatingCanonicalPlanes

abbrev Plane (V : Type*) := V × V × ℤ
def left {V : Type*} (h : Plane V) := h.1
def right {V : Type*} (h : Plane V) := h.2.1
def bias {V : Type*} (h : Plane V) := h.2.2

def canon {V : Type*} [LinearOrder V] (x y : V) (a : ℤ) : Plane V :=
  if x≤y then (x,y,a) else (y,x,-a)

def planes {V E : Type*} [LinearOrder V] (s t : E → V) (a : E → ℤ) (T : Finset E) : Finset (Plane V) :=
  (T.filter (fun i => s i≠t i)).image (fun i => canon (s i) (t i) (a i))

lemma mem_planes {V E : Type*} [LinearOrder V] (s t : E → V) (a : E → ℤ) (T : Finset E) (h : Plane V) :
    h∈planes s t a T ↔ ∃ i∈T, s i≠t i ∧ canon (s i) (t i) (a i)=h := by
  simp only [planes,mem_image,mem_filter]; aesop

lemma sorted {V E : Type*} [LinearOrder V] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    ∀ h∈planes s t a T, left h<right h := by
  rintro _ h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have diff := (mem_filter.mp hi).2
  by_cases le : s i≤t i <;> simp [canon,le,left,right,lt_of_le_of_ne,lt_of_not_ge,diff]

lemma canon_hit {V : Type*} [LinearOrder V] {n : ℕ} (f : V → ZMod n) (x y : V) (a : ℤ) :
    f (right (canon x y a))-f (left (canon x y a))=(bias (canon x y a):ZMod n) ↔ f y-f x=(a:ZMod n) := by
  by_cases h : x≤y
  · simp [canon,h,left,right,bias]
  · simp only [canon,if_neg h,left,right,bias,Int.cast_neg]
    constructor <;> intro eq <;> linear_combination -eq

/-- Remove repeated, reversed and identically impossible equations without changing the
actual characteristic polynomial. A zero self-loop is excluded by the properness premise. -/
theorem polynomial_eq {V E : Type*} [Fintype V] [LinearOrder V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (proper : ∀ i∈T,s i≠t i ∨ a i≠0) :
    characteristic s t a T = characteristic left right bias (planes s t a T) := by
  classical
  let M := ∑ i∈T,(a i).natAbs
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a T,eventual_eval left right bias (planes s t a T),eventually_ge_atTop M]
    with n h1 h2 hn
  rw [h1,h2]
  suffices eq : avoided (n:=n+1) s t a T=avoided left right bias (planes s t a T) by rw [eq]
  ext f; rw [mem_avoided,mem_avoided]
  constructor
  · intro original z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (canon_hit f _ _ _).not.mpr (original _ (mem_filter.mp hi).1)
  · intro reduced i hi
    by_cases diff : s i=t i
    · have nz := (proper i hi).resolve_left (not_not.mpr diff)
      have size : (a i).natAbs≤M := single_le_sum (fun j _ => Nat.zero_le (a j).natAbs) hi
      have free : (a i:ZMod (n+1))≠0 := by
        intro hz
        have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
        apply nz (Int.eq_zero_of_abs_lt_dvd dv ?_)
        rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_succ_of_le (size.trans hn)
      simpa only [diff,sub_self] using free.symm
    · apply (canon_hit f _ _ _).not.mp
      exact reduced _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,diff⟩,rfl⟩)

lemma restriction_proper {V : Type*} [LinearOrder V] (h g : Plane V)
    (sh : left h<right h) (sg : left g<right g) (ne : g≠h) :
    replace (left h) (right h) sh.ne (left g) ≠ replace (left h) (right h) sh.ne (right g) ∨
      restricted (right h) (bias h) left right bias g ≠ 0 := by
  obtain ⟨x,y,d⟩ := h; obtain ⟨u,v,a⟩ := g
  change x<y at sh; change u<v at sg
  change replace x y sh.ne u ≠ replace x y sh.ne v ∨ a-shift y d v + shift y d u ≠ 0
  by_contra! bad
  have eq := congrArg Subtype.val bad.1
  have off := bad.2
  by_cases eu : u=y <;> by_cases ev : v=y
  · exact sg.ne (eu.trans ev.symm)
  · simp only [replace,dif_pos eu,dif_neg ev] at eq
    exact (not_lt_of_ge sh.le) (eu ▸ eq.symm ▸ sg)
  · simp only [replace,dif_neg eu,dif_pos ev] at eq
    simp only [shift,if_pos ev,if_neg eu,add_zero,sub_eq_zero] at off
    exact ne (by simp [eq,ev,off])
  · simp only [replace,dif_neg eu,dif_neg ev] at eq
    exact sg.ne eq

/-- The first subleading coefficient is minus the number of distinct affine hyperplanes. -/
theorem codim_one {V : Type*} [Fintype V] [LinearOrder V] (T : Finset (Plane V))
    (ordered : ∀ h∈T,left h<right h) (hV : 0<Fintype.card V) :
    (characteristic left right bias T).coeff (Fintype.card V-1) = -(T.card:ℤ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [characteristic_empty,Polynomial.coeff_X_pow,show Fintype.card V-1≠Fintype.card V by omega]
  | @insert h T fresh ih =>
    have sh := ordered h (mem_insert_self ..)
    have ordT := fun g (hg : g∈T) => ordered g (mem_insert_of_mem hg)
    have main := ih ordT
    rw [characteristic_deletion left right bias T h sh.ne,coeff_sub,main,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    let W := {u : V // u≠right h}
    have sz : Fintype.card W=Fintype.card V-1 := by simp [W,Fintype.card_subtype_compl]
    have res := top_coefficient (replace (left h) (right h) sh.ne ∘ left)
      (replace (left h) (right h) sh.ne ∘ right) (restricted (right h) (bias h) left right bias) T
      (fun g hg => restriction_proper h g sh (ordT g hg) (fun e => fresh (e ▸ hg)))
    rw [show Fintype.card V-1=Fintype.card W from sz.symm,res]; ring

end SeatingCanonicalPlanes
end

section

open Finset SeatingProfileSeries

namespace SeatingDenominatorJets

noncomputable def first (v : ℝ) := v*(v-1)/2
noncomputable def second (v : ℝ) := v*(v-1)*(v+1)*(3*v-2)/24
noncomputable def third (v : ℝ) := v^2*(v-1)^2*(v+1)*(v+2)/48

/-- The normalized falling-factorial denominator acts explicitly on the first four
coefficients of an arbitrary numerator, with no assumption on the number of vertices. -/
theorem three (a : ℕ → ℝ) (v : ℕ) :
    divided a v 0=a 0 ∧ divided a v 1=a 1+first v*a 0 ∧
    divided a v 2=a 2+first v*a 1+second v*a 0 ∧
    divided a v 3=a 3+first v*a 2+second v*a 1+third v*a 0 := by
  induction v with
  | zero => simp [divided,first,second,third]
  | succ v ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    refine ⟨?_,?_,?_,?_⟩ <;>
      norm_num [divided,SeatingProfileSeries.convolution,Finset.sum_range_succ,h0,h1,h2,h3,first,second,third] <;> ring

end SeatingDenominatorJets
end

section

open Finset SeatingRods SeatingCanonicalPlanes

namespace SeatingUnitPlanes

abbrev Seat (r k : ℕ) := Coord (Fin r) (Fin k)
abbrev Pair (m : ℕ) := {a : Fin m × Fin m // a.1<a.2}
abbrev Link (r k : ℕ) := Fin r × Fin k × Bool × Fin 2
abbrev Same (k : ℕ) := Pair k × Bool × Fin 3
abbrev Own {k : ℕ} (s : Fin k → Bool) := (i : Fin k) × Fin (if s i then 1 else 2)
abbrev Key (r k : ℕ) (s : Fin k → Bool) := (Pair r ⊕ Link r k) ⊕ (Same k ⊕ Own s)

def number {r k : ℕ} : Seat r k → ℕ
  | .inl i => i.val
  | .inr (i,b) => r+2*i.val+b.toNat

lemma number_inj {r k : ℕ} : Function.Injective (@number r k) := by
  rintro (i|⟨i,b⟩) (j|⟨j,e⟩) eq
  · exact congrArg Sum.inl (Fin.ext eq)
  · change i.val=r+2*j.val+e.toNat at eq; have := i.isLt; omega
  · change r+2*i.val+b.toNat=j.val at eq; have := j.isLt; omega
  · change r+2*i.val+b.toNat=r+2*j.val+e.toNat at eq
    cases b <;> cases e <;> simp [Bool.toNat] at eq <;> first | exact congrArg (fun h => Sum.inr (h,_)) (Fin.ext eq) | omega

abbrev seatOrder (r k : ℕ) : LinearOrder (Seat r k) := LinearOrder.lift' number number_inj

def encode {r k : ℕ} (s : Fin k → Bool) : Key r k s → Plane (Seat r k)
  | .inl (.inl p) => (.inl p.val.1,.inl p.val.2,0)
  | .inl (.inr (i,j,b,t)) => (.inl i,.inr (j,b),-(t.val:ℤ))
  | .inr (.inl (p,b,t)) => (.inr (p.val.1,b),.inr (p.val.2,b),(t.val:ℤ)-1)
  | .inr (.inr ⟨i,t⟩) => (.inr (i,false),.inr (i,true),if s i then 0 else 2*(t.val:ℤ)-1)

lemma increasing {r k : ℕ} (s : Fin k → Bool) (a : Key r k s) :
    number (left (encode s a)) < number (right (encode s a)) := by
  rcases a with (p|⟨i,j,b,t⟩)|(⟨p,b,t⟩|⟨i,t⟩)
  · exact p.property
  · change i.val<r+2*j.val+b.toNat; have := i.isLt; omega
  · change r+2*p.val.1.val+b.toNat<r+2*p.val.2.val+b.toNat
    have e : p.val.1.val<p.val.2.val := p.property; omega
  · simp [encode,number,left,right,Bool.toNat]

private lemma self_eq {k : ℕ} (s : Fin k → Bool) (i : Fin k) (t u : Fin (if s i then 1 else 2))
    (h : (if s i then (0:ℤ) else 2*(t.val:ℤ)-1)=(if s i then 0 else 2*(u.val:ℤ)-1)) : t=u := by
  apply Fin.ext
  by_cases e : s i=true
  · have ht := t.isLt; have hu := u.isLt; simp [e] at ht hu; omega
  · simp [e] at h; omega

lemma injective {r k : ℕ} (s : Fin k → Bool) : Function.Injective (encode (r:=r) s) := by
  rintro ((p|⟨i,j,b,t⟩)|(⟨p,b,t⟩|⟨i,t⟩)) ((q|⟨i',j',b',t'⟩)|(⟨q,b',t'⟩|⟨i',t'⟩)) h <;>
    simp only [encode,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      and_self, false_and, and_false, and_true, neg_inj,sub_left_inj,Int.natCast_inj] at h ⊢
  all_goals try contradiction
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · exact ⟨h.1,h.2.1.1,h.2.1.2,Fin.ext h.2.2⟩
  · obtain ⟨⟨a,bb⟩,⟨c,_⟩,ht⟩ := h
    exact ⟨Subtype.ext (Prod.ext a c),bb,Fin.ext ht⟩
  · obtain ⟨⟨a,bb⟩,⟨c,dd⟩,_⟩ := h
    exact False.elim (p.property.ne (a.trans c.symm))
  · obtain ⟨⟨a,bb⟩,⟨c,dd⟩,_⟩ := h
    exact False.elim (q.property.ne (a.symm.trans c))
  · obtain ⟨eq,_,rest⟩ := h
    subst i'; exact Sigma.ext rfl (heq_of_eq (self_eq s i t t' rest))

private def pairEquiv (m : ℕ) : Pair m ≃ ((j : Fin m) × Fin j.val) where
  toFun p := ⟨p.val.2,⟨p.val.1.val,p.property⟩⟩
  invFun p := ⟨(⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1),p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_pair (m : ℕ) : Fintype.card (Pair m)=m.choose 2 := by
  rw [Fintype.card_congr (pairEquiv m),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,Nat.choose_succ_succ, Nat.choose_one_right]
    simpa [Nat.add_comm] using congrArg (fun z => z+m) ih

lemma card_keys {r k : ℕ} (s : Fin k → Bool) : Fintype.card (Key r k s) =
    r.choose 2+4*r*k+6*k.choose 2+k+(univ.filter (fun i => s i=false)).card := by
  classical
  have own : Fintype.card (Own s) = k+(univ.filter (fun i => s i=false)).card := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have val (i : Fin k) : (if s i then 1 else 2 : ℕ)=1+(if s i=false then 1 else 0) := by cases s i <;> decide
    simp_rw [val]; simp [sum_add_distrib]
  simp only [Key,Link,Same,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,card_pair,own]
  ring

end SeatingUnitPlanes
end
section

open Finset SeatingAffineGraph
open scoped Classical

namespace SeatingRankSupport

variable {V E : Type*} [Fintype V] [Fintype E]

noncomputable def touched (s t : E → V) : Finset V := univ.image s ∪ univ.image t

omit [Fintype V] in
private lemma companion (s t : E → V) (ne : ∀ e,s e≠t e) {x : V} (hx : x∈touched s t) :
    ∃ y : V,y≠x ∧ cls s t y=cls s t x := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact ⟨t e,(ne e).symm,(same_component s t e).symm⟩
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact ⟨s e,ne e,same_component s t e⟩

/-- A difference graph of rank h without self-loops involves at most 2h coordinates.
This is uniform over parallel edges and does not require acyclicity. -/
theorem touched_bound (s t : E → V) (ne : ∀ e,s e≠t e) :
    (touched s t).card ≤ 2*(Fintype.card V-Nat.card (Component s t)) := by
  classical
  let C := Component s t
  let : Fintype C := Fintype.ofFinite C
  let all (z : C) := univ.filter (fun x : V => cls s t x=z)
  let used (z : C) := (touched s t).filter (fun x => cls s t x=z)
  have each (z : C) : (used z).card+2 ≤ 2*(all z).card := by
    obtain ⟨v,eq⟩ := Quot.exists_rep z
    have one : v∈all z := mem_filter.mpr ⟨mem_univ _,eq⟩
    rcases (used z).eq_empty_or_nonempty with empty|⟨x,hx⟩
    · have pos := card_pos.mpr ⟨v,one⟩; simp only [empty,card_empty,zero_add]; omega
    · have xA : x∈all z := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      obtain ⟨y,diff,eqy⟩ := companion s t ne ((mem_filter.mp hx).1)
      have yA : y∈all z := mem_filter.mpr ⟨mem_univ _,eqy.trans (mem_filter.mp hx).2⟩
      have pair := one_lt_card.mpr ⟨y,yA,x,xA,diff⟩
      have sub : used z⊆all z := fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have lim := card_le_card sub; omega
  have e1 := card_eq_sum_card_fiberwise (s:=touched s t) (t:=(univ : Finset C)) (f:=cls s t) (fun _ _ => mem_univ _)
  have e2 := card_eq_sum_card_fiberwise (s:=(univ : Finset V)) (t:=(univ : Finset C)) (f:=cls s t) (fun _ _ => mem_univ _)
  have lim := sum_le_sum (s:=(univ : Finset C)) (fun z _ => each z)
  change (touched s t).card=∑ z : C,(used z).card at e1
  change (univ : Finset V).card=∑ z : C,(all z).card at e2
  rw [sum_add_distrib,←e1,←mul_sum,←e2] at lim
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at lim
  change (touched s t).card≤2*(Fintype.card V-Nat.card C)
  rw [Nat.card_eq_fintype_card]; omega

/-- A consistent subsystem of a proper arrangement has no active self-loops. -/
theorem consistent_bound (s t : E → V) (a : E → ℤ) (properP : ∀ e,s e≠t e ∨ a e≠0)
    (base : Solution s t a) : (touched s t).card ≤ 2*(Fintype.card V-Nat.card (Component s t)) := by
  apply touched_bound
  intro e eq
  have b := base.property e
  rw [eq,sub_self] at b
  exact (properP e).resolve_left (not_not.mpr eq) b.symm

end SeatingRankSupport
end

section

open Finset Polynomial SeatingAffineGraph SeatingRationalProfiles SeatingRankSupport
open scoped Classical

namespace SeatingLocalSupports

variable {V E O : Type*} [Fintype V]

noncomputable def summand (s t : E → V) (a : E → ℤ) (Q : Finset E) (h : ℕ) : ℝ :=
  if h≤Fintype.card V ∧ Nonempty (Solution (subSrc s Q) (subSrc t Q) (subOff a Q)) ∧
      Nat.card (Component (subSrc s Q) (subSrc t Q))=Fintype.card V-h then (-1:ℝ)^Q.card else 0

/-- Expand the normalized numerator coefficient over the consistent edge subsets of rank h. -/
lemma sum_rank (s t : E → V) (a : E → ℤ) (T : Finset E) (h : ℕ) :
    normalized (characteristic s t a T) (Fintype.card V) h = ∑ Q∈T.powerset,summand s t a Q h := by
  classical
  by_cases low : h≤Fintype.card V
  · rw [normalized,if_pos low,characteristic,finsetSum_coeff,Int.cast_sum]
    apply sum_congr rfl; intro Q _
    by_cases ok : Nonempty (Solution (subSrc s Q) (subSrc t Q) (subOff a Q))
    · by_cases rank : Nat.card (Component (subSrc s Q) (subSrc t Q))=Fintype.card V-h
      · rw [if_pos ok,coeff_C_mul_X_pow]; simp [summand,low,ok,rank]
      · rw [if_pos ok,coeff_C_mul_X_pow]; simp [summand,low,ok,rank,Ne.symm rank]
    · simp [summand,ok]
  · simp [normalized,low,summand]

noncomputable def support (owner : V → Option O) (s t : E → V) (Q : Finset E) : Finset O :=
  (touched (subSrc s Q) (subSrc t Q)).biUnion (fun v => (owner v).toFinset)

lemma support_le (owner : V → Option O) (s t : E → V) (Q : Finset E) :
    (support owner s t Q).card≤(touched (subSrc s Q) (subSrc t Q)).card := by
  have small (v : V) : (owner v).toFinset.card≤1 := by cases owner v <;> simp
  simpa only [support,mul_one] using card_biUnion_le_card_mul (touched (subSrc s Q) (subSrc t Q))
    (fun v => (owner v).toFinset) 1 (fun v _ => small v)

theorem size_of_nonzero (owner : V → Option O) (s t : E → V) (a : E → ℤ) (Q : Finset E) (h : ℕ)
    (properP : ∀ e∈Q,s e≠t e ∨ a e≠0) (nz : summand s t a Q h≠0) : (support owner s t Q).card≤2*h := by
  unfold summand at nz
  split at nz
  · rename_i cond
    obtain ⟨low,⟨base⟩,rank⟩ := cond
    have lim := consistent_bound (subSrc s Q) (subSrc t Q) (subOff a Q) (fun e => properP e.val e.property) base
    rw [rank, Nat.sub_sub_self low] at lim
    exact (support_le owner s t Q).trans lim
  · contradiction

noncomputable def gated (owner : V → Option O) (s t : E → V) (T : Finset E) (U : Finset O) :=
  T.filter (fun e => (owner (s e)).toFinset⊆U ∧ (owner (t e)).toFinset⊆U)

omit [Fintype V] in
lemma support_subset (owner : V → Option O) (s t : E → V) (Q : Finset E) (U : Finset O) :
    support owner s t Q⊆U ↔ ∀ e∈Q,(owner (s e)).toFinset⊆U ∧ (owner (t e)).toFinset⊆U := by
  classical
  rw [support,biUnion_subset]
  simp only [touched,forall_mem_union,Finset.forall_mem_image,mem_univ,true_implies,subSrc,Subtype.forall]
  constructor
  · rintro ⟨a,b⟩ e he; exact ⟨a e he,b e he⟩
  · intro h; exact ⟨fun e he => (h e he).1,fun e he => (h e he).2⟩

lemma gated_powerset (owner : V → Option O) (s t : E → V) (T : Finset E) (U : Finset O) :
    (gated owner s t T U).powerset=T.powerset.filter (fun Q => support owner s t Q⊆U) := by
  classical
  ext Q; simp only [mem_powerset,mem_filter,support_subset,gated]
  constructor
  · intro sub; exact ⟨fun e he => (mem_filter.mp (sub he)).1,fun e he => (mem_filter.mp (sub he)).2⟩
  · rintro ⟨sub,allowed⟩ e he; exact mem_filter.mpr ⟨sub he,allowed e he⟩

noncomputable def exact (owner : V → Option O) (s t : E → V) (a : E → ℤ) (T : Finset E) (h : ℕ) (U : Finset O) : ℝ :=
  ∑ Q∈T.powerset, if support owner s t Q=U then summand s t a Q h else 0

/-- For every subset of the optional labels, the rank-h coefficient is the sum of terms
supported on at most 2h labels. This is the finite support principle for interpolation. -/
theorem local_expansion (owner : V → Option O) (s t : E → V) (a : E → ℤ) (T : Finset E) (U : Finset O) (h : ℕ)
    (properP : ∀ e∈T,s e≠t e ∨ a e≠0) :
    normalized (characteristic s t a (gated owner s t T U)) (Fintype.card V) h =
      ∑ Z∈U.powerset.filter (fun Z => Z.card≤2*h),exact owner s t a T h Z := by
  classical
  rw [sum_rank,gated_powerset,sum_filter]
  unfold exact; rw [sum_comm]
  apply sum_congr rfl; intro Q hQ
  by_cases nz : summand s t a Q h=0
  · simp [nz]
  · have bound := size_of_nonzero owner s t a Q h (fun e he => properP e ((mem_powerset.mp hQ) he)) nz
    by_cases sub : support owner s t Q⊆U <;> simp [sub,bound]

end SeatingLocalSupports
end

section

open Finset SeatingLocalSupports SeatingAffineGraph SeatingRationalProfiles
open scoped Classical

namespace SeatingSubsetDifferences

variable {O : Type*} [DecidableEq O]

noncomputable def difference (f : Finset O → ℝ) (U : Finset O) := ∑ X∈U.powerset,(-1:ℝ)^(U.card-X.card)*f X

private lemma complement_sum (S U : Finset O) (su : S⊆U) :
    (∑ X∈U.powerset,if S⊆X then (-1:ℝ)^(U.card-X.card) else 0)=if S=U then 1 else 0 := by
  classical
  rw [←sum_filter]
  have reindex : (∑ X∈U.powerset.filter (fun X => S⊆X),(-1:ℝ)^(U.card-X.card))=
      ∑ Y∈(U\S).powerset,(-1:ℝ)^Y.card := by
    apply sum_bij' (fun X _ => U\X) (fun Y _ => U\Y)
    · intro X hX
      exact mem_powerset.mpr (sdiff_subset_sdiff_right U (mem_filter.mp hX).2)
    · intro Y hY
      have sub := mem_powerset.mp hY
      apply mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
      intro x hx
      exact mem_sdiff.mpr ⟨su hx,fun hy => (mem_sdiff.mp (sub hy)).2 hx⟩
    · intro X hX; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hX).1)
    · intro Y hY; exact Finset.sdiff_sdiff_eq_self ((mem_powerset.mp hY).trans sdiff_subset)
    · intro X hX; rw [card_sdiff_of_subset (mem_powerset.mp (mem_filter.mp hX).1)]
  rw [reindex]
  have all := Finset.sum_powerset_neg_one_pow_card (x:=U\S)
  by_cases eq : S=U
  · subst S; simp
  · have ne : U\S≠∅ := fun e => eq (Finset.Subset.antisymm su (Finset.sdiff_eq_empty_iff_subset.mp e))
    rw [if_neg eq,if_neg ne] at *
    exact_mod_cast all

/-- Boolean-lattice inversion recovers the contribution with exactly the chosen support. -/
theorem invert (w : Finset O → ℝ) (U : Finset O) : difference (fun X => ∑ S∈X.powerset,w S) U=w U := by
  unfold difference
  have extend (X : Finset O) (hx : X∈U.powerset) : (∑ S∈X.powerset,w S) =
      ∑ S∈U.powerset, if S⊆X then w S else 0 := by
    rw [←sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext S; simp only [mem_powerset,mem_filter]; exact ⟨fun h => ⟨h.trans (mem_powerset.mp hx),h⟩,And.right⟩
  calc
    _ = ∑ X∈U.powerset, ∑ S∈U.powerset,(if S⊆X then (-1:ℝ)^(U.card-X.card) else 0)*w S := by
      apply sum_congr rfl; intro X hx; dsimp only; rw [extend X hx,mul_sum]
      apply sum_congr rfl; intro S _; split <;> simp_all
    _ = ∑ S∈U.powerset,(if S=U then (1:ℝ) else 0)*w S := by
      rw [sum_comm]; apply sum_congr rfl; intro S hS; rw [←sum_mul,complement_sum S U (mem_powerset.mp hS)]
    _ = _ := by simp [ite_mul]

variable {V E : Type*} [Fintype V]

/-- The finite differences of the normalized numerator vanish beyond 2h optional objects.
For each smaller support the same inversion calculates the coefficient from subprofiles. -/
theorem extract (owner : V → Option O) (s t : E → V) (a : E → ℤ) (T : Finset E) (h : ℕ)
    (properP : ∀ e∈T,s e≠t e ∨ a e≠0) (U : Finset O) :
    difference (fun X => normalized (characteristic s t a (gated owner s t T X)) (Fintype.card V) h) U=
      if U.card≤2*h then exact owner s t a T h U else 0 := by
  let w (Z : Finset O) := if Z.card≤2*h then exact owner s t a T h Z else 0
  have eq (X : Finset O) : normalized (characteristic s t a (gated owner s t T X)) (Fintype.card V) h =
      ∑ Z∈X.powerset,w Z := by rw [local_expansion owner s t a T X h properP,sum_filter]
  simp_rw [eq]
  exact invert w U

end SeatingSubsetDifferences
end

section

open Finset Polynomial Filter SeatingAffineGraph SeatingRationalProfiles
open scoped Classical

namespace SeatingIsolatedCoordinates

variable {V W E : Type*} [Fintype V] [Fintype W]

noncomputable def split (e : V ↪ W) (A : Type*) : (W → A) ≃ (V → A) × ({w : W // w∉Set.range e} → A) where
  toFun f := (fun v => f (e v),fun w => f w.val)
  invFun p w := if h : w∈Set.range e then p.1 h.choose else p.2 ⟨w,h⟩
  left_inv f := by
    funext w
    change (if h : w∈Set.range e then f (e h.choose) else f w)=f w
    split
    · rename_i h; exact congrArg f h.choose_spec
    · rfl
  right_inv := by
    rintro ⟨f,g⟩; apply Prod.ext
    · funext v; simp only [dif_pos (Set.mem_range_self v)]; congr; apply e.injective; exact (Set.mem_range_self v).choose_spec
    · funext w; simp only [dif_neg w.property]

noncomputable def avoidedEquiv (e : V ↪ W) (s t : E → V) (a : E → ℤ) (T : Finset E) {n : ℕ} [NeZero n] :
    ↥(avoided (n:=n) (e ∘ s) (e ∘ t) a T) ≃ ↥(avoided (n:=n) s t a T) × ({w : W // w∉Set.range e} → ZMod n) where
  toFun f := (⟨(split e (ZMod n) f.val).1,(mem_avoided ..).mpr ((mem_avoided (e ∘ s) (e ∘ t) a T f.val).mp f.property)⟩,
    (split e (ZMod n) f.val).2)
  invFun p := ⟨(split e (ZMod n)).symm (p.1.val,p.2),by
    apply (mem_avoided ..).mpr
    have inv := (split e (ZMod n)).apply_symm_apply (p.1.val,p.2)
    have eq (v : V) : ((split e (ZMod n)).symm (p.1.val,p.2)) (e v)=p.1.val v :=
      congrArg (fun z => z.1 v) inv
    intro i hi; simpa only [Function.comp_apply,eq] using (mem_avoided ..).mp p.1.property i hi⟩
  left_inv f := Subtype.ext ((split e (ZMod n)).symm_apply_apply _)
  right_inv p := by
    have inv := (split e (ZMod n)).apply_symm_apply (p.1.val,p.2)
    let A := (V → ZMod n) × ({w : W // w∉Set.range e} → ZMod n)
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun z : A => z.1) inv)
    · exact congrArg (fun z : A => z.2) inv

lemma complement_card (e : V ↪ W) : Fintype.card {w : W // w∉Set.range e}=Fintype.card W-Fintype.card V := by
  classical
  rw [Fintype.card_subtype_compl]
  rw [←Fintype.card_congr (Equiv.ofInjective e e.injective)]

/-- Unused coordinates factor off as powers of X, uniformly in all integral offsets. -/
theorem polynomial (e : V ↪ W) (s t : E → V) (a : E → ℤ) (T : Finset E) :
    characteristic (e ∘ s) (e ∘ t) a T = characteristic s t a T * X^(Fintype.card W-Fintype.card V) := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval (e ∘ s) (e ∘ t) a T,eventual_eval s t a T] with n big small
  rw [eval_mul,eval_pow,eval_X,big,small]
  have card := Fintype.card_congr (avoidedEquiv (n:=n+1) e s t a T)
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,ZMod.card,complement_card] at card
  exact_mod_cast card

/-- The coefficients indexed by codimension are invariant when labels gain unused coordinates. -/
theorem normalized_eq (e : V ↪ W) (s t : E → V) (a : E → ℤ) (T : Finset E) (h : ℕ) :
    normalized (characteristic (e ∘ s) (e ∘ t) a T) (Fintype.card W) h =
      normalized (characteristic s t a T) (Fintype.card V) h := by
  have dim := Fintype.card_le_of_injective e e.injective
  rw [polynomial]
  unfold normalized
  by_cases inV : h≤Fintype.card V
  · rw [if_pos inV,if_pos (inV.trans dim),show Fintype.card W-h=(Fintype.card V-h)+(Fintype.card W-Fintype.card V) by omega,
      Polynomial.coeff_mul_X_pow]
  · rw [if_neg inV]
    by_cases inW : h≤Fintype.card W
    · rw [if_pos inW,Polynomial.coeff_mul_X_pow',if_neg (by omega)]; simp
    · rw [if_neg inW]

end SeatingIsolatedCoordinates
end

section

open Finset Polynomial Filter SeatingPlacement SeatingAffineGraph SeatingRationalProfiles SeatingLocalSupports
open scoped Classical

namespace SeatingPatternRestriction

variable {D V D' V' O : Type*}

def liftPoint (e : V' ↪ V) (u : Point V') : Point V := ⟨e u.coordinate,u.offset⟩

structure Maps (P : Pattern D V) (Q : Pattern D' V') (e : V' ↪ V) (d : D' ↪ D) : Prop where
  domain : ∀ i,P.domain (d i)=liftPoint e (Q.domain i)
  image : ∀ i,P.image (d i)=liftPoint e (Q.image i)
  moving : ∀ i,d i∈P.moving ↔ i∈Q.moving

variable {P : Pattern D V} {Q : Pattern D' V'} {e : V' ↪ V} {d : D' ↪ D}

def liftPair (d : D' ↪ D) (ij : Distinct D') : Distinct D :=
  ⟨(d ij.val.1,d ij.val.2),fun eq => ij.property (d.injective eq)⟩

def liftEvent (m : Maps P Q e d) : Event Q → Event P
  | .inl (.inl ij) => .inl (.inl (liftPair d ij))
  | .inl (.inr ij) => .inl (.inr (liftPair d ij))
  | .inr i => .inr ⟨d i.val,(m.moving _).mpr i.property⟩

lemma ends_map (m : Maps P Q e d) (e' : Event Q) :
    ends P (liftEvent m e')=(liftPoint e (ends Q e').1,liftPoint e (ends Q e').2) := by
  rcases e' with (g|g)|i <;> simp [liftEvent,ends,liftPair,m.domain,m.image]

lemma source_map (m : Maps P Q e d) : source P ∘ liftEvent m=e ∘ source Q := by
  funext g; simp [Function.comp_apply,source,ends_map,liftPoint]
lemma target_map (m : Maps P Q e d) : target P ∘ liftEvent m=e ∘ target Q := by
  funext g; simp [Function.comp_apply,target,ends_map,liftPoint]
lemma offset_map (m : Maps P Q e d) : offset P ∘ liftEvent m=offset Q := by
  funext g; simp [Function.comp_apply,offset,ends_map,liftPoint]

lemma characteristic_image {A B : Type*} [Fintype V] (s t : A → V) (a : A → ℤ) (T : Finset B) (f : B → A) :
    characteristic s t a (T.image f)=characteristic (s∘f) (t∘f) (a∘f) T := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (T.image f), eventual_eval (s∘f) (t∘f) (a∘f) T] with n h h'
  rw [h,h']; congr 2; ext x; simp [Function.comp_apply]

lemma characteristic_transport {A B : Type*} [Fintype V] (s t : A → V) (a : A → ℤ)
    (G : Finset A) (T : Finset B) (f : B → A) (covers : ∀ x,x∈G ↔ ∃ b∈T,f b=x) :
    characteristic s t a G=characteristic (s∘f) (t∘f) (a∘f) T := by
  have same : G=T.image f := by ext x; exact (covers x).trans mem_image.symm
  rw [same,characteristic_image]

open scoped Classical in
lemma image_gated [Fintype D] [Fintype D'] (m : Maps P Q e d) (owner : V → Option O) (U : Finset O)
    (dom : ∀ i,(owner (P.domain i).coordinate).toFinset⊆U ↔ i∈Set.range d)
    (img : ∀ i,(owner (P.image i).coordinate).toFinset⊆U ↔ i∈Set.range d) :
    gated owner (source P) (target P) univ U=univ.image (liftEvent m) := by
  classical
  ext g; simp only [gated,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rcases g with (ij|ij)|i
    · rintro ⟨hx,hy⟩
      obtain ⟨x,ex⟩ := (dom ij.val.1).mp hx; obtain ⟨y,ey⟩ := (dom ij.val.2).mp hy
      have ne : x≠y := fun eq => ij.property (ex.symm.trans ((congrArg d eq).trans ey))
      exact ⟨.inl (.inl ⟨(x,y),ne⟩),congrArg (fun z : Distinct D => Sum.inl (Sum.inl z)) (Subtype.ext (Prod.ext ex ey))⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨x,ex⟩ := (img ij.val.1).mp hx; obtain ⟨y,ey⟩ := (img ij.val.2).mp hy
      have ne : x≠y := fun eq => ij.property (ex.symm.trans ((congrArg d eq).trans ey))
      exact ⟨.inl (.inr ⟨(x,y),ne⟩),congrArg (fun z : Distinct D => Sum.inl (Sum.inr z)) (Subtype.ext (Prod.ext ex ey))⟩
    · rintro ⟨hx,_⟩
      obtain ⟨x,ex⟩ := (dom i.val).mp hx
      have move : x∈Q.moving := (m.moving x).mp (ex ▸ i.property)
      exact ⟨.inr ⟨x,move⟩,congrArg Sum.inr (Subtype.ext ex)⟩
  · rintro ⟨((ij|ij)|i),rfl⟩
    · exact ⟨(dom _).mpr ⟨_,rfl⟩,(dom _).mpr ⟨_,rfl⟩⟩
    · exact ⟨(img _).mpr ⟨_,rfl⟩,(img _).mpr ⟨_,rfl⟩⟩
    · exact ⟨(dom _).mpr ⟨_,rfl⟩,(img _).mpr ⟨_,rfl⟩⟩

noncomputable def gatedCoeff [Fintype D] [Fintype V] (P : Pattern D V) (owner : V → Option O) (U : Finset O) (j : ℕ) :=
  normalized (characteristic (source P) (target P) (offset P) (gated owner (source P) (target P) univ U)) (Fintype.card V) j

noncomputable def numCoeff [Fintype D] [Fintype V] (P : Pattern D V) (j : ℕ) :=
  normalized (SeatingPlacement.polynomial P) (Fintype.card V) j

lemma gated_expansion [Fintype D] [Fintype V] (P : Pattern D V) (owner : V → Option O) (j : ℕ)
    (properP : ∀ g,source P g≠target P g ∨ offset P g≠0) (U : Finset O) :
    gatedCoeff P owner U j=∑ S∈U.powerset.filter (fun S => S.card≤2*j),
      SeatingLocalSupports.exact owner (source P) (target P) (offset P) univ j S :=
  local_expansion owner (source P) (target P) (offset P) univ U j (fun g _ => properP g)

lemma gated_vanish [Fintype D] [Fintype V] (P : Pattern D V) (owner : V → Option O) (j : ℕ)
    (properP : ∀ g,source P g≠target P g ∨ offset P g≠0) (U : Finset O) (large : 2*j<U.card) :
    SeatingSubsetDifferences.difference (fun X => gatedCoeff P owner X j) U=0 := by
  unfold gatedCoeff
  rw [SeatingSubsetDifferences.extract owner (source P) (target P) (offset P) univ j (fun g _ => properP g) U,
    if_neg (Nat.not_le.mpr large)]

lemma ungated [Fintype D] [Fintype V] (P : Pattern D V) (j : ℕ) :
    gatedCoeff P (fun _ => (none : Option Unit)) ∅ j=numCoeff P j := by
  unfold gatedCoeff numCoeff SeatingPlacement.polynomial
  have full : gated (fun _ => (none : Option Unit)) (source P) (target P) univ ∅=univ := by
    ext g; simp [gated]
  rw [full]

/-- Omitting objects from a pattern is exactly the restriction used by the finite difference
calculation. The unreferenced coordinates only multiply the characteristic polynomial by X. -/
theorem restricted_coefficient [Fintype D] [Fintype D'] [Fintype V] [Fintype V']
    (m : Maps P Q e d) (owner : V → Option O) (U : Finset O)
    (dom : ∀ i,(owner (P.domain i).coordinate).toFinset⊆U ↔ i∈Set.range d)
    (img : ∀ i,(owner (P.image i).coordinate).toFinset⊆U ↔ i∈Set.range d) (j : ℕ) :
    gatedCoeff P owner U j=numCoeff Q j := by
  unfold gatedCoeff numCoeff
  classical
  let T : Finset (Event Q) := univ
  let G := gated owner (source P) (target P) univ U
  have covered (x : Event P) : x∈G ↔ ∃ b∈T,liftEvent m b=x := by
    dsimp only [G,T]
    rw [image_gated m owner U dom img]
    exact mem_image
  have eq := characteristic_transport (source P) (target P) (offset P) G T (liftEvent m) covered
  rw [source_map m,target_map m,offset_map m] at eq
  change normalized (characteristic (source P) (target P) (offset P) G) _ _=_
  rw [eq,SeatingIsolatedCoordinates.normalized_eq]
  apply congrArg (fun f => normalized f (Fintype.card V') j)
  unfold SeatingPlacement.polynomial
  apply congrArg (characteristic (source Q) (target Q) (offset Q))
  ext x
  simp [T]

theorem map_surjective [Fintype D] [Fintype D'] [Fintype V] [Fintype V']
    (m : Maps P Q e d) (onto : Function.Surjective d) (j : ℕ) : numCoeff P j=numCoeff Q j := by
  rw [←ungated P j]
  apply restricted_coefficient m (fun _ => (none : Option Unit)) ∅ _ _ j <;>
    intro i <;> exact iff_of_true (by simp) (onto i)

end SeatingPatternRestriction
end

section

open Finset SeatingPlacement SeatingRods SeatingPatternRestriction SeatingLocalSupports SeatingRationalProfiles
open scoped Classical

namespace SeatingRodSubset

variable {F R G S O : Type*}

def coordMap (f : G ↪ F) (g : S ↪ R) : Coord G S ↪ Coord F R :=
  f.sumMap (g.prodMap (Function.Embedding.refl _))

def indexMap (f : G ↪ F) (g : S ↪ R) (w : R → ℕ) : Index G S (w ∘ g) ↪ Index F R w :=
  f.sumMap (g.sigmaMap fun _ => Function.Embedding.refl _)

lemma maps [Fintype F] [Fintype R] [Fintype G] [Fintype S]
    (f : G ↪ F) (g : S ↪ R) (w : R → ℕ) (s : R → Bool) :
    Maps (pattern F w s) (pattern G (w ∘ g) (s ∘ g)) (coordMap f g) (indexMap f g w) := by
  constructor
  · rintro (i|⟨j,t⟩) <;> rfl
  · rintro (i|⟨j,t⟩) <;> rfl
  · rintro (i|⟨j,t⟩) <;> simp [pattern,indexMap,Function.Embedding.sumMap,Function.Embedding.sigmaMap]

def owner (f : F → Option O) (g : R → Option O) : Coord F R → Option O
  | .inl i => f i
  | .inr (j,_) => g j

abbrev Kept (f : F → Option O) (U : Finset O) := {i : F // (f i).toFinset ⊆ U}

def inclusion (f : F → Option O) (U : Finset O) : Kept f U ↪ F :=
  ⟨Subtype.val,Subtype.val_injective⟩

def tag (f : F → Option O) (g : R → Option O) (w : R → ℕ) : Index F R w → Option O
  | .inl i => f i
  | .inr ⟨j,_⟩ => g j

lemma kept_iff (f : F → Option O) (g : R → Option O) (w : R → ℕ) (U : Finset O) (i : Index F R w) :
    (tag f g w i).toFinset ⊆ U ↔ i∈Set.range (indexMap (inclusion f U) (inclusion g U) w) := by
  constructor
  · rcases i with x|⟨y,t⟩
    · intro h; exact ⟨.inl ⟨x,h⟩,rfl⟩
    · intro h; exact ⟨.inr ⟨⟨y,h⟩,t⟩,rfl⟩
  · rintro ⟨(x|⟨y,t⟩),rfl⟩
    · exact x.property
    · exact y.property

variable [Fintype F] [Fintype R]

noncomputable def restricted (f : F → Option O) (g : R → Option O) (U : Finset O)
    (w : R → ℕ) (s : R → Bool) (h : ℕ) :=
  numCoeff (pattern (Kept f U) (w ∘ inclusion g U) (s ∘ inclusion g U)) h

lemma restriction (f : F → Option O) (g : R → Option O) (U : Finset O)
    (w : R → ℕ) (s : R → Bool) (h : ℕ) :
    gatedCoeff (pattern F w s) (owner f g) U h = restricted f g U w s h := by
  unfold restricted
  refine restricted_coefficient (maps (inclusion f U) (inclusion g U) w s) (owner f g) U ?_ ?_ h
  · rintro (i|⟨j,t⟩)
    · exact kept_iff f g w U (.inl i)
    · exact kept_iff f g w U (.inr ⟨j,t⟩)
  · rintro (i|⟨j,t⟩)
    · exact kept_iff f g w U (.inl i)
    · exact kept_iff f g w U (.inr ⟨j,t⟩)

/-- For rods of arbitrary widths and arbitrary choices of optional or permanently included
labels, the finite difference in more than twice the order is exactly zero. -/
theorem vanish (f : F → Option O) (g : R → Option O) (U : Finset O)
    (w : R → ℕ) (s : R → Bool) (h : ℕ) (large : 2*h<U.card) :
    SeatingSubsetDifferences.difference (fun X => restricted f g X w s h) U=0 := by
  have eq := funext (fun X => (restriction f g X w s h).symm)
  rw [eq,gated_vanish _ _ h (proper w s) U large]

end SeatingRodSubset
end
section

open Finset SeatingRods SeatingRodSubset SeatingPlacement SeatingPatternRestriction

namespace SeatingRodEquivalence

variable {F R G S : Type*} [Fintype F] [Fintype R] [Fintype G] [Fintype S]

omit [Fintype F] [Fintype R] [Fintype G] [Fintype S] in
lemma onto (f : G ≃ F) (g : S ≃ R) (w : R → ℕ) :
    Function.Surjective (indexMap f.toEmbedding g.toEmbedding w) := by
  rintro (i|⟨j,t⟩)
  · obtain ⟨i,rfl⟩ := f.surjective i; exact ⟨.inl i,rfl⟩
  · obtain ⟨j,rfl⟩ := g.surjective j; exact ⟨.inr ⟨j,t⟩,rfl⟩

theorem jet_equiv (f : G ≃ F) (g : S ≃ R) (w : R → ℕ) (s : R → Bool) (j : ℕ) :
    jet (pattern F w s) j=jet (pattern G (w ∘ g) (s ∘ g)) j := by
  let e := indexMap f.toEmbedding g.toEmbedding w
  let P := pattern F w s
  let Q := pattern G (w ∘ g) (s ∘ g)
  have eq (h : ℕ) : numCoeff P h=numCoeff Q h :=
    map_surjective (maps f.toEmbedding g.toEmbedding w s) (onto f g w) h
  have card := Fintype.card_congr (Equiv.ofBijective e ⟨e.injective,onto f g w⟩)
  change SeatingProfileSeries.divided (numCoeff P) _ j=SeatingProfileSeries.divided (numCoeff Q) _ j
  rw [funext eq,←card]
  apply congrArg (fun v => SeatingProfileSeries.divided (numCoeff Q) v j)
  exact Fintype.card_congr (Equiv.refl _)

end SeatingRodEquivalence
end
section

open Finset Polynomial SeatingAffineGraph SeatingCanonicalPlanes SeatingRationalProfiles SeatingIsolatedCoordinates
open scoped Classical

namespace SeatingDeletionJets

variable {V : Type*} [LinearOrder V]

def newCoord (q : Plane V) (v : V) : V := if v=right q then left q else v
def newLeft (q g : Plane V) := newCoord q (left g)
def newRight (q g : Plane V) := newCoord q (right g)
def newBias (q g : Plane V) := restricted (right q) (bias q) left right bias g

def cut (q : Plane V) (T : Finset (Plane V)) := planes (newLeft q) (newRight q) (newBias q) T

def Ordered (T : Finset (Plane V)) := ∀ g∈T,left g<right g
lemma cut_ordered (q : Plane V) (T : Finset (Plane V)) : Ordered (cut q T) := sorted (newLeft q) (newRight q) (newBias q) T

lemma replace_value (q : Plane V) (hq : left q<right q) (v : V) :
    (replace (left q) (right q) hq.ne v).val = newCoord q v := by
  by_cases eq : v=right q <;> simp [replace,newCoord,eq]

lemma cut_proper (q : Plane V) (hq : left q<right q) (g : Plane V) (hg : left g<right g) (ne : g≠q) :
    newLeft q g≠newRight q g ∨ newBias q g≠0 := by
  obtain a|b := restriction_proper q g hq hg ne
  · left; intro eq; apply a; apply Subtype.ext; rw [replace_value q hq,replace_value q hq]; exact eq
  · exact Or.inr b

variable [Fintype V]

noncomputable def value (T : Finset (Plane V)) (j : ℕ) :=
  normalized (characteristic left right bias T) (Fintype.card V) j

lemma at_zero (T : Finset (Plane V)) (ord : Ordered T) : value T 0=1 := by
  unfold value normalized
  rw [if_pos (Nat.zero_le _),Nat.sub_zero,top_coefficient _ _ _ T (fun e he => Or.inl (ord e he).ne)]
  norm_num

lemma empty_succ (j : ℕ) : value (∅ : Finset (Plane V)) (j+1)=0 := by
  unfold value normalized
  by_cases le : j+1≤Fintype.card V
  · rw [if_pos le,characteristic_empty,coeff_X_pow,if_neg (by omega)]; norm_num
  · rw [if_neg le]

private lemma cut_lift (q : Plane V) (hq : left q<right q) (T : Finset (Plane V)) (ord : Ordered T)
    (fresh : q∉T) (j : ℕ) :
    normalized (characteristic (replace (left q) (right q) hq.ne ∘ left) (replace (left q) (right q) hq.ne ∘ right)
      (newBias q) T) (Fintype.card {v : V // v≠right q}) j = value (cut q T) j := by
  let W := {v : V // v≠right q}
  let e : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let l := replace (left q) (right q) hq.ne ∘ left
  let r := replace (left q) (right q) hq.ne ∘ right
  have leq : e ∘ l=newLeft q := funext fun g => replace_value q hq (left g)
  have req : e ∘ r=newRight q := funext fun g => replace_value q hq (right g)
  have h := normalized_eq e l r (newBias q) T j
  rw [leq,req,polynomial_eq _ _ _ T (fun g hg => cut_proper q hq g (ord g hg) (fun eq => fresh (eq ▸ hg)))] at h
  exact h.symm

/-- Deleting a plane and restricting the earlier planes lowers the coefficient index by one.
Repeats, reversed equations and impossible self-loops are removed in `cut`. -/
theorem step (q : Plane V) (T : Finset (Plane V)) (fresh : q∉T) (ord : Ordered (insert q T)) (j : ℕ) :
    value (insert q T) (j+1)=value T (j+1)-value (cut q T) j := by
  have hq := ord q (mem_insert_self ..)
  have ht : Ordered T := fun g hg => ord g (mem_insert_of_mem hg)
  have hv : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨left q⟩
  have dim : Fintype.card {v : V // v≠right q}=Fintype.card V-1 := by simp [Fintype.card_subtype_compl]
  rw [←cut_lift q hq T ht fresh j,dim]
  unfold value normalized
  by_cases le : j+1≤Fintype.card V
  · rw [if_pos le,if_pos (show j≤Fintype.card V-1 by omega),characteristic_deletion left right bias T q hq.ne,coeff_sub,Int.cast_sub]
    rw [show Fintype.card V-1-j=Fintype.card V-(j+1) by omega,if_pos le]; rfl
  · simp only [if_neg le,if_neg (show ¬j≤Fintype.card V-1 by omega),sub_zero]

end SeatingDeletionJets
end

section

open Finset SeatingCanonicalPlanes SeatingDeletionJets SeatingAffineGraph SeatingRationalProfiles

namespace SeatingPlaneEvaluator

variable {V : Type*} [LinearOrder V]

def reduced (q h : Plane V) : Option (Plane V) :=
  if newLeft q h=newRight q h then none else some (canon (newLeft q h) (newRight q h) (newBias q h))

def cutList (q : Plane V) (l : List (Plane V)) := (l.filterMap (reduced q)).dedup

lemma cutList_set (q : Plane V) (l : List (Plane V)) : (cutList q l).toFinset=cut q l.toFinset := by
  classical
  ext g; simp only [cutList,List.mem_toFinset,List.mem_dedup,List.mem_filterMap,cut,mem_planes]
  constructor
  · rintro ⟨h,hh,eq⟩
    refine ⟨h,hh,?_⟩
    unfold reduced at eq
    split at eq
    · contradiction
    · rename_i ne; exact ⟨ne,Option.some.inj eq⟩
  · rintro ⟨h,hh,ne,eq⟩; exact ⟨h,hh,by simp [reduced,ne,eq]⟩

def foldPlanes (prev : List (Plane V) → ℤ) : List (Plane V) → ℤ
  | [] => 0
  | q::qs => foldPlanes prev qs-prev (cutList q qs)

/-- Executable integer evaluation by degree-truncated deletion and restriction. The case
of degree one avoids building unused restrictions. Both recursions are structural. -/
def eval : ℕ → List (Plane V) → ℤ
  | 0 => fun _ => 1
  | 1 => fun qs => -(qs.length:ℤ)
  | j+2 => foldPlanes (eval (j+1))

lemma eval_nil (j : ℕ) : eval (j+1) ([] : List (Plane V))=0 := by cases j <;> rfl
lemma eval_cons (j : ℕ) (q : Plane V) (qs : List (Plane V)) :
    eval (j+1) (q::qs)=eval (j+1) qs - eval j (cutList q qs) := by
  cases j with
  | zero => simp [eval]; omega
  | succ j => rfl

/-- The finite program computes the coefficient of the proven avoidance polynomial for
every simple ordered input arrangement. Both degrees and lengths can be unbounded. -/
theorem correct [Fintype V] (j : ℕ) (l : List (Plane V)) (simplicity : l.Nodup) (ord : Ordered l.toFinset) :
    (eval j l:ℝ)=value l.toFinset j := by
  induction j generalizing l with
  | zero => rw [eval,at_zero _ ord]; norm_num
  | succ j outer =>
    induction l with
    | nil => rw [eval_nil,List.toFinset_nil,empty_succ]; norm_num
    | cons q l inner =>
      have fresh : q∉l.toFinset := fun h => (List.nodup_cons.mp simplicity).1 (List.mem_toFinset.mp h)
      have tail : Ordered l.toFinset := fun h mem => ord h (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp mem)))
      have reducedOrd : Ordered (cutList q l).toFinset := cutList_set q l ▸ cut_ordered q _
      have nd : (cutList q l).Nodup := List.nodup_dedup _
      rw [eval_cons,Int.cast_sub,inner (List.nodup_cons.mp simplicity).2 tail,outer (cutList q l) nd reducedOrd,cutList_set,List.toFinset_cons]
      exact (step q l.toFinset fresh (by simpa only [List.toFinset_cons] using ord) j).symm

/-- Replacing the geometric event set by any duplicate-free list of its canonical planes
is a checkable calculation of the codimension coefficient. -/
theorem evaluate [Fintype V] {E : Type*} (s t : E → V) (a : E → ℤ) (T : Finset E)
    (properP : ∀ i∈T,s i≠t i ∨ a i≠0) (l : List (Plane V)) (nodup : l.Nodup)
    (presents : l.toFinset=planes s t a T) (j : ℕ) :
    normalized (characteristic s t a T) (Fintype.card V) j = (eval j l:ℝ) := by
  rw [correct j l nodup (presents ▸ sorted s t a T),presents,polynomial_eq s t a T properP]; rfl

end SeatingPlaneEvaluator
end

section

open Finset SeatingPlacement SeatingCanonicalPlanes SeatingRods SeatingPlaneEvaluator SeatingAffineGraph SeatingRationalProfiles

namespace SeatingEnumerateRods

variable {D V : Type*} [LinearOrder V]

def collision (u v : Point V) : Option (Plane V) := if u.coordinate=v.coordinate then none
  else some (canon u.coordinate v.coordinate (u.offset-v.offset))

def sameLayer (L : List D) (p : D → Point V) : List (Plane V) := L.flatMap (fun i => L.filterMap (fun j => collision (p i) (p j)))

def build (L M : List D) (p q : D → Point V) : List (Plane V) :=
  (sameLayer L p ++ sameLayer L q ++ M.filterMap (fun i => collision (p i) (q i))).dedup

lemma collision_some (u v : Point V) (h : Plane V) : collision u v=some h ↔
    u.coordinate≠v.coordinate ∧ canon u.coordinate v.coordinate (u.offset-v.offset)=h := by
  unfold collision; split <;> simp_all

lemma sameLayer_mem (L : List D) (p : D → Point V) (h : Plane V) : h∈sameLayer L p ↔
    ∃ i∈L,∃ j∈L,(p i).coordinate≠(p j).coordinate ∧ canon (p i).coordinate (p j).coordinate ((p i).offset-(p j).offset)=h := by
  simp only [sameLayer,List.mem_flatMap,List.mem_filterMap,collision_some]

lemma build_nodup (L M : List D) (p q : D → Point V) : (build L M p q).Nodup := List.nodup_dedup _

open scoped Classical in
lemma toFinset_build [Fintype D] (P : Pattern D V) (L M : List D) (all : ∀ i,i∈L) (moves : ∀ i,i∈M ↔ i∈P.moving) :
    (build L M P.domain P.image).toFinset=planes (source P) (target P) (offset P) univ := by
  classical
  ext h
  simp only [List.mem_toFinset,build,List.mem_dedup,List.mem_append,sameLayer_mem,List.mem_filterMap,collision_some,
    mem_planes,mem_univ,true_and]
  constructor
  · rintro ((⟨i,_,j,_,ne,eq⟩|⟨i,_,j,_,ne,eq⟩)|⟨i,hi,ne,eq⟩)
    · have ij : i≠j := fun same => ne (congrArg (fun x => (P.domain x).coordinate) same)
      exact ⟨.inl (.inl ⟨(i,j),ij⟩),ne,eq⟩
    · have ij : i≠j := fun same => ne (congrArg (fun x => (P.image x).coordinate) same)
      exact ⟨.inl (.inr ⟨(i,j),ij⟩),ne,eq⟩
    · exact ⟨.inr ⟨i,(moves i).mp hi⟩,ne,eq⟩
  · rintro ⟨((ij|ij)|i),ne,eq⟩
    · exact Or.inl (Or.inl ⟨_,all _,_,all _,ne,eq⟩)
    · exact Or.inl (Or.inr ⟨_,all _,_,all _,ne,eq⟩)
    · exact Or.inr ⟨i.val,(moves i.val).mpr i.property,ne,eq⟩

open scoped Classical in
theorem actual_correct [Fintype D] [Fintype V] (P : Pattern D V) (L M : List D)
    (all : ∀ i,i∈L) (moves : ∀ i,i∈M ↔ i∈P.moving) (good : ∀ e,source P e≠target P e ∨ offset P e≠0) (j : ℕ) :
    normalized (SeatingPlacement.polynomial P) (Fintype.card V) j = (eval j (build L M P.domain P.image):ℝ) := by
  classical
  apply evaluate (source P) (target P) (offset P) univ (fun e _ => good e) _ (build_nodup ..) _ j
  exact toFinset_build P L M all moves

open SeatingUnitPlanes

variable {r c : ℕ}

def rods (r : ℕ) (w : Fin c → ℕ) : List (Index (Fin r) (Fin c) w) :=
  (List.finRange c).flatMap fun i => (List.finRange (w i+1)).map (fun t => Sum.inr ⟨i,t⟩)

def vertices (r : ℕ) (w : Fin c → ℕ) : List (Index (Fin r) (Fin c) w) :=
  (List.finRange r).map Sum.inl ++ rods r w

lemma mem_rods (w : Fin c → ℕ) (i : Fin c) (t : Fin (w i+1)) : (Sum.inr ⟨i,t⟩)∈rods r w :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩⟩

lemma all_vertices (w : Fin c → ℕ) (i : Index (Fin r) (Fin c) w) : i∈vertices r w := by
  rcases i with i|⟨i,t⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (mem_rods w i t))

lemma active_rods (w : Fin c → ℕ) (s : Fin c→Bool) (i : Index (Fin r) (Fin c) w) :
    i∈rods r w ↔ i∈(pattern (Fin r) w s).moving := by
  rcases i with i|⟨i,t⟩
  · simp [rods,pattern]
  · simp [mem_rods,pattern]

def arrangement (r : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) : List (Plane (Seat r c)) :=
  @build _ _ (seatOrder r c) (vertices r w) (rods r w) (domain (Fin r) w) (imagePt (Fin r) w s)

def numerator (r : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) : ℤ :=
  @eval _ (seatOrder r c) j (arrangement r w s)

/-- Executable coefficient calculation for the actual two layers and fixed-point tests of
any finite signed run profile. All vertices, including interior run positions, are enumerated. -/
theorem numerator_correct (r : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    normalized (SeatingPlacement.polynomial (pattern (Fin r) w s)) (Fintype.card (Coord (Fin r) (Fin c))) j =
      (numerator r w s j:ℝ) := by
  exact @actual_correct _ _ (seatOrder r c) _ _ (pattern (Fin r) w s) (vertices r w) (rods r w)
    (all_vertices w) (active_rods w s) (proper w s) j

end SeatingEnumerateRods
end

section

open Finset SeatingPlacement SeatingRods SeatingEnumerateRods SeatingDenominatorJets

namespace SeatingExactJet

/-- Forty-eight clears the three denominators in the falling-factorial series. -/
def scaled (v : ℤ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 48*a 0
  | 1 => 48*a 1+24*v*(v-1)*a 0
  | 2 => 48*a 2+24*v*(v-1)*a 1+2*v*(v-1)*(v+1)*(3*v-2)*a 0
  | _+3 => 48*a 3+24*v*(v-1)*a 2+2*v*(v-1)*(v+1)*(3*v-2)*a 1+
      v^2*(v-1)^2*(v+1)*(v+2)*a 0

theorem scaled_correct (v j : ℕ) (a : ℕ → ℤ) (hj : j≤3) :
    (scaled v a j:ℝ)=48*SeatingProfileSeries.divided (fun h => (a h:ℝ)) v j := by
  obtain ⟨h0,h1,h2,h3⟩ := three (fun h => (a h:ℝ)) v
  interval_cases j <;> simp [scaled,h0,h1,h2,h3,first,second,third] <;> ring

def compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  scaled (r+(∑ i,w i)+c : ℕ) (numerator r w s) j

/-- The integer program evaluates each of the four lowest normalized coefficients of the
actual signed profile. It also permits independent finite calculation in the kernel. -/
theorem correct (r c : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) (hj : j≤3) :
    (compute r w s j:ℝ)=48*jet (pattern (Fin r) w s) j := by
  unfold compute jet
  rw [funext (numerator_correct r w s)]
  rw [index_card,Fintype.card_fin,Fintype.card_fin,scaled_correct _ _ _ hj]

end SeatingExactJet
end

section

namespace SeatingFastUnique

variable {A : Type*}

def put (b k : ℕ) := b ||| (1 <<< k)

lemma test_put (b i j : ℕ) : (put b i).testBit j = (b.testBit j || decide (i=j)) := by
  rw [put,Nat.testBit_or]
  congr 1
  rw [Nat.shiftLeft_eq,one_mul]
  by_cases h : i=j
  · subst j; simp
  · simp [Nat.testBit_two_pow_of_ne, h, Ne.symm h]

def unique (key : A → ℕ) : ℕ → List A → List A
  | _,[] => []
  | b,x::xs => if b.testBit (key x) then unique key b xs
    else x::unique key (put b (key x)) xs

lemma mem_unique (key : A → ℕ) (hk : Function.Injective key) (x : A) (b : ℕ) (l : List A) :
    x∈unique key b l ↔ x∈l ∧ b.testBit (key x)=false := by
  induction l generalizing b with
  | nil => simp [unique]
  | cons y l ih =>
    by_cases same : x=y
    · subst y
      cases he : b.testBit (key x) <;> simp [unique,he,ih,test_put]
    · have key_ne : key y≠key x := fun h => same (hk h).symm
      cases he : b.testBit (key y) <;> simp [unique,he,ih,test_put,same,key_ne]

lemma nodup (key : A → ℕ) (hk : Function.Injective key) (b : ℕ) (l : List A) : (unique key b l).Nodup := by
  induction l generalizing b with
  | nil => simp [unique]
  | cons x l ih =>
    cases h : b.testBit (key x) <;> simp [unique,h,List.nodup_cons,ih,mem_unique key hk,test_put]

end SeatingFastUnique
end

section

open SeatingUnitPlanes SeatingCanonicalPlanes

namespace SeatingPlaneKeys

def intKey : ℤ → ℕ
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

lemma intKey_inj : Function.Injective intKey := by
  rintro (a|a) (b|b) h <;> simp [intKey] at h ⊢ <;> omega

lemma low (r c : ℕ) (x : Seat r c) : number x<r+2*c := by
  rcases x with x|⟨y,b⟩
  · have := x.isLt; simp [number]; omega
  · have := y.isLt; cases b <;> simp [number,Bool.toNat] <;> omega

lemma digits {n a b a' b' : ℕ} (ha : a<n) (hc : a'<n) (eq : a+n*b=a'+n*b') : a=a' ∧ b=b' := by
  have m := congrArg (fun x => x%n) eq
  have d := congrArg (fun x => x/n) eq
  have hn : 0<n := by omega
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at m
  simp only [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc,Nat.zero_add] at d
  exact ⟨m,d⟩

def key {r c : ℕ} (h : Plane (Seat r c)) :=
  number (left h)+(r+2*c)*(number (right h)+(r+2*c)*intKey (bias h))

lemma injective {r c : ℕ} : Function.Injective (@key r c) := by
  rintro ⟨a,b,z⟩ ⟨a',b',z'⟩ h
  obtain ⟨ha,rest⟩ := digits (low r c a) (low r c a') h
  obtain ⟨hb,hz⟩ := digits (low r c b) (low r c b') rest
  exact Prod.ext (number_inj ha) (Prod.ext (number_inj hb) (intKey_inj hz))

end SeatingPlaneKeys
end

section

open Finset SeatingCanonicalPlanes SeatingDeletionJets SeatingAffineGraph SeatingRationalProfiles SeatingFastUnique
open SeatingPlaneEvaluator

namespace SeatingBitEvaluator

variable {V : Type*} [LinearOrder V]

def restrictList (key : Plane V → ℕ) (q : Plane V) (l : List (Plane V)) :=
  unique key 0 (l.filterMap (reduced q))

lemma same (key : Plane V → ℕ) (hk : Function.Injective key) (q : Plane V) (l : List (Plane V)) :
    (restrictList key q l).toFinset=cut q l.toFinset := by
  rw [←cutList_set]
  ext g
  simp [restrictList,mem_unique key hk,cutList]

def fold (key : Plane V → ℕ) (prev : List (Plane V) → ℤ) : List (Plane V) → ℤ
  | [] => 0
  | q::qs => fold key prev qs-prev (restrictList key q qs)

def fast (key : Plane V → ℕ) : ℕ → List (Plane V) → ℤ
  | 0 => fun _ => 1
  | 1 => fun qs => -(qs.length:ℤ)
  | j+2 => fold key (fast key (j+1))

lemma nil' (key : Plane V → ℕ) (j : ℕ) : fast key (j+1) []=0 := by cases j <;> rfl

lemma cons' (key : Plane V → ℕ) (j : ℕ) (q : Plane V) (qs : List (Plane V)) :
    fast key (j+1) (q::qs)=fast key (j+1) qs - fast key j (restrictList key q qs) := by
  cases j with
  | zero => simp [fast]; omega
  | succ j => rfl

theorem correct [Fintype V] (key : Plane V → ℕ) (hk : Function.Injective key) (j : ℕ)
    (l : List (Plane V)) (simplicity : l.Nodup) (ord : Ordered l.toFinset) :
    (fast key j l:ℝ)=value l.toFinset j := by
  induction j generalizing l with
  | zero => rw [fast,at_zero _ ord]; norm_num
  | succ j outer =>
    induction l with
    | nil => rw [nil',List.toFinset_nil,empty_succ]; norm_num
    | cons q l inner =>
      have fresh : q∉l.toFinset := fun h => (List.nodup_cons.mp simplicity).1 (List.mem_toFinset.mp h)
      have tail : Ordered l.toFinset := fun h mem => ord h (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp mem)))
      have reducedOrd : Ordered (restrictList key q l).toFinset := same key hk q l ▸ cut_ordered q _
      have nd : (restrictList key q l).Nodup := SeatingFastUnique.nodup key hk _ _
      rw [cons',Int.cast_sub,inner (List.nodup_cons.mp simplicity).2 tail,outer (restrictList key q l) nd reducedOrd,same key hk,List.toFinset_cons]
      exact (step q l.toFinset fresh (by simpa only [List.toFinset_cons] using ord) j).symm

theorem agrees [Fintype V] (key : Plane V → ℕ) (hk : Function.Injective key) (j : ℕ)
    (l : List (Plane V)) (nd : l.Nodup) (ord : Ordered l.toFinset) : fast key j l=eval j l := by
  exact_mod_cast (correct key hk j l nd ord).trans (SeatingPlaneEvaluator.correct j l nd ord).symm

end SeatingBitEvaluator
end

section

open Finset SeatingPlacement SeatingRods SeatingEnumerateRods SeatingUnitPlanes SeatingPlaneKeys SeatingExactJet
open SeatingDeletionJets SeatingCanonicalPlanes

namespace SeatingFastJet

open scoped Classical in
theorem arrangement_agrees {D V : Type*} [LinearOrder V] [Fintype D] [Fintype V] (P : Pattern D V)
    (k : Plane V → ℕ) (hk : Function.Injective k) (L M : List D) (all : ∀ i,i∈L) (moves : ∀ i,i∈M ↔ i∈P.moving)
    (j : ℕ) : SeatingBitEvaluator.fast k j (build L M P.domain P.image)=SeatingPlaneEvaluator.eval j (build L M P.domain P.image) := by
  apply SeatingBitEvaluator.agrees k hk j _ (build_nodup ..)
  rw [toFinset_build P L M all moves]; exact sorted _ _ _ _

def fastNum (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) : ℤ :=
  @SeatingBitEvaluator.fast _ (seatOrder r c) key j (arrangement r w s)

lemma num_eq (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    fastNum r w s j=numerator r w s j :=
  @arrangement_agrees _ _ (seatOrder r c) _ _ (pattern (Fin r) w s) key injective
    (vertices r w) (rods r w) (all_vertices w) (active_rods w s) j

def compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  scaled (r+(∑ i,w i)+c : ℕ) (fastNum r w s) j

theorem correct (r c : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) (hj : j≤3) :
    (compute r w s j:ℝ)=48*jet (pattern (Fin r) w s) j := by
  unfold compute; rw [funext (num_eq r w s)]; exact SeatingExactJet.correct r c w s j hj

end SeatingFastJet
end

section
namespace SeatingFiniteWords
variable {A M : Type*} [Fintype A] [AddCommMonoid M]

def words (A : Type*) [Fintype A] {M : Type*} [AddCommMonoid M] :
    (n : ℕ) → ((Fin n → A) → M) → M
  | 0,F => F Fin.elim0
  | n+1,F => ∑ x : A,words A n (fun t => F (Fin.cons x t))

def consEquiv (A : Type*) (n : ℕ) : A×(Fin n → A) ≃ (Fin (n+1) → A) where
  toFun z := Fin.cons z.1 z.2
  invFun f := (f 0,Fin.tail f)
  left_inv z := by simp
  right_inv f := Fin.cons_self_tail f

theorem words_eq (n : ℕ) (F : (Fin n → A) → M) : words A n F=∑ w,F w := by
  induction n with
  | zero =>
    simp only [words,Fintype.sum_unique]
    congr 1
  | succ n ih =>
    simp only [words,ih]
    have eq := (consEquiv A n).sum_comp F
    simpa only [Fintype.sum_prod_type,consEquiv,Equiv.coe_fn_mk] using eq
end SeatingFiniteWords
end

section
open Finset SeatingFastJet SeatingFiniteWords
namespace SeatingNumericSamples
def integer (d g r c : ℕ) :=
  words (Fin (d+1)) c (fun a =>
    if ∑ i,(a i).val=d then words Bool c (fun s => compute r (fun i => (a i).val+1) s g) else (0:ℤ))
end SeatingNumericSamples
end
end

section
open Finset
namespace SeatingRationalTable
def qTerm (x : ℤ) (i : ℕ) : ℚ := (x:ℚ)^i/(i.factorial:ℚ)
def qValue (w : ℕ → ℕ → ℤ) (r c : ℕ) : ℚ := (w r c:ℚ)/(48*(2:ℚ)^c)
def qMixed (w : ℕ → ℕ → ℤ) (i j : ℕ) : ℚ :=
  ∑ r∈range (i+1),∑ c∈range (j+1),(i.choose r:ℚ)*(j.choose c:ℚ)*((-1:ℚ)^(i+j-(r+c))*qValue w r c)
def qTriangle (w : ℕ → ℕ → ℤ) (m : ℕ) : ℚ :=
  ∑ j∈range (m+1),(∑ i∈range (m-j+1),qMixed w i j*qTerm (-1) i)*qTerm (-2) j
end SeatingRationalTable
end

section

open Finset SeatingRationalTable

namespace SeatingFractionArithmetic

structure Fraction where
  top : ℤ
  bottom : ℕ
  pos : 0<bottom

def value (a : Fraction) : ℚ := (a.top:ℚ)/(a.bottom:ℚ)
def sum2 (a b : Fraction) : Fraction :=
  ⟨a.top*(b.bottom:ℤ)+b.top*(a.bottom:ℤ),a.bottom*b.bottom,Nat.mul_pos a.pos b.pos⟩
def product (a b : Fraction) : Fraction := ⟨a.top*b.top,a.bottom*b.bottom,Nat.mul_pos a.pos b.pos⟩
def zero : Fraction := ⟨0,1,by decide⟩

lemma add_value (a b : Fraction) : value (sum2 a b)=value a+value b := by
  have ha : (a.bottom:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt a.pos
  have hb : (b.bottom:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt b.pos
  simp only [value,sum2,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp <;> ring

lemma mul_value (a b : Fraction) : value (product a b)=value a*value b := by
  simp only [value,product,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]

def addRange (f : ℕ → Fraction) : ℕ → Fraction
  | 0 => zero
  | n+1 => sum2 (addRange f n) (f n)

lemma add_range (f : ℕ → Fraction) (n : ℕ) : value (addRange f n)=∑ i∈range n,value (f i) := by
  induction n with
  | zero => simp [addRange,value,zero]
  | succ n ih => rw [addRange,add_value,ih,sum_range_succ]

def factor (z : ℤ) (i : ℕ) : Fraction := ⟨z^i,i.factorial,Nat.factorial_pos _⟩
def cell (w : ℕ → ℕ → ℤ) (i j r c : ℕ) : Fraction :=
  ⟨(i.choose r:ℤ)*(j.choose c:ℤ)*((-1:ℤ)^(i+j-(r+c))*w r c),48*2^c,by positivity⟩

lemma factor_value (z : ℤ) (i : ℕ) : value (factor z i)=qTerm z i := by simp [value,factor,qTerm]

lemma cell_value (w : ℕ → ℕ → ℤ) (i j r c : ℕ) : value (cell w i j r c)=
    (i.choose r:ℚ)*(j.choose c:ℚ)*((-1:ℚ)^(i+j-(r+c))*qValue w r c) := by
  simp [value,cell,qValue]; ring

def mixed (w : ℕ → ℕ → ℤ) (i j : ℕ) :=
  addRange (fun r => addRange (fun c => cell w i j r c) (j+1)) (i+1)

lemma mixed_value (w : ℕ → ℕ → ℤ) (i j : ℕ) : value (mixed w i j)=qMixed w i j := by
  simp [mixed,add_range,cell_value,qMixed]

def triangle (w : ℕ → ℕ → ℤ) (m : ℕ) :=
  addRange (fun j => product (addRange (fun i => product (mixed w i j) (factor (-1) i)) (m-j+1))
    (factor (-2) j)) (m+1)

lemma triangle_value (w : ℕ → ℕ → ℤ) (m : ℕ) : value (triangle w m)=qTriangle w m := by
  simp [triangle,add_range,mul_value,factor_value,mixed_value,qTriangle]

/-- Cross multiplication checks all the rational finite differences using only integers. -/
theorem certify (w : ℕ → ℕ → ℤ) (m : ℕ) (p : ℤ) (q : ℕ) (hq : 0<q)
    (check : (triangle w m).top*(q:ℤ)=p*((triangle w m).bottom:ℤ)) :
    qTriangle w m=(p:ℚ)/(q:ℚ) := by
  rw [←triangle_value,value]
  have a : ((triangle w m).bottom:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt (triangle w m).pos
  have b : (q:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hq
  apply (div_eq_div_iff a b).mpr
  exact_mod_cast check

end SeatingFractionArithmetic

end


section

open Filter Finset Polynomial SeatingAffineGraph SeatingRationalProfiles SeatingPlacement SeatingRods
open SeatingEnumerateRods SeatingExactJet SeatingFastJet SeatingFiniteWords SeatingNumericSamples
open scoped Topology Classical

namespace SeatingSampleBridge

def isS (d g r c : ℕ) (z : ℤ) : Prop :=
  ∃ P : (Fin c → Fin (d+1)) → (Fin c → Bool) → ℤ[X],
   (∀ a s, ∀ᶠ n : ℕ in atTop, (P a s).eval ((n:ℤ)+1) =
    (((univ : Finset (Fin r ⊕ Fin c × Bool → ZMod (n+1))).filter fun f =>
     let u : (Fin r ⊕ (i : Fin c) × Fin ((a i).val+2)) → ZMod (n+1)
      | .inl x => f (.inl x) | .inr ⟨i,t⟩ => f (.inr (i,false)) + (t.val:ZMod (n+1))
     let w : (Fin r ⊕ (i : Fin c) × Fin ((a i).val+2)) → ZMod (n+1)
      | .inl x => f (.inl x) | .inr ⟨i,t⟩ => f (.inr (i,true)) +
       if s i then (t.val:ZMod (n+1)) else (((a i).val+1:ℕ):ZMod (n+1))-(t.val:ZMod (n+1))
     Function.Injective u ∧ Function.Injective w ∧ ∀ i t, u (.inr ⟨i,t⟩) ≠ w (.inr ⟨i,t⟩)).card:ℤ)) ∧
   (∑ a : Fin c → Fin (d+1), if (∑ i, (a i).val)=d then ∑ s : Fin c → Bool,
    let v : ℤ := ((r+(∑ i, ((a i).val+1))+c:ℕ):ℤ)
    let k (h : ℕ) : ℤ := if h ≤ r+2*c then (P a s).coeff (r+2*c-h) else 0
    if g=0 then 48*k 0 else if g=1 then 48*k 1+24*v*(v-1)*k 0
    else if g=2 then 48*k 2+24*v*(v-1)*k 1+2*v*(v-1)*(v+1)*(3*v-2)*k 0
    else 48*k 3+24*v*(v-1)*k 2+2*v*(v-1)*(v+1)*(3*v-2)*k 1+v^2*(v-1)^2*(v+1)*(v+2)*k 0 else 0)=z

theorem isS_unique {d g r c : ℕ} {z₁ z₂ : ℤ} (h1 : isS d g r c z₁) (h2 : isS d g r c z₂) :
    z₁ = z₂ := by
  obtain ⟨P₁, hP₁, hz₁⟩ := h1
  obtain ⟨P₂, hP₂, hz₂⟩ := h2
  have hP : P₁ = P₂ := by
    funext a s
    apply polynomial_ext_eventual
    filter_upwards [hP₁ a s, hP₂ a s] with n e1 e2
    exact e1.trans e2.symm
  subst hP
  exact hz₁.symm.trans hz₂

lemma polynomial_eventual_eval {D V : Type*} [Fintype D] [Fintype V] (Q : Pattern D V) :
    ∀ᶠ n : ℕ in atTop, (SeatingPlacement.polynomial Q).eval ((n : ℤ) + 1) =
      ((placements (n := n + 1) Q).card : ℤ) := by
  classical
  have hpoly : SeatingPlacement.polynomial Q = characteristic (source Q) (target Q) (offset Q) univ := by
    unfold SeatingPlacement.polynomial
    congr!
  filter_upwards [eventual_eval (source Q) (target Q) (offset Q) univ] with n hn
  rw [hpoly, hn, placements_eq (n := n + 1) Q]

theorem isS_integer (d g r c : ℕ) (hg : g ≤ 3) :
    isS d g r c (SeatingNumericSamples.integer d g r c) := by
  refine ⟨fun a s => SeatingPlacement.polynomial (pattern (Fin r) (fun i => (a i).val + 1) s), ?_, ?_⟩
  · intro a s
    let w : Fin c → ℕ := fun i => (a i).val + 1
    let Q := pattern (Fin r) w s
    filter_upwards [polynomial_eventual_eval Q] with n hn
    change (SeatingPlacement.polynomial Q).eval ((n : ℤ) + 1) = _
    rw [hn]
    congr 2
    ext f
    simp only [placements, mem_filter, mem_univ, true_and, Valid]
    refine and_congr ?_ (and_congr ?_ ?_)
    · suffices h : (fun z => place f (Q.domain z)) = _ by rw [h]
      funext z
      rcases z with x | ⟨i, t⟩ <;> simp [Q, w, pattern, domain, place]
    · suffices h : (fun z => place f (Q.image z)) = _ by rw [h]
      funext z
      rcases z with x | ⟨i, t⟩
      · simp [Q, w, pattern, imagePt, place]
      · cases hs : s i <;> simp [Q, w, pattern, imagePt, place, hs]
    · constructor
      · intro hm i t
        have h := hm (.inr ⟨i, t⟩) (by simp [Q, pattern])
        cases hs : s i <;> simpa [Q, w, pattern, domain, imagePt, place, hs] using h
      · intro hm z hz
        rcases z with x | ⟨i, t⟩
        · simp [Q, pattern] at hz
        · have h := hm i t
          cases hs : s i <;> simpa [Q, w, pattern, domain, imagePt, place, hs] using h
  · unfold SeatingNumericSamples.integer
    rw [words_eq]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hd : (∑ i, (a i).val) = d
    · simp only [if_pos hd, words_eq]
      apply Finset.sum_congr rfl
      intro s _
      let w : Fin c → ℕ := fun i => (a i).val + 1
      let P := SeatingPlacement.polynomial (pattern (Fin r) w s)
      have hk : ∀ h : ℕ, (if h ≤ r + 2 * c then P.coeff (r + 2 * c - h) else 0) =
          SeatingFastJet.fastNum r w s h := by
        intro h
        rw [SeatingFastJet.num_eq r w s h]
        have hnc := SeatingEnumerateRods.numerator_correct r w s h
        have hcard : Fintype.card (Coord (Fin r) (Fin c)) = r + 2 * c := by
          simpa using (SeatingRods.coord_card (F := Fin r) (R := Fin c))
        rw [hcard, normalized] at hnc
        have hcast : (((if h ≤ r + 2 * c then P.coeff (r + 2 * c - h) else 0 : ℤ) : ℝ)) =
            (SeatingEnumerateRods.numerator r w s h : ℝ) := by
          split_ifs with hle
          · simpa [if_pos hle] using hnc
          · simpa [if_neg hle] using hnc
        exact_mod_cast hcast
      change (let v : ℤ := ((r + (∑ i, w i) + c : ℕ) : ℤ)
        let k (h : ℕ) : ℤ := if h ≤ r + 2 * c then P.coeff (r + 2 * c - h) else 0
        if g = 0 then 48 * k 0 else if g = 1 then 48 * k 1 + 24 * v * (v - 1) * k 0
        else if g = 2 then 48 * k 2 + 24 * v * (v - 1) * k 1 + 2 * v * (v - 1) * (v + 1) * (3 * v - 2) * k 0
        else 48 * k 3 + 24 * v * (v - 1) * k 2 + 2 * v * (v - 1) * (v + 1) * (3 * v - 2) * k 1 +
          v ^ 2 * (v - 1) ^ 2 * (v + 1) * (v + 2) * k 0) = SeatingFastJet.compute r w s g
      dsimp only
      simp only [hk]
      interval_cases g <;> rfl
    · simp [hd]

end SeatingSampleBridge
end


section

open SeatingAffineGraph SeatingCanonicalPlanes SeatingDeletionJets SeatingPlaneEvaluator SeatingBitEvaluator
open SeatingUnitPlanes SeatingPlaneKeys SeatingEnumerateRods SeatingFastUnique SeatingExactJet

namespace SeatingPackedNaturals

variable {r c : ℕ}

def tag (q : Plane (Seat r c)) : Plane ℕ := (number q.1,number q.2.1,q.2.2)

def natKey (n : ℕ) (q : Plane ℕ) := q.1+n*(q.2.1+n*intKey q.2.2)

lemma tagged_key (q : Plane (Seat r c)) : natKey (r+2*c) (tag q)=key q := rfl

lemma canon_tag (x y : Seat r c) (d : ℤ) : tag (@canon _ (seatOrder r c) x y d)=canon (number x) (number y) d := by
  unfold canon
  change tag (if number x≤number y then _ else _)=_
  split <;> rfl

lemma coord_tag (q : Plane (Seat r c)) (x : Seat r c) :
    number (@newCoord _ (seatOrder r c) q x)=newCoord (tag q) (number x) := by
  by_cases h : x=right q
  · subst x; simp [newCoord,tag,left,right]
  · change x≠q.2.1 at h
    have ne : number x≠number q.2.1 := fun e => h (number_inj e)
    simp [newCoord,h,tag,left,right,ne]

lemma bias_tag (q g : Plane (Seat r c)) : @newBias _ (seatOrder r c) q g=newBias (tag q) (tag g) := by
  by_cases a : g.2.1=q.2.1 <;> by_cases b : g.1=q.2.1 <;>
    simp [newBias,restricted,shift,left,right,bias,tag,number_inj.eq_iff,a,b]

lemma reduce_tag (q g : Plane (Seat r c)) :
    Option.map tag (@reduced _ (seatOrder r c) q g)=reduced (tag q) (tag g) := by
  let a := @newLeft _ (seatOrder r c) q g
  let b := @newRight _ (seatOrder r c) q g
  have la : number a=newLeft (tag q) (tag g) := coord_tag q (left g)
  have rb : number b=newRight (tag q) (tag g) := coord_tag q (right g)
  unfold reduced
  rw [←la,←rb,←bias_tag]
  by_cases h : a=b
  · have h' : number a=number b := congrArg number h
    dsimp only [a,b] at h
    simp only [if_pos h,if_pos h',Option.map_none]
  · have h' : number a≠number b := fun z => h (number_inj z)
    dsimp only [a,b] at h
    simp only [if_neg h,if_neg h',Option.map_some,canon_tag]
    rfl

lemma unique_map {A B : Type*} (f : A → B) (u : A → ℕ) (v : B → ℕ) (eq : ∀ x,v (f x)=u x)
    (mask : ℕ) (l : List A) : (unique u mask l).map f=unique v mask (l.map f) := by
  induction l generalizing mask with
  | nil => rfl
  | cons x l ih => cases h : mask.testBit (u x) <;> simp [unique,eq,h,ih]

lemma list_map (q : Plane (Seat r c)) (l : List (Plane (Seat r c))) :
    (l.filterMap (@reduced _ (seatOrder r c) q)).map tag=(l.map tag).filterMap (reduced (tag q)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : @reduced _ (seatOrder r c) q a with
    | none => have t := reduce_tag q a; rw [h] at t; simp [h,←t,ih]
    | some v => have t := reduce_tag q a; rw [h] at t; simp [h,←t,ih]

lemma map_cut (q : Plane (Seat r c)) (l : List (Plane (Seat r c))) :
    (@restrictList _ (seatOrder r c) key q l).map tag=restrictList (natKey (r+2*c)) (tag q) (l.map tag) := by
  unfold restrictList; rw [unique_map tag key (natKey (r+2*c)) tagged_key,list_map]

lemma fast_tag (j : ℕ) (l : List (Plane (Seat r c))) :
    @fast _ (seatOrder r c) key j l=fast (natKey (r+2*c)) j (l.map tag) := by
  induction j generalizing l with
  | zero => rfl
  | succ j outer =>
    induction l with
    | nil => simp [nil']
    | cons q l inner =>
      rw [List.map_cons,@cons' _ (seatOrder r c) key j q l,cons' (natKey (r+2*c)),inner,outer,map_cut]

def numerator (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  fast (natKey (r+2*c)) j ((arrangement r w s).map tag)

def compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  scaled (r+(∑ i,w i)+c : ℕ) (numerator r w s) j

lemma eq_compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    compute r w s j=SeatingFastJet.compute r w s j := by
  unfold compute SeatingFastJet.compute
  have h : numerator r w s=SeatingFastJet.fastNum r w s := funext fun h => (fast_tag h (arrangement r w s)).symm
  rw [h]

end SeatingPackedNaturals

end

section

open Finset

namespace SeatingRadixCount

variable {A B : Type*}

def mask (key : A → ℕ) : List A → ℕ
  | [] => 0
  | x::xs => (1 <<< (8*key x)) ||| mask key xs

lemma bits (key : A → ℕ) (l : List A) (i : ℕ) :
    (mask key l).testBit i=true ↔ ∃ x∈l,8*key x=i := by
  induction l with
  | nil => simp [mask]
  | cons x l ih =>
    simp only [mask,Nat.testBit_or,Bool.or_eq_true,List.mem_cons]
    have one : (1 <<< (8*key x)).testBit i=true ↔ 8*key x=i := by
      rw [Nat.shiftLeft_eq,one_mul]
      by_cases h : 8*key x=i
      · subst i; simp
      · simp [Nat.testBit_two_pow_of_ne,h]
    rw [one,ih]
    constructor
    · rintro (h|⟨y,hy,h⟩)
      · exact ⟨x,Or.inl rfl,h⟩
      · exact ⟨y,Or.inr hy,h⟩
    · rintro ⟨y,eq|hy,h⟩
      · subst y; exact Or.inl h
      · exact Or.inr ⟨y,hy,h⟩

lemma encoded [DecidableEq A] (key : A → ℕ) (hk : Function.Injective key) (l : List A) :
    mask key l=∑ x∈l.toFinset,2^(8*key x) := by
  let m := mask key l
  have eq : m.bitIndices.toFinset=l.toFinset.image (fun x => 8*key x) := by
    ext i; simp only [m,List.mem_toFinset,Nat.mem_bitIndices,bits,mem_image]
  calc
    _ = (m.bitIndices.map (fun i => 2^i)).sum := (Nat.sum_map_two_pow_bitIndices m).symm
    _ = ∑ i∈m.bitIndices.toFinset,2^i := (List.sum_toFinset _ Nat.bitIndices_nodup).symm
    _ = _ := by
      rw [eq]; apply sum_image; intro a _ b _ same; change 8*key a=8*key b at same; apply hk; omega

lemma each (i : ℕ) : 2^(8*i) ≡ 1 [MOD 255] := by
  rw [pow_mul]
  simpa using (show 2^8 ≡ 1 [MOD 255] by decide).pow i

lemma cardinal_mod [DecidableEq A] (key : A → ℕ) (S : Finset A) :
    (∑ x∈S,2^(8*key x)) ≡ S.card [MOD 255] := by
  induction S using Finset.induction_on with
  | empty => simpa using (Nat.ModEq.refl (n:=255) 0)
  | insert x S hx ih => rw [sum_insert hx,card_insert_of_notMem hx,Nat.add_comm S.card]; exact (each _).add ih

/-- In base 256 all occupied digits are one, so reduction modulo 255 counts distinct
occupied cells in one integer operation whenever fewer than 255 cells occur. -/
theorem count [DecidableEq A] (key : A → ℕ) (hk : Function.Injective key) (l : List A) (short : l.length<255) :
    mask key l % 255=l.toFinset.card := by
  rw [encoded key hk]
  exact Eq.trans (cardinal_mod key l.toFinset) (Nat.mod_eq_of_lt (l.toFinset_card_le.trans_lt short))

lemma mask_map (f : A → B) (k : A → ℕ) (v : B → ℕ) (eq : ∀ x,v (f x)=k x) (l : List A) :
    mask v (l.map f)=mask k l := by induction l <;> simp_all [mask]

end SeatingRadixCount

end

section

open SeatingFastUnique SeatingPlaneEvaluator SeatingCanonicalPlanes SeatingBitEvaluator SeatingRadixCount
open SeatingPackedNaturals SeatingUnitPlanes SeatingPlaneKeys SeatingExactJet SeatingEnumerateRods

namespace SeatingRadixJets

variable {V : Type*} [LinearOrder V]

def two (key : Plane V → ℕ) : List (Plane V) → ℤ
  | [] => 0
  | q::qs => two key qs+((mask key (qs.filterMap (reduced q))%255:ℕ):ℤ)

def three (key : Plane V → ℕ) : List (Plane V) → ℤ
  | [] => 0
  | q::qs => three key qs-two key (restrictList key q qs)

lemma length_unique {A : Type*} (key : A → ℕ) (b : ℕ) (l : List A) : (unique key b l).length≤l.length := by
  induction l generalizing b with
  | nil => simp [unique]
  | cons x xs ih =>
    cases h : b.testBit (key x) <;> simp only [unique,h,Bool.false_eq_true,if_false,if_true,List.length_cons]
    · exact Nat.succ_le_succ (ih _)
    · exact (ih _).trans (Nat.le_succ _)

lemma size_restrict (key : Plane V → ℕ) (hk : Function.Injective key) (q : Plane V) (l : List (Plane V)) :
    (restrictList key q l).length=(l.filterMap (reduced q)).toFinset.card := by
  unfold restrictList
  rw [←List.toFinset_card_of_nodup (SeatingFastUnique.nodup key hk 0 (l.filterMap (reduced q)))]
  congr 1; ext x; simp [mem_unique key hk]

lemma two_eq (key : Plane V → ℕ) (hk : Function.Injective key) (l : List (Plane V)) (h : l.length<255) :
    two key l=fast key 2 l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have short : l.length<255 := by simp only [List.length_cons] at h; omega
    rw [two,show 2=1+1 by decide,cons',ih short,count key hk _ ((List.length_filterMap_le _ _).trans_lt short)]
    simp only [fast,sub_neg_eq_add,size_restrict key hk]

lemma three_eq (key : Plane V → ℕ) (hk : Function.Injective key) (l : List (Plane V)) (h : l.length<255) :
    three key l=fast key 3 l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have short : l.length<255 := by simp only [List.length_cons] at h; omega
    have small : (restrictList key q l).length<255 :=
      (length_unique key 0 _).trans_lt ((List.length_filterMap_le _ _).trans_lt short)
    rw [three,show 3=2+1 by decide,cons',ih short,two_eq key hk _ small]

variable {r c : ℕ}

lemma two_tag (l : List (Plane (Seat r c))) :
    @two _ (seatOrder r c) key l=two (natKey (r+2*c)) (l.map tag) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons,two,ih,←list_map,mask_map tag key (natKey (r+2*c)) tagged_key]

lemma three_tag (l : List (Plane (Seat r c))) :
    @three _ (seatOrder r c) key l=three (natKey (r+2*c)) (l.map tag) := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.map_cons,@three.eq_2 _ (seatOrder r c),three.eq_2,ih,two_tag,map_cut]

def num (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  let l := (arrangement r w s).map tag
  if l.length<255 then match j with
    | 2 => two (natKey (r+2*c)) l
    | 3 => three (natKey (r+2*c)) l
    | j => fast (natKey (r+2*c)) j l
  else fast (natKey (r+2*c)) j l

theorem num_eq (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    num r w s j=SeatingFastJet.fastNum r w s j := by
  let l := arrangement r w s
  unfold num SeatingFastJet.fastNum
  change (if (l.map tag).length<255 then _ else _)=_
  by_cases h : l.length<255
  · rw [if_pos (by simpa using h)]
    rcases j with _|_|_|_|j
    · exact (fast_tag 0 l).symm
    · exact (fast_tag 1 l).symm
    · exact (two_tag l).symm.trans (@two_eq _ (seatOrder r c) key injective l h)
    · exact (three_tag l).symm.trans (@three_eq _ (seatOrder r c) key injective l h)
    · exact (fast_tag _ l).symm
  · rw [if_neg (by simpa using h)]; exact (fast_tag _ l).symm

def compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  scaled (r+(∑ i,w i)+c : ℕ) (num r w s) j

theorem compute_eq (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    compute r w s j=SeatingFastJet.compute r w s j := by unfold compute SeatingFastJet.compute; rw [funext (num_eq r w s)]

end SeatingRadixJets

end

section

open Finset SeatingFiniteWords

namespace SeatingMaskedSamples

def integer (d g r c : ℕ) :=
  words (Fin (d+1)) c (fun a => if ∑ i,(a i).val=d then
    words Bool c (fun s => SeatingRadixJets.compute r (fun i => (a i).val+1) s g) else (0:ℤ))

lemma same (d g r c : ℕ) : integer d g r c=SeatingNumericSamples.integer d g r c := by
  unfold integer SeatingNumericSamples.integer
  simp_rw [SeatingRadixJets.compute_eq]

end SeatingMaskedSamples

end

section

open Finset SeatingRodEquivalence SeatingRods SeatingFastJet
open scoped Classical

namespace SeatingSignOrbits

def weight {c : ℕ} (s : Fin c → Bool) := (univ.filter (fun i => s i=true)).card

def standard (c b : ℕ) (i : Fin c) := decide (i.val<b)

lemma wt_le {c : ℕ} (s : Fin c → Bool) : weight s≤c := by
  simpa [weight] using (univ.filter (fun i => s i=true)).card_le_univ

lemma card_pos {c : ℕ} (s : Fin c → Bool) : Fintype.card {i // s i=true}=weight s := by simp [weight,Fintype.card_subtype]

lemma standard_wt (c b : ℕ) (h : b≤c) : weight (standard c b)=b := by
  let e : {i // standard c b i=true} ≃ Fin b := {
    toFun := fun i => ⟨i.val.val,of_decide_eq_true i.property⟩
    invFun := fun i => ⟨⟨i.val,i.isLt.trans_le h⟩,decide_eq_true i.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [←card_pos,Fintype.card_congr e,Fintype.card_fin]

theorem exchange {c : ℕ} (s t : Fin c → Bool) (h : weight s=weight t) :
    ∃ e : Equiv.Perm (Fin c), t=s ∘ e := by
  let p (i : Fin c) := s i=true
  let q (i : Fin c) := t i=true
  have plus : Fintype.card (Subtype q)=Fintype.card (Subtype p) := (card_pos t).trans (h.symm.trans (card_pos s).symm)
  have minus : Fintype.card {i // ¬q i}=Fintype.card {i // ¬p i} := by simp only [Fintype.card_subtype_compl,plus]
  let a := Fintype.equivOfCardEq plus
  let b := Fintype.equivOfCardEq minus
  let e := (Equiv.sumCompl q).symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl p))
  refine ⟨e,funext fun i => ?_⟩
  obtain ⟨z,rfl⟩ := (Equiv.sumCompl q).surjective i
  change t ((Equiv.sumCompl q) z)=s (e ((Equiv.sumCompl q) z))
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases z with
  | inl u =>
    simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact u.property.trans (a u).property.symm
  | inr u =>
    simp only [Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
    have l : t u.val=false := Bool.eq_false_iff.mpr u.property
    have k : s (b u).val=false := Bool.eq_false_iff.mpr (b u).property
    exact l.trans k.symm

/-- Permuting equal-width single-edge rods leaves every coefficient of the profile fixed.
Evaluating the orientations in a canonical order requires only c+1 signed profiles. -/
lemma unit_sort (r c : ℕ) (s : Fin c → Bool) (j : ℕ) (hj : j≤3) :
    compute r (fun _ : Fin c => 1) s j=compute r (fun _ : Fin c => 1) (standard c (weight s)) j := by
  obtain ⟨e,he⟩ := exchange s (standard c (weight s)) (standard_wt _ _ (wt_le s)).symm
  have jets := jet_equiv (Equiv.refl (Fin r)) e (fun _ : Fin c => 1) s j
  have l := correct r c (fun _ : Fin c => 1) s j hj
  have k := correct r c (fun _ : Fin c => 1) (standard c (weight s)) j hj
  rw [he] at k
  have same : (compute r (fun _ : Fin c => 1) s j:ℝ)=(compute r (fun _ : Fin c => 1) (s ∘ e) j:ℝ) :=
    l.trans ((congrArg (fun x : ℝ => 48*x) jets).trans k.symm)
  rw [he]; exact_mod_cast same

end SeatingSignOrbits

end

section

open Finset SeatingFiniteWords SeatingSignOrbits

namespace SeatingOrderedSamples

lemma unit_excess (r c g : ℕ) : SeatingNumericSamples.integer 0 g r c=
    words Bool c (fun s => SeatingFastJet.compute r (fun _ => 1) s g) := by
  have z (a : Fin c → Fin (0+1)) (i : Fin c) : (a i).val=0 := by have := (a i).isLt; omega
  unfold SeatingNumericSamples.integer
  rw [words_eq]
  simp_rw [z]
  simp

/-- For the zero-excess profiles, a table indexed only by the number of positive signs
supplies a certificate for all orientations, including the empty family. -/
theorem certify (r c g : ℕ) (hg : g≤3) (W : ℕ→ℤ)
    (checked : ∀ b,b≤c → SeatingRadixJets.compute r (fun _ : Fin c => 1) (standard c b) g=W b) :
    SeatingNumericSamples.integer 0 g r c=words Bool c (fun s => W (weight s)) := by
  rw [unit_excess]
  apply congrArg (words Bool c)
  funext s
  rw [unit_sort r c s g hg,←SeatingRadixJets.compute_eq,checked _ (wt_le s)]

end SeatingOrderedSamples

end

section

open Finset SeatingPlacement SeatingRods SeatingEnumerateRods SeatingUnitPlanes SeatingPlaneKeys
open SeatingCanonicalPlanes SeatingDeletionJets SeatingBitEvaluator SeatingPackedNaturals SeatingRadixJets
open SeatingSignOrbits SeatingExactJet

namespace SeatingSharedBase

abbrev P := Plane ℕ

def own (r : ℕ) (q : P) : Bool := decide (r≤q.1 ∧ q.2.1=q.1+1 ∧ (q.1-r)%2=0)
def before (r n : ℕ) (q h : P) : Bool :=
  if own r q=own r h then decide (natKey n q≤natKey n h) else own r q

def putIn {A : Type*} (cmp : A → A → Bool) (x : A) : List A → List A
  | [] => [x]
  | y::ys => if cmp x y then x::y::ys else y::putIn cmp x ys

def canonical {A : Type*} (cmp : A → A → Bool) : List A → List A
  | [] => []
  | x::xs => putIn cmp x (canonical cmp xs)

lemma put_perm {A : Type*} (cmp : A → A → Bool) (x : A) (l : List A) : (putIn cmp x l).Perm (x::l) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    unfold putIn; split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y l)

lemma canonical_perm {A : Type*} (cmp : A → A → Bool) (l : List A) : (canonical cmp l).Perm l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact (put_perm cmp x _).trans (List.Perm.cons x ih)

def ordered (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) :=
  canonical (fun q h => before r (r+2*c) (tag q) (tag h)) (arrangement r w s)

def raw (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) := (ordered r w s).map tag

open scoped Classical in
lemma reorder {D V : Type*} [LinearOrder V] [Fintype D] [Fintype V] (P : Pattern D V)
    (k : Plane V → ℕ) (hk : Function.Injective k) (L M : List D) (a : ∀ i,i∈L)
    (m : ∀ i,i∈M ↔ i∈P.moving) (cmp : Plane V → Plane V → Bool) (j : ℕ) :
    fast k j (build L M P.domain P.image)=fast k j (canonical cmp (build L M P.domain P.image)) := by
  let z := build L M P.domain P.image
  have perm := canonical_perm cmp z
  have eq : (canonical cmp z).toFinset=z.toFinset := by ext v; simp only [List.mem_toFinset]; exact perm.mem_iff
  have ord : Ordered z.toFinset := by
    dsimp only [z]; rw [toFinset_build P L M a m]; exact sorted _ _ _ _
  have nodup : z.Nodup := build_nodup ..
  have h0 := SeatingBitEvaluator.correct k hk j z nodup ord
  have h1 := SeatingBitEvaluator.correct k hk j (canonical cmp z) (perm.nodup_iff.mpr nodup) (eq ▸ ord)
  rw [eq] at h1
  exact_mod_cast h0.trans h1.symm

lemma reordered (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    SeatingFastJet.fastNum r w s j=@fast _ (seatOrder r c) key j (ordered r w s) :=
  @reorder _ _ (seatOrder r c) _ _ (pattern (Fin r) w s) key SeatingPlaneKeys.injective (vertices r w)
    (rods r w) (all_vertices w) (active_rods w s) _ j

def corrections (n : ℕ) (base : List P) : List P → ℤ
  | [] => 0
  | q::qs => corrections n base qs+two (natKey n) (restrictList (natKey n) q (qs++base))

lemma three_split (n : ℕ) (headPlanes base : List P) :
    three (natKey n) (headPlanes++base)=three (natKey n) base-corrections n base headPlanes := by
  induction headPlanes with
  | nil => simp [corrections]
  | cons q l ih => simp only [List.cons_append,three,ih,corrections]; ring

def fromBase (n : ℕ) (headPlanes base : List P) (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => -((headPlanes.length+base.length:ℕ):ℤ)
  | 2 => two (natKey n) (headPlanes++base)
  | _+3 => b-corrections n base headPlanes

/-- The expensive cubic coefficient of the two disjoint layers of constraints can be
verified once and reused by every orientation of these rods. -/
theorem unit_value (r c : ℕ) (s : Fin c → Bool) (pre base : List P) (b : ℤ)
    (listed : raw r (fun _ : Fin c => 1) s=pre++base) (hsize : (pre++base).length<255)
    (hb : three (natKey (r+2*c)) base=b) :
    SeatingRadixJets.compute r (fun _ : Fin c => 1) s 3=scaled (r+2*c : ℕ) (fromBase (r+2*c) pre base b) 3 := by
  let w : Fin c → ℕ := fun _ => 1
  let l := ordered r w s
  have tagged : l.map tag=pre++base := listed
  have short : l.length<255 := by simpa [←tagged] using hsize
  have one' : SeatingFastJet.fastNum r w s 1=-((pre.length+base.length:ℕ):ℤ) := by
    rw [reordered]
    change -(l.length:ℤ)=_
    have len := congrArg List.length tagged
    simp only [List.length_map,List.length_append] at len; rw [len]
  have two' : SeatingFastJet.fastNum r w s 2=two (natKey (r+2*c)) (pre++base) := by
    rw [reordered,←@two_eq _ (seatOrder r c) key SeatingPlaneKeys.injective l short,two_tag,tagged]
  have three' : SeatingFastJet.fastNum r w s 3=b-corrections (r+2*c) base pre := by
    rw [reordered,←@three_eq _ (seatOrder r c) key SeatingPlaneKeys.injective l short,three_tag,tagged,three_split,hb]
  have zero' : SeatingFastJet.fastNum r w s 0=1 := rfl
  rw [SeatingRadixJets.compute_eq]
  unfold SeatingFastJet.compute
  have v : r+(∑ i : Fin c,w i)+c=r+2*c := by simp [w]; omega
  change scaled (r+(∑ i : Fin c,w i)+c : ℕ) (SeatingFastJet.fastNum r w s) 3=_
  rw [v]
  simp only [scaled,one',two',three',zero',fromBase]

end SeatingSharedBase

end


section

open SeatingCanonicalPlanes SeatingPlaneEvaluator SeatingDeletionJets SeatingAffineGraph SeatingRadixCount
open SeatingPackedNaturals SeatingRadixJets SeatingBitEvaluator SeatingSharedBase

namespace SeatingCachedMasks

abbrev Entry := P × ℕ

def digit (n : ℕ) (p : Option P) : ℕ :=
  match p with
  | none => 0
  | some q => 1 <<< (8*natKey n q)

def original (g : P) : Option P := if g.1=g.2.1 then none else some (canon g.1 g.2.1 g.2.2)

def cache (n : ℕ) (g : P) : Entry := (g,digit n (original g))

lemma untouched (q g : P) (l : g.1≠q.2.1) (r : g.2.1≠q.2.1) : reduced q g=original g := by
  simp [reduced,newLeft,newRight,newCoord,newBias,restricted,shift,original,left,right,bias,l,r]

def projected (n : ℕ) (q : P) (g : Entry) : ℕ :=
  if g.1.1=q.2.1 ∨ g.1.2.1=q.2.1 then digit n (reduced q g.1) else g.2

def maskFor (n : ℕ) (q : P) : List Entry → ℕ
  | [] => 0
  | g::gs => projected n q g ||| maskFor n q gs

lemma projected_cache (n : ℕ) (q g : P) : projected n q (cache n g)=digit n (reduced q g) := by
  change (if g.1=q.2.1 ∨ g.2.1=q.2.1 then _ else _)=_
  split
  · rfl
  · rename_i h
    rw [untouched q g (fun e => h (Or.inl e)) (fun e => h (Or.inr e))]; rfl

lemma masked (n : ℕ) (q : P) (l : List P) : maskFor n q (l.map (cache n))=
    mask (natKey n) (l.filterMap (reduced q)) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.map_cons,maskFor,projected_cache,ih]
    cases e : reduced q g <;> simp [List.filterMap_cons,e,digit,mask]

def pairSum (n : ℕ) : List Entry → ℤ
  | [] => 0
  | q::qs => pairSum n qs+((maskFor n q.1 qs%255:ℕ):ℤ)

def fastTwo (n : ℕ) (l : List P) := pairSum n (l.map (cache n))

lemma correct_two (n : ℕ) (l : List P) : fastTwo n l=two (natKey n) l := by
  unfold fastTwo
  induction l with
  | nil => rfl
  | cons q l ih => simp only [List.map_cons,pairSum,cache,ih,masked,two]

def fastThree (n : ℕ) : List P → ℤ
  | [] => 0
  | q::qs => fastThree n qs-fastTwo n (restrictList (natKey n) q qs)

lemma correct_three (n : ℕ) (l : List P) : fastThree n l=three (natKey n) l := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [fastThree,three,ih,correct_two]

def fastCorrections (n : ℕ) (base : List P) : List P → ℤ
  | [] => 0
  | q::qs => fastCorrections n base qs+fastTwo n (restrictList (natKey n) q (qs++base))

lemma correct_corrections (n : ℕ) (base pre : List P) : fastCorrections n base pre=corrections n base pre := by
  induction pre with
  | nil => rfl
  | cons q l ih => rw [fastCorrections,corrections,ih,correct_two]

end SeatingCachedMasks

end

section

open SeatingCachedMasks SeatingCanonicalPlanes SeatingSharedBase SeatingPlaneEvaluator
open SeatingPackedNaturals SeatingBitEvaluator SeatingRadixJets

namespace SeatingPivotMasks

def hit (v : ℕ) (g : Entry) : Prop := g.1.1=v ∨ g.1.2.1=v
instance (v : ℕ) (g : Entry) : Decidable (hit v g) := inferInstanceAs (Decidable (_ ∨ _))

structure Bucket where
  stable : ℕ
  incident : List Entry
  total : ℤ

def scan (n v : ℕ) : List Entry → Bucket
  | [] => ⟨0,[],0⟩
  | q::qs =>
    let b := scan n v qs
    let score := if q.1.2.1=v then b.total+(((b.stable ||| maskFor n q.1 b.incident)%255:ℕ):ℤ) else b.total
    if hit v q then ⟨b.stable,q::b.incident,score⟩ else ⟨q.2 ||| b.stable,b.incident,score⟩

lemma scan_mask (n : ℕ) (q : P) (l : List Entry) :
    (scan n q.2.1 l).stable ||| maskFor n q (scan n q.2.1 l).incident=maskFor n q l := by
  induction l with
  | nil => simp [scan,maskFor]
  | cons g l ih =>
    by_cases h : hit q.2.1 g
    · have commute (a b c : ℕ) : a ||| (b ||| c)=b ||| (a ||| c) := by
        rw [←Nat.lor_assoc,Nat.lor_comm a b,Nat.lor_assoc]
      simp only [scan,if_pos h,maskFor]
      rw [commute]
      exact
        congrArg (fun x => projected n q g ||| x) ih
    · have hg : projected n q g=g.2 := if_neg h
      simpa only [scan,if_neg h,maskFor,hg,Nat.lor_assoc] using congrArg (fun x => g.2 ||| x) ih

def subsetTotal (n : ℕ) (p : ℕ → Bool) : List Entry → ℤ
  | [] => 0
  | q::qs => subsetTotal n p qs+(if p q.1.2.1 then ((maskFor n q.1 qs%255:ℕ):ℤ) else 0)

lemma scan_total (n v : ℕ) (l : List Entry) :
    (scan n v l).total=subsetTotal n (fun a => a==v) l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases e : q.1.2.1=v
    · subst v
      simp only [scan,subsetTotal,beq_self_eq_true,if_true,scan_mask,ih]
      split <;> rfl
    · have eb : (q.1.2.1==v)=false := by simpa using e
      simp only [scan,subsetTotal,eb,if_neg e,Bool.false_eq_true,if_false,add_zero,ih]
      split <;> rfl

def groups (n : ℕ) (l : List Entry) : ℕ → ℤ
  | 0 => 0
  | j+1 => groups n l j+(scan n j l).total

lemma split_subset (n j : ℕ) (l : List Entry) :
    subsetTotal n (fun a => decide (j≤a)) l=subsetTotal n (fun a => a==j) l+
      subsetTotal n (fun a => decide (j+1≤a)) l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [subsetTotal,decide_eq_true_eq,beq_iff_eq,ih]
    rcases lt_trichotomy q.1.2.1 j with h|eq|h
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]; ring
    · rw [if_pos (by omega),if_pos eq,if_neg (by omega)]; ring
    · rw [if_pos (by omega),if_neg (by omega),if_pos (by omega)]; ring

lemma grouped (n j : ℕ) (l : List Entry) : groups n l j+subsetTotal n (fun a => decide (j≤a)) l=pairSum n l := by
  induction j with
  | zero =>
    simp only [groups,zero_add]
    induction l with
    | nil => rfl
    | cons q qs ih =>
      simp only [pairSum,subsetTotal,Nat.zero_le,decide_true,if_true] at ih ⊢
      rw [ih]
  | succ j ih => rw [groups,add_assoc,scan_total,←split_subset,ih]

/-- Once a pivot coordinate is fixed, all planes missing it contribute a single
shared mask throughout the contraction scan. -/
def pairs (n : ℕ) (l : List P) : ℤ :=
  let entries := l.map (cache n)
  groups n entries n+subsetTotal n (fun a => decide (n≤a)) entries

lemma correct (n : ℕ) (l : List P) : pairs n l=two (natKey n) l :=
  (grouped n n _).trans (correct_two n l)

def cubic (n : ℕ) : List P → ℤ
  | [] => 0
  | q::qs => cubic n qs-pairs n (restrictList (natKey n) q qs)

lemma cubic_eq (n : ℕ) (l : List P) : cubic n l=three (natKey n) l := by
  induction l <;> simp_all only [cubic,three,correct]

def delta (n : ℕ) (base : List P) : List P → ℤ
  | [] => 0
  | q::qs => delta n base qs+pairs n (restrictList (natKey n) q (qs++base))

lemma delta_eq (n : ℕ) (base pre : List P) : delta n base pre=corrections n base pre := by
  induction pre <;> simp_all only [delta,corrections,correct]

end SeatingPivotMasks

end

section

open SeatingSharedBase SeatingPackedNaturals SeatingRadixJets SeatingBitEvaluator SeatingExactJet
open SeatingPivotMasks

namespace SeatingPivotBlocks

def piece (n : ℕ) (base : List P) : ℕ → List P → ℤ
  | 0,_ => 0
  | _+1,[] => 0
  | k+1,q::qs => pairs n (restrictList (natKey n) q (qs++base))+piece n base k qs

lemma split (n : ℕ) (base l : List P) (k : ℕ) :
    delta n base l=piece n base k l+delta n base (l.drop k) := by
  induction k generalizing l with
  | zero => simp [piece]
  | succ k ih =>
    cases l with
    | nil => simp [delta,piece]
    | cons q qs =>
      simp only [piece,delta,List.drop_succ_cons]
      rw [ih qs]; ring

lemma window (n : ℕ) (base l : List P) (i k : ℕ) (a b : ℤ)
    (t : piece n base k (l.drop i)=a) (rest : delta n base (l.drop (i+k))=b) :
    delta n base (l.drop i)=a+b := by
  rw [split n base (l.drop i) k,t,List.drop_drop,rest]

lemma chunk {n : ℕ} {base l : List P} {i : ℕ} (k : ℕ) (a : ℤ) {b : ℤ}
    (rest : delta n base (l.drop (i+k))=b) (t : piece n base k (l.drop i)=a) :
    delta n base (l.drop i)=a+b := window n base l i k a b t rest

lemma last (n : ℕ) (base l : List P) (i : ℕ) (h : l.length ≤ i) : delta n base (l.drop i)=0 := by
  rw [List.drop_eq_nil_iff.mpr h]; rfl

lemma base_eq (n : ℕ) (l : List P) : three (natKey n) l= -delta n [] l := by
  induction l with
  | nil => simp [three,delta]
  | cons q qs ih =>
    simp only [three,delta,List.append_nil,SeatingPivotMasks.correct,ih]; ring

lemma unit_scaled (n : ℕ) (pre base : List P) (b : ℤ) :
    scaled n (fromBase n pre base b) 3=
    48*(b-delta n base pre)+24*(n:ℤ)*(n-1)*pairs n (pre++base)
      -2*(n:ℤ)*(n-1)*(n+1)*(3*n-2)*(pre.length+base.length:ℕ)
      +(n:ℤ)^2*(n-1)^2*(n+1)*(n+2) := by
  simp only [scaled,fromBase,SeatingPivotMasks.correct,delta_eq]
  ring

end SeatingPivotBlocks

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase0x0

def base : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (0+2*0)) base=0 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 0 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 0 0 (standard 0 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 0 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase0x0

namespace SeatingCertifiedSamples

theorem s_0_3_0_0 : SeatingNumericSamples.integer 0 3 0 0=0 := by
  rw [certify 0 0 3 (by decide) SeatingCase0x0.values SeatingCase0x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase0x1

def base : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (0+2*1)) base=0 := by decide +kernel

def pre0 : List P := [(0,1,-1),(0,1,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 1 => 1) (standard 1 0) 3=-48 := by
  have h : raw 0 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 0 1 (standard 1 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(0,1,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 1 => 1) (standard 1 1) 3=0 := by
  have h : raw 0 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 0 1 (standard 1 1) pre1 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -48
  | 1 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 0 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase0x1

namespace SeatingCertifiedSamples

theorem s_0_3_0_1 : SeatingNumericSamples.integer 0 3 0 1=-48 := by
  rw [certify 0 1 3 (by decide) SeatingCase0x1.values SeatingCase0x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase1x0

def base : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (1+2*0)) base=0 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 1 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 1 0 (standard 0 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 1 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase1x0

namespace SeatingCertifiedSamples

theorem s_0_3_1_0 : SeatingNumericSamples.integer 0 3 1 0=0 := by
  rw [certify 1 0 3 (by decide) SeatingCase1x0.values SeatingCase1x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase0x2

def base : List P := [(0,2,0),(1,3,0),(0,2,-1),(1,3,-1),(0,2,1),(1,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (0+2*2)) base=0 := by decide +kernel

def pre0 : List P := [(0,1,-1),(2,3,-1),(0,1,1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 2 => 1) (standard 2 0) 3=480 := by
  have h : raw 0 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 0 2 (standard 2 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 2 => 1) (standard 2 1) 3=192 := by
  have h : raw 0 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 0 2 (standard 2 1) pre1 base (0) h (by decide) base_value]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 2 => 1) (standard 2 2) 3=48 := by
  have h : raw 0 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 0 2 (standard 2 2) pre2 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 480
  | 1 => 192
  | 2 => 48
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 0 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase0x2

namespace SeatingCertifiedSamples

theorem s_0_3_0_2 : SeatingNumericSamples.integer 0 3 0 2=912 := by
  rw [certify 0 2 3 (by decide) SeatingCase0x2.values SeatingCase0x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase1x1

def base : List P := [(0,1,0),(0,2,0),(0,1,-1),(0,2,-1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (1+2*1)) base=0 := by decide +kernel

def pre0 : List P := [(1,2,-1),(1,2,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 1 => 1) (standard 1 0) 3=144 := by
  have h : raw 1 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 1 1 (standard 1 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(1,2,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 1 => 1) (standard 1 1) 3=-96 := by
  have h : raw 1 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 1 1 (standard 1 1) pre1 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 144
  | 1 => -96
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 1 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase1x1

namespace SeatingCertifiedSamples

theorem s_0_3_1_1 : SeatingNumericSamples.integer 0 3 1 1=48 := by
  rw [certify 1 1 3 (by decide) SeatingCase1x1.values SeatingCase1x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase2x0

def base : List P := [(0,1,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (2+2*0)) base=0 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 2 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 2 0 (standard 0 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 2 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase2x0

namespace SeatingCertifiedSamples

theorem s_0_3_2_0 : SeatingNumericSamples.integer 0 3 2 0=0 := by
  rw [certify 2 0 3 (by decide) SeatingCase2x0.values SeatingCase2x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase0x3

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (0+2*3)) base=-360 := by decide +kernel

def pre0 : List P := [(0,1,-1),(2,3,-1),(4,5,-1),(0,1,1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 0) 3=912 := by
  have h : raw 0 (fun _ : Fin 3 => 1) (standard 3 0)=pre0++base := by decide +kernel
  rw [unit_value 0 3 (standard 3 0) pre0 base (-360) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 1) 3=864 := by
  have h : raw 0 (fun _ : Fin 3 => 1) (standard 3 1)=pre1++base := by decide +kernel
  rw [unit_value 0 3 (standard 3 1) pre1 base (-360) h (by decide) base_value]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0),(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 2) 3=720 := by
  have h : raw 0 (fun _ : Fin 3 => 1) (standard 3 2)=pre2++base := by decide +kernel
  rw [unit_value 0 3 (standard 3 2) pre2 base (-360) h (by decide) base_value]
  decide +kernel

def pre3 : List P := [(0,1,0),(2,3,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 3) 3=528 := by
  have h : raw 0 (fun _ : Fin 3 => 1) (standard 3 3)=pre3++base := by decide +kernel
  rw [unit_value 0 3 (standard 3 3) pre3 base (-360) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 912
  | 1 => 864
  | 2 => 720
  | 3 => 528
  | _ => 0

lemma checked (b : ℕ) (hb : b≤3) : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3

end SeatingCase0x3

namespace SeatingCertifiedSamples

theorem s_0_3_0_3 : SeatingNumericSamples.integer 0 3 0 3=6192 := by
  rw [certify 0 3 3 (by decide) SeatingCase0x3.values SeatingCase0x3.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase1x2

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,3,1),(2,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (1+2*2)) base=-168 := by decide +kernel

def pre0 : List P := [(1,2,-1),(3,4,-1),(1,2,1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 2 => 1) (standard 2 0) 3=1632 := by
  have h : raw 1 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 1 2 (standard 2 0) pre0 base (-168) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(1,2,0),(3,4,-1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 2 => 1) (standard 2 1) 3=1248 := by
  have h : raw 1 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 1 2 (standard 2 1) pre1 base (-168) h (by decide) base_value]
  decide +kernel

def pre2 : List P := [(1,2,0),(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 1 (fun _ : Fin 2 => 1) (standard 2 2) 3=816 := by
  have h : raw 1 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 1 2 (standard 2 2) pre2 base (-168) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 1632
  | 1 => 1248
  | 2 => 816
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 1 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase1x2

namespace SeatingCertifiedSamples

theorem s_0_3_1_2 : SeatingNumericSamples.integer 0 3 1 2=4944 := by
  rw [certify 1 2 3 (by decide) SeatingCase1x2.values SeatingCase1x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase2x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (2+2*1)) base=-30 := by decide +kernel

def pre0 : List P := [(2,3,-1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 1 => 1) (standard 1 0) 3=624 := by
  have h : raw 2 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 2 1 (standard 1 0) pre0 base (-30) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 2 (fun _ : Fin 1 => 1) (standard 1 1) 3=96 := by
  have h : raw 2 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 2 1 (standard 1 1) pre1 base (-30) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 624
  | 1 => 96
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 2 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase2x1

namespace SeatingCertifiedSamples

theorem s_0_3_2_1 : SeatingNumericSamples.integer 0 3 2 1=720 := by
  rw [certify 2 1 3 (by decide) SeatingCase2x1.values SeatingCase2x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase3x0

def base : List P := [(0,1,0),(0,2,0),(1,2,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (3+2*0)) base=0 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 3 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 3 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 3 0 (standard 0 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 3 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase3x0

namespace SeatingCertifiedSamples

theorem s_0_3_3_0 : SeatingNumericSamples.integer 0 3 3 0=0 := by
  rw [certify 3 0 3 (by decide) SeatingCase3x0.values SeatingCase3x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase0x4

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1)]

private lemma bulk36 : delta 8 [] (base.drop 36)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk24 : delta 8 [] (base.drop 24)=208 :=
  chunk 12 208 bulk36 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 8 [] (base.drop 9)=2135 :=
  chunk 15 1927 bulk24 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 8 [] (base.drop 0)=4272 :=
  chunk 9 2137 bulk9 (by decide +kernel)

lemma base_value : three (natKey (0+2*4)) base=-4272 := by
  rw [base_eq,show delta 8 [] base=4272 from bulk0]

def pre0 : List P := [(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1)]

private lemma part0at8 : delta 8 base (pre0.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 8 base (pre0.drop 0)=5152 :=
  chunk 8 5152 part0at8 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 0) 3=-3456 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 0)=pre0++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 0) pre0 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre0=5152 from part0at0]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(4,5,-1),(6,7,-1),(2,3,1),(4,5,1),(6,7,1)]

private lemma part1at7 : delta 8 base (pre1.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 8 base (pre1.drop 0)=4398 :=
  chunk 7 4398 part1at7 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 1) 3=-1536 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 1)=pre1++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 1) pre1 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre1=4398 from part1at0]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0),(4,5,-1),(6,7,-1),(4,5,1),(6,7,1)]

private lemma part2at6 : delta 8 base (pre2.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 8 base (pre2.drop 0)=3681 :=
  chunk 6 3681 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 2) 3=-48 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 2)=pre2++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 2) pre2 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre2=3681 from part2at0]
  decide +kernel

def pre3 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,-1),(6,7,1)]

private lemma part3at5 : delta 8 base (pre3.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 8 base (pre3.drop 0)=3000 :=
  chunk 5 3000 part3at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 3) 3=1056 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 3)=pre3++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 3) pre3 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre3=3000 from part3at0]
  decide +kernel

def pre4 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0)]

private lemma part4at4 : delta 8 base (pre4.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 8 base (pre4.drop 0)=2354 :=
  chunk 4 2354 part4at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 4) 3=1824 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 4)=pre4++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 4) pre4 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre4=2354 from part4at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -3456
  | 1 => -1536
  | 2 => -48
  | 3 => 1056
  | 4 => 1824
  | _ => 0

lemma checked (b : ℕ) (hb : b≤4) : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4

end SeatingCase0x4

namespace SeatingCertifiedSamples

theorem s_0_3_0_4 : SeatingNumericSamples.integer 0 3 0 4=-3840 := by
  rw [certify 0 4 3 (by decide) SeatingCase0x4.values SeatingCase0x4.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase1x3

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1)]

private lemma bulk30 : delta 7 [] (base.drop 30)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 7 [] (base.drop 15)=357 :=
  chunk 15 357 bulk30 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 7 [] (base.drop 0)=2460 :=
  chunk 15 2103 bulk15 (by decide +kernel)

lemma base_value : three (natKey (1+2*3)) base=-2460 := by
  rw [base_eq,show delta 7 [] base=2460 from bulk0]

def pre0 : List P := [(1,2,-1),(3,4,-1),(5,6,-1),(1,2,1),(3,4,1),(5,6,1)]

private lemma part0at6 : delta 7 base (pre0.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 7 base (pre0.drop 0)=2354 :=
  chunk 6 2354 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 0) 3=-240 := by
  have h : raw 1 (fun _ : Fin 3 => 1) (standard 3 0)=pre0++base := by decide +kernel
  rw [unit_value 1 3 (standard 3 0) pre0 base (-2460) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre0=2354 from part0at0]
  decide +kernel

def pre1 : List P := [(1,2,0),(3,4,-1),(5,6,-1),(3,4,1),(5,6,1)]

private lemma part1at5 : delta 7 base (pre1.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 7 base (pre1.drop 0)=1881 :=
  chunk 5 1881 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 1) 3=960 := by
  have h : raw 1 (fun _ : Fin 3 => 1) (standard 3 1)=pre1++base := by decide +kernel
  rw [unit_value 1 3 (standard 3 1) pre1 base (-2460) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre1=1881 from part1at0]
  decide +kernel

def pre2 : List P := [(1,2,0),(3,4,0),(5,6,-1),(5,6,1)]

private lemma part2at4 : delta 7 base (pre2.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 7 base (pre2.drop 0)=1437 :=
  chunk 4 1437 part2at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 2) 3=1776 := by
  have h : raw 1 (fun _ : Fin 3 => 1) (standard 3 2)=pre2++base := by decide +kernel
  rw [unit_value 1 3 (standard 3 2) pre2 base (-2460) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre2=1437 from part2at0]
  decide +kernel

def pre3 : List P := [(1,2,0),(3,4,0),(5,6,0)]

private lemma part3at3 : delta 7 base (pre3.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 7 base (pre3.drop 0)=1021 :=
  chunk 3 1021 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 3) 3=2256 := by
  have h : raw 1 (fun _ : Fin 3 => 1) (standard 3 3)=pre3++base := by decide +kernel
  rw [unit_value 1 3 (standard 3 3) pre3 base (-2460) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre3=1021 from part3at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -240
  | 1 => 960
  | 2 => 1776
  | 3 => 2256
  | _ => 0

lemma checked (b : ℕ) (hb : b≤3) : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3

end SeatingCase1x3

namespace SeatingCertifiedSamples

theorem s_0_3_1_3 : SeatingNumericSamples.integer 0 3 1 3=10224 := by
  rw [certify 1 3 3 (by decide) SeatingCase1x3.values SeatingCase1x3.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase2x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(2,4,1),(3,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (2+2*2)) base=-1025 := by decide +kernel

def pre0 : List P := [(2,3,-1),(4,5,-1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 2 => 1) (standard 2 0) 3=2592 := by
  have h : raw 2 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 2 2 (standard 2 0) pre0 base (-1025) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(2,3,0),(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 2 (fun _ : Fin 2 => 1) (standard 2 1) 3=2592 := by
  have h : raw 2 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 2 2 (standard 2 1) pre1 base (-1025) h (by decide) base_value]
  decide +kernel

def pre2 : List P := [(2,3,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 2 (fun _ : Fin 2 => 1) (standard 2 2) 3=2352 := by
  have h : raw 2 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 2 2 (standard 2 2) pre2 base (-1025) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 2592
  | 1 => 2592
  | 2 => 2352
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 2 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase2x2

namespace SeatingCertifiedSamples

theorem s_0_3_2_2 : SeatingNumericSamples.integer 0 3 2 2=10128 := by
  rw [certify 2 2 3 (by decide) SeatingCase2x2.values SeatingCase2x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase3x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (3+2*1)) base=-222 := by decide +kernel

def pre0 : List P := [(3,4,-1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 3 (fun _ : Fin 1 => 1) (standard 1 0) 3=1392 := by
  have h : raw 3 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 3 1 (standard 1 0) pre0 base (-222) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 3 (fun _ : Fin 1 => 1) (standard 1 1) 3=576 := by
  have h : raw 3 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 3 1 (standard 1 1) pre1 base (-222) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 1392
  | 1 => 576
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 3 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase3x1

namespace SeatingCertifiedSamples

theorem s_0_3_3_1 : SeatingNumericSamples.integer 0 3 3 1=1968 := by
  rw [certify 3 1 3 (by decide) SeatingCase3x1.values SeatingCase3x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase4x0

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (4+2*0)) base=-6 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 4 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 4 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 4 0 (standard 0 0) pre0 base (-6) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 4 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase4x0

namespace SeatingCertifiedSamples

theorem s_0_3_4_0 : SeatingNumericSamples.integer 0 3 4 0=0 := by
  rw [certify 4 0 3 (by decide) SeatingCase4x0.values SeatingCase4x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase0x5

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(0,8,1),(2,8,1),(4,8,1),(6,8,1),(1,9,1),(3,9,1),(5,9,1),(7,9,1)]

private lemma bulk60 : delta 10 [] (base.drop 60)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk48 : delta 10 [] (base.drop 48)=213 :=
  chunk 12 213 bulk60 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk33 : delta 10 [] (base.drop 33)=2659 :=
  chunk 15 2446 bulk48 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk24 : delta 10 [] (base.drop 24)=6361 :=
  chunk 9 3702 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 10 [] (base.drop 15)=11442 :=
  chunk 9 5081 bulk24 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk10 : delta 10 [] (base.drop 10)=14754 :=
  chunk 5 3312 bulk15 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk5 : delta 10 [] (base.drop 5)=18743 :=
  chunk 5 3989 bulk10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 10 [] (base.drop 0)=23400 :=
  chunk 5 4657 bulk5 (by decide +kernel)

lemma base_value : three (natKey (0+2*5)) base=-23400 := by
  rw [base_eq,show delta 10 [] base=23400 from bulk0]

def pre0 : List P := [(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part0at10 : delta 10 base (pre0.drop 10)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at5 : delta 10 base (pre0.drop 5)=8430 :=
  chunk 5 8430 part0at10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 10 base (pre0.drop 0)=18100 :=
  chunk 5 9670 part0at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 0) 3=-30000 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 0)=pre0++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 0) pre0 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre0=18100 from part0at0]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(2,3,1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part1at9 : delta 10 base (pre1.drop 9)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at5 : delta 10 base (pre1.drop 5)=6626 :=
  chunk 4 6626 part1at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 10 base (pre1.drop 0)=16042 :=
  chunk 5 9416 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 1) 3=-22656 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 1)=pre1++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 1) pre1 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre1=16042 from part1at0]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0),(4,5,-1),(6,7,-1),(8,9,-1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part2at8 : delta 10 base (pre2.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at5 : delta 10 base (pre2.drop 5)=4882 :=
  chunk 3 4882 part2at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 10 base (pre2.drop 0)=14047 :=
  chunk 5 9165 part2at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 2) 3=-16176 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 2)=pre2++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 2) pre2 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre2=14047 from part2at0]
  decide +kernel

def pre3 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,-1),(8,9,-1),(6,7,1),(8,9,1)]

private lemma part3at7 : delta 10 base (pre3.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at5 : delta 10 base (pre3.drop 5)=3197 :=
  chunk 2 3197 part3at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 10 base (pre3.drop 0)=12114 :=
  chunk 5 8917 part3at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 3) 3=-10512 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 3)=pre3++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 3) pre3 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre3=12114 from part3at0]
  decide +kernel

def pre4 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,-1),(8,9,1)]

private lemma part4at6 : delta 10 base (pre4.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at5 : delta 10 base (pre4.drop 5)=1570 :=
  chunk 1 1570 part4at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 10 base (pre4.drop 0)=10242 :=
  chunk 5 8672 part4at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 4) 3=-5616 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 4)=pre4++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 4) pre4 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre4=10242 from part4at0]
  decide +kernel

def pre5 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0)]

private lemma part5at5 : delta 10 base (pre5.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part5at0 : delta 10 base (pre5.drop 0)=8430 :=
  chunk 5 8430 part5at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value5 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 5) 3=-1440 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 5)=pre5++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 5) pre5 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre5=8430 from part5at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -30000
  | 1 => -22656
  | 2 => -16176
  | 3 => -10512
  | 4 => -5616
  | 5 => -1440
  | _ => 0

lemma checked (b : ℕ) (hb : b≤5) : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4
  · exact value5

end SeatingCase0x5

namespace SeatingCertifiedSamples

theorem s_0_3_0_5 : SeatingNumericSamples.integer 0 3 0 5=-439680 := by
  rw [certify 0 5 3 (by decide) SeatingCase0x5.values SeatingCase0x5.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase1x4

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(2,8,1),(4,8,1),(6,8,1)]

private lemma bulk52 : delta 9 [] (base.drop 52)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk38 : delta 9 [] (base.drop 38)=321 :=
  chunk 14 321 bulk52 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk23 : delta 9 [] (base.drop 23)=3206 :=
  chunk 15 2885 bulk38 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk14 : delta 9 [] (base.drop 14)=6565 :=
  chunk 9 3359 bulk23 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk5 : delta 9 [] (base.drop 5)=11408 :=
  chunk 9 4843 bulk14 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 9 [] (base.drop 0)=15184 :=
  chunk 5 3776 bulk5 (by decide +kernel)

lemma base_value : three (natKey (1+2*4)) base=-15184 := by
  rw [base_eq,show delta 9 [] base=15184 from bulk0]

def pre0 : List P := [(1,2,-1),(3,4,-1),(5,6,-1),(7,8,-1),(1,2,1),(3,4,1),(5,6,1),(7,8,1)]

private lemma part0at8 : delta 9 base (pre0.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at5 : delta 9 base (pre0.drop 5)=3502 :=
  chunk 3 3502 part0at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 9 base (pre0.drop 0)=10144 :=
  chunk 5 6642 part0at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 0) 3=-23424 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 0)=pre0++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 0) pre0 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre0=10144 from part0at0]
  decide +kernel

def pre1 : List P := [(1,2,0),(3,4,-1),(5,6,-1),(7,8,-1),(3,4,1),(5,6,1),(7,8,1)]

private lemma part1at7 : delta 9 base (pre1.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at5 : delta 9 base (pre1.drop 5)=2287 :=
  chunk 2 2287 part1at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 9 base (pre1.drop 0)=8676 :=
  chunk 5 6389 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 1) 3=-17184 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 1)=pre1++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 1) pre1 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre1=8676 from part1at0]
  decide +kernel

def pre2 : List P := [(1,2,0),(3,4,0),(5,6,-1),(7,8,-1),(5,6,1),(7,8,1)]

private lemma part2at6 : delta 9 base (pre2.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at5 : delta 9 base (pre2.drop 5)=1120 :=
  chunk 1 1120 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 9 base (pre2.drop 0)=7261 :=
  chunk 5 6141 part2at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 2) 3=-11760 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 2)=pre2++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 2) pre2 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre2=7261 from part2at0]
  decide +kernel

def pre3 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,-1),(7,8,1)]

private lemma part3at5 : delta 9 base (pre3.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 9 base (pre3.drop 0)=5898 :=
  chunk 5 5898 part3at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 3) 3=-7104 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 3)=pre3++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 3) pre3 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre3=5898 from part3at0]
  decide +kernel

def pre4 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0)]

private lemma part4at4 : delta 9 base (pre4.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 9 base (pre4.drop 0)=4586 :=
  chunk 4 4586 part4at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 4) 3=-3168 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 4)=pre4++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 4) pre4 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre4=4586 from part4at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -23424
  | 1 => -17184
  | 2 => -11760
  | 3 => -7104
  | 4 => -3168
  | _ => 0

lemma checked (b : ℕ) (hb : b≤4) : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4

end SeatingCase1x4

namespace SeatingCertifiedSamples

theorem s_0_3_1_4 : SeatingNumericSamples.integer 0 3 1 4=-194304 := by
  rw [certify 1 4 3 (by decide) SeatingCase1x4.values SeatingCase1x4.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase2x3

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(2,4,1),(3,5,1),(2,6,1),(4,6,1),(3,7,1),(5,7,1)]

private lemma bulk43 : delta 8 [] (base.drop 43)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk33 : delta 8 [] (base.drop 33)=99 :=
  chunk 10 99 bulk43 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk18 : delta 8 [] (base.drop 18)=1962 :=
  chunk 15 1863 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 8 [] (base.drop 9)=4336 :=
  chunk 9 2374 bulk18 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 8 [] (base.drop 0)=8335 :=
  chunk 9 3999 bulk9 (by decide +kernel)

lemma base_value : three (natKey (2+2*3)) base=-8335 := by
  rw [base_eq,show delta 8 [] base=8335 from bulk0]

def pre0 : List P := [(2,3,-1),(4,5,-1),(6,7,-1),(2,3,1),(4,5,1),(6,7,1)]

private lemma part0at6 : delta 8 base (pre0.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 8 base (pre0.drop 0)=4694 :=
  chunk 6 4694 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 0) 3=-9168 := by
  have h : raw 2 (fun _ : Fin 3 => 1) (standard 3 0)=pre0++base := by decide +kernel
  rw [unit_value 2 3 (standard 3 0) pre0 base (-8335) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre0=4694 from part0at0]
  decide +kernel

def pre1 : List P := [(2,3,0),(4,5,-1),(6,7,-1),(4,5,1),(6,7,1)]

private lemma part1at5 : delta 8 base (pre1.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 8 base (pre1.drop 0)=3761 :=
  chunk 5 3761 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 1) 3=-5376 := by
  have h : raw 2 (fun _ : Fin 3 => 1) (standard 3 1)=pre1++base := by decide +kernel
  rw [unit_value 2 3 (standard 3 1) pre1 base (-8335) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre1=3761 from part1at0]
  decide +kernel

def pre2 : List P := [(2,3,0),(4,5,0),(6,7,-1),(6,7,1)]

private lemma part2at4 : delta 8 base (pre2.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 8 base (pre2.drop 0)=2870 :=
  chunk 4 2870 part2at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 2) 3=-2256 := by
  have h : raw 2 (fun _ : Fin 3 => 1) (standard 3 2)=pre2++base := by decide +kernel
  rw [unit_value 2 3 (standard 3 2) pre2 base (-8335) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre2=2870 from part2at0]
  decide +kernel

def pre3 : List P := [(2,3,0),(4,5,0),(6,7,0)]

private lemma part3at3 : delta 8 base (pre3.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 8 base (pre3.drop 0)=2020 :=
  chunk 3 2020 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 3) 3=240 := by
  have h : raw 2 (fun _ : Fin 3 => 1) (standard 3 3)=pre3++base := by decide +kernel
  rw [unit_value 2 3 (standard 3 3) pre3 base (-8335) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre3=2020 from part3at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -9168
  | 1 => -5376
  | 2 => -2256
  | 3 => 240
  | _ => 0

lemma checked (b : ℕ) (hb : b≤3) : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3

end SeatingCase2x3

namespace SeatingCertifiedSamples

theorem s_0_3_2_3 : SeatingNumericSamples.integer 0 3 2 3=-31824 := by
  rw [certify 2 3 3 (by decide) SeatingCase2x3.values SeatingCase2x3.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase3x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(3,5,1),(4,6,1)]

private lemma bulk33 : delta 7 [] (base.drop 33)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk24 : delta 7 [] (base.drop 24)=69 :=
  chunk 9 69 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 7 [] (base.drop 9)=1479 :=
  chunk 15 1410 bulk24 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 7 [] (base.drop 0)=3495 :=
  chunk 9 2016 bulk9 (by decide +kernel)

lemma base_value : three (natKey (3+2*2)) base=-3495 := by
  rw [base_eq,show delta 7 [] base=3495 from bulk0]

def pre0 : List P := [(3,4,-1),(5,6,-1),(3,4,1),(5,6,1)]

private lemma part0at4 : delta 7 base (pre0.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 7 base (pre0.drop 0)=1548 :=
  chunk 4 1548 part0at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 3 (fun _ : Fin 2 => 1) (standard 2 0) 3=2208 := by
  have h : raw 3 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 3 2 (standard 2 0) pre0 base (-3495) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre0=1548 from part0at0]
  decide +kernel

def pre1 : List P := [(3,4,0),(5,6,-1),(5,6,1)]

private lemma part1at3 : delta 7 base (pre1.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 7 base (pre1.drop 0)=1061 :=
  chunk 3 1061 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 3 (fun _ : Fin 2 => 1) (standard 2 1) 3=3072 := by
  have h : raw 3 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 3 2 (standard 2 1) pre1 base (-3495) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre1=1061 from part1at0]
  decide +kernel

def pre2 : List P := [(3,4,0),(5,6,0)]

private lemma part2at2 : delta 7 base (pre2.drop 2)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 7 base (pre2.drop 0)=604 :=
  chunk 2 604 part2at2 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 3 (fun _ : Fin 2 => 1) (standard 2 2) 3=3504 := by
  have h : raw 3 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 3 2 (standard 2 2) pre2 base (-3495) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre2=604 from part2at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 2208
  | 1 => 3072
  | 2 => 3504
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 3 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase3x2

namespace SeatingCertifiedSamples

theorem s_0_3_3_2 : SeatingNumericSamples.integer 0 3 3 2=11856 := by
  rw [certify 3 2 3 (by decide) SeatingCase3x2.values SeatingCase3x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase4x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,4,-1),(1,4,-1),(2,4,-1),(3,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (4+2*1)) base=-866 := by decide +kernel

def pre0 : List P := [(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 4 (fun _ : Fin 1 => 1) (standard 1 0) 3=2448 := by
  have h : raw 4 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 4 1 (standard 1 0) pre0 base (-866) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 4 (fun _ : Fin 1 => 1) (standard 1 1) 3=1344 := by
  have h : raw 4 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 4 1 (standard 1 1) pre1 base (-866) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 2448
  | 1 => 1344
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 4 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase4x1

namespace SeatingCertifiedSamples

theorem s_0_3_4_1 : SeatingNumericSamples.integer 0 3 4 1=3792 := by
  rw [certify 4 1 3 (by decide) SeatingCase4x1.values SeatingCase4x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase5x0

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (5+2*0)) base=-50 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 5 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 5 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 5 0 (standard 0 0) pre0 base (-50) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 5 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase5x0

namespace SeatingCertifiedSamples

theorem s_0_3_5_0 : SeatingNumericSamples.integer 0 3 5 0=0 := by
  rw [certify 5 0 3 (by decide) SeatingCase5x0.values SeatingCase5x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase0x6

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,10,0),(2,10,0),(4,10,0),(6,10,0),(8,10,0),(1,11,0),(3,11,0),(5,11,0),(7,11,0),(9,11,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(0,10,-1),(2,10,-1),(4,10,-1),(6,10,-1),(8,10,-1),(1,11,-1),(3,11,-1),(5,11,-1),(7,11,-1),(9,11,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(0,8,1),(2,8,1),(4,8,1),(6,8,1),(1,9,1),(3,9,1),(5,9,1),(7,9,1),(0,10,1),(2,10,1),(4,10,1),(6,10,1),(8,10,1),(1,11,1),(3,11,1),(5,11,1),(7,11,1),(9,11,1)]

private lemma bulk90 : delta 12 [] (base.drop 90)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk76 : delta 12 [] (base.drop 76)=354 :=
  chunk 14 354 bulk90 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk61 : delta 12 [] (base.drop 61)=3564 :=
  chunk 15 3210 bulk76 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk52 : delta 12 [] (base.drop 52)=7955 :=
  chunk 9 4391 bulk61 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk43 : delta 12 [] (base.drop 43)=15079 :=
  chunk 9 7124 bulk52 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk38 : delta 12 [] (base.drop 38)=20479 :=
  chunk 5 5400 bulk43 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk33 : delta 12 [] (base.drop 33)=27063 :=
  chunk 5 6584 bulk38 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk28 : delta 12 [] (base.drop 28)=34062 :=
  chunk 5 6999 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk23 : delta 12 [] (base.drop 23)=40917 :=
  chunk 5 6855 bulk28 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk18 : delta 12 [] (base.drop 18)=48838 :=
  chunk 5 7921 bulk23 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 12 [] (base.drop 15)=54102 :=
  chunk 3 5264 bulk18 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk12 : delta 12 [] (base.drop 12)=59836 :=
  chunk 3 5734 bulk15 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 12 [] (base.drop 9)=65906 :=
  chunk 3 6070 bulk12 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk6 : delta 12 [] (base.drop 6)=72480 :=
  chunk 3 6574 bulk9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk3 : delta 12 [] (base.drop 3)=79410 :=
  chunk 3 6930 bulk6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 12 [] (base.drop 0)=86760 :=
  chunk 3 7350 bulk3 (by decide +kernel)

lemma base_value : three (natKey (0+2*6)) base=-86760 := by
  rw [base_eq,show delta 12 [] base=86760 from bulk0]

def pre0 : List P := [(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(10,11,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1),(8,9,1),(10,11,1)]

private lemma part0at12 : delta 12 base (pre0.drop 12)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at9 : delta 12 base (pre0.drop 9)=11167 :=
  chunk 3 11167 part0at12 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at6 : delta 12 base (pre0.drop 6)=23135 :=
  chunk 3 11968 part0at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at3 : delta 12 base (pre0.drop 3)=35679 :=
  chunk 3 12544 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 12 base (pre0.drop 0)=49060 :=
  chunk 3 13381 part0at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 0) 3=-123168 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 0)=pre0++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 0) pre0 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre0=49060 from part0at0]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(10,11,-1),(2,3,1),(4,5,1),(6,7,1),(8,9,1),(10,11,1)]

private lemma part1at11 : delta 12 base (pre1.drop 11)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at9 : delta 12 base (pre1.drop 9)=7357 :=
  chunk 2 7357 part1at11 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at6 : delta 12 base (pre1.drop 6)=19055 :=
  chunk 3 11698 part1at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at3 : delta 12 base (pre1.drop 3)=31317 :=
  chunk 3 12262 part1at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 12 base (pre1.drop 0)=44505 :=
  chunk 3 13188 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 1) 3=-104640 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 1)=pre1++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 1) pre1 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre1=44505 from part1at0]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0),(4,5,-1),(6,7,-1),(8,9,-1),(10,11,-1),(4,5,1),(6,7,1),(8,9,1),(10,11,1)]

private lemma part2at10 : delta 12 base (pre2.drop 10)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at9 : delta 12 base (pre2.drop 9)=3635 :=
  chunk 1 3635 part2at10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at6 : delta 12 base (pre2.drop 6)=15066 :=
  chunk 3 11431 part2at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at3 : delta 12 base (pre2.drop 3)=27049 :=
  chunk 3 11983 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 12 base (pre2.drop 0)=40045 :=
  chunk 3 12996 part2at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 2) 3=-87504 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 2)=pre2++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 2) pre2 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre2=40045 from part2at0]
  decide +kernel

def pre3 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,-1),(8,9,-1),(10,11,-1),(6,7,1),(8,9,1),(10,11,1)]

private lemma part3at9 : delta 12 base (pre3.drop 9)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at6 : delta 12 base (pre3.drop 6)=11167 :=
  chunk 3 11167 part3at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at3 : delta 12 base (pre3.drop 3)=22874 :=
  chunk 3 11707 part3at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 12 base (pre3.drop 0)=35679 :=
  chunk 3 12805 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 3) 3=-71712 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 3)=pre3++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 3) pre3 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre3=35679 from part3at0]
  decide +kernel

def pre4 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,-1),(10,11,-1),(8,9,1),(10,11,1)]

private lemma part4at8 : delta 12 base (pre4.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at6 : delta 12 base (pre4.drop 6)=7357 :=
  chunk 2 7357 part4at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part4at3 : delta 12 base (pre4.drop 3)=18883 :=
  chunk 3 11526 part4at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 12 base (pre4.drop 0)=31406 :=
  chunk 3 12523 part4at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 4) 3=-57216 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 4)=pre4++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 4) pre4 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre4=31406 from part4at0]
  decide +kernel

def pre5 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0),(10,11,-1),(10,11,1)]

private lemma part5at7 : delta 12 base (pre5.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part5at6 : delta 12 base (pre5.drop 6)=3635 :=
  chunk 1 3635 part5at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part5at3 : delta 12 base (pre5.drop 3)=14981 :=
  chunk 3 11346 part5at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part5at0 : delta 12 base (pre5.drop 0)=27225 :=
  chunk 3 12244 part5at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value5 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 5) 3=-43968 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 5)=pre5++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 5) pre5 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre5=27225 from part5at0]
  decide +kernel

def pre6 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0),(10,11,0)]

private lemma part6at6 : delta 12 base (pre6.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part6at3 : delta 12 base (pre6.drop 3)=11167 :=
  chunk 3 11167 part6at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part6at0 : delta 12 base (pre6.drop 0)=23135 :=
  chunk 3 11968 part6at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value6 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 6) 3=-31920 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 6)=pre6++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 6) pre6 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre6=23135 from part6at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -123168
  | 1 => -104640
  | 2 => -87504
  | 3 => -71712
  | 4 => -57216
  | 5 => -43968
  | 6 => -31920
  | _ => 0

lemma checked (b : ℕ) (hb : b≤6) : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4
  · exact value5
  · exact value6

end SeatingCase0x6

namespace SeatingCertifiedSamples

theorem s_0_3_0_6 : SeatingNumericSamples.integer 0 3 0 6=-4651776 := by
  rw [certify 0 6 3 (by decide) SeatingCase0x6.values SeatingCase0x6.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase1x5

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(0,9,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,10,0),(2,10,0),(4,10,0),(6,10,0),(8,10,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(0,9,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(0,10,-1),(2,10,-1),(4,10,-1),(6,10,-1),(8,10,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(2,8,1),(4,8,1),(6,8,1),(1,9,1),(3,9,1),(5,9,1),(7,9,1),(2,10,1),(4,10,1),(6,10,1),(8,10,1)]

private lemma bulk80 : delta 11 [] (base.drop 80)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk79 : delta 11 [] (base.drop 79)=0 :=
  chunk 1 0 bulk80 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk64 : delta 11 [] (base.drop 64)=540 :=
  chunk 15 540 bulk79 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk49 : delta 11 [] (base.drop 49)=4121 :=
  chunk 15 3581 bulk64 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk40 : delta 11 [] (base.drop 40)=9021 :=
  chunk 9 4900 bulk49 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk31 : delta 11 [] (base.drop 31)=17016 :=
  chunk 9 7995 bulk40 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk26 : delta 11 [] (base.drop 26)=21564 :=
  chunk 5 4548 bulk31 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk21 : delta 11 [] (base.drop 21)=26838 :=
  chunk 5 5274 bulk26 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk16 : delta 11 [] (base.drop 16)=33208 :=
  chunk 5 6370 bulk21 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk11 : delta 11 [] (base.drop 11)=40417 :=
  chunk 5 7209 bulk16 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk6 : delta 11 [] (base.drop 6)=48894 :=
  chunk 5 8477 bulk11 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk3 : delta 11 [] (base.drop 3)=54410 :=
  chunk 3 5516 bulk6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 11 [] (base.drop 0)=60800 :=
  chunk 3 6390 bulk3 (by decide +kernel)

lemma base_value : three (natKey (1+2*5)) base=-60800 := by
  rw [base_eq,show delta 11 [] base=60800 from bulk0]

def pre0 : List P := [(1,2,-1),(3,4,-1),(5,6,-1),(7,8,-1),(9,10,-1),(1,2,1),(3,4,1),(5,6,1),(7,8,1),(9,10,1)]

private lemma part0at10 : delta 11 base (pre0.drop 10)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at9 : delta 11 base (pre0.drop 9)=2782 :=
  chunk 1 2782 part0at10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at6 : delta 11 base (pre0.drop 6)=11582 :=
  chunk 3 8800 part0at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at3 : delta 11 base (pre0.drop 3)=20940 :=
  chunk 3 9358 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 11 base (pre0.drop 0)=30940 :=
  chunk 3 10000 part0at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 0) 3=-113520 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 0)=pre0++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 0) pre0 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre0=30940 from part0at0]
  decide +kernel

def pre1 : List P := [(1,2,0),(3,4,-1),(5,6,-1),(7,8,-1),(9,10,-1),(3,4,1),(5,6,1),(7,8,1),(9,10,1)]

private lemma part1at9 : delta 11 base (pre1.drop 9)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at6 : delta 11 base (pre1.drop 6)=8572 :=
  chunk 3 8572 part1at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at3 : delta 11 base (pre1.drop 3)=17691 :=
  chunk 3 9119 part1at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 11 base (pre1.drop 0)=27450 :=
  chunk 3 9759 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 1) 3=-96480 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 1)=pre1++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 1) pre1 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre1=27450 from part1at0]
  decide +kernel

def pre2 : List P := [(1,2,0),(3,4,0),(5,6,-1),(7,8,-1),(9,10,-1),(5,6,1),(7,8,1),(9,10,1)]

private lemma part2at8 : delta 11 base (pre2.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at6 : delta 11 base (pre2.drop 6)=5639 :=
  chunk 2 5639 part2at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at3 : delta 11 base (pre2.drop 3)=14522 :=
  chunk 3 8883 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 11 base (pre2.drop 0)=24043 :=
  chunk 3 9521 part2at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 2) 3=-80784 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 2)=pre2++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 2) pre2 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre2=24043 from part2at0]
  decide +kernel

def pre3 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,-1),(9,10,-1),(7,8,1),(9,10,1)]

private lemma part3at7 : delta 11 base (pre3.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at6 : delta 11 base (pre3.drop 6)=2782 :=
  chunk 1 2782 part3at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at3 : delta 11 base (pre3.drop 3)=11432 :=
  chunk 3 8650 part3at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 11 base (pre3.drop 0)=20718 :=
  chunk 3 9286 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 3) 3=-66384 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 3)=pre3++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 3) pre3 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre3=20718 from part3at0]
  decide +kernel

def pre4 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0),(9,10,-1),(9,10,1)]

private lemma part4at6 : delta 11 base (pre4.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at3 : delta 11 base (pre4.drop 3)=8428 :=
  chunk 3 8428 part4at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 11 base (pre4.drop 0)=17474 :=
  chunk 3 9046 part4at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 4) 3=-53232 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 4)=pre4++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 4) pre4 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre4=17474 from part4at0]
  decide +kernel

def pre5 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0),(9,10,0)]

private lemma part5at5 : delta 11 base (pre5.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part5at3 : delta 11 base (pre5.drop 3)=5501 :=
  chunk 2 5501 part5at5 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part5at0 : delta 11 base (pre5.drop 0)=14310 :=
  chunk 3 8809 part5at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value5 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 5) 3=-41280 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 5)=pre5++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 5) pre5 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre5=14310 from part5at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -113520
  | 1 => -96480
  | 2 => -80784
  | 3 => -66384
  | 4 => -53232
  | 5 => -41280
  | _ => 0

lemma checked (b : ℕ) (hb : b≤5) : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4
  · exact value5

end SeatingCase1x5

namespace SeatingCertifiedSamples

theorem s_0_3_1_5 : SeatingNumericSamples.integer 0 3 1 5=-2375040 := by
  rw [certify 1 5 3 (by decide) SeatingCase1x5.values SeatingCase1x5.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase2x4

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(1,8,0),(2,8,0),(4,8,0),(6,8,0),(0,9,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(1,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(0,9,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(2,4,1),(3,5,1),(2,6,1),(4,6,1),(3,7,1),(5,7,1),(2,8,1),(4,8,1),(6,8,1),(3,9,1),(5,9,1),(7,9,1)]

private lemma bulk69 : delta 10 [] (base.drop 69)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk68 : delta 10 [] (base.drop 68)=0 :=
  chunk 1 0 bulk69 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk53 : delta 10 [] (base.drop 53)=494 :=
  chunk 15 494 bulk68 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk38 : delta 10 [] (base.drop 38)=4060 :=
  chunk 15 3566 bulk53 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk29 : delta 10 [] (base.drop 29)=9152 :=
  chunk 9 5092 bulk38 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk20 : delta 10 [] (base.drop 20)=14988 :=
  chunk 9 5836 bulk29 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 10 [] (base.drop 15)=19486 :=
  chunk 5 4498 bulk20 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk10 : delta 10 [] (base.drop 10)=24716 :=
  chunk 5 5230 bulk15 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk5 : delta 10 [] (base.drop 5)=31225 :=
  chunk 5 6509 bulk10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 10 [] (base.drop 0)=38442 :=
  chunk 5 7217 bulk5 (by decide +kernel)

lemma base_value : three (natKey (2+2*4)) base=-38442 := by
  rw [base_eq,show delta 10 [] base=38442 from bulk0]

def pre0 : List P := [(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(2,3,1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part0at8 : delta 10 base (pre0.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at3 : delta 10 base (pre0.drop 3)=10461 :=
  chunk 5 10461 part0at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 10 base (pre0.drop 0)=17368 :=
  chunk 3 6907 part0at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 0) 3=-76800 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 0)=pre0++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 0) pre0 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre0=17368 from part0at0]
  decide +kernel

def pre1 : List P := [(2,3,0),(4,5,-1),(6,7,-1),(8,9,-1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part1at7 : delta 10 base (pre1.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at3 : delta 10 base (pre1.drop 3)=8228 :=
  chunk 4 8228 part1at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 10 base (pre1.drop 0)=14874 :=
  chunk 3 6646 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 1) 3=-63648 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 1)=pre1++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 1) pre1 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre1=14874 from part1at0]
  decide +kernel

def pre2 : List P := [(2,3,0),(4,5,0),(6,7,-1),(8,9,-1),(6,7,1),(8,9,1)]

private lemma part2at6 : delta 10 base (pre2.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at3 : delta 10 base (pre2.drop 3)=6060 :=
  chunk 3 6060 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 10 base (pre2.drop 0)=12450 :=
  chunk 3 6390 part2at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 2) 3=-51696 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 2)=pre2++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 2) pre2 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre2=12450 from part2at0]
  decide +kernel

def pre3 : List P := [(2,3,0),(4,5,0),(6,7,0),(8,9,-1),(8,9,1)]

private lemma part3at5 : delta 10 base (pre3.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 10 base (pre3.drop 0)=10095 :=
  chunk 5 10095 part3at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 3) 3=-40896 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 3)=pre3++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 3) pre3 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre3=10095 from part3at0]
  decide +kernel

def pre4 : List P := [(2,3,0),(4,5,0),(6,7,0),(8,9,0)]

private lemma part4at4 : delta 10 base (pre4.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 10 base (pre4.drop 0)=7808 :=
  chunk 4 7808 part4at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 4) 3=-31200 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 4)=pre4++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 4) pre4 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre4=7808 from part4at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -76800
  | 1 => -63648
  | 2 => -51696
  | 3 => -40896
  | 4 => -31200
  | _ => 0

lemma checked (b : ℕ) (hb : b≤4) : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4

end SeatingCase2x4

namespace SeatingCertifiedSamples

theorem s_0_3_2_4 : SeatingNumericSamples.integer 0 3 2 4=-836352 := by
  rw [certify 2 4 3 (by decide) SeatingCase2x4.values SeatingCase2x4.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase3x3

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(2,7,0),(3,7,0),(5,7,0),(0,8,0),(1,8,0),(2,8,0),(4,8,0),(6,8,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(2,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(1,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(3,5,1),(4,6,1),(3,7,1),(5,7,1),(4,8,1),(6,8,1)]

private lemma bulk57 : delta 9 [] (base.drop 57)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk43 : delta 9 [] (base.drop 43)=308 :=
  chunk 14 308 bulk57 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk28 : delta 9 [] (base.drop 28)=3377 :=
  chunk 15 3069 bulk43 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk19 : delta 9 [] (base.drop 19)=6752 :=
  chunk 9 3375 bulk28 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk10 : delta 9 [] (base.drop 10)=12334 :=
  chunk 9 5582 bulk19 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk5 : delta 9 [] (base.drop 5)=16624 :=
  chunk 5 4290 bulk10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 9 [] (base.drop 0)=20961 :=
  chunk 5 4337 bulk5 (by decide +kernel)

lemma base_value : three (natKey (3+2*3)) base=-20961 := by
  rw [base_eq,show delta 9 [] base=20961 from bulk0]

def pre0 : List P := [(3,4,-1),(5,6,-1),(7,8,-1),(3,4,1),(5,6,1),(7,8,1)]

private lemma part0at6 : delta 9 base (pre0.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at5 : delta 9 base (pre0.drop 5)=1260 :=
  chunk 1 1260 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 9 base (pre0.drop 0)=8156 :=
  chunk 5 6896 part0at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 0) 3=-31632 := by
  have h : raw 3 (fun _ : Fin 3 => 1) (standard 3 0)=pre0++base := by decide +kernel
  rw [unit_value 3 3 (standard 3 0) pre0 base (-20961) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre0=8156 from part0at0]
  decide +kernel

def pre1 : List P := [(3,4,0),(5,6,-1),(7,8,-1),(5,6,1),(7,8,1)]

private lemma part1at5 : delta 9 base (pre1.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 9 base (pre1.drop 0)=6549 :=
  chunk 5 6549 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 1) 3=-23904 := by
  have h : raw 3 (fun _ : Fin 3 => 1) (standard 3 1)=pre1++base := by decide +kernel
  rw [unit_value 3 3 (standard 3 1) pre1 base (-20961) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre1=6549 from part1at0]
  decide +kernel

def pre2 : List P := [(3,4,0),(5,6,0),(7,8,-1),(7,8,1)]

private lemma part2at4 : delta 9 base (pre2.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 9 base (pre2.drop 0)=4998 :=
  chunk 4 4998 part2at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 2) 3=-17136 := by
  have h : raw 3 (fun _ : Fin 3 => 1) (standard 3 2)=pre2++base := by decide +kernel
  rw [unit_value 3 3 (standard 3 2) pre2 base (-20961) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre2=4998 from part2at0]
  decide +kernel

def pre3 : List P := [(3,4,0),(5,6,0),(7,8,0)]

private lemma part3at3 : delta 9 base (pre3.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 9 base (pre3.drop 0)=3502 :=
  chunk 3 3502 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 3) 3=-11280 := by
  have h : raw 3 (fun _ : Fin 3 => 1) (standard 3 3)=pre3++base := by decide +kernel
  rw [unit_value 3 3 (standard 3 3) pre3 base (-20961) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre3=3502 from part3at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -31632
  | 1 => -23904
  | 2 => -17136
  | 3 => -11280
  | _ => 0

lemma checked (b : ℕ) (hb : b≤3) : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3

end SeatingCase3x3

namespace SeatingCertifiedSamples

theorem s_0_3_3_3 : SeatingNumericSamples.integer 0 3 3 3=-166032 := by
  rw [certify 3 3 3 (by decide) SeatingCase3x3.values SeatingCase3x3.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase4x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(3,6,0),(4,6,0),(0,7,0),(1,7,0),(2,7,0),(3,7,0),(5,7,0),(0,4,-1),(1,4,-1),(2,4,-1),(3,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(3,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(2,7,-1),(3,7,-1),(5,7,-1),(4,6,1),(5,7,1)]

private lemma bulk44 : delta 8 [] (base.drop 44)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk33 : delta 8 [] (base.drop 33)=144 :=
  chunk 11 144 bulk44 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk18 : delta 8 [] (base.drop 18)=2048 :=
  chunk 15 1904 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 8 [] (base.drop 9)=5008 :=
  chunk 9 2960 bulk18 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 8 [] (base.drop 0)=9022 :=
  chunk 9 4014 bulk9 (by decide +kernel)

lemma base_value : three (natKey (4+2*2)) base=-9022 := by
  rw [base_eq,show delta 8 [] base=9022 from bulk0]

def pre0 : List P := [(4,5,-1),(6,7,-1),(4,5,1),(6,7,1)]

private lemma part0at4 : delta 8 base (pre0.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 8 base (pre0.drop 0)=2808 :=
  chunk 4 2808 part0at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 4 (fun _ : Fin 2 => 1) (standard 2 0) 3=-672 := by
  have h : raw 4 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 4 2 (standard 2 0) pre0 base (-9022) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre0=2808 from part0at0]
  decide +kernel

def pre1 : List P := [(4,5,0),(6,7,-1),(6,7,1)]

private lemma part1at3 : delta 8 base (pre1.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 8 base (pre1.drop 0)=1936 :=
  chunk 3 1936 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 4 (fun _ : Fin 2 => 1) (standard 2 1) 3=1536 := by
  have h : raw 4 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 4 2 (standard 2 1) pre1 base (-9022) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre1=1936 from part1at0]
  decide +kernel

def pre2 : List P := [(4,5,0),(6,7,0)]

private lemma part2at2 : delta 8 base (pre2.drop 2)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 8 base (pre2.drop 0)=1105 :=
  chunk 2 1105 part2at2 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 4 (fun _ : Fin 2 => 1) (standard 2 2) 3=3120 := by
  have h : raw 4 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 4 2 (standard 2 2) pre2 base (-9022) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre2=1105 from part2at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -672
  | 1 => 1536
  | 2 => 3120
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 4 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase4x2

namespace SeatingCertifiedSamples

theorem s_0_3_4_2 : SeatingNumericSamples.integer 0 3 4 2=5520 := by
  rw [certify 4 2 3 (by decide) SeatingCase4x2.values SeatingCase4x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase5x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(4,5,0),(0,6,0),(1,6,0),(2,6,0),(3,6,0),(4,6,0),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(4,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(3,6,-1),(4,6,-1)]

private lemma bulk30 : delta 7 [] (base.drop 30)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 7 [] (base.drop 15)=370 :=
  chunk 15 370 bulk30 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 7 [] (base.drop 0)=2490 :=
  chunk 15 2120 bulk15 (by decide +kernel)

lemma base_value : three (natKey (5+2*1)) base=-2490 := by
  rw [base_eq,show delta 7 [] base=2490 from bulk0]

def pre0 : List P := [(5,6,-1),(5,6,1)]

private lemma part0at2 : delta 7 base (pre0.drop 2)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 7 base (pre0.drop 0)=490 :=
  chunk 2 490 part0at2 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 5 (fun _ : Fin 1 => 1) (standard 1 0) 3=3792 := by
  have h : raw 5 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 5 1 (standard 1 0) pre0 base (-2490) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre0=490 from part0at0]
  decide +kernel

def pre1 : List P := [(5,6,0)]

private lemma part1at1 : delta 7 base (pre1.drop 1)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 7 base (pre1.drop 0)=155 :=
  chunk 1 155 part1at1 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 5 (fun _ : Fin 1 => 1) (standard 1 1) 3=2400 := by
  have h : raw 5 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 5 1 (standard 1 1) pre1 base (-2490) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre1=155 from part1at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 3792
  | 1 => 2400
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 5 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase5x1

namespace SeatingCertifiedSamples

theorem s_0_3_5_1 : SeatingNumericSamples.integer 0 3 5 1=6192 := by
  rw [certify 5 1 3 (by decide) SeatingCase5x1.values SeatingCase5x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase6x0

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (6+2*0)) base=-225 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 6 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 6 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 6 0 (standard 0 0) pre0 base (-225) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 6 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase6x0

namespace SeatingCertifiedSamples

theorem s_0_3_6_0 : SeatingNumericSamples.integer 0 3 6 0=0 := by
  rw [certify 6 0 3 (by decide) SeatingCase6x0.values SeatingCase6x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section
open Finset SeatingRationalTable SeatingCertifiedSamples
namespace SeatingZeroThreeTable
def values0 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => -48
  | 1,0 => 0
  | 0,2 => 912
  | 1,1 => 48
  | 2,0 => 0
  | 0,3 => 6192
  | 1,2 => 4944
  | 2,1 => 720
  | 3,0 => 0
  | 0,4 => -3840
  | 1,3 => 10224
  | 2,2 => 10128
  | 3,1 => 1968
  | 4,0 => 0
  | 0,5 => -439680
  | 1,4 => -194304
  | 2,3 => -31824
  | 3,2 => 11856
  | 4,1 => 3792
  | 5,0 => 0
  | 0,6 => -4651776
  | 1,5 => -2375040
  | 2,4 => -836352
  | 3,3 => -166032
  | 4,2 => 5520
  | 5,1 => 6192
  | 6,0 => 0
  | _,_ => 0

lemma checked0 (r c : ℕ) (h : r+c≤0+2*3) : SeatingNumericSamples.integer 0 3 r c=values0 r c := by
  have hr : r≤6 := by omega
  interval_cases r
  · have hc : c≤6 := by omega
    interval_cases c
    · exact s_0_3_0_0
    · exact s_0_3_0_1
    · exact s_0_3_0_2
    · exact s_0_3_0_3
    · exact s_0_3_0_4
    · exact s_0_3_0_5
    · exact s_0_3_0_6
  · have hc : c≤5 := by omega
    interval_cases c
    · exact s_0_3_1_0
    · exact s_0_3_1_1
    · exact s_0_3_1_2
    · exact s_0_3_1_3
    · exact s_0_3_1_4
    · exact s_0_3_1_5
  · have hc : c≤4 := by omega
    interval_cases c
    · exact s_0_3_2_0
    · exact s_0_3_2_1
    · exact s_0_3_2_2
    · exact s_0_3_2_3
    · exact s_0_3_2_4
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_0_3_3_0
    · exact s_0_3_3_1
    · exact s_0_3_3_2
    · exact s_0_3_3_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_0_3_4_0
    · exact s_0_3_4_1
    · exact s_0_3_4_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_0_3_5_0
    · exact s_0_3_5_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_0_3_6_0


set_option maxHeartbeats 1800000 in
theorem qtri0 : qTriangle values0 6 = 80 / 3 :=
  (SeatingFractionArithmetic.certify values0 (0+2*3) 80 3 (by decide) (by decide +kernel)).trans (by norm_num)

end SeatingZeroThreeTable
end

end SeatingH3

open SeatingH3 in
theorem OMA.solution : OMA.R_oeis_a393831_R2_H3_R1.H2 := by
  refine ⟨SeatingZeroThreeTable.values0, ?_, SeatingZeroThreeTable.qtri0⟩
  intro r c hrc
  rw [← SeatingZeroThreeTable.checked0 r c hrc]
  exact SeatingSampleBridge.isS_integer 0 3 r c (by decide)
