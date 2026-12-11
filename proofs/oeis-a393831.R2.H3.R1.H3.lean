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
open Finset SeatingPlacement SeatingRods SeatingEnumerateRods SeatingUnitPlanes SeatingPlaneKeys
open SeatingCanonicalPlanes SeatingBitEvaluator SeatingFastUnique SeatingPackedNaturals
open SeatingRadixJets SeatingPivotMasks SeatingExactJet SeatingFiniteWords

namespace SeatingKernelFast

def natPoint {r c : ℕ} (p : Point (Seat r c)) : Point ℕ := ⟨number p.coordinate, p.offset⟩

lemma map_tag_collision {r c : ℕ} (u v : Point (Seat r c)) :
    Option.map tag (@collision _ (seatOrder r c) u v) = collision (natPoint u) (natPoint v) := by
  unfold collision natPoint
  dsimp only
  by_cases h : u.coordinate = v.coordinate
  · have h' : number u.coordinate = number v.coordinate := congrArg number h
    simp [h, h']
  · have h' : number u.coordinate ≠ number v.coordinate := fun e => h (number_inj e)
    simp [h, h', canon_tag]

lemma map_tag_filterMap {D : Type*} {r c : ℕ} (L : List D) (p q : D → Point (Seat r c)) :
    (L.filterMap fun i => @collision _ (seatOrder r c) (p i) (q i)).map tag =
      L.filterMap fun i => collision (natPoint (p i)) (natPoint (q i)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.filterMap_cons, List.filterMap_cons, ← map_tag_collision]
    cases @collision _ (seatOrder r c) (p i) (q i) <;> simp [ih]

lemma map_flatMap_aux {α β γ : Type*} (f : α → List β) (g : β → γ) :
    ∀ L : List α, (L.flatMap f).map g = L.flatMap (fun a => (f a).map g)
  | [] => rfl
  | a :: L => by simp only [List.flatMap_cons, List.map_append, map_flatMap_aux f g L]

lemma map_tag_sameLayer {D : Type*} {r c : ℕ} (L : List D) (p : D → Point (Seat r c)) :
    (@sameLayer _ _ (seatOrder r c) L p).map tag = sameLayer L (fun i => natPoint (p i)) := by
  unfold sameLayer
  rw [map_flatMap_aux]
  congr 1
  funext i
  exact map_tag_filterMap L (fun _ => p i) p

def rawSeat (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) : List (Plane (Seat r c)) :=
  @sameLayer _ _ (seatOrder r c) (vertices r w) (domain (Fin r) w) ++
  @sameLayer _ _ (seatOrder r c) (vertices r w) (imagePt (Fin r) w s) ++
  (rods r w).filterMap (fun i => @collision _ (seatOrder r c) (domain (Fin r) w i) (imagePt (Fin r) w s i))

def natRaw (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) : List (Plane ℕ) :=
  sameLayer (vertices r w) (fun i => natPoint (domain (Fin r) w i)) ++
  sameLayer (vertices r w) (fun i => natPoint (imagePt (Fin r) w s i)) ++
  (rods r w).filterMap (fun i => collision (natPoint (domain (Fin r) w i)) (natPoint (imagePt (Fin r) w s i)))

lemma rawSeat_map_tag (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) :
    (rawSeat r w s).map tag = natRaw r w s := by
  unfold rawSeat natRaw
  rw [List.map_append, List.map_append, map_tag_sameLayer, map_tag_sameLayer, map_tag_filterMap]

def natArr (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) : List (Plane ℕ) :=
  unique (natKey (r + 2 * c)) 0 (natRaw r w s)

def seatUnique (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) : List (Plane (Seat r c)) :=
  unique (@SeatingPlaneKeys.key r c) 0 (rawSeat r w s)

lemma seatUnique_map_tag (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) :
    (seatUnique r w s).map tag = natArr r w s := by
  unfold seatUnique natArr
  rw [unique_map tag (@SeatingPlaneKeys.key r c) (natKey (r + 2 * c)) tagged_key, rawSeat_map_tag]

lemma seatUnique_nodup (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) :
    (seatUnique r w s).Nodup :=
  SeatingFastUnique.nodup _ SeatingPlaneKeys.injective 0 _

lemma unique_build_perm {D V : Type*} [LinearOrder V] (k : Plane V → ℕ) (hk : Function.Injective k)
    (L M : List D) (p q : D → Point V) :
    (unique k 0 (sameLayer L p ++ sameLayer L q ++ M.filterMap fun i => collision (p i) (q i))).Perm
      (build L M p q) := by
  refine (List.perm_ext_iff_of_nodup (SeatingFastUnique.nodup k hk 0 _) (build_nodup L M p q)).mpr fun x => ?_
  simp [mem_unique k hk, build]

lemma seatUnique_perm (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) :
    (seatUnique r w s).Perm (arrangement r w s) :=
  @unique_build_perm _ _ (seatOrder r c) key injective (vertices r w) (rods r w)
    (domain (Fin r) w) (imagePt (Fin r) w s)

lemma natArr_length (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) :
    (natArr r w s).length = (arrangement r w s).length := by
  rw [← seatUnique_map_tag, List.length_map, (seatUnique_perm r w s).length_eq]

open scoped Classical in
lemma perm_fast_eq {D V : Type*} [LinearOrder V] [Fintype D] [Fintype V] (P : Pattern D V)
    (k : Plane V → ℕ) (hk : Function.Injective k) (L M : List D) (a : ∀ i, i ∈ L)
    (m : ∀ i, i ∈ M ↔ i ∈ P.moving) (u : List (Plane V)) (hu : u.Nodup)
    (hperm : u.Perm (build L M P.domain P.image)) (j : ℕ) :
    fast k j u = fast k j (build L M P.domain P.image) := by
  let z := build L M P.domain P.image
  have eq : u.toFinset = z.toFinset := by ext v; simp only [List.mem_toFinset]; exact hperm.mem_iff
  have ord : SeatingDeletionJets.Ordered z.toFinset := by
    dsimp only [z]; rw [toFinset_build P L M a m]; exact sorted _ _ _ _
  have h0 := SeatingBitEvaluator.correct k hk j u hu (eq ▸ ord)
  have h1 := SeatingBitEvaluator.correct k hk j z (build_nodup ..) ord
  rw [eq] at h0
  exact_mod_cast h0.trans h1.symm

lemma seatUnique_fast_eq (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    @SeatingBitEvaluator.fast _ (seatOrder r c) key j (seatUnique r w s) =
      SeatingFastJet.fastNum r w s j :=
  @perm_fast_eq _ _ (seatOrder r c) _ _ (pattern (Fin r) w s) key injective (vertices r w)
    (rods r w) (all_vertices w) (active_rods w s) (seatUnique r w s) (seatUnique_nodup r w s)
    (seatUnique_perm r w s) j

lemma natArr_pairs (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool)
    (h : (natArr r w s).length < 255) :
    pairs (r + 2 * c) (natArr r w s) = SeatingFastJet.fastNum r w s 2 := by
  have hu : (seatUnique r w s).length < 255 := by
    simpa [← seatUnique_map_tag] using h
  rw [SeatingPivotMasks.correct, ← seatUnique_map_tag, ← two_tag,
    @two_eq _ (seatOrder r c) key injective (seatUnique r w s) hu, seatUnique_fast_eq]

def fastSum {c : ℕ} (f : Fin c → ℕ) : ℕ := ((List.finRange c).map f).sum

lemma fastSum_eq {c : ℕ} (f : Fin c → ℕ) : fastSum f = ∑ i, f i :=
  (Fin.sum_univ_def f).symm

def kCompute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (g : ℕ) : ℤ :=
  if g = 0 then 48
  else
    let v : ℤ := ((r + fastSum w + c : ℕ) : ℤ)
    let l := natArr r w s
    if g = 1 then -48 * (l.length : ℤ) + 24 * v * (v - 1)
    else if l.length < 255 then
      48 * pairs (r + 2 * c) l - 24 * v * (v - 1) * (l.length : ℤ) + 2 * v * (v - 1) * (v + 1) * (3 * v - 2)
    else SeatingRadixJets.compute r w s g

lemma kCompute_eq (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (g : ℕ) (hg : g ≤ 2) :
    kCompute r w s g = SeatingFastJet.compute r w s g := by
  have hv : fastSum w = ∑ i, w i := fastSum_eq w
  have hl : (natArr r w s).length = (arrangement r w s).length := natArr_length r w s
  interval_cases g
  · simp [kCompute, SeatingFastJet.compute, SeatingExactJet.scaled, SeatingFastJet.fastNum, SeatingBitEvaluator.fast]
  · simp only [kCompute, Nat.one_ne_zero, ↓reduceIte, hv, hl,
      SeatingFastJet.compute, SeatingExactJet.scaled, SeatingFastJet.fastNum, SeatingBitEvaluator.fast]
    ring
  · unfold kCompute
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    split_ifs with hlt
    · rw [natArr_pairs r w s hlt, hv, hl]
      unfold SeatingFastJet.compute SeatingExactJet.scaled
      have h0 : SeatingFastJet.fastNum r w s 0 = 1 := rfl
      have h1 : SeatingFastJet.fastNum r w s 1 = -((arrangement r w s).length : ℤ) := rfl
      rw [h0, h1]
      ring
    · exact SeatingRadixJets.compute_eq r w s 2

def listWords {A : Type*} (elems : List A) : (n : ℕ) → ((Fin n → A) → ℤ) → ℤ
  | 0, F => F Fin.elim0
  | n + 1, F => ((elems.map fun x => listWords elems n fun t => F (Fin.cons x t))).sum

lemma listWords_fin (m : ℕ) : ∀ (n : ℕ) (F : (Fin n → Fin m) → ℤ),
    listWords (List.finRange m) n F = words (Fin m) n F
  | 0, _ => rfl
  | n + 1, F => by
    simp only [listWords, words, Fin.sum_univ_def]
    congr 2
    funext x
    exact listWords_fin m n _

lemma listWords_bool : ∀ (n : ℕ) (F : (Fin n → Bool) → ℤ),
    listWords [false, true] n F = words Bool n F
  | 0, _ => rfl
  | n + 1, F => by
    simp only [listWords, words, Fintype.sum_bool, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [listWords_bool n _, listWords_bool n _, add_comm]

def integer (d g r c : ℕ) : ℤ :=
  listWords (List.finRange (d + 1)) c fun a =>
    if fastSum (fun i => (a i).val) = d then
      listWords [false, true] c fun s => kCompute r (fun i => (a i).val + 1) s g
    else 0

theorem integer_eq (d g r c : ℕ) (hg : g ≤ 2) :
    integer d g r c = SeatingNumericSamples.integer d g r c := by
  unfold integer SeatingNumericSamples.integer
  rw [listWords_fin]
  apply congrArg (words (Fin (d + 1)) c)
  funext a
  rw [fastSum_eq]
  split_ifs with hd
  · rw [listWords_bool]
    apply congrArg (words Bool c)
    funext s
    exact kCompute_eq r (fun i => (a i).val + 1) s g hg
  · rfl

end SeatingKernelFast
end

section

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_0 : SeatingNumericSamples.integer 0 2 0 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_1 : SeatingNumericSamples.integer 0 2 0 1 = -48 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_1_0 : SeatingNumericSamples.integer 0 2 1 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_2 : SeatingNumericSamples.integer 0 2 0 2 = 48 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_1_1 : SeatingNumericSamples.integer 0 2 1 1 = -144 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_2_0 : SeatingNumericSamples.integer 0 2 2 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_3 : SeatingNumericSamples.integer 0 2 0 3 = 4320 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_1_2 : SeatingNumericSamples.integer 0 2 1 2 = 1584 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_2_1 : SeatingNumericSamples.integer 0 2 2 1 = -48 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_3_0 : SeatingNumericSamples.integer 0 2 3 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_4 : SeatingNumericSamples.integer 0 2 0 4 = 41088 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_1_3 : SeatingNumericSamples.integer 0 2 1 3 = 19296 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_2_2 : SeatingNumericSamples.integer 0 2 2 2 = 5424 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_3_1 : SeatingNumericSamples.integer 0 2 3 1 = 240 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_4_0 : SeatingNumericSamples.integer 0 2 4 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_0_0 : SeatingNumericSamples.integer 1 1 0 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_0_1 : SeatingNumericSamples.integer 1 1 0 1 = 96 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_1_0 : SeatingNumericSamples.integer 1 1 1 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_0_2 : SeatingNumericSamples.integer 1 1 0 2 = -576 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_1_1 : SeatingNumericSamples.integer 1 1 1 1 = -192 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_2_0 : SeatingNumericSamples.integer 1 1 2 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_0_3 : SeatingNumericSamples.integer 1 1 0 3 = -6912 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_1_2 : SeatingNumericSamples.integer 1 1 1 2 = -2496 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_2_1 : SeatingNumericSamples.integer 1 1 2 1 = -480 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_3_0 : SeatingNumericSamples.integer 1 1 3 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_0_0 : SeatingNumericSamples.integer 2 0 0 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_0_1 : SeatingNumericSamples.integer 2 0 0 1 = 96 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_1_0 : SeatingNumericSamples.integer 2 0 1 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_0_2 : SeatingNumericSamples.integer 2 0 0 2 = 576 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_1_1 : SeatingNumericSamples.integer 2 0 1 1 = 96 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_2_0 : SeatingNumericSamples.integer 2 0 2 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

end SeatingCertifiedSamples
end
section

open Finset SeatingFiniteWords SeatingRodEquivalence SeatingSharedBase SeatingPackedNaturals
open SeatingBitEvaluator SeatingRadixJets SeatingUnitPlanes SeatingPlaneKeys SeatingExactJet

namespace SeatingSingleExtra

abbrev Shade := Fin 2 × Bool

def histogram {c : ℕ} (a : Fin c → Fin 2) (s : Fin c → Bool) (t : Shade) :=
  (univ.filter (fun i => (a i,s i)=t)).card

def lastExtra (c : ℕ) (i : Fin c) : Fin 2 := if i.val+1=c then 1 else 0

def signs (c b : ℕ) (positive : Bool) (i : Fin c) : Bool :=
  if i.val+1=c then positive else decide (i.val<b)

def longPositive {c : ℕ} (a : Fin c → Fin 2) (s : Fin c → Bool) :=
  decide (0<histogram a s (1,true))

def sameShape {c : ℕ} (a : Fin c → Fin 2) (s : Fin c → Bool) :=
  decide (∀ t : Shade,histogram a s t=
    histogram (lastExtra c) (signs c (histogram a s (0,true)) (longPositive a s)) t)

def errors (c : ℕ) :=
  words (Fin 2) c (fun a => if ∑ i,(a i).val=1 then
    words Bool c (fun s => if sameShape a s then (0:ℕ) else 1) else 0)

lemma shape {c : ℕ} (hc : errors c=0) (a : Fin c → Fin 2) (ha : ∑ i,(a i).val=1)
    (s : Fin c → Bool) : sameShape a s=true := by
  unfold errors at hc
  rw [words_eq,Finset.sum_eq_zero_iff] at hc
  have h := hc a (mem_univ _)
  rw [if_pos ha,words_eq,Finset.sum_eq_zero_iff] at h
  have e := h s (mem_univ _)
  by_contra hn
  simp [hn] at e

lemma exchange {c : ℕ} (a b : Fin c → Fin 2) (s t : Fin c → Bool)
    (h : ∀ v,histogram a s v=histogram b t v) :
    ∃ e : Equiv.Perm (Fin c),b=a ∘ e ∧ t=s ∘ e := by
  let x : Fin c → Shade := fun i => (a i,s i)
  let y : Fin c → Shade := fun i => (b i,t i)
  have sizes (v : Shade) :
      Fintype.card {i // y i=v}=Fintype.card {i // x i=v} := by
    simpa [Fintype.card_subtype,y,x,histogram] using (h v).symm
  let fibers (v : Shade) := Fintype.equivOfCardEq (sizes v)
  let e := Equiv.ofFiberEquiv fibers
  have same (i : Fin c) : x (e i)=y i := Equiv.ofFiberEquiv_map fibers i
  exact ⟨e,funext fun i => (congrArg Prod.fst (same i)).symm,
    funext fun i => (congrArg Prod.snd (same i)).symm⟩

lemma equivalent (r c : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool)
    (e : Equiv.Perm (Fin c)) : SeatingFastJet.compute r w s 2=
    SeatingFastJet.compute r (w ∘ e) (s ∘ e) 2 := by
  have eq := jet_equiv (Equiv.refl (Fin r)) e w s 2
  have l := SeatingFastJet.correct r c w s 2 (by decide)
  have k := SeatingFastJet.correct r c (w ∘ e) (s ∘ e) 2 (by decide)
  exact_mod_cast l.trans ((congrArg (fun v : ℝ => 48*v) eq).trans k.symm)

def weighted {c : ℕ} (a : Fin c → Fin 2) (i : Fin c) := (a i).val+1

def tableSum (c : ℕ) (W : ℕ → Bool → ℤ) :=
  words (Fin 2) c (fun a => if ∑ i,(a i).val=1 then
    words Bool c (fun s => W (histogram a s (0,true)) (longPositive a s)) else 0)

/-- Relabeling by the four pairs of width and orientation removes all duplicates
among the profiles with exactly one extra edge. -/
theorem certify (r c : ℕ) (hc : errors c=0) (W : ℕ → Bool → ℤ)
    (checked : ∀ b,b≤c → ∀ z,SeatingRadixJets.compute r (weighted (lastExtra c)) (signs c b z) 2=W b z) :
    SeatingNumericSamples.integer 1 2 r c=tableSum c W := by
  unfold SeatingNumericSamples.integer tableSum
  apply congrArg (words (Fin 2) c)
  funext a
  by_cases ha : ∑ i,(a i).val=1
  · simp only [if_pos ha]
    apply congrArg (words Bool c)
    funext s
    let b := histogram a s (0,true)
    let z := longPositive a s
    have good := of_decide_eq_true (shape hc a ha s)
    obtain ⟨e,hw,hs⟩ := exchange a (lastExtra c) s (signs c b z) good
    have w : weighted (lastExtra c)=weighted a ∘ e := by rw [hw]; rfl
    have hb : b≤c := by simpa [b,histogram] using (univ.filter (fun i => (a i,s i)=((0:Fin 2),true))).card_le_univ
    change SeatingFastJet.compute r (weighted a) s 2=W b z
    rw [equivalent r c (weighted a) s e,←w,←hs,←SeatingRadixJets.compute_eq,checked _ hb]
  · simp only [if_neg ha]

/-- A literal list certificate is sufficient to evaluate the quadratic coefficient.
Its order is certified by raw, and the integer computation uses the packed residues. -/
theorem two_value (r c : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (L : List P)
    (listed : raw r w s=L) (short : L.length<255) :
    SeatingRadixJets.compute r w s 2 =
    let v : ℤ := ((r+(∑ i,w i)+c : ℕ):ℤ)
    48*two (natKey (r+2*c)) L-24*v*(v-1)*(L.length:ℤ)+2*v*(v-1)*(v+1)*(3*v-2) := by
  let l := ordered r w s
  have map' : l.map tag=L := listed
  have sz : l.length<255 := by simpa [←map'] using short
  have one' : SeatingFastJet.fastNum r w s 1= -(L.length:ℤ) := by
    rw [reordered]; change -(l.length:ℤ)=_
    have eq := congrArg List.length map'; simp only [List.length_map] at eq; rw [eq]
  have two' : SeatingFastJet.fastNum r w s 2=two (natKey (r+2*c)) L := by
    rw [reordered,←@two_eq _ (seatOrder r c) key SeatingPlaneKeys.injective l sz,two_tag,map']
  have zero' : SeatingFastJet.fastNum r w s 0=1 := rfl
  rw [SeatingRadixJets.compute_eq]
  unfold SeatingFastJet.compute
  simp only [scaled,one',two',zero']; ring

end SeatingSingleExtra

end

section

open SeatingSingleExtra

namespace SeatingShapeCounts

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c1 : errors 1=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c2 : errors 2=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c3 : errors 3=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c4 : errors 4=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c5 : errors 5=0 := by decide +kernel

end SeatingShapeCounts

end
section

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_0 : SeatingNumericSamples.integer 2 1 0 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_1 : SeatingNumericSamples.integer 2 1 0 1 = 336 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_1_0 : SeatingNumericSamples.integer 2 1 1 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_2 : SeatingNumericSamples.integer 2 1 0 2 = 576 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_1_1 : SeatingNumericSamples.integer 2 1 1 1 = -48 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_2_0 : SeatingNumericSamples.integer 2 1 2 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_3 : SeatingNumericSamples.integer 2 1 0 3 = -8064 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_1_2 : SeatingNumericSamples.integer 2 1 1 2 = -2880 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_2_1 : SeatingNumericSamples.integer 2 1 2 1 = -432 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_3_0 : SeatingNumericSamples.integer 2 1 3 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_4 : SeatingNumericSamples.integer 2 1 0 4 = -76800 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_1_3 : SeatingNumericSamples.integer 2 1 1 3 = -26496 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_2_2 : SeatingNumericSamples.integer 2 1 2 2 = -6336 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_3_1 : SeatingNumericSamples.integer 2 1 3 1 = -816 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_4_0 : SeatingNumericSamples.integer 2 1 4 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_0_0 : SeatingNumericSamples.integer 3 0 0 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_0_1 : SeatingNumericSamples.integer 3 0 0 1 = 96 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_1_0 : SeatingNumericSamples.integer 3 0 1 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_0_2 : SeatingNumericSamples.integer 3 0 0 2 = 768 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_1_1 : SeatingNumericSamples.integer 3 0 1 1 = 96 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_2_0 : SeatingNumericSamples.integer 3 0 2 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_0_3 : SeatingNumericSamples.integer 3 0 0 3 = 3840 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_1_2 : SeatingNumericSamples.integer 3 0 1 2 = 768 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_2_1 : SeatingNumericSamples.integer 3 0 2 1 = 96 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_3_0 : SeatingNumericSamples.integer 3 0 3 0 = 0 := by rw [← SeatingKernelFast.integer_eq _ _ _ _ (by decide)]; decide +kernel

end SeatingCertifiedSamples

end
section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_0_0 : SeatingNumericSamples.integer 1 2 0 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x1

def base : List P := []

def pre0m : List P := [(0,1,0),(0,1,-2),(0,1,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 1)) (signs 1 0 false) 2=-96 := by
  have h : raw 0 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(0,1,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 1)) (signs 1 0 true) 2=192 := by
  have h : raw 0 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => -96
  | _,true => 192

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 0 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase0x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_1 : SeatingNumericSamples.integer 1 2 0 1=96 := by
  refine (SeatingSingleExtra.certify 0 1 SeatingShapeCounts.c1 SeatingExtraCase0x1.values SeatingExtraCase0x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_1_0 : SeatingNumericSamples.integer 1 2 1 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x2

def base : List P := [(0,2,0),(1,3,0),(0,2,-1),(1,3,-1),(0,2,1),(1,3,1),(0,2,-2),(1,3,-2)]

def pre0m : List P := [(2,3,0),(0,1,-1),(0,1,1),(2,3,-2),(2,3,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 2)) (signs 2 0 false) 2=-144 := by
  have h : raw 0 (weighted (lastExtra 2)) (signs 2 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 2 (weighted (lastExtra 2)) (signs 2 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(2,3,0),(0,1,-1),(0,1,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 2)) (signs 2 0 true) 2=-144 := by
  have h : raw 0 (weighted (lastExtra 2)) (signs 2 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 2 (weighted (lastExtra 2)) (signs 2 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(0,1,0),(2,3,0),(2,3,-2),(2,3,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 0 (weighted (lastExtra 2)) (signs 2 1 false) 2=-192 := by
  have h : raw 0 (weighted (lastExtra 2)) (signs 2 1 false)=pre1m++base := by decide +kernel
  refine (two_value 0 2 (weighted (lastExtra 2)) (signs 2 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(0,1,0),(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 0 (weighted (lastExtra 2)) (signs 2 1 true) 2=-96 := by
  have h : raw 0 (weighted (lastExtra 2)) (signs 2 1 true)=pre1p++base := by decide +kernel
  refine (two_value 0 2 (weighted (lastExtra 2)) (signs 2 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => -144
  | 0,true => -144
  | _,false => -192
  | _,true => -96

lemma checked (b : ℕ) (hb : b≤2) (z : Bool) : compute 0 (weighted (lastExtra 2)) (signs 2 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · have eq : signs 2 2 false=signs 2 1 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 2)) t 2) eq).trans val1m
  · have eq : signs 2 2 true=signs 2 1 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 2)) t 2) eq).trans val1p

end SeatingExtraCase0x2

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_2 : SeatingNumericSamples.integer 1 2 0 2=-1152 := by
  refine (SeatingSingleExtra.certify 0 2 SeatingShapeCounts.c2 SeatingExtraCase0x2.values SeatingExtraCase0x2.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase1x1

def base : List P := [(0,1,0),(0,2,0),(0,1,-1),(0,2,-1),(0,1,-2),(0,2,-2)]

def pre0m : List P := [(1,2,0),(1,2,-2),(1,2,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 1 (weighted (lastExtra 1)) (signs 1 0 false) 2=-336 := by
  have h : raw 1 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 1 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(1,2,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 1 (weighted (lastExtra 1)) (signs 1 0 true) 2=-240 := by
  have h : raw 1 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 1 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => -336
  | _,true => -240

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 1 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase1x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_1_1 : SeatingNumericSamples.integer 1 2 1 1=-576 := by
  refine (SeatingSingleExtra.certify 1 1 SeatingShapeCounts.c1 SeatingExtraCase1x1.values SeatingExtraCase1x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_2_0 : SeatingNumericSamples.integer 1 2 2 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x3

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,4,-2),(2,4,-2),(1,5,-2),(3,5,-2)]

def pre0m : List P := [(4,5,0),(0,1,-1),(2,3,-1),(0,1,1),(2,3,1),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 3)) (signs 3 0 false) 2=384 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(4,5,0),(0,1,-1),(2,3,-1),(0,1,1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 3)) (signs 3 0 true) 2=-96 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(0,1,0),(4,5,0),(2,3,-1),(2,3,1),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 0 (weighted (lastExtra 3)) (signs 3 1 false) 2=96 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 1 false)=pre1m++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(0,1,0),(4,5,0),(2,3,-1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 0 (weighted (lastExtra 3)) (signs 3 1 true) 2=-288 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 1 true)=pre1p++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(0,1,0),(2,3,0),(4,5,0),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 0 (weighted (lastExtra 3)) (signs 3 2 false) 2=-144 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 2 false)=pre2m++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(0,1,0),(2,3,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 0 (weighted (lastExtra 3)) (signs 3 2 true) 2=-432 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 2 true)=pre2p++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 384
  | 0,true => -96
  | 1,false => 96
  | 1,true => -288
  | _,false => -144
  | _,true => -432

lemma checked (b : ℕ) (hb : b≤3) (z : Bool) : compute 0 (weighted (lastExtra 3)) (signs 3 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · have eq : signs 3 3 false=signs 3 2 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 3)) t 2) eq).trans val2m
  · have eq : signs 3 3 true=signs 3 2 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 3)) t 2) eq).trans val2p

end SeatingExtraCase0x3

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_3 : SeatingNumericSamples.integer 1 2 0 3=-2016 := by
  refine (SeatingSingleExtra.certify 0 3 SeatingShapeCounts.c3 SeatingExtraCase0x3.values SeatingExtraCase0x3.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase1x2

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,3,1),(2,4,1),(0,3,-2),(1,3,-2),(0,4,-2),(2,4,-2)]

def pre0m : List P := [(3,4,0),(1,2,-1),(1,2,1),(3,4,-2),(3,4,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 1 (weighted (lastExtra 2)) (signs 2 0 false) 2=240 := by
  have h : raw 1 (weighted (lastExtra 2)) (signs 2 0 false)=pre0m++base := by decide +kernel
  refine (two_value 1 2 (weighted (lastExtra 2)) (signs 2 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(3,4,0),(1,2,-1),(1,2,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 1 (weighted (lastExtra 2)) (signs 2 0 true) 2=-144 := by
  have h : raw 1 (weighted (lastExtra 2)) (signs 2 0 true)=pre0p++base := by decide +kernel
  refine (two_value 1 2 (weighted (lastExtra 2)) (signs 2 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(1,2,0),(3,4,0),(3,4,-2),(3,4,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 1 (weighted (lastExtra 2)) (signs 2 1 false) 2=-48 := by
  have h : raw 1 (weighted (lastExtra 2)) (signs 2 1 false)=pre1m++base := by decide +kernel
  refine (two_value 1 2 (weighted (lastExtra 2)) (signs 2 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(1,2,0),(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 1 (weighted (lastExtra 2)) (signs 2 1 true) 2=-336 := by
  have h : raw 1 (weighted (lastExtra 2)) (signs 2 1 true)=pre1p++base := by decide +kernel
  refine (two_value 1 2 (weighted (lastExtra 2)) (signs 2 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 240
  | 0,true => -144
  | _,false => -48
  | _,true => -336

lemma checked (b : ℕ) (hb : b≤2) (z : Bool) : compute 1 (weighted (lastExtra 2)) (signs 2 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · have eq : signs 2 2 false=signs 2 1 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 2)) t 2) eq).trans val1m
  · have eq : signs 2 2 true=signs 2 1 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 2)) t 2) eq).trans val1p

end SeatingExtraCase1x2

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_1_2 : SeatingNumericSamples.integer 1 2 1 2=-576 := by
  refine (SeatingSingleExtra.certify 1 2 SeatingShapeCounts.c2 SeatingExtraCase1x2.values SeatingExtraCase1x2.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase2x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,2,-2),(1,2,-2),(0,3,-2),(1,3,-2)]

def pre0m : List P := [(2,3,0),(2,3,-2),(2,3,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 2 (weighted (lastExtra 1)) (signs 1 0 false) 2=-288 := by
  have h : raw 2 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 2 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 2 (weighted (lastExtra 1)) (signs 1 0 true) 2=-384 := by
  have h : raw 2 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 2 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => -288
  | _,true => -384

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 2 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase2x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_2_1 : SeatingNumericSamples.integer 1 2 2 1=-672 := by
  refine (SeatingSingleExtra.certify 2 1 SeatingShapeCounts.c1 SeatingExtraCase2x1.values SeatingExtraCase2x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_3_0 : SeatingNumericSamples.integer 1 2 3 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x4

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(0,6,-2),(2,6,-2),(4,6,-2),(1,7,-2),(3,7,-2),(5,7,-2)]

def pre0m : List P := [(6,7,0),(0,1,-1),(2,3,-1),(4,5,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 4)) (signs 4 0 false) 2=2640 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(6,7,0),(0,1,-1),(2,3,-1),(4,5,-1),(0,1,1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 4)) (signs 4 0 true) 2=1488 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(0,1,0),(6,7,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 0 (weighted (lastExtra 4)) (signs 4 1 false) 2=2016 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 1 false)=pre1m++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(0,1,0),(6,7,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 0 (weighted (lastExtra 4)) (signs 4 1 true) 2=960 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 1 true)=pre1p++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(0,1,0),(2,3,0),(6,7,0),(4,5,-1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 0 (weighted (lastExtra 4)) (signs 4 2 false) 2=1440 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 2 false)=pre2m++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(0,1,0),(2,3,0),(6,7,0),(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 0 (weighted (lastExtra 4)) (signs 4 2 true) 2=480 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 2 true)=pre2p++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3m : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3m : compute 0 (weighted (lastExtra 4)) (signs 4 3 false) 2=912 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 3 false)=pre3m++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 3 false) (pre3m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3p : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3p : compute 0 (weighted (lastExtra 4)) (signs 4 3 true) 2=48 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 3 true)=pre3p++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 3 true) (pre3p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 2640
  | 0,true => 1488
  | 1,false => 2016
  | 1,true => 960
  | 2,false => 1440
  | 2,true => 480
  | _,false => 912
  | _,true => 48

lemma checked (b : ℕ) (hb : b≤4) (z : Bool) : compute 0 (weighted (lastExtra 4)) (signs 4 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · exact val3m
  · exact val3p
  · have eq : signs 4 4 false=signs 4 3 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 4)) t 2) eq).trans val3m
  · have eq : signs 4 4 true=signs 4 3 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 4)) t 2) eq).trans val3p

end SeatingExtraCase0x4

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_4 : SeatingNumericSamples.integer 1 2 0 4=79104 := by
  refine (SeatingSingleExtra.certify 0 4 SeatingShapeCounts.c4 SeatingExtraCase0x4.values SeatingExtraCase0x4.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase1x3

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1),(0,5,-2),(1,5,-2),(3,5,-2),(0,6,-2),(2,6,-2),(4,6,-2)]

def pre0m : List P := [(5,6,0),(1,2,-1),(3,4,-1),(1,2,1),(3,4,1),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 1 (weighted (lastExtra 3)) (signs 3 0 false) 2=2640 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 0 false)=pre0m++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(5,6,0),(1,2,-1),(3,4,-1),(1,2,1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 1 (weighted (lastExtra 3)) (signs 3 0 true) 2=1584 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 0 true)=pre0p++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(1,2,0),(5,6,0),(3,4,-1),(3,4,1),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 1 (weighted (lastExtra 3)) (signs 3 1 false) 2=2016 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 1 false)=pre1m++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(1,2,0),(5,6,0),(3,4,-1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 1 (weighted (lastExtra 3)) (signs 3 1 true) 2=1056 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 1 true)=pre1p++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(1,2,0),(3,4,0),(5,6,0),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 1 (weighted (lastExtra 3)) (signs 3 2 false) 2=1440 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 2 false)=pre2m++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(1,2,0),(3,4,0),(5,6,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 1 (weighted (lastExtra 3)) (signs 3 2 true) 2=576 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 2 true)=pre2p++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 2640
  | 0,true => 1584
  | 1,false => 2016
  | 1,true => 1056
  | _,false => 1440
  | _,true => 576

lemma checked (b : ℕ) (hb : b≤3) (z : Bool) : compute 1 (weighted (lastExtra 3)) (signs 3 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · have eq : signs 3 3 false=signs 3 2 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 3)) t 2) eq).trans val2m
  · have eq : signs 3 3 true=signs 3 2 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 3)) t 2) eq).trans val2p

end SeatingExtraCase1x3

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_1_3 : SeatingNumericSamples.integer 1 2 1 3=37152 := by
  refine (SeatingSingleExtra.certify 1 3 SeatingShapeCounts.c3 SeatingExtraCase1x3.values SeatingExtraCase1x3.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase2x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(2,4,1),(3,5,1),(0,4,-2),(1,4,-2),(2,4,-2),(0,5,-2),(1,5,-2),(3,5,-2)]

def pre0m : List P := [(4,5,0),(2,3,-1),(2,3,1),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 2 (weighted (lastExtra 2)) (signs 2 0 false) 2=1584 := by
  have h : raw 2 (weighted (lastExtra 2)) (signs 2 0 false)=pre0m++base := by decide +kernel
  refine (two_value 2 2 (weighted (lastExtra 2)) (signs 2 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(4,5,0),(2,3,-1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 2 (weighted (lastExtra 2)) (signs 2 0 true) 2=816 := by
  have h : raw 2 (weighted (lastExtra 2)) (signs 2 0 true)=pre0p++base := by decide +kernel
  refine (two_value 2 2 (weighted (lastExtra 2)) (signs 2 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(2,3,0),(4,5,0),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 2 (weighted (lastExtra 2)) (signs 2 1 false) 2=1056 := by
  have h : raw 2 (weighted (lastExtra 2)) (signs 2 1 false)=pre1m++base := by decide +kernel
  refine (two_value 2 2 (weighted (lastExtra 2)) (signs 2 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(2,3,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 2 (weighted (lastExtra 2)) (signs 2 1 true) 2=384 := by
  have h : raw 2 (weighted (lastExtra 2)) (signs 2 1 true)=pre1p++base := by decide +kernel
  refine (two_value 2 2 (weighted (lastExtra 2)) (signs 2 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 1584
  | 0,true => 816
  | _,false => 1056
  | _,true => 384

lemma checked (b : ℕ) (hb : b≤2) (z : Bool) : compute 2 (weighted (lastExtra 2)) (signs 2 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · have eq : signs 2 2 false=signs 2 1 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 2)) t 2) eq).trans val1m
  · have eq : signs 2 2 true=signs 2 1 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 2)) t 2) eq).trans val1p

end SeatingExtraCase2x2

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_2_2 : SeatingNumericSamples.integer 1 2 2 2=7680 := by
  refine (SeatingSingleExtra.certify 2 2 SeatingShapeCounts.c2 SeatingExtraCase2x2.values SeatingExtraCase2x2.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase3x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,3,-2),(1,3,-2),(2,3,-2),(0,4,-2),(1,4,-2),(2,4,-2)]

def pre0m : List P := [(3,4,0),(3,4,-2),(3,4,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 3 (weighted (lastExtra 1)) (signs 1 0 false) 2=48 := by
  have h : raw 3 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 3 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 3 (weighted (lastExtra 1)) (signs 1 0 true) 2=-240 := by
  have h : raw 3 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 3 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => 48
  | _,true => -240

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 3 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 3 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 3 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase3x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_3_1 : SeatingNumericSamples.integer 1 2 3 1=-192 := by
  refine (SeatingSingleExtra.certify 3 1 SeatingShapeCounts.c1 SeatingExtraCase3x1.values SeatingExtraCase3x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_4_0 : SeatingNumericSamples.integer 1 2 4 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x5

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(0,8,1),(2,8,1),(4,8,1),(6,8,1),(1,9,1),(3,9,1),(5,9,1),(7,9,1),(0,8,-2),(2,8,-2),(4,8,-2),(6,8,-2),(1,9,-2),(3,9,-2),(5,9,-2),(7,9,-2)]

def pre0m : List P := [(8,9,0),(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 5)) (signs 5 0 false) 2=8352 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(8,9,0),(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 5)) (signs 5 0 true) 2=6336 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(0,1,0),(8,9,0),(2,3,-1),(4,5,-1),(6,7,-1),(2,3,1),(4,5,1),(6,7,1),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 0 (weighted (lastExtra 5)) (signs 5 1 false) 2=7296 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 1 false)=pre1m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(0,1,0),(8,9,0),(2,3,-1),(4,5,-1),(6,7,-1),(2,3,1),(4,5,1),(6,7,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 0 (weighted (lastExtra 5)) (signs 5 1 true) 2=5376 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 1 true)=pre1p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(0,1,0),(2,3,0),(8,9,0),(4,5,-1),(6,7,-1),(4,5,1),(6,7,1),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 0 (weighted (lastExtra 5)) (signs 5 2 false) 2=6288 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 2 false)=pre2m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(0,1,0),(2,3,0),(8,9,0),(4,5,-1),(6,7,-1),(4,5,1),(6,7,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 0 (weighted (lastExtra 5)) (signs 5 2 true) 2=4464 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 2 true)=pre2p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3m : List P := [(0,1,0),(2,3,0),(4,5,0),(8,9,0),(6,7,-1),(6,7,1),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3m : compute 0 (weighted (lastExtra 5)) (signs 5 3 false) 2=5328 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 3 false)=pre3m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 3 false) (pre3m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3p : List P := [(0,1,0),(2,3,0),(4,5,0),(8,9,0),(6,7,-1),(6,7,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3p : compute 0 (weighted (lastExtra 5)) (signs 5 3 true) 2=3600 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 3 true)=pre3p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 3 true) (pre3p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre4m : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val4m : compute 0 (weighted (lastExtra 5)) (signs 5 4 false) 2=4416 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 4 false)=pre4m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 4 false) (pre4m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre4p : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val4p : compute 0 (weighted (lastExtra 5)) (signs 5 4 true) 2=2784 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 4 true)=pre4p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 4 true) (pre4p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 8352
  | 0,true => 6336
  | 1,false => 7296
  | 1,true => 5376
  | 2,false => 6288
  | 2,true => 4464
  | 3,false => 5328
  | 3,true => 3600
  | _,false => 4416
  | _,true => 2784

lemma checked (b : ℕ) (hb : b≤5) (z : Bool) : compute 0 (weighted (lastExtra 5)) (signs 5 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · exact val3m
  · exact val3p
  · exact val4m
  · exact val4p
  · have eq : signs 5 5 false=signs 5 4 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 5)) t 2) eq).trans val4m
  · have eq : signs 5 5 true=signs 5 4 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 5)) t 2) eq).trans val4p

end SeatingExtraCase0x5

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_5 : SeatingNumericSamples.integer 1 2 0 5=864000 := by
  refine (SeatingSingleExtra.certify 0 5 SeatingShapeCounts.c5 SeatingExtraCase0x5.values SeatingExtraCase0x5.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase1x4

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(2,8,1),(4,8,1),(6,8,1),(0,7,-2),(1,7,-2),(3,7,-2),(5,7,-2),(0,8,-2),(2,8,-2),(4,8,-2),(6,8,-2)]

def pre0m : List P := [(7,8,0),(1,2,-1),(3,4,-1),(5,6,-1),(1,2,1),(3,4,1),(5,6,1),(7,8,-2),(7,8,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 1 (weighted (lastExtra 4)) (signs 4 0 false) 2=8592 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 0 false)=pre0m++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(7,8,0),(1,2,-1),(3,4,-1),(5,6,-1),(1,2,1),(3,4,1),(5,6,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 1 (weighted (lastExtra 4)) (signs 4 0 true) 2=6672 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 0 true)=pre0p++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(1,2,0),(7,8,0),(3,4,-1),(5,6,-1),(3,4,1),(5,6,1),(7,8,-2),(7,8,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 1 (weighted (lastExtra 4)) (signs 4 1 false) 2=7536 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 1 false)=pre1m++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(1,2,0),(7,8,0),(3,4,-1),(5,6,-1),(3,4,1),(5,6,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 1 (weighted (lastExtra 4)) (signs 4 1 true) 2=5712 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 1 true)=pre1p++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(1,2,0),(3,4,0),(7,8,0),(5,6,-1),(5,6,1),(7,8,-2),(7,8,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 1 (weighted (lastExtra 4)) (signs 4 2 false) 2=6528 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 2 false)=pre2m++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(1,2,0),(3,4,0),(7,8,0),(5,6,-1),(5,6,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 1 (weighted (lastExtra 4)) (signs 4 2 true) 2=4800 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 2 true)=pre2p++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3m : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0),(7,8,-2),(7,8,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3m : compute 1 (weighted (lastExtra 4)) (signs 4 3 false) 2=5568 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 3 false)=pre3m++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 3 false) (pre3m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3p : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3p : compute 1 (weighted (lastExtra 4)) (signs 4 3 true) 2=3936 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 3 true)=pre3p++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 3 true) (pre3p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 8592
  | 0,true => 6672
  | 1,false => 7536
  | 1,true => 5712
  | 2,false => 6528
  | 2,true => 4800
  | _,false => 5568
  | _,true => 3936

lemma checked (b : ℕ) (hb : b≤4) (z : Bool) : compute 1 (weighted (lastExtra 4)) (signs 4 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · exact val3m
  · exact val3p
  · have eq : signs 4 4 false=signs 4 3 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 4)) t 2) eq).trans val3m
  · have eq : signs 4 4 true=signs 4 3 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 4)) t 2) eq).trans val3p

end SeatingExtraCase1x4

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_1_4 : SeatingNumericSamples.integer 1 2 1 4=393984 := by
  refine (SeatingSingleExtra.certify 1 4 SeatingShapeCounts.c4 SeatingExtraCase1x4.values SeatingExtraCase1x4.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase2x3

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(2,4,1),(3,5,1),(2,6,1),(4,6,1),(3,7,1),(5,7,1),(0,6,-2),(1,6,-2),(2,6,-2),(4,6,-2),(0,7,-2),(1,7,-2),(3,7,-2),(5,7,-2)]

def pre0m : List P := [(6,7,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 2 (weighted (lastExtra 3)) (signs 3 0 false) 2=6912 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 0 false)=pre0m++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(6,7,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 2 (weighted (lastExtra 3)) (signs 3 0 true) 2=5280 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 0 true)=pre0p++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(2,3,0),(6,7,0),(4,5,-1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 2 (weighted (lastExtra 3)) (signs 3 1 false) 2=5952 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 1 false)=pre1m++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(2,3,0),(6,7,0),(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 2 (weighted (lastExtra 3)) (signs 3 1 true) 2=4416 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 1 true)=pre1p++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(2,3,0),(4,5,0),(6,7,0),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 2 (weighted (lastExtra 3)) (signs 3 2 false) 2=5040 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 2 false)=pre2m++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(2,3,0),(4,5,0),(6,7,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 2 (weighted (lastExtra 3)) (signs 3 2 true) 2=3600 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 2 true)=pre2p++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 6912
  | 0,true => 5280
  | 1,false => 5952
  | 1,true => 4416
  | _,false => 5040
  | _,true => 3600

lemma checked (b : ℕ) (hb : b≤3) (z : Bool) : compute 2 (weighted (lastExtra 3)) (signs 3 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · have eq : signs 3 3 false=signs 3 2 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 3)) t 2) eq).trans val2m
  · have eq : signs 3 3 true=signs 3 2 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 3)) t 2) eq).trans val2p

end SeatingExtraCase2x3

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_2_3 : SeatingNumericSamples.integer 1 2 2 3=124704 := by
  refine (SeatingSingleExtra.certify 2 3 SeatingShapeCounts.c3 SeatingExtraCase2x3.values SeatingExtraCase2x3.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase3x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(3,5,1),(4,6,1),(0,5,-2),(1,5,-2),(2,5,-2),(3,5,-2),(0,6,-2),(1,6,-2),(2,6,-2),(4,6,-2)]

def pre0m : List P := [(5,6,0),(3,4,-1),(3,4,1),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 3 (weighted (lastExtra 2)) (signs 2 0 false) 2=3888 := by
  have h : raw 3 (weighted (lastExtra 2)) (signs 2 0 false)=pre0m++base := by decide +kernel
  refine (two_value 3 2 (weighted (lastExtra 2)) (signs 2 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(5,6,0),(3,4,-1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 3 (weighted (lastExtra 2)) (signs 2 0 true) 2=2736 := by
  have h : raw 3 (weighted (lastExtra 2)) (signs 2 0 true)=pre0p++base := by decide +kernel
  refine (two_value 3 2 (weighted (lastExtra 2)) (signs 2 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(3,4,0),(5,6,0),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 3 (weighted (lastExtra 2)) (signs 2 1 false) 2=3120 := by
  have h : raw 3 (weighted (lastExtra 2)) (signs 2 1 false)=pre1m++base := by decide +kernel
  refine (two_value 3 2 (weighted (lastExtra 2)) (signs 2 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(3,4,0),(5,6,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 3 (weighted (lastExtra 2)) (signs 2 1 true) 2=2064 := by
  have h : raw 3 (weighted (lastExtra 2)) (signs 2 1 true)=pre1p++base := by decide +kernel
  refine (two_value 3 2 (weighted (lastExtra 2)) (signs 2 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 3888
  | 0,true => 2736
  | _,false => 3120
  | _,true => 2064

lemma checked (b : ℕ) (hb : b≤2) (z : Bool) : compute 3 (weighted (lastExtra 2)) (signs 2 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · have eq : signs 2 2 false=signs 2 1 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 3 (weighted (lastExtra 2)) t 2) eq).trans val1m
  · have eq : signs 2 2 true=signs 2 1 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 3 (weighted (lastExtra 2)) t 2) eq).trans val1p

end SeatingExtraCase3x2

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_3_2 : SeatingNumericSamples.integer 1 2 3 2=23616 := by
  refine (SeatingSingleExtra.certify 3 2 SeatingShapeCounts.c2 SeatingExtraCase3x2.values SeatingExtraCase3x2.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase4x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,4,-1),(1,4,-1),(2,4,-1),(3,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,4,-2),(1,4,-2),(2,4,-2),(3,4,-2),(0,5,-2),(1,5,-2),(2,5,-2),(3,5,-2)]

def pre0m : List P := [(4,5,0),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 4 (weighted (lastExtra 1)) (signs 1 0 false) 2=672 := by
  have h : raw 4 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 4 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 4 (weighted (lastExtra 1)) (signs 1 0 true) 2=192 := by
  have h : raw 4 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 4 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => 672
  | _,true => 192

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 4 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 4 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 4 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase4x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_4_1 : SeatingNumericSamples.integer 1 2 4 1=864 := by
  refine (SeatingSingleExtra.certify 4 1 SeatingShapeCounts.c1 SeatingExtraCase4x1.values SeatingExtraCase4x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_5_0 : SeatingNumericSamples.integer 1 2 5 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section
open Finset SeatingRationalTable SeatingCertifiedSamples
namespace SeatingSecondTables
def values0 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => -48
  | 1,0 => 0
  | 0,2 => 48
  | 1,1 => -144
  | 2,0 => 0
  | 0,3 => 4320
  | 1,2 => 1584
  | 2,1 => -48
  | 3,0 => 0
  | 0,4 => 41088
  | 1,3 => 19296
  | 2,2 => 5424
  | 3,1 => 240
  | 4,0 => 0
  | _,_ => 0

lemma checked0 (r c : ℕ) (h : r+c≤0+2*2) : SeatingNumericSamples.integer 0 2 r c=values0 r c := by
  have hr : r≤4 := by omega
  interval_cases r
  · have hc : c≤4 := by omega
    interval_cases c
    · exact s_0_2_0_0
    · exact s_0_2_0_1
    · exact s_0_2_0_2
    · exact s_0_2_0_3
    · exact s_0_2_0_4
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_0_2_1_0
    · exact s_0_2_1_1
    · exact s_0_2_1_2
    · exact s_0_2_1_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_0_2_2_0
    · exact s_0_2_2_1
    · exact s_0_2_2_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_0_2_3_0
    · exact s_0_2_3_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_0_2_4_0
def values1 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 96
  | 1,0 => 0
  | 0,2 => -576
  | 1,1 => -192
  | 2,0 => 0
  | 0,3 => -6912
  | 1,2 => -2496
  | 2,1 => -480
  | 3,0 => 0
  | _,_ => 0

lemma checked1 (r c : ℕ) (h : r+c≤1+2*1) : SeatingNumericSamples.integer 1 1 r c=values1 r c := by
  have hr : r≤3 := by omega
  interval_cases r
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_1_1_0_0
    · exact s_1_1_0_1
    · exact s_1_1_0_2
    · exact s_1_1_0_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_1_1_1_0
    · exact s_1_1_1_1
    · exact s_1_1_1_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_1_1_2_0
    · exact s_1_1_2_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_1_1_3_0
def values2 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 96
  | 1,0 => 0
  | 0,2 => 576
  | 1,1 => 96
  | 2,0 => 0
  | _,_ => 0

lemma checked2 (r c : ℕ) (h : r+c≤2+2*0) : SeatingNumericSamples.integer 2 0 r c=values2 r c := by
  have hr : r≤2 := by omega
  interval_cases r
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_2_0_0_0
    · exact s_2_0_0_1
    · exact s_2_0_0_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_2_0_1_0
    · exact s_2_0_1_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_2_0_2_0

set_option maxHeartbeats 1800000 in
theorem qtri02 : qTriangle values0 4 = -(1 / 2) :=
  (SeatingFractionArithmetic.certify values0 4 (-1) 2 (by decide) (by decide +kernel)).trans (by norm_num)

set_option maxHeartbeats 1800000 in
theorem qtri11 : qTriangle values1 3 = -2 :=
  (SeatingFractionArithmetic.certify values1 3 (-2) 1 (by decide) (by decide +kernel)).trans (by norm_num)

set_option maxHeartbeats 1800000 in
theorem qtri20 : qTriangle values2 2 = 0 :=
  (SeatingFractionArithmetic.certify values2 2 0 1 (by decide) (by decide +kernel)).trans (by norm_num)
end SeatingSecondTables
end

section
open Finset SeatingRationalTable SeatingCertifiedSamples
namespace SeatingThirdRestTables
def values1 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 96
  | 1,0 => 0
  | 0,2 => -1152
  | 1,1 => -576
  | 2,0 => 0
  | 0,3 => -2016
  | 1,2 => -576
  | 2,1 => -672
  | 3,0 => 0
  | 0,4 => 79104
  | 1,3 => 37152
  | 2,2 => 7680
  | 3,1 => -192
  | 4,0 => 0
  | 0,5 => 864000
  | 1,4 => 393984
  | 2,3 => 124704
  | 3,2 => 23616
  | 4,1 => 864
  | 5,0 => 0
  | _,_ => 0

lemma checked1 (r c : ℕ) (h : r+c≤1+2*2) : SeatingNumericSamples.integer 1 2 r c=values1 r c := by
  have hr : r≤5 := by omega
  interval_cases r
  · have hc : c≤5 := by omega
    interval_cases c
    · exact s_1_2_0_0
    · exact s_1_2_0_1
    · exact s_1_2_0_2
    · exact s_1_2_0_3
    · exact s_1_2_0_4
    · exact s_1_2_0_5
  · have hc : c≤4 := by omega
    interval_cases c
    · exact s_1_2_1_0
    · exact s_1_2_1_1
    · exact s_1_2_1_2
    · exact s_1_2_1_3
    · exact s_1_2_1_4
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_1_2_2_0
    · exact s_1_2_2_1
    · exact s_1_2_2_2
    · exact s_1_2_2_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_1_2_3_0
    · exact s_1_2_3_1
    · exact s_1_2_3_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_1_2_4_0
    · exact s_1_2_4_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_1_2_5_0
def values2 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 336
  | 1,0 => 0
  | 0,2 => 576
  | 1,1 => -48
  | 2,0 => 0
  | 0,3 => -8064
  | 1,2 => -2880
  | 2,1 => -432
  | 3,0 => 0
  | 0,4 => -76800
  | 1,3 => -26496
  | 2,2 => -6336
  | 3,1 => -816
  | 4,0 => 0
  | _,_ => 0

lemma checked2 (r c : ℕ) (h : r+c≤2+2*1) : SeatingNumericSamples.integer 2 1 r c=values2 r c := by
  have hr : r≤4 := by omega
  interval_cases r
  · have hc : c≤4 := by omega
    interval_cases c
    · exact s_2_1_0_0
    · exact s_2_1_0_1
    · exact s_2_1_0_2
    · exact s_2_1_0_3
    · exact s_2_1_0_4
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_2_1_1_0
    · exact s_2_1_1_1
    · exact s_2_1_1_2
    · exact s_2_1_1_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_2_1_2_0
    · exact s_2_1_2_1
    · exact s_2_1_2_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_2_1_3_0
    · exact s_2_1_3_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_2_1_4_0
def values3 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 96
  | 1,0 => 0
  | 0,2 => 768
  | 1,1 => 96
  | 2,0 => 0
  | 0,3 => 3840
  | 1,2 => 768
  | 2,1 => 96
  | 3,0 => 0
  | _,_ => 0

lemma checked3 (r c : ℕ) (h : r+c≤3+2*0) : SeatingNumericSamples.integer 3 0 r c=values3 r c := by
  have hr : r≤3 := by omega
  interval_cases r
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_3_0_0_0
    · exact s_3_0_0_1
    · exact s_3_0_0_2
    · exact s_3_0_0_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_3_0_1_0
    · exact s_3_0_1_1
    · exact s_3_0_1_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_3_0_2_0
    · exact s_3_0_2_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_3_0_3_0

set_option maxHeartbeats 1800000 in
theorem qtri12 : qTriangle values1 5 = 23 :=
  (SeatingFractionArithmetic.certify values1 (1+2*2) 23 1 (by decide) (by decide +kernel)).trans (by norm_num)

set_option maxHeartbeats 1800000 in
theorem qtri21 : qTriangle values2 4 = 7 :=
  (SeatingFractionArithmetic.certify values2 (2+2*1) 7 1 (by decide) (by decide +kernel)).trans (by norm_num)

set_option maxHeartbeats 1800000 in
theorem qtri30 : qTriangle values3 3 = 2 / 3 :=
  (SeatingFractionArithmetic.certify values3 (3+2*0) 2 3 (by decide) (by decide +kernel)).trans (by norm_num)
end SeatingThirdRestTables
end

end SeatingH3

open SeatingH3 in
theorem OMA.solution : OMA.R_oeis_a393831_R2_H3_R1.H3 := by
  let W : ℕ → ℕ → ℕ → ℕ → ℤ
    | 0, 2 => SeatingSecondTables.values0
    | 1, 1 => SeatingSecondTables.values1
    | 2, 0 => SeatingSecondTables.values2
    | 1, 2 => SeatingThirdRestTables.values1
    | 2, 1 => SeatingThirdRestTables.values2
    | 3, 0 => SeatingThirdRestTables.values3
    | _, _ => fun _ _ => 0
  refine ⟨W, ?_, SeatingSecondTables.qtri02, ?_, SeatingSecondTables.qtri11,
    ?_, SeatingSecondTables.qtri20, ?_, SeatingThirdRestTables.qtri12,
    ?_, SeatingThirdRestTables.qtri21, ?_, SeatingThirdRestTables.qtri30⟩
  · intro r c h; rw [show W 0 2 r c = SeatingSecondTables.values0 r c from rfl, ← SeatingSecondTables.checked0 r c h]
    exact SeatingSampleBridge.isS_integer 0 2 r c (by decide)
  · intro r c h; rw [show W 1 1 r c = SeatingSecondTables.values1 r c from rfl, ← SeatingSecondTables.checked1 r c h]
    exact SeatingSampleBridge.isS_integer 1 1 r c (by decide)
  · intro r c h; rw [show W 2 0 r c = SeatingSecondTables.values2 r c from rfl, ← SeatingSecondTables.checked2 r c h]
    exact SeatingSampleBridge.isS_integer 2 0 r c (by decide)
  · intro r c h; rw [show W 1 2 r c = SeatingThirdRestTables.values1 r c from rfl, ← SeatingThirdRestTables.checked1 r c h]
    exact SeatingSampleBridge.isS_integer 1 2 r c (by decide)
  · intro r c h; rw [show W 2 1 r c = SeatingThirdRestTables.values2 r c from rfl, ← SeatingThirdRestTables.checked2 r c h]
    exact SeatingSampleBridge.isS_integer 2 1 r c (by decide)
  · intro r c h; rw [show W 3 0 r c = SeatingThirdRestTables.values3 r c from rfl, ← SeatingThirdRestTables.checked3 r c h]
    exact SeatingSampleBridge.isS_integer 3 0 r c (by decide)
