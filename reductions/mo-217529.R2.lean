import OMAStatements.S_mo_217529
import Mathlib.GroupTheory.Coxeter.Inversion

/-!
Credit: @Aranduil. Source: https://mathoverflow.net/questions/217529
The two-change argument builds on @k-irona's desk observation.

Every integer weight on Coxeter reflections gives a signed crossing invariant.
The proof constructs an action on pairs consisting of a Coxeter group element
and an integer. The labels of the two braid words occur in reverse order.
For equal words following the same unsigned path, the total for any weight
of absolute value at most one is at most the length minus the Hamming distance
between sign vectors. This covers all paths with constant signs per reflection,
in particular all reduced paths in the Coxeter quotient.

A shortest counterexample has no internal common vertex. It changes equally
many positive and negative letters. If it changes only two, square transport
would allow both to be erased. What remains is an obstruction with at least
four changes and a deficit of at least four for every bounded weight.
-/

namespace OMA.R_mo_217529_R2

open OMA.S_mo_217529 CoxeterSystem

variable {B : Type} (M : CoxeterMatrix B)

lemma braidLabel (i j : B) (n k : ℕ) (hk : k < n) :
    (M.toCoxeterSystem.leftInvSeq (alternatingWord i j n))[k]'(by simp [hk]) =
      if Even n then M.toCoxeterSystem.wordProd (alternatingWord j i (2*k+1))
      else M.toCoxeterSystem.wordProd (alternatingWord i j (2*k+1)) := by
  let c := M.toCoxeterSystem
  have aux (a b : B) : ((c.leftInvSeq (alternatingWord a b (2*n))).take n)[k]'(by simp; omega) =
      c.wordProd (alternatingWord b a (2*k+1)) := by
    rw [List.getElem_take, c.getElem_leftInvSeq_alternatingWord a b n k (by omega)]
  by_cases hn : Even n
  · have h := aux i j
    simp only [← c.leftInvSeq_take, listTake_alternatingWord i j n n (by omega), if_pos hn] at h
    rw [if_pos hn]; exact h
  · have h := aux j i
    simp only [← c.leftInvSeq_take, listTake_alternatingWord j i n n (by omega), if_neg hn] at h
    rw [if_neg hn]; exact h

lemma braidReverse (i j : B) :
    M.toCoxeterSystem.leftInvSeq (alternatingWord i j (M i j)) =
    (M.toCoxeterSystem.leftInvSeq (alternatingWord j i (M i j))).reverse := by
  let c := M.toCoxeterSystem
  apply List.ext_getElem
  · simp
  intro k hk hk'
  simp only [length_leftInvSeq,length_alternatingWord] at hk
  rw [List.getElem_reverse, braidLabel M i j _ k hk]
  simp only [length_leftInvSeq, length_alternatingWord]
  rw [braidLabel M j i _ _ (by omega)]
  have he : 2*(M i j - 1 - k)+1 = M i j * 2 - (2*k+1) := by omega
  rw [he]
  split
  · exact c.prod_alternatingWord_eq_prod_alternatingWord_sub j i _
      (by rw [M.symmetric j i]; omega) |>.trans (by rw [M.symmetric j i])
  · exact c.prod_alternatingWord_eq_prod_alternatingWord_sub i j _ (by omega)

lemma altAction (F : M.Group → ℤ)
    (P : B → Equiv.Perm (M.Group × ℤ))
    (hP : ∀ i x z, P i (x,z) = (x * M.toCoxeterSystem.simple i,
      z + F (x * M.toCoxeterSystem.simple i * x⁻¹)))
    (i j : B) (n : ℕ) (x : M.Group) (z : ℤ) :
    (FreeGroup.lift P (alt i j n)) (x,z) =
    (x * M.toCoxeterSystem.wordProd (alternatingWord j i n),
      z + ((M.toCoxeterSystem.leftInvSeq (alternatingWord j i n)).map
        (fun t => F (x*t*x⁻¹))).sum) := by
  induction n generalizing i j with
  | zero => simp [alt, alternatingWord]
  | succ n ih =>
    rw [alt, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, ih, hP,
      alternatingWord_succ, wordProd_concat, leftInvSeq_concat]
    simp only [List.concat_eq_append, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, mul_inv_rev, mul_assoc, add_assoc]

lemma respects (F : M.Group → ℤ)
    (P : B → Equiv.Perm (M.Group × ℤ))
    (hP : ∀ i x z, P i (x,z) = (x * M.toCoxeterSystem.simple i,
      z + F (x * M.toCoxeterSystem.simple i * x⁻¹))) :
    ∀ r ∈ braidRelations M, FreeGroup.lift P r = 1 := by
  rintro r ⟨⟨i,j⟩,rfl⟩
  dsimp only
  rw [map_mul, map_inv, mul_inv_eq_one]
  ext ⟨x,z⟩ : 1
  have e := M.toCoxeterSystem.wordProd_braidWord_eq i j
  unfold braidWord at e
  rw [M.symmetric j i] at e
  rw [altAction M F P hP, altAction M F P hP, e, braidReverse M i j,
    List.map_reverse, List.sum_reverse]

lemma actionWord (F : M.Group → ℤ)
    (P : B → Equiv.Perm (M.Group × ℤ))
    (hP : ∀ i x z, P i (x,z) = (x * M.toCoxeterSystem.simple i,
      z + F (x * M.toCoxeterSystem.simple i * x⁻¹)))
    (v : List (B × Bool)) :
    (PresentedGroup.toGroup (respects M F P hP) (wordValue M v)) ((1:M.Group),(0:ℤ)) =
    ((M.toCoxeterSystem.wordProd (v.map Prod.fst))⁻¹,
      (List.zipWith (fun (b : Bool) t => if b then F t else -F t)
        (v.map Prod.snd) (M.toCoxeterSystem.rightInvSeq (v.map Prod.fst))).sum) := by
  let c := M.toCoxeterSystem
  have invP (i : B) (x : M.Group) (z : ℤ) :
      (P i)⁻¹ (x,z) = (x*c.simple i,z - F (x*c.simple i*x⁻¹)) := by
    apply (P i).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,hP]
    change (x,z) = (x*c.simple i*c.simple i,z - F (x*c.simple i*x⁻¹) +
      F (x*c.simple i*c.simple i*(x*c.simple i)⁻¹))
    simp only [simple_mul_simple_cancel_right, mul_inv_rev, inv_simple, ← mul_assoc, sub_add_cancel]
  induction v with
  | nil => simp [wordValue]
  | cons a v ih =>
    obtain ⟨i,b⟩ := a
    have hc : wordValue M ((i,b)::v) =
        (if b then PresentedGroup.of i else (PresentedGroup.of i)⁻¹) * wordValue M v := by
      simp [wordValue]
    rw [hc,map_mul,Equiv.Perm.mul_apply,ih]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, PresentedGroup.toGroup.of, invP,
        List.map_cons, rightInvSeq, List.zipWith_cons_cons, List.sum_cons, wordProd_cons,
        mul_inv_rev, inv_simple, inv_inv, sub_eq_add_neg, c, add_comm]
    · simp only [↓reduceIte, PresentedGroup.toGroup.of, hP, List.map_cons, rightInvSeq,
        List.zipWith_cons_cons, List.sum_cons, wordProd_cons, mul_inv_rev, inv_simple,
        inv_inv, add_comm]

theorem signed_invariant (v w : List (B × Bool)) (h : wordValue M v = wordValue M w)
    (F : M.Group → ℤ) :
    (List.zipWith (fun (b : Bool) t => if b then F t else -F t)
      (v.map Prod.snd) (M.toCoxeterSystem.rightInvSeq (v.map Prod.fst))).sum =
    (List.zipWith (fun (b : Bool) t => if b then F t else -F t)
      (w.map Prod.snd) (M.toCoxeterSystem.rightInvSeq (w.map Prod.fst))).sum := by
  let c := M.toCoxeterSystem
  let P : B → Equiv.Perm (M.Group × ℤ) := fun i =>
    { toFun := fun p => (p.1 * c.simple i, p.2 + F (p.1 * c.simple i * p.1⁻¹))
      invFun := fun p => (p.1 * c.simple i, p.2 - F (p.1 * c.simple i * p.1⁻¹))
      left_inv := by
        rintro ⟨x,z⟩
        simp only [simple_mul_simple_cancel_right,mul_inv_rev,inv_simple,← mul_assoc,add_sub_cancel_right]
      right_inv := by
        rintro ⟨x,z⟩
        simp only [simple_mul_simple_cancel_right,mul_inv_rev,inv_simple,← mul_assoc,sub_add_cancel] }
  have hP : ∀ i x z, P i (x,z) = (x * M.toCoxeterSystem.simple i,
      z + F (x * M.toCoxeterSystem.simple i * x⁻¹)) := by intros; rfl
  have hv := actionWord M F P hP v
  rw [h, actionWord M F P hP w] at hv
  exact congrArg Prod.snd hv.symm

lemma deficit {T : Type} (v w : List (B × Bool)) (ts : List T) (F : T → ℤ)
    (len : ts.length = v.length) (len' : v.length = w.length)
    (cap : ∀ t, -1 ≤ F t ∧ F t ≤ 1) :
    (List.zipWith (fun (b : Bool) t => if b then F t else -F t)
      (v.map Prod.snd) ts).sum + (List.zipWith (fun (b : Bool) t => if b then F t else -F t)
      (w.map Prod.snd) ts).sum +
      2 * ((List.zipWith (fun x y : B × Bool => if x.2 = y.2 then (0 : ℕ) else 1) v w).sum : ℤ) ≤ 2 * v.length := by
  induction v generalizing ts w with
  | nil => simp at len; subst ts; simp
  | cons a v ih =>
    cases ts with
    | nil => simp at len
    | cons t ts =>
      cases w with
      | nil => simp at len'
      | cons b w =>
        simp only [List.length_cons, Nat.succ.injEq] at len len'
        have ht := cap t
        have h := ih w ts len len'
        rcases a with ⟨i,u⟩
        rcases b with ⟨j,r⟩
        cases u <;> cases r <;>
          simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
            Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> omega

lemma uniform (v : List (B × Bool)) :
    (List.zipWith (fun (b : Bool) _ => if b then (1 : ℤ) else -1)
      (v.map Prod.snd) (M.toCoxeterSystem.rightInvSeq (v.map Prod.fst))).sum =
    2 * (v.map (fun x => if x.2 then (1:ℤ) else 0)).sum - v.length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rcases a with ⟨i,b⟩
    cases b <;> simp only [List.map_cons, rightInvSeq, List.zipWith_cons_cons,
      List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      Bool.false_eq_true, ↓reduceIte] <;> omega

lemma parity (v w : List (B × Bool)) (len : v.length = w.length) :
    ∃ k : ℤ, ((List.zipWith (fun x y : B × Bool => if x.2 = y.2 then (0 : ℕ) else 1) v w).sum : ℤ) =
      2*k + (v.map (fun x => if x.2 then (1:ℤ) else 0)).sum - (w.map (fun x => if x.2 then (1:ℤ) else 0)).sum := by
  induction v generalizing w with
  | nil => have := List.eq_nil_of_length_eq_zero (by simpa using len.symm : w.length = 0); subst w; exact ⟨0, by simp⟩
  | cons a v ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      obtain ⟨k,hk⟩ := ih w len
      rcases a with ⟨i,u⟩
      rcases b with ⟨j,r⟩
      refine ⟨if !u && r then k+1 else k, ?_⟩
      cases u <;> cases r <;> simp only [List.map_cons, List.zipWith_cons_cons,
        List.sum_cons, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false,
        Bool.not_true, Bool.false_and, Bool.true_and, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> omega

lemma first_diff (v w : List (B × Bool)) (h : v.map Prod.fst = w.map Prod.fst)
    (ne : v ≠ w) :
    ∃ (p : List (B × Bool)) (i : B) (b : Bool) (x y : List (B × Bool)),
      v = p ++ (i,b) :: x ∧ w = p ++ (i,!b) :: y ∧
      x.map Prod.fst = y.map Prod.fst ∧
      (List.zipWith (fun x y : B × Bool => if x.2 = y.2 then (0 : ℕ) else 1) v w).sum =
        1 + (List.zipWith (fun x y : B × Bool => if x.2 = y.2 then (0 : ℕ) else 1) x y).sum := by
  induction v generalizing w with
  | nil => exact False.elim (ne (by simpa using h))
  | cons a v ih =>
    cases w with
    | nil => simp at h
    | cons c w =>
      rcases a with ⟨i,b⟩
      rcases c with ⟨j,d⟩
      simp only [List.map_cons,List.cons.injEq] at h
      rcases h with ⟨rfl,h⟩
      by_cases e : b = d
      · subst d
        obtain ⟨p,j,d,x,y,hx,hy,hi,hd⟩ := ih w h (fun he => ne (by rw [he]))
        exact ⟨(i,b)::p,j,d,x,y, by rw [hx];rfl, by rw [hy];rfl, hi, by simpa using hd⟩
      · refine ⟨[],i,b,v,w,rfl,?_,h,?_⟩
        · cases b <;> cases d <;> simp_all
        · simp [e]

lemma erase_pair {G : Type} [Group G] (a b X : G)
    (root : a^2 * X = X * b^2 → a * X = X * b)
    (e : a * X * b⁻¹ = a⁻¹ * X * b) :
    a * X * b⁻¹ = X := by
  have sq : a^2 * X = X * b^2 := by
    calc
      _ = a * (a * X * b⁻¹) * b := by rw [sq]; group
      _ = X * b^2 := by rw [e,sq]; group
  rw [root sq, mul_inv_cancel_right]

lemma value_append (v w : List (B × Bool)) :
    wordValue M (v ++ w) = wordValue M v * wordValue M w := by
  simp [wordValue]

lemma value_cons (i : B) (b : Bool) (x : List (B × Bool)) :
    wordValue M ((i,b)::x) =
      (if b then PresentedGroup.of i else (PresentedGroup.of i)⁻¹) * wordValue M x := by
  simp [wordValue]

/-- Transporting a square transports its standard generator. -/
def H1 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (i j : B) (X : ArtinGroup M),
    (PresentedGroup.of i)^2 * X = X * (PresentedGroup.of j)^2 →
    PresentedGroup.of i * X = X * PresentedGroup.of j

lemma two_changes [Finite B] (root : H1)
    (i j : B) (b : Bool) (p q r : List (B × Bool))
    (h : wordValue M (p ++ (i,b) :: (q ++ (j,!b) :: r)) =
      wordValue M (p ++ (i,!b) :: (q ++ (j,b) :: r))) :
    ¬ IsReducedWord M (p ++ (i,b) :: (q ++ (j,!b) :: r)) := by
  intro hv
  have hh : wordValue M (p ++ q ++ r) =
      wordValue M (p ++ (i,b) :: (q ++ (j,!b) :: r)) := by
    simp only [value_append, value_cons, ← mul_assoc, mul_right_cancel_iff] at h ⊢
    simp only [mul_assoc, mul_left_cancel_iff] at h ⊢
    rw [← mul_assoc, ← mul_assoc _ (wordValue M q)] at h
    rw [← mul_assoc]
    cases b
    · simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte] at h ⊢
      exact ((erase_pair _ _ _ (root B M i j _) h.symm).symm.trans h.symm)
    · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at h ⊢
      exact (erase_pair _ _ _ (root B M i j _) h).symm
  have := hv _ hh
  simp only [List.length_append, List.length_cons] at this
  omega

lemma four_changes [Finite B] (root : H1)
    (v w : List (B × Bool)) (h : wordValue M v = wordValue M w)
    (hidx : v.map Prod.fst = w.map Prod.fst) (hv : IsReducedWord M v) (ne : v ≠ w)
    (eq : (v.map (fun x => if x.2 then (1:ℤ) else 0)).sum = (w.map (fun x => if x.2 then (1:ℤ) else 0)).sum) :
    4 ≤ (List.zipWith (fun x y : B × Bool => if x.2 = y.2 then (0 : ℕ) else 1) v w).sum := by
  have len : v.length = w.length := by simpa using congrArg List.length hidx
  obtain ⟨k,hk⟩ := parity v w len
  by_contra small
  obtain ⟨p,i,b,x,y,rfl,rfl,idx,d⟩ := first_diff v w hidx ne
  have nx : x ≠ y := by
    intro he
    subst y
    cases b <;> simp at eq
  obtain ⟨q,j,c,r,s,rfl,rfl,ri,dd⟩ := first_diff x y idx nx
  have rs : r = s := by
    by_contra nne
    obtain ⟨_,_,_,_,_,_,_,_,e⟩ := first_diff r s ri nne
    omega
  subst s
  have cb : c = !b := by
    cases b <;> cases c <;> simp at eq ⊢ <;> omega
  subst c
  rw [Bool.not_not] at h
  exact two_changes M root i j b p q r h hv

lemma split_shortest (v : List (B × Bool)) (hv : IsReducedWord M v) (k : ℕ) :
    IsReducedWord M (v.take k) ∧ IsReducedWord M (v.drop k) := by
  constructor
  · intro u e
    have := hv (u ++ v.drop k) (by rw [value_append,e,← value_append,List.take_append_drop])
    simp only [List.length_take,List.length_append,List.length_drop] at this ⊢
    omega
  · intro u e
    have := hv (v.take k ++ u) (by rw [value_append,e,← value_append,List.take_append_drop])
    simp only [List.length_take,List.length_append,List.length_drop] at this ⊢
    omega

/-- Rule out an internally disjoint geodesic bigon on the same unsigned
path with at least two changes in each direction and the crossing deficit. -/
def H2 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (v w : List (B × Bool)),
    IsReducedWord M v → IsReducedWord M w → v.map Prod.fst = w.map Prod.fst →
    (∀ k : ℕ, 0 < k → k < v.length → wordValue M (v.take k) ≠ wordValue M (w.take k)) →
    ∀ d : ℕ, (List.zipWith (fun x y : B × Bool => if x.2 = y.2 then (0 : ℕ) else 1) v w).sum = 2*d → 2 ≤ d →
    (∀ F : M.Group → ℤ,
      let ts := M.toCoxeterSystem.rightInvSeq (v.map Prod.fst)
      (List.zipWith (fun (b : Bool) t => if b then F t else -F t)
        (v.map Prod.snd) ts).sum =
      (List.zipWith (fun (b : Bool) t => if b then F t else -F t)
        (w.map Prod.snd) ts).sum ∧
      ((∀ t, -1 ≤ F t ∧ F t ≤ 1) → (List.zipWith (fun (b : Bool) t => if b then F t else -F t)
      (v.map Prod.snd) ts).sum + 2*d ≤ (v.length : ℤ))) →
    wordValue M v ≠ wordValue M w

theorem main : H1 → H2 → type_of% @OMA.S_mo_217529.main := by
  intro root big B _ M v w
  induction hn : v.length using Nat.strong_induction_on generalizing v w with
  | h n ih =>
    intro hv hw h idx
    have len : v.length = w.length := by simpa using congrArg List.length idx
    by_cases rejoin : ∃ k : ℕ, 0 < k ∧ k < v.length ∧ wordValue M (v.take k) = wordValue M (w.take k)
    · obtain ⟨k,hk,hkn,hpre⟩ := rejoin
      have suf : wordValue M (v.drop k) = wordValue M (w.drop k) := by
        apply mul_left_cancel (a := wordValue M (v.take k))
        rw [← value_append,List.take_append_drop,h,hpre,← value_append,List.take_append_drop]
      obtain ⟨ha,hb⟩ := split_shortest M v hv k
      obtain ⟨hc,hd⟩ := split_shortest M w hw k
      have left := ih _ (show (v.take k).length < n by rw [List.length_take];omega)
        (v.take k) (w.take k) rfl ha hc hpre (by rw [List.map_take,List.map_take,idx])
      have right := ih _ (show (v.drop k).length < n by rw [List.length_drop];omega)
        (v.drop k) (w.drop k) rfl hb hd suf (by rw [List.map_drop,List.map_drop,idx])
      exact (List.take_append_drop k v).symm.trans
        ((congrArg₂ List.append left right).trans (List.take_append_drop k w))
    push Not at rejoin
    by_contra ne
    have e := signed_invariant M v w h (fun _ => 1)
    rw [uniform,uniform] at e
    have pos : (v.map (fun x => if x.2 then (1:ℤ) else 0)).sum = (w.map (fun x => if x.2 then (1:ℤ) else 0)).sum := by omega
    have low := four_changes M root v w h idx hv ne pos
    obtain ⟨k,hk⟩ := parity v w len
    refine big B M v w hv hw idx rejoin k.toNat (by omega) (by omega) ?_ h
    intro F
    have he := signed_invariant M v w h F
    rw [← idx] at he
    refine ⟨he,?_⟩
    intro cap
    have bound := deficit v w (M.toCoxeterSystem.rightInvSeq (v.map Prod.fst)) F
      (by simp) len cap
    omega

end OMA.R_mo_217529_R2
