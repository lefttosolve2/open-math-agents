import OMAStatements.S_mo_217529

/-!
# Removing right-angled vertices from the sign question

A shortest counterexample has no common internal vertex and every
letter must have a finite noncommuting braid partner *in its support*.

It is unsafe simply to erase a letter a. We use copies of the remaining
alphabet, one for each interval between occurrences of a. To read the
copy number invariantly on geodesics, record a free word on conjugates
of a along the actual signed suffix. A cancellation in this record
would shorten the original word. Its reduced length therefore gives the
desired copy index, and equality survives this change of alphabet.

H1 is the remaining case. H2 is a single-word length lemma for copies
amalgamated over the link. H3 is standard parabolic injectivity in
universal-property form. The last two inputs do not ask about signs of
competing geodesics.
-/

open OMA.S_mo_217529

namespace OMA.R_mo_217529_R1

/-- Only geodesic bigons with no common interior vertex, every index
used having a braid partner of finite label at least three also used. -/
def H1 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (v w : List (B × Bool)),
    IsReducedWord M v → IsReducedWord M w →
    wordValue M v = wordValue M w → v.map Prod.fst = w.map Prod.fst →
    (∀ i ∈ v.map Prod.fst, ∃ j ∈ v.map Prod.fst, 3 ≤ M i j) →
    (∀ k, 0 < k → k < v.length → wordValue M (v.take k) ≠ wordValue M (w.take k)) →
    v = w

/-- A length question about ONE geodesic. Relabel each non-a letter
using the number of a's to its right. Use copies of the subdiagram with
a removed, sharing the neighbors commuting with a. Different copies
have no relations off this link. Only finitely many copies are needed,
so one can reuse the first after the largest relevant index. -/
def H2 : Prop :=
  ∀ (B : Type) [Finite B] [DecidableEq B] (M : CoxeterMatrix B)
    (v : List (B × Bool)) (a : B),
    IsReducedWord M v → a ∈ v.map Prod.fst →
    (∀ j ∈ v.map Prod.fst, j ≠ a → M a j = 0 ∨ M a j = 2) →
    ∃ (C : Type) (_ : Finite C) (N : CoxeterMatrix C) (f : ℕ → B → C),
      (∀ k i, i ∈ v.map Prod.fst → M a i = 2 → f k i = f 0 i) ∧
      (∀ k i j, i ∈ v.map Prod.fst → j ∈ v.map Prod.fst → i ≠ a → j ≠ a →
        N (f k i) (f k j) = M i j) ∧
      ∀ cut : List (B × Bool) → List (C × Bool), cut [] = [] →
        (∀ i s w, cut ((i,s)::w) = if i = a then cut w
          else (f ((w.map Prod.fst).count a) i,s) :: cut w) →
        IsReducedWord N (cut v)

/-- Relations on the support suffice to test any homomorphic image.
Follows from standard parabolic embedding by factoring through the
presentation on the support. -/
def H3 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (S : Set B)
    (v w : List (B × Bool)),
    (∀ i ∈ v.map Prod.fst, i ∈ S) → (∀ i ∈ w.map Prod.fst, i ∈ S) →
    wordValue M v = wordValue M w →
    ∀ (G : Type) [Group G] (f : B → G),
      (∀ i ∈ S, ∀ j ∈ S, FreeGroup.lift f (alt i j (M i j)) =
        FreeGroup.lift f (alt j i (M i j))) →
      (v.map fun p => if p.2 then f p.1 else (f p.1)⁻¹).prod =
        (w.map fun p => if p.2 then f p.1 else (f p.1)⁻¹).prod

variable {B C : Type} (M : CoxeterMatrix B) (N : CoxeterMatrix C) (a : B)

lemma braid (i j : B) :
    PresentedGroup.mk (braidRelations M) (alt i j (M i j)) =
      PresentedGroup.mk (braidRelations M) (alt j i (M i j)) := by
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  exact PresentedGroup.one_of_mem (Set.mem_range.mpr ⟨(i,j),rfl⟩)

lemma commute (i j : B) (h : M i j = 2) :
    (PresentedGroup.of i : ArtinGroup M) * PresentedGroup.of j =
      PresentedGroup.of j * PresentedGroup.of i := by
  have e := braid M i j
  rw [h] at e
  simp only [alt, mul_one, map_mul] at e
  exact e

lemma val_cons (i : B) (s : Bool) (w : List (B × Bool)) :
    wordValue M ((i,s) :: w) = (if s then (PresentedGroup.of i : ArtinGroup M)
      else (PresentedGroup.of i)⁻¹) * wordValue M w := by
  simp [wordValue]

lemma tail_short (i : B) (s : Bool) (w : List (B × Bool))
    (h : IsReducedWord M ((i,s) :: w)) : IsReducedWord M w := by
  intro v hv
  have k := h ((i,s) :: v) (by rw [val_cons, val_cons, hv])
  simpa using k

variable [DecidableEq B]

section Record

variable (T : List (B × Bool) → List (ArtinGroup M × Bool))
    (nilT : T [] = [])
    (consT : ∀ i s w, T ((i,s)::w) = if i = a then
      ((wordValue M w)⁻¹ * PresentedGroup.of a * wordValue M w,s) :: T w else T w)
include nilT consT

lemma lenT (w : List (B × Bool)) : (T w).length = (w.map Prod.fst).count a := by
  induction w with
  | nil => simp [nilT]
  | cons p w ih =>
    obtain ⟨i,s⟩ := p
    by_cases e : i = a <;> simp [consT, e, ih]

lemma signsT (w : List (B × Bool)) :
    (T w).map Prod.snd = (w.filter fun p => p.1 == a).map Prod.snd := by
  induction w with
  | nil => simp [nilT]
  | cons p w ih =>
    obtain ⟨i,s⟩ := p
    by_cases e : i = a <;> simp [consT, e, ih]

/-- Move any marked letter to the very end, replacing it by its actual label. -/
lemma remove (w : List (B × Bool)) (x : ArtinGroup M) (s : Bool) (e : (x,s) ∈ T w) :
    ∃ v : List (B × Bool), v.length + 1 = w.length ∧
      wordValue M w = wordValue M v * (if s then x else x⁻¹) := by
  induction w with
  | nil => simp [nilT] at e
  | cons p w ih =>
    obtain ⟨i,t⟩ := p
    have rest (f : (x,s) ∈ T w) :
        ∃ v : List (B × Bool), v.length + 1 = ((i,t) :: w).length ∧
          wordValue M ((i,t) :: w) = wordValue M v * (if s then x else x⁻¹) := by
      obtain ⟨v,lh,vh⟩ := ih f
      refine ⟨(i,t) :: v, by simp [lh], ?_⟩
      rw [val_cons, val_cons, vh, mul_assoc]
    rw [consT] at e
    split at e
    · rename_i eq
      subst i
      rcases List.mem_cons.mp e with h|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        refine ⟨w,rfl,?_⟩
        rw [val_cons]
        cases s <;> simp [mul_assoc]
      · exact rest h
    · exact rest e

/-- A geodesic never uses both signs of one transported generator.
This assertion needs no hypothesis on the Coxeter matrix. -/
lemma agree (s : Bool) (w : List (B × Bool)) (h : IsReducedWord M ((a,s)::w))
    (t : Bool) (ht : (((wordValue M w)⁻¹ * PresentedGroup.of a * wordValue M w), t) ∈ T w) : s = t := by
  by_contra ne
  obtain ⟨v, lh, he⟩ := remove M a T nilT consT w _ t ht
  have hv : wordValue M v = wordValue M ((a,s)::w) := by
    rw [val_cons]
    have z : (if s then (PresentedGroup.of a : ArtinGroup M) else (PresentedGroup.of a)⁻¹) *
        wordValue M w =
        wordValue M w * (if s then ((wordValue M w)⁻¹ * PresentedGroup.of a * wordValue M w)
                         else (((wordValue M w)⁻¹ * PresentedGroup.of a * wordValue M w))⁻¹) := by
      cases s <;> simp [mul_assoc]
    rw [z]
    generalize ((wordValue M w)⁻¹ * PresentedGroup.of a * wordValue M w) = x at he ⊢
    cases s <;> cases t <;> first | contradiction | simp [he]
  have k := h v hv
  simp only [List.length_cons] at k
  omega

lemma reduced (w : List (B × Bool)) (h : IsReducedWord M w) :
    FreeGroup.IsReduced (T w) := by
  induction w with
  | nil => rw [nilT]; exact FreeGroup.IsReduced.nil
  | cons p w ih =>
    obtain ⟨i,s⟩ := p
    have g := ih (tail_short M i s w h)
    rw [consT]
    split
    · rename_i e
      subst i
      cases ht : T w with
      | nil => exact FreeGroup.IsReduced.singleton
      | cons q l =>
        obtain ⟨x,t⟩ := q
        refine FreeGroup.isReduced_cons_cons.mpr ⟨?_, ht ▸ g⟩
        intro key
        apply agree M a T nilT consT s w h t
        change ((wordValue M w)⁻¹ * PresentedGroup.of a * wordValue M w) = x at key
        simp [ht, key]
    · exact g

end Record

/-- The state consists of the suffix value, its free record, and the value
read on the split alphabet. Everything acts by permutations, even on
states which cannot arise from geodesics. -/
lemma actions (f : ℕ → B → C) (L : FreeGroup (ArtinGroup M) → ℕ) :
    ∃ A : B → Equiv.Perm (ArtinGroup M × FreeGroup (ArtinGroup M) × ArtinGroup N),
      (∀ i x t y, A i (x,t,y) = (PresentedGroup.of i * x,
        (if i = a then FreeGroup.of (x⁻¹ * PresentedGroup.of a * x) else 1) * t,
        (if i = a then 1 else PresentedGroup.of (f (L t) i)) * y)) ∧
      (∀ i x t y, (A i)⁻¹ (x,t,y) = ((PresentedGroup.of i)⁻¹ * x,
        (if i = a then (FreeGroup.of (x⁻¹ * PresentedGroup.of a * x))⁻¹ else 1) * t,
        (if i = a then 1 else (PresentedGroup.of (f (L t) i))⁻¹) * y)) := by
  refine ⟨fun i => {
    toFun := fun p => (PresentedGroup.of i * p.1,
      (if i = a then FreeGroup.of (p.1⁻¹ * PresentedGroup.of a * p.1) else 1) * p.2.1,
      (if i = a then 1 else PresentedGroup.of (f (L p.2.1) i)) * p.2.2)
    invFun := fun p => ((PresentedGroup.of i)⁻¹ * p.1,
      (if i = a then (FreeGroup.of (p.1⁻¹ * PresentedGroup.of a * p.1))⁻¹ else 1) * p.2.1,
      (if i = a then 1 else (PresentedGroup.of (f (L p.2.1) i))⁻¹) * p.2.2)
    left_inv := ?_
    right_inv := ?_ }, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  all_goals
    rintro ⟨x,t,y⟩
    by_cases e : i = a
    · subst i
      simp [mul_assoc]
    · simp [e]

section Lift

variable (f : ℕ → B → C) (L : FreeGroup (ArtinGroup M) → ℕ)
    (A : B → Equiv.Perm (ArtinGroup M × FreeGroup (ArtinGroup M) × ArtinGroup N))
    (pos : ∀ i x t y, A i (x,t,y) = (PresentedGroup.of i * x,
      (if i = a then FreeGroup.of (x⁻¹ * PresentedGroup.of a * x) else 1) * t,
      (if i = a then 1 else PresentedGroup.of (f (L t) i)) * y))
include pos

lemma other_alt (i j : B) (hi : i ≠ a) (hj : j ≠ a) (n : ℕ)
    (x : ArtinGroup M) (t : FreeGroup (ArtinGroup M)) (y : ArtinGroup N) :
    FreeGroup.lift A (alt i j n) (x,t,y) =
      (PresentedGroup.mk (braidRelations M) (alt i j n) * x, t,
        PresentedGroup.mk (braidRelations N) (alt (f (L t) i) (f (L t) j) n) * y) := by
  induction n generalizing i j with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt, map_mul, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, ih j i hj hi]
    simp [pos, hi, alt, mul_assoc, PresentedGroup.of]

lemma link_move (i : B) (hi : i ≠ a) (hm : M a i = 2)
    (link : ∀ k, f k i = f 0 i) : A a * A i = A i * A a := by
  have h := commute M a i hm
  apply Equiv.ext
  rintro ⟨x,t,y⟩
  have e : (PresentedGroup.of i * x)⁻¹ * PresentedGroup.of a * (PresentedGroup.of i * x) =
      x⁻¹ * PresentedGroup.of a * x := by
    rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (PresentedGroup.of a), h]
    group
  simp only [Equiv.Perm.mul_apply, pos, hi, if_false, if_true, one_mul, e]
  simp only [← mul_assoc, h, link]

lemma respects (S : Set B)
    (right : ∀ j ∈ S, j ≠ a → M a j = 0 ∨ M a j = 2)
    (link : ∀ k i, i ∈ S → M a i = 2 → f k i = f 0 i)
    (copy : ∀ k i j, i ∈ S → j ∈ S → i ≠ a → j ≠ a → N (f k i) (f k j) = M i j) :
    ∀ i ∈ S, ∀ j ∈ S, FreeGroup.lift A (alt i j (M i j)) =
      FreeGroup.lift A (alt j i (M i j)) := by
  intro i si j sj
  by_cases eq : i = j
  · subst j; rfl
  by_cases hi : i = a
  · subst i
    rcases right j sj (Ne.symm eq) with m|m
    · simp [m, alt]
    · simpa [m, alt] using link_move M N a f L A pos j (Ne.symm eq) m (fun k => link k _ sj m)
  by_cases hj : j = a
  · subst j
    rw [M.symmetric i a]
    rcases right i si eq with m|m
    · simp [m, alt]
    · simpa [m, alt] using (link_move M N a f L A pos i eq m (fun k => link k _ si m)).symm
  apply Equiv.ext
  rintro ⟨x,t,y⟩
  rw [other_alt M N a f L A pos i j hi hj, other_alt M N a f L A pos j i hj hi, braid M i j]
  have e := braid N (f (L t) i) (f (L t) j)
  rw [copy _ _ _ si sj hi hj] at e
  rw [e]

lemma read_geodesic
    (neg : ∀ i x t y, (A i)⁻¹ (x,t,y) = ((PresentedGroup.of i)⁻¹ * x,
        (if i = a then (FreeGroup.of (x⁻¹ * PresentedGroup.of a * x))⁻¹ else 1) * t,
        (if i = a then 1 else (PresentedGroup.of (f (L t) i))⁻¹) * y))
    (T : List (B × Bool) → List (ArtinGroup M × Bool))
    (nilT : T [] = [])
    (consT : ∀ i s w, T ((i,s)::w) = if i = a then
      ((wordValue M w)⁻¹ * PresentedGroup.of a * wordValue M w,s) :: T w else T w)
    (cut : List (B × Bool) → List (C × Bool)) (nilC : cut [] = [])
    (consC : ∀ i s w, cut ((i,s)::w) = if i = a then cut w
      else (f ((w.map Prod.fst).count a) i,s) :: cut w)
    (len : ∀ w, IsReducedWord M w → L (FreeGroup.mk (T w)) = (w.map Prod.fst).count a)
    (w : List (B × Bool)) (hw : IsReducedWord M w) :
    (w.map (fun p => if p.2 then A p.1 else (A p.1)⁻¹)).prod (1,1,1) =
      (wordValue M w, FreeGroup.mk (T w), wordValue N (cut w)) := by
  have eq (x : ArtinGroup M) (v : List (ArtinGroup M × Bool)) :
      (FreeGroup.of x)⁻¹ * FreeGroup.mk v = FreeGroup.mk ((x,false) :: v) := by
    rw [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk]
    rfl
  have ep (x : ArtinGroup M) (v : List (ArtinGroup M × Bool)) :
      FreeGroup.of x * FreeGroup.mk v = FreeGroup.mk ((x,true) :: v) := by
    rw [FreeGroup.of, FreeGroup.mul_mk]
    rfl
  induction w with
  | nil => simp [wordValue, nilT, nilC, FreeGroup.one_eq_mk]
  | cons p w ih =>
    obtain ⟨i,s⟩ := p
    have h := tail_short M i s w hw
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih h, val_cons, consT, consC]
    by_cases e : i = a
    · subst i
      cases s <;> simp only [Bool.false_eq_true, if_false, if_true, pos, neg, one_mul, eq, ep]
    · cases s <;> simp [pos, neg, e, val_cons, len w h]

end Lift

/-- Transfer equality and recover the erased signs in their original order. -/
lemma transfer (par : H3) [Finite B] (v w : List (B × Bool))
    (hv : IsReducedWord M v) (hw : IsReducedWord M w)
    (he : wordValue M v = wordValue M w) (idx : v.map Prod.fst = w.map Prod.fst)
    (right : ∀ j ∈ v.map Prod.fst, j ≠ a → M a j = 0 ∨ M a j = 2)
    (f : ℕ → B → C) (link : ∀ k i, i ∈ v.map Prod.fst → M a i = 2 → f k i = f 0 i)
    (copy : ∀ k i j, i ∈ v.map Prod.fst → j ∈ v.map Prod.fst → i ≠ a → j ≠ a →
      N (f k i) (f k j) = M i j)
    (cut : List (B × Bool) → List (C × Bool)) (nilC : cut [] = [])
    (consC : ∀ i s w, cut ((i,s)::w) = if i = a then cut w
      else (f ((w.map Prod.fst).count a) i,s) :: cut w) :
    wordValue N (cut v) = wordValue N (cut w) ∧
    (v.filter fun p => p.1 == a).map Prod.snd = (w.filter fun p => p.1 == a).map Prod.snd := by
  classical
  let T : List (B × Bool) → List (ArtinGroup M × Bool) :=
    List.rec (motive := fun _ => List (ArtinGroup M × Bool)) [] fun p u t =>
      if p.1 = a then ((wordValue M u)⁻¹ * PresentedGroup.of a * wordValue M u, p.2) :: t else t
  have nt : T [] = [] := rfl
  have ct (i s u) : T ((i,s)::u) = if i = a then
      ((wordValue M u)⁻¹ * PresentedGroup.of a * wordValue M u,s) :: T u else T u := rfl
  let L := fun t : FreeGroup (ArtinGroup M) => t.toWord.length
  have key (u : List (B × Bool)) (hu : IsReducedWord M u) :
      (FreeGroup.mk (T u)).toWord = T u := by
    rw [FreeGroup.toWord_mk, (reduced M a T nt ct u hu).reduce_eq]
  have len (u : List (B × Bool)) (hu : IsReducedWord M u) :
      L (FreeGroup.mk (T u)) = (u.map Prod.fst).count a := by
    unfold L
    rw [key u hu, lenT M a T nt ct]
  obtain ⟨A, pos, neg⟩ := actions M N a f L
  let S := {i | i ∈ v.map Prod.fst}
  have supp : ∀ i ∈ w.map Prod.fst, i ∈ S := by rw [← idx]; exact fun _ h => h
  have e := par B M S v w (fun _ h => h) supp he _ A
    (respects M N a f L A pos S right link copy)
  have paired := congrArg (fun P => P (1,1,1)) e
  have read := read_geodesic M N a f L A pos neg T nt ct cut nilC consC len
  rw [read v hv, read w hw] at paired
  obtain ⟨tr, out⟩ := Prod.mk.inj (Prod.mk.inj paired).2
  have te := congrArg FreeGroup.toWord tr
  rw [key v hv, key w hw] at te
  exact ⟨out, by rw [← signsT M a T nt ct, ← signsT M a T nt ct, te]⟩

section Cut

variable (f : ℕ → B → C) (cut : List (B × Bool) → List (C × Bool))
    (nilC : cut [] = []) (consC : ∀ i s w, cut ((i,s)::w) = if i = a then cut w
      else (f ((w.map Prod.fst).count a) i,s) :: cut w)
include nilC consC

lemma cut_length (w : List (B × Bool)) :
    (cut w).length + (w.map Prod.fst).count a = w.length := by
  induction w with
  | nil => simp [nilC]
  | cons p w ih =>
    obtain ⟨i,s⟩ := p
    by_cases e : i = a <;> simp [consC, e] <;> omega

omit nilC

lemma cut_indices (v w : List (B × Bool)) (idx : v.map Prod.fst = w.map Prod.fst) :
    (cut v).map Prod.fst = (cut w).map Prod.fst := by
  induction v generalizing w with
  | nil =>
    have e : w = [] := by simpa using idx.symm
    rw [e]
  | cons p v ih =>
    obtain ⟨i,s⟩ := p
    obtain _|⟨⟨j,t⟩,u⟩ := w
    · simp at idx
    obtain ⟨rfl,eq⟩ := List.cons.inj idx
    by_cases e : i = a <;> simp [consC, e, eq, ih u eq]

lemma recover (v w : List (B × Bool)) (idx : v.map Prod.fst = w.map Prod.fst)
    (out : cut v = cut w)
    (sgn : (v.filter fun p => p.1 == a).map Prod.snd =
      (w.filter fun p => p.1 == a).map Prod.snd) : v = w := by
  induction v generalizing w with
  | nil => simpa using idx.symm
  | cons p v ih =>
    obtain ⟨i,s⟩ := p
    obtain _|⟨⟨j,t⟩,u⟩ := w
    · simp at idx
    obtain ⟨rfl,eq⟩ := List.cons.inj idx
    by_cases e : i = a
    · simp [consC, e] at sgn out
      rw [sgn.1, ih u eq out sgn.2]
    · simp [consC, e, eq] at sgn out
      rw [out.1, ih u eq out.2 sgn]

end Cut

omit [DecidableEq B] in
lemma append_val (v w : List (B × Bool)) :
    wordValue M (v ++ w) = wordValue M v * wordValue M w := by simp [wordValue]

omit [DecidableEq B] in
lemma split_short (v : List (B × Bool)) (hv : IsReducedWord M v) (k : ℕ) :
    IsReducedWord M (v.take k) ∧ IsReducedWord M (v.drop k) := by
  have h : IsReducedWord M (v.take k ++ v.drop k) := by simpa
  constructor
  · intro z hz
    have b := h (z ++ v.drop k) (by rw [append_val, append_val, hz])
    simp only [List.length_append] at b
    omega
  · intro z hz
    have b := h (v.take k ++ z) (by rw [append_val, append_val, hz])
    simp only [List.length_append] at b
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_217529.main := by
  intro core layers par
  classical
  suffices goal : ∀ n : ℕ, ∀ (X : Type) [Finite X] (P : CoxeterMatrix X)
      (v w : List (X × Bool)), v.length ≤ n →
      IsReducedWord P v → IsReducedWord P w → wordValue P v = wordValue P w →
      v.map Prod.fst = w.map Prod.fst → v = w from
    fun X _ P v w => goal v.length X P v w le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X inst P v w hn hv hw he idx
    by_cases meet : ∃ k, 0 < k ∧ k < v.length ∧
        wordValue P (v.take k) = wordValue P (w.take k)
    · obtain ⟨k, kp, kl, ht⟩ := meet
      have hd : wordValue P (v.drop k) = wordValue P (w.drop k) := by
        apply mul_left_cancel (a := wordValue P (v.take k))
        rw [← append_val, List.take_append_drop, ht, ← append_val, List.take_append_drop, he]
      obtain ⟨tv,dv⟩ := split_short P v hv k
      obtain ⟨tw,dw⟩ := split_short P w hw k
      have x := ih k (lt_of_lt_of_le kl hn) X P _ _ (List.length_take_le k v) tv tw ht
        (by rw [List.map_take, List.map_take, idx])
      have y := ih (v.drop k).length (by rw [List.length_drop]; omega) X P _ _ le_rfl
        dv dw hd (by rw [List.map_drop, List.map_drop, idx])
      exact (List.take_append_drop k v).symm.trans
        ((congrArg₂ List.append x y).trans (List.take_append_drop k w))
    by_cases full : ∀ i ∈ v.map Prod.fst, ∃ j ∈ v.map Prod.fst, 3 ≤ P i j
    · exact core X P v w hv hw he idx full (fun k kp kl eq => meet ⟨k,kp,kl,eq⟩)
    push Not at full
    obtain ⟨b, mem, no⟩ := full
    have right (j) (hj : j ∈ v.map Prod.fst) (ne : j ≠ b) : P b j = 0 ∨ P b j = 2 := by
      have := P.off_diagonal b j ne.symm
      have := no j hj
      omega
    obtain ⟨Y, fy, Q, f, link, copy, good⟩ := layers X P v b hv mem right
    let cut : List (X × Bool) → List (Y × Bool) :=
      List.rec (motive := fun _ => List (Y × Bool)) [] fun p u z =>
        if p.1 = b then z else (f ((u.map Prod.fst).count b) p.1, p.2) :: z
    have nc : cut [] = [] := rfl
    have cc (i s u) : cut ((i,s)::u) = if i = b then cut u
        else (f ((u.map Prod.fst).count b) i,s) :: cut u := rfl
    have cv := good cut nc cc
    obtain ⟨out, sgn⟩ := transfer P Q b par v w hv hw he idx right f link copy cut nc cc
    have ci := cut_indices b f cut cc v w idx
    have cw : IsReducedWord Q (cut w) := by
      have l := congrArg List.length ci
      simp only [List.length_map] at l
      exact fun u hu => l ▸ cv u (hu.trans out.symm)
    have shorter : (cut v).length < n := by
      have := cut_length b f cut nc cc v
      have := List.count_pos_iff.mpr mem
      omega
    exact recover b f cut cc v w idx
      (ih _ shorter Y Q _ _ le_rfl cv cw out ci) sgn

end OMA.R_mo_217529_R1
