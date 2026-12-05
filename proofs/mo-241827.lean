import OMAStatements.S_mo_241827
import Mathlib

open OMA.S_mo_241827
open Ty

namespace FunctionalHierarchy

private abbrev o := Ty.base
private abbrev endo := arr o o
private abbrev selector := arr o (arr o o)
private abbrev testTy := arr o (arr o selector)

private abbrev Env : List Ty → Type
  | [] => Unit
  | t :: ts => Den ℕ t × Env ts

private def good (M : Submodel ℕ) : (ts : List Ty) → Env ts → Prop
  | [], _ => True
  | t :: ts, e => e.1 ∈ M.carrier t ∧ good M ts e.2

-- Membership of the curried ambient function at the iterated arrow type.
private def represented (M : Submodel ℕ) :
    (ts : List Ty) → (t : Ty) → (Env ts → Den ℕ t) → Prop
  | [], t, f => f () ∈ M.carrier t
  | a :: ts, t, f => represented M ts (arr a t) (fun e x => f (x,e))

private lemma constRep (M : Submodel ℕ) (ts : List Ty) (t : Ty) (y : Den ℕ t)
    (hy : y ∈ M.carrier t) : represented M ts t (fun _ => y) := by
  induction ts generalizing t with
  | nil => exact hy
  | cons a ts ih =>
    exact ih (arr a t) (fun _ => y) (M.app (M.k t a) hy)

private lemma appRep (M : Submodel ℕ) (ts : List Ty) {a b : Ty}
    {f : Env ts → Den ℕ (arr a b)} {g : Env ts → Den ℕ a}
    (hf : represented M ts (arr a b) f) (hg : represented M ts a g) :
    represented M ts b (fun e => f e (g e)) := by
  induction ts generalizing a b with
  | nil => exact M.app hf hg
  | cons u ts ih =>
    exact ih (a := arr u a) (b := arr u b)
      (ih (a := arr u (arr a b)) (b := arr (arr u a) (arr u b))
        (constRep M ts _ _ (M.s u a b)) hf) hg

private lemma headRep (M : Submodel ℕ) (a : Ty) (ts : List Ty) :
    represented M (a::ts) a (fun e => e.1) := by
  change represented M ts (arr a a) (fun _ x => x)
  apply constRep M ts (arr a a) (fun x => x)
  exact M.app (M.app (M.s a (arr a a) a) (M.k a (arr a a))) (M.k a a)

private lemma tailRep (M : Submodel ℕ) (a b : Ty) (ts : List Ty)
    (f : Env ts → Den ℕ b) (h : represented M ts b f) :
    represented M (a::ts) b (fun e => f e.2) :=
  appRep M ts (a := b) (b := arr a b) (constRep M ts _ _ (M.k b a)) h

private lemma repMem (M : Submodel ℕ) (ts : List Ty) (a : Ty)
    (f : Env ts → Den ℕ a) (h : represented M ts a f) (e : Env ts)
    (he : good M ts e) : f e ∈ M.carrier a := by
  induction ts generalizing a with
  | nil => cases e; exact h
  | cons t ts ih =>
    exact M.app (ih (arr t a) (fun e x => f (x,e)) h e.2 he.2) he.1

-- Injectivity of restriction, one argument at a time, transfers equations
-- of represented functions from submodel assignments to ambient ones.
private lemma transfer (M : Submodel ℕ) (hinj : ∀ a b, Function.Injective (M.restrict a b))
    (ts : List Ty) (a : Ty) (f g : Env ts → Den ℕ a)
    (hf : represented M ts a f) (hg : represented M ts a g)
    (h : ∀ e, good M ts e → f e = g e) : ∀ e, f e = g e := by
  induction ts generalizing a with
  | nil => exact fun e => h e trivial
  | cons t ts ih =>
    let F (e : Env ts) (x : Den ℕ t) := f (x,e)
    let G (e : Env ts) (x : Den ℕ t) := g (x,e)
    have hall : ∀ e, F e = G e := by
      apply ih (arr t a) F G hf hg
      intro e he
      let u : M.carrier (arr t a) := ⟨F e,repMem M ts (arr t a) F hf e he⟩
      let v : M.carrier (arr t a) := ⟨G e,repMem M ts (arr t a) G hg e he⟩
      have huv : u = v := by
        apply hinj t a
        funext x
        apply Subtype.ext
        exact h (x.val,e) ⟨x.property,he⟩
      exact congrArg Subtype.val huv
    intro e
    exact congrFun (hall e.2) e.1

private lemma liftMap (M : Submodel ℕ) (sur : ∀ a b, Function.Surjective (M.restrict a b))
    {a b : Ty} (f : M.carrier a → M.carrier b) :
    ∃ g : M.carrier (arr a b), ∀ x : M.carrier a, g.val x.val = (f x).val := by
  obtain ⟨g,hg⟩ := sur a b f
  exact ⟨g,fun x => congrArg Subtype.val (congrFun hg x)⟩


-- Fullness lifts equality testing by the two ambient Boolean projections.
private lemma selectors (M : Submodel ℕ)
    (sur : ∀ a b, Function.Surjective (M.restrict a b)) :
    ∃ d : M.carrier testTy, ∀ p q : M.carrier o, ∀ x y : ℕ,
      d.val p.val q.val x y = if (p.val : ℕ) = q.val then x else y := by
  classical
  have hI : (fun x : ℕ => x) ∈ M.carrier endo :=
    M.app (M.app (M.s o endo o) (M.k o endo)) (M.k o o)
  let yes : M.carrier selector := ⟨_,M.k o o⟩
  let no : M.carrier selector := ⟨_,M.app (M.k endo o) hI⟩
  let bit (p q : M.carrier o) := if p.val = q.val then yes else no
  have rows (p : M.carrier o) := liftMap M sur (bit p)
  choose r hr using rows
  obtain ⟨d,hd⟩ := liftMap M sur r
  refine ⟨d,fun p q x y => ?_⟩
  rw [hd p, hr p q]
  by_cases h : p.val = q.val <;> simp [bit,yes,no,h]

private lemma orbit {Y : Type} [Countable Y] [Nonempty Y] :
    ∃ (e : ℕ → Y) (s : Y → Y), Function.Surjective e ∧ ∀ n, e (n+1) = s (e n) := by
  classical
  rcases finite_or_infinite Y with h | h
  · letI := Fintype.ofFinite Y
    let k := Fintype.card Y
    have hk : 0 < k := Fintype.card_pos
    let v := Fintype.equivFin Y
    let ix (n : ℕ) : Fin k := ⟨min n (k-1),by omega⟩
    refine ⟨fun n => v.symm (ix n), fun y => v.symm (ix ((v y).val+1)), ?_, ?_⟩
    · intro y
      use (v y).val
      apply v.symm_apply_eq.mpr
      apply Fin.ext
      have hh := (v y).isLt
      change min _ (k-1) = _
      omega
    · intro n
      simp only [Equiv.apply_symm_apply]
      apply congrArg v.symm
      apply Fin.ext
      change min (n+1) (k-1) = min (min n (k-1)+1) (k-1)
      omega
  · obtain ⟨v⟩ := (inferInstance : Nonempty (Y ≃ ℕ))
    exact ⟨v.symm,fun y => v.symm (v y + 1),v.symm.surjective,by simp⟩

private lemma firstFailure {Y : Type} (e : ℕ → Y) (s : Y → Y) (he : Function.Surjective e)
    (hs : ∀ n, e (n+1) = s (e n)) (g : Y → Y) :
    ∃ w, ∀ x, g x ≠ x → g (e 0) ≠ e 0 ∨ (g w = w ∧ g (s w) ≠ s w) := by
  classical
  by_cases h : ∃ n, g (e n) ≠ e n
  · let n := Nat.find h
    have hn : g (e n) ≠ e n := Nat.find_spec h
    cases hn0 : n with
    | zero => exact ⟨e 0,fun _ _ => Or.inl (hn0 ▸ hn)⟩
    | succ k =>
      have hk : ¬ g (e k) ≠ e k := Nat.find_min h (show k < n by omega)
      exact ⟨e k,fun _ _ => Or.inr ⟨not_not.mp hk, (hs k) ▸ (hn0 ▸ hn)⟩⟩
  · refine ⟨e 0,fun x hx => ?_⟩
    obtain ⟨n,rfl⟩ := he x
    exact (h ⟨n,hx⟩).elim

private lemma natural (M : Submodel ℕ) (inj : ∀ a b, Function.Injective (M.restrict a b))
    (d : M.carrier testTy)
    (hd : ∀ (p q : ℕ), p ∈ M.carrier o → q ∈ M.carrier o → ∀ x y : ℕ,
      d.val p q x y = if p=q then x else y) :
    ∀ (p q : ℕ) (g : ℕ → ℕ) (x y : ℕ), g (d.val p q x y) = d.val p q (g x) (g y) := by
  have rd := constRep M [o,o,endo,o,o] testTy d.val d.property
  have rp := headRep M o [o,endo,o,o]
  have rq := tailRep M o o [o,endo,o,o] _ (headRep M o [endo,o,o])
  have rg := tailRep M o endo [o,endo,o,o] _ (tailRep M o endo [endo,o,o] _ (headRep M endo [o,o]))
  have rx := tailRep M o o [o,endo,o,o] _ (tailRep M o o [endo,o,o] _ (tailRep M endo o [o,o] _ (headRep M o [o])))
  have ry := tailRep M o o [o,endo,o,o] _ (tailRep M o o [endo,o,o] _ (tailRep M endo o [o,o] _ (tailRep M o o [o] _ (headRep M o []))))
  have allEq := transfer M inj [o,o,endo,o,o] o _ _ (appRep M [o,o,endo,o,o] rg (appRep M [o,o,endo,o,o] (appRep M [o,o,endo,o,o] (appRep M [o,o,endo,o,o] (appRep M [o,o,endo,o,o] rd rp) rq) rx) ry)) (appRep M [o,o,endo,o,o] (appRep M [o,o,endo,o,o] (appRep M [o,o,endo,o,o] (appRep M [o,o,endo,o,o] rd rp) rq) (appRep M [o,o,endo,o,o] rg rx)) (appRep M [o,o,endo,o,o] rg ry)) (by
    rintro ⟨p,q,g,x,y,v⟩ h
    rcases h with ⟨hp,hq,hg,hx,hy,_⟩
    change g (d.val p q x y) = d.val p q (g x) (g y)
    rw [hd p q hp hq,hd p q hp hq]; split <;> rfl)
  exact fun p q g x y => allEq ⟨p,q,g,x,y,()⟩
private lemma same (M : Submodel ℕ) (inj : ∀ a b, Function.Injective (M.restrict a b))
    (d : M.carrier testTy)
    (hd : ∀ (p q : ℕ), p ∈ M.carrier o → q ∈ M.carrier o → ∀ x y : ℕ,
      d.val p q x y = if p=q then x else y) : ∀ (p x y : ℕ), d.val p p x y = x := by
  have rd := constRep M [o,o,o] testTy d.val d.property
  have rp := headRep M o [o,o]
  have rx := tailRep M o o [o,o] _ (headRep M o [o])
  have ry := tailRep M o o [o,o] _ (tailRep M o o [o] _ (headRep M o []))
  have allEq := transfer M inj [o,o,o] o _ _ (appRep M [o,o,o] (appRep M [o,o,o] (appRep M [o,o,o] (appRep M [o,o,o] rd rp) rp) rx) ry) rx (by
    rintro ⟨p,x,y,v⟩ h
    rcases h with ⟨hp,hx,hy,_⟩
    change d.val p p x y = x
    simp [hd p p hp hp])
  exact fun p x y => allEq ⟨p,x,y,()⟩
private lemma diagonal (M : Submodel ℕ) (inj : ∀ a b, Function.Injective (M.restrict a b))
    (d : M.carrier testTy)
    (hd : ∀ (p q : ℕ), p ∈ M.carrier o → q ∈ M.carrier o → ∀ x y : ℕ,
      d.val p q x y = if p=q then x else y) : ∀ (p q : ℕ), d.val p q p q = q := by
  have rd := constRep M [o,o] testTy d.val d.property
  have rp := headRep M o [o]
  have rq := tailRep M o o [o] _ (headRep M o [])
  have allEq := transfer M inj [o,o] o _ _ (appRep M [o,o] (appRep M [o,o] (appRep M [o,o] (appRep M [o,o] rd rp) rq) rp) rq) rq (by
    rintro ⟨p,q,v⟩ h
    rcases h with ⟨hp,hq,_⟩
    change d.val p q p q = q
    rw [hd p q hp hq]; split <;> simp_all)
  exact fun p q => allEq ⟨p,q,()⟩
private lemma emptyImpossible (M : Submodel ℕ) (inj : ∀ a b, Function.Injective (M.restrict a b))
    (h : IsEmpty (M.carrier o)) : ∀ (g : ℕ → ℕ) (x : ℕ), g (g x) = g x := by
  have rg := headRep M endo [o]
  have rx := tailRep M endo o [o] _ (headRep M o [])
  have allEq := transfer M inj [endo,o] o _ _ (appRep M [endo,o] rg (appRep M [endo,o] rg rx)) (appRep M [endo,o] rg rx) (by
    rintro ⟨g,x,v⟩ h
    rcases h with ⟨hg,hx,_⟩
    exact (h.false ⟨x,hx⟩).elim)
  exact fun g x => allEq ⟨g,x,()⟩
-- If g misses a fixed point along the orbit, either it misses the initial
-- point or there is a first transition from fixed to nonfixed. The nested
-- selectors express this implication as an equation, so it transfers.
private lemma inductionEq (M : Submodel ℕ) (inj : ∀ a b, Function.Injective (M.restrict a b))
    (d : M.carrier testTy) (z : M.carrier o) (s : M.carrier endo)
    (w : M.carrier (arr endo o))
    (hd : ∀ (p q x y : ℕ), d.val p q x y = if p=q then x else y)
    (hw : ∀ (g : M.carrier endo) (x : M.carrier o), g.val x.val ≠ x.val →
      g.val z.val ≠ z.val ∨
      (g.val (w.val g.val) = w.val g.val ∧
       g.val (s.val (w.val g.val)) ≠ s.val (w.val g.val))) :
    ∀ (g : ℕ → ℕ) (x : ℕ),
      d.val (g z.val) z.val
        (d.val (g (w.val g)) (w.val g)
          (d.val (g (s.val (w.val g))) (s.val (w.val g)) x (g x)) x)
        (g x) = g x := by
  have rz := constRep M [endo,o] o z.val z.property
  have rs := constRep M [endo,o] endo s.val s.property
  have rw := constRep M [endo,o] (arr endo o) w.val w.property
  have rd := constRep M [endo,o] testTy d.val d.property
  have rg := headRep M endo [o]
  have rx := tailRep M endo o [o] _ (headRep M o [])
  have allEq := transfer M inj [endo,o] o _ _ (appRep M [endo,o] (appRep M [endo,o] (appRep M [endo,o] (appRep M [endo,o] rd (appRep M [endo,o] rg rz)) rz) (appRep M [endo,o] (appRep M [endo,o] (appRep M [endo,o] (appRep M [endo,o] rd (appRep M [endo,o] rg (appRep M [endo,o] rw rg))) (appRep M [endo,o] rw rg)) (appRep M [endo,o] (appRep M [endo,o] (appRep M [endo,o] (appRep M [endo,o] rd (appRep M [endo,o] rg (appRep M [endo,o] rs (appRep M [endo,o] rw rg)))) (appRep M [endo,o] rs (appRep M [endo,o] rw rg))) rx) (appRep M [endo,o] rg rx))) rx)) (appRep M [endo,o] rg rx)) (appRep M [endo,o] rg rx) (by
    rintro ⟨g,x,v⟩ h
    rcases h with ⟨hg,hx,_⟩
    change d.val (g z.val) z.val (d.val (g (w.val g)) (w.val g)
      (d.val (g (s.val (w.val g))) (s.val (w.val g)) x (g x)) x) (g x) = g x
    by_cases hxg : g x = x
    · simp [hd,hxg]
    · rcases hw ⟨g,hg⟩ ⟨x,hx⟩ hxg with hz | ⟨h1,h2⟩
      · simp [hd,hz]
      · change g (w.val g) = w.val g at h1
        change g (s.val (w.val g)) ≠ s.val (w.val g) at h2
        simp [hd,h1,h2])
  exact fun g x => allEq ⟨g,x,()⟩

private lemma noProper (M : Submodel ℕ) (inj : ∀ a b, Function.Injective (M.restrict a b))
    (sur : ∀ a b, Function.Surjective (M.restrict a b)) : ∀ x : ℕ, x ∈ M.carrier o := by
  classical
  have hne : Nonempty (M.carrier o) := by
    by_contra h
    have hh := emptyImpossible M inj (not_nonempty_iff.mp h) Nat.succ 0
    omega
  letI := hne
  obtain ⟨d, hd'⟩ := selectors M sur
  have hd (p q : ℕ) (hp : p ∈ M.carrier o) (hq : q ∈ M.carrier o) :=
    hd' ⟨p,hp⟩ ⟨q,hq⟩
  have globalTest (p q x y : ℕ) : d.val p q x y = if p=q then x else y := by
    by_cases h : p=q
    · subst q; simp [same M inj d hd]
    · let g (n : ℕ) := if n=p then x else y
      have eqn := natural M inj d hd p q g p q
      rw [diagonal M inj d hd] at eqn
      simpa [g,h,Ne.symm h] using eqn.symm
  let Y := M.carrier o
  haveI : Countable Y := Subtype.countable
  obtain ⟨e,s,he,hs⟩ := orbit (Y := Y)
  let z := e 0
  obtain ⟨S,hS⟩ := liftMap M sur s
  have fail (g : M.carrier endo) := firstFailure e s he hs (M.restrict o o g)
  choose witness hw using fail
  obtain ⟨W,hW⟩ := liftMap M sur witness
  have hw' (g : M.carrier endo) (x : M.carrier o) (hx : g.val x.val ≠ x.val) :
      g.val z.val ≠ z.val ∨
      (g.val (W.val g.val) = W.val g.val ∧
       g.val (S.val (W.val g.val)) ≠ S.val (W.val g.val)) := by
    rw [hW, hS]
    have hxx : M.restrict o o g x ≠ x := fun hh => hx (congrArg Subtype.val hh)
    rcases hw g x hxx with hz | ⟨h1,h2⟩
    · exact Or.inl (fun hh => hz (Subtype.ext hh))
    · exact Or.inr ⟨congrArg Subtype.val h1,fun hh => h2 (Subtype.ext hh)⟩
  -- This ambient endofunction fixes precisely the submodel base.
  let g (n : ℕ) := if n ∈ M.carrier o then n else z.val
  have fixed (n : ℕ) : g n = n ↔ n ∈ M.carrier o := by
    by_cases hn : n ∈ M.carrier o
    · simp [g,hn]
    · have hh : z.val ≠ n := fun e => hn (e ▸ z.property)
      simp [g,hn,hh]
  intro x
  have hh := inductionEq M inj d z S W globalTest hw' g x
  simp only [globalTest, (fixed _).mpr z.property, if_true] at hh
  by_cases h : g (W.val g) = W.val g
  · have hs' := (fixed _).mpr (M.app S.property ((fixed _).mp h))
    simp only [h,hs',if_true] at hh
    exact (fixed _).mp hh.symm
  · simp only [h, if_false] at hh
    exact (fixed _).mp hh.symm

end FunctionalHierarchy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241827.main) := by
  intro H
  let X := Set.range (fun n : ℕ => 2*n)
  have hx : X.Infinite := Set.infinite_range_of_injective (by intro a b h; dsimp at h; omega)
  have hc : Xᶜ.Infinite := by
    apply (Set.infinite_range_of_injective (f := fun n : ℕ => 2*n+1)
      (by intro a b h; dsimp at h; omega)).mono
    rintro _ ⟨n,rfl⟩ ⟨m,hm⟩
    change 2*m = 2*n+1 at hm
    omega
  obtain ⟨M,dis,inj,sur⟩ := H ℕ X hx hc
  exact Set.disjoint_left.mp dis (FunctionalHierarchy.noProper M inj sur 0) ⟨0,rfl⟩
