import OMAStatements.S_mo_297275
import Mathlib

/-!
# A mixed-difference decoder on labeled wires

All calculations are in ℤ/8. Reversing the upper wire at an event
produces an even difference on its two wire labels. After multiplying
by 2 this difference passes unchanged through intervening crossings.
A second reversal produces a multiple of 4 that all further crossings
preserve. Reading on a wire exclusive to the second pair therefore
detects the order of the events, even far apart along the sweep.
-/

namespace ColorRead
open OMA.S_mo_297275

lemma braid :
    (∀ p, undo (gen p) = p ∧ gen (undo p) = p) ∧
    (∀ p, leftB (rightB (leftB p)) = rightB (leftB (rightB p))) ∧
    gen (gen (1,0)) ≠ (1,0) := by
  refine ⟨?_,?_,by decide +kernel⟩
  · rintro ⟨x,y⟩;simp [gen,undo]
  · rintro ⟨x,y,z⟩
    simp [leftB,rightB,gen]
    ring

lemma swap {i j p q : ℕ} (u : i ≠ q) (v : j ≠ p) (r : j ≠ q) (x : Colors) :
    OMA.S_mo_297275.pass i j (OMA.S_mo_297275.pass p q x) = OMA.S_mo_297275.pass p q (OMA.S_mo_297275.pass i j x) := by
  funext a
  by_cases h : a=j
  · subst a; simp [OMA.S_mo_297275.pass,u,r]
  by_cases g : a=q
  · subst a; simp [OMA.S_mo_297275.pass,h,v.symm]
  simp [OMA.S_mo_297275.pass,h,g]

variable (a b : ℕ → ℕ)

lemma append (S : Finset ℕ) (u v : List ℕ) (x : Colors) :
    run a b S (u++v) x = run a b S v (run a b S u x) := by
  induction u generalizing x with
  | nil => simp [run]
  | cons i u h => simp [run,h]

lemma switching (S : Finset ℕ) (u v : List ℕ) (x : Colors) (e f : ℕ)
    (h : ∀ r, touch a b e r → ¬touch a b f r) :
    run a b S (u ++ e :: f :: v) x = run a b S (u ++ f :: e :: v) x := by
  have p := h (a e) (Or.inl rfl)
  have q := h (b e) (Or.inr rfl)
  simp only [touch,not_or] at p q
  rw [append,append,run,run,run,run]
  congr 1
  by_cases i : e ∈ S <;> by_cases j : f ∈ S <;>
    simp only [i,j,ite_true,ite_false] <;> symm <;> exact swap (by tauto) (by tauto) (by tauto) _

lemma sub (w : List ℕ) (x y : Colors) :
    run a b ∅ w x - run a b ∅ w y = run a b ∅ w (x-y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w h =>
    simp only [run,Finset.notMem_empty,ite_false,h]
    congr 1
    funext j
    by_cases g : j = b i <;> simp [OMA.S_mo_297275.pass,g]; ring

lemma off {S : Finset ℕ} (e f : ℕ) (w : List ℕ) (x : Colors)
    (sub : S ⊆ {e,f}) (i : e ∉ w) (j : f ∉ w) :
    run a b S w x = run a b ∅ w x := by
  induction w generalizing x with
  | nil => rfl
  | cons k w h =>
    simp only [List.mem_cons,not_or] at i j
    have n : k ∉ S := by
      intro g
      have v := sub g
      simp [Ne.symm i.1,Ne.symm j.1] at v
    simpa only [run,n,Finset.notMem_empty,ite_false] using! h (OMA.S_mo_297275.pass (a k) (b k) x) i.2 j.2

def delta (i : ℕ) (x : Colors) : Colors := OMA.S_mo_297275.pass (b i) (a i) x - OMA.S_mo_297275.pass (a i) (b i) x

lemma dval (h : ∀ e, a e ≠ b e) (i r : ℕ) (x : Colors) :
    delta a b i x r = if r=a i ∨ r=b i then 2*x (b i)-2*x (a i) else 0 := by
  by_cases u : r=a i
  · subst r;simp [delta,OMA.S_mo_297275.pass,h i];ring
  by_cases v : r=b i
  · subst r;simp [delta,OMA.S_mo_297275.pass,(h i).symm];ring
  simp [delta,OMA.S_mo_297275.pass,u,v]

end ColorRead

namespace ColorRead
open OMA.S_mo_297275
variable (a b : ℕ → ℕ)

lemma step4 (x y : R) : 4*(2*x-y)=4*y := by
  have e : (8:R) = 0 := by decide +kernel
  linear_combination (x-y)*e

lemma four (w : List ℕ) (x : Colors) (k : ℕ) :
    4*run a b ∅ w x k = 4*x k := by
  induction w generalizing x with
  | nil => rfl
  | cons e w h =>
    simp only [run,Finset.notMem_empty,ite_false,h,OMA.S_mo_297275.pass]
    split
    · subst k; exact step4 _ _
    · rfl

lemma two (w : List ℕ) (x : Colors) (h : ∀ k, 4*x k=0) (k : ℕ) :
    2*run a b ∅ w x k = 2*x k := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    let y := OMA.S_mo_297275.pass (a e) (b e) x
    have same (j : ℕ) : 2*y j = 2*x j := by
      unfold y OMA.S_mo_297275.pass
      split
      · subst j;linear_combination h (a e)-h (b e)
      · rfl
    have zero (j : ℕ) : 4*y j = 0 := by linear_combination 2*same j + h j
    simp only [run,Finset.notMem_empty,ite_false]
    exact (ih y zero).trans (same k)

lemma drop (w : List ℕ) (x : Colors) (h : ∀ k, 2*x k=0) :
    run a b ∅ w x = x := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have z : OMA.S_mo_297275.pass (a e) (b e) x = x := by
      funext k
      unfold OMA.S_mo_297275.pass
      split
      · subst k;linear_combination h (a e)-h (b e)
      · rfl
    simp only [run,Finset.notMem_empty,ite_false,z,ih]

lemma doubled (h : ∀ e, a e ≠ b e) (e j : ℕ) (x : Colors) :
    2*delta a b e x j =
    if j=a e ∨ j=b e then 4*x (b e)-4*x (a e) else 0 := by
  rw [dval a b h]
  split <;> ring

lemma even_delta (h : ∀ e, a e ≠ b e) (e : ℕ) (x : Colors) (j : ℕ) :
    4*delta a b e x j = 0 := by
  have z : (8:R)=0 := by decide +kernel
  rw [dval a b h]
  split
  · linear_combination (x (b e)-x (a e))*z
  · simp

lemma simplify_two (h : ∀ e, a e ≠ b e) (e f : ℕ)
    (u v w : List ℕ) (x : Colors) :
    run a b ∅ w (delta a b f (run a b ∅ v (delta a b e (run a b ∅ u x)))) =
      delta a b f (delta a b e x) := by
  have d (k : ℕ) : 2*delta a b f (delta a b e x) k = 0 := by
    rw [doubled a b h,even_delta a b h,even_delta a b h]
    simp
  have p : delta a b f (run a b ∅ v (delta a b e (run a b ∅ u x))) = delta a b f (delta a b e x) := by
    funext j
    rw [dval a b h,dval a b h f j (delta a b e x)]
    simp only [two a b v _ (even_delta a b h _ _),doubled a b h,four]
  rw [p,drop a b _ _ d]

def mixed (w : List ℕ) (e f : ℕ) (x : Colors) : Colors :=
  run a b {e,f} w x - run a b {e} w x - (run a b {f} w x - run a b ∅ w x)

lemma step_sub (i j : ℕ) (x y : Colors) :
    OMA.S_mo_297275.pass i j x - OMA.S_mo_297275.pass i j y =
      OMA.S_mo_297275.pass i j (x-y) := by
  funext k
  by_cases p : k=j <;> simp [OMA.S_mo_297275.pass,p]
  ring

lemma commute_sub (e : ℕ) (x y : Colors) :
    delta a b e x - delta a b e y = delta a b e (x-y) := by
  unfold delta
  rw [←step_sub,←step_sub]
  abel

lemma detect (h : ∀ e, a e ≠ b e) {w : List ℕ} {e f : ℕ}
    (nd : w.Nodup) (p : earlier e f w) (x : Colors) :
    mixed a b w e f x = delta a b f (delta a b e x) := by
  obtain ⟨u,v,z,rfl⟩ := p
  obtain ⟨_,h₁,h₂⟩ := List.nodup_append.mp nd
  have ue : e ∉ u := fun g => h₂ e g e (by simp) rfl
  have uf : f ∉ u := fun g => h₂ f g f (by simp) rfl
  obtain ⟨n₁,n₂⟩ := List.nodup_cons.mp h₁
  simp only [List.mem_append,List.mem_cons,not_or] at n₁
  obtain ⟨ve,ef,ze⟩ := n₁
  obtain ⟨_,nf,vz⟩ := List.nodup_append.mp n₂
  have vf : f ∉ v := fun g => vz f g f (by simp) rfl
  have zf := (List.nodup_cons.mp nf).1
  have ex (t : List ℕ) (p : e ∉ t) (q : f ∉ t) :
      (run a b {e,f} t = run a b ∅ t) ∧ (run a b {e} t = run a b ∅ t) ∧
      (run a b {f} t = run a b ∅ t) :=
    ⟨funext fun r => off a b e f t r (by simp) p q,
      funext fun r => off a b e f t r (by simp) p q,
      funext fun r => off a b e f t r (by simp) p q⟩
  obtain ⟨u₁,u₂,u₃⟩ := ex u ue uf
  obtain ⟨v₁,v₂,v₃⟩ := ex v ve vf
  obtain ⟨z₁,z₂,z₃⟩ := ex z ze zf
  simp only [mixed,append,run,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,
    true_or,ite_true,ite_false,ef,Ne.symm ef,u₁,u₂,u₃,v₁,v₂,v₃,z₁,z₂,z₃]
  rw [sub,sub,sub]
  change run a b ∅ z (delta a b f _ - delta a b f _) = _
  rw [commute_sub,sub]
  exact simplify_two a b h e f u v z x

end ColorRead

namespace ColorRead
open OMA.S_mo_297275
variable (a b : ℕ → ℕ)

lemma reverse {w : List ℕ} {e f : ℕ} (he : e ∈ w) (hf : f ∈ w)
    (ne : e ≠ f) (h : ¬earlier e f w) : earlier f e w := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp he
  rcases List.mem_append.mp hf with x|x
  · obtain ⟨j,k,rfl⟩ := List.mem_iff_append.mp x
    exact ⟨j,k,v,by simp⟩
  · have y := (List.mem_cons.mp x).resolve_left ne.symm
    obtain ⟨j,k,rfl⟩ := List.mem_iff_append.mp y
    exact (h ⟨u,j,k,rfl⟩).elim

lemma swap_mixed (w : List ℕ) (e f : ℕ) (x : Colors) :
    mixed a b w e f x = mixed a b w f e x := by
  have e' : ({e,f}:Finset ℕ) = {f,e} := by ext; simp [or_comm]
  unfold mixed
  rw [e']
  abel

lemma read (h : ∀ e, a e ≠ b e) (w : List ℕ) (nd : w.Nodup)
    (e : ℕ) (he : e ∈ w) (f : ℕ) (hf : f ∈ w) (k : ℕ)
    (both : ∃ r, touch a b e r ∧ touch a b f r)
    (fk : touch a b f k) (ek : ¬touch a b e k) :
    (earlier e f w → probe a b w e f k = 4) ∧
    (¬earlier e f w → probe a b w e f k = 0) ∧
    (probe a b w e f k = 4 ↔ earlier e f w) := by
  let x : Colors := fun r => if r=a e then 1 else 0
  have p : probe a b w e f k = mixed a b w e f x k := rfl
  have neq : e ≠ f := by rintro rfl; exact ek fk
  unfold touch at fk ek
  have yes (q : earlier e f w) : probe a b w e f k = 4 := by
    rw [p,detect a b h nd q,dval a b h,if_pos fk,doubled a b h,doubled a b h]
    have za : x (a e) = 1 := if_pos rfl
    have zb : x (b e) = 0 := if_neg (h e).symm
    rw [za,zb]
    obtain ⟨r,t,y⟩ := both
    have one : touch a b e (a f) ∨ touch a b e (b f) := by
      rcases y with rfl|rfl
      · exact Or.inl t
      · exact Or.inr t
    unfold touch at one
    rcases fk with rfl|rfl
    · rw [if_pos (one.resolve_left ek),if_neg ek]
      decide +kernel
    · rw [if_neg ek,if_pos (one.resolve_right ek)]
      decide +kernel
  have no (q : ¬earlier e f w) : probe a b w e f k = 0 := by
    rw [p,swap_mixed,detect a b h nd (reverse he hf neq q),dval a b h,if_neg ek]
  exact ⟨yes,no,⟨fun t => by
    by_contra n
    exact (by decide +kernel : (0:R) ≠ 4) ((no n).symm.trans t),yes⟩⟩

end ColorRead

theorem OMA.solution : type_of% @OMA.S_mo_297275.main := by
  exact ⟨ColorRead.braid,fun a b h => ⟨ColorRead.switching a b,ColorRead.read a b h⟩⟩
