import OMAStatements.S_arxiv_1908_11300

noncomputable section
open Function

/- Whole-root construction for Hertz and Picouleau, On graceful difference
labelings of disjoint unions of circuits, OJDAM 2 (3)(2019)38-55,
DOI 10.30538/psrp-odam2019.0021 (refereed).
Uses: #46084, @EmircanEsen, the merged reduction and its known-case ingredients,
https://github.com/lefttosolve2/open-math-agents/pull/46084 (Apache-2.0).
The index permutation lemma is also from that PR. Definitions: @pyaf #14165.
The new source, growth, dual-budget, finite-certificate and universal coverage
argument here proves both remaining hypotheses and hence the entire root.
Packed numerical arrays are discovery data: all their required properties
are checked by ordinary decide, through explicit soundness theorems.
No theorem about compression correctness is assumed. -/

namespace C3.Packed
def skipDigits (base:ℕ):ℕ→ℕ→ℕ
 | 0,n=>n
 | k+1,n=>skipDigits base k (n/base)
def get (bits:ℕ)(blocks:ℕ→ℕ)(n:ℕ):ℕ:=
 skipDigits (2^bits) (n%8) (blocks (n/8))%2^bits
def get64 (bits:ℕ)(blocks:ℕ→ℕ)(n:ℕ):ℕ:=
 skipDigits (2^bits) (n%64) (blocks (n/64))%2^bits
end C3.Packed
open C3.Packed
namespace C3.B
abbrev Arcs (α:Type*) (r:ℕ):=α ⊕ (Fin 3 × Fin r)
def afterA {α:Type*} (N r:ℕ) (d:α→ℤ):Arcs α r→ℤ
 | .inl x=> d x
 | .inr (t,i)=>
  if t.val=0 then (N:ℤ)+r - 2 - 2*i.val
  else if t.val=1 then -((N:ℤ)+2*r - 1 - 2*i.val)
  else (N:ℤ)+r - 1 - 2*i.val
theorem z0 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hd:Injective d)
  (hb:∀ x,-(N:ℤ) < d x∧d x < (N:ℤ) - r):
  Injective (afterA N r d):=by
 intro x y h
 cases x with
 | inl a=>
  cases y with
  | inl b=> exact congrArg Sum.inl (hd h)
  | inr p=>
   rcases p with ⟨t,i⟩
   have ha:=hb a
   have hi:=i.isLt
   fin_cases t <;> norm_num [afterA] at h <;> omega
 | inr p=>
  rcases p with ⟨t,i⟩
  cases y with
  | inl b=>
   have ha:=hb b
   have hi:=i.isLt
   fin_cases t <;> norm_num [afterA] at h <;> omega
  | inr p=>
   rcases p with ⟨s,j⟩
   have hi:=i.isLt
   have hj:=j.isLt
   fin_cases t <;> fin_cases s <;> norm_num [afterA] at h
   all_goals try { exfalso; omega }
   all_goals
    have hij:i=j:=Fin.ext (by omega)
    subst j
    rfl
theorem z1 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hb:∀ x,-(N:ℤ) < d x∧d x < (N:ℤ) - r)
  (x:Arcs α r) (hn:∀ i,x ≠ .inr ((1:Fin 3),i)):
  -((N:ℤ)+r) < afterA N r d x∧afterA N r d x < (N:ℤ)+r:=by
 cases x with
 | inl a=> have ha:=hb a; simp only [afterA]; omega
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t
  ·norm_num [afterA]; omega
  ·exact False.elim (hn i rfl)
  ·norm_num [afterA]; omega
theorem z2 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hb:∀ x,-(N:ℤ) < d x∧d x < (N:ℤ) - r)
  (x:Arcs α r) (hne:x ≠ .inr ((2:Fin 3),⟨0,hr⟩)):
  afterA N r d x < (N:ℤ)+r - 1:=by
 cases x with
 | inl a=> have ha:=hb a; simp only [afterA]; omega
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t
  ·norm_num [afterA]; omega
  ·norm_num [afterA]; omega
  ·have hi0:i.val ≠ 0:=by
    intro hi0
    have he:i=⟨0,hr⟩:=Fin.ext hi0
    exact hne (congrArg Sum.inr (Prod.ext rfl he))
   norm_num [afterA]
   omega
def raiseMax {α:Type*} [DecidableEq α] (r:ℕ) (d:α→ℤ) (x0:α) (x:α):ℤ:=
 if x=x0 then d x+r else d x
theorem z3 {α:Type*} [DecidableEq α] {r:ℕ}
  (hr:0 < r) (d:α→ℤ) (hd:Injective d) (x0:α)
  (hm:∀ x,x ≠ x0→ d x < d x0):
  Injective (raiseMax r d x0):=by
 intro x y h
 by_cases hx:x=x0
 ·by_cases hy:y=x0
  ·exact hx.trans hy.symm
  ·have hh:=hm y hy
   simp only [raiseMax,if_pos hx,if_neg hy] at h
   rw [hx] at h
   omega
 ·by_cases hy:y=x0
  ·have hh:=hm x hx
   simp only [raiseMax,if_neg hx,if_pos hy] at h
   rw [hy] at h
   omega
  ·simp only [raiseMax,if_neg hx,if_neg hy] at h
   exact hd h
theorem z4 {α:Type*} [DecidableEq α] {N r:ℕ}
  (hr:0 < r) (d:α→ℤ) (x0:α)
  (hb:∀ x,-(N:ℤ)+r < d x∧d x < (N:ℤ) - r) (x:α):
  -(N:ℤ)+r < raiseMax r d x0 x∧raiseMax r d x0 x < N:=by
 have h:=hb x
 by_cases hx:x=x0
 ·simp only [raiseMax,if_pos hx]; omega
 ·simp only [raiseMax,if_neg hx]; omega
def afterB {α:Type*} (N r:ℕ) (d:α→ℤ):Arcs α r→ℤ
 | .inl x=> d x
 | .inr (t,i)=>
  if t.val=0 then -((N:ℤ)+r - 2 - 2*i.val)
  else if t.val=1 then (N:ℤ)+2*r - 2 - 2*i.val
  else if i.val=0 then -((N:ℤ)+2*r - 1)
  else -((N:ℤ)+r - 1 - 2*i.val)
theorem z5 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hd:Injective d)
  (hb:∀ x,-(N:ℤ)+r < d x∧d x < N):
  Injective (afterB N r d):=by
 intro x y h
 cases x with
 | inl a=>
  cases y with
  | inl b=> exact congrArg Sum.inl (hd h)
  | inr p=>
   rcases p with ⟨t,i⟩
   have ha:=hb a
   have hi:=i.isLt
   by_cases hi0:i.val=0 <;>
    fin_cases t <;> norm_num [afterB,hi0] at h <;> omega
 | inr p=>
  rcases p with ⟨t,i⟩
  cases y with
  | inl b=>
   have ha:=hb b
   have hi:=i.isLt
   by_cases hi0:i.val=0 <;>
    fin_cases t <;> norm_num [afterB,hi0] at h <;> omega
  | inr p=>
   rcases p with ⟨s,j⟩
   have hi:=i.isLt
   have hj:=j.isLt
   by_cases hi0:i.val=0 <;> by_cases hj0:j.val=0 <;>
    fin_cases t <;> fin_cases s <;> norm_num [afterB,hi0,hj0] at h
   all_goals try { exfalso; omega }
   all_goals
    have hij:i=j:=Fin.ext (by omega)
    subst j
    rfl
theorem z6 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hb:∀ x,-(N:ℤ)+r < d x∧d x < N)
  (x:Arcs α r) (hn:∀ i,x ≠ .inr ((1:Fin 3),i)):
  -((N:ℤ)+2*r) < afterB N r d x∧afterB N r d x < N:=by
 cases x with
 | inl a=> have ha:=hb a; simp only [afterB]; omega
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t
  ·norm_num [afterB]; omega
  ·exact False.elim (hn i rfl)
  ·by_cases hi0:i.val=0 <;> norm_num [afterB,hi0] <;> omega
theorem z7 {α:Type*} [DecidableEq α] {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hd:Injective d) (x0:α)
  (hm:∀ x,x ≠ x0→ d x < d x0)
  (hb:∀ x,-(N:ℤ)+r < d x∧d x < (N:ℤ) - r):
  Injective (afterB N r (raiseMax r d x0)):=by
 exact z5 hr hN _ (z3 hr d hd x0 hm)
  (z4 hr d x0 hb)
end C3.B
namespace C3.PA
open C3.B
abbrev V (N r:ℕ):=Fin N ⊕ (Fin r ⊕ Fin r)
def marked {N:ℕ} (r:ℕ) (x:Fin N):Prop:=1≤ x.val∧x.val≤ r
instance {N r:ℕ} (x:Fin N):Decidable (marked r x):=inferInstanceAs (Decidable (1≤ x.val∧x.val≤ r))
def index {N r:ℕ} (x:Fin N) (hx:marked r x):Fin r:=
 ⟨x.val-1,by have h:=hx; dsimp [marked] at h; omega⟩
def low {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):Fin N:=
 ⟨i.val+1,by have hi:=i.isLt; omega⟩
def high {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):Fin N:=
 ⟨N-1-i.val,by have hi:=i.isLt; omega⟩
def label {N r:ℕ}:V N r→ℕ
 | .inl x=> x.val+r
 | .inr (.inl i)=> N+2*r-1-i.val
 | .inr (.inr i)=> i.val
def next {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N):V N r→ V N r
 | .inl x=> if hx:marked r x then .inr (.inl (index x hx)) else .inl (s x)
 | .inr (.inl i)=> .inr (.inr i)
 | .inr (.inr i)=> .inl (s (low hN i))
def arc {N r:ℕ}:V N r→ Arcs {x:Fin N // ¬marked r x} r
 | .inl x=> if hx:marked r x then .inr ((0:Fin 3),index x hx) else .inl ⟨x,hx⟩
 | .inr (.inl i)=> .inr ((1:Fin 3),i)
 | .inr (.inr i)=> .inr ((2:Fin 3),i)
theorem z8 {N r:ℕ} (hr:0 < r) (x:V N r):label x < N+2*r:=by
 rcases x with x | x
 ·have hx:=x.isLt; dsimp [label]; omega
 ·rcases x with i | i <;> have hi:=i.isLt <;> dsimp [label] <;> omega
theorem z9 {N r:ℕ} (hr:0 < r):Injective (@label N r):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·apply congrArg Sum.inl; apply Fin.ext; dsimp [label] at h; omega
 ·rcases y with i | i <;> have hi:=i.isLt <;> have hx:=x.isLt <;>
   dsimp [label] at h <;> omega
 ·rcases x with i | i <;> have hi:=i.isLt <;> have hy:=y.isLt <;>
   dsimp [label] at h <;> omega
 ·rcases x with i | i <;> rcases y with j | j
  ·have hi:=i.isLt; have hj:=j.isLt
   have hij:i=j:=Fin.ext (by dsimp [label] at h; omega)
   subst j; rfl
  ·have hi:=i.isLt; have hj:=j.isLt; dsimp [label] at h; omega
  ·have hi:=i.isLt; have hj:=j.isLt; dsimp [label] at h; omega
  ·have hij:i=j:=Fin.ext h
   subst j; rfl
theorem index_low {N r:ℕ} {x:Fin N} (hx:marked r x)
  (hN:2*r+2≤ N):low hN (index x hx)=x:=by
 apply Fin.ext
 have h:=hx
 dsimp [low,index,marked] at*
 omega
theorem z10 {N r:ℕ}:Injective (@arc N r):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·by_cases hx:marked r x <;> by_cases hy:marked r y
  ·simp only [arc,dif_pos hx,dif_pos hy,Sum.inr.injEq,Prod.mk.injEq] at h
   apply congrArg Sum.inl
   apply Fin.ext
   have he:=congrArg Fin.val h.2
   have hxx:=hx; have hyy:=hy
   dsimp [index,marked] at he hxx hyy
   omega
  ·simp [arc,hx,hy] at h
  ·simp [arc,hx,hy] at h
  ·simp only [arc,dif_neg hx,dif_neg hy,Sum.inl.injEq,Subtype.mk.injEq] at h
   exact congrArg Sum.inl h
 ·rcases y with i | i <;> by_cases hx:marked r x <;> simp [arc,hx] at h
 ·rcases x with i | i <;> by_cases hy:marked r y <;> simp [arc,hy] at h
 ·rcases x with i | i <;> rcases y with j | j <;> simp only [arc,Sum.inr.injEq,Prod.mk.injEq] at h
  ·exact congrArg (fun z=> Sum.inr (Sum.inl z)) h.2
  ·exact (by cases h.1:False).elim
  ·exact (by cases h.1:False).elim
  ·exact congrArg (fun z=> Sum.inr (Sum.inr z)) h.2
theorem z11 {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):
  marked r (low hN i):=by
 have hi:=i.isLt
 dsimp [marked,low]
 omega
theorem z12 {N r:ℕ} (hN:2*r+2≤ N):
  Injective (@low N r hN):=by
 intro i j h
 have hv:=congrArg Fin.val h
 apply Fin.ext
 dsimp [low] at hv
 omega
theorem z13 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hs:Injective s):Injective (next hN s):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·by_cases hx:marked r x <;> by_cases hy:marked r y
  ·simp only [next,dif_pos hx,dif_pos hy,Sum.inr.injEq,Sum.inl.injEq] at h
   apply congrArg Sum.inl
   apply Fin.ext
   have he:=congrArg Fin.val h
   have hxx:=hx; have hyy:=hy
   dsimp [index,marked] at he hxx hyy
   omega
  ·simp [next,hx,hy] at h
  ·simp [next,hx,hy] at h
  ·simp only [next,dif_neg hx,dif_neg hy,Sum.inl.injEq] at h
   exact congrArg Sum.inl (hs h)
 ·rcases y with i | i
  ·by_cases hx:marked r x <;> simp [next,hx] at h
  ·by_cases hx:marked r x
   ·simp [next,hx] at h
   ·simp only [next,dif_neg hx,Sum.inl.injEq] at h
    have he:=hs h
    exact (hx (he ▸ z11 hN i)).elim
 ·rcases x with i | i
  ·by_cases hy:marked r y <;> simp [next,hy] at h
  ·by_cases hy:marked r y
   ·simp [next,hy] at h
   ·simp only [next,dif_neg hy,Sum.inl.injEq] at h
    have he:=hs h
    exact (hy (he.symm ▸ z11 hN i)).elim
 ·rcases x with i | i <;> rcases y with j | j
  ·simp only [next,Sum.inr.injEq,Sum.inr.injEq] at h
   exact congrArg (fun z=> Sum.inr (Sum.inl z)) h
  ·simp [next] at h
  ·simp [next] at h
  ·simp only [next,Sum.inl.injEq] at h
   exact congrArg (fun z=> Sum.inr (Sum.inr z)) (z12 hN (hs h))
def toFin {N r:ℕ} (hr:0 < r) (x:V N r):Fin (N+2*r):=
 ⟨label x,z8 hr x⟩
theorem z14 {N r:ℕ} (hr:0 < r):Bijective (toFin (N:=N) hr):=by
 apply (Fintype.bijective_iff_injective_and_card _).2
 constructor
 ·intro x y h
  exact z9 hr (congrArg Fin.val h)
 ·simp only [V,Fintype.card_sum,Fintype.card_fin]
  omega
def delta {N:ℕ} (s:Fin N→ Fin N) (x:Fin N):ℤ:=(s x).val-x.val
def Y27 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (x:V N r):ℤ:=
 (label (next hN s x):ℤ)-label x
theorem z15 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hp:∀ i,s (low hN i)=high hN i) (x:V N r):
  Y27 hN s x=afterA N r (fun a:{x:Fin N // ¬marked r x}=> delta s a.val) (arc x):=by
 rcases x with x | x
 ·by_cases hx:marked r x
  ·have hi:=(index x hx).isLt
   have hxx:=hx
   simp only [Y27,next,dif_pos hx,label,arc,afterA]
   dsimp [marked,index] at hxx ⊢
   omega
  ·simp only [Y27,next,dif_neg hx,label,arc,afterA,delta,Nat.cast_add]
   omega
 ·rcases x with i | i
  ·have hi:=i.isLt
   simp only [Y27,next,label,arc,afterA]
   norm_num
   omega
  ·have hi:=i.isLt
   have hpv:=congrArg Fin.val (hp i)
   dsimp [high] at hpv
   simp only [Y27,next,label,arc,afterA]
   norm_num
   omega
theorem z16 {N r:ℕ} (s:Fin N→ Fin N)
  (hb:∀ x,¬marked r x→ delta s x < (N:ℤ)-r)
  (x:{x:Fin N // ¬marked r x}):
  -(N:ℤ) < delta s x.val∧delta s x.val < (N:ℤ)-r:=by
 refine ⟨?_,hb x.val x.property⟩
 have hx:=x.val.isLt
 have hsx:=(s x.val).isLt
 dsimp [delta]
 omega
theorem z17 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hp:∀ i,s (low hN i)=high hN i)
  (hd:Injective (delta s))
  (hb:∀ x,¬marked r x→ delta s x < (N:ℤ)-r):
  Injective (Y27 hN s):=by
 have hi:Injective (fun a:{x:Fin N // ¬marked r x}=> delta s a.val):=
  fun a b h=> Subtype.ext (hd h)
 have hn:=z0 hr hN _ hi (z16 s hb)
 intro x y h
 apply z10
 apply hn
 rw [←z15 hN s hp x,←z15 hN s hp y]
 exact h
theorem z18 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hs:Injective s):Bijective (next hN s):=by
 exact (Fintype.bijective_iff_injective_and_card _).2 ⟨z13 hN s hs,rfl⟩
theorem z19 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hp:∀ i,s (low hN i)=high hN i)
  (hb:∀ x,¬marked r x→ delta s x < (N:ℤ)-r)
  (x:V N r) (hx:∀ i,x ≠ .inr (.inl i)):
  -((N:ℤ)+r) < Y27 hN s x∧Y27 hN s x < (N:ℤ)+r:=by
 rw [z15 hN s hp]
 apply z1 hr hN _ (z16 s hb)
 intro i he
 apply hx i
 exact z10 he
theorem z20 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hp:∀ i,s (low hN i)=high hN i)
  (hb:∀ x,¬marked r x→ delta s x < (N:ℤ)-r)
  (x:V N r) (hx:x ≠ .inr (.inr ⟨0,hr⟩)):
  Y27 hN s x < (N:ℤ)+r-1:=by
 rw [z15 hN s hp]
 apply z2 hr hN _ (z16 s hb)
 intro he
 exact hx (z10 he)
theorem next_low {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (i:Fin r):
  next hN s (.inl (low hN i))=.inr (.inl i):=by
 have he:index (low hN i) (z11 hN i)=i:=by
  apply Fin.ext
  dsimp [index,low]
 simp only [next,dif_pos (z11 hN i),he]
theorem z21 {N r:ℕ} (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (i:Fin r):
  next hN s (next hN s (next hN s (.inl (low hN i))))=.inl (s (low hN i)):=by
 rw [next_low]
 rfl
theorem z22 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (x:Fin N) (hx:¬marked r x):next hN s (.inl x)=.inl (s x):=by
 exact dif_neg hx
theorem z23 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (i:Fin r):
  label (.inr (.inl i):V N r)=N+2*r-1-i.val∧
   label (next hN s (.inr (.inl i)))=i.val:=by
 exact ⟨rfl,rfl⟩
theorem zero_out {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hp:∀ i,s (low hN i)=high hN i):
  label (.inr (.inr ⟨0,hr⟩):V N r)=0∧
  Y27 hN s (.inr (.inr ⟨0,hr⟩))=(N:ℤ)+r-1:=by
 constructor
 ·rfl
 ·have hf:=z15 hN s hp (.inr (.inr ⟨0,hr⟩))
  simp only [arc,afterA] at hf
  norm_num at hf
  exact hf
end C3.PA
namespace C3.PB
open C3.B
abbrev V (N r:ℕ):=Fin N ⊕ (Fin r ⊕ Fin r)
def marked {N:ℕ} (r:ℕ) (x:Fin N):Prop:=N-r≤ x.val
instance {N r:ℕ} (x:Fin N):Decidable (marked r x):=inferInstanceAs (Decidable (N-r≤ x.val))
def index {N r:ℕ} (x:Fin N) (hx:marked r x):Fin r:=
 ⟨N-1-x.val,by have hi:=x.isLt; dsimp [marked] at hx; omega⟩
def tail {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):Fin N:=
 ⟨N-1-i.val,by have hi:=i.isLt; omega⟩
def head {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):Fin N:=
 ⟨i.val,by have hi:=i.isLt; omega⟩
def label {N r:ℕ}:V N r→ℕ
 | .inl x=> if x.val=0 then 0 else x.val+r
 | .inr (.inl i)=> i.val+1
 | .inr (.inr i)=> N+2*r-1-i.val
def next {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N):V N r→ V N r
 | .inl x=> if hx:marked r x then .inr (.inl (index x hx)) else .inl (s x)
 | .inr (.inl i)=> .inr (.inr i)
 | .inr (.inr i)=> .inl (s (tail hN i))
def arc {N r:ℕ}:V N r→ Arcs {x:Fin N // ¬marked r x} r
 | .inl x=> if hx:marked r x then .inr ((0:Fin 3),index x hx) else .inl ⟨x,hx⟩
 | .inr (.inl i)=> .inr ((1:Fin 3),i)
 | .inr (.inr i)=> .inr ((2:Fin 3),i)
theorem z8 {N r:ℕ} (hr:0 < r) (x:V N r):label x < N+2*r:=by
 rcases x with x | x
 ·have hx:=x.isLt
  dsimp [label]
  split_ifs <;> omega
 ·rcases x with i | i <;> have hi:=i.isLt <;> dsimp [label] <;> omega
theorem z9 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N):
  Injective (@label N r):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·apply congrArg Sum.inl
  apply Fin.ext
  dsimp [label] at h
  split_ifs at h <;> omega
 ·rcases y with i | i <;> have hi:=i.isLt <;> have hx:=x.isLt <;>
   dsimp [label] at h <;> split_ifs at h <;> omega
 ·rcases x with i | i <;> have hi:=i.isLt <;> have hy:=y.isLt <;>
   dsimp [label] at h <;> split_ifs at h <;> omega
 ·rcases x with i | i <;> rcases y with j | j
  ·have hij:i=j:=Fin.ext (by dsimp [label] at h; omega)
   subst j; rfl
  ·have hi:=i.isLt; have hj:=j.isLt; dsimp [label] at h; omega
  ·have hi:=i.isLt; have hj:=j.isLt; dsimp [label] at h; omega
  ·have hi:=i.isLt; have hj:=j.isLt
   have hij:i=j:=Fin.ext (by dsimp [label] at h; omega)
   subst j; rfl
theorem z10 {N r:ℕ}:Injective (@arc N r):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·by_cases hx:marked r x <;> by_cases hy:marked r y
  ·simp only [arc,dif_pos hx,dif_pos hy,Sum.inr.injEq,Prod.mk.injEq] at h
   apply congrArg Sum.inl
   apply Fin.ext
   have he:=congrArg Fin.val h.2
   have hxx:=hx; have hyy:=hy
   have hxi:=x.isLt; have hyi:=y.isLt
   dsimp [index,marked] at he hxx hyy
   omega
  ·simp [arc,hx,hy] at h
  ·simp [arc,hx,hy] at h
  ·simp only [arc,dif_neg hx,dif_neg hy,Sum.inl.injEq,Subtype.mk.injEq] at h
   exact congrArg Sum.inl h
 ·rcases y with i | i <;> by_cases hx:marked r x <;> simp [arc,hx] at h
 ·rcases x with i | i <;> by_cases hy:marked r y <;> simp [arc,hy] at h
 ·rcases x with i | i <;> rcases y with j | j <;> simp only [arc,Sum.inr.injEq,Prod.mk.injEq] at h
  ·exact congrArg (fun z=> Sum.inr (Sum.inl z)) h.2
  ·exact (by cases h.1:False).elim
  ·exact (by cases h.1:False).elim
  ·exact congrArg (fun z=> Sum.inr (Sum.inr z)) h.2
theorem z24 {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):
  marked r (tail hN i):=by
 have hi:=i.isLt
 dsimp [marked,tail]
 omega
theorem z25 {N r:ℕ} (hN:2*r+2≤ N):
  Injective (@tail N r hN):=by
 intro i j h
 have hv:=congrArg Fin.val h
 apply Fin.ext
 dsimp [tail] at hv
 omega
theorem z13 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hs:Injective s):Injective (next hN s):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·by_cases hx:marked r x <;> by_cases hy:marked r y
  ·simp only [next,dif_pos hx,dif_pos hy,Sum.inr.injEq,Sum.inl.injEq] at h
   apply congrArg Sum.inl
   apply Fin.ext
   have he:=congrArg Fin.val h
   have hxx:=hx; have hyy:=hy
   have hxi:=x.isLt; have hyi:=y.isLt
   dsimp [index,marked] at he hxx hyy
   omega
  ·simp [next,hx,hy] at h
  ·simp [next,hx,hy] at h
  ·simp only [next,dif_neg hx,dif_neg hy,Sum.inl.injEq] at h
   exact congrArg Sum.inl (hs h)
 ·rcases y with i | i
  ·by_cases hx:marked r x <;> simp [next,hx] at h
  ·by_cases hx:marked r x
   ·simp [next,hx] at h
   ·simp only [next,dif_neg hx,Sum.inl.injEq] at h
    have he:=hs h
    exact (hx (he ▸ z24 hN i)).elim
 ·rcases x with i | i
  ·by_cases hy:marked r y <;> simp [next,hy] at h
  ·by_cases hy:marked r y
   ·simp [next,hy] at h
   ·simp only [next,dif_neg hy,Sum.inl.injEq] at h
    have he:=hs h
    exact (hy (he.symm ▸ z24 hN i)).elim
 ·rcases x with i | i <;> rcases y with j | j
  ·simp only [next,Sum.inr.injEq,Sum.inr.injEq] at h
   exact congrArg (fun z=> Sum.inr (Sum.inl z)) h
  ·simp [next] at h
  ·simp [next] at h
  ·simp only [next,Sum.inl.injEq] at h
   exact congrArg (fun z=> Sum.inr (Sum.inr z)) (z25 hN (hs h))
def toFin {N r:ℕ} (hr:0 < r) (x:V N r):Fin (N+2*r):=
 ⟨label x,z8 hr x⟩
theorem z14 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N):
  Bijective (toFin (N:=N) hr):=by
 apply (Fintype.bijective_iff_injective_and_card _).2
 constructor
 ·intro x y h
  exact z9 hr hN (congrArg Fin.val h)
 ·simp only [V,Fintype.card_sum,Fintype.card_fin]
  omega
def delta {N:ℕ} (s:Fin N→ Fin N) (x:Fin N):ℤ:=(s x).val-x.val
def Y27 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (x:V N r):ℤ:=
 (label (next hN s x):ℤ)-label x
def zero {N r:ℕ} (hN:2*r+2≤ N):{x:Fin N // ¬marked r x}:=
 ⟨⟨0,by omega⟩,by dsimp [marked]; omega⟩
theorem z26 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hs:Injective s)
  (hp:∀ i,s (tail hN i)=head hN i) (x:Fin N) (hx:¬marked r x):
  (s x).val ≠ 0:=by
 intro h
 have he:s x=s (tail hN ⟨0,hr⟩):=by
  rw [hp]
  exact Fin.ext h
 exact hx ((hs he) ▸ z24 hN ⟨0,hr⟩)
theorem z15 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hs:Injective s)
  (hp:∀ i,s (tail hN i)=head hN i) (x:V N r):
  Y27 hN s x=afterB N r
   (raiseMax r (fun a:{x:Fin N // ¬marked r x}=> delta s a.val) (zero hN)) (arc x):=by
 rcases x with x | x
 ·by_cases hx:marked r x
  ·have hi:=(index x hx).isLt
   have hxi:=x.isLt
   have hx0:x.val ≠ 0:=by dsimp [marked] at hx; omega
   simp only [Y27,next,dif_pos hx,label,if_neg hx0,arc,afterB]
   norm_num
   dsimp [index] at*
   omega
  ·have hs0:=z26 hr hN s hs hp x hx
   by_cases hz:x.val=0
   ·have he:(⟨x,hx⟩:{x:Fin N // ¬marked r x})=zero hN:=
     Subtype.ext (Fin.ext hz)
    have hsval:=congrArg (fun a:{x:Fin N // ¬marked r x}=> (s a.val).val) he
    have hzero:(zero hN).val.val=0:=rfl
    change (s x).val=(s (zero hN).val).val at hsval
    simp [Y27,next,hx,arc,afterB,raiseMax,he,label,hs0,hz,delta] <;> omega
   ·have he:(⟨x,hx⟩:{x:Fin N // ¬marked r x}) ≠ zero hN:=by
     intro h
     apply hz
     have hh:=congrArg (fun a:{x:Fin N // ¬marked r x}=> a.val.val) h
     exact hh
    simp [Y27,next,hx,arc,afterB,raiseMax,he,label,hs0,hz,delta] <;> omega
 ·rcases x with i | i
  ·have hi:=i.isLt
   simp only [Y27,next,label,arc,afterB]
   norm_num
   omega
  ·have hi:=i.isLt
   by_cases hi0:i.val=0 <;>
    simp [Y27,next,hp,label,head,arc,afterB,hi0] <;> omega
theorem z17 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hs:Injective s)
  (hp:∀ i,s (tail hN i)=head hN i) (hd:Injective (delta s))
  (hb:∀ x,¬marked r x→-(N:ℤ)+r < delta s x∧delta s x < (N:ℤ)-r)
  (hm:∀ x,x.val ≠ 0→ delta s x < delta s (zero hN).val):
  Injective (Y27 hN s):=by
 have hi:Injective (fun a:{x:Fin N // ¬marked r x}=> delta s a.val):=
  fun a b h=> Subtype.ext (hd h)
 have hm':∀ a:{x:Fin N // ¬marked r x},a ≠ zero hN→
   delta s a.val < delta s (zero hN).val:=by
  intro a ha
  apply hm a.val
  intro hv
  exact ha (Subtype.ext (Fin.ext hv))
 have hn:=z7 hr hN _ hi (zero hN) hm' (fun a=> hb a.val a.property)
 intro x y h
 apply z10
 apply hn
 rw [←z15 hr hN s hs hp x,←z15 hr hN s hs hp y]
 exact h
theorem z18 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hs:Injective s):Bijective (next hN s):=by
 exact (Fintype.bijective_iff_injective_and_card _).2 ⟨z13 hN s hs,rfl⟩
theorem z19 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hs:Injective s)
  (hp:∀ i,s (tail hN i)=head hN i)
  (hb:∀ x,¬marked r x→-(N:ℤ)+r < delta s x∧delta s x < (N:ℤ)-r)
  (x:V N r) (hx:∀ i,x ≠ .inr (.inl i)):
  -((N:ℤ)+2*r) < Y27 hN s x∧Y27 hN s x < N:=by
 rw [z15 hr hN s hs hp]
 apply z6 hr hN _
  (z4 hr _ (zero hN) (fun a=> hb a.val a.property))
 intro i he
 exact hx i (z10 he)
theorem next_tail {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (i:Fin r):
  next hN s (.inl (tail hN i))=.inr (.inl i):=by
 have he:index (tail hN i) (z24 hN i)=i:=by
  apply Fin.ext
  have hi:=i.isLt
  dsimp [index,tail] <;> omega
 simp only [next,dif_pos (z24 hN i),he]
theorem z21 {N r:ℕ} (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (i:Fin r):
  next hN s (next hN s (next hN s (.inl (tail hN i))))=.inl (s (tail hN i)):=by
 rw [next_tail]
 rfl
theorem z22 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (x:Fin N) (hx:¬marked r x):next hN s (.inl x)=.inl (s x):=by
 exact dif_neg hx
theorem z23 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (i:Fin r):
  label (.inr (.inl i):V N r)=i.val+1∧
   label (next hN s (.inr (.inl i)))=N+2*r-1-i.val:=by
 exact ⟨rfl,rfl⟩
end C3.PB
namespace C3.G
abbrev Vert {q:ℕ} (L:Fin q→ℕ):=Σ i:Fin q,Fin (L i)
def Y6 {q:ℕ} (L:Fin q→ℕ) (r:ℕ) (i:Fin q):ℕ:=
 L i+if i.val< r then 2 else 0
abbrev Space {q:ℕ} (L:Fin q→ℕ) (r:ℕ):=Vert L ⊕ (Fin r ⊕ Fin r)
def owner {q r:ℕ} (hr:r≤ q) (i:Fin r):Fin q:=
 ⟨i.val,by have hi:=i.isLt;omega⟩
theorem vert_ext {q:ℕ} {L:Fin q→ℕ} (v w:Vert L)
  (hi:v.1=w.1) (hj:v.2.val=w.2.val):v=w:=by
 rcases v with ⟨i,j⟩
 rcases w with ⟨a,b⟩
 dsimp only at hi hj
 subst a
 have h:j=b:=Fin.ext hj
 subst b
 rfl
def forward {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q)
  (v:Vert (Y6 L r)):Space L r:=
 if hi:v.1.val< r then
  if h0:v.2.val=0 then .inr (.inl ⟨v.1.val,hi⟩)
  else if h1:v.2.val=1 then .inr (.inr ⟨v.1.val,hi⟩)
  else .inl ⟨v.1,⟨if v.2.val=L v.1+1 then 0 else v.2.val-1,by
   have hv:=v.2.isLt
   change v.2.val< L v.1+(if v.1.val< r then 2 else 0) at hv
   rw [if_pos hi] at hv
   split_ifs <;> omega⟩⟩
 else .inl ⟨v.1,⟨v.2.val,by
  have hv:=v.2.isLt
  change v.2.val< L v.1+(if v.1.val< r then 2 else 0) at hv
  rw [if_neg hi] at hv
  omega⟩⟩
def backward {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q):
  Space L r→ Vert (Y6 L r)
 | .inl v=>
   if hi:v.1.val< r then
    ⟨v.1,⟨if v.2.val=0 then L v.1+1 else v.2.val+1,by
     have hv:=v.2.isLt
     dsimp [Y6]
     rw [if_pos hi]
     split_ifs <;> omega⟩⟩
   else ⟨v.1,⟨v.2.val,by
    have hv:=v.2.isLt
    dsimp [Y6]
    rw [if_neg hi]
    omega⟩⟩
 | .inr (.inl i)=> ⟨owner hr i,⟨0,by
   have hi:=i.isLt
   dsimp [Y6,owner]
   rw [if_pos hi]
   omega⟩⟩
 | .inr (.inr i)=> ⟨owner hr i,⟨1,by
   have hi:=i.isLt
   dsimp [Y6,owner]
   rw [if_pos hi]
   omega⟩⟩
theorem z27 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q)
  (v:Vert (Y6 L r)):backward L hr (forward L hr v)=v:=by
 rcases v with ⟨i,j⟩
 have hj:=j.isLt
 change j.val< L i+(if i.val< r then 2 else 0) at hj
 by_cases hi:i.val< r
 ·rw [if_pos hi] at hj
  by_cases h0:j.val=0
  ·simp only [forward,dif_pos hi,dif_pos h0,backward]
   apply vert_ext
   ·rfl
   ·dsimp
    omega
  ·by_cases h1:j.val=1
   ·simp only [forward,dif_pos hi,dif_neg h0,dif_pos h1,backward]
    apply vert_ext
    ·rfl
    ·dsimp
     omega
   ·by_cases hl:j.val=L i+1
    ·simp only [forward,dif_pos hi,dif_neg h0,dif_neg h1,if_pos hl,backward]
     simp only [dif_pos hi,ite_true]
     apply vert_ext
     ·rfl
     ·dsimp
      omega
    ·have hsub:j.val-1≠0:=by omega
     simp only [forward,dif_pos hi,dif_neg h0,dif_neg h1,if_neg hl,backward]
     simp only [dif_pos hi,if_neg hsub]
     apply vert_ext
     ·rfl
     ·dsimp
      omega
 ·simp only [forward,dif_neg hi,backward,dif_neg hi]
theorem z28 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q)
  (v:Space L r):forward L hr (backward L hr v)=v:=by
 cases v with
 | inl v=>
  rcases v with ⟨i,j⟩
  have hj:=j.isLt
  by_cases hi:i.val< r
  ·by_cases h0:j.val=0
   ·have hL:0< L i:=by omega
    simp only [backward,dif_pos hi,if_pos h0]
    have ha:L i+1≠0:=by omega
    have hb:L i+1≠1:=by omega
    simp only [forward,dif_pos hi,dif_neg ha,dif_neg hb,ite_true]
    apply congrArg Sum.inl
    apply vert_ext
    ·rfl
    ·dsimp
     omega
   ·have ha:j.val+1≠0:=by omega
    have hb:j.val+1≠1:=by omega
    have hc:j.val+1≠L i+1:=by omega
    simp only [backward,dif_pos hi,if_neg h0]
    simp only [forward,dif_pos hi,dif_neg ha,dif_neg hb,if_neg hc]
    apply congrArg Sum.inl
    apply vert_ext
    ·rfl
    ·dsimp
  ·simp only [backward,dif_neg hi]
   simp only [forward,dif_neg hi]
 | inr v=>
  cases v with
  | inl i=>
   have hi:=i.isLt
   simp only [backward]
   simp only [forward,owner,dif_pos hi,dif_pos rfl]
  | inr i=>
   have hi:=i.isLt
   simp only [backward]
   simp only [forward,owner,dif_pos hi,dif_neg (by omega:(1:ℕ)≠0),dif_pos rfl]
def equivalence {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q):
  Vert (Y6 L r)≃ Space L r where
 toFun:=forward L hr
 invFun:=backward L hr
 left_inv:=z27 L hr
 right_inv:=z28 L hr
def rot {n:ℕ} (j:Fin n):Fin n:=
 ⟨if j.val+1< n then j.val+1 else 0,by
  have hj:=j.isLt
  split_ifs <;> omega⟩
theorem z29 {n:ℕ} (j:Fin n):rot j=finRotate n j:=by
 cases n with
 | zero=> exact Fin.elim0 j
 | succ n=>
  by_cases h:j.val< n
  ·have he:=finRotate_of_lt h
   have hj:j=⟨j.val,h.trans_le n.le_succ⟩:=rfl
   rw [hj,he]
   apply Fin.ext
   dsimp [rot]
   rw [if_pos (by omega)]
  ·have hj:j=Fin.last n:=Fin.ext (by have hb:=j.isLt; change j.val=n;omega)
   rw [hj,finRotate_last]
   apply Fin.ext
   dsimp [rot]
   rw [if_neg (by omega)]
def step {q:ℕ} {L:Fin q→ℕ} (v:Vert L):Vert L:=
 ⟨v.1,rot v.2⟩
theorem z30 {q:ℕ} (L:Fin q→ℕ):Injective (@step q L):=by
 intro v w he
 have hi:=congrArg (fun x:Vert L=>x.1) he
 change v.1=w.1 at hi
 rcases v with ⟨i,j⟩
 rcases w with ⟨a,b⟩
 dsimp only at hi
 subst a
 have hj:rot j=rot b:=by
  apply Fin.ext
  exact congrArg (fun x:Vert L=>x.2.val) he
 rw [z29,z29] at hj
 have hj':j=b:=(finRotate (L i)).injective hj
 subst b
 rfl
def topNext {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i):
  Space L r→ Space L r
 | .inl v=> if hi:v.1.val< r then
   if h0:v.2.val=0 then .inr (.inl ⟨v.1.val,hi⟩) else .inl (step v)
   else .inl (step v)
 | .inr (.inl i)=> .inr (.inr i)
 | .inr (.inr i)=> .inl ⟨owner hr i,⟨1,by have h:=hL (owner hr i);omega⟩⟩
theorem z31 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i)
  (v:Space L r):backward L hr (topNext L hr hL v)=step (backward L hr v):=by
 cases v with
 | inl v=>
  rcases v with ⟨i,j⟩
  have hj:=j.isLt
  have hLi:=hL i
  by_cases hi:i.val< r
  ·by_cases h0:j.val=0
   ·simp only [topNext,dif_pos hi,dif_pos h0]
    simp only [backward,dif_pos hi,if_pos h0]
    apply vert_ext
    ·rfl
    ·dsimp [step,rot,owner,Y6]
     split_ifs <;> omega
   ·simp only [topNext,dif_pos hi,dif_neg h0]
    change backward L hr (.inl ⟨i,rot j⟩)=step (backward L hr (.inl ⟨i,j⟩))
    simp only [backward,dif_pos hi,if_neg h0]
    apply vert_ext
    ·rfl
    ·dsimp [step,rot,Y6]
     split_ifs <;> first | contradiction | omega
  ·simp only [topNext,dif_neg hi]
   change backward L hr (.inl ⟨i,rot j⟩)=step (backward L hr (.inl ⟨i,j⟩))
   simp only [backward,dif_neg hi]
   apply vert_ext
   ·rfl
   ·dsimp [step,rot,Y6]
    split_ifs <;> omega
 | inr v=>
  cases v with
  | inl i=>
   have hi:=i.isLt
   simp only [topNext,backward]
   apply vert_ext
   ·rfl
   ·dsimp [step,rot,owner,Y6]
    split_ifs <;> omega
  | inr i=>
   have hi:=i.isLt
   have hLi:=hL (owner hr i)
   have ho:(owner hr i).val< r:=i.isLt
   simp only [topNext]
   simp only [backward,dif_pos ho]
   apply vert_ext
   ·rfl
   ·dsimp [step,rot,Y6,owner]
    dsimp [owner] at hLi
    split_ifs <;> omega
theorem z32 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i)
  (v:Vert (Y6 L r)):
  forward L hr (step v)=topNext L hr hL (forward L hr v):=by
 apply (equivalence L hr).symm.injective
 change backward L hr (forward L hr (step v))=
  backward L hr (topNext L hr hL (forward L hr v))
 rw [z27,z31,z27]
end C3.G
namespace C3.G
def Y3 {q:ℕ} (L:Fin q→ℕ) (hL:∀i,2≤ L i) (i:Fin q):Vert L:=
 ⟨i,⟨0,by have h:=hL i;omega⟩⟩
def Y18 {q:ℕ} (L:Fin q→ℕ) (hL:∀i,2≤ L i) (i:Fin q):Vert L:=
 ⟨i,⟨1,by have h:=hL i;omega⟩⟩
def isPort {q:ℕ} {L:Fin q→ℕ} (r:ℕ) (v:Vert L):Prop:=
 v.1.val< r∧v.2.val=0
def embed {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N):
  Space L r≃ PA.V N r:=
 Equiv.sumCongr f (Equiv.refl (Fin r⊕Fin r))
def Y2 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N) (x:Fin N):Fin N:=
 f (step (f.symm x))
def diff {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N) (v:Vert L):ℤ:=
 ((f (step v)).val:ℤ)-(f v).val
theorem z33 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N):
  Injective (Y2 f):=
 f.injective.comp ((z30 L).comp f.symm.injective)
theorem z34 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hd:Injective (diff f)):
  Injective (PA.delta (Y2 f)):=by
 intro x y he
 apply f.symm.injective
 apply hd
 simpa only [diff,PA.delta,Y2,Equiv.apply_symm_apply] using he
theorem step_zero {q:ℕ} (L:Fin q→ℕ) (hL:∀i,2≤ L i) (i:Fin q):
  step (Y3 L hL i)=Y18 L hL i:=by
 apply vert_ext
 ·rfl
 ·dsimp [step,rot,Y3,Y18]
  rw [if_pos (by have h:=hL i;omega)]
theorem z35 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i)
  (v:Vert L):PA.marked r (f v)↔isPort r v:=by
 constructor
 ·intro hm
  let i:=PA.index (f v) hm
  have hfe:f (Y3 L hL (owner hr i))=f v:=
   (hp i).trans (PA.index_low hm hN)
  have hv:=f.injective hfe
  rw [←hv]
  exact ⟨i.isLt,rfl⟩
 ·rintro ⟨hi,h0⟩
  let i:Fin r:=⟨v.1.val,hi⟩
  have hv:v=Y3 L hL (owner hr i):=vert_ext v _ rfl h0
  rw [hv,hp]
  exact PA.z11 hN i
theorem map_nextA {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i)
  (v:Space L r):
  embed f (topNext L hr hL v)=PA.next hN (Y2 f) (embed f v):=by
 cases v with
 | inl v=>
  by_cases hv:isPort r v
  ·let i:Fin r:=⟨v.1.val,hv.1⟩
   have he:v=Y3 L hL (owner hr i):=vert_ext v _ rfl hv.2
   rw [he]
   have hi:(owner hr i).val< r:=i.isLt
   dsimp only [Y3]
   simp only [topNext,dif_pos hi,dif_pos rfl]
   change Sum.inr (Sum.inl i)=PA.next hN (Y2 f)
    (.inl (f (Y3 L hL (owner hr i))))
   rw [hp,PA.next_low]
  ·have hm:¬PA.marked r (f v):=fun h=>hv ((z35 f hr hN hL hp v).1 h)
   have he:topNext L hr hL (.inl v)=.inl (step v):=by
    by_cases hi:v.1.val< r
    ·have h0:v.2.val≠0:=fun h=>hv ⟨hi,h⟩
     simp only [topNext,dif_pos hi,dif_neg h0]
    ·simp only [topNext,dif_neg hi]
   rw [he]
   change Sum.inl (f (step v))=PA.next hN (Y2 f) (.inl (f v))
   rw [PA.z22 hN _ _ hm]
   simp only [Y2,Equiv.symm_apply_apply]
 | inr v=>
  cases v with
  | inl i=> rfl
  | inr i=>
   change Sum.inl (f (Y18 L hL (owner hr i)))=
    Sum.inl (Y2 f (PA.low hN i))
   rw [←hp i]
   simp only [Y2,Equiv.symm_apply_apply,step_zero]
def Y15 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r):Vert (Y6 L r)≃ Fin (N+2*r):=
 ((equivalence L hr).trans (embed f)).trans
  (Equiv.ofBijective (PA.toFin hrp) (PA.z14 hrp))
theorem z36 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i)
  (v:Vert (Y6 L r)):
  diff (Y15 f hr hrp) v=
   PA.Y27 hN (Y2 f) (embed f (forward L hr v)):=by
 have he:embed f (forward L hr (step v))=
   PA.next hN (Y2 f) (embed f (forward L hr v)):=by
  rw [z32 L hr hL,map_nextA f hr hN hL hp]
 change (PA.label (embed f (forward L hr (step v))):ℤ)-
  PA.label (embed f (forward L hr v))=_
 rw [he]
 rfl
theorem z37 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i∧
   f (Y18 L hL (owner hr i))=PA.high hN i)
  (hd:Injective (diff f))
  (hb:∀v,¬isPort r v→ diff f v<(N:ℤ)-r):
  Injective (diff (Y15 f hr hrp)):=by
 have hpn:∀i,(Y2 f) (PA.low hN i)=PA.high hN i:=by
  intro i
  rw [←(hp i).1]
  simp only [Y2,Equiv.symm_apply_apply,step_zero,(hp i).2]
 have hbn:∀x,¬PA.marked r x→
   PA.delta (Y2 f) x<(N:ℤ)-r:=by
  intro x hx
  have hv:¬isPort r (f.symm x):=by
   intro hv
   have hm:PA.marked r (f (f.symm x)):=
    (z35 f hr hN hL (fun i=>(hp i).1) _).2 hv
   exact hx (by simpa only [Equiv.apply_symm_apply] using hm)
  simpa only [diff,PA.delta,Y2,Equiv.apply_symm_apply] using hb _ hv
 have hinj:=PA.z17 hrp hN (Y2 f) hpn
  (z34 f hd) hbn
 intro v w he
 rw [z36 f hr hrp hN hL (fun i=>(hp i).1),
  z36 f hr hrp hN hL (fun i=>(hp i).1)] at he
 have hh:=hinj he
 apply (equivalence L hr).injective
 exact (embed f).injective hh
end C3.G
namespace C3.G
theorem z38 {q r:ℕ} {L:Fin q→ℕ} (hL:∀i,2≤ L i):
  ∀i,2≤ Y6 L r i:=by
 intro i
 have h:=hL i
 dsimp [Y6]
 split_ifs <;> omega
theorem z39 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i) (i:Fin r):
  forward L hr (Y3 (Y6 L r) (z38 hL) (owner hr i))=
   .inr (.inl i):=by
 have hi:(owner hr i).val< r:=i.isLt
 dsimp only [Y3]
 simp only [forward,dif_pos hi,dif_pos rfl,dite_true]
 apply congrArg Sum.inr
 apply congrArg Sum.inl
 exact Fin.ext rfl
theorem z40 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i) (i:Fin r):
  forward L hr (Y18 (Y6 L r) (z38 hL) (owner hr i))=
   .inr (.inr i):=by
 have hi:(owner hr i).val< r:=i.isLt
 dsimp only [Y18]
 simp only [forward,dif_pos hi,dif_neg (by omega:(1:ℕ)≠0),dif_pos rfl,dite_true]
 apply congrArg Sum.inr
 apply congrArg Sum.inr
 exact Fin.ext rfl
theorem z41 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N) (hr:r≤ q)
  (v:Vert (Y6 L r)) (hv:¬isPort r v):
  ∀i:Fin r,embed f (forward L hr v)≠.inr (.inl i):=by
 intro i he
 have he':forward L hr v=.inr (.inl i):=(embed f).injective he
 have hb:=congrArg (backward L hr) he'
 rw [z27] at hb
 rw [hb] at hv
 exact hv ⟨i.isLt,rfl⟩
theorem z42 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
 (hr:r≤ q) (hrp:0< r) (v:Vert (Y6 L r)):
 (Y15 f hr hrp v).val=PA.label (embed f (forward L hr v)):=rfl
theorem z43 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hL:∀i,2≤ L i) (i:Fin r):
  (Y15 f hr hrp (Y3 (Y6 L r) (z38 hL) (owner hr i))).val=
   N+2*r-1-i.val∧
  (Y15 f hr hrp (Y18 (Y6 L r) (z38 hL) (owner hr i))).val=i.val:=by
 rw [z42,z42,z39 L hr hL i,z40 L hr hL i]
 exact ⟨rfl,rfl⟩
theorem z44 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i∧
   f (Y18 L hL (owner hr i))=PA.high hN i):
  ∀i,(Y2 f) (PA.low hN i)=PA.high hN i:=by
 intro i
 rw [←(hp i).1]
 simp only [Y2,Equiv.symm_apply_apply,step_zero,(hp i).2]
theorem z45 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i)
  (hb:∀v,¬isPort r v→ diff f v<(N:ℤ)-r):
  ∀x,¬PA.marked r x→ PA.delta (Y2 f) x<(N:ℤ)-r:=by
 intro x hx
 have hv:¬isPort r (f.symm x):=by
  intro hv
  have hm:PA.marked r (f (f.symm x)):=
   (z35 f hr hN hL hp _).2 hv
  exact hx (by simpa only [Equiv.apply_symm_apply] using hm)
 simpa only [diff,PA.delta,Y2,Equiv.apply_symm_apply] using hb _ hv
theorem z46 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i∧
   f (Y18 L hL (owner hr i))=PA.high hN i)
  (hb:∀v,¬isPort r v→ diff f v<(N:ℤ)-r)
  (v:Vert (Y6 L r)) (hv:¬isPort r v):
  -((N:ℤ)+r)< diff (Y15 f hr hrp) v∧
   diff (Y15 f hr hrp) v<(N:ℤ)+r:=by
 rw [z36 f hr hrp hN hL (fun i=>(hp i).1)]
 exact PA.z19 hrp hN _
  (z44 f hr hN hL hp) (z45 f hr hN hL (fun i=>(hp i).1) hb)
  _ (z41 f hr v hv)
theorem z47 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i∧
   f (Y18 L hL (owner hr i))=PA.high hN i)
  (hb:∀v,¬isPort r v→ diff f v<(N:ℤ)-r):
  ∀v w,(Y15 f hr hrp w).val=0→(Y15 f hr hrp v).val≠0→
   diff (Y15 f hr hrp) v< diff (Y15 f hr hrp) w:=by
 let i0:Fin r:=⟨0,hrp⟩
 let z:=Y18 (Y6 L r) (z38 hL) (owner hr i0)
 have hz:embed f (forward L hr z)=.inr (.inr i0):=by
  rw [z40 L hr hL i0]
  rfl
 have hzero:(Y15 f hr hrp z).val=0:=by
  rw [z42,hz]
  rfl
 intro v w hw hv
 have hwz:w=z:=(Y15 f hr hrp).injective (Fin.ext (hw.trans hzero.symm))
 rw [hwz]
 rw [z36 f hr hrp hN hL (fun i=>(hp i).1),
  z36 f hr hrp hN hL (fun i=>(hp i).1),hz]
 have hne:embed f (forward L hr v)≠.inr (.inr i0):=by
  intro he
  apply hv
  rw [z42,he]
  rfl
 have hmax:=PA.z20 hrp hN _
  (z44 f hr hN hL hp) (z45 f hr hN hL (fun i=>(hp i).1) hb) _ hne
 rw [(PA.zero_out hrp hN _ (z44 f hr hN hL hp)).2]
 exact hmax
end C3.G
namespace C3.G
theorem z48 {N r:ℕ} (hN:2*r+2≤ N) (x:Fin N) (hx:PB.marked r x):
  PB.tail hN (PB.index x hx)=x:=by
 apply Fin.ext
 have hb:=x.isLt
 dsimp [PB.tail,PB.index]
 omega
theorem z49 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i)
  (v:Vert L):PB.marked r (f v)↔isPort r v:=by
 constructor
 ·intro hm
  let i:=PB.index (f v) hm
  have hfe:f (Y3 L hL (owner hr i))=f v:=
   (hp i).trans (z48 hN (f v) hm)
  have hv:=f.injective hfe
  rw [←hv]
  exact ⟨i.isLt,rfl⟩
 ·rintro ⟨hi,h0⟩
  let i:Fin r:=⟨v.1.val,hi⟩
  have hv:v=Y3 L hL (owner hr i):=vert_ext v _ rfl h0
  rw [hv,hp]
  exact PB.z24 hN i
theorem map_nextB {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i)
  (v:Space L r):
  embed f (topNext L hr hL v)=PB.next hN (Y2 f) (embed f v):=by
 cases v with
 | inl v=>
  by_cases hv:isPort r v
  ·let i:Fin r:=⟨v.1.val,hv.1⟩
   have he:v=Y3 L hL (owner hr i):=vert_ext v _ rfl hv.2
   rw [he]
   have hi:(owner hr i).val< r:=i.isLt
   dsimp only [Y3]
   simp only [topNext,dif_pos hi,dif_pos rfl]
   change Sum.inr (Sum.inl i)=PB.next hN (Y2 f)
    (.inl (f (Y3 L hL (owner hr i))))
   rw [hp,PB.next_tail]
  ·have hm:¬PB.marked r (f v):=fun h=>hv ((z49 f hr hN hL hp v).1 h)
   have he:topNext L hr hL (.inl v)=.inl (step v):=by
    by_cases hi:v.1.val< r
    ·have h0:v.2.val≠0:=fun h=>hv ⟨hi,h⟩
     simp only [topNext,dif_pos hi,dif_neg h0]
    ·simp only [topNext,dif_neg hi]
   rw [he]
   change Sum.inl (f (step v))=PB.next hN (Y2 f) (.inl (f v))
   rw [PB.z22 hN _ _ hm]
   simp only [Y2,Equiv.symm_apply_apply]
 | inr v=>
  cases v with
  | inl i=> rfl
  | inr i=>
   change Sum.inl (f (Y18 L hL (owner hr i)))=
    Sum.inl (Y2 f (PB.tail hN i))
   rw [←hp i]
   simp only [Y2,Equiv.symm_apply_apply,step_zero]
def grownLabelB {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N):Vert (Y6 L r)≃ Fin (N+2*r):=
 ((equivalence L hr).trans (embed f)).trans
  (Equiv.ofBijective (PB.toFin hrp) (PB.z14 hrp hN))
theorem z50 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
 (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (v:Vert (Y6 L r)):
 (grownLabelB f hr hrp hN v).val=PB.label (embed f (forward L hr v)):=rfl
theorem z51 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i)
  (v:Vert (Y6 L r)):
  diff (grownLabelB f hr hrp hN) v=
   PB.Y27 hN (Y2 f) (embed f (forward L hr v)):=by
 have he:embed f (forward L hr (step v))=
   PB.next hN (Y2 f) (embed f (forward L hr v)):=by
  rw [z32 L hr hL,map_nextB f hr hN hL hp]
 change (PB.label (embed f (forward L hr (step v))):ℤ)-
  PB.label (embed f (forward L hr v))=_
 rw [he]
 rfl
theorem z52 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i∧
   f (Y18 L hL (owner hr i))=PB.head hN i):
  ∀i,(Y2 f) (PB.tail hN i)=PB.head hN i:=by
 intro i
 rw [←(hp i).1]
 simp only [Y2,Equiv.symm_apply_apply,step_zero,(hp i).2]
theorem z53 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i)
  (hb:∀v,¬isPort r v→-(N:ℤ)+r< diff f v∧diff f v<(N:ℤ)-r):
  ∀x,¬PB.marked r x→
   -(N:ℤ)+r< PB.delta (Y2 f) x∧
    PB.delta (Y2 f) x<(N:ℤ)-r:=by
 intro x hx
 have hv:¬isPort r (f.symm x):=by
  intro hv
  have hm:PB.marked r (f (f.symm x)):=
   (z49 f hr hN hL hp _).2 hv
  exact hx (by simpa only [Equiv.apply_symm_apply] using hm)
 simpa only [diff,PB.delta,Y2,Equiv.apply_symm_apply] using hb _ hv
theorem z54 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hN:2*r+2≤ N)
  (hm:∀v w,(f w).val=0→(f v).val≠0→ diff f v< diff f w):
  ∀x,x.val≠0→ PB.delta (Y2 f) x<
   PB.delta (Y2 f) (PB.zero hN).val:=by
 intro x hx
 have h0:(f (f.symm (PB.zero hN).val)).val=0:=by
  rw [Equiv.apply_symm_apply]
  rfl
 have hv:(f (f.symm x)).val≠0:=by simpa only [Equiv.apply_symm_apply] using hx
 simpa only [diff,PB.delta,Y2,Equiv.apply_symm_apply] using hm _ _ h0 hv
theorem z55 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i∧
   f (Y18 L hL (owner hr i))=PB.head hN i)
  (hd:Injective (diff f))
  (hb:∀v,¬isPort r v→-(N:ℤ)+r< diff f v∧diff f v<(N:ℤ)-r)
  (hm:∀v w,(f w).val=0→(f v).val≠0→ diff f v< diff f w):
  Injective (diff (grownLabelB f hr hrp hN)):=by
 have hinj:=PB.z17 hrp hN (Y2 f)
  (z33 f) (z52 f hr hN hL hp)
  (z34 f hd) (z53 f hr hN hL (fun i=>(hp i).1) hb)
  (z54 f hN hm)
 intro v w he
 rw [z51 f hr hrp hN hL (fun i=>(hp i).1),
  z51 f hr hrp hN hL (fun i=>(hp i).1)] at he
 have hh:=hinj he
 apply (equivalence L hr).injective
 exact (embed f).injective hh
theorem z56 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i) (i:Fin r):
  (grownLabelB f hr hrp hN (Y3 (Y6 L r) (z38 hL) (owner hr i))).val=
   i.val+1∧
  (grownLabelB f hr hrp hN (Y18 (Y6 L r) (z38 hL) (owner hr i))).val=
   N+2*r-1-i.val:=by
 rw [z50,z50,z39 L hr hL i,z40 L hr hL i]
 exact ⟨rfl,rfl⟩
theorem z57 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i∧
   f (Y18 L hL (owner hr i))=PB.head hN i)
  (hb:∀v,¬isPort r v→-(N:ℤ)+r< diff f v∧diff f v<(N:ℤ)-r)
  (v:Vert (Y6 L r)) (hv:¬isPort r v):
  diff (grownLabelB f hr hrp hN) v<(N:ℤ)+r:=by
 rw [z51 f hr hrp hN hL (fun i=>(hp i).1)]
 have hb':=PB.z19 hrp hN _
  (z33 f) (z52 f hr hN hL hp)
  (z53 f hr hN hL (fun i=>(hp i).1) hb) _ (z41 f hr v hv)
 omega
end C3.G
namespace C3.G
structure Y37 {q:ℕ} (L:Fin q→ℕ) (N R:ℕ) where
 hL:∀i,2≤ L i
 active:R≤ q
 room:2*R+2≤ N
 f:Vert L≃ Fin N
 inj:Injective (diff f)
 ports:∀i:Fin R,
  (f (Y3 L hL (owner active i))).val=i.val+1∧
  (f (Y18 L hL (owner active i))).val=N-1-i.val
 bound:∀v,¬isPort R v→ diff f v<(N:ℤ)-R
structure Y38 {q:ℕ} (L:Fin q→ℕ) (N R:ℕ) where
 hL:∀i,2≤ L i
 active:R≤ q
 room:2*R+2≤ N
 f:Vert L≃ Fin N
 inj:Injective (diff f)
 ports:∀i:Fin R,
  (f (Y3 L hL (owner active i))).val=N-1-i.val∧
  (f (Y18 L hL (owner active i))).val=i.val
 bound:∀v,¬isPort R v→-(N:ℤ)+R< diff f v∧diff f v<(N:ℤ)-R
 maximum:∀v w,(f w).val=0→(f v).val≠0→ diff f v< diff f w
theorem Y37.port_eq {q N R:ℕ} {L:Fin q→ℕ} (st:Y37 L N R):
  ∀i:Fin R,st.f (Y3 L st.hL (owner st.active i))=PA.low st.room i∧
   st.f (Y18 L st.hL (owner st.active i))=PA.high st.room i:=by
 intro i
 exact ⟨Fin.ext (st.ports i).1,Fin.ext (st.ports i).2⟩
theorem Y38.port_eq {q N R:ℕ} {L:Fin q→ℕ} (st:Y38 L N R):
  ∀i:Fin R,st.f (Y3 L st.hL (owner st.active i))=PB.tail st.room i∧
   st.f (Y18 L st.hL (owner st.active i))=PB.head st.room i:=by
 intro i
 exact ⟨Fin.ext (st.ports i).1,Fin.ext (st.ports i).2⟩
def Y37.shrink {q N R r:ℕ} {L:Fin q→ℕ} (st:Y37 L N R) (hr:r≤ R):
  Y37 L N r where
 hL:=st.hL
 active:=Nat.le_trans hr st.active
 room:=by have h:=st.room;omega
 f:=st.f
 inj:=st.inj
 ports:=by
  intro i
  have hi:=i.isLt
  let j:Fin R:=⟨i.val,by omega⟩
  exact st.ports j
 bound:=by
  intro v hv
  by_cases hR:isPort R v
  ·let i:Fin R:=⟨v.1.val,hR.1⟩
   have he:v=Y3 L st.hL (owner st.active i):=vert_ext v _ rfl hR.2
   have hi:=i.isLt
   have his:r≤ i.val:=by
    dsimp [i]
    dsimp [isPort] at hv hR
    omega
   rw [he]
   have hp:=st.ports i
   change ((st.f (step (Y3 L st.hL (owner st.active i)))).val:ℤ)-
    (st.f (Y3 L st.hL (owner st.active i))).val<(N:ℤ)-r
   rw [step_zero,hp.1,hp.2]
   have hroom:=st.room
   omega
  ·have hb:=st.bound v hR
   omega
def Y38.shrink {q N R r:ℕ} {L:Fin q→ℕ} (st:Y38 L N R) (hr:r≤ R):
  Y38 L N r where
 hL:=st.hL
 active:=Nat.le_trans hr st.active
 room:=by have h:=st.room;omega
 f:=st.f
 inj:=st.inj
 ports:=by
  intro i
  have hi:=i.isLt
  let j:Fin R:=⟨i.val,by omega⟩
  exact st.ports j
 bound:=by
  intro v hv
  by_cases hR:isPort R v
  ·let i:Fin R:=⟨v.1.val,hR.1⟩
   have he:v=Y3 L st.hL (owner st.active i):=vert_ext v _ rfl hR.2
   have hi:=i.isLt
   have his:r≤ i.val:=by
    dsimp [i]
    dsimp [isPort] at hv hR
    omega
   rw [he]
   have hp:=st.ports i
   change -(N:ℤ)+r<((st.f (step (Y3 L st.hL (owner st.active i)))).val:ℤ)-
    (st.f (Y3 L st.hL (owner st.active i))).val∧
    ((st.f (step (Y3 L st.hL (owner st.active i)))).val:ℤ)-
    (st.f (Y3 L st.hL (owner st.active i))).val<(N:ℤ)-r
   rw [step_zero,hp.1,hp.2]
   have hroom:=st.room
   omega
  ·have hb:=st.bound v hR
   omega
 maximum:=st.maximum
def Y37.grow {q N R:ℕ} {L:Fin q→ℕ} (st:Y37 L N R) (hrp:0< R):
  Y38 (Y6 L R) (N+2*R) R where
 hL:=z38 st.hL
 active:=st.active
 room:=by have h:=st.room;omega
 f:=Y15 st.f st.active hrp
 inj:=z37 st.f st.active hrp st.room st.hL st.port_eq st.inj st.bound
 ports:=z43 st.f st.active hrp st.hL
 bound:=by
  intro v hv
  have hb:=z46 st.f st.active hrp st.room st.hL st.port_eq st.bound v hv
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 maximum:=z47 st.f st.active hrp st.room st.hL st.port_eq st.bound
def Y38.grow {q N R:ℕ} {L:Fin q→ℕ} (st:Y38 L N R) (hrp:0< R):
  Y37 (Y6 L R) (N+2*R) R where
 hL:=z38 st.hL
 active:=st.active
 room:=by have h:=st.room;omega
 f:=grownLabelB st.f st.active hrp st.room
 inj:=z55 st.f st.active hrp st.room st.hL st.port_eq st.inj st.bound st.maximum
 ports:=z56 st.f st.active hrp st.room st.hL
 bound:=by
  intro v hv
  have hb:=z57 st.f st.active hrp st.room st.hL st.port_eq st.bound v hv
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
def EitherState {q:ℕ} (L:Fin q→ℕ) (N R:ℕ):Prop:=
 Nonempty (Y37 L N R)∨Nonempty (Y38 L N R)
theorem EitherState.grow {q N R r:ℕ} {L:Fin q→ℕ} (hs:EitherState L N R)
  (hr:r≤ R) (hrp:0< r):EitherState (Y6 L r) (N+2*r) r:=by
 change Nonempty (Y37 L N R)∨Nonempty (Y38 L N R) at hs
 rcases hs with hA|hB
 ·rcases hA with ⟨st⟩
  exact Or.inr ⟨(st.shrink hr).grow hrp⟩
 ·rcases hB with ⟨st⟩
  exact Or.inl ⟨(st.shrink hr).grow hrp⟩
theorem EitherState.label {q N R:ℕ} {L:Fin q→ℕ} (hs:EitherState L N R):
  ∃f:Vert L≃ Fin N,Injective (diff f):=by
 change Nonempty (Y37 L N R)∨Nonempty (Y38 L N R) at hs
 rcases hs with hA|hB
 ·rcases hA with ⟨st⟩
  exact ⟨st.f,st.inj⟩
 ·rcases hB with ⟨st⟩
  exact ⟨st.f,st.inj⟩
end C3.G
namespace C3.G
def Terminal {q:ℕ} (H:Fin q→ℕ) (n:ℕ):Prop:=
 ∀i,n≤ i.val→ H i=0
theorem z58 {q:ℕ} (H:Fin q→ℕ):∃n,Terminal H n:=by
 refine ⟨q,?_⟩
 intro i hi
 have hb:=i.isLt
 omega
def activeLength {q:ℕ} (H:Fin q→ℕ):ℕ:=by
 classical
 exact Nat.find (z58 H)
theorem z59 {q:ℕ} (H:Fin q→ℕ) (n:ℕ) (hn:Terminal H n):
  activeLength H≤ n:=by
 classical
 exact Nat.find_min' (z58 H) hn
theorem z60 {q:ℕ} (H:Fin q→ℕ):Terminal H (activeLength H):=by
 classical
 exact Nat.find_spec (z58 H)
theorem z61 {q:ℕ} (H:Fin q→ℕ)
  (hmono:∀i j,i.val≤ j.val→ H j≤ H i) (i:Fin q) (hi:i.val< activeLength H):
  0< H i:=by
 by_contra hn
 have h0:H i=0:=by omega
 have ht:Terminal H i.val:=by
  intro j hj
  have hm:=hmono i j hj
  omega
 have hle:=z59 H i.val ht
 omega
theorem z62 (m:ℕ):∀ {q N R:ℕ} {L:Fin q→ℕ} (H:Fin q→ℕ),
  (∀i j,i.val≤ j.val→ H j≤ H i)→(∀i,H i≤ m)→
  EitherState L N R→ Terminal H R→
  ∃K,∃f:Vert (fun i=>L i+2*H i)≃ Fin K,Injective (diff f):=by
 induction m with
 | zero=>
  intro q N R L H hmono hM hs hR
  have hfun:(fun i=>L i+2*H i)=L:=by
   funext i
   have h:=hM i
   have h0:H i=0:=by omega
   simp only [h0,Nat.mul_zero,Nat.add_zero]
  rw [hfun]
  rcases hs.label with ⟨f,hf⟩
  exact ⟨N,f,hf⟩
 | succ m ih=>
  intro q N R L H hmono hM hs hR
  let r:=activeLength H
  have hrr:r≤ R:=z59 H R hR
  by_cases hr0:r=0
  ·have hfun:(fun i=>L i+2*H i)=L:=by
    funext i
    have h0:H i=0:=(z60 H) i (by change r≤ i.val;omega)
    simp only [h0,Nat.mul_zero,Nat.add_zero]
   rw [hfun]
   rcases hs.label with ⟨f,hf⟩
   exact ⟨N,f,hf⟩
  ·have hrp:0< r:=by omega
   let H':Fin q→ℕ:=fun i=>H i-1
   have hmono':∀i j,i.val≤ j.val→ H' j≤ H' i:=by
    intro i j hij
    exact Nat.sub_le_sub_right (hmono i j hij) 1
   have hM':∀i,H' i≤ m:=by
    intro i
    have h:=hM i
    dsimp [H']
    omega
   have ht:Terminal H' r:=by
    intro i hi
    have h0:H i=0:=(z60 H) i hi
    simp only [H',h0,Nat.zero_sub]
   have result:=ih H' hmono' hM' (hs.grow hrr hrp) ht
   have hfun:(fun i=>Y6 L r i+2*H' i)=(fun i=>L i+2*H i):=by
    funext i
    by_cases hi:i.val< r
    ·have hp:0< H i:=z61 H hmono i hi
     dsimp [Y6,H']
     rw [if_pos hi]
     omega
    ·have h0:H i=0:=(z60 H) i (by omega)
     dsimp [Y6,H']
     rw [if_neg hi]
     omega
   rw [hfun] at result
   exact result
end C3.G
namespace C3.B
def Y0 {α:Type*} (G:ℕ) (d:α→ℤ):Prop:=
 ∀x,0≤ d x∨d x≤-(G:ℤ)
theorem z63 {α:Type*} {N r G:ℕ}
  (hN:2*r+2≤ N) (hG:G≤ N) (d:α→ℤ) (hg:Y0 G d):
  Y0 G (afterA N r d):=by
 intro x
 cases x with
 | inl a=> exact hg a
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t <;> norm_num [afterA] <;> omega
theorem z64 {α:Type*} {N r G:ℕ}
  (hN:2*r+2≤ N) (hG:G+r≤ N) (d:α→ℤ) (hg:Y0 G d):
  Y0 G (afterB N r d):=by
 intro x
 cases x with
 | inl a=> exact hg a
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  by_cases hz:i.val=0 <;> fin_cases t <;> norm_num [afterB,hz] <;> omega
theorem z65 {α:Type*} [DecidableEq α] {r G:ℕ}
  (d:α→ℤ) (a:α) (hg:Y0 G d) (ha:0≤ d a):
  Y0 G (raiseMax r d a):=by
 intro x
 by_cases hx:x=a
 ·left
  simp only [raiseMax,if_pos hx]
  subst x
  omega
 ·simpa only [raiseMax,if_neg hx] using hg x
end C3.B
namespace C3.G
open C3.B
theorem Y37.z66 {q N R G:ℕ} {L:Fin q→ℕ}
  (st:Y37 L N R) (hrp:0< R) (hG:G+R≤ N)
  (hg:Y0 G (diff st.f)):
  Y0 G (diff (st.grow hrp).f):=by
 intro v
 change 0≤ diff (Y15 st.f st.active hrp) v∨
  diff (Y15 st.f st.active hrp) v≤-(G:ℤ)
 rw [z36 st.f st.active hrp st.room st.hL (fun i=>(st.port_eq i).1)]
 rw [PA.z15 st.room (Y2 st.f)
  (z44 st.f st.active st.room st.hL st.port_eq)]
 apply z63 st.room (by omega)
 intro x
 simpa only [PA.delta,Y2,diff,Equiv.apply_symm_apply] using
  hg (st.f.symm x.val)
theorem Y38.z66 {q N R G:ℕ} {L:Fin q→ℕ}
  (st:Y38 L N R) (hrp:0< R) (hG:G+R≤ N)
  (hg:Y0 G (diff st.f)):
  Y0 G (diff (st.grow hrp).f):=by
 intro v
 change 0≤ diff (grownLabelB st.f st.active hrp st.room) v∨
  diff (grownLabelB st.f st.active hrp st.room) v≤-(G:ℤ)
 rw [z51 st.f st.active hrp st.room st.hL (fun i=>(st.port_eq i).1)]
 rw [PB.z15 hrp st.room (Y2 st.f)
  (z33 st.f) (z52 st.f st.active st.room st.hL st.port_eq)]
 apply z64 st.room hG
 apply z65
 ·intro x
  simpa only [PB.delta,Y2,diff,Equiv.apply_symm_apply] using
   hg (st.f.symm x.val)
 ·change 0≤((Y2 st.f (PB.zero st.room).val).val:ℤ)-0
  omega
def GapEither (G:ℕ) {q:ℕ} (L:Fin q→ℕ) (N R:ℕ):Prop:=
 G+R≤ N∧((∃st:Y37 L N R,Y0 G (diff st.f))∨
  (∃st:Y38 L N R,Y0 G (diff st.f)))
theorem GapEither.grow {q N R r G:ℕ} {L:Fin q→ℕ}
  (hs:GapEither G L N R) (hr:r≤ R) (hrp:0< r):
  GapEither G (Y6 L r) (N+2*r) r:=by
 obtain ⟨hG,hst⟩:=hs
 refine ⟨by omega,?_⟩
 rcases hst with ⟨st,hg⟩|⟨st,hg⟩
 ·right
  exact ⟨(st.shrink hr).grow hrp,
   Y37.z66 (st.shrink hr) hrp (by omega) hg⟩
 ·left
  exact ⟨(st.shrink hr).grow hrp,
   Y38.z66 (st.shrink hr) hrp (by omega) hg⟩
theorem GapEither.label {q N R G:ℕ} {L:Fin q→ℕ}
  (hs:GapEither G L N R):
  ∃f:Vert L≃ Fin N,Injective (diff f)∧Y0 G (diff f):=by
 rcases hs.2 with ⟨st,hg⟩|⟨st,hg⟩
 ·exact ⟨st.f,st.inj,hg⟩
 ·exact ⟨st.f,st.inj,hg⟩
theorem z67 (m:ℕ):∀ {q N R G:ℕ} {L:Fin q→ℕ}
  (H:Fin q→ℕ),(∀i j,i.val≤ j.val→ H j≤ H i)→(∀i,H i≤ m)→
  GapEither G L N R→ Terminal H R→
  ∃K,∃f:Vert (fun i=>L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y0 G (diff f):=by
 induction m with
 | zero=>
  intro q N R G L H hmono hM hs hR
  have hfun:(fun i=>L i+2*H i)=L:=by
   funext i
   have h:=hM i
   have h0:H i=0:=by omega
   simp only [h0,Nat.mul_zero,Nat.add_zero]
  rw [hfun]
  rcases hs.label with ⟨f,hf⟩
  exact ⟨N,f,hf⟩
 | succ m ih=>
  intro q N R G L H hmono hM hs hR
  let r:=activeLength H
  have hrr:r≤ R:=z59 H R hR
  by_cases hr0:r=0
  ·have hfun:(fun i=>L i+2*H i)=L:=by
    funext i
    have h0:H i=0:=(z60 H) i (by change r≤ i.val;omega)
    simp only [h0,Nat.mul_zero,Nat.add_zero]
   rw [hfun]
   rcases hs.label with ⟨f,hf⟩
   exact ⟨N,f,hf⟩
  ·have hrp:0< r:=by omega
   let H':Fin q→ℕ:=fun i=>H i-1
   have hmono':∀i j,i.val≤ j.val→ H' j≤ H' i:=by
    intro i j hij
    exact Nat.sub_le_sub_right (hmono i j hij) 1
   have hM':∀i,H' i≤ m:=by
    intro i
    have h:=hM i
    dsimp [H']
    omega
   have ht:Terminal H' r:=by
    intro i hi
    have h0:H i=0:=(z60 H) i hi
    simp only [H',h0,Nat.zero_sub]
   have result:=ih H' hmono' hM' (hs.grow hrr hrp) ht
   have hfun:(fun i=>Y6 L r i+2*H' i)=(fun i=>L i+2*H i):=by
    funext i
    by_cases hi:i.val< r
    ·have hp:0< H i:=z61 H hmono i hi
     dsimp [Y6,H']
     rw [if_pos hi]
     omega
    ·have h0:H i=0:=(z60 H) i (by omega)
     dsimp [Y6,H']
     rw [if_neg hi]
     omega
   rw [hfun] at result
   exact result
end C3.G
namespace C3.B
def SignedGap {α:Type*}(G:ℕ)(d:α→ℤ):Prop:=∀x,d x≤-(G:ℤ)∨(G:ℤ)≤ d x
end C3.B
namespace C3.B
def Y1 {α:Type*} (G:ℕ) (d:α→ℤ):Prop:=
 ∀x,d x≤0∨(G:ℤ)≤ d x
theorem z68 {α:Type*} {N r G:ℕ}
  (hN:2*r+2≤ N) (hG:G+r≤ N) (d:α→ℤ) (hg:Y1 G d):
  Y1 G (afterA N r d):=by
 intro x
 cases x with
 | inl a=> exact hg a
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t <;> norm_num [afterA] <;> omega
theorem z69 {α:Type*} {N r G:ℕ}
  (hN:2*r+2≤ N) (hG:G+r≤ N) (d:α→ℤ) (hg:Y1 G d):
  Y1 G (afterB N r d):=by
 intro x
 cases x with
 | inl a=> exact hg a
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  by_cases hz:i.val=0 <;> fin_cases t <;> norm_num [afterB,hz] <;> omega
theorem z70 {α:Type*} [DecidableEq α] {r G:ℕ}
  (d:α→ℤ) (a:α) (hg:Y1 G d) (ha:0< d a):
  Y1 G (raiseMax r d a):=by
 intro x
 by_cases hx:x=a
 ·subst x
  have h:=hg a
  right
  simp only [raiseMax,if_pos rfl]
  omega
 ·simpa only [raiseMax,if_neg hx] using hg x
end C3.B
namespace C3.G
open C3.B
theorem z71 {q:ℕ} {L:Fin q→ℕ} (hL:∀i,2≤ L i) (v:Vert L):step v≠v:=by
 intro he
 have hv:=congrArg (fun w:Vert L=>w.2.val) he
 change (rot v.2).val=v.2.val at hv
 have hi:=v.2.isLt
 have hl:=hL v.1
 dsimp [rot] at hv
 split_ifs at hv <;> omega
theorem z72 {q N:ℕ} {L:Fin q→ℕ}
  (e:Vert L≃ Fin N) (hL:∀i,2≤ L i) (z:Fin N) (hz:z.val=0):
  0<((Y2 e z).val:ℤ)-z.val:=by
 have hn:(Y2 e z).val≠0:=by
  intro h0
  have he:Y2 e z=z:=Fin.ext (by omega)
  have hv:step (e.symm z)=e.symm z:=by
   apply e.injective
   simpa only [Y2,Equiv.apply_symm_apply] using he
  exact z71 hL (e.symm z) hv
 omega
theorem Y37.z73 {q N R G:ℕ} {L:Fin q→ℕ}
  (st:Y37 L N R) (hrp:0< R) (hG:G+R≤ N)
  (hg:Y1 G (diff st.f)):
  Y1 G (diff (st.grow hrp).f):=by
 intro v
 change diff (Y15 st.f st.active hrp) v≤0∨
  (G:ℤ)≤ diff (Y15 st.f st.active hrp) v
 rw [z36 st.f st.active hrp st.room st.hL (fun i=>(st.port_eq i).1)]
 rw [PA.z15 st.room (Y2 st.f)
  (z44 st.f st.active st.room st.hL st.port_eq)]
 apply z68 st.room hG
 intro x
 simpa only [PA.delta,Y2,diff,Equiv.apply_symm_apply] using
  hg (st.f.symm x.val)
theorem Y38.z73 {q N R G:ℕ} {L:Fin q→ℕ}
  (st:Y38 L N R) (hrp:0< R) (hG:G+R≤ N)
  (hg:Y1 G (diff st.f)):
  Y1 G (diff (st.grow hrp).f):=by
 intro v
 change diff (grownLabelB st.f st.active hrp st.room) v≤0∨
  (G:ℤ)≤ diff (grownLabelB st.f st.active hrp st.room) v
 rw [z51 st.f st.active hrp st.room st.hL (fun i=>(st.port_eq i).1)]
 rw [PB.z15 hrp st.room (Y2 st.f)
  (z33 st.f) (z52 st.f st.active st.room st.hL st.port_eq)]
 apply z69 st.room hG
 apply z70
 ·intro x
  simpa only [PB.delta,Y2,diff,Equiv.apply_symm_apply] using
   hg (st.f.symm x.val)
 ·change 0<((Y2 st.f (PB.zero st.room).val).val:ℤ)-0
  exact z72 st.f st.hL (PB.zero st.room) rfl
def PositiveEither (G:ℕ) {q:ℕ} (L:Fin q→ℕ) (N R:ℕ):Prop:=
 G+R≤ N∧((∃st:Y37 L N R,Y1 G (diff st.f))∨
  (∃st:Y38 L N R,Y1 G (diff st.f)))
theorem PositiveEither.grow {q N R r G:ℕ} {L:Fin q→ℕ}
  (hs:PositiveEither G L N R) (hr:r≤ R) (hrp:0< r):
  PositiveEither G (Y6 L r) (N+2*r) r:=by
 obtain ⟨hG,hst⟩:=hs
 refine ⟨by omega,?_⟩
 rcases hst with ⟨st,hg⟩|⟨st,hg⟩
 ·right
  exact ⟨(st.shrink hr).grow hrp,
   Y37.z73 (st.shrink hr) hrp (by omega) hg⟩
 ·left
  exact ⟨(st.shrink hr).grow hrp,
   Y38.z73 (st.shrink hr) hrp (by omega) hg⟩
theorem PositiveEither.label {q N R G:ℕ} {L:Fin q→ℕ}
  (hs:PositiveEither G L N R):
  ∃f:Vert L≃ Fin N,Injective (diff f)∧Y1 G (diff f):=by
 rcases hs.2 with ⟨st,hg⟩|⟨st,hg⟩
 ·exact ⟨st.f,st.inj,hg⟩
 ·exact ⟨st.f,st.inj,hg⟩
theorem z74 (m:ℕ):∀ {q N R G:ℕ} {L:Fin q→ℕ}
  (H:Fin q→ℕ),(∀i j,i.val≤ j.val→ H j≤ H i)→(∀i,H i≤ m)→
  PositiveEither G L N R→ Terminal H R→
  ∃K,∃f:Vert (fun i=>L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y1 G (diff f):=by
 induction m with
 | zero=>
  intro q N R G L H hmono hM hs hR
  have hfun:(fun i=>L i+2*H i)=L:=by
   funext i
   have h:=hM i
   have h0:H i=0:=by omega
   simp only [h0,Nat.mul_zero,Nat.add_zero]
  rw [hfun]
  rcases hs.label with ⟨f,hf⟩
  exact ⟨N,f,hf⟩
 | succ m ih=>
  intro q N R G L H hmono hM hs hR
  let r:=activeLength H
  have hrr:r≤ R:=z59 H R hR
  by_cases hr0:r=0
  ·have hfun:(fun i=>L i+2*H i)=L:=by
    funext i
    have h0:H i=0:=(z60 H) i (by change r≤ i.val;omega)
    simp only [h0,Nat.mul_zero,Nat.add_zero]
   rw [hfun]
   rcases hs.label with ⟨f,hf⟩
   exact ⟨N,f,hf⟩
  ·have hrp:0< r:=by omega
   let H':Fin q→ℕ:=fun i=>H i-1
   have hmono':∀i j,i.val≤ j.val→ H' j≤ H' i:=by
    intro i j hij
    exact Nat.sub_le_sub_right (hmono i j hij) 1
   have hM':∀i,H' i≤ m:=by
    intro i
    have h:=hM i
    dsimp [H']
    omega
   have ht:Terminal H' r:=by
    intro i hi
    have h0:H i=0:=(z60 H) i hi
    simp only [H',h0,Nat.zero_sub]
   have result:=ih H' hmono' hM' (hs.grow hrr hrp) ht
   have hfun:(fun i=>Y6 L r i+2*H' i)=(fun i=>L i+2*H i):=by
    funext i
    by_cases hi:i.val< r
    ·have hp:0< H i:=z61 H hmono i hi
     dsimp [Y6,H']
     rw [if_pos hi]
     omega
    ·have h0:H i=0:=(z60 H) i (by omega)
     dsimp [Y6,H']
     rw [if_neg hi]
     omega
   rw [hfun] at result
   exact result
end C3.G
namespace C3.G
open C3.B
def reflectedLabel {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N):Vert L≃ Fin N:=
 f.trans Fin.revPerm
theorem z75 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N) (v:Vert L):
  diff (reflectedLabel f) v=-diff f v:=by
 have hi:=(f v).isLt
 have hj:=(f (step v)).isLt
 change (((f (step v)).rev).val:ℤ)-((f v).rev).val=-diff f v
 rw [Fin.val_rev,Fin.val_rev]
 dsimp [diff]
 omega
theorem z76 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hd:Injective (diff f)):
  Injective (diff (reflectedLabel f)):=by
 intro v w he
 apply hd
 rw [z75,z75] at he
 omega
theorem z77 {q N G:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hg:Y1 G (diff f)):
  Y0 G (diff (reflectedLabel f)):=by
 intro v
 rw [z75]
 have hx:=hg v
 omega
theorem z78 {q N G:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hg:Y0 G (diff f)):
  Y1 G (diff (reflectedLabel f)):=by
 intro v
 rw [z75]
 have hx:=hg v
 omega
end C3.G
namespace C3.BalancedShell
abbrev T (h:ℕ):=2*h+1
def perm (h:ℕ) (i:Fin (T h)):Fin (T h):=
 ⟨if i.val%2=0 then 2*h-i.val/2 else h-1-i.val/2,by
  have hi:=i.isLt
  dsimp [T] at hi ⊢
  split_ifs <;> omega⟩
theorem z79 (h:ℕ):Injective (perm h):=by
 intro i j he
 have hi:=i.isLt
 have hj:=j.isLt
 have hv:=congrArg Fin.val he
 apply Fin.ext
 dsimp [perm,T] at hv hi hj
 split_ifs at hv <;> omega
def diag (h:ℕ) (i:Fin (T h)):ℤ:=(perm h i).val-(i.val:ℤ)
def sum (h:ℕ) (i:Fin (T h)):ℤ:=(perm h i).val+(i.val:ℤ)
theorem z80 (h:ℕ) (i:Fin (T h)):
  -2*(h:ℤ)≤ diag h i∧diag h i≤2*h:=by
 have hi:=i.isLt
 dsimp [diag,perm,T] at*
 split_ifs <;> omega
theorem z81 (h:ℕ) (i:Fin (T h)):
  (h:ℤ)≤ sum h i∧sum h i≤3*h:=by
 have hi:=i.isLt
 dsimp [sum,perm,T] at*
 split_ifs <;> omega
theorem z82 (h:ℕ) (h3:T h%3≠0):Injective (diag h):=by
 intro i j he
 have hi:=i.isLt
 have hj:=j.isLt
 apply Fin.ext
 dsimp [diag,perm,T] at he hi hj h3
 split_ifs at he <;> omega
theorem z83 (h:ℕ) (h3:T h%3≠0) (i j:Fin (T h)):
  diag h i≠(T h:ℤ)+diag h j:=by
 intro he
 have hi:=i.isLt
 have hj:=j.isLt
 dsimp [diag,perm,T] at he hi hj h3
 split_ifs at he <;> omega
theorem diag_zero (h:ℕ):diag h ⟨0,by dsimp [T];omega⟩=2*h:=by
 norm_num [diag,perm]
theorem z84 (h:ℕ) (i:Fin (T h)) (hi0:i.val≠0):
  diag h i<2*h:=by
 have hi:=i.isLt
 dsimp [diag,perm,T] at*
 split_ifs <;> omega
theorem z85 (h:ℕ) (h3:T h%3≠0):Injective (sum h):=by
 intro i j he
 have hi:=i.isLt
 have hj:=j.isLt
 apply Fin.ext
 dsimp [sum,perm,T] at he hi hj
 split_ifs at he <;> omega
theorem z86 (h:ℕ) (h3:T h%3≠0) (i j:Fin (T h)):
  sum h i≠(T h:ℤ)+sum h j:=by
 have hi:=z81 h i
 have hj:=z81 h j
 dsimp [T]
 omega
end C3.BalancedShell
namespace C3.BalancedShell
abbrev V (h:ℕ):=Fin 6×Fin (T h)
def label (h N:ℕ) (v:V h):ℤ:=
 let t:ℤ:=T h
 let i:ℤ:=v.2.val
 let g:ℤ:=(perm h v.2).val
 match v.1.val with
 | 0=> i
 | 1=> t+i
 | 2=> 3*t-1-g
 | 3=> (N:ℤ)+3*t+g
 | 4=> (N:ℤ)+5*t-1-i
 | _=> (N:ℤ)+6*t-1-i
def delta (h N:ℕ) (v:V h):ℤ:=
 let t:ℤ:=T h
 let i:ℤ:=v.2.val
 let g:ℤ:=(perm h v.2).val
 match v.1.val with
 | 0=> (N:ℤ)+6*t-1-2*i
 | 1=> (N:ℤ)+4*t-1-2*i
 | 2=> -3*t+1+i+g
 | 3=> -(N:ℤ)-2*t+i-g
 | 4=> -2*t+1+i+g
 | _=> -(N:ℤ)-3*t+i-g
def nextBand:Fin 6→ Fin 6:=![5,4,0,1,3,2]
def next {h:ℕ} (v:V h):V h:=(nextBand v.1,v.2)
theorem z87 (h N:ℕ) (v:V h):
  label h N (next v)-label h N v=delta h N v:=by
 rcases v with ⟨b,i⟩
 fin_cases b <;> norm_num [next,nextBand,label,delta,T] <;> ring
theorem z88 (h N:ℕ) (v:V h):0≤ label h N v∧label h N v< N+6*(T h:ℤ):=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hg:=(perm h i).isLt
 dsimp [T] at hi hg
 fin_cases b <;> norm_num [label,T] <;> omega
theorem z89 (h N:ℕ) (v:V h):
  (-3*(T h:ℤ)< delta h N v∧delta h N v<0)∨
  (N:ℤ)< delta h N v∨delta h N v< -(N:ℤ):=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hg:=(perm h i).isLt
 have hd:=z80 h i
 dsimp [diag,T] at hd hi hg
 fin_cases b <;> norm_num [delta,T] <;> omega
theorem z9 (h N:ℕ):Injective (label h N):=by
 rintro ⟨b,i⟩ ⟨c,j⟩ he
 have hi:=i.isLt
 have hj:=j.isLt
 have hgi:=(perm h i).isLt
 have hgj:=(perm h j).isLt
 dsimp [T] at hi hj hgi hgj
 fin_cases b
 ·fin_cases c
  ·have hij:i=j:=Fin.ext (by norm_num [label,T] at he <;> omega)
   subst j
   rfl
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
 ·fin_cases c
  ·exfalso;norm_num [label,T] at he <;> omega
  ·have hij:i=j:=Fin.ext (by norm_num [label,T] at he <;> omega)
   subst j
   rfl
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
 ·fin_cases c
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·have hp:perm h i=perm h j:=Fin.ext (by norm_num [label,T] at he <;> omega)
   have hij:=z79 h hp
   subst j
   rfl
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
 ·fin_cases c
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·have hp:perm h i=perm h j:=Fin.ext (by norm_num [label,T] at he <;> omega)
   have hij:=z79 h hp
   subst j
   rfl
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
 ·fin_cases c
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·have hij:i=j:=Fin.ext (by norm_num [label,T] at he <;> omega)
   subst j
   rfl
  ·exfalso;norm_num [label,T] at he <;> omega
 ·fin_cases c
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·exfalso;norm_num [label,T] at he <;> omega
  ·have hij:i=j:=Fin.ext (by norm_num [label,T] at he <;> omega)
   subst j
   rfl
theorem z90 (h N:ℕ) (h3:T h%3≠0) (hN:3*T h≤ N):
  Injective (delta h N):=by
 rintro ⟨b,i⟩ ⟨c,j⟩ he
 have hi:=i.isLt
 have hj:=j.isLt
 have hgi:=(perm h i).isLt
 have hgj:=(perm h j).isLt
 have hdi:=z80 h i
 have hdj:=z80 h j
 have hsi:=z81 h i
 have hsj:=z81 h j
 dsimp [diag,sum,T] at hdi hdj hsi hsj hi hj hgi hgj hN
 fin_cases b
 ·fin_cases c
  ·have hij:i=j:=Fin.ext (by norm_num [delta,T] at he <;> omega)
   subst j
   rfl
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
 ·fin_cases c
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·have hij:i=j:=Fin.ext (by norm_num [delta,T] at he <;> omega)
   subst j
   rfl
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
 ·fin_cases c
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·have hs:sum h i=sum h j:=by dsimp [sum];norm_num [delta,T] at he <;> omega
   have hij:=z85 h h3 hs
   subst j
   rfl
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso
   apply z86 h h3 i j
   dsimp [sum,T]
   norm_num [delta,T] at he
   omega
  ·exfalso;norm_num [delta,T] at he <;> omega
 ·fin_cases c
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·have hs:diag h i=diag h j:=by dsimp [diag];norm_num [delta,T] at he <;> omega
   have hij:=z82 h h3 hs
   subst j
   rfl
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso
   apply z83 h h3 i j
   dsimp [diag,T]
   norm_num [delta,T] at he
   omega
 ·fin_cases c
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso
   apply z86 h h3 j i
   dsimp [sum,T]
   norm_num [delta,T] at he
   omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·have hs:sum h i=sum h j:=by dsimp [sum];norm_num [delta,T] at he <;> omega
   have hij:=z85 h h3 hs
   subst j
   rfl
  ·exfalso;norm_num [delta,T] at he <;> omega
 ·fin_cases c
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·exfalso
   apply z83 h h3 j i
   dsimp [diag,T]
   norm_num [delta,T] at he
   omega
  ·exfalso;norm_num [delta,T] at he <;> omega
  ·have hs:diag h i=diag h j:=by dsimp [diag];norm_num [delta,T] at he <;> omega
   have hij:=z82 h h3 hs
   subst j
   rfl
theorem z91 (h N:ℕ) (v:V h):
  (-((5*h+2:ℕ):ℤ)≤ delta h N v∧delta h N v≤-((h+1:ℕ):ℤ))∨
  (N:ℤ)< delta h N v∨delta h N v< -(N:ℤ):=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hp:=(perm h i).isLt
 have hs:=z81 h i
 have hd:=z80 h i
 dsimp [sum,diag,T] at hs hd hi hp
 fin_cases b <;> norm_num [delta,T] <;> omega
theorem z92 (h N:ℕ) (h3:T h%3≠0) (hN:3*T h≤ N):
  Injective (fun v:V h=>label h N (next v)-label h N v):=by
 simpa only [z87] using z90 h N h3 hN
end C3.BalancedShell
namespace C3.BalancedShell
theorem z93 (h N:ℕ) (v:V h):
  label h N v<3*(T h:ℤ)∨(N:ℤ)+3*(T h:ℤ)≤ label h N v:=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hg:=(perm h i).isLt
 dsimp [T] at hi hg
 fin_cases b <;> norm_num [label,T] <;> omega
abbrev Y11 (h N:ℕ):=Fin N ⊕ V h
def Y8 (h N:ℕ):Y11 h N→ℤ
 | .inl i=> 3*(T h:ℤ)+i.val
 | .inr v=> label h N v
theorem z94 (h N:ℕ) (v:Y11 h N):
  0≤ Y8 h N v∧Y8 h N v<(N+6*T h:ℕ):=by
 cases v with
 | inl i=>
  have hi:=i.isLt
  dsimp [Y8,T]
  omega
 | inr v=>
  have hv:=z88 h N v
  dsimp [Y8]
  exact_mod_cast hv
theorem z95 (h N:ℕ):Injective (Y8 h N):=by
 intro x y he
 cases x with
 | inl i=>
  cases y with
  | inl j=>
   have hij:i=j:=Fin.ext (by dsimp [Y8] at he;omega)
   subst j
   rfl
  | inr v=>
   have hi:=i.isLt
   have hv:=z93 h N v
   dsimp [T] at hv
   dsimp [Y8] at he
   rcases hv with hv|hv <;> omega
 | inr v=>
  cases y with
  | inl i=>
   have hi:=i.isLt
   have hv:=z93 h N v
   dsimp [T] at hv
   dsimp [Y8] at he
   rcases hv with hv|hv <;> omega
  | inr w=>
   have hvw:=z9 h N he
   subst w
   rfl
def combinedLabel (h N:ℕ) (v:Y11 h N):Fin (N+6*T h):=
 ⟨(Y8 h N v).toNat,by have hv:=z94 h N v;omega⟩
theorem z96 (h N:ℕ) (v:Y11 h N):
  ((combinedLabel h N v).val:ℤ)=Y8 h N v:=by
 have hv:=z94 h N v
 dsimp [combinedLabel]
 omega
def combinedEquiv (h N:ℕ):Y11 h N≃ Fin (N+6*T h):=
 Equiv.ofBijective (combinedLabel h N)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
   intro x y he
   apply z95 h N
   have hz:=congrArg (fun z:Fin (N+6*T h)=>(z.val:ℤ)) he
   simpa only [z96] using hz,
   by simp only [Y11,V,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]⟩)
theorem z97 (h N:ℕ) (v:Y11 h N):
  ((combinedEquiv h N v).val:ℤ)=Y8 h N v:=
 z96 h N v
def oldDelta {N:ℕ} (s:Fin N→ Fin N) (i:Fin N):ℤ:=(s i).val-(i.val:ℤ)
def Y25 {h N:ℕ} (s:Fin N→ Fin N):Y11 h N→ Y11 h N
 | .inl i=> .inl (s i)
 | .inr v=> .inr (next v)
def Y21 {h N:ℕ} (s:Fin N→ Fin N):Y11 h N→ℤ
 | .inl i=> oldDelta s i
 | .inr v=> delta h N v
theorem z98 {h N:ℕ} (s:Fin N→ Fin N) (v:Y11 h N):
  Y8 h N (Y25 s v)-Y8 h N v=Y21 s v:=by
 cases v with
 | inl i=> dsimp [Y8,Y25,Y21,oldDelta];ring
 | inr v=> exact z87 h N v
theorem z99 (h N:ℕ) (s:Fin N→ Fin N)
  (hgap:∀i,0≤ oldDelta s i∨oldDelta s i≤-((5*h+3:ℕ):ℤ)) (i:Fin N) (v:V h):
  oldDelta s i≠delta h N v:=by
 intro he
 have hi:=i.isLt
 have hs:=(s i).isLt
 have hr:=z91 h N v
 have hg:=hgap i
 dsimp [T] at hr hg
 dsimp [oldDelta] at he hg
 rcases hr with hr|hr|hr
 ·rcases hg with hg|hg <;> omega
 ·omega
 ·omega
theorem z100 (h N:ℕ) (h3:T h%3≠0) (hN:3*T h≤ N)
  (s:Fin N→ Fin N) (hd:Injective (oldDelta s))
  (hgap:∀i,0≤ oldDelta s i∨oldDelta s i≤-((5*h+3:ℕ):ℤ)):
  Injective (Y21 (h:=h) s):=by
 intro x y he
 cases x with
 | inl i=>
  cases y with
  | inl j=>
   have hij:=hd he
   subst j
   rfl
  | inr v=> exact False.elim (z99 h N s hgap i v he)
 | inr v=>
  cases y with
  | inl i=> exact False.elim (z99 h N s hgap i v he.symm)
  | inr w=>
   have hvw:=z90 h N h3 hN he
   subst w
   rfl
theorem z101 (h N:ℕ) (h3:T h%3≠0) (hN:3*T h≤ N)
  (s:Fin N→ Fin N) (hd:Injective (oldDelta s))
  (hgap:∀i,0≤ oldDelta s i∨oldDelta s i≤-((5*h+3:ℕ):ℤ)):
  ∃f:Y11 h N≃ Fin (N+6*T h),
   Injective (fun v=>((f (Y25 s v)).val:ℤ)-(f v).val):=by
 refine ⟨combinedEquiv h N,?_⟩
 have hc:=z100 h N h3 hN s hd hgap
 simpa only [z97,z98] using hc
end C3.BalancedShell
namespace C3.BalancedShell
def critical (h:ℕ):V h:=((5:Fin 6),⟨0,by dsimp [T];omega⟩)
theorem z102 (h N:ℕ):label h N (critical h)=(N:ℤ)+6*(T h:ℤ)-1:=by
 norm_num [label,critical]
theorem z103 (h N:ℕ):delta h N (critical h)=-(N:ℤ)-3*(T h:ℤ)-2*h:=by
 norm_num [delta,critical,perm]
theorem z104 (h N:ℕ) (hN:3*T h≤ N) (v:V h) (hv:v≠critical h):
  delta h N (critical h)< delta h N v:=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hp:=(perm h i).isLt
 have hd:=z80 h i
 have hv0:b.val=5→ i.val≠0:=by
  intro hb hi0
  apply hv
  apply Prod.ext
  ·exact Fin.ext hb
  ·exact Fin.ext hi0
 dsimp [diag,T] at hd hi hp hN
 rw [z103]
 fin_cases b
 all_goals norm_num [delta,T]
 all_goals try omega
 have hs:=z84 h i (hv0 rfl)
 dsimp [diag] at hs
 omega
def isPort (h r:ℕ) (v:V h):Prop:=
 (v.1.val=0∧v.2.val< r)∨(v.1.val=1∧T h+v.2.val< r)
theorem z105 (h N r:ℕ) (hN:3*T h≤ N) (hr:r≤2*T h)
  (v:V h) (hv:¬isPort h r v):
  -((N:ℤ)+6*T h)+r< delta h N v∧delta h N v<(N:ℤ)+6*T h-r:=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hp:=(perm h i).isLt
 have hd:=z80 h i
 dsimp [diag,T] at hd hi hp hN hr
 fin_cases b <;> norm_num [delta,isPort,T] at hv ⊢ <;> omega
end C3.BalancedShell
namespace C3.BalancedShell
def band (a:Fin 2) (p:Fin 3):Fin 6:=if a.val=0 then ![0,5,2] p else ![1,4,3] p
theorem z106:∀a b p q,band a p=band b q→ a=b∧p=q:=by decide
theorem band_next:∀a p,band a (p+1)=nextBand (band a p):=by decide
abbrev Tri (h:ℕ):=(Fin 2×Fin (T h))×Fin 3
def triNext {h:ℕ} (v:Tri h):Tri h:=(v.1,v.2+1)
def toOuter {h:ℕ} (v:Tri h):V h:=(band v.1.1 v.2,v.1.2)
theorem z107 (h:ℕ):Injective (@toOuter h):=by
 rintro ⟨⟨a,i⟩,p⟩ ⟨⟨b,j⟩,q⟩ he
 have hb:band a p=band b q:=congrArg Prod.fst he
 have hi:i=j:=congrArg Prod.snd he
 obtain ⟨ha,hp⟩:=z106 a b p q hb
 subst b;subst j;subst q
 rfl
def triEquiv (h:ℕ):Tri h≃ V h:=
 Equiv.ofBijective toOuter ((Fintype.bijective_iff_injective_and_card _).2
  ⟨z107 h,by simp only [Tri,V,Fintype.card_prod,Fintype.card_fin];omega⟩)
theorem z108 (h:ℕ) (v:Tri h):triEquiv h (triNext v)=next (triEquiv h v):=by
 rcases v with ⟨⟨a,i⟩,p⟩
 change (band a (p+1),i)=(nextBand (band a p),i)
 rw [band_next]
abbrev OrderedTri (h:ℕ):=Fin (2*T h)×Fin 3
def Y13 (h:ℕ):OrderedTri h≃ V h:=
 (Equiv.prodCongr (finProdFinEquiv.symm:Fin (2*T h)≃ Fin 2×Fin (T h))
  (Equiv.refl (Fin 3))).trans (triEquiv h)
def Y14 {h:ℕ} (v:OrderedTri h):OrderedTri h:=(v.1,v.2+1)
theorem z109 (h:ℕ) (v:OrderedTri h):
  Y13 h (Y14 v)=next (Y13 h v):=by
 exact z108 h ((finProdFinEquiv.symm v.1),v.2)
theorem z110 (h N:ℕ) (u:Fin 2×Fin (T h)):
  label h N (triEquiv h (u,0))=(u.2.val:ℤ)+T h*u.1.val:=by
 rcases u with ⟨a,i⟩
 fin_cases a <;> norm_num [triEquiv,toOuter,band,label,T] <;> omega
theorem z111 (h N:ℕ) (u:Fin 2×Fin (T h)):
  label h N (triEquiv h (u,1))=(N:ℤ)+6*T h-1-((u.2.val:ℤ)+T h*u.1.val):=by
 rcases u with ⟨a,i⟩
 fin_cases a <;> norm_num [triEquiv,toOuter,band,label,T] <;> omega
theorem z112 (h N:ℕ) (j:Fin (2*T h)):
  label h N (Y13 h (j,0))=j.val:=by
 change label h N (triEquiv h (finProdFinEquiv.symm j,0))=(j.val:ℤ)
 rw [z110]
 have hv:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
 change (finProdFinEquiv.symm j).2.val+T h*(finProdFinEquiv.symm j).1.val=j.val at hv
 exact_mod_cast hv
theorem z113 (h N:ℕ) (j:Fin (2*T h)):
  label h N (Y13 h (j,1))=(N:ℤ)+6*T h-1-j.val:=by
 change label h N (triEquiv h (finProdFinEquiv.symm j,1))=_
 rw [z111]
 have hv:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
 change (finProdFinEquiv.symm j).2.val+T h*(finProdFinEquiv.symm j).1.val=j.val at hv
 omega
theorem z114 (h r:ℕ) (u:Fin 2×Fin (T h)) (p:Fin 3):
  isPort h r (triEquiv h (u,p))↔u.2.val+T h*u.1.val< r∧p=0:=by
 rcases u with ⟨a,i⟩
 fin_cases a <;> fin_cases p <;> norm_num [isPort,triEquiv,toOuter,band,T] <;> omega
theorem z115 (h r:ℕ) (v:OrderedTri h):
  isPort h r (Y13 h v)↔v.1.val< r∧v.2=0:=by
 change isPort h r (triEquiv h (finProdFinEquiv.symm v.1,v.2))↔_
 rw [z114]
 have hv:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply v.1)
 change (finProdFinEquiv.symm v.1).2.val+T h*(finProdFinEquiv.symm v.1).1.val=v.1.val at hv
 rw [hv]
def Y10 (h N:ℕ):Y11 h N≃ Fin (N+6*T h):=
 (combinedEquiv h N).trans Fin.revPerm
theorem z116 (h N:ℕ) (v:Y11 h N):
  ((Y10 h N v).val:ℤ)=(N:ℤ)+6*T h-1-Y8 h N v:=by
 have hb:=z94 h N v
 have he:=z97 h N v
 change (((combinedEquiv h N v).rev).val:ℤ)=_
 rw [Fin.val_rev]
 omega
theorem z117 (h N:ℕ) (s:Fin N→ Fin N) (v:Y11 h N):
  ((Y10 h N (Y25 s v)).val:ℤ)-(Y10 h N v).val=
   -Y21 s v:=by
 rw [z116,z116,←z98]
 ring
def combinedPort (h N r:ℕ):Y11 h N→ Prop
 | .inl _=> False
 | .inr v=> isPort h r v
theorem z118 (h N r:ℕ) (hN:3*T h≤ N) (hr:r≤2*T h)
  (s:Fin N→ Fin N) (v:Y11 h N) (hv:¬combinedPort h N r v):
  -((N:ℤ)+6*T h)+r< -Y21 s v∧-Y21 s v<(N:ℤ)+6*T h-r:=by
 cases v with
 | inl i=>
  have hi:=i.isLt
  have hs:=(s i).isLt
  dsimp [Y21,oldDelta,T]
  dsimp [T] at hN hr
  omega
 | inr v=>
  have hb:=z105 h N r hN hr v hv
  dsimp [Y21]
  dsimp [T] at hb ⊢
  omega
theorem z119 (h N:ℕ) (hN:3*T h≤ N) (s:Fin N→ Fin N)
  (v w:Y11 h N) (hw:(Y10 h N w).val=0)
  (hv:(Y10 h N v).val≠0):
  -Y21 s v< -Y21 s w:=by
 have hcw:Y8 h N w=Y8 h N (.inr (critical h)):=by
  have hr:=z116 h N w
  change Y8 h N w=label h N (critical h)
  rw [z102]
  omega
 have hew:w=Sum.inr (critical h):=z95 h N hcw
 subst w
 have hcv:v≠Sum.inr (critical h):=by
  intro he
  subst v
  apply hv
  have hr:=z116 h N (Sum.inr (critical h))
  change ((Y10 h N (Sum.inr (critical h))).val:ℤ)=
   (N:ℤ)+6*T h-1-label h N (critical h) at hr
  rw [z102] at hr
  omega
 cases v with
 | inl i=>
  have hi:=i.isLt
  have hs:=(s i).isLt
  have hc:=z103 h N
  dsimp [Y21,oldDelta]
  dsimp [T] at hN hc
  omega
 | inr v=>
  have hb:=z104 h N hN v (by intro he;exact hcv (congrArg Sum.inr he))
  exact neg_lt_neg hb
end C3.BalancedShell
namespace C3.G
namespace Balanced
open C3.BalancedShell
def Y7 {q:ℕ} (h:ℕ) (L:Fin q→ℕ):Fin (2*T h)⊕Fin q→ℕ:=
 Sum.elim (fun _=>3) L
def padded {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (i:Fin (2*T h+q)):ℕ:=
 Y7 h L (finSumFinEquiv.symm i)
def leftEquiv {q:ℕ} (h:ℕ) (L:Fin q→ℕ):
  Vert (padded h L)≃Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i):=
 Equiv.sigmaCongrLeft (β:=fun i=>Fin (Y7 h L i)) finSumFinEquiv.symm
def Y17 {q:ℕ} (h:ℕ) (L:Fin q→ℕ):
  (Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i))≃ OrderedTri h⊕Vert L:=
 (Equiv.sumSigmaDistrib (fun i=>Fin (Y7 h L i))).trans
  (Equiv.sumCongr (Equiv.sigmaEquivProd (Fin (2*T h)) (Fin 3)) (Equiv.refl (Vert L)))
def components {q:ℕ} (h:ℕ) (L:Fin q→ℕ):
 Vert (padded h L)≃ OrderedTri h⊕Vert L:=(leftEquiv h L).trans (Y17 h L)
def sumStep {q:ℕ} {h:ℕ} {L:Fin q→ℕ}
 (v:Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i)):
 Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i):=⟨v.1,rot v.2⟩
def Y30 {q:ℕ} {h:ℕ} {L:Fin q→ℕ}:OrderedTri h⊕Vert L→ OrderedTri h⊕Vert L
 | .inl v=> .inl (Y14 v)
 | .inr v=> .inr (step v)
theorem left_step {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (v:Vert (padded h L)):
 leftEquiv h L (step v)=sumStep (leftEquiv h L v):=rfl
theorem z120 {q:ℕ} (h:ℕ) (L:Fin q→ℕ)
  (v:Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i)):
  Y17 h L (sumStep v)=Y30 (Y17 h L v):=by
 rcases v with ⟨i,p⟩
 cases i with
 | inl j=>
  change Fin 3 at p
  change Sum.inl (j,rot p)=Sum.inl (j,p+(1:Fin 3))
  rw [z29,finRotate_apply]
 | inr j=> rfl
theorem z121 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (v:Vert (padded h L)):
  components h L (step v)=Y30 (components h L v):=by
 change Y17 h L (leftEquiv h L (step v))=_
 rw [left_step]
 exact z120 h L (leftEquiv h L v)
theorem z122 {q:ℕ} (h:ℕ) {L:Fin q→ℕ} (hL:∀i,2≤ L i):
  ∀i,2≤ padded h L i:=by
 intro i
 dsimp [padded]
 cases finSumFinEquiv.symm i with
 | inl j=> change 2≤3;decide
 | inr j=> exact hL j
theorem z123 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (j:Fin (2*T h)):
  padded h L (Fin.castAdd q j)=3:=by
 simp only [padded,finSumFinEquiv_symm_apply_castAdd,Y7,Sum.elim_inl]
theorem z124 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (j:Fin (2*T h))
  (p:Fin (padded h L (Fin.castAdd q j))):
  components h L ⟨Fin.castAdd q j,p⟩=
   Sum.inl (j,⟨p.val,by simpa only [z123] using p.isLt⟩):=by
 rcases p with ⟨p,hp⟩
 change Y17 h L ⟨finSumFinEquiv.symm (Fin.castAdd q j),⟨p,hp⟩⟩=_
 have hi:finSumFinEquiv.symm (Fin.castAdd q j)=Sum.inl j:=
  finSumFinEquiv_symm_apply_castAdd j
 have hs:(⟨finSumFinEquiv.symm (Fin.castAdd q j),⟨p,hp⟩⟩:
   Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i))=
   ⟨Sum.inl j,⟨p,by simpa only [z123,Y7,Sum.elim_inl] using hp⟩⟩:=by
  apply Sigma.ext hi
  exact (Fin.heq_ext_iff (congrArg (Y7 h L) hi)).2 rfl
 rw [hs]
 rfl
def Y5 {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N):
  Vert (padded h L)≃ Y11 h N:=
 (components h L).trans ((Equiv.sumCongr (Y13 h) e).trans (Equiv.sumComm _ _))
theorem z125 {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (v:Vert (padded h L)):
  Y5 h e (step v)=Y25 (Y2 e) (Y5 h e v):=by
 change (Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e)
  (components h L (step v)))=Y25 (Y2 e)
  ((Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e) (components h L v)))
 rw [z121]
 generalize components h L v=w
 cases w with
 | inl v=>
  change Sum.inr (Y13 h (Y14 v))=Sum.inr (next (Y13 h v))
  rw [z109]
 | inr v=>
  change Sum.inl (e (step v))=Sum.inl (e (step (e.symm (e v))))
  rw [Equiv.symm_apply_apply]
end Balanced
end C3.G
namespace C3.G.Balanced
open C3.BalancedShell
def Y19 {q:ℕ} {h:ℕ} {L:Fin q→ℕ}:OrderedTri h⊕Vert L→ Fin (2*T h+q)
 | .inl v=> Fin.castAdd q v.1
 | .inr v=> Fin.natAdd (2*T h) v.1
def Y16 {q:ℕ} {h:ℕ} {L:Fin q→ℕ}:OrderedTri h⊕Vert L→ℕ
 | .inl v=> v.2.val
 | .inr v=> v.2.val
def componentPort {q:ℕ} {h:ℕ} {L:Fin q→ℕ} (r:ℕ):OrderedTri h⊕Vert L→ Prop
 | .inl v=> v.1.val< r∧v.2.val=0
 | .inr _=> False
theorem z126 {q:ℕ} (h:ℕ) (L:Fin q→ℕ)
  (v:Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i)):
  Y19 (Y17 h L v)=finSumFinEquiv v.1:=by
 rcases v with ⟨i,p⟩
 cases i <;> rfl
theorem z127 {q:ℕ} (h:ℕ) (L:Fin q→ℕ)
  (v:Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i)):
  Y16 (Y17 h L v)=v.2.val:=by
 rcases v with ⟨i,p⟩
 cases i <;> rfl
theorem z128 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (v:Vert (padded h L)):
  Y19 (components h L v)=v.1:=by
 change Y19 (Y17 h L (leftEquiv h L v))=v.1
 rw [z126]
 exact finSumFinEquiv.apply_symm_apply v.1
theorem z129 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (v:Vert (padded h L)):
  Y16 (components h L v)=v.2.val:=by
 change Y16 (Y17 h L (leftEquiv h L v))=v.2.val
 rw [z127]
 rfl
theorem z130 {q:ℕ} (h r:ℕ) (L:Fin q→ℕ) (hr:r≤2*T h)
  (v:Vert (padded h L)):
  componentPort r (components h L v)↔C3.G.isPort r v:=by
 have hi:=congrArg Fin.val (z128 h L v)
 have hp:=z129 h L v
 cases he:components h L v with
 | inl w=>
  simp only [he,Y19,Fin.val_castAdd] at hi
  simp only [he,Y16] at hp
  change (w.1.val< r∧w.2.val=0)↔v.1.val< r∧v.2.val=0
  omega
 | inr w=>
  simp only [he,Y19,Fin.val_natAdd] at hi
  change False↔v.1.val< r∧v.2.val=0
  constructor
  ·intro hf;exact hf.elim
  ·rintro ⟨hvr,hvp⟩
   change 2*T h+w.1.val=v.1.val at hi
   omega
theorem z131 {q N:ℕ} (h r:ℕ) {L:Fin q→ℕ} (hr:r≤2*T h)
  (e:Vert L≃ Fin N) (v:Vert (padded h L)):
  combinedPort h N r (Y5 h e v)↔C3.G.isPort r v:=by
 have hm:∀w:OrderedTri h⊕Vert L,
   combinedPort h N r ((Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e) w))↔
    componentPort r w:=by
  intro w
  cases w with
  | inl w=>
   change C3.BalancedShell.isPort h r (Y13 h w)↔w.1.val< r∧w.2.val=0
   rw [z115]
   have hz:∀p:Fin 3,p=0↔p.val=0:=by decide
   rw [hz]
  | inr w=> rfl
 exact (hm (components h L v)).trans (z130 h r L hr v)
def Y23 {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N):
 Vert (padded h L)≃ Fin (N+6*T h):=(Y5 h e).trans (Y10 h N)
theorem seed_diff {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (v:Vert (padded h L)):
  diff (Y23 h e) v=-Y21 (Y2 e) (Y5 h e v):=by
 change ((Y10 h N (Y5 h e (step v))).val:ℤ)-
  (Y10 h N (Y5 h e v)).val=_
 rw [z125,z117]
theorem seed_zero {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (hL:∀i,2≤ L i)
  (e:Vert L≃ Fin N) (j:Fin (2*T h)):
  (Y23 h e (Y3 (padded h L) (z122 h hL) (Fin.castAdd q j))).val=
   N+6*T h-1-j.val:=by
 have hc:=z124 h L j ⟨0,by rw [z123];decide⟩
 change (Y10 h N ((Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e)
  (components h L ⟨Fin.castAdd q j,⟨0,_⟩⟩)))).val=_
 rw [hc]
 change (Y10 h N (Sum.inr (Y13 h (j,0)))).val=_
 have hv:=z116 h N (Sum.inr (Y13 h (j,0)))
 change ((Y10 h N (Sum.inr (Y13 h (j,0)))).val:ℤ)=
  (N:ℤ)+6*T h-1-label h N (Y13 h (j,0)) at hv
 rw [z112] at hv
 have hj:=j.isLt
 dsimp [T] at hv hj ⊢
 omega
theorem seed_one {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (hL:∀i,2≤ L i)
  (e:Vert L≃ Fin N) (j:Fin (2*T h)):
  (Y23 h e (Y18 (padded h L) (z122 h hL) (Fin.castAdd q j))).val=j.val:=by
 have hc:=z124 h L j ⟨1,by rw [z123];decide⟩
 change (Y10 h N ((Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e)
  (components h L ⟨Fin.castAdd q j,⟨1,_⟩⟩)))).val=_
 rw [hc]
 change (Y10 h N (Sum.inr (Y13 h (j,1)))).val=_
 have hv:=z116 h N (Sum.inr (Y13 h (j,1)))
 change ((Y10 h N (Sum.inr (Y13 h (j,1)))).val:ℤ)=
  (N:ℤ)+6*T h-1-label h N (Y13 h (j,1)) at hv
 rw [z113] at hv
 omega
def canonicalState {q N:ℕ} (h r:ℕ) {L:Fin q→ℕ}
  (hL:∀i,2≤ L i) (hr:r≤2*T h) (h3:T h%3≠0) (hN:3*T h≤ N)
  (e:Vert L≃ Fin N) (hd:Injective (diff e))
  (hg:∀v,0≤ diff e v∨diff e v≤-((5*h+3:ℕ):ℤ)):
  Y38 (padded h L) (N+6*T h) r:=by
 have he:∀x:Fin N,oldDelta (Y2 e) x=diff e (e.symm x):=by
  intro x
  simp only [oldDelta,Y2,diff,Equiv.apply_symm_apply]
 have hi:Injective (oldDelta (Y2 e)):=by
  intro x y hxy
  apply e.symm.injective
  apply hd
  simpa only [he] using hxy
 have hgap:∀x,0≤ oldDelta (Y2 e) x∨
   oldDelta (Y2 e) x≤-((5*h+3:ℕ):ℤ):=by
  intro x
  simpa only [he] using hg (e.symm x)
 have hinj:=z100 h N h3 hN (Y2 e) hi hgap
 have hroom:2*r+2≤ N+6*T h:=by dsimp [T] at hr hN ⊢;omega
 refine {
  hL:=z122 h hL
  active:=by omega
  room:=hroom
  f:=Y23 h e
  inj:=?_
  ports:=?_
  bound:=?_
  maximum:=?_
 }
 ·intro v w hvw
  apply (Y5 h e).injective
  apply hinj
  rw [seed_diff,seed_diff] at hvw
  omega
 ·intro i
  let j:Fin (2*T h):=⟨i.val,by have hi:=i.isLt;omega⟩
  have hj:owner (show r≤2*T h+q by omega) i=Fin.castAdd q j:=Fin.ext rfl
  rw [hj]
  exact ⟨seed_zero h hL e j,seed_one h hL e j⟩
 ·intro v hv
  rw [seed_diff]
  have hb:=z118 h N r hN hr (Y2 e) (Y5 h e v)
   (by intro hp;exact hv ((z131 h r hr e v).1 hp))
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hb
 ·intro v w hw hv
  rw [seed_diff,seed_diff]
  exact z119 h N hN (Y2 e) (Y5 h e v) (Y5 h e w) hw hv
end C3.G.Balanced
namespace C3.G.Balanced
open C3.BalancedShell C3.B
theorem z132 {q N:ℕ} (h:ℕ) {L:Fin q→ℕ}
  (e:Vert L≃ Fin N) (hN:3*T h≤ N)
  (hgap:Y0 (5*h+3) (diff e)):
  Y1 (h+1) (diff (Y23 h e)):=by
 intro v
 rw [seed_diff]
 generalize hw:Y5 h e v=w
 cases w with
 | inl i=>
  have he:oldDelta (Y2 e) i=diff e (e.symm i):=by
   simp only [oldDelta,Y2,diff,Equiv.apply_symm_apply]
  change -oldDelta (Y2 e) i≤0∨((h+1:ℕ):ℤ)≤-oldDelta (Y2 e) i
  rw [he]
  have hx:=hgap (e.symm i)
  omega
 | inr w=>
  have hx:=z91 h N w
  change -C3.BalancedShell.delta h N w≤0∨
   ((h+1:ℕ):ℤ)≤-C3.BalancedShell.delta h N w
  dsimp [T] at hN
  rcases hx with hx|hx|hx <;> omega
theorem z133 {q N G:ℕ} (h r:ℕ) {L:Fin q→ℕ}
  (hL:∀i,2≤ L i) (hr:r≤2*T h) (h3:T h%3≠0) (hN:3*T h≤ N)
  (hG:5*h+3≤ G) (e:Vert L≃ Fin N) (hd:Injective (diff e))
  (hg:Y0 G (diff e))
  (H:Fin (2*T h+q)→ℕ) (hmono:∀i j,i.val≤ j.val→ H j≤ H i)
  (hterm:Terminal H r):
  ∃K,∃f:Vert (fun i=>padded h L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y0 (h+1) (diff f):=by
 have hgap:Y0 (5*h+3) (diff e):=by
  intro v
  have hx:=hg v
  omega
 let st:=canonicalState h r hL hr h3 hN e hd hgap
 have hp:Y1 (h+1) (diff st.f):=by
  change Y1 (h+1) (diff (Y23 h e))
  exact z132 h e hN hgap
 have hs:PositiveEither (h+1) (padded h L) (N+6*T h) r:=
  ⟨by dsimp [T] at hr hN ⊢;omega,Or.inr ⟨st,hp⟩⟩
 let m:=∑i:Fin (2*T h+q),H i
 have hM:∀i,H i≤ m:=by
  intro i
  exact Finset.single_le_sum (fun j hj=>Nat.zero_le (H j)) (Finset.mem_univ i)
 obtain ⟨K,f,hf,hp⟩:=z74 m H hmono hM hs hterm
 exact ⟨K,reflectedLabel f,z76 f hf,z77 f hp⟩
end C3.G.Balanced
namespace C3.G
open C3.B
def Y32 (P Q:ℕ) {q:ℕ} (L:Fin q→ℕ) (N R:ℕ):Prop:=
 P+R≤ N∧Q+R≤ N∧
  ((∃st:Y37 L N R,Y1 P (diff st.f)∧Y0 Q (diff st.f))∨
   (∃st:Y38 L N R,Y1 P (diff st.f)∧Y0 Q (diff st.f)))
theorem Y32.grow {q N R r P Q:ℕ} {L:Fin q→ℕ}
  (hs:Y32 P Q L N R) (hr:r≤ R) (hrp:0< r):
  Y32 P Q (Y6 L r) (N+2*r) r:=by
 obtain ⟨hP,hQ,hst⟩:=hs
 refine ⟨by omega,by omega,?_⟩
 rcases hst with ⟨st,hp,hq⟩|⟨st,hp,hq⟩
 ·right
  exact ⟨(st.shrink hr).grow hrp,
   Y37.z73 (st.shrink hr) hrp (by omega) hp,
   Y37.z66 (st.shrink hr) hrp (by omega) hq⟩
 ·left
  exact ⟨(st.shrink hr).grow hrp,
   Y38.z73 (st.shrink hr) hrp (by omega) hp,
   Y38.z66 (st.shrink hr) hrp (by omega) hq⟩
theorem Y32.label {q N R P Q:ℕ} {L:Fin q→ℕ}
  (hs:Y32 P Q L N R):
  ∃f:Vert L≃ Fin N,Injective (diff f)∧
   Y1 P (diff f)∧Y0 Q (diff f):=by
 rcases hs.2.2 with ⟨st,hp,hq⟩|⟨st,hp,hq⟩
 ·exact ⟨st.f,st.inj,hp,hq⟩
 ·exact ⟨st.f,st.inj,hp,hq⟩
end C3.G
namespace C3.G
open C3.B
theorem z134 (m:ℕ):∀ {q N R P Q:ℕ} {L:Fin q→ℕ}
  (H:Fin q→ℕ),(∀i j,i.val≤ j.val→ H j≤ H i)→(∀i,H i≤ m)→
  Y32 P Q L N R→ Terminal H R→
  ∃K,∃f:Vert (fun i=>L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y1 P (diff f)∧Y0 Q (diff f):=by
 induction m with
 | zero=>
  intro q N R P Q L H hmono hM hs hR
  have hfun:(fun i=>L i+2*H i)=L:=by
   funext i
   have h:=hM i
   have h0:H i=0:=by omega
   simp only [h0,Nat.mul_zero,Nat.add_zero]
  rw [hfun]
  rcases hs.label with ⟨f,hf⟩
  exact ⟨N,f,hf⟩
 | succ m ih=>
  intro q N R P Q L H hmono hM hs hR
  let r:=activeLength H
  have hrr:r≤ R:=z59 H R hR
  by_cases hr0:r=0
  ·have hfun:(fun i=>L i+2*H i)=L:=by
    funext i
    have h0:H i=0:=(z60 H) i (by change r≤ i.val;omega)
    simp only [h0,Nat.mul_zero,Nat.add_zero]
   rw [hfun]
   rcases hs.label with ⟨f,hf⟩
   exact ⟨N,f,hf⟩
  ·have hrp:0< r:=by omega
   let H':Fin q→ℕ:=fun i=>H i-1
   have hmono':∀i j,i.val≤ j.val→ H' j≤ H' i:=by
    intro i j hij
    exact Nat.sub_le_sub_right (hmono i j hij) 1
   have hM':∀i,H' i≤ m:=by
    intro i
    have h:=hM i
    dsimp [H']
    omega
   have ht:Terminal H' r:=by
    intro i hi
    have h0:H i=0:=(z60 H) i hi
    simp only [H',h0,Nat.zero_sub]
   have result:=ih H' hmono' hM' (hs.grow hrr hrp) ht
   have hfun:(fun i=>Y6 L r i+2*H' i)=(fun i=>L i+2*H i):=by
    funext i
    by_cases hi:i.val< r
    ·have hp:0< H i:=z61 H hmono i hi
     dsimp [Y6,H']
     rw [if_pos hi]
     omega
    ·have h0:H i=0:=(z60 H) i (by omega)
     dsimp [Y6,H']
     rw [if_neg hi]
     omega
   rw [hfun] at result
   exact result
end C3.G
namespace C3.G.Balanced
open C3.B C3.BalancedShell
theorem z135 {q N P:ℕ} (h:ℕ) {L:Fin q→ℕ}
  (hPN:P≤ N) (e:Vert L≃ Fin N) (hp:Y1 P (diff e)):
  Y0 P (diff (Y23 h e)):=by
 intro v
 rw [seed_diff]
 generalize hw:Y5 h e v=w
 cases w with
 | inl x=>
  have he:oldDelta (Y2 e) x=diff e (e.symm x):=by
   simp only [oldDelta,Y2,diff,Equiv.apply_symm_apply]
  change 0≤-oldDelta (Y2 e) x∨-oldDelta (Y2 e) x≤-(P:ℤ)
  rw [he]
  have hx:=hp (e.symm x)
  omega
 | inr w=>
  have hx:=z91 h N w
  change 0≤-C3.BalancedShell.delta h N w∨-C3.BalancedShell.delta h N w≤-(P:ℤ)
  rcases hx with hx|hx|hx <;> omega
theorem z136 {q N P Q:ℕ} (h r:ℕ) {L:Fin q→ℕ}
  (hL:∀i,2≤ L i) (hr:r≤2*T h) (h3:T h%3≠0) (hN:3*T h≤ N)
  (hQ:5*h+3≤ Q) (hPN:P≤ N) (e:Vert L≃ Fin N)
  (hd:Injective (diff e)) (hp:Y1 P (diff e))
  (hq:Y0 Q (diff e))
  (H:Fin (2*T h+q)→ℕ) (hmono:∀i j,i.val≤ j.val→ H j≤ H i)
  (hterm:Terminal H r):
  ∃K,∃f:Vert (fun i=>padded h L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y1 (h+1) (diff f)∧Y0 P (diff f):=by
 have hgap:Y0 (5*h+3) (diff e):=by
  intro v
  have hx:=hq v
  omega
 let st:=canonicalState h r hL hr h3 hN e hd hgap
 have hs:Y32 (h+1) P (padded h L) (N+6*T h) r:=by
  refine ⟨by dsimp [T] at hr hN ⊢;omega,by dsimp [T] at hr ⊢;omega,
   Or.inr ⟨st,?_,?_⟩⟩
  ·change Y1 (h+1) (diff (Y23 h e))
   exact z132 h e hN hgap
  ·change Y0 P (diff (Y23 h e))
   exact z135 h hPN e hp
 let m:=∑i:Fin (2*T h+q),H i
 have hM:∀i,H i≤ m:=by
  intro i
  exact Finset.single_le_sum (fun j hj=>Nat.zero_le (H j)) (Finset.mem_univ i)
 exact z134 m H hmono hM hs hterm
theorem z137 {q N P Q:ℕ} (h r:ℕ) {L:Fin q→ℕ}
  (hL:∀i,2≤ L i) (hr:r≤2*T h) (h3:T h%3≠0) (hN:3*T h≤ N)
  (hQ:5*h+3≤ Q) (hPN:P≤ N) (e:Vert L≃ Fin N)
  (hd:Injective (diff e)) (hp:Y1 P (diff e))
  (hq:Y0 Q (diff e))
  (H:Fin (2*T h+q)→ℕ) (hmono:∀i j,i.val≤ j.val→ H j≤ H i)
  (hterm:Terminal H r):
  ∃K,∃f:Vert (fun i=>padded h L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y1 P (diff f)∧Y0 (h+1) (diff f):=by
 obtain ⟨K,f,hi,hp',hq'⟩:=z136 h r hL hr h3 hN hQ hPN e hd hp hq H hmono hterm
 exact ⟨K,reflectedLabel f,z76 f hi,
  z78 f hq',z77 f hp'⟩
end C3.G.Balanced
namespace C3.G
def Y28 {q p:ℕ} (L:Fin q→ℕ) (M:Fin p→ℕ)
  (a:Fin q≃ Fin p) (ha:∀i,L i=M (a i)):Vert L≃ Vert M:=
 (Equiv.sigmaCongrRight (fun i=>finCongr (ha i))).trans
  (Equiv.sigmaCongrLeft (β:=fun j=>Fin (M j)) a)
theorem rot_cast {m n:ℕ} (h:m=n) (j:Fin m):
  (rot j).cast h=rot (j.cast h):=by
 subst n
 rfl
theorem z138 {q p:ℕ} (L:Fin q→ℕ) (M:Fin p→ℕ)
  (a:Fin q≃ Fin p) (ha:∀i,L i=M (a i)) (v:Vert L):
  Y28 L M a ha (step v)=step (Y28 L M a ha v):=by
 rcases v with ⟨i,j⟩
 change (⟨a i,(rot j).cast (ha i)⟩:Vert M)=⟨a i,rot (j.cast (ha i))⟩
 rw [rot_cast]
theorem z139 {q p:ℕ} (L:Fin q→ℕ) (M:Fin p→ℕ)
  (a:Fin q≃ Fin p) (ha:∀i,L i=M (a i)) (v:Vert M):
  (Y28 L M a ha).symm (step v)=step ((Y28 L M a ha).symm v):=by
 apply (Y28 L M a ha).injective
 rw [Equiv.apply_symm_apply,z138,Equiv.apply_symm_apply]
abbrev Y22 (ks:List ℕ):Fin ks.length→ℕ:=fun i=>ks[i]
def Y29 {q:ℕ} (L:Fin q→ℕ):
  Vert (Y22 (List.ofFn L))≃ Vert L:=
 Y28 _ L (finCongr (List.length_ofFn (f:=L))) (by
  intro i
  simpa only [Y22,Fin.getElem_fin,finCongr_apply,List.get_eq_getElem] using (List.get_ofFn L i))
theorem z140 {q:ℕ} (L:Fin q→ℕ)
  (v:Vert (Y22 (List.ofFn L))):
  Y29 L (step v)=step (Y29 L v):=
 z138 _ _ _ _ v
end C3.G
namespace C3.G
open C3.B C3.BalancedShell
theorem z141 {q:ℕ} (h:ℕ) (L:Fin q→ℕ):
  Balanced.padded h L=Fin.append (fun _:Fin (2*T h)=>3) L:=by
 funext i
 refine Fin.addCases ?_ ?_ i
 ·intro j
  rw [Balanced.z123,Fin.append_left]
 ·intro j
  simp only [Balanced.padded,finSumFinEquiv_symm_apply_natAdd,
   Balanced.Y7,Sum.elim_inr,Fin.append_right]
theorem z142 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (H:Fin (2*T h)→ℕ):
  (fun i=>Balanced.padded h L i+2*Fin.append H (fun _:Fin q=>0) i)=
   Fin.append (fun j=>3+2*H j) L:=by
 funext i
 rw [z141]
 refine Fin.addCases ?_ ?_ i
 ·intro j
  simp only [Fin.append_left]
 ·intro j
  simp only [Fin.append_right,Nat.mul_zero,Nat.add_zero]
theorem z143 {p q:ℕ} (H:Fin p→ℕ)
  (hH:∀i j,i.val≤ j.val→ H j≤ H i):
  ∀i j,i.val≤ j.val→ Fin.append H (fun _:Fin q=>0) j≤
   Fin.append H (fun _:Fin q=>0) i:=by
 intro i j
 refine Fin.addCases ?_ ?_ i
 ·intro a hja
  refine Fin.addCases ?_ ?_ j hja
  ·intro b hab
   simpa only [Fin.append_left] using hH a b hab
  ·intro b hab
   simp only [Fin.append_left,Fin.append_right]
   exact Nat.zero_le _
 ·intro a hja
  refine Fin.addCases ?_ ?_ j hja
  ·intro b hab
   have ha:=a.isLt
   have hb:=b.isLt
   simp only [Fin.val_natAdd,Fin.val_castAdd] at hab
   omega
  ·intro b hab
   simp only [Fin.append_right,le_refl]
theorem z144 {p q:ℕ} (H:Fin p→ℕ):
  Terminal (Fin.append H (fun _:Fin q=>0)) p:=by
 intro i
 refine Fin.addCases ?_ ?_ i
 ·intro j hj
  have hb:=j.isLt
  simp only [Fin.val_castAdd] at hj
  omega
 ·intro j hj
  simp only [Fin.append_right]
end C3.G
namespace C3.G
open C3.B
def Y36 (ks:List ℕ) (P Q:ℕ):Prop:=
 ∃N,∃e:Vert (Y22 ks)≃ Fin N,
  Injective (diff e)∧Y1 P (diff e)∧Y0 Q (diff e)
theorem Y36.z145 {ks:List ℕ} {P Q Q':ℕ}
  (hs:Y36 ks P Q) (hQ:Q'≤ Q):Y36 ks P Q':=by
 obtain ⟨N,e,hi,hp,hq⟩:=hs
 refine ⟨N,e,hi,hp,?_⟩
 intro v
 have hv:=hq v
 omega
theorem Y36.z146 {ks:List ℕ} {P P' Q:ℕ}
  (hs:Y36 ks P Q) (hP:P'≤ P):Y36 ks P' Q:=by
 obtain ⟨N,e,hi,hp,hq⟩:=hs
 refine ⟨N,e,hi,?_,hq⟩
 intro v
 have hv:=hp v
 omega
theorem Y36.reflect {ks:List ℕ} {P Q:ℕ} (hs:Y36 ks P Q):Y36 ks Q P:=by
 obtain ⟨N,e,hi,hp,hq⟩:=hs
 exact ⟨N,reflectedLabel e,z76 e hi,
  z78 e hq,z77 e hp⟩
theorem Y36.ofFn {q N P Q:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hp:Y1 P (diff e))
  (hq:Y0 Q (diff e)):Y36 (List.ofFn L) P Q:=by
 let f:=(Y29 L).trans e
 have hf:∀v,diff f v=diff e (Y29 L v):=by
  intro v
  simp only [diff,f,Equiv.trans_apply,z140]
 refine ⟨N,f,?_,?_,?_⟩
 ·intro v w he
  apply (Y29 L).injective
  apply hi
  simpa only [hf] using he
 ·intro v
  simpa only [hf] using hp (Y29 L v)
 ·intro v
  simpa only [hf] using hq (Y29 L v)
theorem Y36.card {ks:List ℕ} {P Q:ℕ} (hs:Y36 ks P Q):
  ∃N,∃e:Vert (Y22 ks)≃ Fin N,
   Injective (diff e)∧Y1 P (diff e)∧Y0 Q (diff e)∧N=ks.sum:=by
 obtain ⟨N,e,hi,hp,hq⟩:=hs
 refine ⟨N,e,hi,hp,hq,?_⟩
 have hc:=Fintype.card_congr e
 simp only [Fintype.card_sigma,Fintype.card_fin] at hc
 rw [←hc]
 change (∑i:Fin ks.length,ks[i])=ks.sum
 have he:List.ofFn (fun i:Fin ks.length=>ks[i])=ks:=List.ofFn_getElem
 simpa only [he] using (List.sum_ofFn (f:=fun i:Fin ks.length=>ks[i])).symm
end C3.G
namespace C3.G
structure Y33 (cost count gain:ℕ):Prop where
 count_pos:0< count
 gain_count:gain≤ count
 charged:count+gain≤ cost
 act:∀(ks Hs:List ℕ)(P:ℕ),
  (∀k∈ks,2≤ k)→ Y36 ks P cost→2*P≤ ks.sum→2*cost≤ ks.sum→
  Hs.length=count→ Hs.Pairwise (·≥·)→
  Y36 (Hs.map (fun n=>3+2*n)++ks) P gain
inductive Y34 (B:ℕ):ℕ→ℕ→ Prop
 | nil (G:ℕ) (hB:B≤ G):Y34 B G 0
 | step {G cost count gain R:ℕ} (rule:Y33 cost count gain)
  (hc:cost≤ G) (tail:Y34 B gain R):Y34 B G (count+R)
theorem Y34.charged {B G R:ℕ} (st:Y34 B G R):R+B≤ G:=by
 induction st with
 | nil G hB=>omega
 | step rule hc tail ih=>have hh:=rule.charged;omega
theorem z147 (ks:List ℕ) (hks:∀k∈ks,2≤ k):2*ks.length≤ ks.sum:=by
 induction ks with
 | nil=>simp
 | cons k ks ih=>
  have hk:=hks k (by simp)
  have ht:∀j∈ks,2≤ j:=by intro j hj;exact hks j (by simp [hj])
  have hh:=ih ht
  simp only [List.length_cons,List.sum_cons]
  omega
theorem z148 (Hs ks:List ℕ) (hks:∀k∈ks,2≤ k):
  ∀k∈Hs.map (fun n=>3+2*n)++ks,2≤ k:=by
 intro k hk
 rcases List.mem_append.mp hk with hk|hk
 ·obtain ⟨n,hn,rfl⟩:=List.mem_map.mp hk
  omega
 ·exact hks k hk
theorem Y34.sound {B G R:ℕ} (st:Y34 B G R):
  ∀(ks Hs:List ℕ)(P:ℕ),(∀k∈ks,2≤ k)→ Y36 ks P G→
   2*P≤ ks.sum→2*G≤ ks.sum→ Hs.length=R→ Hs.Pairwise (·≥·)→
   ∃g,B≤ g∧Y36 (Hs.map (fun n=>3+2*n)++ks) P g∧
    2*P≤(Hs.map (fun n=>3+2*n)++ks).sum∧
    2*g≤(Hs.map (fun n=>3+2*n)++ks).sum:=by
 induction st with
 | nil G hB=>
  intro ks Hs P hks hs hP hG hlen hsort
  have he:Hs=[]:=by cases Hs with
   | nil=>rfl
   | cons a as=>simp at hlen
  subst Hs
  exact ⟨G,hB,by simpa using hs,by simpa using hP,by simpa using hG⟩
 | @step G cost count gain R rule hc tail ih=>
  intro ks Hs P hks hs hP hG hlen hsort
  let front:=Hs.take R
  let back:=Hs.drop R
  have hback:back.length=count:=by simp only [back,List.length_drop];omega
  have hfront:front.length=R:=by simp only [front,List.length_take];omega
  have hbs:back.Pairwise (·≥·):=hsort.drop
  have hfs:front.Pairwise (·≥·):=hsort.take
  have hout:=rule.act ks back P hks (hs.z145 hc) hP (by omega) hback hbs
  let ks':=back.map (fun n=>3+2*n)++ks
  have hk':∀k∈ks',2≤ k:=z148 back ks hks
  have hOld:ks.sum≤ ks'.sum:=by dsimp [ks'];rw [List.sum_append];omega
  have hQ':2*gain≤ ks'.sum:=by
   have hb:=z147 ks' hk'
   have hl:ks'.length=count+ks.length:=by simp only [ks',List.length_append,List.length_map,hback]
   have hg:=rule.gain_count
   omega
  obtain ⟨g,hgB,hout',hP',hG'⟩:=ih ks' front P hk' hout (by omega) hQ' hfront hfs
  have he:front.map (fun n=>3+2*n)++ks'=Hs.map (fun n=>3+2*n)++ks:=by
   dsimp [ks',front,back]
   rw [←List.append_assoc,←List.map_append,List.take_append_drop]
  exact ⟨g,hgB,by simpa only [he] using hout',
   by simpa only [he] using hP',by simpa only [he] using hG'⟩
end C3.G
namespace C3.G
open C3.B C3.BalancedShell
theorem z149 (h:ℕ) (h3:T h%3≠0):Y33 (5*h+3) (4*h+2) (h+1) where
 count_pos:=by omega
 gain_count:=by omega
 charged:=by omega
 act:=by
  intro ks Hs P hks hs hP hQ hlen hsort
  obtain ⟨N,e,hi,hp,hq,hcard⟩:=hs.card
  have hL:∀i,2≤ Y22 ks i:=by
   intro i
   exact hks _ (List.getElem_mem i.isLt)
  have hN:3*T h≤ N:=by dsimp [T];omega
  have hlen':Hs.length=2*T h:=by dsimp [T];omega
  let H:Fin (2*T h)→ℕ:=fun i=>Hs[i.val]'(by omega)
  have he:List.ofFn H=Hs:=by
   apply List.ext_getElem
   ·simpa only [List.length_ofFn] using hlen'.symm
   ·intro i h1 h2
    simp only [List.getElem_ofFn,H]
  have hH:∀i j,i.val≤ j.val→ H j≤ H i:=by
   intro i j hij
   by_cases heq:i.val=j.val
   ·have heq':i=j:=Fin.ext heq
    subst j
    exact le_refl _
   ·have hij':i.val< j.val:=by omega
    have hh:=hsort.rel_get_of_lt (a:=⟨i.val,by omega⟩) (b:=⟨j.val,by omega⟩) hij'
    simpa only [H,List.get_eq_getElem] using hh
  have res:=Balanced.z137 h (2*T h) hL (le_refl _) h3 hN
   (le_refl _) (by omega) e hi hp hq
   (Fin.append H (fun _:Fin ks.length=>0))
   (z143 H hH) (z144 H)
  rw [z142] at res
  obtain ⟨K,f,hf,hp',hq'⟩:=res
  have out:=Y36.ofFn f hf hp' hq'
  rw [List.ofFn_fin_append] at out
  have ho:List.ofFn (Y22 ks)=ks:=List.ofFn_getElem
  rw [ho] at out
  have hmap:=List.ofFn_comp' H (fun n=>3+2*n)
  rw [he] at hmap
  rw [hmap] at out
  exact out
end C3.G
namespace C3.O
open C3.B
structure Data (T cost gain:ℕ) where
 pos:0< T
 gain_pos:0< gain
 gain_le:gain≤ T
 charged:T+gain≤ cost
 p:Fin T≃ Fin T
 sums:Injective (fun i:Fin T=>i.val+(p i).val)
 diags:Injective (fun i:Fin T=>((p i).val:ℤ)-i.val)
 first:∀i:Fin T,i.val≠0→((p i).val:ℤ)-i.val<((p ⟨0,pos⟩).val:ℤ)
 lower:∀i:Fin T,(gain:ℤ)≤(2*T:ℤ)-1-i.val-(p i).val
 upper:∀i:Fin T,(2*T:ℤ)-1-i.val-(p i).val<(cost:ℤ)
abbrev Outer (T:ℕ):=Fin T×Fin 3
abbrev Y11 (T N:ℕ):=Outer T⊕Fin N
def label {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ):Y11 T N→ℕ
 | .inl (i,j)=>if j.val=0 then i.val else if j.val=1 then N+3*T-1-i.val else 2*T-1-(d.p i).val
 | .inr x=>x.val+2*T
def delta {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ) (old:Fin N→ℤ):Y11 T N→ℤ
 | .inl (i,j)=>if j.val=0 then (N:ℤ)+3*T-1-2*i.val else
  if j.val=1 then -((N:ℤ)+T+(d.p i).val-i.val) else -((2*T:ℤ)-1-i.val-(d.p i).val)
 | .inr x=>old x
theorem z8 {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ) (v:Y11 T N):
  label d N v< N+3*T:=by
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have ht:=d.pos
  dsimp [label]
  split_ifs <;> omega
 | inr x=>have hx:=x.isLt;dsimp [label];omega
theorem z9 {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ):
  Injective (label d N):=by
 intro v w he
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  cases w with
  | inl w=>
   obtain ⟨k,l⟩:=w
   have hk:=k.isLt
   have hq:=(d.p k).isLt
   have hj:=j.isLt
   have hl:=l.isLt
   have ht:=d.pos
   dsimp [label] at he
   apply congrArg Sum.inl
   apply Prod.ext
   ·change i=k
    apply Fin.ext
    fin_cases j <;> fin_cases l <;> norm_num [label] at he <;> try omega
    have hh:d.p i=d.p k:=Fin.ext (by omega)
    exact congrArg Fin.val (d.p.injective hh)
   ·change j=l
    fin_cases j <;> fin_cases l <;> norm_num [label] at he ⊢ <;> omega
  | inr x=>have hx:=x.isLt;dsimp [label] at he;split_ifs at he <;> omega
 | inr x=>
  have hx:=x.isLt
  cases w with
  | inl w=>
   obtain ⟨k,l⟩:=w
   have hk:=k.isLt
   have hp:=(d.p k).isLt
   dsimp [label] at he
   split_ifs at he <;> omega
  | inr y=>exact congrArg Sum.inr (Fin.ext (by dsimp [label] at he;omega))
def labelEquiv {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ):Y11 T N≃ Fin (N+3*T):=by
 let f:Y11 T N→ Fin (N+3*T):=fun v=>⟨label d N v,z8 d N v⟩
 have hi:Injective f:=fun v w h=>z9 d N (congrArg Fin.val h)
 exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
  ⟨hi,by simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega⟩)
theorem z150 {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ) (v:Y11 T N):
 (labelEquiv d N v).val=label d N v:=rfl
def Y25 {T N:ℕ} (old:Fin N→ Fin N):Y11 T N→ Y11 T N
 | .inl (i,j)=>.inl (i,C3.G.rot j)
 | .inr x=>.inr (old x)
theorem z151 {T cost gain N:ℕ} (d:Data T cost gain) (old:Fin N→ Fin N)
  (v:Y11 T N):
  ((label d N (Y25 old v):ℕ):ℤ)-label d N v=
   delta d N (fun x=>((old x).val:ℤ)-x.val) v:=by
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have ht:=d.pos
  fin_cases j <;> simp [label,Y25,C3.G.rot,delta] <;> omega
 | inr x=>simp only [label,Y25,delta,Nat.cast_add];omega
theorem z90 {T cost gain N:ℕ} (d:Data T cost gain) (hN:cost≤ N)
  (old:Fin N→ℤ) (hi:Injective old)
  (hb:∀x,-(N:ℤ)< old x∧old x<(N:ℤ)) (hg:Y0 cost old):
  Injective (delta d N old):=by
 intro v w he
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi':=i.isLt
  have hp:=(d.p i).isLt
  have low:=d.lower i
  have up:=d.upper i
  have ht:=d.pos
  have hgp:=d.gain_pos
  cases w with
  | inl w=>
   obtain ⟨k,l⟩:=w
   have hk:=k.isLt
   have hq:=(d.p k).isLt
   have low':=d.lower k
   have up':=d.upper k
   have hj:=j.isLt
   have hl:=l.isLt
   dsimp [delta] at he
   apply congrArg Sum.inl
   apply Prod.ext
   ·change i=k
    have heq:i=k:=by
     split_ifs at he
     ·exact Fin.ext (by omega)
     ·omega
     ·omega
     ·omega
     ·apply d.diags
      change ((d.p i).val:ℤ)-i.val=((d.p k).val:ℤ)-k.val
      omega
     ·omega
     ·omega
     ·omega
     ·apply d.sums
      change i.val+(d.p i).val=k.val+(d.p k).val
      omega
    exact heq
   ·change j=l
    apply Fin.ext
    change j.val=l.val
    split_ifs at he <;> omega
  | inr x=>
   have hb':=hb x
   have hg':=hg x
   dsimp [delta] at he
   split_ifs at he <;> omega
 | inr x=>
  have hb':=hb x
  have hg':=hg x
  cases w with
  | inl w=>
   obtain ⟨k,l⟩:=w
   have hk:=k.isLt
   have hp:=(d.p k).isLt
   have low:=d.lower k
   have up:=d.upper k
   have ht:=d.pos
   have hgp:=d.gain_pos
   dsimp [delta] at he
   split_ifs at he <;> omega
  | inr y=>exact congrArg Sum.inr (hi he)
theorem z152 {T cost gain N P:ℕ} (d:Data T cost gain) (hPN:P≤ N)
  (old:Fin N→ℤ) (hp:Y1 P old):Y1 P (delta d N old):=by
 intro v
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have lo:=d.lower i
  have ht:=d.pos
  have hg:=d.gain_pos
  dsimp [delta]
  split_ifs <;> omega
 | inr x=>exact hp x
theorem z153 {T cost gain N:ℕ} (d:Data T cost gain) (hGN:gain≤ N)
  (old:Fin N→ℤ) (hq:Y0 cost old):Y0 gain (delta d N old):=by
 intro v
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have lo:=d.lower i
  have ht:=d.pos
  have hg:=d.gain_pos
  dsimp [delta]
  split_ifs <;> omega
 | inr x=>have hx:=hq x;have hh:=d.charged;change 0≤ old x∨old x≤-(gain:ℤ);omega
end C3.O
namespace C3.O
open C3.B
def port {T N:ℕ}:Y11 T N→ Prop
 | .inl v=>v.2.val=0
 | .inr _=>False
theorem z154 {T cost gain N:ℕ} (d:Data T cost gain)
  (old:Fin N→ℤ) (hb:∀x,-(N:ℤ)< old x∧old x<(N:ℤ))
  (v:Y11 T N) (hv:¬port v):
  -((N:ℤ)+2*T)< -delta d N old v∧-delta d N old v<(N:ℤ)+2*T:=by
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have hj:=j.isLt
  have ht:=d.pos
  have lo:=d.lower i
  have hgp:=d.gain_pos
  change ¬j.val=0 at hv
  dsimp [delta]
  split_ifs <;> omega
 | inr x=>have hx:=hb x;have ht:=d.pos;change -((N:ℤ)+2*T)< -old x∧-old x<(N:ℤ)+2*T;omega
theorem z155 {T cost gain N:ℕ} (d:Data T cost gain)
  (v:Y11 T N):
  label d N v=N+3*T-1↔v=Sum.inl (⟨0,d.pos⟩,(1:Fin 3)):=by
 constructor
 ·intro hv
  apply z9 d N
  simpa [label] using hv
 ·intro hv
  subst v
  simp [label]
theorem z156 {T cost gain N:ℕ} (d:Data T cost gain) (hN:cost≤ N)
  (old:Fin N→ℤ) (hb:∀x,-(N:ℤ)< old x∧old x<(N:ℤ))
  (v w:Y11 T N) (hw:label d N w=N+3*T-1)
  (hv:label d N v≠N+3*T-1):
  delta d N old w< delta d N old v:=by
 have hw':w=Sum.inl (⟨0,d.pos⟩,(1:Fin 3)):=(z155 d w).mp hw
 subst w
 change -((N:ℤ)+T+(d.p ⟨0,d.pos⟩).val-0)< delta d N old v
 have ht:=d.pos
 have hcost:=d.charged
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have hj:=j.isLt
  have lo:=d.lower i
  have up:=d.upper i
  have hgp:=d.gain_pos
  by_cases hj1:j.val=1
  ·have hi0:i.val≠0:=by
    intro hi0
    apply hv
    simp only [label]
    rw [if_neg (by omega),if_pos hj1]
    omega
   have hf:=d.first i hi0
   dsimp [delta]
   rw [if_neg (by omega),if_pos hj1]
   omega
  ·dsimp [delta]
   split_ifs <;> omega
 | inr x=>have hh:=hb x;change -((N:ℤ)+T+(d.p ⟨0,d.pos⟩).val-0)< old x;omega
end C3.O
namespace C3.G.O
open C3.B
def Y7 {q:ℕ} (T:ℕ) (L:Fin q→ℕ):Fin T⊕Fin q→ℕ:=Sum.elim (fun _=>3) L
def padded {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (i:Fin (T+q)):ℕ:=Y7 T L (finSumFinEquiv.symm i)
def leftEquiv {q:ℕ} (T:ℕ) (L:Fin q→ℕ):
  Vert (padded T L)≃Σi:Fin T⊕Fin q,Fin (Y7 T L i):=
 Equiv.sigmaCongrLeft (β:=fun i=>Fin (Y7 T L i)) finSumFinEquiv.symm
def Y17 {q:ℕ} (T:ℕ) (L:Fin q→ℕ):
  (Σi:Fin T⊕Fin q,Fin (Y7 T L i))≃ C3.O.Outer T⊕Vert L:=
 (Equiv.sumSigmaDistrib (fun i=>Fin (Y7 T L i))).trans
  (Equiv.sumCongr (Equiv.sigmaEquivProd (Fin T) (Fin 3)) (Equiv.refl (Vert L)))
def components {q:ℕ} (T:ℕ) (L:Fin q→ℕ):
 Vert (padded T L)≃ C3.O.Outer T⊕Vert L:=(leftEquiv T L).trans (Y17 T L)
def sumStep {q T:ℕ} {L:Fin q→ℕ} (v:Σi:Fin T⊕Fin q,Fin (Y7 T L i)):
 Σi:Fin T⊕Fin q,Fin (Y7 T L i):=⟨v.1,rot v.2⟩
def Y30 {q T:ℕ} {L:Fin q→ℕ}:
  C3.O.Outer T⊕Vert L→ C3.O.Outer T⊕Vert L
 | .inl (i,j)=>.inl (i,rot j)
 | .inr v=>.inr (step v)
theorem z121 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (v:Vert (padded T L)):
  components T L (step v)=Y30 (components T L v):=by
 have right:∀w:Σi:Fin T⊕Fin q,Fin (Y7 T L i),
   Y17 T L (sumStep w)=Y30 (Y17 T L w):=by
  rintro ⟨i,j⟩
  cases i <;> rfl
 exact right (leftEquiv T L v)
theorem z122 {q:ℕ} (T:ℕ) {L:Fin q→ℕ} (hL:∀i,2≤ L i):∀i,2≤ padded T L i:=by
 intro i
 dsimp [padded]
 cases finSumFinEquiv.symm i with
 | inl j=>change 2≤3;decide
 | inr j=>exact hL j
theorem z123 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (j:Fin T):padded T L (Fin.castAdd q j)=3:=by
 simp only [padded,finSumFinEquiv_symm_apply_castAdd,Y7,Sum.elim_inl]
theorem z124 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (j:Fin T)
  (p:Fin (padded T L (Fin.castAdd q j))):
  components T L ⟨Fin.castAdd q j,p⟩=
   Sum.inl (j,⟨p.val,by simpa only [z123] using p.isLt⟩):=by
 rcases p with ⟨p,hp⟩
 change Y17 T L ⟨finSumFinEquiv.symm (Fin.castAdd q j),⟨p,hp⟩⟩=_
 have hi:finSumFinEquiv.symm (Fin.castAdd q j)=Sum.inl j:=finSumFinEquiv_symm_apply_castAdd j
 have hs:(⟨finSumFinEquiv.symm (Fin.castAdd q j),⟨p,hp⟩⟩:
   Σi:Fin T⊕Fin q,Fin (Y7 T L i))=
   ⟨Sum.inl j,⟨p,by simpa only [z123,Y7,Sum.elim_inl] using hp⟩⟩:=by
  apply Sigma.ext hi
  exact (Fin.heq_ext_iff (congrArg (Y7 T L) hi)).2 rfl
 rw [hs]
 rfl
def Y5 {q N:ℕ} (T:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N):
  Vert (padded T L)≃ C3.O.Y11 T N:=
 (components T L).trans (Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e)
def Y2 {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N) (x:Fin N):Fin N:=e (step (e.symm x))
theorem z125 {q N:ℕ} (T:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  Y5 T e (step v)=C3.O.Y25 (Y2 e) (Y5 T e v):=by
 change (Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e) (components T L (step v))=
  C3.O.Y25 (Y2 e)
   ((Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e) (components T L v))
 rw [z121]
 generalize components T L v=w
 cases w with
 | inl v=>rfl
 | inr v=>change Sum.inr (e (step v))=Sum.inr (e (step (e.symm (e v))));rw [Equiv.symm_apply_apply]
def baseLabel {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  {L:Fin q→ℕ} (e:Vert L≃ Fin N):Vert (padded T L)≃ Fin (N+3*T):=
 (Y5 T e).trans (C3.O.labelEquiv d N)
def Y23 {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
 {L:Fin q→ℕ} (e:Vert L≃ Fin N):Vert (padded T L)≃ Fin (N+3*T):=reflectedLabel (baseLabel d e)
theorem base_diff {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  diff (baseLabel d e) v=C3.O.delta d N (fun x=>diff e (e.symm x)) (Y5 T e v):=by
 change ((C3.O.labelEquiv d N (Y5 T e (step v))).val:ℤ)-
  (C3.O.labelEquiv d N (Y5 T e v)).val=_
 rw [z125]
 simp only [C3.O.z150]
 have hh:=C3.O.z151 d (Y2 e) (Y5 T e v)
 simpa only [Y2,diff,Equiv.apply_symm_apply] using hh
theorem seed_diff {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  diff (Y23 d e) v=-C3.O.delta d N (fun x=>diff e (e.symm x)) (Y5 T e v):=by
 rw [Y23,z75,base_diff]
theorem z157 {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  (Y23 d e v).val=(N+3*T)-1-C3.O.label d N (Y5 T e v):=by
 change ((baseLabel d e v).rev).val=_
 rw [Fin.val_rev]
 change N+3*T-(C3.O.label d N (Y5 T e v)+1)=
  N+3*T-1-C3.O.label d N (Y5 T e v)
 omega
def Y19 {q T:ℕ} {L:Fin q→ℕ}:C3.O.Outer T⊕Vert L→ Fin (T+q)
 | .inl v=>Fin.castAdd q v.1
 | .inr v=>Fin.natAdd T v.1
def Y16 {q T:ℕ} {L:Fin q→ℕ}:C3.O.Outer T⊕Vert L→ℕ
 | .inl v=>v.2.val
 | .inr v=>v.2.val
theorem z128 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (v:Vert (padded T L)):
  Y19 (components T L v)=v.1:=by
 have hh:∀w:Σi:Fin T⊕Fin q,Fin (Y7 T L i),
   Y19 (Y17 T L w)=finSumFinEquiv w.1:=by rintro ⟨i,j⟩;cases i <;> rfl
 change Y19 (Y17 T L (leftEquiv T L v))=v.1
 rw [hh]
 exact finSumFinEquiv.apply_symm_apply v.1
theorem z129 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (v:Vert (padded T L)):
  Y16 (components T L v)=v.2.val:=by
 have hh:∀w:Σi:Fin T⊕Fin q,Fin (Y7 T L i),
   Y16 (Y17 T L w)=w.2.val:=by rintro ⟨i,j⟩;cases i <;> rfl
 change Y16 (Y17 T L (leftEquiv T L v))=v.2.val
 rw [hh]
 rfl
theorem z131 {q N T:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  C3.O.port (Y5 T e v)↔isPort T v:=by
 have hi:=congrArg Fin.val (z128 T L v)
 have hp:=z129 T L v
 change C3.O.port ((Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e) (components T L v))↔_
 cases he:components T L v with
 | inl w=>
  simp only [he,Y19,Fin.val_castAdd] at hi
  simp only [he,Y16] at hp
  change w.2.val=0↔v.1.val< T∧v.2.val=0
  have hw:=w.1.isLt
  omega
 | inr w=>
  simp only [he,Y19,Fin.val_natAdd] at hi
  change False↔v.1.val< T∧v.2.val=0
  change T+w.1.val=v.1.val at hi
  constructor
  ·intro hh;exact hh.elim
  ·rintro ⟨hh,_⟩
   have hle:T≤ v.1.val:=calc T≤ T+w.1.val:=Nat.le_add_right _ _
    _=v.1.val:=hi
   exact (Nat.not_lt_of_ge hle) hh
theorem z158 {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  (hN:cost≤ N) {L:Fin q→ℕ} (e:Vert L≃ Fin N) (hi:Injective (diff e))
  (hq:Y0 cost (diff e)):Injective (diff (Y23 d e)):=by
 apply z76
 intro v w he
 apply (Y5 T e).injective
 have hb:∀x:Fin N,-(N:ℤ)< diff e (e.symm x)∧diff e (e.symm x)<(N:ℤ):=by
  intro x
  have h1:=(e (e.symm x)).isLt
  have h2:=(e (step (e.symm x))).isLt
  dsimp [diff]
  omega
 apply C3.O.z90 d hN (fun x=>diff e (e.symm x))
  (fun x y h=>e.symm.injective (hi h)) hb (fun x=>hq (e.symm x))
 simpa only [base_diff] using he
def canonicalState {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  (hN:cost≤ N) {L:Fin q→ℕ} (hL:∀i,2≤ L i) (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hq:Y0 cost (diff e)):
  Y38 (padded T L) (N+3*T) T where
 hL:=z122 T hL
 active:=by omega
 room:=by have ht:=d.pos;have hh:=d.charged;have hg:=d.gain_pos;omega
 f:=Y23 d e
 inj:=z158 d hN e hi hq
 ports:=by
  intro i
  constructor
  ·rw [z157]
   have hc:=z124 T L i ⟨0,by rw [z123];decide⟩
   change (N+3*T)-1-C3.O.label d N
    ((Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e)
     (components T L ⟨Fin.castAdd q i,⟨0,_⟩⟩))=_
   rw [hc]
   simp [C3.O.label]
  ·rw [z157]
   have hc:=z124 T L i ⟨1,by rw [z123];decide⟩
   change (N+3*T)-1-C3.O.label d N
    ((Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e)
     (components T L ⟨Fin.castAdd q i,⟨1,_⟩⟩))=_
   rw [hc]
   simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply,C3.O.label,Fin.val_one,one_ne_zero,if_false,if_true]
   have ht:=d.pos
   have hh:=i.isLt
   omega
 bound:=by
  intro v hv
  have hb:∀x:Fin N,-(N:ℤ)< diff e (e.symm x)∧diff e (e.symm x)<(N:ℤ):=by
   intro x
   have h1:=(e (e.symm x)).isLt
   have h2:=(e (step (e.symm x))).isLt
   dsimp [diff]
   omega
  rw [seed_diff]
  have hh:=C3.O.z154 d _ hb (Y5 T e v) (fun hh=>hv ((z131 e v).mp hh))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 maximum:=by
  intro v w hw hv
  have hb:∀x:Fin N,-(N:ℤ)< diff e (e.symm x)∧diff e (e.symm x)<(N:ℤ):=by
   intro x
   have h1:=(e (e.symm x)).isLt
   have h2:=(e (step (e.symm x))).isLt
   dsimp [diff]
   omega
  have hwval:=z157 d e w
  have hvval:=z157 d e v
  have hwb:=C3.O.z8 d N (Y5 T e w)
  have hvb:=C3.O.z8 d N (Y5 T e v)
  have htop:C3.O.label d N (Y5 T e w)=N+3*T-1:=by omega
  have hnot:C3.O.label d N (Y5 T e v)≠N+3*T-1:=by omega
  have hh:=C3.O.z156 d hN _ hb (Y5 T e v) (Y5 T e w) htop hnot
  rw [seed_diff,seed_diff]
  omega
end C3.G.O
namespace C3.G.O
open C3.B
theorem z137 {q N T cost gain P:ℕ} (d:C3.O.Data T cost gain)
  (hN:cost≤ N) (hPN:P≤ N) {L:Fin q→ℕ} (hL:∀i,2≤ L i) (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hp:Y1 P (diff e)) (hq:Y0 cost (diff e))
  (H:Fin (T+q)→ℕ) (hm:∀i j,i.val≤ j.val→ H j≤ H i) (ht:Terminal H T):
  ∃K,∃f:Vert (fun i=>padded T L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y1 P (diff f)∧Y0 gain (diff f):=by
 let st:=canonicalState d hN hL e hi hq
 have hh:=d.charged
 have hs:Y32 gain P (padded T L) (N+3*T) T:=by
  refine ⟨by omega,by omega,Or.inr ⟨st,?_,?_⟩⟩
  ·intro v
   change diff (Y23 d e) v≤0∨(gain:ℤ)≤ diff (Y23 d e) v
   rw [seed_diff]
   have hx:=C3.O.z153 d (by omega) (fun x=>diff e (e.symm x))
    (fun x=>hq (e.symm x)) (Y5 T e v)
   omega
  ·intro v
   change 0≤ diff (Y23 d e) v∨diff (Y23 d e) v≤-(P:ℤ)
   rw [seed_diff]
   have hx:=C3.O.z152 d hPN (fun x=>diff e (e.symm x))
    (fun x=>hp (e.symm x)) (Y5 T e v)
   omega
 let m:=∑i:Fin (T+q),H i
 have hmax:∀i,H i≤ m:=by intro i;exact Finset.single_le_sum (fun j hj=>Nat.zero_le (H j)) (Finset.mem_univ i)
 obtain ⟨K,f,hf,hg,hp'⟩:=z134 m H hm hmax hs ht
 exact ⟨K,reflectedLabel f,z76 f hf,
  z78 f hp',z77 f hg⟩
theorem z141 {q:ℕ} (T:ℕ) (L:Fin q→ℕ):padded T L=Fin.append (fun _:Fin T=>3) L:=by
 funext i
 refine Fin.addCases ?_ ?_ i
 ·intro j
  rw [z123,Fin.append_left]
 ·intro j
  simp only [padded,finSumFinEquiv_symm_apply_natAdd,Y7,Sum.elim_inr,Fin.append_right]
theorem z142 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (H:Fin T→ℕ):
  (fun i=>padded T L i+2*Fin.append H (fun _:Fin q=>0) i)=Fin.append (fun j=>3+2*H j) L:=by
 funext i
 rw [z141]
 refine Fin.addCases ?_ ?_ i
 ·intro j;simp only [Fin.append_left]
 ·intro j;simp only [Fin.append_right,Nat.mul_zero,Nat.add_zero]
theorem rule {T cost gain:ℕ} (d:C3.O.Data T cost gain):Y33 cost T gain where
 count_pos:=d.pos
 gain_count:=d.gain_le
 charged:=d.charged
 act:=by
  intro ks Hs P hks hs hP hQ hlen hsort
  obtain ⟨N,e,hi,hp,hq,hcard⟩:=hs.card
  have hL:∀i,2≤ Y22 ks i:=by intro i;exact hks _ (List.getElem_mem i.isLt)
  let H:Fin T→ℕ:=fun i=>Hs[i.val]'(by omega)
  have he:List.ofFn H=Hs:=by
   apply List.ext_getElem
   ·simpa only [List.length_ofFn] using hlen.symm
   ·intro i h1 h2;simp only [List.getElem_ofFn,H]
  have hH:∀i j,i.val≤ j.val→ H j≤ H i:=by
   intro i j hij
   by_cases heq:i.val=j.val
   ·have heq':i=j:=Fin.ext heq;subst j;exact le_refl _
   ·have hij':i.val< j.val:=by omega
    have hh:=hsort.rel_get_of_lt (a:=⟨i.val,by omega⟩) (b:=⟨j.val,by omega⟩) hij'
    simpa only [H,List.get_eq_getElem] using hh
  have res:=z137 d (by omega) (by omega) hL e hi hp hq
   (Fin.append H (fun _:Fin ks.length=>0))
   (z143 H hH) (z144 H)
  rw [z142] at res
  obtain ⟨K,f,hf,hp',hq'⟩:=res
  have out:=Y36.ofFn f hf hp' hq'
  rw [List.ofFn_fin_append] at out
  have ho:List.ofFn (Y22 ks)=ks:=List.ofFn_getElem
  rw [ho] at out
  have hmap:=List.ofFn_comp' H (fun n=>3+2*n)
  rw [he] at hmap
  rw [hmap] at out
  exact out
end C3.G.O
namespace C3.G
open C3.B
def Y35 (B P Q R:ℕ):Prop:=
 (∃a b,a+b=R∧Y34 0 Q a∧Y34 B P b)∨
 (∃a b,a+b=R∧Y34 0 P a∧Y34 B Q b)
theorem Y34.weaken {B B' G R:ℕ} (h:Y34 B G R) (hB:B'≤ B):Y34 B' G R:=by
 induction h with
 | nil G hg=>exact .nil G (by omega)
 | step rule hc tail ih=>exact .step rule hc ih
theorem z159 {B P Q a b:ℕ} (pa:Y34 0 Q a) (pb:Y34 B P b)
  (ks Hs:List ℕ) (hks:∀k∈ks,2≤ k) (hs:Y36 ks P Q)
  (hP:2*P≤ ks.sum) (hQ:2*Q≤ ks.sum)
  (hlen:Hs.length=a+b) (hsort:Hs.Pairwise (·≥·)):
  ∃p q,B≤ q∧Y36 (Hs.map (fun n=>3+2*n)++ks) p q∧
   2*p≤(Hs.map (fun n=>3+2*n)++ks).sum∧2*q≤(Hs.map (fun n=>3+2*n)++ks).sum:=by
 let front:=Hs.take b
 let back:=Hs.drop b
 have hf:front.length=b:=by simp only [front,List.length_take];omega
 have hb:back.length=a:=by simp only [back,List.length_drop];omega
 have hfs:front.Pairwise (·≥·):=hsort.take
 have hbs:back.Pairwise (·≥·):=hsort.drop
 obtain ⟨g0,hg0,hs0,hP0,hg0b⟩:=pa.sound ks back P hks hs hP hQ hb hbs
 let ks':=back.map (fun n=>3+2*n)++ks
 have hk':∀k∈ks',2≤ k:=z148 back ks hks
 obtain ⟨g1,hg1,hs1,hg0',hg1b⟩:=pb.sound ks' front g0 hk' hs0.reflect hg0b hP0 hf hfs
 have he:front.map (fun n=>3+2*n)++ks'=Hs.map (fun n=>3+2*n)++ks:=by
  dsimp [ks',front,back]
  rw [←List.append_assoc,←List.map_append,List.take_append_drop]
 exact ⟨g0,g1,hg1,by simpa only [he] using hs1,
  by simpa only [he] using hg0',by simpa only [he] using hg1b⟩
theorem Y35.sound {B P Q R:ℕ} (h:Y35 B P Q R) (ks Hs:List ℕ)
  (hks:∀k∈ks,2≤ k) (hs:Y36 ks P Q) (hP:2*P≤ ks.sum) (hQ:2*Q≤ ks.sum)
  (hlen:Hs.length=R) (hsort:Hs.Pairwise (·≥·)):
  ∃p q,B≤ q∧Y36 (Hs.map (fun n=>3+2*n)++ks) p q∧
   2*p≤(Hs.map (fun n=>3+2*n)++ks).sum∧2*q≤(Hs.map (fun n=>3+2*n)++ks).sum:=by
 rcases h with ⟨a,b,hab,pa,pb⟩|⟨a,b,hab,pa,pb⟩
 ·exact z159 pa pb ks Hs hks hs hP hQ (by omega) hsort
 ·exact z159 pa pb ks Hs hks hs.reflect hQ hP (by omega) hsort
end C3.G
namespace C3.R
inductive Stack:ℕ→ℕ→ Prop
 | nil (G:ℕ) (hG:2≤ G):Stack G 0
 | step (G h R:ℕ) (h3:(2*h+1)%3≠0) (hroom:5*h+3≤ G)
  (tail:Stack (h+1) R):Stack G (4*h+2+R)
theorem Stack.mono {G G' R:ℕ} (hs:Stack G R) (hG:G≤ G'):Stack G' R:=by
 cases hs with
 | nil G hG0=> exact Stack.nil G' (by omega)
 | step G h R h3 hroom tail=> exact Stack.step G' h R h3 (by omega) tail
def total:List ℕ→ℕ
 | []=> 0
 | h::hs=> 4*h+2+total hs
def verify (G:ℕ):List ℕ→ Bool
 | []=> decide (2≤ G)
 | h::hs=> decide ((2*h+1)%3≠0∧5*h+3≤ G) && verify (h+1) hs
theorem z160 (hs:List ℕ):∀G,verify G hs=true→ Stack G (total hs):=by
 induction hs with
 | nil=> intro G h;exact Stack.nil G (by simpa only [verify,decide_eq_true_eq] using h)
 | cons h hs ih=>
  intro G hh
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact Stack.step G h (total hs) hh.1.1 hh.1.2 (ih (h+1) hh.2)
structure Cert where
 count:ℕ
 gap:ℕ
 steps:List ℕ
def valid (c:Cert):Bool:=
 decide (total c.steps=c.count∧c.gap=(100*c.count+8098)/99) && verify c.gap c.steps
def offset (n:ℕ):ℕ:=get64 6 (fun b=>(if b < 23 then (if b < 11 then (if b < 5 then (if b < 2 then (if b < 1 then 0x41c31c40031831840021821830021421420001421020001011000000c00c00000c00c0000080080000080040000000 else 0x3843450043433440033033040053033030052c32c50042c42850042832840032432440022422430052032020042021c5) else (if b < 3 then 0x850c41440850871040840060c40c70050c50c60050850850040840450044034040063c43c40053c33c6005385385004 else (if b < 4 then 0xc80860c51071051080c70c61070c60860c70850850c60c50850850c70850851471041071460c60c71050c50c60c5085 else 0x1461891081081481071071080c70c61071460c60c71080c61061081061481071071080c70c61070c60860c71050c50c6))) else (if b < 8 then (if b < 6 then 0xca1080c80c90c81080c80c714708814a1071071890c70ca1480c80c91080880881071071081471061071490c7107148 else (if b < 7 then 0x1490c90ca1080c810910b10914810a10810b0ca0c910a0c90890ca1080c80c90c80880c818a14810814a10710a1490c9 else 0x10914a18c14a18a14b14918c10b10b14b10a10a10b14a10910a1490c910a14b14918910b10914b10a10a10b0ca0c910a)) else (if b < 9 then 0x10b14d10a10d14c0cc0cd10b14b10c0cb14b0cb18a14a10b18d10a10a18c0ca0cd14b0cb0cc10b10b14b18a14a10b14a else (if b < 10 then 0x10d10d10e14d10c10d14c0cc10d14b14b18c10e10c14b10d10b10e0cd0cc10d14c0cc0cd10b0cb10c18b14b14b18d14b else 0x14e14e18d14d14e18d18c1cd18f14d18d14e14c18f10e10e14e18d14d10e14d10c14d18c14c18d14e14c18c10e10c14e)))) else (if b < 17 then (if b < 14 then (if b < 12 then 0x18f18e14e14e19014e10e15010d11014f14f11010e18e10f18e14e14e1cd14d10e19010d10d18f0cd0d014e14e18f18e else (if b < 13 then 0x14214218310510314218414210514410314418314318414214218310210214211010210215010111014f0cf1101ce18e else 0x1441841c51831861851451851c41c41c51841831c41831431841451431831851431451841441451841831c4183143184)) else (if b < 15 then 0x1442051841841c41831831841431421831441031431841421461841041c51831831c51431421c4142102184103104186 else (if b < 16 then 0x1841831c41831431841441431831841431431841441451841831c4183143184142142183104103142183142103146104 else 0x1441051861841c42051841851c51851c61c51c52051c41c41c51841831c41851441841c41831841851451851c41c41c5))) else (if b < 20 then (if b < 18 then 0x1431841441452041c31c42031831841c21821831841431421831c21431441c31442031831842021821831c21421421c4 else (if b < 19 then 0x1c41c52031c31c41c31831831c41831431841c21831841841451831c31c41c31831831c2182143184142142183182143 else 0x1821831c41451451c41c41c52041c41c52051861c52042052441c41c52031c31c41c51841831c42031841851c41851c4)) else (if b < 21 then 0x1841c21831841851451852442041c52041c31c42031831841c41831831841c31831842041452041c31c4243183184202 else (if b < 22 then 0x2051861c52042052441c41c52031c31c41c51841831c42031841851c41851c41c41c52031c31c41c31831831c4183143 else 0x1c31c42431831842041851861c51c52052442051c62061c62052452062452042052441c41c52051c41c41c52041c41c5))))) else (if b < 35 then (if b < 29 then (if b < 26 then (if b < 24 then 0x1c51841831c42031841851c51851c62452052052442041c52041c31c42051841841c42031c41852051852442041c5244 else (if b < 25 then 0x2442051c62061c62052452062452042052441c41c52051c41c41c52041c41c52051861c52042052441c41c52031c31c4 else 0x2052052842041c52441c31c42451861872052052462452062062462072062462462852452062452042052461c51c5205)) else (if b < 27 then 0x2431c41c32021c41c21c52041c41c52061861c72852452462452052052442041c52061c41c42052041c51c52451c6245 else (if b < 28 then 0x2052032462452052052442042052442432842432032442042032431c51c32052442041c52041c3204243203244202202 else 0x2441c42852432432852032022842041c52461c41c4246204247285245246245205245284284285244243284245204244))) else (if b < 32 then (if b < 30 then 0x2842432032442042032431c41c32032442051c52061c42042c52442442842432432442052032432051c3206244204206 else (if b < 31 then 0x246244284245204245285245246245205245284284285244243284245204244204203244245205205244204205244243 else 0x2842052042832042c32432442c22422432852052052862051c52462442852c62462472852452862852852c5284284285)) else (if b < 33 then 0x2432832842832432432842432032442022032442452052052442042052c42832842c3243244284243243244203203244 else (if b < 34 then 0x2842852c52842842852442442852c52462452842452842842852c3283284285244243284243204245284245244244205 else 0x2432442452852452442c42052c42832843032432442c42452462852052052842852862c62862852c52462852c42c5304)))) else (if b < 41 then (if b < 38 then (if b < 36 then 0x2452842452842842852c32832842852442432842432042452852452462452052453042c42852c42832842c5244244284 else (if b < 37 then 0x3052c63052c42c53062852852c52842852862c62862852c52462852c42c53042842852c52842842852442442852c5246 else 0x2842842c52442452852c52862452c52453042c42853042832843052462472c52452462852862c63062c72862c62862c5)) else (if b < 39 then 0x2862c62862852c52462852c42c53042842852c52842842852442442852c62462472852452863052c52c53042c42852c6 else (if b < 40 then 0x3062c72c63063063453052c63072c52c53062852862c63062c72862c62862c53052c63052c42c53062852852c5284285 else 0x2c52c53062c52852c62842852c62c62872853052863052c52c53442c42853062862873062462472c52c63073072c82c6))) else (if b < 44 then (if b < 42 then 0x3062852852c53042c42852c42832c43032c33042c42c33032852832c52842852862c72862872c6246287345305306305 else (if b < 43 then 0x3453053063052c53053443443453063043443062c43072c52c53063052c52c53042c42c53043033443052c43042c52c3 else 0x3043043443053043042c62c33062c52852c73042c42c63042843453033033452c52c53462c52853072842873062c6307)) else (if b < 45 then 0x3443052c43052c52c53063052c52c53042c42c53043033443052c43042c42c33042852862c53062c52852c62842c4385 else (if b < 46 then 0x3073063473863063073453053463453453853463453453063043453062c63073453053063052c5305344344345306304 else 0x33443853043043443033043052c52c53043442c52c43432c43833033043853053063472c62c53462c5286))))))) n
def steps:ℕ→ℕ→ List ℕ
 | 0,_=>[]
 | fuel+1,R=>if R=0 then [] else
  let h:=R/5+offset (R/2)-1
  h::steps fuel (R-(4*h+2))
def table:List Cert:=(List.range 2801).map (fun i=>
 ⟨400+2*i,(100*(400+2*i)+8098)/99,steps 8 (400+2*i)⟩)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem z161:table.all valid=true:=by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem z162:table.map Cert.count=(List.range 2801).map (fun i=>400+2*i):=by decide
theorem z163 {α:Type*} (xs:List α) (f:α→ Bool) (ha:xs.all f=true)
  (x:α) (hx:x∈xs):f x=true:=by
 induction xs with
 | nil=> cases hx
 | cons y ys ih=>
  simp only [List.all_cons,Bool.and_eq_true] at ha
  rcases List.mem_cons.mp hx with he|he
  ·subst x;exact ha.1
  ·exact ih ha.2 he
theorem base (R G:ℕ) (hlo:400≤ R) (hhi:R≤6000) (heven:R%2=0)
  (hG:100*R+8000≤99*G):Stack G R:=by
 have hm:R∈table.map Cert.count:=by
  rw [z162]
  apply List.mem_map.mpr
  refine ⟨(R-400)/2,?_,?_⟩
  ·apply List.mem_range.mpr
   omega
  ·omega
 obtain ⟨c,hct,hcR⟩:=List.mem_map.mp hm
 have hc:=z163 table valid z161 c hct
 simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hc
 have hs:=z160 c.steps c.gap hc.2
 have hgap:c.gap≤ G:=by omega
 have ht:total c.steps=R:=hc.1.1.trans hcR
 rw [ht] at hs
 exact hs.mono hgap
theorem attainable (R:ℕ):R%2=0→400≤ R→∀G,100*R+8000≤99*G→ Stack G R:=by
 induction R using Nat.strong_induction_on with
 | h R ih=>
  intro heven hlo G hG
  by_cases hsmall:R≤6000
  ·exact base R G hlo hsmall heven hG
  let a:=(100*R+8199)/499
  let h:=a+(if a%3=1 then 1 else 0)
  let r:=R-(4*h+2)
  have hp:4*h+2≤ R∧r< R∧400≤ r∧r%2=0∧
    (2*h+1)%3≠0∧100*r+8000≤99*(h+1)∧5*h+3≤ G:=by
   dsimp [r,h,a]
   split_ifs <;> omega
  have hs:=ih r hp.2.1 hp.2.2.2.1 hp.2.2.1 (h+1) hp.2.2.2.2.2.1
  have hr:4*h+2+r=R:=by dsimp [r];omega
  rw [←hr]
  exact Stack.step G h r hp.2.2.2.2.1 hp.2.2.2.2.2.2 hs
end C3.R
namespace C3.O
def one:Data 1 2 1 where
 pos:=by decide
 gain_pos:=by decide
 gain_le:=by decide
 charged:=by decide
 p:=Equiv.refl _
 sums:=by decide
 diags:=by decide
 first:=by decide
 lower:=by decide
 upper:=by decide
end C3.O
namespace C3.R
theorem Stack.lower {G R:ℕ} (h:Stack G R):2≤ G:=by
 cases h with
 | nil G hG=>exact hG
 | step G h R h3 hroom tail=>omega
theorem Stack.toPlan3 {G R:ℕ} (h:Stack G R):3≤ G→ C3.G.Y34 3 G R:=by
 induction h with
 | nil G hG=>intro h3;exact .nil G h3
 | step G h R h3 hroom tail ih=>
  intro hG
  have hh:=tail.lower
  have hge:2≤ h:=by omega
  exact .step (C3.G.z149 h h3) hroom (ih (by omega))
end C3.R
namespace C3.G
theorem Y34.z164 {G R:ℕ} (h:Y34 3 G R):Y34 0 G (R+1):=by
 induction h with
 | nil G hG=>
  simpa only [Nat.zero_add,Nat.add_zero] using
   (Y34.step (B:=0) (G:=G) (R:=0) (O.rule C3.O.one)
    (by omega) (Y34.nil (B:=0) 1 (by decide)))
 | step rule hc tail ih=>
  simpa only [Nat.add_assoc] using Y34.step rule hc ih
theorem z165 (R:ℕ) (he:R%2=0) (hR:400≤ R)
  (G:ℕ) (hG:100*R+8000≤99*G):Y34 3 G R:=
 (C3.R.attainable R he hR G hG).toPlan3 (by omega)
end C3.G
namespace C3.FrameCert
structure Cert (T cost gain:ℕ) where
 pos:0< T
 perm:ℕ→ℕ
 inverse:ℕ→ℕ
 inverseSum:ℕ→ℕ
 inverseDiag:ℕ→ℕ
namespace Cert
variable {T cost gain:ℕ}
def value (c:Cert T cost gain)(n:ℕ):ℕ:=c.perm n%T
def Point (c:Cert T cost gain)(i:Fin T):Prop:=
 c.inverse (c.value i.val)=i.val∧
 c.inverseSum (i.val+c.value i.val)=i.val∧
 c.inverseDiag (((c.value i.val:ℤ)-i.val+T).toNat)=i.val∧
 (i.val≠0→(c.value i.val:ℤ)-i.val<(c.value 0:ℤ))∧
 (gain:ℤ)≤(2*T:ℤ)-1-i.val-c.value i.val∧
 (2*T:ℤ)-1-i.val-c.value i.val<(cost:ℤ)
instance pointDecidable (c:Cert T cost gain)(i:Fin T):Decidable (c.Point i):=by
 unfold Point
 infer_instance
def valid (c:Cert T cost gain):Bool:=decide
 (0< gain∧gain≤ T∧T+gain≤ cost∧∀i:Fin T,c.Point i)
theorem parts{c:Cert T cost gain}(h:c.valid=true):
 0< gain∧gain≤ T∧T+gain≤ cost∧∀i:Fin T,c.Point i:=of_decide_eq_true h
def pFun (c:Cert T cost gain)(i:Fin T):Fin T:=⟨c.value i.val,Nat.mod_lt _ c.pos⟩
theorem injective{c:Cert T cost gain}(h:c.valid=true):Injective c.pFun:=by
 intro i j he
 apply Fin.ext
 have hp:=parts h
 calc
  i.val=c.inverse (c.value i.val):=(hp.2.2.2 i).1.symm
  _=c.inverse (c.value j.val):=by exact congrArg c.inverse (congrArg Fin.val he)
  _=j.val:=(hp.2.2.2 j).1
def equiv (c:Cert T cost gain)(h:c.valid=true):Fin T≃ Fin T:=
 Equiv.ofBijective c.pFun ((Fintype.bijective_iff_injective_and_card c.pFun).mpr
  ⟨injective h,rfl⟩)
def sound (c:Cert T cost gain)(h:c.valid=true):C3.O.Data T cost gain where
 pos:=c.pos
 gain_pos:=(parts h).1
 gain_le:=(parts h).2.1
 charged:=(parts h).2.2.1
 p:=c.equiv h
 sums:=by
  intro i j he
  change i.val+c.value i.val=j.val+c.value j.val at he
  apply Fin.ext
  calc
   i.val=c.inverseSum (i.val+c.value i.val):=((parts h).2.2.2 i).2.1.symm
   _=c.inverseSum (j.val+c.value j.val):=congrArg c.inverseSum he
   _=j.val:=((parts h).2.2.2 j).2.1
 diags:=by
  intro i j he
  change (c.value i.val:ℤ)-i.val=(c.value j.val:ℤ)-j.val at he
  apply Fin.ext
  calc
   i.val=c.inverseDiag (((c.value i.val:ℤ)-i.val+T).toNat):=((parts h).2.2.2 i).2.2.1.symm
   _=c.inverseDiag (((c.value j.val:ℤ)-j.val+T).toNat):=by rw [he]
   _=j.val:=((parts h).2.2.2 j).2.2.1
 first:=by intro i hi;exact ((parts h).2.2.2 i).2.2.2.1 hi
 lower:=by intro i;exact ((parts h).2.2.2 i).2.2.2.2.1
 upper:=by intro i;exact ((parts h).2.2.2 i).2.2.2.2.2
end Cert
end C3.FrameCert
namespace C3.O.Frames.N1
def cert:C3.FrameCert.Cert 1 2 1 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0) (n)
 inverse:=fun n=>get64 6 (fun b=>0) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 1 2 1:=cert.sound checked
end C3.O.Frames.N1
namespace C3.O.Frames.N4
def cert:C3.FrameCert.Cert 4 7 2 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>274434) (n)
 inverse:=fun n=>get64 6 (fun b=>524481) (n)
 inverseSum:=fun n=>get64 6 (fun b=>2197815360) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>2147758080) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 4 7 2:=cert.sound checked
end C3.O.Frames.N4
namespace C3.O.Frames.N5
def cert:C3.FrameCert.Cert 5 8 3 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>540739) (n)
 inverse:=fun n=>get64 6 (fun b=>33566788) (n)
 inverseSum:=fun n=>get64 6 (fun b=>140727291904) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>8797217095936) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 5 8 3:=cert.sound checked
end C3.O.Frames.N5
namespace C3.O.Frames.N6
def cert:C3.FrameCert.Cert 6 10 3 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>1125384324) (n)
 inverse:=fun n=>get64 6 (fun b=>3222278466) (n)
 inverseSum:=fun n=>get64 6 (fun b=>862360713830400) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>848827305185280) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 6 10 3:=cert.sound checked
end C3.O.Frames.N6
namespace C3.O.Frames.N7
def cert:C3.FrameCert.Cert 7 11 4 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>2216169669) (n)
 inverse:=fun n=>get64 6 (fun b=>206225821830) (n)
 inverseSum:=fun n=>get64 6 (fun b=>55191498002006016) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>3476796642038907264) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 7 11 4:=cert.sound checked
end C3.O.Frames.N7
namespace C3.O.Frames.N8
def cert:C3.FrameCert.Cert 8 13 3 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>13270459097350) (n)
 inverse:=fun n=>get64 6 (fun b=>21994546143619) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x50071001800420c0000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>79624204365204029440) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 8 13 3:=cert.sound checked
end C3.O.Frames.N8
namespace C3.O.Frames.N9
def cert:C3.FrameCert.Cert 9 15 2 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>1724036448784581) (n)
 inverse:=fun n=>get64 6 (fun b=>1984068799713414) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x1c8000003004146001080000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0xc0047102205000180000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 9 15 2:=cert.sound checked
end C3.O.Frames.N9
namespace C3.O.Frames.N10
def cert:C3.FrameCert.Cert 10 16 5 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>18881304372724104) (n)
 inverse:=fun n=>get64 6 (fun b=>90098457097810500) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x51872090000420c4000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x450021800c7004200009000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 10 16 5:=cert.sound checked
end C3.O.Frames.N10
namespace C3.O.Frames.N11
def cert:C3.FrameCert.Cert 11 17 6 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>37181645715689929) (n)
 inverse:=fun n=>get64 6 (fun b=>5766301254259872010) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x1461c824a001083100000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x450021800c7004200009000280) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 11 17 6:=cert.sound checked
end C3.O.Frames.N11
namespace C3.O.Frames.N12
def cert:C3.FrameCert.Cert 12 19 6 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>77337823464410604042) (n)
 inverse:=fun n=>get64 6 (fun b=>442848275365100012229) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x18720928b0000420c4140000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x401820070c020400914028000b000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 12 19 6:=cert.sound checked
end C3.O.Frames.N12
namespace C3.O.Frames.N13
def cert:C3.FrameCert.Cert 13 20 7 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>152296021605198623307) (n)
 inverse:=fun n=>get64 6 (fun b=>0x60070480890ca10b14c) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x61c824a2cc001083105000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x401820070c020400914028000b000300) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 13 20 7:=cert.sound checked
end C3.O.Frames.N13
namespace C3.O.Frames.N14
def cert:C3.FrameCert.Cert 14 22 5 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x2410c51cd2c008418828c) (n)
 inverse:=fun n=>get64 6 (fun b=>0x2001c13422432842c5306) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0xd20000700928b3000420c4146000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400022070c000400914d28600b000300000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 14 22 5:=cert.sound checked
end C3.O.Frames.N14
namespace C3.O.Frames.N15
def cert:C3.FrameCert.Cert 15 24 2 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0xc38008418828d04314724b) (n)
 inverse:=fun n=>get64 6 (fun b=>0xd18e0070480890ca10b14c) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x34e0000000001801c824a2cc001083105000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x460020070cd20438914028000b000300000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 15 24 2:=cert.sound checked
end C3.O.Frames.N15
namespace C3.O.Frames.N16
def cert:C3.FrameCert.Cert 16 25 8 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x4314724b34f00210620a30e) (n)
 inverse:=fun n=>get64 6 (fun b=>0x2002412822c33043453863c7) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x20928b30d38f0000420c41461c0000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400022000c900428014b0063001cd00038000f000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 16 25 8:=cert.sound checked
end C3.O.Frames.N16
namespace C3.O.Frames.N17
def cert:C3.FrameCert.Cert 17 26 9 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x8418828c39004314724b34f) (n)
 inverse:=fun n=>get64 6 (fun b=>0x800904a08b0cc10d14e18f1d0) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x824a2cc34e3d0001083105187000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400022000c900428014b0063001cd00038000f000400) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 17 26 9:=cert.sound checked
end C3.O.Frames.N17
namespace C3.O.Frames.N18
def cert:C3.FrameCert.Cert 18 28 9 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x4314724b34f44008418828c390) (n)
 inverse:=fun n=>get64 6 (fun b=>0x2402812c23033443853c6407448) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x928b30d38f4110000420c41461c8000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020090c028400b14030600d1c038800f000400011000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 18 28 9:=cert.sound checked
end C3.O.Frames.N18
namespace C3.O.Frames.N19
def cert:C3.FrameCert.Cert 19 29 10 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x8418828c3904810c51c92cd3d1) (n)
 inverse:=fun n=>get64 6 (fun b=>0x900a04b08c0cd10e14f1901d1212) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x24a2cc34e3d0452001083105187200000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020090c028400b14030600d1c038800f000400011000480) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 19 29 10:=cert.sound checked
end C3.O.Frames.N19
namespace C3.O.Frames.N20
def cert:C3.FrameCert.Cert 20 31 5 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x3c10c51c92cd4d100210620a30e412) (n)
 inverse:=fun n=>get64 6 (fun b=>0x2c02814c23033443853c6407448489) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x1300000b00028030d38f4114800420c41461c8240000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000cb28400014030600d1d338800f240400011000480000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 20 31 5:=cert.sound checked
end C3.O.Frames.N20
namespace C3.O.Frames.N21
def cert:C3.FrameCert.Cert 21 33 2 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x1250008418828c3904c10c51c92cd3d1) (n)
 inverse:=fun n=>get64 6 (fun b=>0x1325400a04b08c0cd10e14f1901d1212) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x4d400000000000000900a2cc34e3d0452001083105187200000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400022400c028400b15330650d1c038800f000400011000480000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 21 33 2:=cert.sound checked
end C3.O.Frames.N21
namespace C3.O.Frames.N22
def cert:C3.FrameCert.Cert 22 34 11 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x4314724b34f45354008418828c390494) (n)
 inverse:=fun n=>get64 6 (fun b=>0x2c03013423833c44054464874c850954a) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0xb30d38f4114935150000420c41461c824a000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000cb00430014d0063801cf00840025100a480013000500015000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 22 34 11:=cert.sound checked
end C3.O.Frames.N22
namespace C3.O.Frames.N23
def cert:C3.FrameCert.Cert 23 35 12 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x8418828c3904945810c51c92cd3d14d5) (n)
 inverse:=fun n=>get64 6 (fun b=>0xb00c04d08e0cf1101511921d3214255296) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x2cc34e3d04524d4556001083105187209280000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000cb00430014d0063801cf00840025100a480013000500015000580) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 23 35 12:=cert.sound checked
end C3.O.Frames.N23
namespace C3.O.Frames.N24
def cert:C3.FrameCert.Cert 24 37 12 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x4314724b34f45355700210620a30e412516) (n)
 inverse:=fun n=>get64 6 (fun b=>0x3003413823c34044454864c750854958a5cb) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x30d38f4114935155970000420c41461c824a2c0000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000c030400d14038600f1c040801124048a0132c0500015000580017000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 24 37 12:=cert.sound checked
end C3.O.Frames.N24
namespace C3.O.Frames.N25
def cert:C3.FrameCert.Cert 25 38 13 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x8418828c39049459804314724b34f453557) (n)
 inverse:=fun n=>get64 6 (fun b=>0xc00d04e08f0d01111521931d42152562972d8) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0xc34e3d04524d45565d800108310518720928b000000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000c030400d14038600f1c040801124048a0132c0500015000580017000600) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 25 38 13:=cert.sound checked
end C3.O.Frames.N25
namespace C3.O.Frames.N26
def cert:C3.FrameCert.Cert 26 40 5 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x5410c51c92cd3d14d95c008418828c390494598) (n)
 inverse:=fun n=>get64 6 (fun b=>0x3803416423c34044454864c750854958a5cb60c) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x1900000000038000d00f4114935155976000420c41461c824a2cc000000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000c000438d14000600f1c040801125948a0132c050c015000580017000600000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 26 40 5:=cert.sound checked
end C3.O.Frames.N26
namespace C3.O.Frames.N27
def cert:C3.FrameCert.Cert 27 42 2 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x1868008418828c39049459904314724b34f453557) (n)
 inverse:=fun n=>get64 6 (fun b=>0x1931a00d04e08f0d01111521931d42152562972d8) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x65a00000000000000000030034e3d04524d45565d800108310518720928b000000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000cc00400d14038600f1d940869124048a0132c0500015000580017000600000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 27 42 2:=cert.sound checked
end C3.O.Frames.N27
namespace C3.O.Frames.N28
def cert:C3.FrameCert.Cert 28 43 14 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x4314724b34f45355765b00210620a30e41251661a) (n)
 inverse:=fun n=>get64 6 (fun b=>0x3803c14024434844c55065475885c960a64b68c6cd) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x38f41149351559761969b0000420c41461c824a2cc340000000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000c000438014f0064001d100848025300a5002d500c58035700060001900068001b000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 28 43 14:=cert.sound checked
end C3.O.Frames.N28
namespace C3.O.Frames.N29
def cert:C3.FrameCert.Cert 29 44 15 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x8418828c39049459869c04314724b34f45355765b) (n)
 inverse:=fun n=>get64 6 (fun b=>0xe00f0500910d21131541951d62172582992da31b35c) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0xe3d04524d45565d865a6dc00108310518720928b30d000000000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000c000438014f0064001d100848025300a5002d500c58035700060001900068001b000700) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 29 44 15:=cert.sound checked
end C3.O.Frames.N29
namespace C3.O.Frames.N30
def cert:C3.FrameCert.Cert 30 46 15 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x4314724b34f45355765b74008418828c39049459869c) (n)
 inverse:=fun n=>get64 6 (fun b=>0x3c04014424834c45055465875c860964a68b6cc70d74e) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0xf41149351559761969b71d0000420c41461c824a2cc34e000000000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000c000400f1404060111c048801324050a0152c058c01734060e01900068001b00070001d000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 30 46 15:=cert.sound checked
end C3.O.Frames.N30
namespace C3.O.Frames.N31
def cert:C3.FrameCert.Cert 31 47 16 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x8418828c39049459869c7810c51c92cd3d14d55d96dd) (n)
 inverse:=fun n=>get64 6 (fun b=>0xf0100510920d31141551961d721825929a2db31c35d39e) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x3d04524d45565d865a6dc75e00108310518720928b30d380000000000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000c000400f1404060111c048801324050a0152c058c01734060e01900068001b00070001d000780) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 31 47 16:=cert.sound checked
end C3.O.Frames.N31
namespace C3.O.Frames.N32
def cert:C3.FrameCert.Cert 32 49 5 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x6c10c51c92cd3d14d55d97dd00210620a30e41251661a71e) (n)
 inverse:=fun n=>get64 6 (fun b=>0x4404017c24834c45055465875c860964a68b6cc70d74e78f) (n)
 inverseSum:=fun n=>get64 6 (fun b=>0x1f00000000000001100040049351559761969b71d7800420c41461c824a2cc34e3c0000000000000000000000) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>0x400020000c00040001514060001c048801324050a0152df58c01734060e0193c068001b00070001d000780000) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 32 49 5:=cert.sound checked
end C3.O.Frames.N32
namespace C3.O.Frames.N33
def cert:C3.FrameCert.Cert 33 51 2 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x1e80008418828c39049459869c7c10c51c92cd3d14d55d96dd) (n)
 inverse:=fun n=>get64 6 (fun b=>0x1f3e00100510920d31141551961d721825929a2db31c35d39e) (n)
 inverseSum:=fun n=>get64 6 (fun b=>(if b < 1 then 0x7e000000000000000000000000f0104524d45565d865a6dc75e00108310518720928b30d380000000000000000000000 else 0)) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>(if b < 1 then 0x400020000c00043c01404060111c048801325f50a8152c058c01734060e01900068001b00070001d000780000 else 0)) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 33 51 2:=cert.sound checked
end C3.O.Frames.N33
namespace C3.O.Frames.N34
def cert:C3.FrameCert.Cert 34 52 17 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x4314724b34f45355765b75f84008418828c39049459869c7a0) (n)
 inverse:=fun n=>get64 6 (fun b=>0x4404814c25035445855c66076486896ca70b74c78d7ce80f850) (n)
 inverseSum:=fun n=>get64 6 (fun b=>(if b < 1 then 0x1149351559761969b71d79f8210000420c41461c824a2cc34e3d0000000000000000000000000 else 0)) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>(if b < 1 then 0x400020000c00040001510064801d300850025500a5802d700c60035900e6803db01070001d00078001f000800021000 else 0)) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 34 52 17:=cert.sound checked
end C3.O.Frames.N34
namespace C3.O.Frames.N35
def cert:C3.FrameCert.Cert 35 53 18 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x8418828c39049459869c7a08810c51c92cd3d14d55d96dd7e1) (n)
 inverse:=fun n=>get64 6 (fun b=>0x110120530940d51161571981d921a25b29c2dd31e35f3a03e1422) (n)
 inverseSum:=fun n=>get64 6 (fun b=>(if b < 1 then 0x4524d45565d865a6dc75e7e086200108310518720928b30d38f400000000000000000000000000 else 0)) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>(if b < 1 then 0x20000c00040001510064801d300850025500a5802d700c60035900e6803db01070001d00078001f000800021000880 else 64)) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 35 53 18:=cert.sound checked
end C3.O.Frames.N35
namespace C3.O.Frames.N36
def cert:C3.FrameCert.Cert 36 55 18 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x4314724b34f45355765b75f86300210620a30e41251661a71e822) (n)
 inverse:=fun n=>get64 6 (fun b=>0x4804c15025435845c56066476886c970a74b78c7cd80e84f8908d1) (n)
 inverseSum:=fun n=>get64 6 (fun b=>(if b < 1 then 0x49351559761969b71d79f8218a30000420c41461c824a2cc34e3d0440000000000000000000000000 else 0)) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>(if b < 1 then 0xc00040001404860131c050801524058a0172c060c01934068e01b3c071001d44078001f000800021000880023000 else 262146)) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 36 55 18:=cert.sound checked
end C3.O.Frames.N36
namespace C3.O.Frames.N37
def cert:C3.FrameCert.Cert 37 56 19 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x8418828c39049459869c7a08a404314724b34f45355765b75f863) (n)
 inverse:=fun n=>get64 6 (fun b=>0x120130540950d61171581991da21b25c29d2de31f3603a13e2423464) (n)
 inverseSum:=fun n=>get64 6 (fun b=>(if b < 1 then 0x124d45565d865a6dc75e7e08628e400108310518720928b30d38f411000000000000000000000000000 else 0)) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>(if b < 1 then 0xc00040001404860131c050801524058a0172c060c01934068e01b3c071001d44078001f000800021000880023000900 else 1073750016)) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 37 56 19:=cert.sound checked
end C3.O.Frames.N37
namespace C3.O.Frames.N38
def cert:C3.FrameCert.Cert 38 58 5 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x8410c51c92cd3d14d55d96dd7e58c008418828c39049459869c7a08a4) (n)
 inverse:=fun n=>get64 6 (fun b=>0x5004c19425435845c56066476886c970a74b78c7cd80e84f8908d1912) (n)
 inverseSum:=fun n=>get64 6 (fun b=>(if b < 1 then 0x50001301559761969b71d79f8218a39000420c41461c824a2cc34e3d0452000000000000000000000000000 else 2542620639232)) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>(if b < 1 then 0x40001400065131c000801524058a0172c060c01936568e01b3c071001d44079201f000800021000880023000900000 else 4398080065728)) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 38 58 5:=cert.sound checked
end C3.O.Frames.N38
namespace C3.O.Frames.N39
def cert:C3.FrameCert.Cert 39 60 2 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x2498008418828c39049459869c7a08a504314724b34f45355765b75f863) (n)
 inverse:=fun n=>get64 6 (fun b=>0x254a60130540950d61171581991da21b25c29d2de31f3603a13e2423464) (n)
 inverseSum:=fun n=>get64 6 (fun b=>(if b < 1 then 0x4804d45565d865a6dc75e7e08628e400108310518720928b30d38f411000000000000000000000000000 else 0x966000000000000000)) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>(if b < 1 then 0x40001520060131c050801524058a0172e560c99934068e01b3c071001d44078001f000800021000880023000900000 else 4398080065728)) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 39 60 2:=cert.sound checked
end C3.O.Frames.N39
namespace C3.O.Frames.N40
def cert:C3.FrameCert.Cert 40 61 20 where
 pos:=by decide
 perm:=fun n=>get64 6 (fun b=>0x4314724b34f45355765b75f86396700210620a30e41251661a71e822926) (n)
 inverse:=fun n=>get64 6 (fun b=>0x5005415825c36046456866c770874978a7cb80c84d88e8cf9109519929d3) (n)
 inverseSum:=fun n=>get64 6 (fun b=>(if b < 1 then 0x51559761969b71d79f8218a39259a70000420c41461c824a2cc34e3d04524c0000000000000000000000000000 else 0)) (n)
 inverseDiag:=fun n=>get64 6 (fun b=>(if b < 1 then 0x1400065001d500858025700a6002d900c68035b00e7003dd01078045f0128004e1000880023000900025000980027000 else 73787539248012869632)) (n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide
def data:C3.O.Data 40 61 20:=cert.sound checked
end C3.O.Frames.N40
namespace C3.O.Frames
def count (i:Fin 38):ℕ:=(if i.val < 19 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 4) else (if i.val < 3 then 5 else 6)) else (if i.val < 6 then (if i.val < 5 then 7 else 8) else (if i.val < 7 then 9 else (if i.val < 8 then 10 else 11)))) else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then 12 else 13) else (if i.val < 12 then 14 else (if i.val < 13 then 15 else 16))) else (if i.val < 16 then (if i.val < 15 then 17 else 18) else (if i.val < 17 then 19 else (if i.val < 18 then 20 else 21))))) else (if i.val < 28 then (if i.val < 23 then (if i.val < 21 then (if i.val < 20 then 22 else 23) else (if i.val < 22 then 24 else 25)) else (if i.val < 25 then (if i.val < 24 then 26 else 27) else (if i.val < 26 then 28 else (if i.val < 27 then 29 else 30)))) else (if i.val < 33 then (if i.val < 30 then (if i.val < 29 then 31 else 32) else (if i.val < 31 then 33 else (if i.val < 32 then 34 else 35))) else (if i.val < 35 then (if i.val < 34 then 36 else 37) else (if i.val < 36 then 38 else (if i.val < 37 then 39 else 40))))))
def cost (i:Fin 38):ℕ:=(if i.val < 19 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 7) else (if i.val < 3 then 8 else 10)) else (if i.val < 6 then (if i.val < 5 then 11 else 13) else (if i.val < 7 then 15 else (if i.val < 8 then 16 else 17)))) else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then 19 else 20) else (if i.val < 12 then 22 else (if i.val < 13 then 24 else 25))) else (if i.val < 16 then (if i.val < 15 then 26 else 28) else (if i.val < 17 then 29 else (if i.val < 18 then 31 else 33))))) else (if i.val < 28 then (if i.val < 23 then (if i.val < 21 then (if i.val < 20 then 34 else 35) else (if i.val < 22 then 37 else 38)) else (if i.val < 25 then (if i.val < 24 then 40 else 42) else (if i.val < 26 then 43 else (if i.val < 27 then 44 else 46)))) else (if i.val < 33 then (if i.val < 30 then (if i.val < 29 then 47 else 49) else (if i.val < 31 then 51 else (if i.val < 32 then 52 else 53))) else (if i.val < 35 then (if i.val < 34 then 55 else 56) else (if i.val < 36 then 58 else (if i.val < 37 then 60 else 61))))))
def gain (i:Fin 38):ℕ:=(if i.val < 19 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 2) else 3) else (if i.val < 6 then (if i.val < 5 then 4 else 3) else (if i.val < 7 then 2 else (if i.val < 8 then 5 else 6)))) else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then 6 else 7) else (if i.val < 12 then 5 else (if i.val < 13 then 2 else 8))) else (if i.val < 16 then 9 else (if i.val < 17 then 10 else (if i.val < 18 then 5 else 2))))) else (if i.val < 28 then (if i.val < 23 then (if i.val < 21 then (if i.val < 20 then 11 else 12) else (if i.val < 22 then 12 else 13)) else (if i.val < 25 then (if i.val < 24 then 5 else 2) else (if i.val < 26 then 14 else 15))) else (if i.val < 33 then (if i.val < 30 then (if i.val < 29 then 16 else 5) else (if i.val < 31 then 2 else (if i.val < 32 then 17 else 18))) else (if i.val < 35 then (if i.val < 34 then 18 else 19) else (if i.val < 36 then 5 else (if i.val < 37 then 2 else 20))))))
theorem z166 (i:Fin 38):Nonempty (C3.O.Data (count i) (cost i) (gain i)):=by
 fin_cases i
 ·exact ⟨N1.data⟩
 ·exact ⟨N4.data⟩
 ·exact ⟨N5.data⟩
 ·exact ⟨N6.data⟩
 ·exact ⟨N7.data⟩
 ·exact ⟨N8.data⟩
 ·exact ⟨N9.data⟩
 ·exact ⟨N10.data⟩
 ·exact ⟨N11.data⟩
 ·exact ⟨N12.data⟩
 ·exact ⟨N13.data⟩
 ·exact ⟨N14.data⟩
 ·exact ⟨N15.data⟩
 ·exact ⟨N16.data⟩
 ·exact ⟨N17.data⟩
 ·exact ⟨N18.data⟩
 ·exact ⟨N19.data⟩
 ·exact ⟨N20.data⟩
 ·exact ⟨N21.data⟩
 ·exact ⟨N22.data⟩
 ·exact ⟨N23.data⟩
 ·exact ⟨N24.data⟩
 ·exact ⟨N25.data⟩
 ·exact ⟨N26.data⟩
 ·exact ⟨N27.data⟩
 ·exact ⟨N28.data⟩
 ·exact ⟨N29.data⟩
 ·exact ⟨N30.data⟩
 ·exact ⟨N31.data⟩
 ·exact ⟨N32.data⟩
 ·exact ⟨N33.data⟩
 ·exact ⟨N34.data⟩
 ·exact ⟨N35.data⟩
 ·exact ⟨N36.data⟩
 ·exact ⟨N37.data⟩
 ·exact ⟨N38.data⟩
 ·exact ⟨N39.data⟩
 ·exact ⟨N40.data⟩
def certificate (i:Fin 38):C3.O.Data (count i) (cost i) (gain i):=
 Classical.choice (z166 i)
end C3.O.Frames
namespace C3.FT
def seed3 (v:Fin 3×Fin 3):Fin 9:=![![0,4,7],![2,3,5],![1,8,6]] v.1 v.2
def next3 (v:Fin 3×Fin 3):Fin 3×Fin 3:=(v.1,v.2+1)
def delta3 (v:Fin 3×Fin 3):ℤ:=((seed3 (next3 v)).val:ℤ)-(seed3 v).val
theorem bijective3:Bijective seed3:=by decide
theorem injective3:Injective delta3:=by decide
theorem gap3:∀v,0≤ delta3 v∨delta3 v≤-2:=by decide
def seed4 (v:Fin 4×Fin 3):Fin 12:=![![3,4,11],![2,6,8],![0,9,5],![1,7,10]] v.1 v.2
def next4 (v:Fin 4×Fin 3):Fin 4×Fin 3:=(v.1,v.2+1)
def delta4 (v:Fin 4×Fin 3):ℤ:=((seed4 (next4 v)).val:ℤ)-(seed4 v).val
theorem bijective4:Bijective seed4:=by decide
theorem injective4:Injective delta4:=by decide
theorem gap4:∀v,0≤ delta4 v∨delta4 v≤-4:=by decide
def seed5 (v:Fin 5×Fin 3):Fin 15:=![![0,4,13],![5,6,12],![2,7,10],![3,14,8],![1,9,11]] v.1 v.2
def next5 (v:Fin 5×Fin 3):Fin 5×Fin 3:=(v.1,v.2+1)
def delta5 (v:Fin 5×Fin 3):ℤ:=((seed5 (next5 v)).val:ℤ)-(seed5 v).val
theorem bijective5:Bijective seed5:=by decide
theorem injective5:Injective delta5:=by decide
theorem gap5:∀v,0≤ delta5 v∨delta5 v≤-5:=by decide
def seed6 (v:Fin 6×Fin 3):Fin 18:=![![0,6,10],![1,11,14],![4,12,13],![5,7,16],![2,17,9],![3,8,15]] v.1 v.2
def next6 (v:Fin 6×Fin 3):Fin 6×Fin 3:=(v.1,v.2+1)
def delta6 (v:Fin 6×Fin 3):ℤ:=((seed6 (next6 v)).val:ℤ)-(seed6 v).val
theorem bijective6:Bijective seed6:=by decide
theorem injective6:Injective delta6:=by decide
theorem gap6:∀v,0≤ delta6 v∨delta6 v≤-7:=by decide
def seed7 (v:Fin 7×Fin 3):Fin 21:=![![0,7,11],![6,8,18],![3,9,20],![4,12,17],![5,14,15],![2,19,10],![1,13,16]] v.1 v.2
def next7 (v:Fin 7×Fin 3):Fin 7×Fin 3:=(v.1,v.2+1)
def delta7 (v:Fin 7×Fin 3):ℤ:=((seed7 (next7 v)).val:ℤ)-(seed7 v).val
theorem bijective7:Bijective seed7:=by decide
theorem injective7:Injective delta7:=by decide
theorem gap7:∀v,0≤ delta7 v∨delta7 v≤-8:=by decide
def seed8 (v:Fin 8×Fin 3):Fin 24:=![![0,9,15],![1,22,12],![4,11,21],![2,13,16],![6,14,18],![5,10,23],![3,17,19],![7,8,20]] v.1 v.2
def next8 (v:Fin 8×Fin 3):Fin 8×Fin 3:=(v.1,v.2+1)
def delta8 (v:Fin 8×Fin 3):ℤ:=((seed8 (next8 v)).val:ℤ)-(seed8 v).val
theorem bijective8:Bijective seed8:=by decide
theorem injective8:Injective delta8:=by decide
theorem gap8:∀v,0≤ delta8 v∨delta8 v≤-10:=by decide
end C3.FT
namespace C3.SevenCopy
def digit (c:Fin 3) (i:Fin 7):Fin 7:=
 if c=0 then i else if c=1 then ![0,2,4,6,1,3,5] i else ![0,4,1,5,2,6,3] i
theorem z167 (c:Fin 3):Bijective (digit c):=by
 have hinj:∀ (c:Fin 3) (i j:Fin 7),digit c i=digit c j→ i=j:=by decide
 have hsurj:∀ (c:Fin 3) (j:Fin 7),∃ i:Fin 7,digit c i=j:=by decide
 exact ⟨fun i j h=> hinj c i j h,hsurj c⟩
theorem z168:∀ a b:Fin 3,a ≠ b→∀ i:Fin 7,
 -3≤((digit b i).val:ℤ) - (digit a i).val∧
 ((digit b i).val:ℤ) - (digit a i).val≤3:=by decide
theorem z169:∀ a b:Fin 3,a ≠ b→
  Injective (fun i:Fin 7=> ((digit b i).val:ℤ) - (digit a i).val):=by
 have h:∀ (a b:Fin 3),a ≠ b→∀ (i j:Fin 7),
   ((digit b i).val:ℤ) - (digit a i).val=
   ((digit b j).val:ℤ) - (digit a j).val→ i=j:=by decide
 exact fun a b hab i j hij=> h a b hab i j hij
def cycleColor {k:ℕ} (j:Fin k):Fin 3:=
 ⟨if j.val+1=k then 2 else j.val % 2,by split_ifs <;> omega⟩
theorem z170 (k:ℕ) (hk:2≤ k) (j:Fin k):
  cycleColor j ≠ cycleColor (⟨(j.val+1) % k,Nat.mod_lt _ (by omega)⟩:Fin k):=by
 intro h
 have hj:=j.isLt
 have hv:=congrArg Fin.val h
 change (if j.val+1=k then 2 else j.val % 2)=
  (if (j.val+1) % k+1=k then 2 else ((j.val+1) % k) % 2) at hv
 by_cases hlast:j.val+1=k
 ·have hm:(j.val+1) % k=0:=by rw [hlast,Nat.mod_self]
  rw [hm] at hv
  split_ifs at hv <;> omega
 ·have hj':j.val+1 < k:=by omega
  rw [Nat.mod_eq_of_lt hj'] at hv
  split_ifs at hv <;> omega
variable {V:Type*} {N:ℕ}
def label (f:V→ Fin N) (color:V→ Fin 3) (x:V × Fin 7):Fin (7*N):=
 ⟨7*(f x.1).val+(digit (color x.1) x.2).val,by
  have hf:=(f x.1).isLt
  have hd:=(digit (color x.1) x.2).isLt
  omega⟩
theorem z14 (f:V→ Fin N) (hf:Bijective f) (color:V→ Fin 3):
  Bijective (label f color):=by
 constructor
 ·rintro ⟨v,i⟩ ⟨w,j⟩ h
  have hv:=(digit (color v) i).isLt
  have hw:=(digit (color w) j).isLt
  have hval:=congrArg Fin.val h
  change 7*(f v).val+(digit (color v) i).val=
   7*(f w).val+(digit (color w) j).val at hval
  have hvw:(f v).val=(f w).val:=by omega
  have hvw':v=w:=hf.1 (Fin.ext hvw)
  subst w
  have hij:(digit (color v) i).val=(digit (color v) j).val:=by omega
  have hij':i=j:=(z167 (color v)).1 (Fin.ext hij)
  exact Prod.ext rfl hij'
 ·intro z
  have hz:=z.isLt
  have hn:z.val / 7 < N:=by omega
  obtain ⟨v,hv⟩:=hf.2 ⟨z.val / 7,hn⟩
  have hm:z.val % 7 < 7:=by omega
  obtain ⟨i,hi⟩:=(z167 (color v)).2 ⟨z.val % 7,hm⟩
  refine ⟨(v,i),Fin.ext ?_⟩
  have hfv:=congrArg Fin.val hv
  have hdv:=congrArg Fin.val hi
  change 7*(f v).val+(digit (color v) i).val=z.val
  change (f v).val=z.val / 7 at hfv
  change (digit (color v) i).val=z.val % 7 at hdv
  omega
theorem z171 (next:V→ V) (f:V→ Fin N)
  (hd:Injective (fun v=> ((f (next v)).val:ℤ) - (f v).val))
  (color:V→ Fin 3) (hc:∀ v,color v ≠ color (next v)):
  Injective (fun x:V × Fin 7=>
   ((label f color (next x.1,x.2)).val:ℤ) - (label f color x).val):=by
 rintro ⟨v,i⟩ ⟨w,j⟩ h
 have hv:=z168 (color v) (color (next v)) (hc v) i
 have hw:=z168 (color w) (color (next w)) (hc w) j
 simp only [label,Int.natCast_add,Int.natCast_mul] at h
 have old:((f (next v)).val:ℤ) - (f v).val=
   ((f (next w)).val:ℤ) - (f w).val:=by omega
 have eqv:=hd old
 subst w
 have eqi:((digit (color (next v)) i).val:ℤ) - (digit (color v) i).val=
   ((digit (color (next v)) j).val:ℤ) - (digit (color v) j).val:=by omega
 have hij:=z169 (color v) (color (next v)) (hc v) eqi
 exact Prod.ext rfl hij
end C3.SevenCopy
namespace C3.FiveCopy
def digit (c:Fin 3) (i:Fin 5):Fin 5:=
 if c=0 then i else if c=1 then ![0,2,4,1,3] i else ![1,0,4,3,2] i
theorem z167 (c:Fin 3):Bijective (digit c):=by
 have hinj:∀ (c:Fin 3) (i j:Fin 5),digit c i=digit c j→ i=j:=by decide
 have hsurj:∀ (c:Fin 3) (j:Fin 5),∃ i:Fin 5,digit c i=j:=by decide
 exact ⟨fun i j h=> hinj c i j h,hsurj c⟩
theorem z168:∀ a b:Fin 3,a ≠ b→∀ i:Fin 5,
 -2≤((digit b i).val:ℤ) - (digit a i).val∧
 ((digit b i).val:ℤ) - (digit a i).val≤2:=by decide
theorem z169:∀ a b:Fin 3,a ≠ b→
  Injective (fun i:Fin 5=> ((digit b i).val:ℤ) - (digit a i).val):=by
 have h:∀ (a b:Fin 3),a ≠ b→∀ (i j:Fin 5),
   ((digit b i).val:ℤ) - (digit a i).val=
   ((digit b j).val:ℤ) - (digit a j).val→ i=j:=by decide
 exact fun a b hab i j hij=> h a b hab i j hij
def cycleColor {k:ℕ} (j:Fin k):Fin 3:=
 ⟨if j.val+1=k then 2 else j.val % 2,by split_ifs <;> omega⟩
theorem z170 (k:ℕ) (hk:2≤ k) (j:Fin k):
  cycleColor j ≠ cycleColor (⟨(j.val+1) % k,Nat.mod_lt _ (by omega)⟩:Fin k):=by
 intro h
 have hj:=j.isLt
 have hv:=congrArg Fin.val h
 change (if j.val+1=k then 2 else j.val % 2)=
  (if (j.val+1) % k+1=k then 2 else ((j.val+1) % k) % 2) at hv
 by_cases hlast:j.val+1=k
 ·have hm:(j.val+1) % k=0:=by rw [hlast,Nat.mod_self]
  rw [hm] at hv
  split_ifs at hv <;> omega
 ·have hj':j.val+1 < k:=by omega
  rw [Nat.mod_eq_of_lt hj'] at hv
  split_ifs at hv <;> omega
variable {V:Type*} {N:ℕ}
def label (f:V→ Fin N) (color:V→ Fin 3) (x:V × Fin 5):Fin (5*N):=
 ⟨5*(f x.1).val+(digit (color x.1) x.2).val,by
  have hf:=(f x.1).isLt
  have hd:=(digit (color x.1) x.2).isLt
  omega⟩
theorem z14 (f:V→ Fin N) (hf:Bijective f) (color:V→ Fin 3):
  Bijective (label f color):=by
 constructor
 ·rintro ⟨v,i⟩ ⟨w,j⟩ h
  have hv:=(digit (color v) i).isLt
  have hw:=(digit (color w) j).isLt
  have hval:=congrArg Fin.val h
  change 5*(f v).val+(digit (color v) i).val=
   5*(f w).val+(digit (color w) j).val at hval
  have hvw:(f v).val=(f w).val:=by omega
  have hvw':v=w:=hf.1 (Fin.ext hvw)
  subst w
  have hij:(digit (color v) i).val=(digit (color v) j).val:=by omega
  have hij':i=j:=(z167 (color v)).1 (Fin.ext hij)
  exact Prod.ext rfl hij'
 ·intro z
  have hz:=z.isLt
  have hn:z.val / 5 < N:=by omega
  obtain ⟨v,hv⟩:=hf.2 ⟨z.val / 5,hn⟩
  have hm:z.val % 5 < 5:=by omega
  obtain ⟨i,hi⟩:=(z167 (color v)).2 ⟨z.val % 5,hm⟩
  refine ⟨(v,i),Fin.ext ?_⟩
  have hfv:=congrArg Fin.val hv
  have hdv:=congrArg Fin.val hi
  change 5*(f v).val+(digit (color v) i).val=z.val
  change (f v).val=z.val / 5 at hfv
  change (digit (color v) i).val=z.val % 5 at hdv
  omega
theorem z171 (next:V→ V) (f:V→ Fin N)
  (hd:Injective (fun v=> ((f (next v)).val:ℤ) - (f v).val))
  (color:V→ Fin 3) (hc:∀ v,color v ≠ color (next v)):
  Injective (fun x:V × Fin 5=>
   ((label f color (next x.1,x.2)).val:ℤ) - (label f color x).val):=by
 rintro ⟨v,i⟩ ⟨w,j⟩ h
 have hv:=z168 (color v) (color (next v)) (hc v) i
 have hw:=z168 (color w) (color (next w)) (hc w) j
 simp only [label,Int.natCast_add,Int.natCast_mul] at h
 have old:((f (next v)).val:ℤ) - (f v).val=
   ((f (next w)).val:ℤ) - (f w).val:=by omega
 have eqv:=hd old
 subst w
 have eqi:((digit (color (next v)) i).val:ℤ) - (digit (color v) i).val=
   ((digit (color (next v)) j).val:ℤ) - (digit (color v) j).val:=by omega
 have hij:=z169 (color v) (color (next v)) (hc v) eqi
 exact Prod.ext rfl hij
end C3.FiveCopy
namespace C3.FiveCopy
variable {V:Type*} {N:ℕ}
theorem z172 (next:V→ V) (f:V→ Fin N) (hf:Injective f)
  (color:V→ Fin 3) (hc:∀v,color v≠color (next v))
  (G:ℕ) (hG:1≤ G)
  (hg:∀v,0≤((f (next v)).val:ℤ)-(f v).val∨
   ((f (next v)).val:ℤ)-(f v).val≤-(G:ℤ)):
  ∀x:V×Fin 5,
   0≤((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val∨
   ((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val≤-((5*G-2:ℕ):ℤ):=by
 rintro ⟨v,i⟩
 have hb:=z168 (color v) (color (next v)) (hc v) i
 have hn:((f (next v)).val:ℤ)-(f v).val≠0:=by
  intro he
  have hfv:f (next v)=f v:=Fin.ext (by omega)
  have hv:next v=v:=hf hfv
  exact hc v (congrArg color hv.symm)
 have hnat:((5*G-2:ℕ):ℤ)=5*(G:ℤ)-2:=by omega
 simp only [label,Int.natCast_add,Int.natCast_mul]
 rw [hnat]
 rcases hg v with hp|hp
 ·left;omega
 ·right;omega
end C3.FiveCopy
namespace C3.SevenCopy
variable {V:Type*} {N:ℕ}
theorem z172 (next:V→ V) (f:V→ Fin N) (hf:Injective f)
  (color:V→ Fin 3) (hc:∀v,color v≠color (next v))
  (G:ℕ) (hG:1≤ G)
  (hg:∀v,0≤((f (next v)).val:ℤ)-(f v).val∨
   ((f (next v)).val:ℤ)-(f v).val≤-(G:ℤ)):
  ∀x:V×Fin 7,
   0≤((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val∨
   ((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val≤-((7*G-3:ℕ):ℤ):=by
 rintro ⟨v,i⟩
 have hb:=z168 (color v) (color (next v)) (hc v) i
 have hn:((f (next v)).val:ℤ)-(f v).val≠0:=by
  intro he
  have hfv:f (next v)=f v:=Fin.ext (by omega)
  have hv:next v=v:=hf hfv
  exact hc v (congrArg color hv.symm)
 have hnat:((7*G-3:ℕ):ℤ)=7*(G:ℤ)-3:=by omega
 simp only [label,Int.natCast_add,Int.natCast_mul]
 rw [hnat]
 rcases hg v with hp|hp
 ·left;omega
 ·right;omega
end C3.SevenCopy
namespace C3.TS
def next {s:ℕ} (v:Fin s×Fin 3):Fin s×Fin 3:=(v.1,v.2+1)
def delta {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)) (v:Fin s×Fin 3):ℤ:=
 ((e (next v)).val:ℤ)-(e v).val
def Source (s G:ℕ):Prop:=
 ∃e:(Fin s×Fin 3)≃ Fin (3*s),Injective (delta e)∧
  ∀v,0≤ delta e v∨delta e v≤-(G:ℤ)
def spread (s m:ℕ):
  (Fin (m*s)×Fin 3)≃((Fin s×Fin 3)×Fin m):=
 (Equiv.prodCongr ((finCongr (Nat.mul_comm m s)).trans finProdFinEquiv.symm)
  (Equiv.refl (Fin 3))).trans {
   toFun:=fun x=>((x.1.1,x.2),x.1.2)
   invFun:=fun x=>((x.1.1,x.2),x.1.2)
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl
  }
theorem z173 (s m:ℕ) (v:Fin (m*s)×Fin 3):
 spread s m (next v)=(next (spread s m v).1,(spread s m v).2):=rfl
theorem z174 {s:ℕ} (v:Fin s×Fin 3):v.2≠(next v).2:=by
 rcases v with ⟨i,j⟩
 change j≠j+1
 fin_cases j <;> decide
def copyFive {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)):
  (Fin (5*s)×Fin 3)≃ Fin (3*(5*s)):=
 (spread s 5).trans ((Equiv.ofBijective (C3.FiveCopy.label e Prod.snd)
  (C3.FiveCopy.z14 e e.bijective Prod.snd)).trans
   (finCongr (Nat.mul_left_comm 5 3 s)))
theorem z175 {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)) (v:Fin (5*s)×Fin 3):
  delta (copyFive e) v=
   ((C3.FiveCopy.label e Prod.snd (next (spread s 5 v).1,(spread s 5 v).2)).val:ℤ)-
    (C3.FiveCopy.label e Prod.snd (spread s 5 v)).val:=by
 change ((C3.FiveCopy.label e Prod.snd (spread s 5 (next v))).val:ℤ)-
  (C3.FiveCopy.label e Prod.snd (spread s 5 v)).val=_
 rw [z173]
theorem Source.five {s G:ℕ} (hs:Source s G) (hG:1≤ G):Source (5*s) (5*G-2):=by
 obtain ⟨e,hi,hg⟩:=hs
 refine ⟨copyFive e,?_,?_⟩
 ·intro v w he
  apply (spread s 5).injective
  apply C3.FiveCopy.z171 next e hi Prod.snd z174
  simpa only [z175] using he
 ·intro v
  have h:=C3.FiveCopy.z172 next e e.injective Prod.snd z174 G hG hg
   (spread s 5 v)
  simpa only [z175] using h
def copySeven {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)):
  (Fin (7*s)×Fin 3)≃ Fin (3*(7*s)):=
 (spread s 7).trans ((Equiv.ofBijective (C3.SevenCopy.label e Prod.snd)
  (C3.SevenCopy.z14 e e.bijective Prod.snd)).trans
   (finCongr (Nat.mul_left_comm 7 3 s)))
theorem z176 {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)) (v:Fin (7*s)×Fin 3):
  delta (copySeven e) v=
   ((C3.SevenCopy.label e Prod.snd (next (spread s 7 v).1,(spread s 7 v).2)).val:ℤ)-
    (C3.SevenCopy.label e Prod.snd (spread s 7 v)).val:=by
 change ((C3.SevenCopy.label e Prod.snd (spread s 7 (next v))).val:ℤ)-
  (C3.SevenCopy.label e Prod.snd (spread s 7 v)).val=_
 rw [z173]
theorem Source.seven {s G:ℕ} (hs:Source s G) (hG:1≤ G):Source (7*s) (7*G-3):=by
 obtain ⟨e,hi,hg⟩:=hs
 refine ⟨copySeven e,?_,?_⟩
 ·intro v w he
  apply (spread s 7).injective
  apply C3.SevenCopy.z171 next e hi Prod.snd z174
  simpa only [z176] using he
 ·intro v
  have h:=C3.SevenCopy.z172 next e e.injective Prod.snd z174 G hG hg
   (spread s 7 v)
  simpa only [z176] using h
theorem z177 {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s))
  (v:Fin (5*s)×Fin 3):
  delta (copyFive e) v≤-3∨3≤ delta (copyFive e) v:=by
 rw [z175]
 generalize hw:spread s 5 v=w
 rcases w with ⟨x,i⟩
 have hb:=C3.FiveCopy.z168 x.2 (next x).2 (z174 x) i
 have hn:delta e x≠0:=by
  intro he
  have he':e (next x)=e x:=Fin.ext (by dsimp [delta] at he;omega)
  have hx:next x=x:=e.injective he'
  exact z174 x (congrArg Prod.snd hx.symm)
 simp only [C3.FiveCopy.label,Int.natCast_add,Int.natCast_mul]
 dsimp [delta] at hn
 omega
end C3.TS
namespace C3.FD
def seed2 (v:Fin 2×Fin 3):Fin 6:=⟨(get64 7 (fun b=>138785374336) (3*v.1.val+v.2.val))%6,Nat.mod_lt _ (by decide)⟩
def next2 (v:Fin 2×Fin 3):Fin 2×Fin 3:=(v.1,v.2+1)
def delta2 (v:Fin 2×Fin 3):ℤ:=((seed2 (next2 v)).val:ℤ)-(seed2 v).val
def inverse2 (x:Fin 6):Fin 2×Fin 3:=let a:=get64 7 (fun b=>138785374336) (x.val);(⟨a/3%2,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left2:LeftInverse inverse2 seed2:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective2:Bijective seed2:=by
 apply (Fintype.bijective_iff_injective_and_card seed2).mpr
 exact ⟨left2.injective,by simp⟩
def code2 (v:Fin 2×Fin 3):Fin 12:=
 ⟨(delta2 v+6).toNat,by
  have h1:=(seed2 v).isLt
  have h2:=(seed2 (next2 v)).isLt
  dsimp [delta2]
  omega⟩
def inverseDelta2 (x:Fin 12):Fin 2×Fin 3:=let a:=get64 7 (fun b=>27742173843387580416) (x.val);(⟨a/3%2,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta2:LeftInverse inverseDelta2 code2:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective2:Injective delta2:=by
 intro v w he
 apply leftDelta2.injective
 apply Fin.ext
 change (delta2 v+6).toNat=(delta2 w+6).toNat
 rw [he]
theorem gap2:∀v,0≤ delta2 v∨delta2 v≤-1:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed9 (v:Fin 9×Fin 3):Fin 27:=⟨(get64 7 (fun b=>0x5868728483171814a91083c50226400191604c091038d03) (3*v.1.val+v.2.val))%27,Nat.mod_lt _ (by decide)⟩
def next9 (v:Fin 9×Fin 3):Fin 9×Fin 3:=(v.1,v.2+1)
def delta9 (v:Fin 9×Fin 3):ℤ:=((seed9 (next9 v)).val:ℤ)-(seed9 v).val
def inverse9 (x:Fin 27):Fin 9×Fin 3:=let a:=get64 7 (fun b=>0x44052868897165880a1c08c930e34203305490f0030309) (x.val);(⟨a/3%9,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left9:LeftInverse inverse9 seed9:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective9:Bijective seed9:=by
 apply (Fintype.bijective_iff_injective_and_card seed9).mpr
 exact ⟨left9.injective,by simp⟩
def code9 (v:Fin 9×Fin 3):Fin 54:=
 ⟨(delta9 v+27).toNat,by
  have h1:=(seed9 v).isLt
  have h2:=(seed9 (next9 v)).isLt
  dsimp [delta9]
  omega⟩
def inverseDelta9 (x:Fin 54):Fin 9×Fin 3:=let a:=get64 7 (fun b=>0x121038f2a4c3191848c0d2028b030000000000000000000020238b9a0a44a0b00000001000000) (x.val);(⟨a/3%9,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta9:LeftInverse inverseDelta9 code9:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective9:Injective delta9:=by
 intro v w he
 apply leftDelta9.injective
 apply Fin.ext
 change (delta9 v+27).toNat=(delta9 w+27).toNat
 rw [he]
theorem gap9:∀v,0≤ delta9 v∨delta9 v≤-11:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed10 (v:Fin 10×Fin 3):Fin 30:=⟨(get64 7 (fun b=>0xe8c125c808303819c1e18b0a0864a02342c39526149110234d80) (3*v.1.val+v.2.val))%30,Nat.mod_lt _ (by decide)⟩
def next10 (v:Fin 10×Fin 3):Fin 10×Fin 3:=(v.1,v.2+1)
def delta10 (v:Fin 10×Fin 3):ℤ:=((seed10 (next10 v)).val:ℤ)-(seed10 v).val
def inverse10 (x:Fin 30):Fin 10×Fin 3:=let a:=get64 7 (fun b=>0xe94022c717344440d0e14219265811c1440d98124830f2a30180) (x.val);(⟨a/3%10,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left10:LeftInverse inverse10 seed10:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective10:Bijective seed10:=by
 apply (Fintype.bijective_iff_injective_and_card seed10).mpr
 exact ⟨left10.injective,by simp⟩
def code10 (v:Fin 10×Fin 3):Fin 60:=
 ⟨(delta10 v+30).toNat,by
  have h1:=(seed10 v).isLt
  have h2:=(seed10 (next10 v)).isLt
  dsimp [delta10]
  omega⟩
def inverseDelta10 (x:Fin 60):Fin 10×Fin 3:=let a:=get64 7 (fun b=>0xc380c5062640a962460c8f1a24d87080000000000000000000000010134202911674b941c000000000000) (x.val);(⟨a/3%10,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta10:LeftInverse inverseDelta10 code10:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective10:Injective delta10:=by
 intro v w he
 apply leftDelta10.injective
 apply Fin.ext
 change (delta10 v+30).toNat=(delta10 w+30).toNat
 rw [he]
theorem gap10:∀v,0≤ delta10 v∨delta10 v≤-13:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed11 (v:Fin 11×Fin 3):Fin 33:=⟨(get64 7 (fun b=>0x192020d0f067c88a365429c1a24b940e60b043c2c32018089920238e80) (3*v.1.val+v.2.val))%33,Nat.mod_lt _ (by decide)⟩
def next11 (v:Fin 11×Fin 3):Fin 11×Fin 3:=(v.1,v.2+1)
def delta11 (v:Fin 11×Fin 3):ℤ:=((seed11 (next11 v)).val:ℤ)-(seed11 v).val
def inverse11 (x:Fin 33):Fin 11×Fin 3:=let a:=get64 7 (fun b=>0x8342c0942e7500e2234b100a10c9f3808987146091e1e24a8c3618180) (x.val);(⟨a/3%11,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left11:LeftInverse inverse11 seed11:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective11:Bijective seed11:=by
 apply (Fintype.bijective_iff_injective_and_card seed11).mpr
 exact ⟨left11.injective,by simp⟩
def code11 (v:Fin 11×Fin 3):Fin 66:=
 ⟨(delta11 v+33).toNat,by
  have h1:=(seed11 v).isLt
  have h2:=(seed11 (next11 v)).isLt
  dsimp [delta11]
  omega⟩
def inverseDelta11 (x:Fin 66):Fin 11×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x38a180ca93323cd9c0c7cf182c249101a1000000000000000000000000004048a00a5071a2e7458000000001000000 else 0)) (x.val);(⟨a/3%11,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta11:LeftInverse inverseDelta11 code11:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective11:Injective delta11:=by
 intro v w he
 apply leftDelta11.injective
 apply Fin.ext
 change (delta11 v+33).toNat=(delta11 w+33).toNat
 rw [he]
theorem gap11:∀v,0≤ delta11 v∨delta11 v≤-14:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed12 (v:Fin 12×Fin 3):Fin 36:=⟨(get64 7 (fun b=>0x383821f240d00f0c7898b464451a2820e8d126cc0544303992e08b150241080) (3*v.1.val+v.2.val))%36,Nat.mod_lt _ (by decide)⟩
def next12 (v:Fin 12×Fin 3):Fin 12×Fin 3:=(v.1,v.2+1)
def delta12 (v:Fin 12×Fin 3):ℤ:=((seed12 (next12 v)).val:ℤ)-(seed12 v).val
def inverse12 (x:Fin 36):Fin 12×Fin 3:=let a:=get64 7 (fun b=>0x2e2c09d40688a31c5040d0e14213327cb02388880a3054792126c6213c18180) (x.val);(⟨a/3%12,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left12:LeftInverse inverse12 seed12:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective12:Bijective seed12:=by
 apply (Fintype.bijective_iff_injective_and_card seed12).mpr
 exact ⟨left12.injective,by simp⟩
def code12 (v:Fin 12×Fin 3):Fin 72:=
 ⟨(delta12 v+36).toNat,by
  have h1:=(seed12 v).isLt
  have h2:=(seed12 (next12 v)).isLt
  dsimp [delta12]
  omega⟩
def inverseDelta12 (x:Fin 72):Fin 12×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x283031858e103c88f923284d982a4c48f1a1c20000000000000000000000000000020250d110a384232e745a000000000000000 else 0)) (x.val);(⟨a/3%12,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta12:LeftInverse inverseDelta12 code12:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective12:Injective delta12:=by
 intro v w he
 apply leftDelta12.injective
 apply Fin.ext
 change (delta12 v+36).toNat=(delta12 w+36).toNat
 rw [he]
theorem gap12:∀v,0≤ delta12 v∨delta12 v≤-16:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed13 (v:Fin 13×Fin 3):Fin 39:=⟨(get64 7 (fun b=>0x708893a503202c290920a887883664397260918e167cd043c600a4200128d1855303) (3*v.1.val+v.2.val))%39,Nat.mod_lt _ (by decide)⟩
def next13 (v:Fin 13×Fin 3):Fin 13×Fin 3:=(v.1,v.2+1)
def delta13 (v:Fin 13×Fin 3):ℤ:=((seed13 (next13 v)).val:ℤ)-(seed13 v).val
def inverse13 (x:Fin 39):Fin 13×Fin 3:=let a:=get64 7 (fun b=>0x42882268ea01c2d1a62e34b0a287c122267128732402031e792182a84d8c0048486) (x.val);(⟨a/3%13,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left13:LeftInverse inverse13 seed13:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective13:Bijective seed13:=by
 apply (Fintype.bijective_iff_injective_and_card seed13).mpr
 exact ⟨left13.injective,by simp⟩
def code13 (v:Fin 13×Fin 3):Fin 78:=
 ⟨(delta13 v+39).toNat,by
  have h1:=(seed13 v).isLt
  have h2:=(seed13 (next13 v)).isLt
  dsimp [delta13]
  omega⟩
def inverseDelta13 (x:Fin 78):Fin 13×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x8246100e64a920c7109b3c94fa2486050d263cb03000000000000000000000000000000041262e510232214d0e3a2c00000000001000000 else 0)) (x.val);(⟨a/3%13,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta13:LeftInverse inverseDelta13 code13:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective13:Injective delta13:=by
 intro v w he
 apply leftDelta13.injective
 apply Fin.ext
 change (delta13 v+39).toNat=(delta13 w+39).toNat
 rw [he]
theorem gap13:∀v,0≤ delta13 v∨delta13 v≤-17:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed14 (v:Fin 14×Fin 3):Fin 42:=⟨(get64 7 (fun b=>0x11181494a0540541a32e1120f0c78b0942445a92435310187ce08503839d3608d19024d380) (3*v.1.val+v.2.val))%42,Nat.mod_lt _ (by decide)⟩
def next14 (v:Fin 14×Fin 3):Fin 14×Fin 3:=(v.1,v.2+1)
def delta14 (v:Fin 14×Fin 3):ℤ:=((seed14 (next14 v)).val:ℤ)-(seed14 v).val
def inverse14 (x:Fin 42):Fin 14×Fin 3:=let a:=get64 7 (fun b=>0xa0b024531d40a4ba31c6840d0e142283e65125044cb10382890f2a9cc0c126d21e4218180) (x.val);(⟨a/3%14,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left14:LeftInverse inverse14 seed14:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective14:Bijective seed14:=by
 apply (Fintype.bijective_iff_injective_and_card seed14).mpr
 exact ⟨left14.injective,by simp⟩
def code14 (v:Fin 14×Fin 3):Fin 84:=
 ⟨(delta14 v+42).toNat,by
  have h1:=(seed14 v).isLt
  have h2:=(seed14 (next14 v)).isLt
  dsimp [delta14]
  omega⟩
def inverseDelta14 (x:Fin 84):Fin 14×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x3830f214a59227307d1283664495243c687080000000000000000000000000000000000404d171ca4291105119d409858000000000000000 else 2696989072)) (x.val);(⟨a/3%14,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta14:LeftInverse inverseDelta14 code14:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective14:Injective delta14:=by
 intro v w he
 apply leftDelta14.injective
 apply Fin.ext
 change (delta14 v+42).toNat=(delta14 w+42).toNat
 rw [he]
theorem gap14:∀v,0≤ delta14 v∨delta14 v≤-19:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed15 (v:Fin 15×Fin 3):Fin 45:=⟨(get64 7 (fun b=>0x262a2d4120e9cb884a642a32c34f980ca898e44702213a2920f18ac88940781ac2008d9a0251480) (3*v.1.val+v.2.val))%45,Nat.mod_lt _ (by decide)⟩
def next15 (v:Fin 15×Fin 3):Fin 15×Fin 3:=(v.1,v.2+1)
def delta15 (v:Fin 15×Fin 3):ℤ:=((seed15 (next15 v)).val:ℤ)-(seed15 v).val
def inverse15 (x:Fin 45):Fin 15×Fin 3:=let a:=get64 7 (fun b=>0x81c680a94cb1191405ca0b3a289960a1111c4a7d58232a06872060f0f54486244e6d0951218180) (x.val);(⟨a/3%15,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left15:LeftInverse inverse15 seed15:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective15:Bijective seed15:=by
 apply (Fintype.bijective_iff_injective_and_card seed15).mpr
 exact ⟨left15.injective,by simp⟩
def code15 (v:Fin 15×Fin 3):Fin 90:=
 ⟨(delta15 v+45).toNat,by
  have h1:=(seed15 v).isLt
  have h2:=(seed15 (next15 v)).isLt
  dsimp [delta15]
  omega⟩
def inverseDelta15 (x:Fin 90):Fin 15×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x36ad2a40c7d127547861c2c6098f141000000000000000000000000000000000000101405089d0ab0d0b2e991a91c0000000000001000000 else 65219454876208337042)) (x.val);(⟨a/3%15,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta15:LeftInverse inverseDelta15 code15:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective15:Injective delta15:=by
 intro v w he
 apply leftDelta15.injective
 apply Fin.ext
 change (delta15 v+45).toNat=(delta15 w+45).toNat
 rw [he]
theorem gap15:∀v,0≤ delta15 v∨delta15 v≤-20:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed16 (v:Fin 16×Fin 3):Fin 48:=⟨(get64 7 (fun b=>0x4e685ab301949b0aa8987505c7a43225614149890c42701af2a3919f089480d5c444224008f1d0259680) (3*v.1.val+v.2.val))%48,Nat.mod_lt _ (by decide)⟩
def next16 (v:Fin 16×Fin 3):Fin 16×Fin 3:=(v.1,v.2+1)
def delta16 (v:Fin 16×Fin 3):ℤ:=((seed16 (next16 v)).val:ℤ)-(seed16 v).val
def inverse16 (x:Fin 48):Fin 16×Fin 3:=let a:=get64 7 (fun b=>0x282c09d58994a35e687202220b87201421650b8fab440899c4a6450d42486185a6cf0948a938f2a18180) (x.val);(⟨a/3%16,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left16:LeftInverse inverse16 seed16:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective16:Bijective seed16:=by
 apply (Fintype.bijective_iff_injective_and_card seed16).mpr
 exact ⟨left16.injective,by simp⟩
def code16 (v:Fin 16×Fin 3):Fin 96:=
 ⟨(delta16 v+48).toNat,by
  have h1:=(seed16 v).isLt
  have h2:=(seed16 (next16 v)).isLt
  dsimp [delta16]
  omega⟩
def inverseDelta16 (x:Fin 96):Fin 16×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x5aa17243e6c4a12460b10181c20000000000000000000000000000000000000000808e466902f0a5c8882875329582c00000000000000000 else 0x185031e4ca9c4a9c69956a911e)) (x.val);(⟨a/3%16,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta16:LeftInverse inverseDelta16 code16:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective16:Injective delta16:=by
 intro v w he
 apply leftDelta16.injective
 apply Fin.ext
 change (delta16 v+48).toNat=(delta16 w+48).toNat
 rw [he]
theorem gap16:∀v,0≤ delta16 v∨delta16 v≤-22:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed17 (v:Fin 17×Fin 3):Fin 51:=⟨(get64 7 (fun b=>0xb8c884e7422a381531b0eb4a8952686ab30414161ec0a0e4a845ac22311a00cc498a48881b22408f9e025d780) (3*v.1.val+v.2.val))%51,Nat.mod_lt _ (by decide)⟩
def next17 (v:Fin 17×Fin 3):Fin 17×Fin 3:=(v.1,v.2+1)
def delta17 (v:Fin 17×Fin 3):ℤ:=((seed17 (next17 v)).val:ℤ)-(seed17 v).val
def inverse17 (x:Fin 51):Fin 17×Fin 3:=let a:=get64 7 (fun b=>0x2071a02c931440b119d5ea4b8b2228b100a1172b508989f04712991a1c99e36610922a312304e3d52d1218180) (x.val);(⟨a/3%17,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left17:LeftInverse inverse17 seed17:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective17:Bijective seed17:=by
 apply (Fintype.bijective_iff_injective_and_card seed17).mpr
 exact ⟨left17.injective,by simp⟩
def code17 (v:Fin 17×Fin 3):Fin 102:=
 ⟨(delta17 v+51).toNat,by
  have h1:=(seed17 v).isLt
  have h2:=(seed17 (next17 v)).isLt
  dsimp [delta17]
  omega⟩
def inverseDelta17 (x:Fin 102):Fin 17×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x48a170c3c6cc122c405040000000000000000000000000000000000000000020274ba046442a9282cd2f4cb190e000000000000001000000 else 0xe24683324c7ad4aa8ab14e7ce300c895a1)) (x.val);(⟨a/3%17,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta17:LeftInverse inverseDelta17 code17:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective17:Injective delta17:=by
 intro v w he
 apply leftDelta17.injective
 apply Fin.ext
 change (delta17 v+51).toNat=(delta17 w+51).toNat
 rw [he]
theorem gap17:∀v,0≤ delta17 v∨delta17 v≤-23:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed18 (v:Fin 18×Fin 3):Fin 54:=⟨(get64 7 (fun b=>0x159c1cb0d875c782ad401981a10a0e8a5e6082928358962294f8364546352e2d3a308a890f684c4a648091210265980) (3*v.1.val+v.2.val))%54,Nat.mod_lt _ (by decide)⟩
def next18 (v:Fin 18×Fin 3):Fin 18×Fin 3:=(v.1,v.2+1)
def delta18 (v:Fin 18×Fin 3):ℤ:=((seed18 (next18 v)).val:ℤ)-(seed18 v).val
def inverse18 (x:Fin 54):Fin 18×Fin 3:=let a:=get64 7 (fun b=>0xa0b025cea946bd6326a390262220d07201422b32b92b462a01222670b1f1434da118ccf1524904a760a968f3018180) (x.val);(⟨a/3%18,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left18:LeftInverse inverse18 seed18:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective18:Bijective seed18:=by
 apply (Fintype.bijective_iff_injective_and_card seed18).mpr
 exact ⟨left18.injective,by simp⟩
def code18 (v:Fin 18×Fin 3):Fin 108:=
 ⟨(delta18 v+54).toNat,by
  have h1:=(seed18 v).isLt
  have h2:=(seed18 (next18 v)).isLt
  dsimp [delta18]
  omega⟩
def inverseDelta18 (x:Fin 108):Fin 18×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x2a84f19364060708000000000000000000000000000000000000000000001011c81aa6467429a222191758a5794160000000000000000000 else 0x6140c7932c60e2a5a351283ec122762b9a335649289)) (x.val);(⟨a/3%18,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta18:LeftInverse inverseDelta18 code18:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective18:Injective delta18:=by
 intro v w he
 apply leftDelta18.injective
 apply Fin.ext
 change (delta18 v+54).toNat=(delta18 w+54).toNat
 rw [he]
theorem gap18:∀v,0≤ delta18 v∨delta18 v≤-25:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed19 (v:Fin 19×Fin 3):Fin 57:=⟨(get64 7 (fun b=>0x2a363581d12b4e0f588022f3e1999e10d0c9052845323045b1718ad285624c72e2c493a40edca8b50981b828091a20269a80) (3*v.1.val+v.2.val))%57,Nat.mod_lt _ (by decide)⟩
def next19 (v:Fin 19×Fin 3):Fin 19×Fin 3:=(v.1,v.2+1)
def delta19 (v:Fin 19×Fin 3):ℤ:=((seed19 (next19 v)).val:ℤ)-(seed19 v).val
def inverse19 (x:Fin 57):Fin 19×Fin 3:=let a:=get64 7 (fun b=>0x81c740a65280bb5585192f34e118b2228c900a1112e56a1a316e0929f384c6872c48f246055b1b18859a71ea8c2d1218180) (x.val);(⟨a/3%19,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left19:LeftInverse inverse19 seed19:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective19:Bijective seed19:=by
 apply (Fintype.bijective_iff_injective_and_card seed19).mpr
 exact ⟨left19.injective,by simp⟩
def code19 (v:Fin 19×Fin 3):Fin 114:=
 ⟨(delta19 v+57).toNat,by
  have h1:=(seed19 v).isLt
  have h2:=(seed19 (next19 v)).isLt
  dsimp [delta19]
  omega⟩
def inverseDelta19 (x:Fin 114):Fin 19×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x325491014100000000000000000000000000000000000000000000000404a38648c8a00a5d30b34d57ac3aa4700000000000000001000000 else 0x3891a0cc1c2c3d6a53ea89a14ea19b40cc55b76cc171b189111e)) (x.val);(⟨a/3%19,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta19:LeftInverse inverseDelta19 code19:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective19:Injective delta19:=by
 intro v w he
 apply leftDelta19.injective
 apply Fin.ext
 change (delta19 v+57).toNat=(delta19 w+57).toNat
 rw [he]
theorem gap19:∀v,0≤ delta19 v∨delta19 v≤-26:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed20 (v:Fin 20×Fin 3):Fin 60:=⟨(get64 7 (fun b=>0x627c8334421a1e0ab900b6074335303d91a26b508d528c3b73225b1724ecd8e58901b82c315a708bca11745452a50093250271c80) (3*v.1.val+v.2.val))%60,Nat.mod_lt _ (by decide)⟩
def next20 (v:Fin 20×Fin 3):Fin 20×Fin 3:=(v.1,v.2+1)
def delta20 (v:Fin 20×Fin 3):ℤ:=((seed20 (next20 v)).val:ℤ)-(seed20 v).val
def inverse20 (x:Fin 60):Fin 20×Fin 3:=let a:=get64 7 (fun b=>0x342c094407563570a5daf1cc93172221187201421644dd2b174d170232a0fab384c50d4e6c63954612126024f3642b598f2a18180) (x.val);(⟨a/3%20,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left20:LeftInverse inverse20 seed20:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective20:Bijective seed20:=by
 apply (Fintype.bijective_iff_injective_and_card seed20).mpr
 exact ⟨left20.injective,by simp⟩
def code20 (v:Fin 20×Fin 3):Fin 120:=
 ⟨(delta20 v+60).toNat,by
  have h1:=(seed20 v).isLt
  have h2:=(seed20 (next20 v)).isLt
  dsimp [delta20]
  omega⟩
def inverseDelta20 (x:Fin 120):Fin 20×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x181c200000000000000000000000000000000000000000000000000202394a6768d91d0ab08882ebdc143481a8b000000000000000000000 else 0x185031e4ca99387d5a11ad99a85ad18245ce9b9e72c4c2512495164e88d90)) (x.val);(⟨a/3%20,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta20:LeftInverse inverseDelta20 code20:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective20:Injective delta20:=by
 intro v w he
 apply leftDelta20.injective
 apply Fin.ext
 change (delta20 v+60).toNat=(delta20 w+60).toNat
 rw [he]
theorem gap20:∀v,0≤ delta20 v∨delta20 v≤-28:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed21 (v:Fin 21×Fin 3):Fin 63:=⟨(get64 7 (fun b=>0xcd0106a747b73421b1c16b908c60904ba3c298a206b118d686c9bb3239c9822ad3064e943af5215c1528b550464a00be2c49e17007de82) (3*v.1.val+v.2.val))%63,Nat.mod_lt _ (by decide)⟩
def next21 (v:Fin 21×Fin 3):Fin 21×Fin 3:=(v.1,v.2+1)
def delta21 (v:Fin 21×Fin 3):ℤ:=((seed21 (next21 v)).val:ℤ)-(seed21 v).val
def inverse21 (x:Fin 63):Fin 21×Fin 3:=let a:=get64 7 (fun b=>0x2008540b0e9170d5da37c2d4af28c8726343498a2e64b2e4aa18bd04add3444dcf9c081c80f4218dbc727923066a96b62a6090c4e00483) (x.val);(⟨a/3%21,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left21:LeftInverse inverse21 seed21:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective21:Bijective seed21:=by
 apply (Fintype.bijective_iff_injective_and_card seed21).mpr
 exact ⟨left21.injective,by simp⟩
def code21 (v:Fin 21×Fin 3):Fin 126:=
 ⟨(delta21 v+63).toNat,by
  have h1:=(seed21 v).isLt
  have h2:=(seed21 (next21 v)).isLt
  dsimp [delta21]
  omega⟩
def inverseDelta21 (x:Fin 126):Fin 21×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x80a62e8d93e2269daf3a38a3510814b8582c000000000000000000a00000 else 0xe246042440f9c309cab756b5a22740d23054f5b3378a1cb15c78525426c9990c34b0f)) (x.val);(⟨a/3%21,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta21:LeftInverse inverseDelta21 code21:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective21:Injective delta21:=by
 intro v w he
 apply leftDelta21.injective
 apply Fin.ext
 change (delta21 v+63).toNat=(delta21 w+63).toNat
 rw [he]
theorem gap21:∀v,0≤ delta21 v∨delta21 v≤-29:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed22 (v:Fin 22×Fin 3):Fin 66:=⟨(get64 7 (fun b=>(if b < 1 then 0x16c4f9064907bc36299a318d9007688423d3a45b9c24e8f065c980b05215c1a28ecc137e6473550017ab12a93887c5caad580e0161a8a082 else 7333)) (3*v.1.val+v.2.val))%66,Nat.mod_lt _ (by decide)⟩
def next22 (v:Fin 22×Fin 3):Fin 22×Fin 3:=(v.1,v.2+1)
def delta22 (v:Fin 22×Fin 3):ℤ:=((seed22 (next22 v)).val:ℤ)-(seed22 v).val
def inverse22 (x:Fin 66):Fin 22×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x2e2d638349a09d52c8a2f6aedf20228c4072038f931a8a03a68097317a955a86e70b19141049b309d53c72541b37ed878c6090f2d0c01092 else 133)) (x.val);(⟨a/3%22,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left22:LeftInverse inverse22 seed22:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective22:Bijective seed22:=by
 apply (Fintype.bijective_iff_injective_and_card seed22).mpr
 exact ⟨left22.injective,by simp⟩
def code22 (v:Fin 22×Fin 3):Fin 132:=
 ⟨(delta22 v+66).toNat,by
  have h1:=(seed22 v).isLt
  have h2:=(seed22 (next22 v)).isLt
  dsimp [delta22]
  omega⟩
def inverseDelta22 (x:Fin 132):Fin 22×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x209f0e76754916a6858840b11c164bcbb80a98a00000000000000000000000 else (if b < 2 then 0x40c485164278c8f6eac61c5a9543f60919b1730173d6cd1e3a26a8aa70688f9b30406890e00000 else 0))) (x.val);(⟨a/3%22,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta22:LeftInverse inverseDelta22 code22:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective22:Injective delta22:=by
 intro v w he
 apply leftDelta22.injective
 apply Fin.ext
 change (delta22 v+66).toNat=(delta22 w+66).toNat
 rw [he]
theorem gap22:∀v,0≤ delta22 v∨delta22 v≤-31:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed23 (v:Fin 23×Fin 3):Fin 69:=⟨(get64 7 (fun b=>(if b < 1 then 0x1ee128b7c805394821aa60efcf0c787c9b24e3a11d2100d116e70a315419b2802f4d9660b02335a0dd982b10c82865c6ab52257ae0a86080 else 15640861219)) (3*v.1.val+v.2.val))%69,Nat.mod_lt _ (by decide)⟩
def next23 (v:Fin 23×Fin 3):Fin 23×Fin 3:=(v.1,v.2+1)
def delta23 (v:Fin 23×Fin 3):ℤ:=((seed23 (next23 v)).val:ℤ)-(seed23 v).val
def inverse23 (x:Fin 69):Fin 23×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x64ecd2f2311c3e4675ac128b10170a10996107c39c56d1eb7810c13a5cc5422329469014607a15b092277ea84b078e433666781952430d80 else 3781836966)) (x.val);(⟨a/3%23,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left23:LeftInverse inverse23 seed23:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective23:Bijective seed23:=by
 apply (Fintype.bijective_iff_injective_and_card seed23).mpr
 exact ⟨left23.injective,by simp⟩
def code23 (v:Fin 23×Fin 3):Fin 138:=
 ⟨(delta23 v+69).toNat,by
  have h1:=(seed23 v).isLt
  have h2:=(seed23 (next23 v)).isLt
  dsimp [delta23]
  omega⟩
def inverseDelta23 (x:Fin 138):Fin 23×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x82108d641226a22f0a80bbe6a98a3852c9d9d1600000000000000000001c00000 else (if b < 2 then 0x50d240ca9b4aa0f1032c433374b9b2278aa18c72ddfbd6102134389d6ab129109f2660b0f0e100000000000 else 0))) (x.val);(⟨a/3%23,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta23:LeftInverse inverseDelta23 code23:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective23:Injective delta23:=by
 intro v w he
 apply leftDelta23.injective
 apply Fin.ext
 change (delta23 v+69).toNat=(delta23 w+69).toNat
 rw [he]
theorem gap23:∀v,0≤ delta23 v∨delta23 v≤-32:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed24 (v:Fin 24×Fin 3):Fin 72:=⟨(get64 7 (fun b=>(if b < 1 then 0x1edd08c74888c34c2dca71ae1214807c9bf5019b290908e0e88745335409a2c02d5785766cb315a2631a211cc925cac432600e0982e8e280 else 35065881524788894)) (3*v.1.val+v.2.val))%72,Nat.mod_lt _ (by decide)⟩
def next24 (v:Fin 24×Fin 3):Fin 24×Fin 3:=(v.1,v.2+1)
def delta24 (v:Fin 24×Fin 3):ℤ:=((seed24 (next24 v)).val:ℤ)-(seed24 v).val
def inverse24 (x:Fin 72):Fin 24×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x591e0c42eedab27ca4d1d4020a07322c99c147d42b68de33104e9ec35d011252c4068406561305a31c8f7e919bc6c849098aa8c270c78d80 else 7956110011630255)) (x.val);(⟨a/3%24,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left24:LeftInverse inverse24 seed24:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective24:Bijective seed24:=by
 apply (Fintype.bijective_iff_injective_and_card seed24).mpr
 exact ⟨left24.injective,by simp⟩
def code24 (v:Fin 24×Fin 3):Fin 144:=
 ⟨(delta24 v+72).toNat,by
  have h1:=(seed24 v).isLt
  have h2:=(seed24 (next24 v)).isLt
  dsimp [delta24]
  omega⟩
def inverseDelta24 (x:Fin 144):Fin 24×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x41322e2e2147615f355f0441a40a4ea61c463b8588c000000000000000000000000 else (if b < 2 then 0x34310366021e449539212a97168115bc36cce33a56f5e3142d1cb07e9142d843cf9c1864a93141c18000000000000000 else 0))) (x.val);(⟨a/3%24,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta24:LeftInverse inverseDelta24 code24:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective24:Injective delta24:=by
 intro v w he
 apply leftDelta24.injective
 apply Fin.ext
 change (delta24 v+72).toNat=(delta24 w+72).toNat
 rw [he]
theorem gap24:∀v,0≤ delta24 v∨delta24 v≤-34:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed25 (v:Fin 25×Fin 3):Fin 75:=⟨(get64 7 (fun b=>(if b < 1 then 0x16e54127c84737523dda22b0d0106aac4c03e5a21e18d16868474bb8580e31c1acd8048a68c36641649b2720c9478c40ca54097ae1492380 else 0x10518774948bf4e21ea6)) (3*v.1.val+v.2.val))%75,Nat.mod_lt _ (by decide)⟩
def next25 (v:Fin 25×Fin 3):Fin 25×Fin 3:=(v.1,v.2+1)
def delta25 (v:Fin 25×Fin 3):ℤ:=((seed25 (next25 v)).val:ℤ)-(seed25 v).val
def inverse25 (x:Fin 75):Fin 25×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x88ee08b6b1df2070517a6344c5190a1129f5c1dbbd870230292d1d3156a111c205869542a998c1ef22b06ce4da77e0d6c290909183c18480 else 0x2088e0274ba9648e52c)) (x.val);(⟨a/3%25,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left25:LeftInverse inverse25 seed25:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective25:Bijective seed25:=by
 apply (Fintype.bijective_iff_injective_and_card seed25).mpr
 exact ⟨left25.injective,by simp⟩
def code25 (v:Fin 25×Fin 3):Fin 150:=
 ⟨(delta25 v+75).toNat,by
  have h1:=(seed25 v).isLt
  have h2:=(seed25 (next25 v)).isLt
  dsimp [delta25]
  omega⟩
def inverseDelta25 (x:Fin 150):Fin 25×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x10415abe711d6235e5d31a76520b21c808c4527650b0000000000000000000001000000 else (if b < 2 then 0x12348123058e1e0c9142206c56ab0f0a4ba90fdb348701e468ae53bd606dbb33e2972a1e9508c2664a84000000000000000000000 else 0))) (x.val);(⟨a/3%25,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta25:LeftInverse inverseDelta25 code25:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective25:Injective delta25:=by
 intro v w he
 apply leftDelta25.injective
 apply Fin.ext
 change (delta25 v+75).toNat=(delta25 w+75).toNat
 rw [he]
theorem gap25:∀v,0≤ delta25 v∨delta25 v≤-35:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
def seed26 (v:Fin 26×Fin 3):Fin 78:=⟨(get64 7 (fun b=>(if b < 1 then 0x1cf150d7ca033d522dd2d24d938f8c84ac14059bae1520f947eb0140601661e2128e9770c40c4386192f12e5a039a6c9b5661e49a3296580 else 0x1da2231530c8e9044256121a3)) (3*v.1.val+v.2.val))%78,Nat.mod_lt _ (by decide)⟩
def next26 (v:Fin 26×Fin 3):Fin 26×Fin 3:=(v.1,v.2+1)
def delta26 (v:Fin 26×Fin 3):ℤ:=((seed26 (next26 v)).val:ℤ)-(seed26 v).val
def inverse26 (x:Fin 78):Fin 26×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x46edc3e9ad471752c840d0e44b1f20a1a2286f5bba6324146813172b4a70c93141019230a96a412ce59b60fde486c9c7c50ce4f421884a80 else 0x59d02682a68ebe5148311620)) (x.val);(⟨a/3%26,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem left26:LeftInverse inverse26 seed26:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem bijective26:Bijective seed26:=by
 apply (Fintype.bijective_iff_injective_and_card seed26).mpr
 exact ⟨left26.injective,by simp⟩
def code26 (v:Fin 26×Fin 3):Fin 156:=
 ⟨(delta26 v+78).toNat,by
  have h1:=(seed26 v).isLt
  have h2:=(seed26 (next26 v)).isLt
  dsimp [delta26]
  omega⟩
def inverseDelta26 (x:Fin 156):Fin 26×Fin 3:=let a:=get64 7 (fun b=>(if b < 1 then 0x10164d48cd58514887c157b8349a08e2eee50b40751c48e00000000000000000000000000 else (if b < 2 then 0x185421c3218f214a4e10f5c9e33957024b679159c898c21ba7edd13d967d89b68b522a5024b181a488070600000000000000000000000000 else 10))) (x.val);(⟨a/3%26,Nat.mod_lt _ (by decide)⟩,⟨a%3,Nat.mod_lt _ (by decide)⟩)
theorem leftDelta26:LeftInverse inverseDelta26 code26:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> rfl
theorem injective26:Injective delta26:=by
 intro v w he
 apply leftDelta26.injective
 apply Fin.ext
 change (delta26 v+78).toNat=(delta26 w+78).toNat
 rw [he]
theorem gap26:∀v,0≤ delta26 v∨delta26 v≤-37:=by
 rintro ⟨i,j⟩
 fin_cases i <;> fin_cases j <;> decide
end C3.FD
namespace C3.TS
theorem z178:Source 2 1:=by
 refine ⟨Equiv.ofBijective C3.FD.seed2 C3.FD.bijective2,?_,?_⟩
 ·exact C3.FD.injective2
 ·exact C3.FD.gap2
theorem z179:Source 3 2:=by
 refine ⟨Equiv.ofBijective C3.FT.seed3 C3.FT.bijective3,?_,?_⟩
 ·exact C3.FT.injective3
 ·exact C3.FT.gap3
theorem z180:Source 4 4:=by
 refine ⟨Equiv.ofBijective C3.FT.seed4 C3.FT.bijective4,?_,?_⟩
 ·exact C3.FT.injective4
 ·exact C3.FT.gap4
theorem z181:Source 5 5:=by
 refine ⟨Equiv.ofBijective C3.FT.seed5 C3.FT.bijective5,?_,?_⟩
 ·exact C3.FT.injective5
 ·exact C3.FT.gap5
theorem z182:Source 6 7:=by
 refine ⟨Equiv.ofBijective C3.FT.seed6 C3.FT.bijective6,?_,?_⟩
 ·exact C3.FT.injective6
 ·exact C3.FT.gap6
theorem z183:Source 7 8:=by
 refine ⟨Equiv.ofBijective C3.FT.seed7 C3.FT.bijective7,?_,?_⟩
 ·exact C3.FT.injective7
 ·exact C3.FT.gap7
theorem z184:Source 8 10:=by
 refine ⟨Equiv.ofBijective C3.FT.seed8 C3.FT.bijective8,?_,?_⟩
 ·exact C3.FT.injective8
 ·exact C3.FT.gap8
theorem z185:Source 9 11:=by
 refine ⟨Equiv.ofBijective C3.FD.seed9 C3.FD.bijective9,?_,?_⟩
 ·exact C3.FD.injective9
 ·exact C3.FD.gap9
theorem z186:Source 10 13:=by
 refine ⟨Equiv.ofBijective C3.FD.seed10 C3.FD.bijective10,?_,?_⟩
 ·exact C3.FD.injective10
 ·exact C3.FD.gap10
theorem z187:Source 11 14:=by
 refine ⟨Equiv.ofBijective C3.FD.seed11 C3.FD.bijective11,?_,?_⟩
 ·exact C3.FD.injective11
 ·exact C3.FD.gap11
theorem z188:Source 12 16:=by
 refine ⟨Equiv.ofBijective C3.FD.seed12 C3.FD.bijective12,?_,?_⟩
 ·exact C3.FD.injective12
 ·exact C3.FD.gap12
theorem z189:Source 13 17:=by
 refine ⟨Equiv.ofBijective C3.FD.seed13 C3.FD.bijective13,?_,?_⟩
 ·exact C3.FD.injective13
 ·exact C3.FD.gap13
theorem z190:Source 14 19:=by
 refine ⟨Equiv.ofBijective C3.FD.seed14 C3.FD.bijective14,?_,?_⟩
 ·exact C3.FD.injective14
 ·exact C3.FD.gap14
theorem z191:Source 15 20:=by
 refine ⟨Equiv.ofBijective C3.FD.seed15 C3.FD.bijective15,?_,?_⟩
 ·exact C3.FD.injective15
 ·exact C3.FD.gap15
theorem z192:Source 16 22:=by
 refine ⟨Equiv.ofBijective C3.FD.seed16 C3.FD.bijective16,?_,?_⟩
 ·exact C3.FD.injective16
 ·exact C3.FD.gap16
theorem z193:Source 17 23:=by
 refine ⟨Equiv.ofBijective C3.FD.seed17 C3.FD.bijective17,?_,?_⟩
 ·exact C3.FD.injective17
 ·exact C3.FD.gap17
theorem z194:Source 18 25:=by
 refine ⟨Equiv.ofBijective C3.FD.seed18 C3.FD.bijective18,?_,?_⟩
 ·exact C3.FD.injective18
 ·exact C3.FD.gap18
theorem z195:Source 19 26:=by
 refine ⟨Equiv.ofBijective C3.FD.seed19 C3.FD.bijective19,?_,?_⟩
 ·exact C3.FD.injective19
 ·exact C3.FD.gap19
theorem z196:Source 20 28:=by
 refine ⟨Equiv.ofBijective C3.FD.seed20 C3.FD.bijective20,?_,?_⟩
 ·exact C3.FD.injective20
 ·exact C3.FD.gap20
theorem z197:Source 21 29:=by
 refine ⟨Equiv.ofBijective C3.FD.seed21 C3.FD.bijective21,?_,?_⟩
 ·exact C3.FD.injective21
 ·exact C3.FD.gap21
theorem z198:Source 22 31:=by
 refine ⟨Equiv.ofBijective C3.FD.seed22 C3.FD.bijective22,?_,?_⟩
 ·exact C3.FD.injective22
 ·exact C3.FD.gap22
theorem z199:Source 23 32:=by
 refine ⟨Equiv.ofBijective C3.FD.seed23 C3.FD.bijective23,?_,?_⟩
 ·exact C3.FD.injective23
 ·exact C3.FD.gap23
theorem z200:Source 24 34:=by
 refine ⟨Equiv.ofBijective C3.FD.seed24 C3.FD.bijective24,?_,?_⟩
 ·exact C3.FD.injective24
 ·exact C3.FD.gap24
theorem z201:Source 25 35:=by
 refine ⟨Equiv.ofBijective C3.FD.seed25 C3.FD.bijective25,?_,?_⟩
 ·exact C3.FD.injective25
 ·exact C3.FD.gap25
theorem z202:Source 26 37:=by
 refine ⟨Equiv.ofBijective C3.FD.seed26 C3.FD.bijective26,?_,?_⟩
 ·exact C3.FD.injective26
 ·exact C3.FD.gap26
end C3.TS
namespace C3.FiveCopy
variable {V:Type*} {N:ℕ}
theorem z203 (next:V→ V) (f:V→ Fin N) (hf:Injective f)
  (color:V→ Fin 3) (hc:∀v,color v≠color (next v))
  (P:ℕ) (hP:1≤ P)
  (hp:∀v,((f (next v)).val:ℤ)-(f v).val≤0∨
   (P:ℤ)≤((f (next v)).val:ℤ)-(f v).val):
  ∀x:V×Fin 5,
   ((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val≤0∨
   ((5*P-2:ℕ):ℤ)≤((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val:=by
 rintro ⟨v,i⟩
 have hb:=z168 (color v) (color (next v)) (hc v) i
 have hn:((f (next v)).val:ℤ)-(f v).val≠0:=by
  intro he
  have hfv:f (next v)=f v:=Fin.ext (by omega)
  have hv:next v=v:=hf hfv
  exact hc v (congrArg color hv.symm)
 have hnat:((5*P-2:ℕ):ℤ)=5*(P:ℤ)-2:=by omega
 simp only [label,Int.natCast_add,Int.natCast_mul]
 rw [hnat]
 rcases hp v with hp|hp
 ·left;omega
 ·right;omega
end C3.FiveCopy
namespace C3.SevenCopy
variable {V:Type*} {N:ℕ}
theorem z203 (next:V→ V) (f:V→ Fin N) (hf:Injective f)
  (color:V→ Fin 3) (hc:∀v,color v≠color (next v))
  (P:ℕ) (hP:1≤ P)
  (hp:∀v,((f (next v)).val:ℤ)-(f v).val≤0∨
   (P:ℤ)≤((f (next v)).val:ℤ)-(f v).val):
  ∀x:V×Fin 7,
   ((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val≤0∨
   ((7*P-3:ℕ):ℤ)≤((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val:=by
 rintro ⟨v,i⟩
 have hb:=z168 (color v) (color (next v)) (hc v) i
 have hn:((f (next v)).val:ℤ)-(f v).val≠0:=by
  intro he
  have hfv:f (next v)=f v:=Fin.ext (by omega)
  have hv:next v=v:=hf hfv
  exact hc v (congrArg color hv.symm)
 have hnat:((7*P-3:ℕ):ℤ)=7*(P:ℤ)-3:=by omega
 simp only [label,Int.natCast_add,Int.natCast_mul]
 rw [hnat]
 rcases hp v with hp|hp
 ·left;omega
 ·right;omega
end C3.SevenCopy
namespace C3.TS
def Y4 (s P G:ℕ):Prop:=
 ∃e:(Fin s×Fin 3)≃ Fin (3*s),Injective (delta e)∧
  (∀v,delta e v≤0∨(P:ℤ)≤ delta e v)∧
  (∀v,0≤ delta e v∨delta e v≤-(G:ℤ))
theorem Y4.Y20 {s G:ℕ} (hs:Source s G):Y4 s 1 G:=by
 obtain ⟨e,hi,hg⟩:=hs
 exact ⟨e,hi,by intro v;omega,hg⟩
theorem Y4.five {s P G:ℕ} (hs:Y4 s P G) (hP:1≤ P) (hG:1≤ G):
  Y4 (5*s) (5*P-2) (5*G-2):=by
 obtain ⟨e,hi,hp,hg⟩:=hs
 refine ⟨copyFive e,?_,?_,?_⟩
 ·intro v w he
  apply (spread s 5).injective
  apply C3.FiveCopy.z171 next e hi Prod.snd z174
  simpa only [z175] using he
 ·intro v
  have h:=C3.FiveCopy.z203 next e e.injective Prod.snd z174 P hP hp (spread s 5 v)
  simpa only [z175] using h
 ·intro v
  have h:=C3.FiveCopy.z172 next e e.injective Prod.snd z174 G hG hg (spread s 5 v)
  simpa only [z175] using h
theorem Y4.seven {s P G:ℕ} (hs:Y4 s P G) (hP:1≤ P) (hG:1≤ G):
  Y4 (7*s) (7*P-3) (7*G-3):=by
 obtain ⟨e,hi,hp,hg⟩:=hs
 refine ⟨copySeven e,?_,?_,?_⟩
 ·intro v w he
  apply (spread s 7).injective
  apply C3.SevenCopy.z171 next e hi Prod.snd z174
  simpa only [z176] using he
 ·intro v
  have h:=C3.SevenCopy.z203 next e e.injective Prod.snd z174 P hP hp (spread s 7 v)
  simpa only [z176] using h
 ·intro v
  have h:=C3.SevenCopy.z172 next e e.injective Prod.snd z174 G hG hg (spread s 7 v)
  simpa only [z176] using h
end C3.TS
namespace C3.TC
def baseSize (i:Fin 27):ℕ:=
 if i.val<25 then i.val+2 else if i.val=25 then 32 else 38
def baseGap (i:Fin 27):ℕ:=
 ![1,2,4,5,7,8,10,11,13,14,16,17,19,20,22,23,25,26,28,29,31,32,34,35,37,34,38] i
inductive Code
 | base (i:Fin 27)
 | five (c:Code)
 | seven (c:Code)
def Code.size:Code→ℕ
 | .base i=>baseSize i
 | .five c=>5*c.size
 | .seven c=>7*c.size
def Code.pgap:Code→ℕ
 | .base _=>1
 | .five c=>5*c.pgap-2
 | .seven c=>7*c.pgap-3
def Code.ngap:Code→ℕ
 | .base i=>baseGap i
 | .five c=>5*c.ngap-2
 | .seven c=>7*c.ngap-3
theorem Code.geometry (c:Code):
  2≤ c.size∧1≤ c.pgap∧1≤ c.ngap∧2*c.pgap≤3*c.size∧2*c.ngap≤3*c.size:=by
 induction c with
 | base i=>fin_cases i <;> decide
 | five c ih=>simp only [Code.size,Code.pgap,Code.ngap];omega
 | seven c ih=>simp only [Code.size,Code.pgap,Code.ngap];omega
def BasesRealized:Prop:=∀i:Fin 27,C3.TS.Y4 (baseSize i) 1 (baseGap i)
theorem Code.sound (hb:BasesRealized) (c:Code):
  C3.TS.Y4 c.size c.pgap c.ngap:=by
 induction c with
 | base i=>exact hb i
 | five c ih=>exact ih.five c.geometry.2.1 c.geometry.2.2.1
 | seven c ih=>exact ih.seven c.geometry.2.1 c.geometry.2.2.1
end C3.TC
namespace C3.FC
def finiteSize (i:Fin 22):ℕ:=(if i.val < 11 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 1 else 2) else (if i.val < 3 then 3 else (if i.val < 4 then 4 else 5))) else (if i.val < 8 then (if i.val < 6 then 6 else (if i.val < 7 then 7 else 8)) else (if i.val < 9 then 9 else (if i.val < 10 then 10 else 11)))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then 13 else 15) else (if i.val < 14 then 19 else (if i.val < 15 then 26 else 29))) else (if i.val < 19 then (if i.val < 17 then 30 else (if i.val < 18 then 33 else 36)) else (if i.val < 20 then 38 else (if i.val < 21 then 42 else 50)))))
def finitePositive (i:Fin 22):ℕ:=(if i.val < 11 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 1 else 2) else (if i.val < 3 then 2 else (if i.val < 4 then 3 else 4))) else (if i.val < 8 then (if i.val < 6 then 4 else (if i.val < 7 then 5 else 6)) else (if i.val < 9 then 7 else 8))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then 10 else 11) else (if i.val < 14 then 14 else (if i.val < 15 then 17 else 19))) else (if i.val < 19 then (if i.val < 17 then 20 else (if i.val < 18 then 22 else 25)) else (if i.val < 20 then 25 else (if i.val < 21 then 28 else 33)))))
def finiteNegative (i:Fin 22):ℕ:=(if i.val < 11 then (if i.val < 5 then (if i.val < 2 then 2 else (if i.val < 3 then 2 else (if i.val < 4 then 3 else 4))) else (if i.val < 8 then (if i.val < 6 then 4 else (if i.val < 7 then 5 else 6)) else (if i.val < 9 then 7 else (if i.val < 10 then 6 else 8)))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then 10 else 11) else (if i.val < 14 then 14 else (if i.val < 15 then 18 else 19))) else (if i.val < 19 then (if i.val < 17 then 20 else (if i.val < 18 then 22 else 24)) else (if i.val < 20 then 25 else (if i.val < 21 then 28 else 33)))))
inductive Code
 | finite (i:Fin 22)
 | uniform (k:ℕ)
def Code.size:Code→ℕ
 | .finite i=>finiteSize i
 | .uniform k=>12*k+24
def Code.pgap:Code→ℕ
 | .finite i=>finitePositive i
 | .uniform k=>8*k+16
def Code.ngap:Code→ℕ
 | .finite i=>finiteNegative i
 | .uniform k=>8*k+16
theorem Code.geometry (c:Code):1≤ c.size∧1≤ c.pgap∧1≤ c.ngap∧2*c.pgap≤5*c.size∧2*c.ngap≤5*c.size:=by
 cases c with
 | finite i=>fin_cases i <;> decide
 | uniform k=>simp only[Code.size,Code.pgap,Code.ngap];omega
end C3.FC
namespace C3.CT
open C3.G C3.B
def Y12 (n:ℕ) (test:ℕ→ Bool):Bool:=(List.range n).all test
theorem z204 {n:ℕ} {test:ℕ→ Bool} (h:Y12 n test=true)
  (i:ℕ) (hi:i< n):test i=true:=by
 have mem:i∈List.range n:=List.mem_range.mpr hi
 have go:∀xs:List ℕ,xs.all test=true→∀i∈xs,test i=true:=by
  intro xs
  induction xs with
  | nil=>simp
  | cons x xs ih=>
   intro hh i hm
   simp only [List.all_cons,Bool.and_eq_true] at hh
   rcases List.mem_cons.mp hm with rfl|hm
   ·exact hh.1
   ·exact ih hh.2 i hm
 exact go _ h i mem
structure Data (q N R P Q:ℕ) where
 len:ℕ→ℕ
 label:ℕ→ Fin N
 inverseLabel:ℕ→ℕ
 inverseDelta:ℕ→ℕ
 phase:Bool
 zeroDelta:ℤ
namespace Data
variable {q N R P Q:ℕ}
def lengths (c:Data q N R P Q) (i:Fin q):ℕ:=c.len i.val
def key (c:Data q N R P Q) (v:Vert c.lengths):ℕ:=5*v.1.val+v.2.val
def seed (c:Data q N R P Q) (v:Vert c.lengths):Fin N:=c.label (c.key v)
def rawDelta (c:Data q N R P Q) (i j:ℕ):ℤ:=
 ((c.label (5*i+(if j+1< c.len i then j+1 else 0))).val:ℤ)-(c.label (5*i+j)).val
def Point (c:Data q N R P Q) (i j:ℕ):Prop:=
 c.inverseLabel (c.label (5*i+j)).val=5*i+j∧
 c.inverseDelta (c.rawDelta i j+N).toNat=5*i+j∧
 (c.rawDelta i j≤0∨(P:ℤ)≤ c.rawDelta i j)∧
 (0≤ c.rawDelta i j∨c.rawDelta i j≤-(Q:ℤ))∧
 ((i< R∧j=0)∨if c.phase then
  -(N:ℤ)+R< c.rawDelta i j∧c.rawDelta i j<(N:ℤ)-R
  else c.rawDelta i j<(N:ℤ)-R)∧
 (c.phase=true→((c.label (5*i+j)).val=0→ c.rawDelta i j=c.zeroDelta)∧
  ((c.label (5*i+j)).val≠0→ c.rawDelta i j< c.zeroDelta))
instance pointDecidable (c:Data q N R P Q) (i j:ℕ):Decidable (c.Point i j):=by
 unfold Point
 infer_instance
def valid (c:Data q N R P Q):Bool:=
 decide (R≤ q∧2*R+2≤ N∧(∑i:Fin q,c.len i.val)=N) &&
 (Y12 q (fun i=>decide (2≤ c.len i∧c.len i≤5) &&
   Y12 (c.len i) (fun j=>decide (c.Point i j))) &&
  Y12 R (fun i=>if c.phase then
   decide ((c.label (5*i)).val=N-1-i∧(c.label (5*i+1)).val=i)
   else decide ((c.label (5*i)).val=i+1∧(c.label (5*i+1)).val=N-1-i)))
theorem global {c:Data q N R P Q} (h:c.valid=true):
  R≤ q∧2*R+2≤ N∧(∑i:Fin q,c.len i.val)=N:=by
 have hh:=h
 simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
 exact hh.1
theorem rows {c:Data q N R P Q} (h:c.valid=true) (i:ℕ) (hi:i< q):
  2≤ c.len i∧c.len i≤5∧Y12 (c.len i) (fun j=>decide (c.Point i j))=true:=by
 have hh:=h
 simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
 have hr:=z204 hh.2.1 i hi
 simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hr
theorem point {c:Data q N R P Q} (h:c.valid=true) (i j:ℕ) (hi:i< q) (hj:j< c.len i):
  c.Point i j:=by
 have hh:=z204 (rows h i hi).2.2 j hj
 exact of_decide_eq_true hh
theorem z205 {c:Data q N R P Q} (h:c.valid=true) (i:ℕ) (hi:i< R):
  if c.phase then (c.label (5*i)).val=N-1-i∧(c.label (5*i+1)).val=i
  else (c.label (5*i)).val=i+1∧(c.label (5*i+1)).val=N-1-i:=by
 have hh:=h
 simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
 have hp:=z204 hh.2.2 i hi
 split_ifs at hp ⊢ <;> simpa only [decide_eq_true_eq] using hp
theorem z206 {c:Data q N R P Q} (h:c.valid=true):Injective c.key:=by
 rintro ⟨i,j⟩ ⟨k,l⟩ he
 have hj:=j.isLt
 have hl:=l.isLt
 change j.val< c.len i.val at hj
 change l.val< c.len k.val at hl
 have hb:=(rows h i.val i.isLt).2.1
 have hc:=(rows h k.val k.isLt).2.1
 have hik:i=k:=Fin.ext (by change 5*i.val+j.val=5*k.val+l.val at he;omega)
 subst k
 have hjl:j=l:=Fin.ext (by change 5*i.val+j.val=5*i.val+l.val at he;omega)
 subst l
 rfl
theorem z158 {c:Data q N R P Q} (h:c.valid=true):Injective c.seed:=by
 intro v w he
 have hv:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).1
 have hw:=(point h w.1.val w.2.val w.1.isLt w.2.isLt).1
 have hh:=congrArg c.inverseLabel (congrArg Fin.val he)
 change c.inverseLabel (c.label (5*v.1.val+v.2.val)).val=
  c.inverseLabel (c.label (5*w.1.val+w.2.val)).val at hh
 rw [hv,hw] at hh
 exact z206 h hh
def equiv (c:Data q N R P Q) (h:c.valid=true):Vert c.lengths≃ Fin N:=
 Equiv.ofBijective c.seed ((Fintype.bijective_iff_injective_and_card c.seed).mpr
  ⟨z158 h,by
   simp only [Vert,Fintype.card_sigma,Fintype.card_fin]
   exact (global h).2.2⟩)
theorem z207 (c:Data q N R P Q) (h:c.valid=true) (v:Vert c.lengths):
 diff (c.equiv h) v=c.rawDelta v.1.val v.2.val:=rfl
theorem z208 {c:Data q N R P Q} (h:c.valid=true):
  Injective (diff (c.equiv h)):=by
 intro v w he
 have hv:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).2.1
 have hw:=(point h w.1.val w.2.val w.1.isLt w.2.isLt).2.1
 have hh:=congrArg (fun d:ℤ=>c.inverseDelta (d+N).toNat) he
 rw [z207,z207,hv,hw] at hh
 exact z206 h hh
theorem Y39 {c:Data q N R P Q} (h:c.valid=true):Y1 P (diff (c.equiv h)):=by
 intro v
 exact (point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.1
theorem Y40 {c:Data q N R P Q} (h:c.valid=true):Y0 Q (diff (c.equiv h)):=by
 intro v
 exact (point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.2.1
def stateA (c:Data q N R P Q) (h:c.valid=true) (ha:c.phase=false):
  Y37 c.lengths N R where
 hL:=by intro i;exact (rows h i.val i.isLt).1
 active:=(global h).1
 room:=(global h).2.1
 f:=c.equiv h
 inj:=z208 h
 ports:=by
  intro i
  have hp:=z205 h i.val i.isLt
  rw [ha] at hp
  exact hp
 bound:=by
  intro v hv
  have hp:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.2.2.1
  rw [ha] at hp
  exact hp.resolve_left hv
def stateB (c:Data q N R P Q) (h:c.valid=true) (hb:c.phase=true):
  Y38 c.lengths N R where
 hL:=by intro i;exact (rows h i.val i.isLt).1
 active:=(global h).1
 room:=(global h).2.1
 f:=c.equiv h
 inj:=z208 h
 ports:=by
  intro i
  have hp:=z205 h i.val i.isLt
  rw [hb] at hp
  exact hp
 bound:=by
  intro v hv
  have hp:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.2.2.1
  rw [hb] at hp
  exact hp.resolve_left hv
 maximum:=by
  intro v w hw hv
  have hvm:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.2.2.2 hb
  have hwm:=(point h w.1.val w.2.val w.1.isLt w.2.isLt).2.2.2.2.2 hb
  have h1:=hvm.2 hv
  have h2:=hwm.1 hw
  rw [z207,z207]
  omega
end Data
end C3.CT
namespace C3.C.M3m1e0
open C3.CT C3.B C3.G
def data:Data 3 11 1 1 1 where
 len:=fun n=>(if n < 1 then 5 else 3)
 label:=fun n=>⟨(get64 8 (fun b=>0x108050000060403020709000a) (n))%11,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x20b03070a0605040c01) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x1040000000c0a0605000002070003000b00000000) (n)
 phase:=true
 zeroDelta:=9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 11 1:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M3m1e0
namespace C3.C.M3m1e1
open C3.CT C3.B C3.G
def data:Data 4 15 1 1 1 where
 len:=fun n=>(if n < 2 then (if n < 1 then 5 else 3) else (if n < 3 then 3 else 4))
 label:=fun n=>⟨(get64 8 (fun b=>0xc0b0108000005070200000a040906030d000e) (n))%15,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x2121107050f0b040c06030a1001) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x1000010000400060a0003001100070b0c1205000f0000020000000000) (n)
 phase:=true
 zeroDelta:=13
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 15 1:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M3m1e1
namespace C3.C.M5m2e0
open C3.CT C3.B C3.G
def data:Data 5 19 2 1 1 where
 len:=fun n=>(if n < 2 then 5 else 3)
 label:=fun n=>⟨(get64 8 (fun b=>0x50f0200000c030b0000080e0a090d0601110704100012) (n))%19,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x502150b08110f0a090c0407160310140601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x100001400040010090700060a030c000011001608000b000f0015000200000005000000) (n)
 phase:=true
 zeroDelta:=16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 19 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M5m2e0
namespace C3.C.M5m2e1
open C3.CT C3.B C3.G
def data:Data 6 23 2 1 1 where
 len:=fun n=>(if n < 3 then (if n < 1 then 5 else (if n < 2 then 5 else 3)) else (if n < 4 then 3 else (if n < 5 then 3 else 4)))
 label:=fun n=>⟨(get64 8 (fun b=>0x8040d0e00001311050000030a10000009020c0b0f0601150712140016) (n))%23,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x5021603150f08191a0a09100c1c0407141b110b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x10000000004001114000907000b1c061b0c15000019020008000f10001a0a03000016000000000005000000) (n)
 phase:=true
 zeroDelta:=20
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 23 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M5m2e1
namespace C3.C.M6m2e1
open C3.CT C3.B C3.G
def data:Data 7 26 2 1 1 where
 len:=fun n=>(if n < 3 then (if n < 1 then 5 else (if n < 2 then 5 else 3)) else (if n < 5 then 3 else (if n < 6 then 3 else 4)))
 label:=fun n=>⟨(get64 8 (fun b=>0x70815120000060c130000140a05000002100e00000b04030f11160118090d170019) (n))%26,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x502071f16191e0810090f031a0c150420211b140b0a110601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x10006000000000400001b11211509000b0014001e0f0a0020080003071a190c000200001f10160000000000000005000000) (n)
 phase:=true
 zeroDelta:=23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 26 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M6m2e1
namespace C3.C.M6m3e0
open C3.CT C3.B C3.G
def data:Data 6 24 3 1 1 where
 len:=fun n=>(if n < 3 then 5 else 3)
 label:=fun n=>⟨(get64 8 (fun b=>0x8131000000d0f0900000c120e050407021503110a0116060b140017) (n))%24,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a021a100819150f16110307141b0c040e0d090b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x10900040e000000000000061b07140b0f19110d0000150c160310000002001a000008000000000a0005000000) (n)
 phase:=true
 zeroDelta:=20
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 24 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M6m3e0
namespace C3.C.M6m3e1
open C3.CT C3.B C3.G
def data:Data 7 28 3 1 1 where
 len:=fun n=>(if n < 3 then 5 else (if n < 5 then 3 else (if n < 6 then 3 else 4)))
 label:=fun n=>⟨(get64 8 (fun b=>0x71704120000050d11000009130c00000a08030f141002190b160e011a061518001b) (n))%28,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a022008030d151e190c0e071a140911161021041b1f0f0b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x1000004001f000000090b061b210e000714000f0c16100000000002190d00111a00150800001e03200000000000000a0005000000) (n)
 phase:=true
 zeroDelta:=24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 28 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M6m3e1
namespace C3.C.M7m2e1
open C3.CT C3.B C3.G
def data:Data 8 29 2 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else 3) else (if n < 6 then 3 else (if n < 7 then 3 else 4)))
 label:=fun n=>⟨(get64 8 (fun b=>0x121503110000050c0e0000100d070000130b1800000902140000061716190a0f011b08041a001c) (n))%29,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50209140b0a250f1626231b071e1a1f15081104190c200324100601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x10000000000040024000c0806000011002015101916031a090a00261e250007001f001b000000142300000b0f0000000200000005000000) (n)
 phase:=true
 zeroDelta:=26
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 29 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M7m2e1
namespace C3.C.M7m3e0
open C3.CT C3.B C3.G
def data:Data 7 27 3 1 1 where
 len:=fun n=>(if n < 3 then 5 else 3)
 label:=fun n=>⟨(get64 8 (fun b=>0xc1605000013090300000b0a0d00000f100704080e02181106140119151217001a) (n))%27,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a021f04071b030910110c142016151a0d0f081e0e190b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x100000e06001e000000000b081a0f0900190400031615001000140d020c2011001f00000007001b00000000000a0005000000) (n)
 phase:=true
 zeroDelta:=23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 27 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M7m3e0
namespace C3.C.M7m3e1
open C3.CT C3.B C3.G
def data:Data 8 31 3 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else (if n < 6 then 3 else (if n < 7 then 3 else 4)))
 label:=fun n=>⟨(get64 8 (fun b=>0x70315060000171a11000019080f000005140d000010120c0a0916021c04180b011d0e131b001e) (n))%31,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a021f1b08200c241503101e111904140f070e0d1a26231609250b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x10009000000000b000e1a042300070000061e16140f002500000d0026101f1103201902001b00000c0015000024000800000000000a0005000000) (n)
 phase:=true
 zeroDelta:=27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 31 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M7m3e1
namespace C3.C.M8m2e1
open C3.CT C3.B C3.G
def data:Data 9 32 2 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else 3) else (if n < 6 then 3 else (if n < 7 then 3 else (if n < 8 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x15171b0c000009051c000006180d0000120f1400000e19040000030a0b000010130211071a011e16081d001f) (n))%32,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x502232907151f2a042b190b1b090c1a161e280f10250308202414110a0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x100000006000000140025000a00280309001e080411200000241a1b00000f2a0b29190010002b161500000c0000001f0700020023000000000005000000) (n)
 phase:=true
 zeroDelta:=29
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 32 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M8m2e1
namespace C3.C.M8m3e0
open C3.CT C3.B C3.G
def data:Data 8 30 3 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else 3)
 label:=fun n=>⟨(get64 8 (fun b=>0x1004110000180e030000090c12000014190b00000a070f131708021b051516011c0d061a001d) (n))%30,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0215200d0708160e1923250f1f041a14111b0c100309241e0b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x1000009000600000000040c1400241e1f1b0e030b11001000250007001a0d1519000f160000002300000800000002200000000a0005000000) (n)
 phase:=true
 zeroDelta:=26
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 30 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M8m3e0
namespace C3.C.M8m3e1
open C3.CT C3.B C3.G
def data:Data 9 34 3 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else (if n < 6 then 3 else (if n < 7 then 3 else (if n < 8 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x814071a0000130e0a00001c101d000016060c00001912150000170405031b18021f09110b01200d0f1e0021) (n))%34,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a021e200d28160c111b142a2515081f032404190723092b291a0f100e0b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0xe00000000090b0004102b001a0000291f00060000150724230c0020000f03141600190008251b002a1e000200001128000000000d000000000a0005000000 else 1)) (n)
 phase:=true
 zeroDelta:=30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 34 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M8m3e1
namespace C3.C.M8m4e1
open C3.CT C3.B C3.G
def data:Data 9 36 4 1 1 where
 len:=fun n=>(if n < 4 then 5 else (if n < 6 then 3 else (if n < 7 then 3 else (if n < 8 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0xa181b1a000014160e00001e0d08000004131d00001217050c100703200b09110221151c190122060f1f0023) (n))%36,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f022019082928072a152409251a160c1203231f130e2b0d1e1104141b100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x1b06000e001300141f2b0b0009000000112300001e10070d2800002429121525080c03190000162a1a020000000000200000000000000f000a0005000000 else 16778240)) (n)
 phase:=true
 zeroDelta:=31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 36 4:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M8m4e1
namespace C3.C.M9m2e1
open C3.CT C3.B C3.G
def data:Data 10 35 2 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else 3) else (if n < 7 then 3 else (if n < 8 then 3 else (if n < 9 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x30c1b1e00000f0b1500001a041c000013181f00000d061200001d0809000011071400001605170e191001210a02200022) (n))%35,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x5021e2d16232e25081f0a0c280f201911072a091b2f29041415101a0b2430030601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x300000040024150009000b0006000020001007031a2a1b2911250c0014002d001f001e002f2808190f002e00000a0016000000230000000000020005000000 else 16777216)) (n)
 phase:=true
 zeroDelta:=32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 35 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m2e1
namespace C3.C.M9m3e0
open C3.CT C3.B C3.G
def data:Data 9 33 3 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else 3)
 label:=fun n=>⟨(get64 8 (fun b=>0xc10130000170b0d00001914050000061c070000081b11000018120f0e0315021e04091a011f0a161d0020) (n))%33,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a021a1507201125030c1f281014290f0e232a24040816191b1e090d0b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x10009000600000419000b00000e1e0000240d1416002a101f000f001b0000232829080002001125000300000000070c1520001a00000000000a0005000000 else 0)) (n)
 phase:=true
 zeroDelta:=29
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 33 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m3e0
namespace C3.C.M9m3e1
open C3.CT C3.B C3.G
def data:Data 10 37 3 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else (if n < 7 then 3 else (if n < 8 then 3 else (if n < 9 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x1b060c1600000f101400001e1c03000018091f00001a110d0000130b1d000017070e150a19022212200401230508210024) (n))%37,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a02081e251424301b0c20112d0e2816091a292a0f192e150d1f03102f0407230b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x23000b002f00000009101f000e000d161a1520002a190624000029000328302e0f00112d00001b080c0000140000001e0000020025000000000a0005000000 else 281492156581632)) (n)
 phase:=true
 zeroDelta:=33
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 37 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m3e1
namespace C3.C.M9m4e0
open C3.CT C3.B C3.G
def data:Data 9 35 4 1 1 where
 len:=fun n=>(if n < 4 then 5 else 3)
 label:=fun n=>⟨(get64 8 (fun b=>0x181d05000016121500000f170d00000e0b0a00001a1304140819031f0c061b0220111c09012107101e0022) (n))%35,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f0229080c16112a1f25231315240903201b1e0e1a190712040d2814100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x4000b280010000e0700000914000012131e0006150d00241a0019002520231b2900001f030008000002000011002a000c1600000000000f000a0005000000 else 256)) (n)
 phase:=true
 zeroDelta:=30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 35 4:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m4e0
namespace C3.C.M9m4e1
open C3.CT C3.B C3.G
def data:Data 10 39 4 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else (if n < 3 then 5 else (if n < 4 then 5 else 3))) else (if n < 7 then 3 else (if n < 8 then 3 else (if n < 9 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x41e120f0000171b0b0000180e0700001f080a0000051c0d00001306151016200323091d140224111a190125210c220026) (n))%39,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f020411202f0d1a290807252a12140c162e09132d241903281e0e1f23151b30100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x61f000309130b00281900152e30240c1b230004002d160700001e0029001200000811002a000014002500000d20021a00002f00000000000f000a0005000000 else 0x10000000010000e0000)) (n)
 phase:=true
 zeroDelta:=34
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 39 4:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m4e1
namespace C3.C.M9m5e1
open C3.CT C3.B C3.G
def data:Data 10 41 5 1 1 where
 len:=fun n=>(if n < 5 then 5 else (if n < 7 then 3 else (if n < 8 then 3 else (if n < 9 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x220d1719000010091c000018131a000015160500001b1e07200e1d042408141f03250c120f0226110b210127060a230028) (n))%41,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f1402300718111a16281b232d252e1f2012240d092a0c172f0e0803291319041e15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x92f0000171e0000000b2a00000000290824180c2500001f2d1a03000d2300302e1112000016200000281b000700000200000000000014000f000a0005000000 else 0x104000600001310000e150019)) (n)
 phase:=true
 zeroDelta:=35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 41 5:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m5e1
namespace C3.C.M10m2e1
open C3.CT C3.B C3.G
def data:Data 11 38 2 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else 3) else (if n < 8 then 3 else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x20c1e0d00001a0b1800000a03060000220e1c000007161300000f1f0800002005210000141209000019151017111d0124041b230025) (n))%38,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x5022514161a330723032f0c2d091f0b111e10080a1b2432342e2a0f192028150429350601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x19000024000032002e00092035000f0029080a0b1e101600002f282a00251b020c3411072d231f1a00330000000003000000001400000000000005000000 else 0x1000400000000061500)) (n)
 phase:=true
 zeroDelta:=35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 38 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m2e1
namespace C3.C.M10m3e1
open C3.CT C3.B C3.G
def data:Data 11 40 3 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else (if n < 8 then 3 else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x80a130f0000061c170000071f04000015122000000b1e1100001b221000001d090e000005231a16140c0225030d2101261918240027) (n))%40,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a02101a0723291f162e1b0f04032d0e250d33241e193214080c203415352a2f1128090b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x111500192f000e041e00250b0f0c35202d32240d030000342a0014001a0033081b020023160000001f07002e0029000000000010000000000a0005000000 else 0x1090000060000000028000000)) (n)
 phase:=true
 zeroDelta:=36
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 40 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m3e1
namespace C3.C.M10m4e1
open C3.CT C3.B C3.G
def data:Data 11 42 4 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else (if n < 3 then 5 else (if n < 4 then 5 else 3))) else (if n < 8 then 3 else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x1f2022150000120b1e00001a1d2300000519210000140a0400001b16060000240d18110f1c0326070e130227100c0901281708250029) (n))%42,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f021628332334352d29111b2a2414041a32200c2f1309120d15082e1f07030e19251e100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x130000040b190300322f001f2a062e1e1a0807120000343329000c280d23003514161100002000002d241b000000000000000200000000000f000a0005000000 else 0x1000000000e00000025000010091500)) (n)
 phase:=true
 zeroDelta:=37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 42 4:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m4e1
namespace C3.C.M10m5e0
open C3.CT C3.B C3.G
def data:Data 10 40 5 1 1 where
 len:=fun n=>(if n < 5 then 5 else 3)
 label:=fun n=>⟨(get64 8 (fun b=>0x1906170000181b1100000f090e0000211c130000201d100b141a0423071e0503240a16120225151f0801260d0c220027) (n))%40,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f1402201b08121a1f29162f2a2d0d09171e0c281925230403180e2407132e1115100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x71500002e00090b0000190000281e0006241f0c1a100300252f290023162a001708000d0020001b2d0000000002120000000000000014000f000a0005000000 else 0x10000000013000e041118)) (n)
 phase:=true
 zeroDelta:=34
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 40 5:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m5e0
namespace C3.C.M10m5e1
open C3.CT C3.B C3.G
def data:Data 11 44 5 1 1 where
 len:=fun n=>(if n < 5 then 5 else (if n < 8 then 3 else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x200b121300000e0810000023150d00001c211a00000a091d0000071925160c1f04271114240328060f1e0229052217012a1b1826002b) (n))%44,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f140219112a082435160c1e2504231a03071829123233132d0d2f281734201f2e1b0e0915100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x200018040029000007170028232e0000032f1f00322512002400332d0d00001935020c11001a161e002a00000000000008000000000014000f000a0005000000 else 0x109000e001000001b000b1500000013063400)) (n)
 phase:=true
 zeroDelta:=38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 44 5:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m5e1
namespace C3.C.M10m6e1
open C3.CT C3.B C3.G
def data:Data 11 46 6 1 1 where
 len:=fun n=>(if n < 5 then 5 else (if n < 8 then (if n < 6 then 5 else 3) else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x1f22260800000e0a1100000c1b07000012251d0000150f230d1918052820141c04290b211a032a161724022b091306012c101e27002d) (n))%46,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14190233240c1e3412183503231629111c1b0d0e201708252d041f2f1d2a132e093228071a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x20071725001823111f062e2f001b000d0034332a002d160208001c0c0329000000241e0012350000000000000000000000190014000f000a0005000000 else 0x1000000090b0000133204001d00001510000e281a00)) (n)
 phase:=true
 zeroDelta:=39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 46 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m6e1
namespace C3.C.M11m6e0
open C3.CT C3.B C3.G
def data:Data 11 45 6 1 1 where
 len:=fun n=>(if n < 5 then 5 else (if n < 8 then (if n < 6 then 5 else 3) else 3))
 label:=fun n=>⟨(get64 8 (fun b=>0x16240600001f140b000012110f00000817210000230d0e0720190527221d1004280a1b1803291a0c13022a1c0925012b151e26002c) (n))%45,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14190207332018231c2f031709120e1b112434042e0c2a2916281e1f0d2d1308251d321a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0xb0e090d16152e002d001b181700112829001e002a0000000c0203230000003324341200002f200000001c0000070000000000190014000f000a0005000000 else 0x100060000001d1332000000002500041f101a08)) (n)
 phase:=true
 zeroDelta:=38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 45 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M11m6e0
namespace C3.C.M11m6e1
open C3.CT C3.B C3.G
def data:Data 12 49 6 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then 3 else (if n < 10 then 3 else (if n < 11 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0xd140a2600001a1d0c0000112013000007171f0000080e29000016220b0f2419052b23151e042c061027032d182521022e12281c012f1b092a0030) (n))%49,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f141902230811370d1c181f0c2e2816330704341b0e292017392d092f121d243a321e3803252a131a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x172d071b3818000000000c002f000000003300002439281612201f0d342e29000000001c08110000002337000000000200000000190014000f000a0005000000 else 0x1000013000010000025000b00091d06153a2a1e0e041a0003320000)) (n)
 phase:=true
 zeroDelta:=42
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 49 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M11m6e1
namespace C3.C.M11m7e1
open C3.CT C3.B C3.G
def data:Data 12 51 7 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else 3) else (if n < 10 then 3 else (if n < 11 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>0x1f1c241500000b27140000161911000025170d000010210a260920062c0c1329052d082223042e1d1807032f0e1a1e02302a0f280131121b2b0032) (n))%51,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e02091b0733222a38161724203a0c1339030d2e12292f37321c042d25080e281d34232118111f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x28342d092212103900000016002e0c2f251c38033a000d0000000224000000001b202a071700330000000000000000001e00190014000f000a0005000000 else 0x10000000618001a000e1d041500210b081f00002300000032131100372900)) (n)
 phase:=true
 zeroDelta:=43
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 51 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M11m7e1
namespace C3.C.M12m6e0
open C3.CT C3.B C3.G
def data:Data 12 48 6 1 1 where
 len:=fun n=>(if n < 6 then 5 else 3)
 label:=fun n=>⟨(get64 8 (fun b=>0x23280a0000201b1d000019120c0000250d0b000013101c0000060f26161524052a14091e042b110718032c171f0e022d08271a012e212229002f) (n))%48,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14190238081e2a1b390304340d16322333072f110e1d1c18252e13241f0c292d2837170912201a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x4070b171225002e2d330024281c00033234003800020d1f0000232f001b001100000016001e00392a00000000080000000000190014000f000a0005000000 else 0x10000090000000000201a37000013150629180e101d00000c00)) (n)
 phase:=true
 zeroDelta:=41
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 48 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m6e0
namespace C3.C.M12m6e1
open C3.CT C3.B C3.G
def data:Data 13 52 6 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then 3 else (if n < 11 then 3 else (if n < 12 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x1019150a00000828170000112926000020160e000007062c00002a12250000130d27181a22052e23241d042f09142103300f1b1e02310c1c2b01320b1f2d0033 else 0)) (n))%52,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14190228072533381e322317181b112f030c16080d1c3e1d372e3d122024343f0e2d1f09043c13392a291a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x3c2e002d161f003d32002900171c0c00253f001b3e00120d11020708002f230300000033001e0000000000380000000000280000190014000f000a0005000000 else 0x1000006000413092a00000e000000101a0b00001524001d34200000370039000018)) (n)
 phase:=true
 zeroDelta:=45
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 52 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m6e1
namespace C3.C.M12m7e0
open C3.CT C3.B C3.G
def data:Data 12 50 7 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else 3) else 3))
 label:=fun n=>⟨(get64 8 (fun b=>0x17261600001e180e000008210c0000142012000019070b09240d062b1b2310052c13291a042d15270f032e0a281f022f1c221d013011252a0031) (n))%50,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e02170d123803211c082e290c3407091d1625333937132a1828041b1132202d230e222f241f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x101a320c001f33072f00000000392a00230208001c000000290025383400120003001700002e002100000d0000000000001e00190014000f000a0005000000 else 0x1000000000e000022000400000b060018131120152d091b241d371628)) (n)
 phase:=true
 zeroDelta:=42
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 50 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m7e0
namespace C3.C.M12m7e1
open C3.CT C3.B C3.G
def data:Data 13 54 7 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else 3) else (if n < 11 then 3 else (if n < 12 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x2a0818160000211c14000022232c0000151d0f00002b0e2800002613101e2011062f12271705300c0b1904311a0d2403320a2d09023307252901341f1b2e0035 else 0)) (n))%54,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e020d322a3f07281c2508113334392104222e380313163d1b3c2f37241d20232d291218170e0c3e091f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x370b003803233c170033212a07002f002e320000003916003d0000023f1c251100002800000008000000000d00000000001e00190014000f000a0005000000 else 0x1090000000e060000180c003e1000001d29000000001300041500241a221b202d12001f34)) (n)
 phase:=true
 zeroDelta:=46
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 54 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m7e1
namespace C3.C.M12m8e1
open C3.CT C3.B C3.G
def data:Data 13 56 8 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else (if n < 8 then 5 else 3)) else (if n < 11 then 3 else (if n < 12 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x2c2b172600002a091a0000182d2500000c0e160000141f1b0b2e1d073023112906311920150532271e28043312242103340a0f2202350d081c013610132f0037 else 0)) (n))%56,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e230226333f3e392016183c3212220c111c2917250728371d343d2d1b2a031321040d2e092f270e3808241f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x2a00082811003e00002e03000d3f1c2d0016290000003c3937120c07330000200000000200000000000026000000000023001e00190014000f000a0005000000 else 0x10000000e000900040027151f13380b0010000006001d000024003d0021251a002234181b2f1732)) (n)
 phase:=true
 zeroDelta:=47
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 56 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m8e1
namespace C3.C.M13m7e0
open C3.CT C3.B C3.G
def data:Data 13 53 7 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else 3) else 3))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x26172a0000250824000027101b000016132200000e1218000020230f150c21062e290d1d052f0a1e2b043007191103311f1a1c023228092c01330b142d0034 else 0)) (n))%53,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e0207163c1d09343e3937242d20250e171b0c320d12283d2f22032e291133232a1c2104180838131f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x2a2111001d0d3e2e000000390c2429002800000300323416002d1b25123c17200000000200003700000000000007000000001e00190014000f000a0005000000 else 0x1000613040015180000000000000800381c1f0b221a330000230e0000003d10002f09)) (n)
 phase:=true
 zeroDelta:=45
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 53 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m7e0
namespace C3.C.M13m7e1
open C3.CT C3.B C3.G
def data:Data 14 57 7 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 10 then 3 else (if n < 12 then 3 else (if n < 13 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0xc2b130000102c1a0000201e2600001225280000182f160000111f080f1c2706322e1b3005330719230434241529033521142a0236170b2d01370a22310038 else 124705967360)) (n))%57,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e021b291d07383d0c112d20322e1316030e34243344211c37172a0928120d3c2f25392242413e08044323181f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x341d0000334100002a2d0042000032251620002124024400172e111b0c29030000003800003d0000070000000000000000001e00190014000f000a0005000000 else 0x100000418061a00000b0010000022001f09150000000000283c232f0e431c37130012000d08003900003e)) (n)
 phase:=true
 zeroDelta:=49
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 57 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m7e1
namespace C3.C.M13m8e0
open C3.CT C3.B C3.G
def data:Data 13 55 8 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else (if n < 8 then 5 else 3)) else 3))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x291822000028211600001a0c1f000019110d00001c081325152d072f17241206301027140531090f2004321b1d2b03331e232602340e0b2c01350a2a2e0036 else 0)) (n))%55,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e2302250711033e391c0c27210d3c3816320e122a13342f3d2237261b28202e1d17092d3308041829241f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x2e3800342d0800000000120c020d173e002a3c282f211100001639320000001c2500000000000000030700000000000023001e00190014000f000a0005000000 else 0x10004060018100924000b00001d000000001500002213000e00291b203d261a33001f372700)) (n)
 phase:=true
 zeroDelta:=46
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 55 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m8e0
namespace C3.C.M13m8e1
open C3.CT C3.B C3.G
def data:Data 14 59 8 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 10 then (if n < 8 then 5 else 3) else (if n < 12 then 3 else (if n < 13 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x21222e00000f200a0000132c2b00001c181500001f290b10191707331a1127063426122d053528092a04361b1d2f03370d302402380831140139250e32003a else 129218913024)) (n))%59,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e2302080d113c1b3332162918201d040c413d3e382a44122f1322262e25432d07341c212739030e4228371709241f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x2e2d2532003d12000039002f002629003c000000003811002a0020410033001b000000000016000d020000000008000023001e00190014000f000a0005000000 else 0x10900000000100e00001a00150000270b1f0017280713002200340337041c060000241d183e0c00422143000044)) (n)
 phase:=true
 zeroDelta:=50
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 59 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m8e1
namespace C3.C.M13m9e1
open C3.CT C3.B C3.G
def data:Data 14 61 9 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 10 then (if n < 8 then 5 else (if n < 9 then 5 else 3)) else (if n < 12 then 3 else (if n < 13 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x1e1230000025100f00001c2c2d00002a0d0a11132e08341623210735140e270636290b3205371d182f04380926170339241b22023a1f0c1a013b152833003c else 108097712384)) (n))%61,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e2328021b413c162a3233432f1d032012390e260c2542093e18340d074417112704222b3d2c3837212e081c2d1329241f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x253700322b000000000c000000020026070033414303000039160020002a00123c002f0000000000001b00000000280023001e00190014000f000a0005000000 else 0x100001300001a0015000000042900002c221f0b271c2e0918240644000e3810083e3400111d003d42000d00002117002d)) (n)
 phase:=true
 zeroDelta:=51
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 61 9:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m9e1
namespace C3.C.M14m7e1
open C3.CT C3.B C3.G
def data:Data 15 60 7 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 11 then 3 else (if n < 13 then 3 else (if n < 14 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x202c0b000017162900000e151a000027111900001c0c3100001425320f301d06351b242e053612220904370a0d26033821182a0239082b28013a1e1034003b else 0x2f2d33130000071f2300)) (n))%60,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e0247232821491b483d080c37072f11241c41170e3e4204202a1d322d0d3938332546182e03223412293c131609431f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x7483800000012413247332d1c1b003d232f0017240c37003e000042110000490000000021000802280000000000000000001e00190014000f000a0005000000 else 0x1000900000013000000001a0b0622180010003c46002504431d00160e1f2e2a00203900290003003400000d0000001500)) (n)
 phase:=true
 zeroDelta:=52
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 60 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M14m7e1
namespace C3.C.M14m8e0
open C3.CT C3.B C3.G
def data:Data 14 58 8 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 10 then (if n < 8 then 5 else 3) else 3))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x20251c00002b120d000008280a00002c2229000009261811101b0732142716063317241d05342d0b2e04350e1a0f033621301502371e1f2f01380c23310039 else 320416256)) (n))%58,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e23020d0716182f39412d3321293d1c032e0e3e08091b3c251242281d200c22433827261113370417322a34241f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x37000034260008002f3e3d422d00000025121c020d07410021000000030000000000293900330000160000000000000023001e00190014000f000a0005000000 else 0x1000006040000150013000000000017270022321d000c09381a430e00240b00201f2a280010112e3c181b00)) (n)
 phase:=true
 zeroDelta:=49
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 58 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M14m8e0
namespace C3.C.M14m8e1
open C3.CT C3.B C3.G
def data:Data 15 62 8 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 11 then (if n < 9 then (if n < 8 then 5 else 3) else 3) else (if n < 13 then 3 else (if n < 14 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x2b221f00001c0f3000002015320000132e2d00000a240923142a0736260d2c063708283105383410290439330b18033a1a252f023b1d1b17013c0c1235003d else 0x11161e0e000021192700)) (n))%62,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e23021813321b370c2e2d203e25161c41220d29273d43343c470939080e4211074833262f03491738462104122a281d241f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x2d002a004900480300471b0c0d3e11410000000000000025000016292e003200201c370002000000000000000000000023001e00190014000f000a0005000000 else 0x1000000041d00000b1a00000012001f151724000e0009000000282f210000061039273422462600380033003d42134318073c08)) (n)
 phase:=true
 zeroDelta:=53
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 62 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M14m8e1
namespace C3.C.M15m8e0
open C3.CT C3.B C3.G
def data:Data 15 61 8 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 11 then (if n < 9 then (if n < 8 then 5 else 3) else 3) else 3))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x1b0a2b00002a2e13000011331d000027101800000e24322f28310735220f0b06362c0d2d053709211204381c1f2903390c1e20023a141916013b171534003c else 647511791825274089472)) (n))%61,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x50a0f14191e23023328254127381b1d3c3911262f4342294822170c120d32133e47082d040703093716342e212a1c0e203d1846241f1a15100b0601) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x34200000c12380800002d2511410000282f00000d000000293917000048000000021b3c33000000000000000000000023001e00190014000f000a0005000000 else 0x100000000180e00000024001a0910042a000000001c0b1300370000002e32062221463d3e161500341d43470026271f2007)) (n)
 phase:=true
 zeroDelta:=52
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 61 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M15m8e0
namespace C3.C.M15m8e1
open C3.CT C3.B C3.G
def data:Data 16 65 8 1 1 where
 len:=fun n=>(if n < 8 then 5 else (if n < 12 then 3 else (if n < 14 then 3 else (if n < 15 then 3 else 4))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x35081f0000091a2100002d0d2c000025152e00001d0f311c36120739341620063a101911053b262332043c2b272f033d140a33023e300e2a013f1813380040 else 0x29280c1700001b1e0b000022243700)) (n))%65,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x50a0f14191e230241263e220c162809112d343213074e4d12182f42174337203c472a2748381c044b212e0e03251b1d2908334c460d393d241f1a15100b0601 else 0)) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x424700000037111c204b0000001648384e4100003e3c002d2600070000320000280000020000000c000000000000000023001e00190014000f000a0005000000 else (if b < 2 then 0x10000000000000b0000153d101d0e060400000025000800330021274c001f00390018432a4613002e0929001a240d2f1b0022031217004d0034 else 0))) (n)
 phase:=true
 zeroDelta:=56
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 65 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M15m8e1
namespace C3.C.M16m8e1
open C3.CT C3.B C3.G
def data:Data 17 68 8 1 1 where
 len:=fun n=>(if n < 8 then 5 else (if n < 12 then 3 else (if n < 14 then 3 else (if n < 15 then 3 else (if n < 16 then 3 else 4)))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x2210260000212832000011342700000c371a0000382f200d3a12073c1b1d30063d23241f053e0f312b043f14182c03400a083602411729190142152a3b0043 else 0x3913331e00000e352d0000161c0900002e0b2500)) (n))%68,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x14191e230226532a2e0c4c335137172029434b1116030838323c411c1d3e39281b502147222d0712094804135225343d184d272f420e460d241f1a15100b0601 else 330255)) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x473800433700004800000002082011033c002a00415300000000510017330000004c0000002e00260c00000000000023001e00190014000f000a0005000000 else (if b < 2 then 0x10000000e00000b0000001827040013091f102515520000422200004d002d001d1a000600345000463d3907282f32002400294b00161b3e000d00001c210012 else 0))) (n)
 phase:=true
 zeroDelta:=59
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 68 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M16m8e1
namespace C3.C.M17m9e1
open C3.CT C3.B C3.G
def data:Data 18 73 9 1 1 where
 len:=fun n=>(if n < 9 then 5 else (if n < 13 then 3 else (if n < 15 then 3 else (if n < 16 then 3 else (if n < 17 then 3 else 4)))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0xe3324000025263d00002a342c0000141b110b173b0840350a27074116213606423e0f22054310382d04441d1a09034523321e024630152b014712313f0048 else 0x1f2f2e190000130c3700003c291c000039182000003a0d2800)) (n))%73,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x21d374d2a434817502027333d0d03095756163207344c412538393c0e1b2146580c134b2e1255472b22082f52042d181c3e42512c261129241f1a15100b0601 else 363119298951914280)) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x33212b00020d5700431b0020073700480041002500034d0000002a3d000017000050000000000000000000000000280023001e00190014000f000a0005000000 else (if b < 2 then 0x42c182900001f1c00422226061513000000520e00472400001a0b08000039093e550c4c0011003c004b27162d003251101d001234560038002f0000582e4600 else 18446744073709551616))) (n)
 phase:=true
 zeroDelta:=63
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 73 9:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M17m9e1
namespace C3.C.M20m10e1
open C3.CT C3.B C3.G
def data:Data 21 84 10 1 1 where
 len:=fun n=>(if n < 10 then 5 else (if n < 15 then 3 else (if n < 18 then 3 else (if n < 19 then 3 else (if n < 20 then 3 else 4)))))
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x1b3810000025331c00002e323f20390c094a122d2c084b343e15074c192842064d160a40054e46272f044f1f214703500e451e025137144301523d17490053 else 0x3a2b0d290000230f3c000036263b00001a4422000031241d0000300b2a0000411118000013354800)) (n))%84,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x3226045f5a67303d095c42273833524d16342b2a664b6421175b395161551231130c50373e572246031d2508432c473c600e652f4c1c2e29241f1a15100b0601 else 0x50a0f14191e23282d024111180d560720481b)) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x5a00000030202b643d004b000042000000110000485600005f00070000020000001b0d0000000000000000002d00280023001e00190014000f000a0005000000 else (if b < 2 then 0x1531253c0c034c29085500001765000b09006127370400600000345b6624511c0000185750005c002e002a0000120033004d461639263e003238210067004152 else 0x100000000100e0600000000001f1a002c1d000043220000134700002f00))) (n)
 phase:=true
 zeroDelta:=73
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y38 data.lengths 84 10:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M20m10e1
namespace C3.C.fourTri2
open C3.CT C3.B C3.G
def data:Data 3 10 0 1 1 where
 len:=fun n=>(if n < 1 then 3 else (if n < 2 then 3 else 4))
 label:=fun n=>⟨(get64 8 (fun b=>0x508090300000704020000060100) (n))%10,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0xb0c07020d060a050100) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0xa0100060500000b0d0c00070200000000) (n)
 phase:=false
 zeroDelta:=1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 10 0:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.fourTri2
namespace C3.C.fourTri3
open C3.CT C3.B C3.G
def data:Data 4 13 0 1 1 where
 len:=fun n=>(if n < 2 then 3 else (if n < 3 then 3 else 4))
 label:=fun n=>⟨(get64 8 (fun b=>0xb06090500000c0a0300000708020000040100) (n))%13,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0xc120b100607110f020a050100) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0xa05110f010b000006001002071200000c00000000) (n)
 phase:=false
 zeroDelta:=1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 13 0:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.fourTri3
namespace C3.C.tri32
open C3.CT C3.B C3.G
def data:Data 32 96 0 1 34 where
 len:=fun n=>3
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x245a0000003f350800004d2a2600005e2d010000443c1800004f301400005c2c1600003a310900003b361500005f3d030000403e07000034220a00004e4121 else (if b < 2 then 0x5b1f0200005339120000521e0f0000552b2000005d3729000038280d0000572e1b0000275604000050321d00004c330e000059230c00002f5106000058251100 else 0x48451a000054430b00004a1c10000049420500004b191300004746170000))) (n))%96,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x390b1029161b79666a15380751561a2448602e1f6f3369655c32423e4c06006e7e7455925f9b8828821e1423877841917350644b960519370a468c5a0f7d2d3c else 0x112f6b207f3d4d43615b70987a7547572502345289938e9d84839c2a978d010c)) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x475c3e001634004807662a029d5b841b00576b703d39890c932561005200007a00758e00204300980000004d00000000000000000000007f0000112f000000 else (if b < 2 then 0x24567d23647951054b1e55415f069765736901916e381a298d8715329c0b83000000000000000000000000000000000000000000000000000000000000000000 else 0x3c000000000000005a00000000000046000000000000000000000000008c7e000f00960a4c007442882e1f8292372d9b6f6019786a502833101400))) (n)
 phase:=false
 zeroDelta:=90
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 96 0:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 34 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.tri32
namespace C3.C.tri38
open C3.CT C3.B C3.G
def data:Data 38 114 0 1 38 where
 len:=fun n=>3
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x3b62000000544d2000005b491700005d1f050000712e2b000056452800004f462200004e261e00005e4024000055512300004b410200004c18010000504425 else (if b < 2 then 0x365f030000325c0a00006f341b00004a480e00006137150000673c2f00003d6c040000653e080000633a0900007039140000582c270000533310000059382d00 else 0x64311c00006b29160000601913000069301a00006e5a1d00006a21110000520c0b0000662a0f000068420d0000476d1200004335060000573f070000))) (n))%114,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x835b61653e5651426a7f8874477abaab6429414c2897b5234b1a00140f1ea1372e19a5b973aab00632b46950af8ca046966e919c9b78555a82872d5f7d0a053c else 0x2a5275a78d60b6a2ac9366985cbb573d6bb17e162f7934a6434d84251139489d1002201b38070c70336f8e1f240189920b15)) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 2 then (if b < 1 then 0x7f398e00006661163e708900000000004834002a9dbb0c00076bb100ac84a7000075b600982fa25793525c000000000000000000000000000000000000000000 else 0x6401410b1f1938af4b10286f9b00000000000000000000000000000000000000000000000000000000000000000000000000008d3d7a7e7902432025601b4d11) else (if b < 3 then 0xa100b09c000029b500000a2ea597746eab82515a9106ba325500870f374c656a561a5b92501e4669424700152314962d738305aab9a6b43324a00088 else 0x5f00000000003c00000000007d8c00000000000000007800000000))) (n)
 phase:=false
 zeroDelta:=98
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 114 0:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 38 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.tri38
namespace C3.C.five1
open C3.CT C3.B C3.G
def data:Data 1 5 1 1 2 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>12918457345) (n))%5,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>4362272770) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>144959613073096960) (n)
 phase:=false
 zeroDelta:=2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 5 1:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 2 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five1
namespace C3.C.five2
open C3.CT C3.B C3.G
def data:Data 2 10 2 2 2 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0x7050008020406030901) (n))%10,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060903080402050007) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x507000208000000030400090100060000) (n)
 phase:=false
 zeroDelta:=5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 10 2:=Data.stateA data checked rfl
theorem Y39:Y1 2 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 2 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five2
namespace C3.C.five3
open C3.CT C3.B C3.G
def data:Data 3 15 3 2 2 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0xa08000c03060b050d020709040e01) (n))%15,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060b080e030d040907020a05000c) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x5000a0c00070200000d00000003000908040e060001000b000000) (n)
 phase:=false
 zeroDelta:=8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 15 3:=Data.stateA data checked rfl
theorem Y39:Y1 2 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 2 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five3
namespace C3.C.five4
open C3.CT C3.B C3.G
def data:Data 4 20 4 3 3 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0xe0b071004090c0611030a0f0512020d08001301) (n))%20,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060b100813040d12090e03110c070f0a050002) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x5000a000f00070002000c03111200000000000d00080e000910130b040600000000000100) (n)
 phase:=false
 zeroDelta:=8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 20 4:=Data.stateA data checked rfl
theorem Y39:Y1 3 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 3 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five4
namespace C3.C.five5
open C3.CT C3.B C3.G
def data:Data 5 25 5 4 4 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0xd13091405110b0615040a0f0816030c10071702120e001801) (n))%25,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060b1015170413080d031809120e160c0711140f0a050002) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x5000a000f0014020000001607000c12110300000000000000080d170e1800091500130b1006040000000000000100) (n)
 phase:=false
 zeroDelta:=14
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 25 5:=Data.stateA data checked rfl
theorem Y39:Y1 4 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 4 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five5
namespace C3.C.five6
open C3.CT C3.B C3.G
def data:Data 6 30 6 4 4 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0x160f0b180610140a19050d15091a041711081b030c12071c02130e001d01) (n))%30,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060b10151a0e1d121704080d181c0313091b16110c0719140f0a050002) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>0x5000a000f0014001900000002001107160c001c0d031b000000000000001700080012130918001a00151d10040b0e06000000000000000100) (n)
 phase:=false
 zeroDelta:=14
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 30 6:=Data.stateA data checked rfl
theorem Y39:Y1 4 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 4 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five6
namespace C3.C.five7
open C3.CT C3.B C3.G
def data:Data 7 35 7 5 5 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0x131b0d1c070f150c1d06101a0b1e0512170a1f041914092003160e0821021118002201) (n))%35,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060b10151a1f21170e0312091c0d221304181d08201b16110c071e19140f0a050002) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0xf00140219001e0000000000162011000c001b0800070d000000000000000000121c03211d17182200131f041a001509100e0b000600000000000000000100 else 327690)) (n)
 phase:=false
 zeroDelta:=24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 35 7:=Data.stateA data checked rfl
theorem Y39:Y1 5 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 5 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five7
namespace C3.C.five8
open C3.CT C3.B C3.G
def data:Data 8 40 8 6 6 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0x151b0f200810180e21071c160d2206131a0c2305141e0b24041f170a2503111d0926021912002701) (n))%40,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060b10151a1f240e12081d261704210d1c27131803092225201b16110c07231e19140f0a050002) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x71102000000160c2500201b0d031c0000000000000000000000261721221200082718091324001f001a1d150410000b0e060000000000000000000100 else 0x5000a000f00140019001e0023)) (n)
 phase:=false
 zeroDelta:=18
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 40 8:=Data.stateA data checked rfl
theorem Y39:Y1 6 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 6 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five8
namespace C3.C.five9
open C3.CT C3.B C3.G
def data:Data 9 45 9 7 7 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0x1923112409151d102508211a0f260717220e2706131c0d280520180c2904121e0b2a03141b0a2b021f16002c01) (n))%45,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060b10151a1f24292b1c2213040d261708212c121d032709180e2a25201b16110c0728231e19140f0a050002) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x2a0700160025112000031221000000000000000000000000000826172b1c0d27180e2c1d09290024001f001a22151310040b0006000000000000000000000100 else 0x5000a000f00140019001e002300280000000002001b0c)) (n)
 phase:=false
 zeroDelta:=22
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 45 9:=Data.stateA data checked rfl
theorem Y39:Y1 7 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 7 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five9
namespace C3.C.five10
open C3.CT C3.B C3.G
def data:Data 10 50 10 8 6 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0x1a2413280a181e1229091b27112a081d25102b0714210f2c0619220e2d0520160d2e0415260c2f031c230b30021f17003101) (n))%50,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060b10151a1f24292e260d213008171c13042b22092731182c03120e1d2f2a25201b16110c072d28231e19140f0a050002) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x2a00121103000000000000000000000000002b0821173000261c1d2c310d0e27182e22290024091f131a04150010000b000600000000000000000000000100 else 0x5000a000f00140019001e00230028002d0000000c000702252016001b2f000000)) (n)
 phase:=false
 zeroDelta:=23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 50 10:=Data.stateA data checked rfl
theorem Y39:Y1 8 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 6 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five10
namespace C3.C.five11
open C3.CT C3.B C3.G
def data:Data 11 55 11 8 8 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>0x1b23152c0b1d28142d0a1f2b132e091a27122f081821113007202a10310625190f320522170e3304291c0d3403261e0c35021624003601) (n))%55,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>0x1060b10151a1f24292e332b1c0e30260918033513211d2c08310d362717221204342f2a25201b16110c07322d28231e19140f0a050002) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x800000000000000000000000000000035211c302b2603003622273100042c33002e1d290024131f181a001509100e0b00060000000000000000000000000100 else 0x5000a000f00140019001e00230028022d00320000000000001b002a0000252f000700200c340d17121611)) (n)
 phase:=false
 zeroDelta:=36
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 55 11:=Data.stateA data checked rfl
theorem Y39:Y1 8 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 8 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five11
namespace C3.C.five13
open C3.CT C3.B C3.G
def data:Data 13 65 13 10 10 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x3017340d263119350c1e2818360b2f2214370a1f2c1638091a2a1539081c2d113a072533133b063223123c052b200e3d042e24103e031d290f3f02271b004001 else 33)) (n))%65,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x60b10151a1f24292e33383d1c183a3f310e212b13260835043b1d0d173040122c360922032739343e2a252f1b16200c07113c37322d28231e19140f0a050002 else 1)) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x353a082b1c3f2621273640222c0000003b09383d331d0000292e243104131a1f150e00180b10060000000000000000000000000000000100 else (if b < 2 then 0x5000a000f00140019001e00230028002d00320037003c0000000000001b0000002002073e39002a250c00111634172f3003120d0000000000000000000000 else 0))) (n)
 phase:=false
 zeroDelta:=27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 65 13:=Data.stateA data checked rfl
theorem Y39:Y1 10 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 10 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five13
namespace C3.C.five15
open C3.CT C3.B C3.G
def data:Data 15 75 15 11 11 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x351b3e0d25371a3f0c223019400b203418410a1e2f1742093a2c1643082b3b15440736241445063327134605212d1247041f321148032e231049022938004a01 else 0x392a1d3c0f26311c3d0e28)) (n))%75,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x383d424721274a033a1d3f30180d44352b0912262249044017453b1c083613310e2c48433e39342f2a25201b16110c0746413c37322d28231e19140f0a050002 else 0x1060b10151a1f24292e33)) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x123f3503212b3a0d302c3136453b00400e1300470042003d22380033042e4a290924181f1d1a27150010000b0006000000000000000000000000000000000100 else (if b < 2 then 0x37003c0041004600000000000020000000000c000000392f113e002a34254316071c001b492648170800000000000000000000000000000000000000000044 else 0x5000a000f00140019001e00230028022d0032))) (n)
 phase:=false
 zeroDelta:=56
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 75 15:=Data.stateA data checked rfl
theorem Y39:Y1 11 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 11 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five15
namespace C3.C.five19
open C3.CT C3.B C3.G
def data:Data 19 95 19 14 14 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x441f520d2a3a1e530c4b361d540b30481c550a3f2f1b560940311a570841331958072842185906374a175a054635165b04263b155c033e2c145d024532005e01 else 0x3443254c132b47244d122739234e113849224f102e3c21500f293d20510e2d)) (n))%95,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x2c0944490d3a534f1835125e210326312b4a4008593b451d540e5c57524d48433e39342f2a25201b16110c075a55504b46413c37322d28231e19140f0a050002 else 0x1060b10151a1f24292e33383d42474c51565b36174e305813043f5d1c2227)) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 1 then 0x405e1d0e0000315b4f560051004c00470042183d00382c33272e22290924001f361a13150410000b000600000000000000000000000000000000000000000100 else (if b < 2 then 0x115c4339482034072552352a0308122b2621000000000000000000000000000000000000000000000000000000495d3a4e5317440d543f30591c4558003b4a else 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a0000000000160200000000002f001b00004d0c3e00570000))) (n)
 phase:=false
 zeroDelta:=50
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 95 19:=Data.stateA data checked rfl
theorem Y39:Y1 14 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 14 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five19
namespace C3.C.five26
open C3.CT C3.B C3.G
def data:Data 26 130 26 17 18 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x5f26750d364e25760c533b24770b3c4f23780a49672279093550217a08375b207b0742571f7c0638541e7d0562471d7e045d4a1c7f03485e1b80025544008101 else (if b < 2 then 0x33681a3e58326919435c316a183961306b174c632f6c1646652e6d15603f2d6e1434512c6f1356412b70123a5a2a7111664d297210594528730f3d6427740e4b else 16466))) (n))%130,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x627c453135547218223b275e7f7a75706b66615c57524d48433e39342f2a25201b16110c077d78736e69645f5a55504b46413c37322d28231e19140f0a050002 else (if b < 2 then 0xb10151a1f24292e33383d42474c51565b60656a6f74797e2b4f67446c1371633f080e7621534a7b1c59041736805d26303a4e6d400d2c0912684903771d5881 else 262))) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 2 then (if b < 1 then 0x5b59560951364c4a476342003d00380033042e4f2900240e1f001a13150010000b00060000000000000000000000000000000000000000000000000000000100 else 0x80303f1c086c3a767b26175d2b67535e7200217c814471543b770027004522683118007e6d790074006f1d6a40652c6000) else (if b < 3 then 0x430020003e1b6616006b00007052250c002f75113900007a5c4d000062007f00480012004e35345758490d610300000000000000000000000000000000000000 else (if b < 4 then 0xa000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d00000000000000002a02070000000000 else 5)))) (n)
 phase:=false
 zeroDelta:=68
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 130 26:=Data.stateA data checked rfl
theorem Y39:Y1 17 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 18 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five26
namespace C3.C.five29
open C3.CT C3.B C3.G
def data:Data 29 145 29 19 19 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x5929840d6e5428850c4f7027860b5a4126870a653b258809684c248908436b238a076a4d228b063e5b218c056c55208d0457441f8e0342621e8f025f40009001 else (if b < 2 then 0x36771a45583578194b63347918485c337a173c60327b166753317c155271307d144a612f7e133d642e7f1246732d80113a5d2c811047692b820f50662a830e3f else 0x516d39741d566f38751c495e37761b724e))) (n))%145,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x4018596d2b4f8e89847f7a75706b66615c57524d48433e39342f2a25201b16110c078c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 else (if b < 2 then 0x565b60656a6f74797e83888d538162358a3b8f13211d492768442c5876085d6c04854e7117313f7b0e8b123a6763904536801c26775e86724a547c0d22093003 else 0x1060b10151a1f24292e33383d42474c51))) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 2 then (if b < 1 then 0x68510e4c00478142003d2c380433272e3b291d24001f131a00150010000b00060000000000000000000000000000000000000000000000000000000000000100 else 0x7b7185445d768a3f008f1700620835494e6c006d5821004f597c538600007240779054005e4a188b8d22886383097e45793674006f006a00650060005b3156) else (if b < 3 then 0x6b00391b2b702584000c807a66000003001c262f3a307f122a00670d000000000000000000000000000000000000000000000000000000000000000000000000 else (if b < 4 then 0x55005a005f00640069006e00730078007d00820087008c000000000000000000000000003420005200070000610200480043001600008957118e005c4d3e75 else 0x5000a000f00140019001e00230028002d00320037003c00410046004b0050)))) (n)
 phase:=false
 zeroDelta:=64
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 145 29:=Data.stateA data checked rfl
theorem Y39:Y1 19 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 19 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five29
namespace C3.C.five30
open C3.CT C3.B C3.G
def data:Data 30 150 30 20 20 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x502a890d5e47298a0c5f4a288b0b4860278c0a4d76268d094061258e08674b248f0768522390065d452291053f5c219204694e20930366491f94027359009501 else (if b < 2 then 0x377c1a465a367d19446a357e183e77347f174c653380163d62328115436e31821453713083133c5b2f84126d422e851156722d8610516c2c870f41632b880e75 else 0x4f643b781e54743a791d586f397a1c556b387b1b7057))) (n))%150,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x13726859938e89847f7a75706b66615c57524d48433e39342f2a25201b16110c07918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 else (if b < 2 then 0x6f74797e83888d92712b408f044e5d818a62544985760e1d22096c9444672630363b1812587b038b804f86905e1c4a3f950d2c6d213508313a7c177763534527 else 0x1060b10151a1f24292e33383d42474c51565b60656a))) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 2 then (if b < 1 then 0x51184c00475442003d22381d33092e0e294024001f001a00150010040b0006000000000000000000000000000000000000000000000000000000000000000100 else 0x8a306c00494e125d588f26440000677672682b5962777c00630095004500006d90277186138b92318d5e884a832c7e4f790074006f006a006500603b5b365681) else (if b < 3 then 0x9300203e3f7a1634007f003908210d0380173a1c35520000000000000000000000000000000000000000000000000000000000000000000000000000007b9485 else (if b < 4 then 0x6e00730078007d00820087008c00910200000000000000002a000000000000000000004d0070005c4800006125118e2f4300897500846b00661b0c00575307 else 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069)))) (n)
 phase:=false
 zeroDelta:=89
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 150 30:=Data.stateA data checked rfl
theorem Y39:Y1 20 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 20 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five30
namespace C3.C.five33
open C3.CT C3.B C3.G
def data:Data 33 165 33 22 22 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x432d980d54812c990c5d732b9a0b6e512a9b0a4564299c097055289d08694d279e074763269f066b5325a005587d24a1047f6123a203628222a3025f7600a401 else (if b < 2 then 0x3a8b1a755b398c195079388d186d56378e174266368f16447b3590158060349114496c3392134b6832931257713194115a723095104e832f960f5e7c2e970e77 else 0x52784184217a594085205c7e3f861f46673e871e486f3d881d4a743c891c4f6a3b8a1b4c65))) (n))%165,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x98938e89847f7a75706b66615c57524d48433e39342f2a25201b16110c07a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 else (if b < 2 then 0xe991244679f76a340037c8a354e53278f31725d18852258946c802b1c090d620445369a7b4f9e135471263b17a43077864a2181598b5e901d952c683f6da29d else 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979ca149083a63))) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 3 then (if b < 1 then 0x18472742403d63380033002e00290024001f001a00150e10000b0006000000000000000000000000000000000000000000000000000000000000000000000100 else (if b < 2 then 0xa38f95768a906d3a8b6800a4810086495e67775900002c9a004a001d00a1009c54973b924f8d00880083457e36791374726f006a9f657c60045b09562251314c else 0x7b9d17713e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000035034e8053851c58442b0894995d6c12)) else (if b < 4 then 0x11000000394800000000004300000000003400660000004d7552980c1b002a005c89a257003f008e006b841625617f0093002f200000007a9e62700d302126 else (if b < 5 then 0x19001e00230028002d00320037003c00410046004b00500055005a005f00640069006e02730078007d00820087008c00910096009b00a00000070000000000 else 1407417834209300)))) (n)
 phase:=false
 zeroDelta:=118
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 165 33:=Data.stateA data checked rfl
theorem Y39:Y1 22 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 22 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five33
namespace C3.C.five36
open C3.CT C3.B C3.G
def data:Data 36 180 36 25 24 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x4a30a70d668d2fa80c7b5e2ea90b5a832daa0a5d802cab094f742bac08896b2aad07846329ae06855128af058e5627b0047d5326b1036e4825b202496f00b301 else (if b < 2 then 0x3d9a1a4e783c9b19578b3b9c1881653a9d17688c399e165973389f156a8637a014617e36a1135c7c35a2124b7734a3114d7533a410557032a50f8a6231a60e71 else 0x8269479024527f46912388644592225f8f4493216079439420876742951f4c6d41961e507240971d58763f981c546c3e991b5b7a))) (n))%180,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x89847f7a75706b66615c57524d48433e39342f2a25201b16110c07afaaa5a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 else (if b < 2 then 0xad5d0e5836809e7b538a4e26678f4049030994852163b26d993b71a81c445e9fa4352c598131688b77124a860dae1790277c4f95543f0408b1aca7a29d98938e else 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979ca1a6abb0a3133a6c764522a99a62181d30b3722b))) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 3 then (if b < 1 then 0x42003d00380e33452e1d291824221f001a00150010130b0006000000000000000000000000000000000000000000000000000000000000000000000000000100 else (if b < 2 then 0x7c0000008654008b4fa4779f81000068004a2704b059ab00a65ea1319c6d972c92638d00883b83007eb3790074006f406aa9659a60725b09560051364c004700 else 0x859e6749625d8a8058948f2b6c26033a4e307b0053ad95aea300009076)) else (if b < 4 then 0xa200255c57000000524d200000487f7a661bac12899d0017008e433411840c93700d16443f0898a807b11c99a7213571003eb200000000000000000000000000 else (if b < 5 then 0x640069006e00730078007d00820087008c00910096009b00a000a502aa00af0000000000000000000000000039000000000000002f002a6b00007561000000 else 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f)))) (n)
 phase:=false
 zeroDelta:=111
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 180 36:=Data.stateA data checked rfl
theorem Y39:Y1 25 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 24 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five36
namespace C3.C.five38
open C3.CT C3.B C3.G
def data:Data 38 190 38 25 25 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 1 then 0x7832b10d826931b20c718b30b30b724f2fb40a53732eb50966922db608775d2cb707567f2bb806874c2ab905709429ba048f6a28bb034e8427bc02856400bd01 else (if b < 2 then 0x3fa41a5a753ea5196c973da6186d863ca7174d7a3ba8165e7d3aa9158e5839aa14659638ab13906237ac125f8936ad118c6835ae10816334af0f597e33b00e50 else 0x6b884b982657934a9925547b499a24607c489b235174479c22678d469d218a6f459e205280449f1f5c9143a01e956e42a11d557641a21c5b7940a31b6183))) (n))%190,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 1 then 0x7f7a75706b66615c57524d48433e39342f2a25201b16110c07b9b4afaaa5a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 else (if b < 2 then 0x1c4467adb26c853f228a7ba82b3136139e8f7277bd0d3a4ea4275e03495881ae54682195867c4562b81d8bb32c9aa94030096d17bbb6b1aca7a29d98938e8984 else 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979ca1a6abb0b5ba765d9012b72694590e63a34f359f53bc18710408803b4a99))) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 3 then (if b < 1 then 0x3d00381833042e00290024001f0e1a00150010000b00060000000000000000000000000000000000000000000000000000000000000000000000000000000100 else (if b < 2 then 0x867c004000bda48100682c4509ba54b51db05eab77a672a1009c00970092278d00880083007e367931749f6f136a006522604a5b00563b51904c63474f4259 else 0x71357badbc85672b8a80a81244a3b23f1c5376266c99a9b35db89a0094086d008b0000b7ae95)) else (if b < 4 then 0x6b00bb98170084397a6289ac4db120004858a78e579d00008f000d4e3016032f614900009e213a0000000000000000000000000000000000000000000000 else (if b < 5 then 0x96009b00a000a500aa00af00b400b9000000000000110000000000250200000000005c0700347500000000001b52000000009300004370b600a23e2a7f660c else 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d00820087008c0091)))) (n)
 phase:=false
 zeroDelta:=100
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 190 38:=Data.stateA data checked rfl
theorem Y39:Y1 25 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 25 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five38
namespace C3.C.five42
open C3.CT C3.B C3.G
def data:Data 42 210 42 28 28 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 2 then (if b < 1 then 0x5836c50d9e7135c60c639a34c70b5b8233c80a6fa532c909a27a31ca0875a630cb0788692fcc0655842ecd055a862dce049f642ccf03668f2bd002896500d101 else 0x43b81a77a442b9195d8041ba188b6140bb1794743fbc1656903ebd1567853dbe14976b3cbf13547f3bc01260923ac11172a039c2109d7638c30f6e8e37c40e83) else (if b < 3 then 0xab2796784fac268d6a4ead2559984dae245f934caf23708c4bb022a17c4ab1215e9949b2207b9c48b31f8a6d47b41ea77946b51d5c7e45b61c688744b71b6c91 else 0x629553a82a7da352a929739b51aa28578150))) (n))%210,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 2 then (if b < 1 then 0x6b66615c57524d48433e39342f2a25201b16110c07cdc8c3beb9b4afaaa5a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 else 0x588acca39a268fbc7c49226cc74f3aa92c4594815db71c866309030d36d17154ae9f778b3113b33fc2681859cfcac5c0bbb6b1aca7a29d98938e89847f7a7570) else (if b < 3 then 0x5b60656a6f74797e83888d92979ca1a6abb0b5babfc4c9ce90212b7bcb27a44e0e3b4a99c6359eb25ebdd06dad5380670844b8a87295041d851262174030c176 else 0x1060b10151a1f24292e33383d42474c5156))) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 3 then (if b < 1 then 0x33002e00290024271f0e1a00150010000b0006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100 else (if b < 2 then 0x63ccce13c936c400bf9aba7cb545b04fab09a62ca1b89c00979592228dbd880083727e40790074006f006a6d65a4601d5b5e560051044c904700424a3d00383b else 0xa800628544998a760080cb30c608c158127b4e17c22153d0adb32b35d100679eae009fb28b68590000770000000000c70086a954183181)) else (if b < 5 then (if b < 4 then 0x3a5d3f71bb264993a303b73e706c1cbc94b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x4d340207007a00000000000000001152431600980066ca9d2f7f0000b1c52561ac00005784cfa700754800390d1b890c00006b008ea2c0005c8f) else (if b < 6 then 0x5a005f00640069006e00730078007d00820087008c00910096009b00a000a500aa00af00b400b900be00c300c800cd000000000000002000002a0000000000 else 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055)))) (n)
 phase:=false
 zeroDelta:=101
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 210 42:=Data.stateA data checked rfl
theorem Y39:Y1 28 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 28 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five42
namespace C3.C.five50
open C3.CT C3.B C3.G
def data:Data 50 250 50 33 33 where
 len:=fun n=>5
 label:=fun n=>⟨(get64 8 (fun b=>(if b < 2 then (if b < 1 then 0x9d3eed0dc2903dee0cc7943cef0ba26b3bf00ab7813af1097ab139f2086aad38f307a88037f406669f36f505c48935f60485b634f7039e7333f802a97b00f901 else 0x4be01a69964ae119986e49e21875bc48e3178ebd47e416749746e515b89245e6146fab44e713c68843e81287b942e91168b241ea108dc340eb0f76aa3fec0e79) else (if b < 3 then 0xd327b08f57d42695bb56d525729955d62491ba54d72364ac53d822bf8b52d92177a151da2093b450db1f84c14fdc1e7fbe4edd1dae8c4dde1c6ca64cdf1b7ea0 else 0x78a463c832719c62c9318aaf61ca3070a360cb2f82c05fcc2e659a5ecd2d67b35dce2ca7835ccf2b7da55bd02ab5865ad1296d9b59d2287cc558))) (n))%250,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>get64 8 (fun b=>(if b < 2 then (if b < 1 then 0x433e39342f2a25201b16110c07f5f0ebe6e1dcd7d2cdc8c3beb9b4afaaa5a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 else 0x9081d1c2032740f99f45726808b3f4ea5e76c78630227c4fdb18e0a9f7f2ede8e3ded9d4cfcac5c0bbb6b1aca7a29d98938e89847f7a75706b66615c57524d48) else (if b < 3 then 0xa48f6c71b7ad53632c0dcc99da4e26bdee8b21a85d44041dd685d0f8e9319e8017093ff3c6dfb277677bb8359a62ae3abc6d4a8aa3ef125854cb0e95d5e52b1c else 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979ca1a6abb0b5babfc4c9ced3d8dde2e7ecf1f63659c113493b94e4))) (n)
 inverseDelta:=fun n=>get64 8 (fun b=>(if b < 4 then (if b < 2 then (if b < 1 then 0x1f361a00151310000b00060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100 else 0xbfd6ba4ab577b00eab00a600a1009cbd97cc92008d00888b83007e00793174006f096aa46500601d5b63560051044c004700422c3d00380033592e3b29002400) else (if b < 3 then 0xdb5d94e48ff4eaa92100c7f971a8c14e00da00b3007c8600d1e5c2009f4f00ef005e0072680018902281f695f145ec00e740e2aeddb8d827d39ace54c96dc400 else 0x9980673feeb7b2d0ad9ef3f87bc66c000d53e944df4926e01785)) else (if b < 6 then (if b < 5 then 0x57b1e8c5f707895800de12f2a2bb302b00a3353a002fcb0300ca0876001cd46275d5008abc000000000000000000000000000000000000000000000000000000 else 0x480c00000000000002000025526b207000934d8e0000c000430016005cacb6980000e3003e0000000084a73400d97f113900669d00ed617a00cf1b002a00) else (if b < 7 then 0x820087008c00910096009b00a000a500aa00af00b400b900be00c300c800cd00d200d700dc00e100e600eb00f000f500000000000000000000000000000000 else 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d)))) (n)
 phase:=false
 zeroDelta:=123
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide
def state:Y37 data.lengths 250 50:=Data.stateA data checked rfl
theorem Y39:Y1 33 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 33 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five50
namespace C3.BothGap.CS
def size (k:ℕ) (a:Fin 20):ℕ:=
 if a.val<5 then 4*k+7 else if a.val<10 then 4*k+8 else if a.val<15 then 4*k+8 else 1
def entry (k:ℕ) (a:Fin 20) (i:ℕ):ℤ:=
 match a.val with
 | 0=> (0:ℤ)*k+(3:ℤ)*i+(4:ℤ)
 | 1=> (60:ℤ)*k+(-3:ℤ)*i+(116:ℤ)
 | 2=> (16:ℤ)*k+(1:ℤ)*i+(33:ℤ)
 | 3=> (36:ℤ)*k+(-1:ℤ)*i+(71:ℤ)
 | 4=> (44:ℤ)*k+(1:ℤ)*i+(88:ℤ)
 | 5=> (0:ℤ)*k+(3:ℤ)*i+(2:ℤ)
 | 6=> (60:ℤ)*k+(-3:ℤ)*i+(118:ℤ)
 | 7=> (12:ℤ)*k+(1:ℤ)*i+(25:ℤ)
 | 8=> (40:ℤ)*k+(-1:ℤ)*i+(79:ℤ)
 | 9=> (24:ℤ)*k+(1:ℤ)*i+(48:ℤ)
 | 10=> (0:ℤ)*k+(3:ℤ)*i+(3:ℤ)
 | 11=> (60:ℤ)*k+(-3:ℤ)*i+(117:ℤ)
 | 12=> (24:ℤ)*k+(-1:ℤ)*i+(47:ℤ)
 | 13=> (40:ℤ)*k+(1:ℤ)*i+(80:ℤ)
 | 14=> (32:ℤ)*k+(-1:ℤ)*i+(64:ℤ)
 | 15=> (0:ℤ)*k+(0:ℤ)*i+(1:ℤ)
 | 16=> (60:ℤ)*k+(0:ℤ)*i+(119:ℤ)
 | 17=> (0:ℤ)*k+(0:ℤ)*i+(0:ℤ)
 | 18=> (48:ℤ)*k+(0:ℤ)*i+(95:ℤ)
 | _=> (28:ℤ)*k+(0:ℤ)*i+(56:ℤ)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem z209 (k:ℕ) (hk:0≤ k) (a b:Fin 20) (i j:ℕ)
 (hi:i< size k a) (hj:j< size k b) (he:entry k a i=entry k b j):a=b∧i=j:=by
  fin_cases a <;> fin_cases b <;> norm_num [entry,size] at*<;>
   first | exact ⟨rfl,by omega⟩ | omega
def arc (k:ℕ) (a:Fin 20) (i:ℕ):ℤ:=
 match a.val with
 | 0=> (60:ℤ)*k+(-6:ℤ)*i+(112:ℤ)
 | 1=> (-44:ℤ)*k+(4:ℤ)*i+(-83:ℤ)
 | 2=> (20:ℤ)*k+(-2:ℤ)*i+(38:ℤ)
 | 3=> (8:ℤ)*k+(2:ℤ)*i+(17:ℤ)
 | 4=> (-44:ℤ)*k+(2:ℤ)*i+(-84:ℤ)
 | 5=> (60:ℤ)*k+(-6:ℤ)*i+(116:ℤ)
 | 6=> (-48:ℤ)*k+(4:ℤ)*i+(-93:ℤ)
 | 7=> (28:ℤ)*k+(-2:ℤ)*i+(54:ℤ)
 | 8=> (-16:ℤ)*k+(2:ℤ)*i+(-31:ℤ)
 | 9=> (-24:ℤ)*k+(2:ℤ)*i+(-46:ℤ)
 | 10=> (60:ℤ)*k+(-6:ℤ)*i+(114:ℤ)
 | 11=> (-36:ℤ)*k+(2:ℤ)*i+(-70:ℤ)
 | 12=> (16:ℤ)*k+(2:ℤ)*i+(33:ℤ)
 | 13=> (-8:ℤ)*k+(-2:ℤ)*i+(-16:ℤ)
 | 14=> (-32:ℤ)*k+(4:ℤ)*i+(-61:ℤ)
 | 15=> (60:ℤ)*k+(0:ℤ)*i+(118:ℤ)
 | 16=> (-60:ℤ)*k+(0:ℤ)*i+(-119:ℤ)
 | 17=> (48:ℤ)*k+(0:ℤ)*i+(95:ℤ)
 | 18=> (-20:ℤ)*k+(0:ℤ)*i+(-39:ℤ)
 | _=> (-28:ℤ)*k+(0:ℤ)*i+(-55:ℤ)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem z210 (k:ℕ) (hk:0≤ k) (a b:Fin 20) (i j:ℕ)
 (hi:i< size k a) (hj:j< size k b) (he:arc k a i=arc k b j):a=b∧i=j:=by
  fin_cases a <;> fin_cases b <;> norm_num [arc,size] at*<;>
   first | exact ⟨rfl,by omega⟩ | omega
theorem z211 (k:ℕ) (hk:0≤ k) (a:Fin 20) (i:ℕ)
  (hi:i < size k a):0≤ entry k a i∧entry k a i < 60*k+120:=by
 fin_cases a <;> norm_num [size,entry] at hi ⊢ <;> omega
def count (k:ℕ) (a:Fin 4):ℕ:=
 if a.val=0 then 4*k+7 else if a.val=1 then 4*k+8 else if a.val=2 then 4*k+8 else 1
abbrev Row (k:ℕ):=Σ a:Fin 4,Fin (count k a)
abbrev Vertex (k:ℕ):=Row k × Fin 5
def code (a:Fin 4) (z:Fin 5):Fin 20:=⟨5*a.val+z.val,by omega⟩
theorem size_code (k:ℕ) (a:Fin 4) (z:Fin 5):
  size k (code a z)=count k a:=by
 fin_cases a <;> fin_cases z <;> norm_num [size,count,code]
def label {k:ℕ} (v:Vertex k):ℤ:=entry k (code v.1.1 v.2) v.1.2.val
def next {k:ℕ} (v:Vertex k):Vertex k:=(v.1,v.2+1)
theorem z212 {k:ℕ} (u v:Vertex k)
  (hc:code u.1.1 u.2=code v.1.1 v.2) (hi:u.1.2.val=v.1.2.val):u=v:=by
 rcases u with ⟨⟨a,i⟩,z⟩
 rcases v with ⟨⟨b,j⟩,w⟩
 have hcv:=congrArg Fin.val hc
 change 5*a.val+z.val=5*b.val+w.val at hcv
 have hz:=z.isLt
 have hw:=w.isLt
 have hab:a=b:=Fin.ext (by omega)
 subst b
 have hzw:z=w:=Fin.ext (by omega)
 subst w
 have hij:i=j:=Fin.ext hi
 subst j
 rfl
theorem z9 (k:ℕ) (hk:0≤ k):Injective (@label k):=by
 intro u v he
 have hu:u.1.2.val < size k (code u.1.1 u.2):=by
  rw [size_code]; exact u.1.2.isLt
 have hv:v.1.2.val < size k (code v.1.1 v.2):=by
  rw [size_code]; exact v.1.2.isLt
 obtain ⟨hc,hi⟩:=z209 k hk _ _ _ _ hu hv he
 exact z212 u v hc hi
theorem z88 (k:ℕ) (hk:0≤ k) (v:Vertex k):
  0≤ label v∧label v < 60*k+120:=by
 apply z211 k hk
 rw [size_code]
 exact v.1.2.isLt
theorem z87 (k:ℕ) (v:Vertex k):
  label (next v) - label v=arc k (code v.1.1 v.2) v.1.2.val:=by
 change entry k (code v.1.1 (v.2+1)) v.1.2.val - entry k (code v.1.1 v.2) v.1.2.val=_
 rcases v with ⟨⟨a,i⟩,z⟩
 fin_cases a <;> fin_cases z <;>
  norm_num [entry,arc,code,Fin.add_def] <;> ring
theorem z208 (k:ℕ) (hk:0≤ k):
  Injective (fun v:Vertex k=> label (next v)-label v):=by
 intro u v he
 change label (next u)-label u=label (next v)-label v at he
 rw [z87,z87] at he
 have hu:u.1.2.val < size k (code u.1.1 u.2):=by
  rw [size_code]; exact u.1.2.isLt
 have hv:v.1.2.val < size k (code v.1.1 v.2):=by
  rw [size_code]; exact v.1.2.isLt
 obtain ⟨hc,hi⟩:=z210 k hk _ _ _ _ hu hv he
 exact z212 u v hc hi
theorem card_row (k:ℕ):Fintype.card (Row k)=12*k+24:=by
 calc
  Fintype.card (Row k)=∑ a:Fin 4,count k a:=by
   simpa only [Fintype.card_fin] using
    (Fintype.card_sigma (α:=fun a:Fin 4=> Fin (count k a)))
  _=12*k+24:=by simp [Fin.sum_univ_succ,count]; omega
def labelFin (k:ℕ) (hk:0≤ k) (v:Vertex k):Fin (60*k+120):=
 ⟨(label v).toNat,by have h:=z88 k hk v; omega⟩
theorem z213 (k:ℕ) (hk:0≤ k) (v:Vertex k):
  ((labelFin k hk v).val:ℤ)=label v:=by
 exact Int.toNat_of_nonneg (z88 k hk v).1
theorem z214 (k:ℕ) (hk:0≤ k):
  Injective (labelFin k hk):=by
 intro u v h
 apply z9 k hk
 have h':=congrArg (fun a:Fin (60*k+120)=> (a.val:ℤ)) h
 simpa only [z213] using h'
def labeling (k:ℕ) (hk:0≤ k):Vertex k≃ Fin (60*k+120):=
 Equiv.ofBijective (labelFin k hk)
  ((Fintype.bijective_iff_injective_and_card _).2
   ⟨z214 k hk,by
    change Fintype.card (Row k × Fin 5)=Fintype.card (Fin (60*k+120))
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,card_row]
    omega⟩)
theorem z215 (k:ℕ) (hk:0≤ k):
  Injective (fun v:Vertex k=>
   ((labeling k hk (next v)).val:ℤ) - (labeling k hk v).val):=by
 simpa only [labeling,Equiv.ofBijective_apply,z213] using z208 k hk
def owner {k:ℕ} (r:Row k):ℕ:=
 if r.1.val<3 then 3*r.2.val+(if r.1.val=0 then 3 else r.1.val) else 0
theorem z216 (k:ℕ) (r:Row k):owner r < 12*k+24:=by
 rcases r with ⟨a,i⟩
 have hi:=i.isLt
 fin_cases a
 ·change i.val<4*k+7 at hi
  change 3*i.val+3<12*k+24
  omega
 ·change i.val<4*k+8 at hi
  change 3*i.val+1<12*k+24
  omega
 ·change i.val<4*k+8 at hi
  change 3*i.val+2<12*k+24
  omega
 ·change i.val<1 at hi
  change 0<12*k+24
  omega
theorem port_low (k:ℕ) (r:Row k):label (r,0)=(owner r:ℤ)+1:=by
 rcases r with ⟨a,i⟩
 have hi:=i.isLt
 fin_cases a <;> norm_num [label,entry,code,owner,count] at hi ⊢ <;> omega
theorem port_high (k:ℕ) (r:Row k):
  label (r,1)=(60*k+119:ℤ)-(owner r:ℕ):=by
 rcases r with ⟨a,i⟩
 have hi:=i.isLt
 fin_cases a <;> norm_num [label,entry,code,owner,count] at hi ⊢ <;> omega
theorem z217 (k:ℕ) (hk:0≤ k) (v:Vertex k) (hz:v.2 ≠ 0):
  label (next v)-label v < 48*k+96:=by
 rw [z87]
 rcases v with ⟨⟨a,i⟩,z⟩
 have hi:=i.isLt
 fin_cases a <;> fin_cases z
 all_goals try { exact False.elim (hz rfl) }
 all_goals norm_num [arc,code,count] at hi ⊢ <;> omega
def ownerFin (k:ℕ) (r:Row k):Fin (12*k+24):=⟨owner r,z216 k r⟩
theorem z218 (k:ℕ):Injective (ownerFin k):=by
 rintro ⟨a,i⟩ ⟨b,j⟩ h
 have he:=congrArg Fin.val h
 clear h
 have hi:=i.isLt
 have hj:=j.isLt
 fin_cases a
 ·fin_cases b
  ·change (3*i.val+3:ℕ)=3*j.val+3 at he
   change i.val<4*k+7 at hi
   change j.val<4*k+7 at hj
   have hij:i=j:=Fin.ext (by omega)
   subst j
   rfl
  ·change (3*i.val+3:ℕ)=3*j.val+1 at he
   change i.val<4*k+7 at hi
   change j.val<4*k+8 at hj
   exfalso
   omega
  ·change (3*i.val+3:ℕ)=3*j.val+2 at he
   change i.val<4*k+7 at hi
   change j.val<4*k+8 at hj
   exfalso
   omega
  ·change (3*i.val+3:ℕ)=0 at he
   change i.val<4*k+7 at hi
   change j.val<1 at hj
   exfalso
   omega
 ·fin_cases b
  ·change (3*i.val+1:ℕ)=3*j.val+3 at he
   change i.val<4*k+8 at hi
   change j.val<4*k+7 at hj
   exfalso
   omega
  ·change (3*i.val+1:ℕ)=3*j.val+1 at he
   change i.val<4*k+8 at hi
   change j.val<4*k+8 at hj
   have hij:i=j:=Fin.ext (by omega)
   subst j
   rfl
  ·change (3*i.val+1:ℕ)=3*j.val+2 at he
   change i.val<4*k+8 at hi
   change j.val<4*k+8 at hj
   exfalso
   omega
  ·change (3*i.val+1:ℕ)=0 at he
   change i.val<4*k+8 at hi
   change j.val<1 at hj
   exfalso
   omega
 ·fin_cases b
  ·change (3*i.val+2:ℕ)=3*j.val+3 at he
   change i.val<4*k+8 at hi
   change j.val<4*k+7 at hj
   exfalso
   omega
  ·change (3*i.val+2:ℕ)=3*j.val+1 at he
   change i.val<4*k+8 at hi
   change j.val<4*k+8 at hj
   exfalso
   omega
  ·change (3*i.val+2:ℕ)=3*j.val+2 at he
   change i.val<4*k+8 at hi
   change j.val<4*k+8 at hj
   have hij:i=j:=Fin.ext (by omega)
   subst j
   rfl
  ·change (3*i.val+2:ℕ)=0 at he
   change i.val<4*k+8 at hi
   change j.val<1 at hj
   exfalso
   omega
 ·fin_cases b
  ·change (0:ℕ)=3*j.val+3 at he
   change i.val<1 at hi
   change j.val<4*k+7 at hj
   exfalso
   omega
  ·change (0:ℕ)=3*j.val+1 at he
   change i.val<1 at hi
   change j.val<4*k+8 at hj
   exfalso
   omega
  ·change (0:ℕ)=3*j.val+2 at he
   change i.val<1 at hi
   change j.val<4*k+8 at hj
   exfalso
   omega
  ·change (0:ℕ)=0 at he
   change i.val<1 at hi
   change j.val<1 at hj
   have hij:i=j:=Fin.ext (by omega)
   subst j
   rfl
def ownerEquiv (k:ℕ):Row k≃ Fin (12*k+24):=
 Equiv.ofBijective (ownerFin k)
  ((Fintype.bijective_iff_injective_and_card _).2
   ⟨z218 k,by rw [card_row,Fintype.card_fin]⟩)
def Y26 (k:ℕ):Fin (12*k+24) × Fin 5≃ Vertex k:=
 Equiv.prodCongr (ownerEquiv k).symm (Equiv.refl _)
def Y14 {k:ℕ} (v:Fin (12*k+24) × Fin 5):=(v.1,v.2+1)
theorem z219 (k:ℕ) (v:Fin (12*k+24) × Fin 5):
 Y26 k (Y14 v)=next (Y26 k v):=rfl
def Y9 (k:ℕ) (hk:0≤ k):
 Fin (12*k+24) × Fin 5≃ Fin (60*k+120):=(Y26 k).trans (labeling k hk)
theorem z220 (k:ℕ) (hk:0≤ k):
  Injective (fun v:Fin (12*k+24) × Fin 5=>
   ((Y9 k hk (Y14 v)).val:ℤ) - (Y9 k hk v).val):=by
 intro u v h
 apply (Y26 k).injective
 apply z215 k hk
 change ((labeling k hk (Y26 k (Y14 u))).val:ℤ) -
  (labeling k hk (Y26 k u)).val=
  ((labeling k hk (Y26 k (Y14 v))).val:ℤ) -
  (labeling k hk (Y26 k v)).val at h
 rw [z219,z219] at h
 exact h
theorem z221 (k:ℕ) (hk:0≤ k) (i:Fin (12*k+24)):
  ((Y9 k hk (i,0)).val:ℤ)=(i.val:ℤ)+1:=by
 change ((labelFin k hk ((ownerEquiv k).symm i,0)).val:ℤ)=_
 rw [z213,port_low]
 have h:=congrArg Fin.val ((ownerEquiv k).apply_symm_apply i)
 change owner ((ownerEquiv k).symm i)=i.val at h
 omega
theorem z222 (k:ℕ) (hk:0≤ k) (i:Fin (12*k+24)):
  ((Y9 k hk (i,1)).val:ℤ)=60*k+119-(i.val:ℤ):=by
 change ((labelFin k hk ((ownerEquiv k).symm i,1)).val:ℤ)=_
 rw [z213,port_high]
 have h:=congrArg Fin.val ((ownerEquiv k).apply_symm_apply i)
 change owner ((ownerEquiv k).symm i)=i.val at h
 omega
theorem z223 (k:ℕ) (hk:0≤ k)
  (v:Fin (12*k+24) × Fin 5) (hz:v.2 ≠ 0):
  ((Y9 k hk (Y14 v)).val:ℤ) -
   (Y9 k hk v).val < 48*k+96:=by
 change ((labelFin k hk (Y26 k (Y14 v))).val:ℤ) -
   (labelFin k hk (Y26 k v)).val < _
 rw [z219,z213,z213]
 exact z217 k hk (Y26 k v) hz
theorem z224 (k:ℕ) (hk:0≤ k):
  ∃ f:Fin (12*k+24) × Fin 5≃ Fin (60*k+120),
   Injective (fun v=> ((f (Y14 v)).val:ℤ)-(f v).val)∧
   (∀ i,((f (i,0)).val:ℤ)=(i.val:ℤ)+1∧
    ((f (i,1)).val:ℤ)=60*k+119-(i.val:ℤ))∧
   ∀ v,v.2 ≠ 0→((f (Y14 v)).val:ℤ)-(f v).val < 48*k+96:=by
 refine ⟨Y9 k hk,z220 k hk,?_,z223 k hk⟩
 intro i
 exact ⟨z221 k hk i,z222 k hk i⟩
end C3.BothGap.CS
namespace C3.BothGap.CS
theorem z225 (k i:ℕ) (hk:0≤ k) (a:Fin 20) (hi:i< size k a):
  arc k a i≤-((8*k+16:ℕ):ℤ)∨((8*k+16:ℕ):ℤ)≤ arc k a i:=by
 fin_cases a <;> norm_num [arc,size] at*<;> omega
end C3.BothGap.CS
namespace C3.BothGap.CS
theorem z226 (k:ℕ) (hk:0≤ k) (v:Fin (12*k+24)×Fin 5):
  ((Y9 k hk (Y14 v)).val:ℤ)-(Y9 k hk v).val
    ≤-((8*k+16:ℕ):ℤ)∨
  ((8*k+16:ℕ):ℤ)≤((Y9 k hk (Y14 v)).val:ℤ)-(Y9 k hk v).val:=by
 have hc:((Y9 k hk (Y14 v)).val:ℤ)-(Y9 k hk v).val=
   label (next (Y26 k v))-label (Y26 k v):=by
  change ((labelFin k hk (Y26 k (Y14 v))).val:ℤ)-
   (labelFin k hk (Y26 k v)).val=_
  rw [z219,z213,z213]
 have hb:(Y26 k v).1.2.val< size k (code (Y26 k v).1.1 (Y26 k v).2):=by
  rw [size_code]
  exact (Y26 k v).1.2.isLt
 have hg:=z225 k (Y26 k v).1.2.val hk
  (code (Y26 k v).1.1 (Y26 k v).2) hb
 simpa only [hc,z87] using hg
end C3.BothGap.CS
namespace C3.G.BothSources
open C3.B
theorem dual_cr0 (k:ℕ) (hk:0≤ k):
  Y32 (8*k+16) (8*k+16) (fun _:Fin (12*k+24)=>5)
   (5*(12*k+24)) (12*k+24):=by
 have hn:60*k+120=5*(12*k+24):=by omega
 let src:Fin (12*k+24)×Fin 5≃ Fin (5*(12*k+24)):=
  (C3.BothGap.CS.Y9 k hk).trans (finCongr hn)
 let e:Vert (fun _:Fin (12*k+24)=>5)≃ Fin (12*k+24)×Fin 5:=
  Equiv.sigmaEquivProd (Fin (12*k+24)) (Fin 5)
 have he:∀v,e (step v)=C3.BothGap.CS.Y14 (e v):=by
  intro v
  apply Prod.ext
  ·rfl
  ·change rot v.2=v.2+1
   rw [z29,finRotate_apply]
 have hd:∀v,diff (e.trans src) v=
   ((src (C3.BothGap.CS.Y14 (e v))).val:ℤ)-(src (e v)).val:=by
  intro v
  change ((src (e (step v))).val:ℤ)-(src (e v)).val=_
  rw [he]
 let st:Y37 (fun _:Fin (12*k+24)=>5) (5*(12*k+24)) (12*k+24):={
  hL:=by intro i;decide
  active:=Nat.le_refl _
  room:=by omega
  f:=e.trans src
  inj:=by
   intro v w hvw
   rw [hd,hd] at hvw
   apply e.injective
   apply C3.BothGap.CS.z220 k hk
   exact hvw
  ports:=by
   intro i
   have hp:=C3.BothGap.CS.z221 k hk i
   have hq:=C3.BothGap.CS.z222 k hk i
   change ((src (i,0)).val:ℤ)=(i.val:ℤ)+1 at hp
   change ((src (i,1)).val:ℤ)=60*k+119-(i.val:ℤ) at hq
   have hi:=i.isLt
   change (src (i,0)).val=i.val+1∧(src (i,1)).val=5*(12*k+24)-1-i.val
   omega
  bound:=by
   intro v hv
   have hv0:(e v).2≠0:=by
    intro heq
    apply hv
    refine ⟨v.1.isLt,?_⟩
    exact congrArg Fin.val heq
   have hb:=C3.BothGap.CS.z223 k hk (e v) hv0
   change ((src (C3.BothGap.CS.Y14 (e v))).val:ℤ)-(src (e v)).val<48*k+96 at hb
   rw [hd]
   omega
 }
 have hg:SignedGap (8*k+16) (diff (e.trans src)):=by
  intro v
  change diff (e.trans src) v≤-((8*k+16:ℕ):ℤ)∨((8*k+16:ℕ):ℤ)≤ diff (e.trans src) v
  rw [hd]
  exact C3.BothGap.CS.z226 k hk (e v)
 refine ⟨by omega,by omega,Or.inl ⟨st,?_,?_⟩⟩
 ·intro v
  have hv:=hg v
  change diff (e.trans src) v≤0∨((8*k+16:ℕ):ℤ)≤ diff (e.trans src) v
  rcases hv with hv|hv <;> omega
 ·intro v
  have hv:=hg v
  change 0≤ diff (e.trans src) v∨diff (e.trans src) v≤-((8*k+16:ℕ):ℤ)
  rcases hv with hv|hv <;> omega
end C3.G.BothSources
namespace C3.TS
open C3.G C3.B
theorem z227 {s P G:ℕ} (e:Vert (fun _:Fin s=>3)≃ Fin (3*s))
  (hi:Injective (diff e)) (hp:Y1 P (diff e)) (hg:Y0 G (diff e)):
  Y4 s P G:=by
 let a:Vert (fun _:Fin s=>3)≃ Fin s×Fin 3:=Equiv.sigmaEquivProd (Fin s) (Fin 3)
 let f:=a.symm.trans e
 have hd:∀v,delta f v=diff e (a.symm v):=by
  rintro ⟨i,j⟩
  fin_cases j <;> rfl
 refine ⟨f,?_,?_,?_⟩
 ·intro v w he
  apply a.symm.injective
  apply hi
  simpa only [hd] using he
 ·intro v;simpa only [hd] using hp (a.symm v)
 ·intro v;simpa only [hd] using hg (a.symm v)
theorem dual_list {s P G:ℕ} (hs:Y4 s P G):Y36 (List.replicate s 3) P G:=by
 obtain ⟨e,hi,hp,hg⟩:=hs
 let a:Vert (fun _:Fin s=>3)≃ Fin s×Fin 3:=Equiv.sigmaEquivProd (Fin s) (Fin 3)
 let f:=a.trans e
 have hd:∀v,diff f v=delta e (a v):=by
  rintro ⟨i,j⟩
  change ((e (i,rot j)).val:ℤ)-(e (i,j)).val=
   ((e (i,j+1)).val:ℤ)-(e (i,j)).val
  rw [z29,finRotate_apply]
 have hf:Injective (diff f):=by
  intro v w he
  apply a.injective
  apply hi
  simpa only [hd] using he
 have hP:Y1 P (diff f):=by intro v;simpa only [hd] using hp (a v)
 have hG:Y0 G (diff f):=by intro v;simpa only [hd] using hg (a v)
 simpa using Y36.ofFn f hf hP hG
end C3.TS
namespace C3.TC
theorem z228:BasesRealized:=by
 intro i
 fin_cases i
 ·exact C3.TS.Y4.Y20 C3.TS.z178
 ·exact C3.TS.Y4.Y20 C3.TS.z179
 ·exact C3.TS.Y4.Y20 C3.TS.z180
 ·exact C3.TS.Y4.Y20 C3.TS.z181
 ·exact C3.TS.Y4.Y20 C3.TS.z182
 ·exact C3.TS.Y4.Y20 C3.TS.z183
 ·exact C3.TS.Y4.Y20 C3.TS.z184
 ·exact C3.TS.Y4.Y20 C3.TS.z185
 ·exact C3.TS.Y4.Y20 C3.TS.z186
 ·exact C3.TS.Y4.Y20 C3.TS.z187
 ·exact C3.TS.Y4.Y20 C3.TS.z188
 ·exact C3.TS.Y4.Y20 C3.TS.z189
 ·exact C3.TS.Y4.Y20 C3.TS.z190
 ·exact C3.TS.Y4.Y20 C3.TS.z191
 ·exact C3.TS.Y4.Y20 C3.TS.z192
 ·exact C3.TS.Y4.Y20 C3.TS.z193
 ·exact C3.TS.Y4.Y20 C3.TS.z194
 ·exact C3.TS.Y4.Y20 C3.TS.z195
 ·exact C3.TS.Y4.Y20 C3.TS.z196
 ·exact C3.TS.Y4.Y20 C3.TS.z197
 ·exact C3.TS.Y4.Y20 C3.TS.z198
 ·exact C3.TS.Y4.Y20 C3.TS.z199
 ·exact C3.TS.Y4.Y20 C3.TS.z200
 ·exact C3.TS.Y4.Y20 C3.TS.z201
 ·exact C3.TS.Y4.Y20 C3.TS.z202
 ·exact C3.TS.z227
  C3.C.tri32.state.f C3.C.tri32.state.inj
  C3.C.tri32.Y39 C3.C.tri32.Y40
 ·exact C3.TS.z227
  C3.C.tri38.state.f C3.C.tri38.state.inj
  C3.C.tri38.Y39 C3.C.tri38.Y40
theorem Code.actual (c:Code):C3.TS.Y4 c.size c.pgap c.ngap:=Code.sound z228 c
end C3.TC
namespace C3.G
open C3.B
theorem Y37.dual {q N R P Q:ℕ} {L:Fin q→ℕ} (st:Y37 L N R)
  (hp:Y1 P (diff st.f)) (hq:Y0 Q (diff st.f)) (hP:2*P≤ N) (hQ:2*Q≤ N):
  Y32 P Q L N R:=by
 have hr:=st.room
 exact ⟨by omega,by omega,Or.inl ⟨st,hp,hq⟩⟩
theorem z229 {q P Q:ℕ} (hs:Y32 P Q (fun _:Fin q=>5) (5*q) q)
  (H:Fin q→ℕ) (hm:∀i j,i.val≤ j.val→ H j≤ H i):
  Y36 (List.ofFn (fun i=>5+2*H i)) P Q:=by
 let m:=∑i:Fin q,H i
 have hmax:∀i,H i≤ m:=by intro i;exact Finset.single_le_sum (fun j hj=>Nat.zero_le (H j)) (Finset.mem_univ i)
 have ht:Terminal H q:=by intro i hi;have hj:=i.isLt;omega
 obtain ⟨K,f,hi,hp,hq⟩:=z134 m H hm hmax hs ht
 exact Y36.ofFn f hi hp hq
theorem z230 {q:ℕ} (H:Fin q→ℕ):5*q≤(List.ofFn (fun i=>5+2*H i)).sum:=by
 calc
  5*q=(∑i:Fin q,5):=by simp [Nat.mul_comm]
  _≤∑i:Fin q,(5+2*H i):=Finset.sum_le_sum (by intro i hi;omega)
  _=(List.ofFn (fun i=>5+2*H i)).sum:=(List.sum_ofFn (f:=fun i=>5+2*H i)).symm
end C3.G
namespace C3.FC
open C3.G
theorem Code.actual (c:Code):Y32 c.pgap c.ngap (fun _:Fin c.size=>5) (5*c.size) c.size:=by
 cases c with
 | finite i=>
  fin_cases i
  ·exact C3.C.five1.state.dual
   C3.C.five1.Y39 C3.C.five1.Y40
   (by decide) (by decide)
  ·exact C3.C.five2.state.dual
   C3.C.five2.Y39 C3.C.five2.Y40
   (by decide) (by decide)
  ·exact C3.C.five3.state.dual
   C3.C.five3.Y39 C3.C.five3.Y40
   (by decide) (by decide)
  ·exact C3.C.five4.state.dual
   C3.C.five4.Y39 C3.C.five4.Y40
   (by decide) (by decide)
  ·exact C3.C.five5.state.dual
   C3.C.five5.Y39 C3.C.five5.Y40
   (by decide) (by decide)
  ·exact C3.C.five6.state.dual
   C3.C.five6.Y39 C3.C.five6.Y40
   (by decide) (by decide)
  ·exact C3.C.five7.state.dual
   C3.C.five7.Y39 C3.C.five7.Y40
   (by decide) (by decide)
  ·exact C3.C.five8.state.dual
   C3.C.five8.Y39 C3.C.five8.Y40
   (by decide) (by decide)
  ·exact C3.C.five9.state.dual
   C3.C.five9.Y39 C3.C.five9.Y40
   (by decide) (by decide)
  ·exact C3.C.five10.state.dual
   C3.C.five10.Y39 C3.C.five10.Y40
   (by decide) (by decide)
  ·exact C3.C.five11.state.dual
   C3.C.five11.Y39 C3.C.five11.Y40
   (by decide) (by decide)
  ·exact C3.C.five13.state.dual
   C3.C.five13.Y39 C3.C.five13.Y40
   (by decide) (by decide)
  ·exact C3.C.five15.state.dual
   C3.C.five15.Y39 C3.C.five15.Y40
   (by decide) (by decide)
  ·exact C3.C.five19.state.dual
   C3.C.five19.Y39 C3.C.five19.Y40
   (by decide) (by decide)
  ·exact C3.C.five26.state.dual
   C3.C.five26.Y39 C3.C.five26.Y40
   (by decide) (by decide)
  ·exact C3.C.five29.state.dual
   C3.C.five29.Y39 C3.C.five29.Y40
   (by decide) (by decide)
  ·exact C3.C.five30.state.dual
   C3.C.five30.Y39 C3.C.five30.Y40
   (by decide) (by decide)
  ·exact C3.C.five33.state.dual
   C3.C.five33.Y39 C3.C.five33.Y40
   (by decide) (by decide)
  ·exact C3.C.five36.state.dual
   C3.C.five36.Y39 C3.C.five36.Y40
   (by decide) (by decide)
  ·exact C3.C.five38.state.dual
   C3.C.five38.Y39 C3.C.five38.Y40
   (by decide) (by decide)
  ·exact C3.C.five42.state.dual
   C3.C.five42.Y39 C3.C.five42.Y40
   (by decide) (by decide)
  ·exact C3.C.five50.state.dual
   C3.C.five50.Y39 C3.C.five50.Y40
   (by decide) (by decide)
 | uniform k=>exact BothSources.dual_cr0 k (Nat.zero_le _)
end C3.FC
namespace C3.CC
open C3.G
inductive Atom
 | balanced (h:ℕ)
 | frame (i:Fin 38)
def Atom.count:Atom→ℕ
 | .balanced h=>4*h+2
 | .frame i=>C3.O.Frames.count i
def Atom.cost:Atom→ℕ
 | .balanced h=>5*h+3
 | .frame i=>C3.O.Frames.cost i
def Atom.gain:Atom→ℕ
 | .balanced h=>h+1
 | .frame i=>C3.O.Frames.gain i
def Atom.allowed:Atom→ Bool
 | .balanced h=>decide ((2*h+1)%3≠0)
 | .frame _=>true
theorem Atom.rule (a:Atom) (hAllow:a.allowed=true):Y33 a.cost a.count a.gain:=by
 cases a with
 | balanced n=>exact z149 n (of_decide_eq_true hAllow)
 | frame i=>exact O.rule (C3.O.Frames.certificate i)
def total:List Atom→ℕ
 | []=>0
 | a::as=>a.count+total as
def verify (B G:ℕ):List Atom→ Bool
 | []=>decide (B≤ G)
 | a::as=>a.allowed &&(decide (a.cost≤ G) &&verify B a.gain as)
theorem z160 (xs:List Atom) (B:ℕ):∀G,verify B G xs=true→ Y34 B G (total xs):=by
 induction xs with
 | nil=>intro G h;exact .nil G (of_decide_eq_true h)
 | cons a as ih=>
  intro G h
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  exact .step (a.rule h.1) h.2.1 (ih _ h.2.2)
structure Plan where
 flip:Bool
 first:List Atom
 second:List Atom
def Plan.valid (p:Plan) (B P Q R:ℕ):Bool:=
 decide (total p.first+total p.second=R) &&
  (verify 0 (if p.flip then P else Q) p.first &&
   verify B (if p.flip then Q else P) p.second)
theorem Plan.sound {p:Plan} {B P Q R:ℕ} (h:p.valid B P Q R=true):Y35 B P Q R:=by
 cases hf:p.flip with
 | false=>
  simp [Plan.valid,hf] at h
  exact Or.inl ⟨total p.first,total p.second,h.1,
   z160 p.first 0 Q h.2.1,z160 p.second B P h.2.2⟩
 | true=>
  simp [Plan.valid,hf] at h
  exact Or.inr ⟨total p.first,total p.second,h.1,
   z160 p.first 0 P h.2.1,z160 p.second B Q h.2.2⟩
theorem z231 {B B' P Q R:ℕ} (h:Y35 B P Q R) (hB:B'≤ B):Y35 B' P Q R:=by
 rcases h with ⟨a,b,he,pa,pb⟩|⟨a,b,he,pa,pb⟩
 ·exact Or.inl ⟨a,b,he,pa,pb.weaken hB⟩
 ·exact Or.inr ⟨a,b,he,pa,pb.weaken hB⟩
inductive Available (B M m:ℕ):Prop
 | dense (c:C3.TC.Code) (hm:c.size+m≤ M)
  (plan:Y35 B c.pgap c.ngap (M-c.size)):Available B M m
 | sparse (c:C3.FC.Code) (hm:c.size≤ m) (hmM:m≤ M)
  (plan:Y35 B c.pgap c.ngap (M-c.size)):Available B M m
theorem Available.weaken {B B' M m:ℕ} (h:Available B M m) (hB:B'≤ B):Available B' M m:=by
 cases h with
 | dense c hm plan=>exact .dense c hm (z231 plan hB)
 | sparse c hm hmM plan=>exact .sparse c hm hmM (z231 plan hB)
structure Dense where
 source:C3.TC.Code
 plan:Plan
structure Sparse where
 source:C3.FC.Code
 plan:Plan
def Dense.valid (c:Dense) (B M:ℕ):Bool:=
 decide (c.source.size≤ M) &&c.plan.valid B c.source.pgap c.source.ngap (M-c.source.size)
def Sparse.valid (c:Sparse) (B M:ℕ):Bool:=
 decide (c.source.size≤ M) &&c.plan.valid B c.source.pgap c.source.ngap (M-c.source.size)
theorem Dense.sound {c:Dense} {B M m:ℕ} (h:c.valid B M=true) (hm:c.source.size+m≤ M):
  Available B M m:=by
 simp only [Dense.valid,Bool.and_eq_true,decide_eq_true_eq] at h
 exact .dense c.source hm (Plan.sound h.2)
theorem Sparse.sound {c:Sparse} {B M m:ℕ} (h:c.valid B M=true) (hm:c.source.size≤ m)
  (hmM:m≤ M):Available B M m:=by
 simp only [Sparse.valid,Bool.and_eq_true,decide_eq_true_eq] at h
 exact .sparse c.source hm hmM (Plan.sound h.2)
structure Row where
 dense:Option Dense
 sparse:Option Sparse
def optionValid {α:Type*} (f:α→ Bool):Option α→ Bool
 | none=>true
 | some a=>f a
def Row.valid (r:Row) (B M:ℕ):Bool:=
 optionValid (fun c:Dense=>c.valid B M) r.dense &&
  optionValid (fun c:Sparse=>c.valid B M) r.sparse
def Row.lower (r:Row) (M:ℕ):ℕ:=match r.dense with
 | none=>0
 | some c=>M-c.source.size+1
def Row.upper (r:Row) (M:ℕ):ℕ:=match r.sparse with
 | none=>M+1
 | some c=>c.source.size
theorem Row.below {r:Row} {B M m:ℕ} (h:r.valid B M=true) (hm:m< r.lower M):Available B M m:=by
 cases hd:r.dense with
 | none=>simp only [Row.lower,hd] at hm;omega
 | some c=>
  have hv:c.valid B M=true:=by
   have hh:=h
   simp only [Row.valid,Bool.and_eq_true] at hh
   simpa only [hd,optionValid] using hh.1
  have hn:=hv
  simp only [Dense.valid,Bool.and_eq_true,decide_eq_true_eq] at hn
  apply Dense.sound hv
  simp only [Row.lower,hd] at hm
  omega
theorem Row.above {r:Row} {B M m:ℕ} (h:r.valid B M=true) (hm:r.upper M≤ m) (hmM:m≤ M):
  Available B M m:=by
 cases hs:r.sparse with
 | none=>simp only [Row.upper,hs] at hm;omega
 | some c=>
  have hv:c.valid B M=true:=by
   have hh:=h
   simp only [Row.valid,Bool.and_eq_true] at hh
   simpa only [hs,optionValid] using hh.2
  apply Sparse.sound hv _ hmM
  simpa only [Row.upper,hs] using hm
theorem Row.outside {r:Row} {B M m:ℕ} (h:r.valid B M=true)
  (hm:m< r.lower M∨r.upper M≤ m) (hmM:m≤ M):Available B M m:=by
 rcases hm with hm|hm
 ·exact Row.below h hm
 ·exact Row.above h hm hmM
end C3.CC
namespace C3.CC
open C3.CT
def knowns:List (ℕ×ℕ×ℕ):=[(2,0,1),(3,0,1),(3,1,0),(3,1,1),(5,2,0),(5,2,1),(6,2,1),(6,3,0),(6,3,1),(7,2,1),(7,3,0),(7,3,1),(8,2,1),(8,3,0),(8,3,1),(8,4,1),(9,2,1),(9,3,0),(9,3,1),(9,4,0),(9,4,1),(9,5,1),(10,2,1),(10,3,1),(10,4,1),(10,5,0),(10,5,1),(10,6,1),(11,6,0),(11,6,1),(11,7,1),(12,6,0),(12,6,1),(12,7,0),(12,7,1),(12,8,1),(13,7,0),(13,7,1),(13,8,0),(13,8,1),(13,9,1),(14,7,1),(14,8,0),(14,8,1),(15,8,0),(15,8,1),(16,8,1),(17,9,1),(20,10,1)]
def Known (M m e:ℕ):Prop:=(M,m,e)∈knowns
instance knownDecidable (M m e:ℕ):Decidable (Known M m e):=by unfold Known;infer_instance
def ordinaryHoles (r:Row) (M:ℕ):Bool:=
 Y12 (min (M+1) (r.upper M)-r.lower M)
  (fun j=>decide (Known M (r.lower M+j) 0))
theorem z232 {r:Row} {M m:ℕ} (hv:r.valid 0 M=true)
  (hh:ordinaryHoles r M=true) (hm:m≤ M):Known M m 0∨Available 0 M m:=by
 by_cases hlow:m< r.lower M
 ·exact Or.inr (Row.below hv hlow)
 by_cases hup:r.upper M≤ m
 ·exact Or.inr (Row.above hv hup hm)
 have hj:m-r.lower M< min (M+1) (r.upper M)-r.lower M:=by omega
 have he:=z204 hh (m-r.lower M) hj
 have hn:Known M (r.lower M+(m-r.lower M)) 0:=of_decide_eq_true he
 have heq:r.lower M+(m-r.lower M)=m:=by omega
 rw [heq] at hn
 exact Or.inl hn
def fourHoles (r:Row) (M:ℕ):Bool:=
 (if r.lower (M-1)=0∧0< r.upper (M-1) then decide (Known M 0 1) else true) &&
 ((if r.lower (M-1)≤ M-1∧M-1< r.upper (M-1) then decide (Known M M 1) else true) &&
  Y12 (min M (r.upper (M-1))-(r.lower (M-1)+1))
   (fun j=>decide (Known M (r.lower (M-1)+1+j) 1)))
theorem z233 {r:Row} {M m:ℕ} (hM:2≤ M) (hm:m≤ M)
  (hv:r.valid 2 (M-1)=true) (hh:fourHoles r M=true):
  Known M m 1∨(m< M∧Available 2 (M-1) m)∨
   (0< m∧Available 2 (M-1) (m-1)):=by
 have hparts:=hh
 simp only [fourHoles,Bool.and_eq_true] at hparts
 by_cases hz:m=0
 ·subst m
  by_cases hout:0< r.lower (M-1)∨r.upper (M-1)≤0
  ·exact Or.inr (Or.inl ⟨by omega,Row.outside hv hout (by omega)⟩)
  ·have hc:r.lower (M-1)=0∧0< r.upper (M-1):=by omega
   have hk:=hparts.1
   rw [if_pos hc] at hk
   exact Or.inl (of_decide_eq_true hk)
 by_cases hfull:m=M
 ·subst m
  by_cases hout:M-1< r.lower (M-1)∨r.upper (M-1)≤ M-1
  ·exact Or.inr (Or.inr ⟨by omega,Row.outside hv hout (le_refl _)⟩)
  ·have hc:r.lower (M-1)≤ M-1∧M-1< r.upper (M-1):=by omega
   have hk:=hparts.2.1
   rw [if_pos hc] at hk
   exact Or.inl (of_decide_eq_true hk)
 by_cases htri:m< r.lower (M-1)∨r.upper (M-1)≤ m
 ·exact Or.inr (Or.inl ⟨by omega,Row.outside hv htri (by omega)⟩)
 by_cases hlong:m-1< r.lower (M-1)∨r.upper (M-1)≤ m-1
 ·exact Or.inr (Or.inr ⟨by omega,Row.outside hv hlong (by omega)⟩)
 have hj:m-(r.lower (M-1)+1)< min M (r.upper (M-1))-(r.lower (M-1)+1):=by omega
 have he:=z204 hparts.2.2 (m-(r.lower (M-1)+1)) hj
 have hk:Known M (r.lower (M-1)+1+(m-(r.lower (M-1)+1))) 1:=of_decide_eq_true he
 have heq:r.lower (M-1)+1+(m-(r.lower (M-1)+1))=m:=by omega
 rw [heq] at hk
 exact Or.inl hk
structure PairRow where
 ordinary:Row
 retained:Row
def PairRow.valid (r:PairRow) (n:ℕ):Bool:=
 r.ordinary.valid 0 n &&(r.retained.valid 2 n &&
  ((if 3≤ n then ordinaryHoles r.ordinary n else true) &&
   (if 1≤ n then fourHoles r.retained (n+1) else true)))
theorem PairRow.z234 {r:PairRow} {n m:ℕ} (h:r.valid n=true)
  (hn:3≤ n) (hm:m≤ n):Known n m 0∨Available 0 n m:=by
 have hh:=h
 simp only [PairRow.valid,Bool.and_eq_true] at hh
 have hholes:=hh.2.2.1
 rw [if_pos hn] at hholes
 exact z232 hh.1 hholes hm
theorem PairRow.z235 {r:PairRow} {n m:ℕ} (h:r.valid n=true)
  (hn:1≤ n) (hm:m≤ n+1):Known (n+1) m 1∨
   (m< n+1∧Available 2 n m)∨(0< m∧Available 2 n (m-1)):=by
 have hh:=h
 simp only [PairRow.valid,Bool.and_eq_true] at hh
 have hholes:=hh.2.2.2
 rw [if_pos hn] at hholes
 have hvalid:(r.retained).valid 2 ((n+1)-1)=true:=by simpa using hh.2.1
 have hout:=z233 (M:=n+1) (by omega) hm hvalid hholes
 simpa using hout
end C3.CC
namespace C3.CC.PackedCensus
open C3.CT
def choice0 (r:ℕ):ℕ:=get 10 (fun b=>(if b < 156 then (if b < 78 then (if b < 39 then (if b < 19 then (if b < 9 then (if b < 4 then (if b < 2 then (if b < 1 then 0x802004010002600000 else 0xa429020280a00501003) else (if b < 3 then 0x340d0340d0380a02829 else 0xb02c04c2c0401003c0e)) else (if b < 6 then (if b < 5 then 0x6419058160581605414 else 0x7c2f0bc2f0701b0b819) else (if b < 7 then 0xc431088210802008020 else (if b < 8 then 0xd0320c8320c82509425 else 0xd4340d0340d0340d034)))) else (if b < 14 then (if b < 11 then (if b < 10 then 0xdc370dc370dc350d435 else 0xe0370dc370dc370dc37) else (if b < 12 then 0xe83a0e83a0e8380e038 else (if b < 13 then 0xec3b0ec3a0e83a0e83a else 0xf43d0f43d0f43d0f43b))) else (if b < 16 then (if b < 15 then 0xf83e1003e0f83e0f83d else 0x1004010040100400f83e) else (if b < 17 then 0x10441104411044010040 else (if b < 18 then 0x10c4310c4310c4310c43 else 0x11846110441104410c43))))) else (if b < 29 then (if b < 24 then (if b < 21 then (if b < 20 then 0x11c46118461184611846 else 0x1244911c4711c4711846) else (if b < 22 then 0x12849124491244912449 else (if b < 23 then 0x1304c1304c1284a1284a else 0x1304c1304c1304c1304c))) else (if b < 26 then (if b < 25 then 0x13c4f13c4f1344d1344d else 0x140501405013c4f13c4f) else (if b < 27 then 0x14852148521405014050 else (if b < 28 then 0x14c5314c531485214852 else 0x15455154551545515453)))) else (if b < 34 then (if b < 31 then (if b < 30 then 0x15856158551545515455 else 0x16058160581605816056) else (if b < 32 then 0x16c5b164591645916458 else (if b < 33 then 0x16c5b16c5b16c5b16c5b else 0x1785c1705c1705c16c5b))) else (if b < 36 then (if b < 35 then 0x1785e1785e1785e1785e else 0x1846117c5f17c5f17c5f) else (if b < 37 then 0x18862184611846118461 else (if b < 38 then 0x19064190621886218862 else 0x19064190641906419064)))))) else (if b < 58 then (if b < 48 then (if b < 43 then (if b < 41 then (if b < 40 then 0x19c6719c651946519464 else 0x1a0681a06719c6719c67) else (if b < 42 then 0x1a86a1a86a1a86a1a868 else 0x1b46d1b46b1ac6b1ac6a)) else (if b < 45 then (if b < 44 then 0x1b86e1b86d1b46d1b46d else 0x1b86e1b86e1b86e1b86e) else (if b < 46 then 0x1c0701c0701c0701c06e else (if b < 47 then 0x1cc731cc711c4711c470 else 0x1cc731cc731cc731cc73)))) else (if b < 53 then (if b < 50 then (if b < 49 then 0x1d8761d8741d0741d073 else 0x1dc771dc761d8761d876) else (if b < 51 then 0x1e4791e4791e4791e477 else (if b < 52 then 0x1f07c1f07a1e87a1e879 else 0x1f47d1f47c1f07c1f07c))) else (if b < 55 then (if b < 54 then 0x1f47d1f47d1f47d1f47d else 0x1fc7f1fc7d1f47d1f47d) else (if b < 56 then 0x200802007f1fc7f1fc7f else (if b < 57 then 0x20882208822088220880 else 0x20c8320c822088220882))))) else (if b < 68 then (if b < 63 then (if b < 60 then (if b < 59 then 0x21485214852148521483 else 0x22088220862188621885) else (if b < 61 then 0x22489224882208822088 else (if b < 62 then 0x22c8b22c8b22c8b22c89 else 0x2308c2308c2308c2308b))) else (if b < 65 then (if b < 64 then 0x2388c2308c2308c2308c else 0x23c8e2388e2388e2388e) else (if b < 66 then 0x24491244912448f23c8f else (if b < 67 then 0x24891244912449124491 else 0x25094250942509224892)))) else (if b < 73 then (if b < 70 then (if b < 69 then 0x25c95254952549425094 else 0x2609725c9725c9725c97) else (if b < 71 then 0x2689a2689a2689826098 else (if b < 72 then 0x26c9b26c9b26c9a2689a else 0x2749b26c9b26c9b26c9b))) else (if b < 75 then (if b < 74 then 0x2789d2749d2749d2749d else 0x280a0280a02809e2789e) else (if b < 76 then 0x284a0280a0280a0280a0 else (if b < 77 then 0x284a1284a1280a0280a0 else 0x28ca328ca3290a328ca3))))))) else (if b < 117 then (if b < 97 then (if b < 87 then (if b < 82 then (if b < 80 then (if b < 79 then 0x29ca6298a6290a4290a4 else 0x29ca729ca7298a6298a6) else (if b < 81 then 0x2a4a92a4a92a8a92a4a9 else 0x2a8aa2a8aa2a8aa2a8aa)) else (if b < 84 then (if b < 83 then 0x2b0ac2b0aa2a8aa2a8aa else 0x2b4ad2b4ac2b0ac2b0ac) else (if b < 85 then 0x2bcaf2bcaf2bcaf2bcad else (if b < 86 then 0x2c0b02bcaf2bcaf2bcaf else 0x2c8b22c8b22c8b22c0b0)))) else (if b < 92 then (if b < 89 then (if b < 88 then 0x2d4b52ccb32ccb32c8b2 else 0x2d8b62d4b52d4b52d4b5) else (if b < 90 then 0x2e0b82e0b82e0b82d8b6 else (if b < 91 then 0x2e4b92e4b92e4b92e0b8 else 0x2e4b92e4b92e4b92e4b9))) else (if b < 94 then (if b < 93 then 0x2ecbb2ecbb2ecbb2ecbb else 0x2f8be2f8be2f0bc2f0bc) else (if b < 95 then 0x2f8be2f8be2f8be2f8be else (if b < 96 then 0x304c1304c12fcbf2fcbf else 0x308c2308c2304c1304c1))))) else (if b < 107 then (if b < 102 then (if b < 99 then (if b < 98 then 0x310c4310c4310c4310c4 else 0x31cc731cc7314c5314c5) else (if b < 100 then 0x320c8320c831cc731cc7 else (if b < 101 then 0x320c8320c8320c8320c8 else 0x328ca328ca320c8328c8))) else (if b < 104 then (if b < 103 then 0x32ccb334cb328ca32cca else 0x334cd334cd334cd334cd) else (if b < 105 then 0x338ce338ce334cd334cd else (if b < 106 then 0x340d0340d0340d0340d0 else 0x34cd334cd3344d1344d1)))) else (if b < 112 then (if b < 109 then (if b < 108 then 0x350d4350d434cd334cd3 else 0x358d6358d6358d6358d6) else (if b < 110 then 0x35cd735cd735cd735cd7 else (if b < 111 then 0x364d9364d735cd735cd7 else 0x368da368d9364d9364d9))) else (if b < 114 then (if b < 113 then 0x370dc370dc370dc370da else 0x374dd370dc370dc370dc) else (if b < 115 then 0x37cdf37cdf37cdf374dd else (if b < 116 then 0x388e2380e0380e037cdf else 0x38ce3388e2388e2388e2)))))) else (if b < 136 then (if b < 126 then (if b < 121 then (if b < 119 then (if b < 118 then 0x394e5394e5394e538ce3 else 0x398e6398e6398e6394e5) else (if b < 120 then 0x398e6398e6398e6398e6 else 0x3a0e83a0e83a0e8398e6)) else (if b < 123 then (if b < 122 then 0x3aceb3a4e93a4e93a0e8 else 0x3aceb3aceb3aceb3aceb) else (if b < 124 then 0x3b8ee3b0ec3b0ec3aceb else (if b < 125 then 0x3bcef3b8ee3b8ee3b8ee else 0x3c4f13c4f13c4f13bcef)))) else (if b < 131 then (if b < 128 then (if b < 127 then 0x3d0f43c8f23c8f23c4f1 else 0x3d4f53d0f43d0f43d0f4) else (if b < 129 then 0x3d4f53d4f53d4f53d4f5 else (if b < 130 then 0x3dcf73dcf73dcf73d4f5 else 0x3e8fa3e0f83e0f83dcf7))) else (if b < 133 then (if b < 132 then 0x3e8fa3e8fa3e8fa3e8fa else 0x3ecfb3e8fa3e8fa3e8fa) else (if b < 134 then 0x3f4fd3f4fd3f4fd3ecfb else (if b < 135 then 0x401003f8fe3f8fe3f4fd else 0x40501401004010040100))))) else (if b < 146 then (if b < 141 then (if b < 138 then (if b < 137 then 0x40d0340d0340d0340501 else 0x41104411044110440d03) else (if b < 139 then 0x41906411044110441104 else (if b < 140 then 0x41d07419064190641906 else 0x42509425094250941d07))) else (if b < 143 then (if b < 142 then 0x42909425094250942509 else 0x4310c4310c4310a4290a) else (if b < 144 then 0x43d0d4350d4350c4310c else (if b < 145 then 0x4410f43d0f43d0f43d0f else 0x44912449124491044110)))) else (if b < 151 then (if b < 148 then (if b < 147 then 0x44d1344d1344d1244912 else 0x44d1344d1344d1344d13) else (if b < 149 then 0x45515455154551344d13 else (if b < 150 then 0x46116459164591545515 else 0x46118461184611846118))) else (if b < 153 then (if b < 152 then 0x46d19465194651846118 else 0x4711b46d1b46d1b46d1b) else (if b < 154 then 0x4791e4791e4791c4711c else (if b < 155 then 0x4851f47d1f47d1e4791e else 0x48921485214852148521)))))))) else (if b < 234 then (if b < 195 then (if b < 175 then (if b < 165 then (if b < 160 then (if b < 158 then (if b < 157 then 0x48922489224892248922 else 0x49124491244912248922) else (if b < 159 then 0x49d25495254952449124 else 0x49d2749d2749d2749d27)) else (if b < 162 then (if b < 161 then 0x4a1284a12849d2749d27 else 0x4a92a4a92a4a92a4a92a) else (if b < 163 then 0x4b52d4b52d4ad2b4ad2b else (if b < 164 then 0x4b92e4b92e4b52d4b52d else 0x4c1304c1304c1304c130)))) else (if b < 170 then (if b < 167 then 0x4c5314c5314c5314c531 else (if b < 168 then 0x4cd334cd334cd334cd33 else (if b < 169 then 0x4d9364d9364d1344d134 else 0x4d9364d9364d9364d936))) else (if b < 172 then (if b < 171 then 0x4e5394e5374dd374dd36 else 0x4e93a4e9394e5394e539) else (if b < 173 then 0x4f13c4f13c4f13c4f13a else (if b < 174 then 0x4fd3f4fd3d4f53d4f53c else 0x501405013f4fd3f4fd3f))))) else (if b < 185 then (if b < 180 then (if b < 177 then (if b < 176 then 320 else 0) else 0) else 0) else 0)) else 0) else 0))) (r)
def choice2 (r:ℕ):ℕ:=get 10 (fun b=>(if b < 156 then (if b < 78 then (if b < 39 then (if b < 19 then (if b < 9 then (if b < 4 then (if b < 2 then (if b < 1 then 0x1003008010000000000 else 47269791593117253637) else (if b < 3 then 0x3c0e0340d0000002800 else 0x542c04c1304c2c04010)) else (if b < 6 then (if b < 5 then 0xb800000000580000000 else 34954574158626843) else (if b < 7 then 55169131977146368 else (if b < 8 then 54975581426688 else 57174604644352)))) else (if b < 14 then (if b < 11 then (if b < 10 then 53 else 60473139527680) else (if b < 12 then 56 else (if b < 13 then 0xec00000000e80000000 else 0xf400000000000000000))) else (if b < 16 then (if b < 15 then 0xf83e000000f80000000 else 0) else (if b < 17 then 73183493944770624 else (if b < 18 then 0x10c00000000000000000 else 73014444032))))) else (if b < 29 then (if b < 24 then (if b < 21 then (if b < 20 then 0 else 78065325572096) else (if b < 22 then 0 else (if b < 23 then 75776 else 0))) else (if b < 26 then (if b < 25 then 78848 else 80896) else (if b < 27 then 81920 else (if b < 28 then 95692484882368382976 else 0)))) else (if b < 34 then (if b < 31 then (if b < 30 then 99151249396277968896 else 101457092405402533888) else (if b < 32 then 95563022336 else (if b < 33 then 0x16c00000000000000000 else 101155069755392))) else (if b < 36 then (if b < 35 then 0 else 102005473280) else (if b < 37 then 0 else (if b < 38 then 105226698752 else 0)))))) else (if b < 58 then (if b < 48 then (if b < 43 then (if b < 41 then (if b < 40 then 105906176 else 119903836479220088832) else (if b < 42 then 122209679488325779456 else 112197632)) else (if b < 45 then (if b < 44 then 114294784 else 126821365506753167360) else (if b < 46 then 129127208515966861312 else (if b < 47 then 118489088 else 132585973029787402240)))) else (if b < 53 then (if b < 50 then (if b < 49 then 121634816 else 137197659048214790144) else (if b < 51 then 0 else (if b < 52 then 127926272 else 0))) else (if b < 55 then (if b < 54 then 0 else 131072000) else (if b < 56 then 147573952589809582080 else (if b < 57 then 0 else 151032717103633268736))))) else (if b < 68 then (if b < 63 then (if b < 60 then (if b < 59 then 153338560112710647808 else 140509184) else (if b < 61 then 157950246131280642048 else (if b < 62 then 160256089140351729664 else 0))) else (if b < 65 then (if b < 64 then 157625986957967360 else 0) else (if b < 66 then 146432 else (if b < 67 then 163255486492180480 else 149504)))) else (if b < 73 then (if b < 70 then (if b < 69 then 167759086119550976 else 170010885933236224) else (if b < 71 then 155648 else (if b < 72 then 157696 else 174514485560606720))) else (if b < 75 then (if b < 74 then 176766285374291968 else 161792) else (if b < 76 then 0 else (if b < 77 then 181269885001826464 else 183700905210675200))))))) else (if b < 117 then (if b < 97 then (if b < 87 then (if b < 82 then (if b < 80 then (if b < 79 then 167936 else 188025284442718208) else 0) else (if b < 84 then (if b < 83 then 178257920 else 199455420296984526848) else (if b < 85 then 0 else (if b < 86 then 0x2c000000002bc0000000 else 0x2c800000000000000000)))) else (if b < 92 then (if b < 89 then (if b < 88 then 192199786496 else 0x2d800000002d40000000) else 0) else 0)) else (if b < 107 then (if b < 102 then 0 else (if b < 104 then 0 else (if b < 105 then 214958080 else (if b < 106 then 0 else 219152384)))) else 0)) else 0)) else 0)) (r)
def atom (n:ℕ):Atom:=if h:n<38 then .frame ⟨n,h⟩ else .balanced (n-38)
def trace (B:ℕ):ℕ→ℕ→ List Atom
 | 0,_=>[]
 | fuel+1,r=>if r=0 then [] else
  let a:=atom (if B=0 then choice0 r else choice2 r)
  a::trace B fuel (r-a.count)
def plan (B R n:ℕ):Plan:=
 ⟨decide (n%2=1),trace 0 16 (n/2),trace B 16 (R-n/2)⟩
def five:ℕ→ C3.TC.Code→ C3.TC.Code
 | 0,c=>c
 | n+1,c=>five n (.five c)
def seven:ℕ→ C3.TC.Code→ C3.TC.Code
 | 0,c=>c
 | n+1,c=>seven n (.seven c)
def triangle (n:ℕ):C3.TC.Code:=
 seven (n/216%8) (five (n/27%8) (.base ⟨n%27,Nat.mod_lt _ (by decide)⟩))
def dense (B M n:ℕ):Option Dense:=if n%2048=0 then none else
 let c:=triangle (n%2048-1)
 some ⟨c,plan B (M-c.size) (n/2048)⟩
def fiveSource (n:ℕ):C3.FC.Code:=if h:n<22 then .finite ⟨n,h⟩ else .uniform (n-22)
def sparse (B M n:ℕ):Option Sparse:=if n%256=0 then none else
 let c:=fiveSource (n%256-1)
 some ⟨c,plan B (M-c.size) (n/256)⟩
def row (B M n:ℕ):Row:=⟨dense B M (n%2^24),sparse B M (n/2^24)⟩
def pair (M n:ℕ):PairRow:=⟨row 0 M (n%2^45),row 2 M (n/2^45)⟩
def lowCode (M:ℕ):ℕ:=get 90 (fun b=>(if b < 9 then (if b < 4 then (if b < 2 then (if b < 1 then 0x2028004030008100080100080800100a000040020030010200040200080c00400c0040600100600202001002001010004010000080000080000400000000201000001000808000000000040000000000000000000000000000 else 0x20480040400082401c01c0041200100e00009007006000048004038000240180180081400100c004080050060020480040300101c0140140081000100a00406004005002038004040010140080180080c00100e00404002005) else (if b < 3 then 0x70580040600282c030028018160010160080b00c0090050580040500202c02c024010160010120040b00a009004058004050028240240240141200101200809009008004048004048020240200200041400101000409008007 else 0x9068004080038340400380201a00101e00c0d01000d0070680040700403003c0340181a00101a00e0c00e00d0080600040700303003403401c1800101a00a0c00d00c0060600040680382c0300300141800101800c0b00c00b)) else (if b < 6 then (if b < 5 then 0xa070004088040380540440241c00102200e0e0140110080700040980303804804801c1c00102400a0e012011006070004088020380480400141c0010200080e01200f004070004078048340480380141c00101c0100d01100e else 0xa0780040a80585c0680500302e0010280141701901400b0b80040a00485c06404c0282e001028010170180130090b8004098060380600480202e0010260160e01701200c0700040900503805c04402c1c0010240120e016011) else (if b < 7 then 0xc0800040c00803c07c05c02c2000102e01e0f01e0170100780040b80703c07405c03c1e00102e01a0f01c01700e0780040b80603c06c05c0341e00102e0160f01b01600c0780040b80503c06c05402c1e00102c0181701b014 else (if b < 8 then 0x100880e01080784407c08003c2200504001c1101e02000e0880f8100080400780800342203c04001e1001c0200100800040d00704008406403c2003804001a1002001900e0800040c806040080060034200010320161001f018 else 0xe0981201080604c088084034260460420161302102100c09811010809048080084048240420420221201f021011090100108080480780840402403e0420241101d0210120880f0108088440700840442203a0420201101b0dc)))) else (if b < 13 then (if b < 11 then (if b < 10 then 0x140a0138110090500940880502804c044022140240220120a01281100904c08c08805e26048044022130220220120981181100804c09406c0442604404401e130250210100980040d80704c09008403c2604a04201a13023021 else 0x160a81501180a0540b40880542a05c0440261502c0220140a8168110090540ac08804c2a05804402e1402a0220120a81581100b0500a408805c2805404402a140280220160a01481100a05009c0880542805004402814026022) else (if b < 12 then 0x160c81901180a0640c008c054320620460261902f0230140c8180118090640b808c04c3205e0460321502d0230120c81701180c0540b008c0642a05a04602e1502b0230180a81601180b0540a808c05c2a05604602a1502e022 else 0x170b01a81200b0580cc0900582c068048036190330de0150b01981200d0640c837806c320661bc032190310de01a0c81906f00c0640c0378064320621bc02e190330230180c81806f00b0640c808c05c3206604602a19031023)) else (if b < 15 then (if b < 14 then 0x1f0b01e81200f0580ec0900782c07804803c1603a02400e0d01d81200e0580e40900702c0740480361603802401b0b01c81200d0580dc0900682c070048032160360240190b01b81200c0580d40900602c06c04802e16034024 else 0x180d01d81300b0680f809405c3407c1be02a1a03d0250160d01f01280a0680f00940543407a04a0261a03b0250140d01e0128090680e809404c3407604a0221a03e0240120d01d0128080680f40900443407c04803e1603c024) else (if b < 16 then 0x200d02181300f06810409807c3408404c03a1a04002601e0d02081300e0680fc0980743408004c0361a03e02601c0d01f81300d0680f409806c3407c04c0321a03c02601a0d01e81300c0680ec0980643407804c02e1a03e0df else (if b < 17 then 0x130d82301380886c1240980483609404c04a1a0480260110d82481301206811c0980943409004c0461a0460260240d02381301106811409808c3408c04c0421a0440260220d02281301006810c0980843408804c03e1a042026 else 0x603608c1c202c1b0490270170d82501380a86c12009c0583609204e0281b0470270150d82401380986c11809c0503608e04e0241b04a026)))))) (M)
def highCode (M:ℕ):ℕ:=get 45 (fun b=>(if b < 147 then (if b < 73 then (if b < 36 then (if b < 18 then (if b < 9 then (if b < 4 then (if b < 2 then (if b < 1 then 0x200d82707080f86c134384078360981c203a1b04b0e101c0d82507080d86c124384068360901c20321b0470e1 else 0x280d82b07081386c154384098360a81c204a1b0530e10240d82907081186c144384088360a01c20421b04f0e1) else (if b < 3 then 0x1d0e02c81480e0701600a40b8360ae05205a1b05602902c0d82d01401586c1640a00a8360b00500521b057028 else 0x250e02e01501207016c0a808c380b40540441c05902a0210e02c01501007016838807c380b21c403c1c05a029)) else (if b < 6 then (if b < 5 then 0x2d0e03201501607018c0a80ac380c40540541c06102a0290e03001501407017c0a809c380bc05404c1c05d02a else 0x350e03407181a07019c38c0cc380cc1c60641c00282a0310e03401501807019c0a80bc380cc05405c1c06502a) else (if b < 7 then 0x280e8350160138741a40b00983a0d005804a1d06702c0240e8330160118741940b00883a0050560421d0028e3 else (if b < 8 then 0x300e8390160178741c40b00b83a0e005805a1d06f02c02c0e8370160158741b40b00a83a0d80580521d06b02c else 0x380e80141681b8741e40b00d83a0f005806a1d07702c0340e83b01601987400a0b00c83a0e80580621d07302c)))) else (if b < 13 then (if b < 11 then (if b < 10 then 0x340f03c0170198781e43940f83a0f01ca07a1d0770e503c0e83c81681d8741e00b40e83a0ee05a0721d07602d else 0x3c0f04001701d8781fc0b80e83c0fc05c0721e07d02e0380f03e01701b8781ec0b80d83c0f405c06a1e07902e) else (if b < 12 then 0x2c0f84181781587c21c0b80a83e10c05c0521f08502e0280f84201701387c20c0b80f83c10405c07a1e08102e else 0x340f84301801987c2140c00c83e1080600621f0830300300f84381781787c2180bc0b83e10a05e05a1f08402f)) else (if b < 15 then (if b < 14 then 0x3c0f84701801d87c2340c00e83e1180600721f08b0300380f84501801b87c2240c00d83e11006006a1f087030 else 0x440f84881882187c2540c01083e1280600821f0930300400f84901801f87c2440c00f83e12006007a1f08f030) else (if b < 16 then 0x341004a8740198802503a01283e1261d00921f0920e80480f84a81882387c2500c41183e12606208a1f092031 else (if b < 17 then 0x3c1004e01901d88026c0c80e840134064072200990320381004c01901b88025c0c80d84012c06406a20095032 else 0x441005201902188028c0c810840144064082200a10320401005001901f88027c0c80f84013c06407a2009d032))))) else (if b < 27 then (if b < 22 then (if b < 20 then (if b < 19 then 0x4c1000147482588000a0cc1284014a066092200a4033048100518198238802880cc1184000506408a200a5032 else 0x541005501a0298802a40d0148401500680a2200a70340501005301a0278802940d01384014806809a200a3034) else (if b < 21 then 0x4c1085901a0258842c40d012842160068092210af0340481085701a0238842b40d0158401580680aa200ab034 else 0x54108580758298842bc3ac1484215c1d60a2210ad0eb050108560758278842ac3ac138421541d609a210b3034)) else (if b < 24 then (if b < 23 then 0x451105c0758220882dc3ac1684216c1d60b2210b50eb0581085a07582b8842cc3ac158421641d60aa210b10eb else 0x4d1105c8760260882fc3ac12c4417c1d6094220bd0eb0491105e0758240882ec3ac11c441741d608c220b90eb) else (if b < 25 then 0x551106087602a0883003b014c4417e1d80a4220be0ec0511105e8760280882f03b013c441761d809c220ba0ec else (if b < 26 then 0x5d1106107682e0883043b416c441801da0b4220bf0ed0591105f07682c0882f43b415c441861d80ac220c20ec else 0x55118650768320883243b418c441901da0c4220c70ed061110630768300883143b417c441881da0bc220c30ed)))) else (if b < 31 then (if b < 29 then (if b < 28 then 0x5d1186907682e08c3443b416c461a01da0b4230cf0ed0591186707682c08c3343b415c461981da0ac230cb0ed else 0x651186987703208c3483b818c461a21dc0c4230d00ee0611186787703008c3383b817c4619a1dc0bc230d30ed) else (if b < 30 then 0x591206a07782c09034c3bc15c481a41de0ac240d10ef0551206807783408c33c3bc19c4619c1de0cc230cd0ef else 0x611206e07783009036c3bc17c481b41de0bc240d90ef05d1206c07782e09035c3bc16c481ac1de0b4240d50ef)) else (if b < 33 then (if b < 32 then 0x691206e8780340903703c019c481b61e00cc240da0f00651207007783209037c3bc18c481bc1de0c4240dd0ef else 0x5d128728780380903903c01bc481c61e00dc240e20f006d120708780360903803c01ac481be1e00d4240de0f0) else (if b < 34 then 0x65128730788320943b03c018c4a1d61e00c4250ea0f0061128748780300943a03c017c4a1ce1e00bc250e60f0 else (if b < 35 then 0x6d128770788360943b43c41ac4a1d81e20d4250eb0f1069128750788340943a43c419c4a1d01e20cc250e70f1 else 0x761287b07883a0943d43c41cc4a1e81e20e4250f30f1071128790788380943c43c41bc4a1e01e20dc250ef0f1)))))) else (if b < 54 then (if b < 45 then (if b < 40 then (if b < 38 then (if b < 37 then 0x681307101e8338983840f41984c1c007a0ca260df03d0791286f01e83c0943740f41dc4a1f01e20ec250f70f1 else 0x701307501e8378983a40f41b84c1d007a0da260e703d06c1307301e8358983940f41a84c1c807a0d2260e303d) else (if b < 39 then 0x781306c81f03b8983600f81d84c1ae07c0ea260d603e0741307007c03989837c3e01c84c1d807a0e2260eb03d else 0x801307081f03f8983800f81f84c1be07c0fa260de03e07c1306e81f03d8983700f81e84c1b607c0f2260da03e)) else (if b < 42 then (if b < 41 then 0x771387481f03b09c3a00f81d44e1ce07c0e8270e603e0731387281f03909c3900f82084c1c607c102260e203e else 0x7f1387881f03f09c3c00f81f44e1de07c0f8270ee03e07b1387681f03d09c3b00f81e44e1d607c0f0270ea03e) else (if b < 43 then 0x871387c81f04309c3e00f82144e1ee07c108270f603e0831387a81f04109c3d00f82044e1e607c100270f203e else (if b < 44 then 0x791407487c83c0a03a03e41dc501ce1f20ec280e60f90751407e81f03a0a03f00f81cc501f607c0e4280fa03e else 0x811407887c8400a03c03e41fc501de1f20fc280ee0f907d1407687c83e0a03b03e41ec501d61f20f4280ea0f9)))) else (if b < 49 then (if b < 47 then (if b < 46 then 0x891407c87c8440a03e03e421c501ee1f210c280f60f90851407a87c8420a03d03e420c501e61f2104280f20f9 else 0x911408001f8480a03fc0fc23c501fc07e11c280fd03f08d1407e87c8460a03f03e422c501f61f2114280fa0f9) else (if b < 48 then 0x891488401f8440a441c0fc21c5220c07e10c2910503f0851488201f8420a440c0fc20c5220407e1042910103f else 0x911488801f8480a443c0fc23c5221c07e11c2910d03f08d1488601f8460a442c0fc22c5221407e1142910903f)) else (if b < 51 then (if b < 50 then 0x7c1508c01f83d8a845c0fc1e85422c07e0f22a11503f0951488a01f84a0a444c0fc24c5222407e1242911103f else 0x841509001f8418a847c0fc2085423c07e1022a11d03f0801508e01f83f8a846c0fc1f85423407e0fa2a11903f) else (if b < 52 then 0x8c1509401f8458a849c0fc2285424c07e1122a12503f0881509201f8438a848c0fc2185424407e10a2a12103f else (if b < 53 then 0x941509801f8498a84bc0fc2485425c07e1222a12d03f0901509601f8478a84ac0fc2385425407e11a2a12903f else 0x9c1509c01f84d8a84dc0fc2685426c07e1322a13503f0981509a01f84b8a84cc0fc2585426407e12a2a13103f))))) else (if b < 63 then (if b < 58 then (if b < 56 then (if b < 55 then 0xa4150938200518a84981002885424a0801422a1240400a01509182004f8a84881002785424208013a2a120040 else 0xa01589782004f8ac4b81002785625a08013a2b12c04009c1589582004d8ac4a81002685625208014a2a128040) else (if b < 57 then 0x8f1609b8200470b04d81002345826a08014a2b1340400a4158998200518ac4c8100288562620801422b130040 else 0x971609f82004b0b04f81002545827a0801282c13c0400931609d8200490b04e8100244582720801202c138040)) else (if b < 60 then (if b < 59 then 0x9f160a382004f0b05181002745828a0801382c14404009b160a182004d0b0508100264582820801302c140040 else 0xa7160a307d0530b05143e8294582881f41482c1430fa0a3160a107d0510b05043e8284582801f41402c148040) else (if b < 61 then 0xaf1609c8da8570b04e06d42b45826e36a1582c1361b50ab1609a8da8550b04d06d42a4582901f41502c1470fa else (if b < 62 then 0xab168a30208550b45141042a45a2880821502d1430410b3160a10208590b04f06d42c45827636a1602c13a1b5 else 0xb3168a70208590b45341042c45a2980821602d14b0410af168a50208570b45241042b45a2900821582d147041)))) else (if b < 68 then (if b < 65 then (if b < 64 then 0x9f170ab02084f0b85541042745c2a80821382e15304109b170a902084d0b85441042645c2a00821302e14f041 else 0xa7170af0208530b85741042945c2b80821482e15b0410a3170ad0208510b85641042845c2b00821402e157041) else (if b < 66 then 0xaf170b30208570b85941042b45c2c80821582e1630410ab170b10208550b85841042a45c2c00821502e15f041 else (if b < 67 then 0xb7170b702085b0b85b41042d45c2d80821682e16b0410b3170b50208590b85a41042c45c2d00821602e167041 else 0xbf170bb02085f0b85d41042f45c2e80821782e1730410bb170b902085d0b85c41042e45c2e00821702e16f041))) else (if b < 70 then (if b < 69 then 0xb3178bf0208590bc5f41042c45e2f80821602f17b0410c3170bd0208610b85e41043045c2f00821802e177041 else 0xbb178b682105d0bc5b01082e45e2d60841702f16a0420b7178b482105b0bc5a01082d45e3000821682f17f041) else (if b < 71 then 0xc3178ba8210610bc5d01083045e2e60841802f1720420bf178b882105f0bc5c01082f45e2de0841782f16e042 else (if b < 72 then 0xcb178be8210650bc5f01083245e2f60841902f17a0420c7178bc8210630bc5e01083145e2ee0841882f176042 else 0xbf180c282105f0c06101082f460306084178301820420bb180c082105d0c06001082e4602fe0841703017e042))))))) else (if b < 110 then (if b < 91 then (if b < 82 then (if b < 77 then (if b < 75 then (if b < 74 then 0xc7180c68210630c0630108314603160841883018a0420c3180c48210610c06201083046030e08418030186042 else 0xcf180bc07e0670c05dc3f0334602ec1f8198301750fc0cb180ba07e0650c06401083246031e0841903018e042) else (if b < 76 then 0xc3188c007e0610c45fc3f0304622fc1f81803117d0fc0d3180be07e0690c05ec3f0344602f41f81a0301790fc else 0xcb188c407e0650c461c3f03246230c1f8190311850fc0c7188c207e0630c460c3f0314623041f8188311810fc)) else (if b < 79 then (if b < 78 then 0xd3188c807e0690c463c3f03446231c1f81a03118d0fc0cf188c607e0670c462c3f0334623141f8198311890fc else 0xdb188cc07e06d0c465c3f03646232c1f81b0311950fc0d7188ca07e06b0c464c3f0354623241f81a8311910fc) else (if b < 80 then 0xd2190d007e0688c867c3f03406433c1f819e3219d0fc0ce190ce07e0668c866c3f0330643341f8196321990fc else (if b < 81 then 0xda190d407e06c8c869c3f03606434c1f81ae321a50fc0d6190d207e06a8c868c3f0350643441f81a6321a10fc else 0xca198d807e0648cc6bc3f03806435c1f81be321ad0fc0de190d607e06e8c86ac3f0370643541f81b6321a90fc)))) else (if b < 86 then (if b < 84 then (if b < 83 then 0xd2198de0218688cc6ec10c3406637408619e331b90430ce198da07e0668cc6cc3f0330663641f8196331b10fc else 0xda198e202186c8cc70c10c360663840861ae331c10430d6198e002186a8cc6fc10c3506637c0861a6331bd043) else (if b < 85 then 0xe2198e60218708cc72c10c380663940861be331c90430de198e402186e8cc71c10c3706638c0861b6331c5043 else 0xea198dd8220748cc6e81103a0663720881ce331b80440e6198db8220728cc6d81103906636a0881c6331b4044)) else (if b < 88 then (if b < 87 then 0xe21a0e18220708d0708110380683820881be341c00440de1a0df82206e8d06f81103b06637a0881d6331bc044 else 0xea1a0e58220748d07281103a0683920881ce341c80440e61a0e38220728d07181103906838a0881c6341c4044) else (if b < 89 then 0xde1a8e982206e8d47481103c0683a20881de341d00440ee1a0e78220768d07381103b06839a0881d6341cc044 else (if b < 90 then 0xe61a8ed8220728d47681103906a3b20881c6351d80440e21a8eb8220708d47581103806a3aa0881be351d4044 else 0xee1a8e38db8768d47186dc3b06a38a36e1d6351c41b70ea1a8e18db8748d47403f43a06a39e1fa1ce351dc044))))) else (if b < 100 then (if b < 95 then (if b < 93 then (if b < 92 then 0xf61a8e902287a8d47441143d06a3a008a1e6351cc1b70f21a8e58db8788d47286dc3c06a39236e1de351c81b7 else 0xed1b0ed0228760d87641143ac6c3b008a1d4361d70450e91b0eb0228740d87541143e06a3a808a1ee351d3045) else (if b < 94 then 0xf51b0f102287a0d87841143cc6c3c008a1e4361df0450f11b0ef0228780d87741143bc6c3b808a1dc361db045 else 0xfd1b0f502287e0d87a41143ec6c3d008a1f4361e70450f91b0f302287c0d87941143dc6c3c808a1ec361e3045)) else (if b < 97 then (if b < 96 then 0xed1b8f90228760dc7c41143ac6e3e008a1d4371ef0450e91b8f70228740dc7b411439c6e3d808a1cc371eb045 else 0xf51b8fd02287a0dc7e41143cc6e3f008a1e4371f70450f11b8fb0228780dc7d41143bc6e3e808a1dc371f3045) else (if b < 98 then 0xfd1b90102287e0dc8041143ec6e40008a1f4371ff0450f91b8ff02287c0dc7f41143dc6e3f808a1ec371fb045 else (if b < 99 then 0x1051b9050228820dc82411440c6e41008a204372070451011b9030228800dc8141143fc6e40808a1fc37203045 else 0xfc1c10902287d8e08441143e87042008a1f23820f0451091b9070228840dc83411441c6e41808a20c3720b045)))) else (if b < 105 then (if b < 102 then (if b < 101 then 0x1041c10107f0818e08043f8408704001fc2023800c8451001c10b02287f8e08541143f87042808a1fa38213045 else 0x10c1c10507f0858e08243f8428704101fc212382070fe1081c10307f0838e08143f8418704081fc20a382030fe) else (if b < 103 then 0xf91c90907f07c0e48443f83dc724201fc1ec3920f0fe0f51c90707f07a0e48343f8438704181fc21a3820b0fe else (if b < 104 then 0x1011c90d07f0800e48643f83fc724301fc1fc392170fe0fd1c90b07f07e0e48543f83ec724281fc1f4392130fe else 0x1091c9108230840e488011841c7243e08c20c3921e0461051c90e8230820e487011840c7243608c204390108fe))) else (if b < 107 then (if b < 106 then 0x1111c9080238880e483c11c43c7201908c21c3922604610d1c9128230860e489011842c7244608c21439222046 else 0x1191c90c02388c0e485c11c45c7242c08e22c392150471151c90a02388a0e484c11c44c7242408e22439211047) else (if b < 108 then 0x1151d11002388a0e887c11c44c7443c08e2243a21d04711d1c90e02388e0e486c11c46c7243408e23439219047 else (if b < 109 then 0x11d1d11402388e0e889c11c46c7444c08e2343a2250471191d11202388c0e888c11c45c7444408e22c3a221047 else 0x1091d9180238840ec8bc11c41c7645c08e20c3b22d0471051d9160238820ec8ac11c40c7645408e2043b229047)))))) else (if b < 128 then (if b < 119 then (if b < 114 then (if b < 112 then (if b < 111 then 0x1111d91c0238880ec8dc11c43c7646c08e21c3b23504710d1d91a0238860ec8cc11c42c7646408e2143b231047 else 0x1191d92002388c0ec8fc11c45c7647c08e22c3b23d0471151d91e02388a0ec8ec11c44c7647408e2243b239047) else (if b < 113 then 0x1211d9240238900ec91c11c47c7648c08e23c3b24504711d1d92202388e0ec90c11c46c7648408e2343b241047 else 0x1291d9280238940ec93c11c49c7649c08e24c3b24d0471251d9260238920ec92c11c48c7649408e2443b249047)) else (if b < 116 then (if b < 115 then 0x1251e12c0238920f095c11c48c784ac08e2443c2550471211e12a0238960ec94c11c4ac764a408e2543b251047 else 0x1121e9300238960f098411c4ac784bc08e2543c25d0471291e12e0238940f096c11c49c784b408e24c3c259047) else (if b < 117 then 0x11a1e92782408c8f49381204607a49a09022e3d24c0481161e92582408a8f498c11c4507a4c408e2263d261047 else (if b < 118 then 0x1221e92b8240908f49581204807a4aa09023e3d25404811e1e92982408e8f49481204707a4a20902363d250048 else 0x12a1e92f8240948f49781204a07a4ba09024e3d25c0481261e92d8240928f49681204907a4b20902463d258048)))) else (if b < 123 then (if b < 121 then (if b < 120 then 0x1321e9338240988f49981204c07a4ca09025e3d26404812e1e9318240968f49881204b07a4c20902563d260048 else 0x13a1e93782409c8f49b81204e07a4da09026e3d26c0481361e93582409a8f49a81204d07a4d20902663d268048) else (if b < 122 then 0x12e1f12e8dc8968f89706e44b07c4b63722563e25a1b912a1f1398240948f89c81204f07a4e20902763d270048 else 0x1361f13608009a8f89ac4004d07c4c63722663e2621b91321f1308dc8988f89806e44c07c4c037225e3e25e1b9)) else (if b < 125 then (if b < 124 then 0x13e1f13a08009e8f89cc4004f07c4e42002763e27110013a1f13808009c8f89bc4004e07c4dc20026e3e26d100 else 0x1361f93e08009a8fc9ec4005107c4f42002863e2791001421f13c0800a08f89dc4005007c4ec20027e3e275100) else (if b < 126 then 0x13e1f93f02489e8fc9f41244f07e4f80922763f27b04913a1f93d02489c8fc9fc4004e07e4fc20026e3f27d100 else (if b < 127 then 0x1461f9430248a28fca141245107e5080922863f2830491421f9410248a08fca041245007e50009227e3f27f049 else 0x13a2014702489c900a341244e08051809226e4028b0491362014502489a900a241245207e51009228e3f287049))))) else (if b < 137 then (if b < 132 then (if b < 130 then (if b < 129 then 0x1422014b0248a0900a541245008052809227e4029304913e2014902489e900a441244f0805200922764028f049 else 0x14a2014f0248a4900a741245208053809228e4029b0491462014d0248a2900a641245108053009228640297049) else (if b < 131 then 0x142209530248a0904a941245408054809229e402a304914e201510248a6900a84124530805400922964029f049 else 0x14a209488808a4904ab41245208255809228e412ab049146209550248a2904aa412451082550092286412a7049)) else (if b < 134 then (if b < 133 then 0x1522094c8808a8904a604045408252e20229e4129610114e2094a8808a6904a504045308252620229641292101 else 0x146211528250a2908a804045108453e2022864229e1011422114e8808a0908a70404550825362022a64129a101) else (if b < 135 then 0x14e211568250a6908ab012853084556094296422aa04a14a211548250a4908aa01285208454e09428e422a604a else (if b < 136 then 0x1562115a8250aa908ad0128550845660942a6422b204a152211588250a8908ac01285408455e09429e422ae04a else 0x1462195e8250a290caf0128570845760942b6422ba04a15a2115c8250ac908ae01285608456e0942ae422b604a)))) else (if b < 142 then (if b < 139 then (if b < 138 then 0x14e219560258a690caac12c53086554096296432a904b14a219540258a490ca9c12c5208654c09628e432a504b else 0x1562195a0258aa90cacc12c550865640962a6432b104b152219580258a890cabc12c5408655c09629e432ad04b) else (if b < 140 then 0x15e2195e0258ae90caec12c570865740962b6432b904b15a2195c0258ac90cadc12c5608656c0962ae432b504b else (if b < 141 then 0x166219620258b290cb0c12c590865840962c6432c104b162219600258b090cafc12c5808657c0962be432bd04b else 0x15a221660258ac910b2c12c560885940962ae442c904b156221640258aa910b1c12c5a08658c0962ce432c504b))) else (if b < 144 then (if b < 143 then 0x1622216a0258b0910b4c12c580885a40962be442d104b15e221680258ae910b3c12c5708859c0962b6442cd04b else 0x16a2216e0258b4910b6c12c5a0885b40962ce442d904b1662216c0258b2910b5c12c590885ac0962c6442d504b) else (if b < 145 then 0x162229720258b0914b8c12c5c0885c40962de442e104b16e221700258b6910b7c12c5b0885bc0962d6442dd04b else (if b < 146 then 0x16a229760258b4914bac12c5a08a5d40962ce452e904b166229740258b2914b9c12c5908a5cc0962c6452e504b else 0x1722297a0258b8914bcc12c5c08a5e40962de452f104b16e229780258b6914bbc12c5b08a5dc0962d6452ed04b)))))))) else (if b < 221 then (if b < 184 then (if b < 165 then (if b < 156 then (if b < 151 then (if b < 149 then (if b < 148 then 0x162231718260b0918b881305808c5c20982be462eb10215e231750810ae918bdc12c5d08a5ec0962e6452f504b else 0x16a231758260b4918ba81305a08c5d20982ce462e804c166231738260b2918b981305908c5ca0982c6462e404c) else (if b < 150 then 0x172231798260b8918bc81305c08c5e20982de462f004c16e231778260b6918bb81305b08c5da0982d6462ec04c else 0x17a2317d8260bc918be81305e08c5f20982ee462f804c1762317b8260ba918bd81305d08c5ea0982e6462f404c)) else (if b < 153 then (if b < 152 then 0x172239818260b891cc081306008c6020982fe4630004c17e2317f8260be918bf81305f08c5fa0982f6462fc04c else 0x17a239798818bc91cbc840c5e08e5e22062ee472f0103176239838260ba91cc181305d08e60a0982e64730404c) else (if b < 154 then 0x1822397d8818c091cbe840c6008e5f22062fe472f810317e2397b8818be91cbd840c5f08e5ea2062f6472f4103 else (if b < 155 then 0x172241818818b8920c0840c5c0906022062de4830010316e2417f8818b6920bf840c6108e5fa206306472fc103 else 0x17a241850268bc920c241345e09061009a2ee4830704d176241838818ba920c1840c5d09060a2062e648304103)))) else (if b < 160 then (if b < 158 then (if b < 157 then 0x182241890268c0920c441346009062009a2fe4830f04d17e241870268be920c341345f09061809a2f64830b04d else 0x18a2418d0268c4920c641346209063009a30e4831704d1862418b0268c2920c541346109062809a3064831304d) else (if b < 159 then 0x186249910268c2924c841346409064009a31e4831f04d18e2418f0268c6920c741346309063809a3164831b04d else 0x18e249950268c6924ca41346309265009a3164932704d18a249930268c4924c941346209264809a30e4932304d)) else (if b < 162 then (if b < 161 then 0x17e251990268be928cc41345f09466009a2f64a32f04d17a251970268bc928cb41346409265809a31e4932b04d else 0x1862519d0268c2928ce41346109467009a3064a33704d1822519b0268c0928cd41346009466809a2fe4a33304d) else (if b < 163 then 0x18e251a10268c6928d041346309468009a3164a33f04d18a2519f0268c4928cf41346209467809a30e4a33b04d else (if b < 164 then 0x196251988270ca928cc01386509465e09c3264a32e04e192251968270c8928cb01386409401909a31e4a34304d else 0x1922599c8270c892cce01386709466e09c3364a33604e19a2519a8270cc928cd01386609466609c32e4a33204e))))) else (if b < 174 then (if b < 169 then (if b < 167 then (if b < 166 then 0x19a259a08270cc92cd001386609667e09c32e4b33e04e1962599e8270ca92ccf01386509667609c3264b33a04e else 0x17e261a48270be930d201385f09868e09c2f64c34604e17a261a28270bc930d101386709668609c3364b34204e) else (if b < 168 then 0x186261a88270c2930d401386109869e09c3064c34e04e182261a68270c0930d301386009869609c2fe4c34a04e else 0x18e261a80820c6930d3c4106309869c2083164c34d10418a261a60820c4930032138620986a609c30e4c35204e)) else (if b < 171 then (if b < 170 then 0x196261a40278ca930d1c13c6509868c09e3264c34504f192260084820c8930d4c410640986a420831e4c351104 else 0x19e261a80278ce930d3c13c6709869c09e3364c34d04f19a261a60278cc930d2c13c6609869409e32e4c34904f) else (if b < 172 then 0x1a6261ac0278d2930d5c13c690986ac09e3464c35504f1a2261aa0278d0930d4c13c680986a409e33e4c35104f else (if b < 173 then 0x1ae261b00278d6930d7c13c6b0986bc09e3564c35d04f1aa261ae0278d4930d6c13c6a0986b409e34e4c35904f else 0x1a2269b40278d0934d9c13c6d0986cc09e3664c36504f1b2261b20278d8930d8c13c6c0986c409e35e4c36104f)))) else (if b < 179 then (if b < 176 then (if b < 175 then 0x1aa269b80278d4934dbc13c6a09a6dc09e34e4d36d04f1a6269b60278d2934dac13c6909a6d409e3464d36904f else 0x1b2269bc0278d8934ddc13c6c09a6ec09e35e4d37504f1ae269ba0278d6934dcc13c6b09a6e409e3564d37104f) else (if b < 177 then 0x1ba269c00278dc934dfc13c6e09a6fc09e36e4d37d04f1b6269be0278da934dec13c6d09a6f409e3664d37904f else (if b < 178 then 0x1b2271c40278d8938e1c13c6c09c70c09e35e4e38504f1ae271c20278d6938e0c13c6f09a70409e3764d38104f else 0x1ba271b08de8dc938d806f46e09c6be37a36e4e38d04f1b6271c60278da938e2c13c6d09c71409e3664e38904f))) else (if b < 181 then (if b < 180 then 0x1aa279b48de8d493cda06f47009c6ce37a37e4e3661bd1be271b28de8de938d906f46f09c6c637a3764e3621bd else 0x1b2279b88de8d893cdc06f46c09e6de37a35e4f36e1bd1ae279b68de8d693cdb06f46b09e6d637a3564f36a1bd) else (if b < 182 then 0x1ba279bc8de8dc93cde06f46e09e6ee37a36e4f3761bd1b6279ba8de8da93cdd06f46d09e6e637a3664f3721bd else (if b < 183 then 0x1c2279bd0830e093ce006f47009e6fe37a37e4f37e1bd1be279be8de8de93cdf06f46f09e6f637a3764f37a1bd else 0x1ca279c10830e493ce044187209e70020c38e4f37f1061c6279bf0830e293cdf44187109e6f820c3864f37b106)))))) else (if b < 202 then (if b < 193 then (if b < 188 then (if b < 186 then (if b < 185 then 0x1c2281c50830e0940e24418700a071020c37e503871061be281c30830de940e144187309e70820c3964f383106 else 0x1ca281c90830e4940e44418720a072020c38e5038f1061c6281c70830e2940e34418710a071820c3865038b106) else (if b < 187 then 0x1be289cd0830de944e64418740a073020c39e503971061ce281cb0830e6940e54418730a072820c39650393106 else 0x1c6289d10830e2944e84418710a274020c3865139f1061c2289cf0830e0944e74418700a273820c37e5139b106)) else (if b < 190 then (if b < 189 then 0x1ce289d50830e6944ea4418730a275020c396513a71061ca289d30830e4944e94418720a274820c38e513a3106 else 0x1d6289d90830ea944ec4418750a276020c3a6513af1061d2289d70830e8944eb4418740a275820c39e513ab106) else (if b < 191 then 0x1ce291dd0830e6948ee4418730a477020c396523b71061ca291db0830e4948ed4418760a276820c3ae513b3106 else (if b < 192 then 0x1d6291cc0df0ea948f04418750a478020c3a6523bf1061d2291df0830e8948ef4418740a477820c39e523bb106 else 0x1ca299d00df0e494ce7c6f8770a473c37c3b65239d1be1da291ce0df0ec948e6c6f8760a473437c3ae523991be)))) else (if b < 197 then (if b < 195 then (if b < 194 then 0x1d2299d40df0e894ce9c6f8740a674c37c39e533a51be1ce299d20df0e694ce8c6f8730a674437c396533a11be else 0x1da299db8838ec94ced841c760a676a20e3ae533b41071d6299d98838ea94cec841c750a676220e3a6533a91be) else (if b < 196 then 0x1e2299df8838f094cef841c780a677a20e3be533bc1071de299dd8838ee94cee841c770a677220e3b6533b8107 else 0x1da2a1e38838ec950f1841c760a878a20e3ae543c41071d62a1e18838ea950f0841c790a678220e3c6533c0107)) else (if b < 199 then (if b < 198 then 0x1e22a1e78838f0950f3841c780a879a20e3be543cc1071de2a1e58838ee950f2841c770a879220e3b6543c8107 else 0x1d62a9eb8838ea954f5841c7a0a87aa20e3ce543d41071e62a1e98838f2950f4841c790a87a220e3c6543d0107) else (if b < 200 then 0x1de2a9de0840ee954eec420770aa7ba20e3b6553dc1071da2a9ed8838ec954f6841c760aa7b220e3ae553d8107 else (if b < 201 then 0x1e62a9e20840f2954f0c420790aa7842103c6553c11081e22a9e00840f0954efc420780aa77c2103be553bd108 else 0x1ee2a9e60840f6954f2c4207b0aa7942103d6553c91081ea2a9e40840f4954f1c4207a0aa78c2103ce553c5108))))) else (if b < 211 then (if b < 206 then (if b < 204 then (if b < 203 then 0x1db2b1ea0840ed158f4c420764ac7a42103b0563d11081d72b1e80840eb158f3c4207c0aa79c2103de553cd108 else 0x1e32b1ee0840f1158f6c420784ac7b42103c0563d91081df2b1ec0840ef158f5c420774ac7ac2103b8563d5108) else (if b < 205 then 0x1eb2b1f20840f5158f8c4207a4ac7c42103d0563e11081e72b1f00840f3158f7c420794ac7bc2103c8563dd108 else 0x1f32b1f60840f9158fac4207c4ac7d42103e0563e91081ef2b1f40840f7158f9c4207b4ac7cc2103d8563e5108)) else (if b < 208 then (if b < 207 then 0x1fb2b1fa0840fd158fcc4207e4ac7e42103f0563f11081f72b1f80840fb158fbc4207d4ac7dc2103e8563ed108 else 0x1eb2b9fe0840f515cfec4207a4ae7f42103d0573f91081e72b9fc0840ff158fdc4207f4ac7ec2103f8563f5108) else (if b < 209 then 0x1f32ba020840f915d00c4207c4ae8042103e0574011081ef2ba000840f715cffc4207b4ae7fc2103d8573fd108 else (if b < 210 then 0x1fb2ba060840fd15d02c4207e4ae8142103f0574091081f72ba040840fb15d01c4207d4ae80c2103e857405108 else 0x2032ba0a08410115d04c420804ae824210400574111081ff2ba080840ff15d03c4207f4ae81c2103f85740d108)))) else (if b < 216 then (if b < 213 then (if b < 212 then 0x1ff2c20e08410515d06c420824ae834210410574191082072ba0c08410315d05c420814ae82c21040857415108 else 0x2072c21208410316108c420814b0844210408584211082032c21008410116107c420804b083c2104005841d108) else (if b < 214 then 0x1f32ca048848f91650204247c4b282a37e3e0594291081ef2ca1408410516109c420824b084c21041058425108 else (if b < 215 then 0x1fb2ca088848fd1650404247e4b281e2123f05940e1091f72ca068848fb1650304247d4b28162123e85940a109 else 0x2032ca0c884901165060424804b282e212400594161091ff2ca0a8848ff1650504247f4b28262123f859412109))) else (if b < 218 then (if b < 217 then 0x20b2ca10884905165080424824b283e2124105941e1092072ca0e884903165070424814b28362124085941a109 else 0x2132ca148849091650a0424844b284e2124205942610920f2ca12884907165090424834b284621241859422109) else (if b < 219 then 0x20f2d21888490d1650c0424864b285e2124305942e1092172ca1688490b1650b0424854b28562124285942a109 else (if b < 220 then 0x2172d21c88490b1690e0424854b486e2124285a4361092132d21a8849091690d0424844b48662124205a432109 else 0x2072da2088490316d100424814b687e2124085b43e1092032da1e88490d1690f0424864b48762124305a43a109))))))) else (if b < 258 then (if b < 239 then (if b < 230 then (if b < 225 then (if b < 223 then (if b < 222 then 0x20f2da130e010716d094700834b68483804185b4231c020b2da110e010516d084700824b68403804105b41f1c0 else 0x2172da170e010b16d0b4700854b68583804285b42b1c02132da150e010916d0a4700844b68503804205b4271c0) else (if b < 224 then 0x21f2da1b0e010f16d0d4700874b68683804385b4331c021b2da190e010d16d0c4700864b68603804305b42f1c0 else 0x2132e21f0e011316d0f4700894b68783804485b43b1c02232da1d0e011116d0e4700884b68703804405b4371c0)) else (if b < 227 then (if b < 226 then 0x21b2e22308510d171114428864b88882144305c44310a2172e22108510b171104700854b88803804285c43f1c0 else 0x2232e227085111171134428884b88982144405c44b10a21f2e22508510f171124428874b88902144385c44710a) else (if b < 228 then 0x22b2e22b0851151711544288a4b88a82144505c45310a2272e229085113171144428894b88a02144485c44f10a else (if b < 229 then 0x2232ea2f085111175174428884ba8b82144405d45b10a21f2ea2d0851171711644288b4b88b02144585c45710a else 0x22b2ea330851151751944288a4ba8c82144505d46310a2272ea31085113175184428894ba8c02144485d45f10a)))) else (if b < 234 then (if b < 232 then (if b < 231 then 0x21f2f2370851191751b44288c4ba8d82144605d46b10a22f2ea350851171751a44288b4ba8d02144585d46710a else 0x2272f23b0851131791d4428894bc8e82144485e47310a2232f2390851111791c4428884bc8e02144405e46f10a) else (if b < 233 then 0x22f2f23f0851171791f44288b4bc8f82144585e47b10a22b2f23d0851151791e44288a4bc8f02144505e47710a else 0x2372f24308511b1792144288d4bc9082144685e48310a2332f2410851191792044288c4bc9002144605e47f10a)) else (if b < 236 then (if b < 235 then 0x2272fa3588591317d1a842c894be8d22164485f46810b2232fa4508511d1792244288e4bc9102144705e48710a else 0x22f2fa3988591717d1c842c8b4be8e22164585f47010b22b2fa3788591517d1b842c8a4be8da2164505f46c10b) else (if b < 237 then 0x2372fa3d88591b17d1e842c8d4be8f22164685f47810b2332fa3b88591917d1d842c8c4be8ea2164605f47410b else (if b < 238 then 0x23f2fa4188591f17d20842c8f4be9022164785f48010b23b2fa3f88591d17d1f842c8e4be8fa2164705f47c10b else 0x2333024588592317d22842c914be9122164885f48810b2432fa4388592117d21842c904be90a2164805f48410b))))) else (if b < 248 then (if b < 243 then (if b < 241 then (if b < 240 then 0x23b3024988591d18124842c8e4c09222164706049010b2373024788591b18123842c8d4c091a2164686048c10b else 0x2433024d88592118126842c904c09322164806049810b23f3024b88591f18125842c8f4c092a2164786049410b) else (if b < 242 then 0x24b3025188592518128842c924c0942216490604a010b2473024f88592318127842c914c093a2164886049c10b else 0x24330a558859211852a842c904c2952216480614a810b23f30a5388592718129842c934c094a216498604a410b)) else (if b < 245 then (if b < 244 then 0x24b30a528e0925185290704924c2946382490614a21c124730a508e09231852b842c914c295a216488614ac10b else 0x2373124c08612918525c430944c292c2184a0614aa1c124f30a548e09271852a0704934c294e382498614a61c1) else (if b < 246 then 0x23f3125008611f18927c4308f4c493c2184786249d10c23b3124e08611d18926c4308e4c49342184706249910c else (if b < 247 then 0x2473125408612318929c430914c494c218488624a510c2433125208612118928c430904c4944218480624a110c else 0x24f312580861271892bc430934c495c218498624ad10c24b312560861251892ac430924c4954218490624a910c)))) else (if b < 253 then (if b < 250 then (if b < 249 then 0x2573125c08612b1892dc430954c496c2184a8624b510c2533125a0861291892cc430944c49642184a0624b110c else 0x2603126008612f1892fc430974c497c2184b8624bd10c25b3125e08612d1892ec430964c49742184b0624b910c) else (if b < 251 then 0x25731a6408612b18d31c430954c698c2184a8634c510c2633126208613118930c430984c49842184c0624c110c else (if b < 252 then 0x25f31a6808612f18d33c430974c699c2184b8634cd10c25b31a6608612d18d32c430964c69942184b0634c910c else 0x26731a6c08613318d35c430994c69ac2184c8634d510c26331a6a08613118d34c430984c69a42184c0634d110c))) else (if b < 255 then (if b < 254 then 0x25b3227008612d19137c430964c89bc2184b0644dd10c2573226e08612b19136c430954c89b42184a8644d910c else 0x2633227408613119139c430984c89cc2184c0644e510c25f3227208612f19138c430974c89c42184b8644e110c) else (if b < 256 then 0x26c322780861351913bc4309a4c89dc2184d0644ed10c267322760861331913ac430994c89d42184c8644e910c else (if b < 257 then 0x26332a558e19311952a870c984ca9ec2184c0654f510c26f3227a0861371913cc4309b4c89e42184d8644f110c else 0x26b32a598e19351952c870c9a4ca9623864d0654b01c326732a578e19331952b870c994ca95a3864c8654ac1c3)))))) else (if b < 276 then (if b < 267 then (if b < 262 then (if b < 260 then (if b < 259 then 0x27332a5d8e19391952e870c9c4ca9723864e0654b81c326f32a5b8e19371952d870c9b4ca96a3864d8654b41c3 else 0x263332618e193119930870c984cc9823864c0664c01c325f3325f8e192f1992f870c974cc97a3864b8664bc1c3) else (if b < 261 then 0x26b332658e193519932870c9a4cc9923864d0664c81c3267332638e193319931870c994cc98a3864c8664c41c3 else 0x273332698e193919934870c9c4cc9a23864e0664d01c326f332678e193719933870c9b4cc99a3864d8664cc1c3)) else (if b < 264 then (if b < 263 then 0x27b3326d8e193d19936870c9e4cc9b23864f0664d81c32773326b8e193b19935870c9d4cc9aa3864e8664d41c3 else 0x27733a718e193b19d38870c9d4ce9c23864e8674e01c327f3326f8e193f19937870c9f4cc9ba3864f8664dc1c3) else (if b < 265 then 0x27f33a758e193f19d3a870c9f4ce9d23864f8674e81c327b33a738e193d19d39870c9e4ce9ca3864f0674e41c3 else (if b < 266 then 0x266342798e19329a13c870c990d09e23864c6684f01c3262342778e19309a13b870c980d09da3864be684ec1c3 else 0x26e3427d8e19369a13e870c9b0d09f23864d6684f81c326a3427b8e19349a13d870c9a0d09ea3864ce684f41c3)))) else (if b < 271 then (if b < 269 then (if b < 268 then 0x276342818e193a9a140870c9d0d0a023864e6685001c32723427f8e19389a13f870c9c0d09fa3864de684fc1c3 else 0x27e342858e193e9a142870c9f0d0a123864f6685081c327a342838e193c9a141870c9e0d0a0a3864ee685041c3) else (if b < 270 then 0x286342898e19429a144870ca10d0a22386506685101c3282342878e19409a143870ca00d0a1a3864fe6850c1c3 else 0x28e3428d8e19469a146870ca30d0a32386516685181c328a3428b8e19449a145870ca20d0a2a38650e685141c3)) else (if b < 273 then (if b < 272 then 0x28a34a918e19449a548870ca50d0a42386526685201c32923428f8e19489a147870ca40d0a3a38651e6851c1c3 else 0x29234a958e19489a54a870ca40d2a5238651e695281c328e34a938e19469a549870ca30d2a4a386516695241c3) else (if b < 274 then 0x282352998e19409a94c870ca00d4a623864fe6a5301c327e352978e193e9a94b870ca50d2a5a3865266952c1c3 else (if b < 275 then 0x28a3529d8e19449a94e870ca20d4a7238650e6a5381c32863529b8e19429a94d870ca10d4a6a3865066a5341c3 else 0x292352890e21489a9444710a40d4a2038851e6a50f1c428e3529f8e19469a94f870ca30d4a7a3865166a53c1c3))))) else (if b < 285 then (if b < 280 then (if b < 278 then (if b < 277 then 0x29a3528d0e214c9a9464710a60d4a3038852e6a5171c42963528b0e214a9a9454710a50d4a283885266a5131c4 else 0x28935a910e21441ad484710a80d4a4038853e6a51f1c429e3528f0e214e9a9474710a70d4a383885366a51b1c4) else (if b < 279 then 0x29135a950e21481ad4a4710a3cd6a5038851c6b5271c428d35a930e21461ad494710a2cd6a483885146b5231c4 else 0x29935a990e214c1ad4c4710a5cd6a6038852c6b52f1c429535a970e214a1ad4b4710a4cd6a583885246b52b1c4)) else (if b < 282 then (if b < 281 then 0x2a135a9d0e21501ad4e4710a7cd6a7038853c6b5371c429d35a9b0e214e1ad4d4710a6cd6a683885346b5331c4 else 0x2a935aa10e21541ad504710a9cd6a8038854c6b53f1c42a535a9f0e21521ad4f4710a8cd6a783885446b53b1c4) else (if b < 283 then 0x2a1362a50e21501b1524710a7cd8a9038853c6c5471c42ad35aa30e21561ad514710aacd6a883885546b5431c4 else (if b < 284 then 0x2a9362a90e21541b1544710a9cd8aa038854c6c54f1c42a5362a70e21521b1534710a8cd8a983885446c54b1c4 else 0x2b1362ad0e21581b1564710abcd8ab038855c6c5571c42ad362ab0e21561b1554710aacd8aa83885546c5531c4)))) else (if b < 290 then (if b < 287 then (if b < 286 then 0x2a536ab10e21521b5584710a8cdaac03885446d55f1c42a136aaf0e21501b5574710a7cdaab838853c6d55b1c4 else 0x2ad36a9c8e29561b54e0714aacdaad03885546d5671c42a936ab30e21541b5594710a9cdaac838854c6d5631c4) else (if b < 288 then 0x2b536aa08e295a1b5500714accdaa7e38a5646d53e1c52b136a9e8e29581b54f0714abcdaa7638a55c6d53a1c5 else (if b < 289 then 0x2ad372a48e29561b9520714aacdca8e38a5546e5461c52b936aa28e295c1b5510714adcdaa8638a56c6d5421c5 else 0x2b5372a88e295a1b9540714accdca9e38a5646e54e1c52b1372a68e29581b9530714abcdca9638a55c6e54a1c5))) else (if b < 292 then (if b < 291 then 0x2bd372ac8e295e1b9560714aecdcaae38a5746e5561c52b9372aa8e295c1b9550714adcdcaa638a56c6e5521c5 else 0x2b137ab08e29581bd580714abcdeabe38a55c6f55e1c52ad37aae8e29561bd570714aacdeab638a5546f55a1c5) else (if b < 293 then 0x2b937ab48e295c1bd5a0714adcdeace38a56c6f5661c52b537ab28e295a1bd590714accdeac638a5646f5621c5 else (if b < 294 then 0x2c137ab88e29601bd5c0714afcdeade38a57c6f56e1c52bd37ab68e295e1bd5b0714aecdead638a5746f56a1c5 else 0x15c1c15e0714adce0aee38a56c705761c52c537aba8e29621bd5d0714b0cdeae638a5846f5721c5)))))))))) (M)
def table (M:ℕ):PairRow:=if M<141 then pair M (lowCode M) else
 let r:=row 2 M (highCode (M-141))
 ⟨r,r⟩
end C3.CC.PackedCensus
namespace C3.CC.Census
open C3.CT
def chunk0 (j:ℕ):PairRow:=PackedCensus.table (0+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0:Y12 100 (fun j=>(chunk0 j).valid (0+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk1 (j:ℕ):PairRow:=PackedCensus.table (100+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1:Y12 100 (fun j=>(chunk1 j).valid (100+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk2 (j:ℕ):PairRow:=PackedCensus.table (200+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked2:Y12 100 (fun j=>(chunk2 j).valid (200+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk3 (j:ℕ):PairRow:=PackedCensus.table (300+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked3:Y12 100 (fun j=>(chunk3 j).valid (300+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk4 (j:ℕ):PairRow:=PackedCensus.table (400+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked4:Y12 100 (fun j=>(chunk4 j).valid (400+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk5 (j:ℕ):PairRow:=PackedCensus.table (500+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked5:Y12 100 (fun j=>(chunk5 j).valid (500+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk6 (j:ℕ):PairRow:=PackedCensus.table (600+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked6:Y12 100 (fun j=>(chunk6 j).valid (600+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk7 (j:ℕ):PairRow:=PackedCensus.table (700+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked7:Y12 100 (fun j=>(chunk7 j).valid (700+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk8 (j:ℕ):PairRow:=PackedCensus.table (800+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked8:Y12 100 (fun j=>(chunk8 j).valid (800+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk9 (j:ℕ):PairRow:=PackedCensus.table (900+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked9:Y12 100 (fun j=>(chunk9 j).valid (900+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk10 (j:ℕ):PairRow:=PackedCensus.table (1000+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked10:Y12 100 (fun j=>(chunk10 j).valid (1000+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk11 (j:ℕ):PairRow:=PackedCensus.table (1100+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked11:Y12 100 (fun j=>(chunk11 j).valid (1100+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk12 (j:ℕ):PairRow:=PackedCensus.table (1200+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked12:Y12 100 (fun j=>(chunk12 j).valid (1200+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk13 (j:ℕ):PairRow:=PackedCensus.table (1300+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked13:Y12 100 (fun j=>(chunk13 j).valid (1300+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk14 (j:ℕ):PairRow:=PackedCensus.table (1400+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked14:Y12 100 (fun j=>(chunk14 j).valid (1400+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk15 (j:ℕ):PairRow:=PackedCensus.table (1500+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked15:Y12 100 (fun j=>(chunk15 j).valid (1500+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk16 (j:ℕ):PairRow:=PackedCensus.table (1600+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked16:Y12 100 (fun j=>(chunk16 j).valid (1600+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk17 (j:ℕ):PairRow:=PackedCensus.table (1700+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked17:Y12 100 (fun j=>(chunk17 j).valid (1700+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk18 (j:ℕ):PairRow:=PackedCensus.table (1800+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked18:Y12 100 (fun j=>(chunk18 j).valid (1800+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk19 (j:ℕ):PairRow:=PackedCensus.table (1900+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked19:Y12 100 (fun j=>(chunk19 j).valid (1900+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk20 (j:ℕ):PairRow:=PackedCensus.table (2000+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked20:Y12 100 (fun j=>(chunk20 j).valid (2000+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk21 (j:ℕ):PairRow:=PackedCensus.table (2100+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked21:Y12 100 (fun j=>(chunk21 j).valid (2100+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk22 (j:ℕ):PairRow:=PackedCensus.table (2200+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked22:Y12 100 (fun j=>(chunk22 j).valid (2200+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk23 (j:ℕ):PairRow:=PackedCensus.table (2300+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked23:Y12 100 (fun j=>(chunk23 j).valid (2300+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def chunk24 (j:ℕ):PairRow:=PackedCensus.table (2400+j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked24:Y12 100 (fun j=>(chunk24 j).valid (2400+j))=true:=by decide
end C3.CC.Census
namespace C3.CC.Census
open C3.CT
def select (i:Fin 25):ℕ→ PairRow:=![chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,chunk15,chunk16,chunk17,chunk18,chunk19,chunk20,chunk21,chunk22,chunk23,chunk24] i
theorem z236 (i:Fin 25):
  Y12 100 (fun j=>(select i j).valid (100*i.val+j))=true:=by
 fin_cases i
 ·exact checked0
 ·exact checked1
 ·exact checked2
 ·exact checked3
 ·exact checked4
 ·exact checked5
 ·exact checked6
 ·exact checked7
 ·exact checked8
 ·exact checked9
 ·exact checked10
 ·exact checked11
 ·exact checked12
 ·exact checked13
 ·exact checked14
 ·exact checked15
 ·exact checked16
 ·exact checked17
 ·exact checked18
 ·exact checked19
 ·exact checked20
 ·exact checked21
 ·exact checked22
 ·exact checked23
 ·exact checked24
def table (n:Fin 2500):PairRow:=select ⟨n.val/100,by have hn:=n.isLt;omega⟩ (n.val%100)
theorem z237 (n:Fin 2500):(table n).valid n.val=true:=by
 let k:Fin 25:=⟨n.val/100,by have hn:=n.isLt;omega⟩
 have hj:n.val%100<100:=Nat.mod_lt _ (by decide)
 have hc:=z204 (z236 k) (n.val%100) hj
 have he:100*k.val+n.val%100=n.val:=by dsimp[k];omega
 rw [he] at hc
 exact hc
theorem ordinary (n:Fin 2500)(m:ℕ)(hn:3≤ n.val)(hm:m≤ n.val):
  Known n.val m 0∨Available 0 n.val m:=
 PairRow.z234 (z237 n) hn hm
theorem four (n:Fin 2500)(m:ℕ)(hn:1≤ n.val)(hm:m≤ n.val+1):
  Known (n.val+1) m 1∨(m< n.val+1∧Available 2 n.val m)∨
   (0< m∧Available 2 n.val (m-1)):=
 PairRow.z235 (z237 n) hn hm
end C3.CC.Census
namespace C3.SmallThreshold
open C3.TC C3.G
def seed0_0:Code:=(.seven (.seven (.base (24:Fin 27))))
def seed0_1:Code:=(.five (.five (.five (.base (10:Fin 27)))))
def seed0_2:Code:=(.five (.five (.five (.base (12:Fin 27)))))
def seed0_3:Code:=(.seven (.five (.five (.base (10:Fin 27)))))
def seed0_4:Code:=(.five (.five (.five (.base (18:Fin 27)))))
def seed0_5:Code:=(.five (.five (.five (.base (22:Fin 27)))))
def seed0_6:Code:=(.seven (.five (.five (.base (18:Fin 27)))))
def seed0_7:Code:=(.seven (.five (.five (.base (22:Fin 27)))))
def seed0_8:Code:=(.seven (.seven (.five (.base (18:Fin 27)))))
def seed0_9:Code:=(.seven (.seven (.five (.base (22:Fin 27)))))
theorem z238 (M:ℕ)(hlo:2500≤ M)(hhi:M≤12500):
  ∃c:Code,c.size%2=0∧400≤ M-c.size∧
   100*(M-c.size)+8000≤99*c.ngap∧15*c.size≤8*M:=by
 by_cases h0:M≤2965
 ·refine ⟨seed0_0,by decide,?_,?_,?_⟩
  ·change 400≤ M-1274;omega
  ·change 100*(M-1274)+8000≤99*1789;omega
  ·change 15*1274≤8*M;omega
 by_cases h1:M≤3338
 ·refine ⟨seed0_1,by decide,?_,?_,?_⟩
  ·change 400≤ M-1500;omega
  ·change 100*(M-1500)+8000≤99*1938;omega
  ·change 15*1500≤8*M;omega
 by_cases h2:M≤3959
 ·refine ⟨seed0_2,by decide,?_,?_,?_⟩
  ·change 400≤ M-1750;omega
  ·change 100*(M-1750)+8000≤99*2313;omega
  ·change 15*1750≤8*M;omega
 by_cases h3:M≤4705
 ·refine ⟨seed0_3,by decide,?_,?_,?_⟩
  ·change 400≤ M-2100;omega
  ·change 100*(M-2100)+8000≤99*2713;omega
  ·change 15*2100≤8*M;omega
 by_cases h4:M≤5823
 ·refine ⟨seed0_4,by decide,?_,?_,?_⟩
  ·change 400≤ M-2500;omega
  ·change 100*(M-2500)+8000≤99*3438;omega
  ·change 15*2500≤8*M;omega
 by_cases h5:M≤7066
 ·refine ⟨seed0_5,by decide,?_,?_,?_⟩
  ·change 400≤ M-3000;omega
  ·change 100*(M-3000)+8000≤99*4188;omega
  ·change 15*3000≤8*M;omega
 by_cases h6:M≤8184
 ·refine ⟨seed0_6,by decide,?_,?_,?_⟩
  ·change 400≤ M-3500;omega
  ·change 100*(M-3500)+8000≤99*4813;omega
  ·change 15*3500≤8*M;omega
 by_cases h7:M≤9924
 ·refine ⟨seed0_7,by decide,?_,?_,?_⟩
  ·change 400≤ M-4200;omega
  ·change 100*(M-4200)+8000≤99*5863;omega
  ·change 15*4200≤8*M;omega
 by_cases h8:M≤11490
 ·refine ⟨seed0_8,by decide,?_,?_,?_⟩
  ·change 400≤ M-4900;omega
  ·change 100*(M-4900)+8000≤99*6738;omega
  ·change 15*4900≤8*M;omega
 refine ⟨seed0_9,by decide,?_,?_,?_⟩
 ·change 400≤ M-5880;omega
 ·change 100*(M-5880)+8000≤99*8208;omega
 ·change 15*5880≤8*M;omega
def seed1_0:Code:=(.seven (.seven (.base (23:Fin 27))))
def seed1_1:Code:=(.five (.five (.five (.base (9:Fin 27)))))
def seed1_2:Code:=(.seven (.five (.five (.base (7:Fin 27)))))
def seed1_3:Code:=(.five (.five (.five (.base (11:Fin 27)))))
def seed1_4:Code:=(.five (.five (.five (.base (13:Fin 27)))))
def seed1_5:Code:=(.five (.five (.five (.base (15:Fin 27)))))
def seed1_6:Code:=(.five (.five (.five (.base (17:Fin 27)))))
def seed1_7:Code:=(.five (.five (.five (.base (21:Fin 27)))))
def seed1_8:Code:=(.seven (.five (.five (.base (17:Fin 27)))))
def seed1_9:Code:=(.seven (.five (.five (.base (21:Fin 27)))))
def seed1_10:Code:=(.seven (.seven (.five (.base (17:Fin 27)))))
def seed1_11:Code:=(.seven (.seven (.five (.base (21:Fin 27)))))
theorem z239 (M:ℕ)(hlo:2500≤ M)(hhi:M≤12500):
  ∃c:Code,c.size%2=1∧400≤ M-c.size∧
   100*(M-c.size)+8000≤99*c.ngap∧15*c.size≤8*M:=by
 by_cases h0:M≤2819
 ·refine ⟨seed1_0,by decide,?_,?_,?_⟩
  ·change 400≤ M-1225;omega
  ·change 100*(M-1225)+8000≤99*1691;omega
  ·change 15*1225≤8*M;omega
 by_cases h1:M≤2966
 ·refine ⟨seed1_1,by decide,?_,?_,?_⟩
  ·change 400≤ M-1375;omega
  ·change 100*(M-1375)+8000≤99*1688;omega
  ·change 15*1375≤8*M;omega
 by_cases h2:M≤3314
 ·refine ⟨seed1_2,by decide,?_,?_,?_⟩
  ·change 400≤ M-1575;omega
  ·change 100*(M-1575)+8000≤99*1838;omega
  ·change 15*1575≤8*M;omega
 by_cases h3:M≤3587
 ·refine ⟨seed1_3,by decide,?_,?_,?_⟩
  ·change 400≤ M-1625;omega
  ·change 100*(M-1625)+8000≤99*2063;omega
  ·change 15*1625≤8*M;omega
 by_cases h4:M≤4208
 ·refine ⟨seed1_4,by decide,?_,?_,?_⟩
  ·change 400≤ M-1875;omega
  ·change 100*(M-1875)+8000≤99*2438;omega
  ·change 15*1875≤8*M;omega
 by_cases h5:M≤4829
 ·refine ⟨seed1_5,by decide,?_,?_,?_⟩
  ·change 400≤ M-2125;omega
  ·change 100*(M-2125)+8000≤99*2813;omega
  ·change 15*2125≤8*M;omega
 by_cases h6:M≤5451
 ·refine ⟨seed1_6,by decide,?_,?_,?_⟩
  ·change 400≤ M-2375;omega
  ·change 100*(M-2375)+8000≤99*3188;omega
  ·change 15*2375≤8*M;omega
 by_cases h7:M≤6693
 ·refine ⟨seed1_7,by decide,?_,?_,?_⟩
  ·change 400≤ M-2875;omega
  ·change 100*(M-2875)+8000≤99*3938;omega
  ·change 15*2875≤8*M;omega
 by_cases h8:M≤7663
 ·refine ⟨seed1_8,by decide,?_,?_,?_⟩
  ·change 400≤ M-3325;omega
  ·change 100*(M-3325)+8000≤99*4463;omega
  ·change 15*3325≤8*M;omega
 by_cases h9:M≤9402
 ·refine ⟨seed1_9,by decide,?_,?_,?_⟩
  ·change 400≤ M-4025;omega
  ·change 100*(M-4025)+8000≤99*5513;omega
  ·change 15*4025≤8*M;omega
 by_cases h10:M≤10760
 ·refine ⟨seed1_10,by decide,?_,?_,?_⟩
  ·change 400≤ M-4655;omega
  ·change 100*(M-4655)+8000≤99*6248;omega
  ·change 15*4655≤8*M;omega
 refine ⟨seed1_11,by decide,?_,?_,?_⟩
 ·change 400≤ M-5635;omega
 ·change 100*(M-5635)+8000≤99*7718;omega
 ·change 15*5635≤8*M;omega
theorem z240 (M:ℕ):2500≤ M→∀p:ℕ,p<2→
  ∃c:Code,c.size%2=p∧400≤ M-c.size∧
   100*(M-c.size)+8000≤99*c.ngap∧15*c.size≤8*M:=by
 induction M using Nat.strong_induction_on with
 | h M ih=>
  intro hM p hp
  by_cases hsmall:M≤12500
  ·have hc:p=0∨p=1:=by omega
   rcases hc with rfl|rfl
   ·exact z238 M hM hsmall
   ·exact z239 M hM hsmall
  let m:=M/5
  have hm:2500≤ m∧m< M:=by dsimp[m];omega
  obtain ⟨c,hpar,hR,hbudget,hcut⟩:=ih m hm.2 hm.1 p hp
  have hG:=c.geometry.2.2.1
  refine ⟨.five c,?_,?_,?_,?_⟩
  all_goals simp only[Code.size,Code.ngap]
  all_goals dsimp[m] at*
  all_goals omega
theorem z241 (M:ℕ)(hM:2500≤ M):
  ∃k a b e:ℕ,e<2∧(12*k+24)+a+b+e=M∧a%2=0∧b%2=0∧400≤ a∧400≤ b∧
   100*a+8000≤99*(8*k+16)∧100*b+8000≤99*(8*k+16)∧15*(12*k+24)≤7*M:=by
 let n:=7*M/180
 let k:=n-2
 let q:=12*k+24
 let R:=M-q
 let e:=R%2
 let a:=2*(R/4)
 let b:=R-e-a
 refine ⟨k,a,b,e,?_⟩
 dsimp[n,k,q,R,e,a,b]
 omega
theorem z242 (M:ℕ)(hM:2500≤ M):
  ∃k:ℕ,15*(12*k+24)≤7*M∧Y35 2 (8*k+16) (8*k+16) (M-(12*k+24)):=by
 obtain ⟨k,a,b,e,he,hs,ha,hb,ha4,hb4,haG,hbG,hcut⟩:=z241 M hM
 have pa:=z165 a ha ha4 (8*k+16) haG
 have pb:=z165 b hb hb4 (8*k+16) hbG
 refine ⟨k,hcut,Or.inl ?_⟩
 have hc:e=0∨e=1:=by omega
 rcases hc with rfl|rfl
 ·exact ⟨a,b,by omega,pa.weaken (by decide),pb.weaken (by decide)⟩
 ·exact ⟨a+1,b,by omega,pa.z164,pb.weaken (by decide)⟩
theorem available (M m:ℕ)(hM:2500≤ M)(hm:m≤ M):C3.CC.Available 2 M m:=by
 obtain ⟨c,hpar,hR,hbudget,hcut⟩:=z240 M hM (M%2) (Nat.mod_lt _ (by decide))
 have he:(M-c.size)%2=0:=by omega
 by_cases hd:m≤ M-c.size
 ·have st:=z165 (M-c.size) he hR c.ngap hbudget
  have hp:Y35 2 c.pgap c.ngap (M-c.size):=by
   exact Or.inr ⟨0,M-c.size,by omega,Y34.nil (B:=0) c.pgap (by omega),st.weaken (by decide)⟩
  exact .dense c (by omega) hp
 ·obtain ⟨k,hq,plan⟩:=z242 M hM
  have hov:12*k+24≤ M-c.size:=by omega
  exact .sparse (.uniform k) (by change 12*k+24≤ m;omega) hm plan
end C3.SmallThreshold
namespace C3.G
theorem z243 {ks₁ ks₂:List ℕ} (hp:ks₁.Perm ks₂):
  ∃ e:Fin ks₁.length≃ Fin ks₂.length,∀ i,ks₂[e i]=ks₁[i]:=by
 induction hp with
 | nil=>
  exact ⟨Equiv.refl _,fun i=> Fin.elim0 i⟩
 | @cons x l₁ l₂ _ ih=>
  rcases ih with ⟨e,he⟩
  let e':Fin (x::l₁).length≃ Fin (x::l₂).length:=
   (finSuccEquiv l₁.length).trans
    ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm)
  refine ⟨e',fun i=> ?_⟩
  refine Fin.cases ?_ ?_ i
  ·simp [e']
  ·intro j
   simp only [e',Equiv.trans_apply,finSuccEquiv_succ,Equiv.optionCongr_apply,
    Option.map_some,finSuccEquiv_symm_some,Fin.getElem_fin,Fin.val_succ,
    List.getElem_cons_succ]
   exact he j
 | swap x y l=>
  let i0:Fin (y::x::l).length:=⟨0,by simp⟩
  let i1:Fin (y::x::l).length:=⟨1,by simp⟩
  let e:Fin (y::x::l).length≃ Fin (x::y::l).length:=
   Equiv.swap i0 i1
  refine ⟨e,fun i=> ?_⟩
  rcases i with ⟨n,hn⟩
  match n with
  | 0=>
   have h:(e ⟨0,hn⟩).1=1:=congrArg Fin.val (Equiv.swap_apply_left i0 i1)
   simp only [Fin.getElem_fin,h]; rfl
  | 1=>
   have h:(e ⟨1,hn⟩).1=0:=congrArg Fin.val (Equiv.swap_apply_right i0 i1)
   simp only [Fin.getElem_fin,h]; rfl
  | n+2=>
   have h0:(⟨n+2,hn⟩:Fin (y::x::l).length) ≠ i0:=by
    intro h; have:=congrArg Fin.val h; simp [i0] at this
   have h1:(⟨n+2,hn⟩:Fin (y::x::l).length) ≠ i1:=by
    intro h; have:=congrArg Fin.val h; simp [i1] at this
   have h:(e ⟨n+2,hn⟩).1=n+2:=congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
   simp only [Fin.getElem_fin,h]; rfl
 | trans _ _ ih₁ ih₂=>
  rcases ih₁ with ⟨e₁,he₁⟩
  rcases ih₂ with ⟨e₂,he₂⟩
  exact ⟨e₁.trans e₂,fun i=> by simp [he₂,he₁]⟩
open C3.B
theorem Y36.perm {ks ls:List ℕ} {P Q:ℕ} (hs:Y36 ks P Q) (hp:ks.Perm ls):Y36 ls P Q:=by
 obtain ⟨N,e,hi,hpos,hneg⟩:=hs
 obtain ⟨a,ha⟩:=z243 hp
 let hlen:∀i,Y22 ks i=Y22 ls (a i):=fun i=>(ha i).symm
 let b:=Y28 (Y22 ks) (Y22 ls) a hlen
 let f:=b.symm.trans e
 have hb:∀v,b.symm (step v)=step (b.symm v):=z139 _ _ a hlen
 have hd:∀v,diff f v=diff e (b.symm v):=by
  intro v
  simp only [diff,f,Equiv.trans_apply,hb]
 refine ⟨N,f,?_,?_,?_⟩
 ·intro v w he
  apply b.symm.injective
  apply hi
  simpa only [hd] using he
 ·intro v;simpa only [hd] using hpos (b.symm v)
 ·intro v;simpa only [hd] using hneg (b.symm v)
def canonical (Hs:List ℕ) (t:ℕ):List ℕ:=Hs.map (fun h=>5+2*h)++List.replicate t 3
theorem z244 (Hs:List ℕ)(t:ℕ):(canonical Hs t).length=Hs.length+t:=by simp[canonical]
theorem odd_word (ks:List ℕ) (hk:∀k∈ks,3≤ k∧k%2=1):
  ∃Hs:List ℕ,∃t:ℕ,(canonical Hs t).Perm ks:=by
 induction ks with
 | nil=>exact ⟨[],0,by simp[canonical]⟩
 | cons k ks ih=>
  have hkk:=hk k (by simp)
  have htail:∀j∈ks,3≤ j∧j%2=1:=by intro j hj;exact hk j (by simp[hj])
  obtain ⟨Hs,t,hp⟩:=ih htail
  by_cases hk3:k=3
  ·subst k
   refine ⟨Hs,t+1,?_⟩
   have hmove:(Hs.map (fun h=>5+2*h)++3::List.replicate t 3).Perm (3::canonical Hs t):=by
    have hc:(Hs.map (fun h=>5+2*h)++[3]).Perm ([3]++Hs.map (fun h=>5+2*h)):=List.perm_append_comm
    simpa only [canonical,List.append_assoc,List.singleton_append,List.append_nil,List.cons_append,List.nil_append] using
     hc.append_right (List.replicate t 3)
   have hout:=hmove.trans (hp.cons 3)
   simpa only [canonical,List.replicate_succ] using hout
  ·have hk5:5≤ k:=by omega
   let h:=(k-5)/2
   have he:5+2*h=k:=by dsimp[h];omega
   refine ⟨h::Hs,t,?_⟩
   change ((5+2*h)::canonical Hs t).Perm (k::ks)
   rw [he]
   exact hp.cons k
theorem z245 (ks:List ℕ) (hk:∀k∈ks,3≤ k∧k%2=1):
  ∃Hs:List ℕ,∃t:ℕ,Hs.Pairwise (·≥·)∧(canonical Hs t).Perm ks∧Hs.length+t=ks.length:=by
 obtain ⟨Hs,t,hp⟩:=odd_word ks hk
 let out:=Hs.mergeSort (fun a b=>decide (a≥ b))
 have hsort:out.Pairwise (·≥·):=List.pairwise_mergeSort' (r:=fun a b:ℕ=>a≥ b) Hs
 have hperm:out.Perm Hs:=List.mergeSort_perm _ _
 have hc:(canonical out t).Perm ks:=
  ((hperm.map (fun h=>5+2*h)).append_right (List.replicate t 3)).trans hp
 exact ⟨out,t,hsort,hc,by simpa only[z244] using hc.length_eq⟩
def heights (Hs:List ℕ):Fin Hs.length→ℕ:=fun i=>Hs[i.val]'i.isLt
theorem z246 {Hs:List ℕ} (hh:Hs.Pairwise (·≥·)):
  ∀i j:Fin Hs.length,i.val≤ j.val→ heights Hs j≤ heights Hs i:=by
 intro i j hij
 by_cases heq:i.val=j.val
 ·have heq':i=j:=Fin.ext heq;subst j;exact le_refl _
 ·have hlt:i.val< j.val:=by omega
  have hp:=hh.rel_get_of_lt (a:=i) (b:=j) hlt
  simpa only[heights,List.get_eq_getElem] using hp
theorem z247 (Hs:List ℕ):List.ofFn (heights Hs)=Hs:=List.ofFn_getElem
end C3.G
namespace C3.G.KF
open C3.B
def profile (m t e:ℕ):Fin (m+(t+e))→ℕ:=
 Fin.append (fun _:Fin m=>5) (Fin.append (fun _:Fin t=>3) (fun _:Fin e=>4))
theorem z248 {m t e N:ℕ} (hs:EitherState (profile m t e) N m)
  (H:Fin m→ℕ) (hH:∀i j,i.val≤ j.val→ H j≤ H i):
  Y36 ((List.ofFn (fun i=>5+2*H i)++List.replicate t 3)++List.replicate e 4) 1 1:=by
 let full:Fin (m+(t+e))→ℕ:=Fin.append H (fun _=>0)
 have hm:∀i j,i.val≤ j.val→ full j≤ full i:=z143 H hH
 have ht:Terminal full m:=z144 H
 let maxh:=∑i:Fin (m+(t+e)),full i
 have hmax:∀i,full i≤ maxh:=by intro i;exact Finset.single_le_sum (fun j hj=>Nat.zero_le (full j)) (Finset.mem_univ i)
 have out:=z62 maxh full hm hmax hs ht
 have he:(fun i=>profile m t e i+2*full i)=
   Fin.append (fun i=>5+2*H i) (Fin.append (fun _:Fin t=>3) (fun _:Fin e=>4)):=by
  funext i
  refine Fin.addCases ?_ ?_ i
  ·intro j;simp only[profile,full,Fin.append_left]
  ·intro j;simp only[profile,full,Fin.append_right,Nat.mul_zero,Nat.add_zero]
 rw [he] at out
 obtain ⟨K,f,hi⟩:=out
 have hout:=Y36.ofFn f hi (show Y1 1 (diff f) from by intro v;omega)
  (show Y0 1 (diff f) from by intro v;omega)
 simpa only[List.ofFn_fin_append,List.ofFn_const,List.append_assoc] using hout
theorem z249 {m t e N:ℕ} (hs:EitherState (profile m t e) N m)
  (Hs:List ℕ) (hlen:Hs.length=m) (hsort:Hs.Pairwise (·≥·)):
  Y36 (canonical Hs t++List.replicate e 4) 1 1:=by
 let H:Fin m→ℕ:=fun i=>Hs[i.val]'(by omega)
 have hH:∀i j,i.val≤ j.val→ H j≤ H i:=by
  intro i j hij
  by_cases he:i.val=j.val
  ·have he':i=j:=Fin.ext he;subst j;exact le_refl _
  ·have hij':i.val< j.val:=by omega
   have hh:=hsort.rel_get_of_lt (a:=⟨i.val,by omega⟩) (b:=⟨j.val,by omega⟩) hij'
   simpa only[H,List.get_eq_getElem] using hh
 have hrepr:List.ofFn H=Hs:=by
  apply List.ext_getElem
  ·simpa only[List.length_ofFn] using hlen.symm
  ·intro i h1 h2;simp only[List.getElem_ofFn,H]
 have hout:=z248 hs H hH
 have hmap:=List.ofFn_comp' H (fun h=>5+2*h)
 rw [hrepr] at hmap
 rw [hmap] at hout
 exact hout
end C3.G.KF
namespace C3.G.KF
open C3.CC
theorem realize {M m e:ℕ} (hk:Known M m e) (Hs:List ℕ) (hlen:Hs.length=m)
  (hsort:Hs.Pairwise (·≥·)):Y36 (canonical Hs (M-m)++List.replicate e 4) 1 1:=by
 simp only[Known,knowns,List.mem_cons,List.mem_singleton,Prod.mk.injEq,List.not_mem_nil,or_false] at hk
 rcases hk with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31|h32|h33|h34|h35|h36|h37|h38|h39|h40|h41|h42|h43|h44|h45|h46|h47|h48
 ·rcases h0 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=0) (t:=2) (e:=1) (N:=10) ?_ Hs hlen hsort
  have he:C3.C.fourTri2.data.lengths=profile 0 2 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inl ⟨C3.C.fourTri2.state⟩
 ·rcases h1 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=0) (t:=3) (e:=1) (N:=13) ?_ Hs hlen hsort
  have he:C3.C.fourTri3.data.lengths=profile 0 3 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inl ⟨C3.C.fourTri3.state⟩
 ·rcases h2 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=1) (t:=2) (e:=0) (N:=11) ?_ Hs hlen hsort
  have he:C3.C.M3m1e0.data.lengths=profile 1 2 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M3m1e0.state⟩
 ·rcases h3 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=1) (t:=2) (e:=1) (N:=15) ?_ Hs hlen hsort
  have he:C3.C.M3m1e1.data.lengths=profile 1 2 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M3m1e1.state⟩
 ·rcases h4 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=3) (e:=0) (N:=19) ?_ Hs hlen hsort
  have he:C3.C.M5m2e0.data.lengths=profile 2 3 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M5m2e0.state⟩
 ·rcases h5 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=3) (e:=1) (N:=23) ?_ Hs hlen hsort
  have he:C3.C.M5m2e1.data.lengths=profile 2 3 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M5m2e1.state⟩
 ·rcases h6 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=4) (e:=1) (N:=26) ?_ Hs hlen hsort
  have he:C3.C.M6m2e1.data.lengths=profile 2 4 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M6m2e1.state⟩
 ·rcases h7 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=3) (e:=0) (N:=24) ?_ Hs hlen hsort
  have he:C3.C.M6m3e0.data.lengths=profile 3 3 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M6m3e0.state⟩
 ·rcases h8 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=3) (e:=1) (N:=28) ?_ Hs hlen hsort
  have he:C3.C.M6m3e1.data.lengths=profile 3 3 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M6m3e1.state⟩
 ·rcases h9 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=5) (e:=1) (N:=29) ?_ Hs hlen hsort
  have he:C3.C.M7m2e1.data.lengths=profile 2 5 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M7m2e1.state⟩
 ·rcases h10 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=4) (e:=0) (N:=27) ?_ Hs hlen hsort
  have he:C3.C.M7m3e0.data.lengths=profile 3 4 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M7m3e0.state⟩
 ·rcases h11 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=4) (e:=1) (N:=31) ?_ Hs hlen hsort
  have he:C3.C.M7m3e1.data.lengths=profile 3 4 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M7m3e1.state⟩
 ·rcases h12 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=6) (e:=1) (N:=32) ?_ Hs hlen hsort
  have he:C3.C.M8m2e1.data.lengths=profile 2 6 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M8m2e1.state⟩
 ·rcases h13 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=5) (e:=0) (N:=30) ?_ Hs hlen hsort
  have he:C3.C.M8m3e0.data.lengths=profile 3 5 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M8m3e0.state⟩
 ·rcases h14 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=5) (e:=1) (N:=34) ?_ Hs hlen hsort
  have he:C3.C.M8m3e1.data.lengths=profile 3 5 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M8m3e1.state⟩
 ·rcases h15 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=4) (t:=4) (e:=1) (N:=36) ?_ Hs hlen hsort
  have he:C3.C.M8m4e1.data.lengths=profile 4 4 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M8m4e1.state⟩
 ·rcases h16 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=7) (e:=1) (N:=35) ?_ Hs hlen hsort
  have he:C3.C.M9m2e1.data.lengths=profile 2 7 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M9m2e1.state⟩
 ·rcases h17 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=6) (e:=0) (N:=33) ?_ Hs hlen hsort
  have he:C3.C.M9m3e0.data.lengths=profile 3 6 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M9m3e0.state⟩
 ·rcases h18 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=6) (e:=1) (N:=37) ?_ Hs hlen hsort
  have he:C3.C.M9m3e1.data.lengths=profile 3 6 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M9m3e1.state⟩
 ·rcases h19 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=4) (t:=5) (e:=0) (N:=35) ?_ Hs hlen hsort
  have he:C3.C.M9m4e0.data.lengths=profile 4 5 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M9m4e0.state⟩
 ·rcases h20 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=4) (t:=5) (e:=1) (N:=39) ?_ Hs hlen hsort
  have he:C3.C.M9m4e1.data.lengths=profile 4 5 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M9m4e1.state⟩
 ·rcases h21 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=5) (t:=4) (e:=1) (N:=41) ?_ Hs hlen hsort
  have he:C3.C.M9m5e1.data.lengths=profile 5 4 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M9m5e1.state⟩
 ·rcases h22 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=8) (e:=1) (N:=38) ?_ Hs hlen hsort
  have he:C3.C.M10m2e1.data.lengths=profile 2 8 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M10m2e1.state⟩
 ·rcases h23 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=7) (e:=1) (N:=40) ?_ Hs hlen hsort
  have he:C3.C.M10m3e1.data.lengths=profile 3 7 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M10m3e1.state⟩
 ·rcases h24 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=4) (t:=6) (e:=1) (N:=42) ?_ Hs hlen hsort
  have he:C3.C.M10m4e1.data.lengths=profile 4 6 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M10m4e1.state⟩
 ·rcases h25 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=5) (t:=5) (e:=0) (N:=40) ?_ Hs hlen hsort
  have he:C3.C.M10m5e0.data.lengths=profile 5 5 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M10m5e0.state⟩
 ·rcases h26 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=5) (t:=5) (e:=1) (N:=44) ?_ Hs hlen hsort
  have he:C3.C.M10m5e1.data.lengths=profile 5 5 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M10m5e1.state⟩
 ·rcases h27 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=4) (e:=1) (N:=46) ?_ Hs hlen hsort
  have he:C3.C.M10m6e1.data.lengths=profile 6 4 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M10m6e1.state⟩
 ·rcases h28 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=5) (e:=0) (N:=45) ?_ Hs hlen hsort
  have he:C3.C.M11m6e0.data.lengths=profile 6 5 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M11m6e0.state⟩
 ·rcases h29 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=5) (e:=1) (N:=49) ?_ Hs hlen hsort
  have he:C3.C.M11m6e1.data.lengths=profile 6 5 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M11m6e1.state⟩
 ·rcases h30 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=4) (e:=1) (N:=51) ?_ Hs hlen hsort
  have he:C3.C.M11m7e1.data.lengths=profile 7 4 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M11m7e1.state⟩
 ·rcases h31 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=6) (e:=0) (N:=48) ?_ Hs hlen hsort
  have he:C3.C.M12m6e0.data.lengths=profile 6 6 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M12m6e0.state⟩
 ·rcases h32 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=6) (e:=1) (N:=52) ?_ Hs hlen hsort
  have he:C3.C.M12m6e1.data.lengths=profile 6 6 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M12m6e1.state⟩
 ·rcases h33 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=5) (e:=0) (N:=50) ?_ Hs hlen hsort
  have he:C3.C.M12m7e0.data.lengths=profile 7 5 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M12m7e0.state⟩
 ·rcases h34 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=5) (e:=1) (N:=54) ?_ Hs hlen hsort
  have he:C3.C.M12m7e1.data.lengths=profile 7 5 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M12m7e1.state⟩
 ·rcases h35 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=4) (e:=1) (N:=56) ?_ Hs hlen hsort
  have he:C3.C.M12m8e1.data.lengths=profile 8 4 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M12m8e1.state⟩
 ·rcases h36 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=6) (e:=0) (N:=53) ?_ Hs hlen hsort
  have he:C3.C.M13m7e0.data.lengths=profile 7 6 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M13m7e0.state⟩
 ·rcases h37 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=6) (e:=1) (N:=57) ?_ Hs hlen hsort
  have he:C3.C.M13m7e1.data.lengths=profile 7 6 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M13m7e1.state⟩
 ·rcases h38 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=5) (e:=0) (N:=55) ?_ Hs hlen hsort
  have he:C3.C.M13m8e0.data.lengths=profile 8 5 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M13m8e0.state⟩
 ·rcases h39 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=5) (e:=1) (N:=59) ?_ Hs hlen hsort
  have he:C3.C.M13m8e1.data.lengths=profile 8 5 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M13m8e1.state⟩
 ·rcases h40 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=9) (t:=4) (e:=1) (N:=61) ?_ Hs hlen hsort
  have he:C3.C.M13m9e1.data.lengths=profile 9 4 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M13m9e1.state⟩
 ·rcases h41 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=7) (e:=1) (N:=60) ?_ Hs hlen hsort
  have he:C3.C.M14m7e1.data.lengths=profile 7 7 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M14m7e1.state⟩
 ·rcases h42 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=6) (e:=0) (N:=58) ?_ Hs hlen hsort
  have he:C3.C.M14m8e0.data.lengths=profile 8 6 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M14m8e0.state⟩
 ·rcases h43 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=6) (e:=1) (N:=62) ?_ Hs hlen hsort
  have he:C3.C.M14m8e1.data.lengths=profile 8 6 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M14m8e1.state⟩
 ·rcases h44 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=7) (e:=0) (N:=61) ?_ Hs hlen hsort
  have he:C3.C.M15m8e0.data.lengths=profile 8 7 0:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M15m8e0.state⟩
 ·rcases h45 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=7) (e:=1) (N:=65) ?_ Hs hlen hsort
  have he:C3.C.M15m8e1.data.lengths=profile 8 7 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M15m8e1.state⟩
 ·rcases h46 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=8) (e:=1) (N:=68) ?_ Hs hlen hsort
  have he:C3.C.M16m8e1.data.lengths=profile 8 8 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M16m8e1.state⟩
 ·rcases h47 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=9) (t:=8) (e:=1) (N:=73) ?_ Hs hlen hsort
  have he:C3.C.M17m9e1.data.lengths=profile 9 8 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M17m9e1.state⟩
 ·rcases h48 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=10) (t:=10) (e:=1) (N:=84) ?_ Hs hlen hsort
  have he:C3.C.M20m10e1.data.lengths=profile 10 10 1:=by
   funext i
   fin_cases i <;> rfl
  rw [←he]
  exact Or.inr ⟨C3.C.M20m10e1.state⟩
end C3.G.KF
namespace C3.AG
open C3.G C3.B C3.CC
structure Sources:Prop where
 triangles:∀c:C3.TC.Code,Y36 (List.replicate c.size 3) c.pgap c.ngap
 fives:∀c:C3.FC.Code,Y32 c.pgap c.ngap (fun _:Fin c.size=>5) (5*c.size) c.size
def sortH (Hs:List ℕ):List ℕ:=Hs.mergeSort (fun a b=>decide (a≥ b))
theorem z250 (Hs:List ℕ):(sortH Hs).Pairwise (·≥·):=
 List.pairwise_mergeSort' (r:=fun a b:ℕ=>a≥ b) Hs
theorem z251 (Hs:List ℕ):(sortH Hs).Perm Hs:=List.mergeSort_perm _ _
theorem odd_map (Hs:List ℕ):
  (Hs.map (fun h=>h+1)).map (fun n=>3+2*n)=Hs.map (fun h=>5+2*h):=by
 rw [List.map_map]
 apply congrArg (fun f:ℕ→ℕ=>Hs.map f)
 funext h
 dsimp[Function.comp_def]
 omega
theorem z252 (Hs:List ℕ):∀k∈Hs.map (fun h=>5+2*h),2≤ k:=by
 intro k hk
 obtain ⟨h,hh,rfl⟩:=List.mem_map.mp hk
 omega
theorem z253 (Hs:List ℕ):5*Hs.length≤(Hs.map (fun h=>5+2*h)).sum:=by
 induction Hs with
 | nil=>simp
 | cons h hs ih=>simp only[List.length_cons,List.map_cons,List.sum_cons];omega
theorem z254 (sources:Sources) (c:C3.FC.Code) (Hs:List ℕ)
  (hlen:Hs.length=c.size) (hsort:Hs.Pairwise (·≥·)):
  Y36 (Hs.map (fun h=>5+2*h)) c.pgap c.ngap:=by
 let H:Fin c.size→ℕ:=fun i=>Hs[i.val]'(by omega)
 have hm:∀i j,i.val≤ j.val→ H j≤ H i:=by
  intro i j hij
  by_cases he:i.val=j.val
  ·have he':i=j:=Fin.ext he;subst j;exact le_refl _
  ·have hij':i.val< j.val:=by omega
   have hh:=hsort.rel_get_of_lt (a:=⟨i.val,by omega⟩) (b:=⟨j.val,by omega⟩) hij'
   simpa only[H,List.get_eq_getElem] using hh
 have he:List.ofFn H=Hs:=by
  apply List.ext_getElem
  ·simpa only[List.length_ofFn] using hlen.symm
  ·intro i h1 h2;simp only[List.getElem_ofFn,H]
 have out:=z229 (sources.fives c) H hm
 have hmap:=List.ofFn_comp' H (fun h=>5+2*h)
 rw [he] at hmap
 rw [hmap] at out
 exact out
theorem realize (sources:Sources) {B M m:ℕ} (avail:Available B M m)
  (Hs:List ℕ) (t:ℕ) (hlen:Hs.length=m) (hcount:M=m+t) (hsort:Hs.Pairwise (·≥·)):
  ∃p:ℕ,Y36 (canonical Hs t) p B:=by
 cases avail with
 | dense c hcm plan=>
  have hst:c.size≤ t:=by omega
  let raw:=Hs.map (fun h=>h+1)++List.replicate (t-c.size) 0
  let out:=sortH raw
  have hsort':out.Pairwise (·≥·):=z250 raw
  have hlen':out.length=M-c.size:=by
   have hp:out.Perm raw:=z251 raw
   have hh:=hp.length_eq
   simp only[raw,List.length_append,List.length_map,List.length_replicate] at hh
   omega
  have hks:∀k∈List.replicate c.size 3,2≤ k:=by
   intro k hk
   have he:k=3:=List.eq_of_mem_replicate hk
   subst k
   decide
  have hP:2*c.pgap≤(List.replicate c.size 3).sum:=by
   simpa [Nat.mul_comm] using c.geometry.2.2.2.1
  have hQ:2*c.ngap≤(List.replicate c.size 3).sum:=by
   simpa [Nat.mul_comm] using c.geometry.2.2.2.2
  obtain ⟨p,q,hq,hlabel,hpB,hqB⟩:=plan.sound (List.replicate c.size 3) out hks
   (sources.triangles c) hP hQ hlen' hsort'
  have htr:List.replicate (t-c.size) 3++List.replicate c.size 3=List.replicate t 3:=by
   rw [←List.replicate_add,Nat.sub_add_cancel hst]
  have hraw:raw.map (fun n=>3+2*n)++List.replicate c.size 3=canonical Hs t:=by
   dsimp[raw]
   rw [List.map_append,odd_map,List.map_replicate]
   change (Hs.map (fun h=>5+2*h)++List.replicate (t-c.size) 3)++List.replicate c.size 3=_
   rw [List.append_assoc,htr]
   rfl
  have hperm:(out.map (fun n=>3+2*n)++List.replicate c.size 3).Perm (canonical Hs t):=by
   have hp:(out.map (fun n=>3+2*n)++List.replicate c.size 3).Perm
     (raw.map (fun n=>3+2*n)++List.replicate c.size 3):=
    ((z251 raw).map (fun n=>3+2*n)).append_right (List.replicate c.size 3)
   rw [hraw] at hp
   exact hp
  exact ⟨p,(hlabel.z145 hq).perm hperm⟩
 | sparse c hc hmM plan=>
  let inner:=Hs.drop (m-c.size)
  let front:=Hs.take (m-c.size)
  have hin:inner.length=c.size:=by simp only[inner,List.length_drop];omega
  have his:inner.Pairwise (·≥·):=hsort.drop
  have hsource:=z254 sources c inner hin his
  have hinner:=z253 inner
  have hP:2*c.pgap≤(inner.map (fun h=>5+2*h)).sum:=by
   have hh:=c.geometry.2.2.2.1
   omega
  have hQ:2*c.ngap≤(inner.map (fun h=>5+2*h)).sum:=by
   have hh:=c.geometry.2.2.2.2
   omega
  let raw:=front.map (fun h=>h+1)++List.replicate t 0
  let out:=sortH raw
  have hsort':out.Pairwise (·≥·):=z250 raw
  have hlen':out.length=M-c.size:=by
   have hp:out.Perm raw:=z251 raw
   have hh:=hp.length_eq
   simp only[raw,front,List.length_append,List.length_map,List.length_replicate,List.length_take] at hh
   omega
  obtain ⟨p,q,hq,hlabel,hpB,hqB⟩:=plan.sound (inner.map (fun h=>5+2*h)) out
   (z252 inner) hsource hP hQ hlen' hsort'
  have hraw:raw.map (fun n=>3+2*n)=front.map (fun h=>5+2*h)++List.replicate t 3:=by
   dsimp[raw]
   rw [List.map_append,odd_map,List.map_replicate]
  have hsplit:front.map (fun h=>5+2*h)++inner.map (fun h=>5+2*h)=Hs.map (fun h=>5+2*h):=by
   rw [←List.map_append]
   dsimp[front,inner]
   rw [List.take_append_drop]
  have hcomm:(List.replicate t 3++inner.map (fun h=>5+2*h)).Perm
    (inner.map (fun h=>5+2*h)++List.replicate t 3):=List.perm_append_comm
  have hmoved:((front.map (fun h=>5+2*h)++List.replicate t 3)++inner.map (fun h=>5+2*h)).Perm
    (canonical Hs t):=by
   have hp:((front.map (fun h=>5+2*h)++List.replicate t 3)++inner.map (fun h=>5+2*h)).Perm
     ((front.map (fun h=>5+2*h)++inner.map (fun h=>5+2*h))++List.replicate t 3):=by
    simpa only[←List.append_assoc] using hcomm.append_left (front.map (fun h=>5+2*h))
   rw [hsplit] at hp
   exact hp
  have hfirst:(out.map (fun n=>3+2*n)++inner.map (fun h=>5+2*h)).Perm
    ((front.map (fun h=>5+2*h)++List.replicate t 3)++inner.map (fun h=>5+2*h)):=by
   have hp:(out.map (fun n=>3+2*n)++inner.map (fun h=>5+2*h)).Perm
     (raw.map (fun n=>3+2*n)++inner.map (fun h=>5+2*h)):=
    ((z251 raw).map (fun n=>3+2*n)).append_right (inner.map (fun h=>5+2*h))
   rw [hraw] at hp
   exact hp
  exact ⟨p,(hlabel.z145 hq).perm (hfirst.trans hmoved)⟩
end C3.AG
namespace C3.G.FourOdd
open C3.B
def profile {q:ℕ} (L:Fin q→ℕ):Fin (q+1+1)→ℕ:=
 Fin.cons (α:=fun _:Fin (q+1+1)=>ℕ) 3
  (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) 4 L)
def splitCycles {q:ℕ} (k:ℕ) (L:Fin q→ℕ):
  Vert (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) k L)≃ Fin k⊕Vert L where
 toFun:=fun ⟨i,j⟩=>Fin.cases (fun j=>Sum.inl j) (fun i j=>Sum.inr ⟨i,j⟩) i j
 invFun:=fun v=>match v with
  | .inl j=>⟨0,j⟩
  | .inr v=>⟨v.1.succ,v.2⟩
 left_inv:=by rintro ⟨i,j⟩;cases i using Fin.cases <;> rfl
 right_inv:=by intro v;cases v <;> rfl
def components {q:ℕ} (L:Fin q→ℕ):
  Vert (profile L)≃ Fin 3⊕(Fin 4⊕Vert L):=
 (splitCycles 3 (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) 4 L)).trans
  (Equiv.sumCongr (Equiv.refl (Fin 3)) (splitCycles 4 L))
def Y30 {q:ℕ} {L:Fin q→ℕ}:Fin 3⊕(Fin 4⊕Vert L)→ Fin 3⊕(Fin 4⊕Vert L)
 | .inl j=>.inl (rot j)
 | .inr (.inl j)=>.inr (.inl (rot j))
 | .inr (.inr v)=>.inr (.inr (step v))
theorem z121 {q:ℕ} (L:Fin q→ℕ) (v:Vert (profile L)):
  components L (step v)=Y30 (components L v):=by
 rcases v with ⟨i,j⟩
 cases i using Fin.cases with
 | zero=>rfl
 | succ i=>cases i using Fin.cases <;> rfl
def triangle (N:ℕ) (j:Fin 3):ℕ:=if j.val=0 then 1 else if j.val=1 then N+6 else N+5
def square (N:ℕ) (j:Fin 4):ℕ:=if j.val=0 then 0 else if j.val=1 then N+4 else if j.val=2 then 2 else N+3
def frame (N:ℕ):Fin 3⊕(Fin 4⊕Fin N)→ℕ
 | .inl j=>triangle N j
 | .inr (.inl j)=>square N j
 | .inr (.inr x)=>x.val+3
theorem z255 (N:ℕ) (v:Fin 3⊕(Fin 4⊕Fin N)):frame N v< N+7:=by
 cases v with
 | inl j=>fin_cases j <;> norm_num [frame,triangle] <;> omega
 | inr v=>
  cases v with
  | inl j=>fin_cases j <;> norm_num [frame,square] <;> omega
  | inr x=>have hx:=x.isLt;dsimp [frame];omega
theorem z256 (N:ℕ):Injective (frame N):=by
 intro v w he
 cases v with
 | inl i=>
  cases w with
  | inl j=>
   have hi:=i.isLt
   have hj:=j.isLt
   apply congrArg Sum.inl
   apply Fin.ext
   dsimp [frame,triangle] at he
   split_ifs at he <;> omega
  | inr w=>
   cases w with
   | inl j=>fin_cases i <;> fin_cases j <;> norm_num [frame,triangle,square] at he <;> omega
   | inr x=>have hx:=x.isLt;fin_cases i <;> norm_num [frame,triangle] at he <;> omega
 | inr v=>
  cases v with
  | inl i=>
   cases w with
   | inl j=>fin_cases i <;> fin_cases j <;> norm_num [frame,triangle,square] at he <;> omega
   | inr w=>
    cases w with
    | inl j=>
     have hi:=i.isLt
     have hj:=j.isLt
     apply congrArg Sum.inr
     apply congrArg Sum.inl
     apply Fin.ext
     dsimp [frame,square] at he
     split_ifs at he <;> omega
    | inr x=>have hx:=x.isLt;fin_cases i <;> norm_num [frame,square] at he <;> omega
  | inr x=>
   have hx:=x.isLt
   cases w with
   | inl j=>fin_cases j <;> norm_num [frame,triangle] at he <;> omega
   | inr w=>
    cases w with
    | inl j=>fin_cases j <;> norm_num [frame,square] at he <;> omega
    | inr y=>
     apply congrArg Sum.inr
     apply congrArg Sum.inr
     exact Fin.ext (by dsimp [frame] at he;omega)
def frameEquiv (N:ℕ):Fin 3⊕(Fin 4⊕Fin N)≃ Fin (N+7):=by
 let f:Fin 3⊕(Fin 4⊕Fin N)→ Fin (N+7):=fun v=>⟨frame N v,z255 N v⟩
 have hi:Injective f:=fun v w h=>z256 N (congrArg Fin.val h)
 exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
  ⟨hi,by simp only [Fintype.card_sum,Fintype.card_fin];omega⟩)
theorem z257 (N:ℕ) (v:Fin 3⊕(Fin 4⊕Fin N)):(frameEquiv N v).val=frame N v:=rfl
def label {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N):
  Vert (profile L)≃ Fin (N+7):=
 (components L).trans ((Equiv.sumCongr (Equiv.refl (Fin 3))
  (Equiv.sumCongr (Equiv.refl (Fin 4)) e)).trans (frameEquiv N))
def Y31 (N:ℕ) (j:Fin 3):ℤ:=if j.val=0 then (N:ℤ)+5 else if j.val=1 then -1 else -((N:ℤ)+4)
def squareDelta (N:ℕ) (j:Fin 4):ℤ:=if j.val=0 then (N:ℤ)+4 else if j.val=1 then -((N:ℤ)+2) else if j.val=2 then (N:ℤ)+1 else -((N:ℤ)+3)
def Y24 {q:ℕ} {L:Fin q→ℕ} (N:ℕ) (d:Vert L→ℤ):Fin 3⊕(Fin 4⊕Vert L)→ℤ
 | .inl j=>Y31 N j
 | .inr (.inl j)=>squareDelta N j
 | .inr (.inr v)=>d v
theorem z258 {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (profile L)):
  diff (label e) v=Y24 N (diff e) (components L v):=by
 change ((frameEquiv N ((Equiv.sumCongr (Equiv.refl (Fin 3))
   (Equiv.sumCongr (Equiv.refl (Fin 4)) e)) (components L (step v)))).val:ℤ)-
  (frameEquiv N ((Equiv.sumCongr (Equiv.refl (Fin 3))
   (Equiv.sumCongr (Equiv.refl (Fin 4)) e)) (components L v))).val=_
 rw [z121]
 generalize hw:components L v=w
 cases w with
 | inl j=>fin_cases j <;> simp [z257,frame,triangle,Y30,rot,Y24,Y31,Equiv.sumCongr_apply] <;> omega
 | inr w=>
  cases w with
  | inl j=>fin_cases j <;> simp [z257,frame,square,Y30,rot,Y24,squareDelta,Equiv.sumCongr_apply] <;> omega
  | inr v=>
   simp only [Y30,Equiv.sumCongr_apply,Sum.map_inr,z257,frame,Y24]
   simp only [Nat.cast_add,Nat.cast_ofNat,diff]
   omega
theorem z259 {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hg:Y0 2 (diff e)):
  Injective (Y24 N (diff e)):=by
 intro v w he
 have bounds:∀v,-(N:ℤ)< diff e v∧diff e v<(N:ℤ):=by
  intro v
  have hv:=(e v).isLt
  have hw:=(e (step v)).isLt
  dsimp [diff]
  omega
 cases v with
 | inl i=>
  cases w with
  | inl j=>
   have hi:=i.isLt
   have hj:=j.isLt
   apply congrArg Sum.inl
   apply Fin.ext
   dsimp [Y24,Y31] at he
   split_ifs at he <;> omega
  | inr w=>
   cases w with
   | inl j=>fin_cases i <;> fin_cases j <;> norm_num [Y24,Y31,squareDelta] at he <;> omega
   | inr w=>have hb:=bounds w;have hgap:=hg w;fin_cases i <;> norm_num [Y24,Y31] at he <;> omega
 | inr v=>
  cases v with
  | inl i=>
   cases w with
   | inl j=>fin_cases i <;> fin_cases j <;> norm_num [Y24,Y31,squareDelta] at he <;> omega
   | inr w=>
    cases w with
    | inl j=>
     have hi:=i.isLt
     have hj:=j.isLt
     apply congrArg Sum.inr
     apply congrArg Sum.inl
     apply Fin.ext
     dsimp [Y24,squareDelta] at he
     split_ifs at he <;> omega
    | inr w=>have hb:=bounds w;fin_cases i <;> norm_num [Y24,squareDelta] at he <;> omega
  | inr v=>
   cases w with
   | inl j=>have hb:=bounds v;have hgap:=hg v;fin_cases j <;> norm_num [Y24,Y31] at he <;> omega
   | inr w=>
    cases w with
    | inl j=>have hb:=bounds v;fin_cases j <;> norm_num [Y24,squareDelta] at he <;> omega
    | inr w=>
     apply congrArg Sum.inr
     exact congrArg Sum.inr (hi he)
theorem z9 {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hg:Y0 2 (diff e)):
  Injective (diff (label e)):=by
 intro v w he
 apply (components L).injective
 apply z259 e hi hg
 simpa only [z258] using he
theorem z260 {q:ℕ} {L:Fin q→ℕ} (hL:∀i,2≤ L i):∀i,2≤ profile L i:=by
 intro i
 cases i using Fin.cases with
 | zero=>simp only [profile,Fin.cons_zero];omega
 | succ i=>
  cases i using Fin.cases with
  | zero=>simp only [profile,Fin.cons_succ,Fin.cons_zero];omega
  | succ i=>exact hL i
def initialState {q N:ℕ} {L:Fin q→ℕ}
  (hL:∀i,2≤ L i) (e:Vert L≃ Fin N) (hi:Injective (diff e))
  (hg:Y0 2 (diff e)):Y37 (profile L) (N+7) 1 where
 hL:=z260 hL
 active:=by omega
 room:=by omega
 f:=label e
 inj:=z9 e hi hg
 ports:=by
  intro i
  have hi:i=0:=Fin.ext (by have hb:=i.isLt;omega)
  subst i
  constructor
  ·change frame N (Sum.inl (0:Fin 3))=1
   simp [frame,triangle]
  ·change frame N (Sum.inl (1:Fin 3))=(N+7)-1
   simp [frame,triangle]
 bound:=by
  intro v hv
  rw [z258]
  generalize hw:components L v=w
  cases w with
  | inl j=>fin_cases j <;> norm_num [Y24,Y31] <;> omega
  | inr w=>
   cases w with
   | inl j=>fin_cases j <;> norm_num [Y24,squareDelta] <;> omega
   | inr v=>
    have h1:=(e v).isLt
    have h2:=(e (step v)).isLt
    dsimp [Y24,diff]
    omega
theorem z261 {q N:ℕ} {L:Fin q→ℕ} (hL:∀i,2≤ L i)
  (e:Vert L≃ Fin N) (hi:Injective (diff e))
  (hg:Y0 2 (diff e)) (H:ℕ):
  ∃K,∃f:Vert (Fin.cons (α:=fun _:Fin (q+1+1)=>ℕ) (3+2*H)
   (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) 4 L))≃ Fin K,Injective (diff f):=by
 let st:=initialState hL e hi hg
 let heights:Fin (q+1+1)→ℕ:=Fin.cons H (fun _=>0)
 have hm:∀i j,i.val≤ j.val→ heights j≤ heights i:=by
  intro i j hij
  cases i using Fin.cases with
  | zero=>cases j using Fin.cases <;> simp [heights]
  | succ i=>
   cases j using Fin.cases with
   | zero=>have hi:=i.isLt;simp only [Fin.val_zero,Fin.val_succ] at hij;omega
   | succ j=>simp [heights]
 have hmax:∀i,heights i≤ H:=by intro i;cases i using Fin.cases <;> simp [heights]
 have ht:Terminal heights 1:=by
  intro i hi
  cases i using Fin.cases with
  | zero=>simp at hi
  | succ i=>simp [heights]
 have res:=z62 H heights hm hmax (Or.inl ⟨st⟩) ht
 have he:(fun i=>profile L i+2*heights i)=
   Fin.cons (α:=fun _:Fin (q+1+1)=>ℕ) (3+2*H)
    (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) 4 L):=by
  funext i
  cases i using Fin.cases <;> simp [heights,profile]
 rw [he] at res
 exact res
end C3.G.FourOdd
namespace C3.G
open C3.B
theorem Y36.hasGDL {ks:List ℕ} {P Q:ℕ} (hs:Y36 ks P Q):
  OMA.S_arxiv_1908_11300.HasGDL ks:=by
 obtain ⟨N,e,hi,hp,hq⟩:=hs
 have hn:N=Fintype.card (OMA.S_arxiv_1908_11300.Vert ks):=by
  have hc:=Fintype.card_congr e
  simpa only[Fintype.card_fin] using hc.symm
 let f:OMA.S_arxiv_1908_11300.Vert ks≃ Fin (Fintype.card (OMA.S_arxiv_1908_11300.Vert ks)):=
  e.trans (finCongr hn)
 have hstep:∀v:OMA.S_arxiv_1908_11300.Vert ks,step v=OMA.S_arxiv_1908_11300.next v:=by
  rintro ⟨i,j⟩
  change (⟨i,rot j⟩:OMA.S_arxiv_1908_11300.Vert ks)=⟨i,finRotate _ j⟩
  rw [z29]
 have hd:∀v,diff e v=((f (OMA.S_arxiv_1908_11300.next v):ℕ):ℤ)-(f v:ℕ):=by
  intro v
  change ((e (step v)).val:ℤ)-(e v).val=((e (OMA.S_arxiv_1908_11300.next v)).val:ℤ)-(e v).val
  rw [hstep]
 refine ⟨f,?_⟩
 intro v w he
 apply hi
 simpa only[hd] using he
theorem Y36.z262 {ks:List ℕ} {P:ℕ} (hs:Y36 ks P 2)
  (hks:∀k∈ks,2≤ k) (H:ℕ):Y36 ((3+2*H)::4::ks) 1 1:=by
 obtain ⟨N,e,hi,hp,hg⟩:=hs
 have hL:∀i,2≤ Y22 ks i:=by
  intro i
  exact hks _ (List.getElem_mem i.isLt)
 obtain ⟨K,f,hf⟩:=FourOdd.z261 hL e hi hg H
 have hout:=Y36.ofFn f hf
  (show Y1 1 (diff f) from by intro v;omega)
  (show Y0 1 (diff f) from by intro v;omega)
 have he:List.ofFn (Y22 ks)=ks:=List.ofFn_getElem
 simpa only[List.ofFn_cons,he] using hout
end C3.G
namespace C3.RC
open C3.CC
structure Coverage:Prop where
 ordinary:∀M m:ℕ,3≤ M→ m≤ M→ Known M m 0∨Available 0 M m
 four:∀M m:ℕ,2≤ M→ m≤ M→ Known M m 1∨
  (m< M∧Available 2 (M-1) m)∨(0< m∧Available 2 (M-1) (m-1))
theorem coverage:Coverage:=by
 constructor
 ·intro M m hM hm
  by_cases hsmall:M<2500
  ·exact Census.ordinary ⟨M,hsmall⟩ m hM hm
  ·exact Or.inr ((C3.SmallThreshold.available M m (by omega) hm).weaken (by decide))
 ·intro M m hM hm
  by_cases hsmall:M-1<2500
  ·have hn:1≤ M-1:=by omega
   have he:(M-1)+1=M:=by omega
   have hout:=Census.four ⟨M-1,hsmall⟩ m hn (by omega)
   simpa only[he] using hout
  ·by_cases htri:m< M
   ·exact Or.inr (Or.inl ⟨htri,C3.SmallThreshold.available (M-1) m (by omega) (by omega)⟩)
   ·exact Or.inr (Or.inr ⟨by omega,C3.SmallThreshold.available (M-1) (m-1) (by omega) (by omega)⟩)
end C3.RC
namespace C3.RP
open C3.G C3.CC C3.B
structure KnownSupply:Prop where
 realize:∀{M m e:ℕ},Known M m e→∀Hs:List ℕ,Hs.length=m→ Hs.Pairwise (·≥·)→
  Y36 (canonical Hs (M-m)++List.replicate e 4) 1 1
theorem z263 (Hs:List ℕ)(t:ℕ):∀k∈canonical Hs t,2≤ k:=by
 intro k hk
 rcases List.mem_append.mp hk with hk|hk
 ·obtain ⟨h,hh,rfl⟩:=List.mem_map.mp hk
  omega
 ·have he:k=3:=List.eq_of_mem_replicate hk
  omega
theorem all_odd (sources:C3.AG.Sources) (known:KnownSupply)
  (cover:C3.RC.Coverage) (ks:List ℕ) (hlen:3≤ ks.length)
  (hk:∀k∈ks,3≤ k∧k%2=1):OMA.S_arxiv_1908_11300.HasGDL ks:=by
 obtain ⟨Hs,t,hsort,hperm,hcount⟩:=z245 ks hk
 have hM:3≤ Hs.length+t:=by omega
 have hcases:=cover.ordinary (Hs.length+t) Hs.length hM (by omega)
 rcases hcases with hknown|havail
 ·have out:=known.realize hknown Hs rfl hsort
  have he:Hs.length+t-Hs.length=t:=by omega
  simp only[he,List.replicate_zero,List.append_nil] at out
  exact (out.perm hperm).hasGDL
 ·obtain ⟨p,out⟩:=C3.AG.realize sources havail Hs t rfl rfl hsort
  exact (out.perm hperm).hasGDL
theorem four_odd (sources:C3.AG.Sources) (known:KnownSupply)
  (cover:C3.RC.Coverage) (ks:List ℕ) (hlen:2≤ ks.length)
  (hk:∀k∈ks,3≤ k∧k%2=1):OMA.S_arxiv_1908_11300.HasGDL (4::ks):=by
 obtain ⟨Hs,t,hsort,hperm,hcount⟩:=z245 ks hk
 have hM:2≤ Hs.length+t:=by omega
 have hcases:=cover.four (Hs.length+t) Hs.length hM (by omega)
 rcases hcases with hknown|htri|hlong
 ·have out:=known.realize hknown Hs rfl hsort
  have he:Hs.length+t-Hs.length=t:=by omega
  simp only[he,List.replicate_one] at out
  have hmove:(canonical Hs t++[4]).Perm (4::canonical Hs t):=List.perm_append_comm
  exact (out.perm (hmove.trans (hperm.cons 4))).hasGDL
 ·have ht:1≤ t:=by omega
  obtain ⟨p,old⟩:=C3.AG.realize sources htri.2 Hs (t-1) rfl (by omega) hsort
  have out:=old.z262 (z263 Hs (t-1)) 0
  have hcomm:([3]++Hs.map (fun h=>5+2*h)).Perm (Hs.map (fun h=>5+2*h)++[3]):=
   List.perm_append_comm
  have hrep:List.replicate t 3=3::List.replicate (t-1) 3:=by
   have he:(t-1)+1=t:=by omega
   calc
    List.replicate t 3=List.replicate ((t-1)+1) 3:=by rw[he]
    _=3::List.replicate (t-1) 3:=List.replicate_succ
  have hrest:(3::canonical Hs (t-1)).Perm (canonical Hs t):=by
   simpa only[canonical,hrep,List.append_assoc,List.singleton_append,List.append_nil,List.cons_append,List.nil_append] using
    hcomm.append_right (List.replicate (t-1) 3)
  have hmove:(3::4::canonical Hs (t-1)).Perm (4::canonical Hs t):=
   (List.Perm.swap 4 3 _).trans (hrest.cons 4)
  have out':Y36 (3::4::canonical Hs (t-1)) 1 1:=by simpa using out
  exact (out'.perm (hmove.trans (hperm.cons 4))).hasGDL
 ·cases Hs with
  | nil=>simp at hlong
  | cons h tail=>
   have htail:tail.Pairwise (·≥·):=hsort.tail
   obtain ⟨p,old⟩:=C3.AG.realize sources hlong.2 tail t rfl (by simp only[List.length_cons] at*;omega) htail
   have out:=old.z262 (z263 tail t) (h+1)
   have he:3+2*(h+1)=5+2*h:=by omega
   rw [he] at out
   have hmove:((5+2*h)::4::canonical tail t).Perm (4::canonical (h::tail) t):=
    List.Perm.swap 4 (5+2*h) _
   exact (out.perm (hmove.trans (hperm.cons 4))).hasGDL
end C3.RP
namespace C3.RP
theorem sources:C3.AG.Sources where
 triangles:=fun c=>C3.TS.dual_list (C3.TC.Code.actual c)
 fives:=C3.FC.Code.actual
theorem known:KnownSupply where
 realize:=C3.G.KF.realize
theorem z264 (cover:C3.RC.Coverage):
  ∀ks:List ℕ,3≤ ks.length→(∀k∈ks,3≤ k∧k%2=1)→ OMA.S_arxiv_1908_11300.HasGDL ks:=
 all_odd sources known cover
theorem z265 (cover:C3.RC.Coverage):
  ∀ks:List ℕ,2≤ ks.length→(∀k∈ks,3≤ k∧k%2=1)→ OMA.S_arxiv_1908_11300.HasGDL (4::ks):=
 four_odd sources known cover
end C3.RP
namespace OMA.R_arxiv_1908_11300_R1
open OMA.S_arxiv_1908_11300
def H1:Prop:=
 ∀ ks:List ℕ,3≤ ks.length→(∀ k∈ks,3≤ k∧k % 2=1)→
  OMA.S_arxiv_1908_11300.HasGDL ks
def H2:Prop:=
 ∀ ks:List ℕ,2≤ ks.length→(∀ k∈ks,3≤ k∧k % 2=1)→
  OMA.S_arxiv_1908_11300.HasGDL (4::ks)
section
private lemma card_vert (ks:List ℕ):Fintype.card (Vert ks)=ks.sum:=by
 simp only [Vert,Fintype.card_sigma,Fintype.card_fin]
 induction ks with
 | nil=> simp
 | cons k ks ih=>
  rw [List.sum_cons,← ih]
  simp [Fin.sum_univ_succ]
private lemma z266 {ks:List ℕ} (f:Vert ks→ℕ)
  (hbound:∀ v,f v < ks.sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - (f v:ℕ)):
  HasGDL ks:=by
 let g:Vert ks→ Fin (Fintype.card (Vert ks)):=
  fun v=> ⟨f v,by rw [card_vert]; exact hbound v⟩
 have hg:Injective g:=fun u v h=> hinj (congrArg Fin.val h)
 have hbij:Bijective g:=
  (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,by simp⟩
 refine ⟨Equiv.ofBijective g hbij,?_⟩
 intro u v h
 exact hdiff h
private lemma z267 {ks:List ℕ} (h:HasGDL ks):
  ∃ f:Vert ks→ℕ,(∀ v,f v < ks.sum)∧Injective f∧
   Injective fun v=> (f (next v):ℤ) - (f v:ℕ):=by
 rcases h with ⟨e,he⟩
 refine ⟨fun v=> (e v:ℕ),?_,?_,?_⟩
 ·intro v; rw [← card_vert]; exact (e v).isLt
 ·intro u v huv; exact e.injective (Fin.ext huv)
 ·exact he
private lemma z268 {n:ℕ} (j:Fin n):
  (finRotate n j:ℕ)=if j.1+1 < n then j.1+1 else 0:=by
 cases n with
 | zero=> exact Fin.elim0 j
 | succ m=>
  cases m with
  | zero=>
   simp
  | succ m'=>
   rw [finRotate_apply,Fin.val_add_one]
   have hj:j.1 < m'+2:=j.2
   by_cases h:j.1+1 < m'+2
   ·rw [if_pos h]
    have hne:j ≠ Fin.last (m'+1):=by
     intro heq
     have:j.1=m'+1:=by simpa [Fin.val_last] using congrArg Fin.val heq
     omega
    rw [if_neg hne]
   ·rw [if_neg h]
    have heq:j=Fin.last (m'+1):=Fin.ext (by simp [Fin.val_last]; omega)
    rw [if_pos heq]
private lemma z269 {m n:ℕ} (h:m=n) (j:Fin m):
  (finRotate m j).cast h=finRotate n (j.cast h):=by
 subst h; rfl
private lemma z270 {ks₁ ks₂:List ℕ} (hp:ks₁.Perm ks₂):
  ∃ e:Fin ks₁.length≃ Fin ks₂.length,∀ i,ks₂[e i]=ks₁[i]:=by
 induction hp with
 | nil=>
  exact ⟨Equiv.refl _,fun i=> Fin.elim0 i⟩
 | @cons x l₁ l₂ _ ih=>
  rcases ih with ⟨e,he⟩
  let e':Fin (x::l₁).length≃ Fin (x::l₂).length:=
   (finSuccEquiv l₁.length).trans
    ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm)
  refine ⟨e',fun i=> ?_⟩
  refine Fin.cases ?_ ?_ i
  ·simp [e']
  ·intro j
   simp only [e',Equiv.trans_apply,finSuccEquiv_succ,Equiv.optionCongr_apply,
    Option.map_some,finSuccEquiv_symm_some,Fin.getElem_fin,Fin.val_succ,
    List.getElem_cons_succ]
   exact he j
 | swap x y l=>
  let i0:Fin (y::x::l).length:=⟨0,by simp⟩
  let i1:Fin (y::x::l).length:=⟨1,by simp⟩
  let e:Fin (y::x::l).length≃ Fin (x::y::l).length:=
   Equiv.swap i0 i1
  refine ⟨e,fun i=> ?_⟩
  rcases i with ⟨n,hn⟩
  match n with
  | 0=>
   have h:(e ⟨0,hn⟩).1=1:=congrArg Fin.val (Equiv.swap_apply_left i0 i1)
   simp only [Fin.getElem_fin,h]; rfl
  | 1=>
   have h:(e ⟨1,hn⟩).1=0:=congrArg Fin.val (Equiv.swap_apply_right i0 i1)
   simp only [Fin.getElem_fin,h]; rfl
  | n+2=>
   have h0:(⟨n+2,hn⟩:Fin (y::x::l).length) ≠ i0:=by
    intro h; have:=congrArg Fin.val h; simp [i0] at this
   have h1:(⟨n+2,hn⟩:Fin (y::x::l).length) ≠ i1:=by
    intro h; have:=congrArg Fin.val h; simp [i1] at this
   have h:(e ⟨n+2,hn⟩).1=n+2:=congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
   simp only [Fin.getElem_fin,h]; rfl
 | trans _ _ ih₁ ih₂=>
  rcases ih₁ with ⟨e₁,he₁⟩
  rcases ih₂ with ⟨e₂,he₂⟩
  exact ⟨e₁.trans e₂,fun i=> by simp [he₂,he₁]⟩
private lemma z271 {ks₁ ks₂:List ℕ} (hp:ks₁.Perm ks₂) (h:HasGDL ks₁):
  HasGDL ks₂:=by
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 rcases z270 hp.symm with ⟨e,he⟩
 let V:Vert ks₂→ Vert ks₁:=fun v=> ⟨e v.1,v.2.cast (he v.1).symm⟩
 have hV_inj:Injective V:=by
  intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩ hEq
  have hi:e i₁=e i₂:=congrArg Sigma.fst hEq
  have hi':i₁=i₂:=e.injective hi
  subst hi'
  have hj:j₁.cast (he i₁).symm=j₂.cast (he i₁).symm:=eq_of_heq (Sigma.mk.inj hEq).2
  have hj':j₁=j₂:=Fin.ext (by simpa using congrArg Fin.val hj)
  subst hj'; rfl
 have hV_next:∀ v,V (next v)=next (V v):=by
  intro ⟨i,j⟩
  simp only [V,next]
  exact Sigma.ext rfl (heq_of_eq (z269 (he i).symm j))
 refine z266 (fun v=> f (V v)) ?_ (hinj.comp hV_inj) ?_
 ·intro v
  rw [← hp.sum_eq]
  exact hbound (V v)
 ·intro u v huv
  apply hV_inj
  apply hdiff
  simpa [hV_next] using huv
private lemma z272:HasGDL []:=
 z266 (fun v=> Fin.elim0 v.1) (fun v=> Fin.elim0 v.1)
  (fun u=> Fin.elim0 u.1) (fun u=> Fin.elim0 u.1)
private lemma z273:¬ HasGDL [3]:=by
 intro h
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let v0:Vert [3]:=⟨⟨0,by decide⟩,⟨0,by decide⟩⟩
 let v1:Vert [3]:=⟨⟨0,by decide⟩,⟨1,by decide⟩⟩
 let v2:Vert [3]:=⟨⟨0,by decide⟩,⟨2,by decide⟩⟩
 have hn0:next v0=v1:=by decide
 have hn1:next v1=v2:=by decide
 have hn2:next v2=v0:=by decide
 have hb0:f v0 < 3:=hbound v0
 have hb1:f v1 < 3:=hbound v1
 have hb2:f v2 < 3:=hbound v2
 have h01:f v0 ≠ f v1:=fun hEq=> absurd (hinj hEq) (by decide)
 have h02:f v0 ≠ f v2:=fun hEq=> absurd (hinj hEq) (by decide)
 have h12:f v1 ≠ f v2:=fun hEq=> absurd (hinj hEq) (by decide)
 have hd01:(f v1:ℤ) - f v0 ≠ (f v2:ℤ) - f v1:=fun hEq=> by
  have:=hdiff (show (f (next v0):ℤ) - f v0=(f (next v1):ℤ) - f v1 by simpa [hn0,hn1] using hEq)
  exact absurd this (by decide)
 have hd02:(f v1:ℤ) - f v0 ≠ (f v0:ℤ) - f v2:=fun hEq=> by
  have:=hdiff (show (f (next v0):ℤ) - f v0=(f (next v2):ℤ) - f v2 by simpa [hn0,hn2] using hEq)
  exact absurd this (by decide)
 have hd12:(f v2:ℤ) - f v1 ≠ (f v0:ℤ) - f v2:=fun hEq=> by
  have:=hdiff (show (f (next v1):ℤ) - f v1=(f (next v2):ℤ) - f v2 by simpa [hn1,hn2] using hEq)
  exact absurd this (by decide)
 omega
private lemma z274 (a b c d e:ℕ)
  (ha:a < 5) (hb:b < 5) (hc:c < 5) (hd:d < 5) (he:e < 5)
  (hab:a < b) (hcd:c < d) (hce:c < e)
  (hac:a ≠ c) (had:a ≠ d) (hae:a ≠ e)
  (hbc:b ≠ c) (hbd:b ≠ d) (hbe:b ≠ e) (hde:d ≠ e)
  (h12:(b:ℤ) - a ≠ (a:ℤ) - b)
  (h13:(b:ℤ) - a ≠ (d:ℤ) - c)
  (h14:(b:ℤ) - a ≠ (e:ℤ) - d)
  (h15:(b:ℤ) - a ≠ (c:ℤ) - e)
  (h23:(a:ℤ) - b ≠ (d:ℤ) - c)
  (h24:(a:ℤ) - b ≠ (e:ℤ) - d)
  (h25:(a:ℤ) - b ≠ (c:ℤ) - e)
  (h34:(d:ℤ) - c ≠ (e:ℤ) - d)
  (h35:(d:ℤ) - c ≠ (c:ℤ) - e)
  (h45:(e:ℤ) - d ≠ (c:ℤ) - e):False:=by
 interval_cases a <;> interval_cases b <;> interval_cases c <;>
  interval_cases d <;> interval_cases e <;> omega
private lemma z275 (a b c d e:ℕ)
  (ha:a < 5) (hb:b < 5) (hc:c < 5) (hd:d < 5) (he:e < 5)
  (hab:a < b) (hac:a ≠ c) (had:a ≠ d) (hae:a ≠ e)
  (hbc:b ≠ c) (hbd:b ≠ d) (hbe:b ≠ e)
  (hcd:c ≠ d) (hce:c ≠ e) (hde:d ≠ e)
  (h12:(b:ℤ) - a ≠ (a:ℤ) - b)
  (h13:(b:ℤ) - a ≠ (d:ℤ) - c)
  (h14:(b:ℤ) - a ≠ (e:ℤ) - d)
  (h15:(b:ℤ) - a ≠ (c:ℤ) - e)
  (h23:(a:ℤ) - b ≠ (d:ℤ) - c)
  (h24:(a:ℤ) - b ≠ (e:ℤ) - d)
  (h25:(a:ℤ) - b ≠ (c:ℤ) - e)
  (h34:(d:ℤ) - c ≠ (e:ℤ) - d)
  (h35:(d:ℤ) - c ≠ (c:ℤ) - e)
  (h45:(e:ℤ) - d ≠ (c:ℤ) - e):False:=by
 by_cases hc_min:c < d∧c < e
 ·exact z274 a b c d e ha hb hc hd he hab hc_min.1 hc_min.2
   hac had hae hbc hbd hbe hde h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
 ·by_cases hd_min:d < e∧d < c
  ·exact z274 a b d e c ha hb hd he hc hab hd_min.1 hd_min.2
    had hae hac hbd hbe hbc hce.symm h12 h14 h15 h13 h24 h25 h23 h45 h34.symm h35.symm
  ·have he_min:e < c∧e < d:=by omega
   exact z274 a b e c d ha hb he hc hd hab he_min.1 he_min.2
    hae hac had hbe hbc hbd hcd h12 h15 h13 h14 h25 h23 h24 h35.symm h45.symm h34
private lemma z276:¬ HasGDL [2,3]:=by
 intro h
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let v0:Vert [2,3]:=⟨⟨0,by decide⟩,⟨0,by decide⟩⟩
 let v1:Vert [2,3]:=⟨⟨0,by decide⟩,⟨1,by decide⟩⟩
 let v2:Vert [2,3]:=⟨⟨1,by decide⟩,⟨0,by decide⟩⟩
 let v3:Vert [2,3]:=⟨⟨1,by decide⟩,⟨1,by decide⟩⟩
 let v4:Vert [2,3]:=⟨⟨1,by decide⟩,⟨2,by decide⟩⟩
 have hn0:next v0=v1:=by decide
 have hn1:next v1=v0:=by decide
 have hn2:next v2=v3:=by decide
 have hn3:next v3=v4:=by decide
 have hn4:next v4=v2:=by decide
 have hne:∀ {u v:Vert [2,3]},u ≠ v→ f u ≠ f v:=fun huv hEq=> huv (hinj hEq)
 have hdne:∀ {u v:Vert [2,3]},u ≠ v→(f (next u):ℤ) - f u ≠ (f (next v):ℤ) - f v:=
  fun huv hEq=> huv (hdiff hEq)
 have hab:f v0 ≠ f v1:=hne (by decide)
 have h12:(f v1:ℤ) - f v0 ≠ (f v0:ℤ) - f v1:=by simpa [hn0,hn1] using hdne (show v0 ≠ v1 by decide)
 have h13:(f v1:ℤ) - f v0 ≠ (f v3:ℤ) - f v2:=by simpa [hn0,hn2] using hdne (show v0 ≠ v2 by decide)
 have h14:(f v1:ℤ) - f v0 ≠ (f v4:ℤ) - f v3:=by simpa [hn0,hn3] using hdne (show v0 ≠ v3 by decide)
 have h15:(f v1:ℤ) - f v0 ≠ (f v2:ℤ) - f v4:=by simpa [hn0,hn4] using hdne (show v0 ≠ v4 by decide)
 have h23:(f v0:ℤ) - f v1 ≠ (f v3:ℤ) - f v2:=by simpa [hn1,hn2] using hdne (show v1 ≠ v2 by decide)
 have h24:(f v0:ℤ) - f v1 ≠ (f v4:ℤ) - f v3:=by simpa [hn1,hn3] using hdne (show v1 ≠ v3 by decide)
 have h25:(f v0:ℤ) - f v1 ≠ (f v2:ℤ) - f v4:=by simpa [hn1,hn4] using hdne (show v1 ≠ v4 by decide)
 have h34:(f v3:ℤ) - f v2 ≠ (f v4:ℤ) - f v3:=by simpa [hn2,hn3] using hdne (show v2 ≠ v3 by decide)
 have h35:(f v3:ℤ) - f v2 ≠ (f v2:ℤ) - f v4:=by simpa [hn2,hn4] using hdne (show v2 ≠ v4 by decide)
 have h45:(f v4:ℤ) - f v3 ≠ (f v2:ℤ) - f v4:=by simpa [hn3,hn4] using hdne (show v3 ≠ v4 by decide)
 by_cases hlt:f v0 < f v1
 ·exact z275 (f v0) (f v1) (f v2) (f v3) (f v4)
   (hbound v0) (hbound v1) (hbound v2) (hbound v3) (hbound v4)
   hlt (hne (by decide)) (hne (by decide)) (hne (by decide))
   (hne (by decide)) (hne (by decide)) (hne (by decide))
   (hne (by decide)) (hne (by decide)) (hne (by decide))
   h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
 ·exact z275 (f v1) (f v0) (f v2) (f v3) (f v4)
   (hbound v1) (hbound v0) (hbound v2) (hbound v3) (hbound v4)
   (by omega) (hne (by decide)) (hne (by decide)) (hne (by decide))
   (hne (by decide)) (hne (by decide)) (hne (by decide))
   (hne (by decide)) (hne (by decide)) (hne (by decide))
   h12.symm h23 h24 h25 h13 h14 h15 h34 h35 h45
private lemma z277 {ks:List ℕ} (h:HasGDL ks):HasGDL (2::ks):=by
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let m:=ks.sum
 let g:Vert (2::ks)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=> if j.1=0 then 0 else m+1
  | i'+1=> f ⟨⟨i',by simpa using hi⟩,j⟩+1
 have hg_bound:∀ v,g v < (2::ks).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change (if j.1=0 then 0 else m+1) < 2+m
   split_ifs <;> omega
  | succ i'=>
   have:=hbound ⟨⟨i',by simpa using hi⟩,j⟩
   change f ⟨⟨i',by simpa using hi⟩,j⟩+1 < 2+m
   omega
 have hg_inj:Injective g:=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change (if j₁.1=0 then 0 else m+1)=(if j₂.1=0 then 0 else m+1) at hEq
    have hj1:j₁.1 < 2:=j₁.2
    have hj2:j₂.1 < 2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂'=>
    change (if j₁.1=0 then 0 else m+1)=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+1 at hEq
    have:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
    split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+1=(if j₂.1=0 then 0 else m+1) at hEq
    have:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
    split_ifs at hEq <;> omega
   | succ i₂'=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hv:=hinj (show f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hg_diff0:∀ j:Fin 2,
   (g (next ⟨⟨0,by simp⟩,j⟩):ℤ) - g ⟨⟨0,by simp⟩,j⟩=
    if j.1=0 then (m+1:ℤ) else -(m+1:ℤ):=by
  intro ⟨j,hj⟩
  change ((if (finRotate 2 ⟨j,hj⟩).1=0 then 0 else m+1:ℕ):ℤ) -
   ((if j=0 then 0 else m+1:ℕ):ℤ)=_
  rw [z268]
  interval_cases j <;> simp
 have hg_diffS:∀ (i':ℕ) (hi:i'+1 < (2::ks).length) (j:Fin (ks[i']'(by simpa using hi))),
   (g (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - g ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i',by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i',by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i',by simpa using hi⟩,j⟩)+1:ℕ):ℤ) -
   ((f ⟨⟨i',by simpa using hi⟩,j⟩+1:ℕ):ℤ)=_
  omega
 refine z266 g hg_bound hg_inj ?_
 intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
 dsimp only at hEq
 cases i₁ with
 | zero=>
  cases i₂ with
  | zero=>
   rw [hg_diff0 j₁,hg_diff0 j₂] at hEq
   have hj1:j₁.1 < 2:=j₁.2
   have hj2:j₂.1 < 2:=j₂.2
   have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
   subst hj; rfl
  | succ i₂'=>
   rw [hg_diff0 j₁,hg_diffS i₂' hi₂ j₂] at hEq
   have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
   have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
   split_ifs at hEq <;> omega
 | succ i₁'=>
  cases i₂ with
  | zero=>
   rw [hg_diffS i₁' hi₁ j₁,hg_diff0 j₂] at hEq
   have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
   have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
   split_ifs at hEq <;> omega
  | succ i₂'=>
   rw [hg_diffS i₁' hi₁ j₁,hg_diffS i₂' hi₂ j₂] at hEq
   have hv:=hdiff hEq
   have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
   subst h1
   have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
   subst h2; rfl
private lemma z278 {ks:List ℕ} (k:ℕ) (hk:3≤ k) (h:HasGDL ks):
  HasGDL (2*k::ks):=by
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let m:=ks.sum
 let b:ℕ:=if (k / 2) % 2=1 then k / 2 else k / 2 - 1
 let r:ℕ→ℕ:=fun i=>
  if k % 2=1 then k - 1 - i
  else if i < b then k - 1 - i
  else if i=b then 0
  else k - i
 have hr_lt:∀ i < k,r i < k:=by
  intro i hi
  dsimp only [r,b]
  split_ifs <;> omega
 have hr_inj:∀ i₁ < k,∀ i₂ < k,r i₁=r i₂→ i₁=i₂:=by
  intro i₁ hi₁ i₂ hi₂ hEq
  dsimp only [r,b] at hEq
  split_ifs at hEq <;> omega
 have hup_inj:∀ i₁ < k,∀ i₂ < k,(r i₁:ℤ) - i₁=(r i₂:ℤ) - i₂→ i₁=i₂:=by
  intro i₁ hi₁ i₂ hi₂ hEq
  dsimp only [r,b] at hEq
  split_ifs at hEq <;> omega
 have hdn_inj:∀ i₁ < k,∀ i₂ < k,
   (r i₁:ℤ) - ((if i₁+1 < k then i₁+1 else 0:ℕ):ℤ)=
   (r i₂:ℤ) - ((if i₂+1 < k then i₂+1 else 0:ℕ):ℤ)→ i₁=i₂:=by
  intro i₁ hi₁ i₂ hi₂ hEq
  dsimp only [r,b] at hEq
  split_ifs at hEq <;> omega
 let g:Vert (2*k::ks)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=> if j.1 % 2=0 then j.1 / 2 else m+k+r (j.1 / 2)
  | i'+1=> f ⟨⟨i',by simpa using hi⟩,j⟩+k
 have hg_bound:∀ v,g v < (2*k::ks).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change (if j.1 % 2=0 then j.1 / 2 else m+k+r (j.1 / 2)) < 2*k+m
   have hj:j.1 < 2*k:=j.2
   have hrl:=hr_lt (j.1 / 2) (by omega)
   split_ifs <;> omega
  | succ i'=>
   have:=hbound ⟨⟨i',by simpa using hi⟩,j⟩
   change f ⟨⟨i',by simpa using hi⟩,j⟩+k < 2*k+m
   omega
 have hg_inj:Injective g:=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change (if j₁.1 % 2=0 then j₁.1 / 2 else m+k+r (j₁.1 / 2))=
     (if j₂.1 % 2=0 then j₂.1 / 2 else m+k+r (j₂.1 / 2)) at hEq
    have hj1:j₁.1 < 2*k:=j₁.2
    have hj2:j₂.1 < 2*k:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     split_ifs at hEq with h1 h2 h2
     ·omega
     ·omega
     ·omega
     ·have:=hr_inj (j₁.1 / 2) (by omega) (j₂.1 / 2) (by omega) (by omega)
      omega)
    subst hj; rfl
   | succ i₂'=>
    change (if j₁.1 % 2=0 then j₁.1 / 2 else m+k+r (j₁.1 / 2))=
     f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+k at hEq
    have hj1:j₁.1 < 2*k:=j₁.2
    have hb:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
    split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+k=
     (if j₂.1 % 2=0 then j₂.1 / 2 else m+k+r (j₂.1 / 2)) at hEq
    have hj2:j₂.1 < 2*k:=j₂.2
    have hb:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
    split_ifs at hEq <;> omega
   | succ i₂'=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+k=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+k at hEq
    have hv:=hinj (show f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hg_diff0:∀ j:Fin (2*k),
   (g (next ⟨⟨0,by simp⟩,j⟩):ℤ) - g ⟨⟨0,by simp⟩,j⟩=
    if j.1 % 2=0 then (m+k:ℤ)+(r (j.1 / 2):ℤ) - (j.1 / 2:ℕ)
    else -((m+k:ℤ)+(r (j.1 / 2):ℤ) -
     ((if j.1 / 2+1 < k then j.1 / 2+1 else 0:ℕ):ℤ)):=by
  intro j
  have hj:j.1 < 2*k:=j.2
  change ((if (finRotate (2*k) j).1 % 2=0 then (finRotate (2*k) j).1 / 2
    else m+k+r ((finRotate (2*k) j).1 / 2):ℕ):ℤ) -
   ((if j.1 % 2=0 then j.1 / 2 else m+k+r (j.1 / 2):ℕ):ℤ)=_
  rw [z268]
  by_cases hev:j.1 % 2=0
  ·have hlt:j.1+1 < 2*k:=by omega
   have hmod:(j.1+1) % 2 ≠ 0:=by omega
   have hdiv:(j.1+1) / 2=j.1 / 2:=by omega
   rw [if_pos hlt,if_neg hmod,if_pos hev,if_pos hev,hdiv]
   omega
  ·by_cases hlt:j.1+1 < 2*k
   ·have hmod:(j.1+1) % 2=0:=by omega
    have hdiv:(j.1+1) / 2=j.1 / 2+1:=by omega
    have hdiv_lt:j.1 / 2+1 < k:=by omega
    rw [if_pos hlt,if_pos hmod,if_neg hev,if_neg hev,if_pos hdiv_lt,hdiv]
    omega
   ·have hdiv_nlt:¬ (j.1 / 2+1 < k):=by omega
    rw [if_neg hlt,if_pos (by decide:0 % 2=0),if_neg hev,if_neg hev,if_neg hdiv_nlt]
    simp only [Nat.zero_div,Nat.cast_zero]
    omega
 have hg_diffS:∀ (i':ℕ) (hi:i'+1 < (2*k::ks).length) (j:Fin (ks[i']'(by simpa using hi))),
   (g (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - g ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i',by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i',by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i',by simpa using hi⟩,j⟩)+k:ℕ):ℤ) -
   ((f ⟨⟨i',by simpa using hi⟩,j⟩+k:ℕ):ℤ)=_
  omega
 refine z266 g hg_bound hg_inj ?_
 intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
 dsimp only at hEq
 cases i₁ with
 | zero=>
  cases i₂ with
  | zero=>
   rw [hg_diff0 j₁,hg_diff0 j₂] at hEq
   have hj1:j₁.1 < 2*k:=j₁.2
   have hj2:j₂.1 < 2*k:=j₂.2
   have hr1:=hr_lt (j₁.1 / 2) (by omega)
   have hr2:=hr_lt (j₂.1 / 2) (by omega)
   have hj:j₁=j₂:=Fin.ext (by
    by_cases h1:j₁.1 % 2=0 <;> by_cases h2:j₂.1 % 2=0
    ·rw [if_pos h1,if_pos h2] at hEq
     have:=hup_inj (j₁.1 / 2) (by omega) (j₂.1 / 2) (by omega) (by omega)
     omega
    ·rw [if_pos h1,if_neg h2] at hEq
     split_ifs at hEq <;> omega
    ·rw [if_neg h1,if_pos h2] at hEq
     split_ifs at hEq <;> omega
    ·rw [if_neg h1,if_neg h2] at hEq
     have:=hdn_inj (j₁.1 / 2) (by omega) (j₂.1 / 2) (by omega) (by omega)
     omega)
   subst hj; rfl
  | succ i₂'=>
   rw [hg_diff0 j₁,hg_diffS i₂' hi₂ j₂] at hEq
   have hj1:j₁.1 < 2*k:=j₁.2
   have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
   have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
   have hr1:=hr_lt (j₁.1 / 2) (by omega)
   split_ifs at hEq <;> omega
 | succ i₁'=>
  cases i₂ with
  | zero=>
   rw [hg_diffS i₁' hi₁ j₁,hg_diff0 j₂] at hEq
   have hj2:j₂.1 < 2*k:=j₂.2
   have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
   have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
   have hr2:=hr_lt (j₂.1 / 2) (by omega)
   split_ifs at hEq <;> omega
  | succ i₂'=>
   rw [hg_diffS i₁' hi₁ j₁,hg_diffS i₂' hi₂ j₂] at hEq
   have hv:=hdiff hEq
   have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
   subst h1
   have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
   subst h2; rfl
private lemma z279 {ks:List ℕ} (h:HasGDL ks):HasGDL (4::4::ks):=by
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let m:=ks.sum
 let c0:ℕ→ℕ:=fun j=> if j=0 then 0 else if j=1 then m+5 else if j=2 then 1 else m+7
 let c1:ℕ→ℕ:=fun j=> if j=0 then 2 else if j=1 then m+6 else if j=2 then 3 else m+4
 let g:Vert (4::4::ks)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=> c0 j.1
  | 1=> c1 j.1
  | i'+2=> f ⟨⟨i',by simpa using hi⟩,j⟩+4
 have hg_bound:∀ v,g v < (4::4::ks).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change c0 j.1 < 4+(4+m)
   have hj:j.1 < 4:=j.2
   dsimp only [c0]; split_ifs <;> omega
  | succ i=>
   cases i with
   | zero=>
    change c1 j.1 < 4+(4+m)
    have hj:j.1 < 4:=j.2
    dsimp only [c1]; split_ifs <;> omega
   | succ i'=>
    have:=hbound ⟨⟨i',by simpa using hi⟩,j⟩
    change f ⟨⟨i',by simpa using hi⟩,j⟩+4 < 4+(4+m)
    omega
 have hg_inj:Injective g:=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change c0 j₁.1=c0 j₂.1 at hEq
    have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by dsimp only [c0] at hEq; split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂=>
    cases i₂ with
    | zero=>
     change c0 j₁.1=c1 j₂.1 at hEq
     have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
     dsimp only [c0,c1] at hEq; split_ifs at hEq <;> omega
    | succ i₂'=>
     change c0 j₁.1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+4 at hEq
     have:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
     dsimp only [c0] at hEq; split_ifs at hEq <;> omega
  | succ i₁=>
   cases i₁ with
   | zero=>
    cases i₂ with
    | zero=>
     change c1 j₁.1=c0 j₂.1 at hEq
     have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
     dsimp only [c0,c1] at hEq; split_ifs at hEq <;> omega
    | succ i₂=>
     cases i₂ with
     | zero=>
      change c1 j₁.1=c1 j₂.1 at hEq
      have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
      have hj:j₁=j₂:=Fin.ext (by dsimp only [c1] at hEq; split_ifs at hEq <;> omega)
      subst hj; rfl
     | succ i₂'=>
      change c1 j₁.1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+4 at hEq
      have:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
      dsimp only [c1] at hEq; split_ifs at hEq <;> omega
   | succ i₁'=>
    cases i₂ with
    | zero=>
     change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+4=c0 j₂.1 at hEq
     have:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
     dsimp only [c0] at hEq; split_ifs at hEq <;> omega
    | succ i₂=>
     cases i₂ with
     | zero=>
      change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+4=c1 j₂.1 at hEq
      have:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
      dsimp only [c1] at hEq; split_ifs at hEq <;> omega
     | succ i₂'=>
      change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+4=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+4 at hEq
      have hv:=hinj (show f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩ by omega)
      have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
      subst h1
      have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
      subst h2; rfl
 have hg_diff0:∀ j:Fin 4,
   (g (next ⟨⟨0,by simp⟩,j⟩):ℤ) - g ⟨⟨0,by simp⟩,j⟩=
    if j.1=0 then (m+5:ℤ) else if j.1=1 then -(m+4:ℤ)
    else if j.1=2 then (m+6:ℤ) else -(m+7:ℤ):=by
  intro ⟨j,hj⟩
  change (c0 (finRotate 4 ⟨j,hj⟩).1:ℤ) - (c0 j:ℤ)=_
  rw [z268]
  interval_cases j <;> simp [c0] <;> omega
 have hg_diff1:∀ j:Fin 4,
   (g (next ⟨⟨1,by simp⟩,j⟩):ℤ) - g ⟨⟨1,by simp⟩,j⟩=
    if j.1=0 then (m+4:ℤ) else if j.1=1 then -(m+3:ℤ)
    else if j.1=2 then (m+1:ℤ) else -(m+2:ℤ):=by
  intro ⟨j,hj⟩
  change (c1 (finRotate 4 ⟨j,hj⟩).1:ℤ) - (c1 j:ℤ)=_
  rw [z268]
  interval_cases j <;> simp [c1] <;> omega
 have hg_diffS:∀ (i':ℕ) (hi:i'+2 < (4::4::ks).length) (j:Fin (ks[i']'(by simpa using hi))),
   (g (next ⟨⟨i'+2,hi⟩,j⟩):ℤ) - g ⟨⟨i'+2,hi⟩,j⟩=
    (f (next ⟨⟨i',by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i',by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i',by simpa using hi⟩,j⟩)+4:ℕ):ℤ) -
   ((f ⟨⟨i',by simpa using hi⟩,j⟩+4:ℕ):ℤ)=_
  omega
 refine z266 g hg_bound hg_inj ?_
 intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
 dsimp only at hEq
 cases i₁ with
 | zero=>
  cases i₂ with
  | zero=>
   rw [hg_diff0 j₁,hg_diff0 j₂] at hEq
   have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
   have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
   subst hj; rfl
  | succ i₂=>
   cases i₂ with
   | zero=>
    rw [hg_diff0 j₁,hg_diff1 j₂] at hEq
    split_ifs at hEq <;> omega
   | succ i₂'=>
    rw [hg_diff0 j₁,hg_diffS i₂' hi₂ j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
    have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
    split_ifs at hEq <;> omega
 | succ i₁=>
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    rw [hg_diff1 j₁,hg_diff0 j₂] at hEq
    split_ifs at hEq <;> omega
   | succ i₂=>
    cases i₂ with
    | zero=>
     rw [hg_diff1 j₁,hg_diff1 j₂] at hEq
     have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
     have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
     subst hj; rfl
    | succ i₂'=>
     rw [hg_diff1 j₁,hg_diffS i₂' hi₂ j₂] at hEq
     have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
     have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
     split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    rw [hg_diffS i₁' hi₁ j₁,hg_diff0 j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
    have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
    split_ifs at hEq <;> omega
   | succ i₂=>
    cases i₂ with
    | zero=>
     rw [hg_diffS i₁' hi₁ j₁,hg_diff1 j₂] at hEq
     have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
     have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
     split_ifs at hEq <;> omega
    | succ i₂'=>
     rw [hg_diffS i₁' hi₁ j₁,hg_diffS i₂' hi₂ j₂] at hEq
     have hv:=hdiff hEq
     have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
     subst h1
     have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
     subst h2; rfl
private lemma z280 {k:ℕ} {rest:List ℕ} (hk:2≤ k)
  (f:Vert (k::rest)→ℕ)
  (hbound:∀ v,f v < (k::rest).sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hA1:f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=1)
  (hA2:f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 1):
  ∃ f':Vert ((k+2)::rest)→ℕ,
   (∀ v,f' v < ((k+2)::rest).sum)∧
   Injective f'∧
   (Injective fun v=> (f' (next v):ℤ) - f' v)∧
   f' ⟨⟨0,by simp⟩,⟨k+1,by simp⟩⟩=0∧
   f' ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩=((k+2)::rest).sum - 2∧
   (∀ v,(f' (next v):ℤ) - f' v=-1→∃ u,(f (next u):ℤ) - f u=-1):=by
 let m:=(k::rest).sum
 have hm:2≤ m:=by simp [m]; omega
 let f':Vert ((k+2)::rest)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=>
   if hj:j.1 < k then f ⟨⟨0,by simp⟩,⟨j.1,hj⟩⟩+1
   else if j.1=k then m+1
   else 0
  | i'+1=> f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1
 have hno_max:∀ u:Vert (k::rest),(f (next u):ℤ) - f u ≠ (m - 1:ℤ):=by
  intro u hEq
  have hu1:=hbound (next u)
  have hu2:=hbound u
  have hfu:f u=0:=by omega
  have hfnu:f (next u)=m - 1:=by omega
  have hnu:next u=⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩:=hinj (by rw [hfnu,hA2])
  rcases u with ⟨⟨ui,hui⟩,uj⟩
  have hui0:ui=0:=by
   have:=congrArg (fun x=> x.1.1) hnu
   simpa [next] using this
  subst hui0
  have huj:(finRotate ((k::rest)[0]) uj).1=0:=congrArg (fun x=> x.2.1) hnu
  rw [z268] at huj
  have huj_lt:uj.1 < k:=uj.2
  have huj_last:uj.1=k - 1:=by
   change (if uj.1+1 < k then uj.1+1 else 0)=0 at huj
   split_ifs at huj <;> omega
  have heq_u:(⟨⟨0,hui⟩,uj⟩:Vert (k::rest))=⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:=
   Sigma.ext rfl (heq_of_eq (Fin.ext huj_last))
  rw [heq_u,hA1] at hfu
  omega
 have hf'_bound:∀ v,f' v < ((k+2)::rest).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change (if hj:j.1 < k then f ⟨⟨0,by simp⟩,⟨j.1,hj⟩⟩+1 else if j.1=k then m+1 else 0) < (k+2)+rest.sum
   split_ifs with hj
   ·have:=hbound ⟨⟨0,by simp⟩,⟨j.1,hj⟩⟩; rw [List.sum_cons] at this; omega
   ·change m+1 < (k+2)+rest.sum; simp only [m,List.sum_cons]; omega
   ·omega
  | succ i'=>
   have:=hbound ⟨⟨i'+1,by simpa using hi⟩,j⟩
   change f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1 < (k+2)+rest.sum
   rw [List.sum_cons] at this; omega
 have hf'_inj:Injective f':=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change (if hj:j₁.1 < k then f ⟨⟨0,by simp⟩,⟨j₁.1,hj⟩⟩+1 else if j₁.1=k then m+1 else 0)=
     (if hj:j₂.1 < k then f ⟨⟨0,by simp⟩,⟨j₂.1,hj⟩⟩+1 else if j₂.1=k then m+1 else 0) at hEq
    have hj1:j₁.1 < k+2:=j₁.2
    have hj2:j₂.1 < k+2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     by_cases h1:j₁.1 < k <;> by_cases h2:j₂.1 < k
     ·rw [dif_pos h1,dif_pos h2] at hEq
      have hv:=hinj (show f ⟨⟨0,by simp⟩,⟨j₁.1,h1⟩⟩=f ⟨⟨0,by simp⟩,⟨j₂.1,h2⟩⟩ by omega)
      exact congrArg (fun x=> x.2.1) hv
     ·rw [dif_pos h1,dif_neg h2] at hEq
      have:=hbound ⟨⟨0,by simp⟩,⟨j₁.1,h1⟩⟩; split_ifs at hEq <;> omega
     ·rw [dif_neg h1,dif_pos h2] at hEq
      have:=hbound ⟨⟨0,by simp⟩,⟨j₂.1,h2⟩⟩; split_ifs at hEq <;> omega
     ·rw [dif_neg h1,dif_neg h2] at hEq
      split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂'=>
    change (if hj:j₁.1 < k then f ⟨⟨0,by simp⟩,⟨j₁.1,hj⟩⟩+1 else if j₁.1=k then m+1 else 0)=
     f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hb:=hbound ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩
    by_cases h1:j₁.1 < k
    ·rw [dif_pos h1] at hEq
     have hv:=hinj (show f ⟨⟨0,by simp⟩,⟨j₁.1,h1⟩⟩=f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩ by omega)
     have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
    ·rw [dif_neg h1] at hEq
     split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩+1=
     (if hj:j₂.1 < k then f ⟨⟨0,by simp⟩,⟨j₂.1,hj⟩⟩+1 else if j₂.1=k then m+1 else 0) at hEq
    have hb:=hbound ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩
    by_cases h2:j₂.1 < k
    ·rw [dif_pos h2] at hEq
     have hv:=hinj (show f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩=f ⟨⟨0,by simp⟩,⟨j₂.1,h2⟩⟩ by omega)
     have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
    ·rw [dif_neg h2] at hEq
     split_ifs at hEq <;> omega
   | succ i₂'=>
    change f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩+1=f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hv:=hinj (show f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=by have:=congrArg (fun x=> x.1.1) hv; simp at this; exact this
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hf'_diff0:∀ j:Fin (k+2),
   (f' (next ⟨⟨0,by simp⟩,j⟩):ℤ) - f' ⟨⟨0,by simp⟩,j⟩=
    if hlt:j.1 < k - 1 then
     (f (next ⟨⟨0,by simp⟩,⟨j.1,by simp; omega⟩⟩):ℤ) - f ⟨⟨0,by simp⟩,⟨j.1,by simp; omega⟩⟩
    else if j.1=k - 1 then (m - 1:ℤ)
    else if j.1=k then -(m+1:ℤ)
    else (m:ℤ):=by
  intro j
  have hj:j.1 < k+2:=j.2
  change ((if h1:(finRotate (k+2) j).1 < k then f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1,h1⟩⟩+1
    else if (finRotate (k+2) j).1=k then m+1 else 0:ℕ):ℤ) -
   ((if h2:j.1 < k then f ⟨⟨0,by simp⟩,⟨j.1,h2⟩⟩+1
    else if j.1=k then m+1 else 0:ℕ):ℤ)=_
  by_cases h1:j.1 < k - 1
  ·rw [dif_pos h1]
   have hrot1:(finRotate (k+2) j).1=j.1+1:=by rw [z268]; split_ifs <;> omega
   have hrot2:(finRotate k ⟨j.1,by omega⟩).1=j.1+1:=by
    rw [z268]; simp only [Fin.val_mk]; split_ifs <;> omega
   have hj1:(finRotate (k+2) j).1 < k:=by omega
   have hjk:j.1 < k:=by omega
   rw [dif_pos hj1,dif_pos hjk]
   have hfin:(⟨(finRotate (k+2) j).1,hj1⟩:Fin k)=finRotate k ⟨j.1,by omega⟩:=
    Fin.ext (by simp only [Fin.val_mk]; rw [hrot1,hrot2])
   have hEq1:f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1,hj1⟩⟩=
     f (next ⟨⟨0,by simp⟩,⟨j.1,by simp; omega⟩⟩):=by
    congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
   rw [hEq1]; omega
  ·rw [dif_neg h1]
   by_cases h2:j.1=k - 1
   ·rw [if_pos h2]
    have hrot:(finRotate (k+2) j).1=k:=by rw [z268]; split_ifs <;> omega
    have hjk:j.1 < k:=by omega
    have hnlt:¬ (finRotate (k+2) j).1 < k:=by omega
    rw [dif_neg hnlt,if_pos hrot,dif_pos hjk]
    have hfin:(⟨j.1,hjk⟩:Fin k)=⟨k - 1,by omega⟩:=Fin.ext h2
    rw [hfin,hA1]; omega
   ·rw [if_neg h2]
    by_cases h3:j.1=k
    ·rw [if_pos h3]
     have hrot:(finRotate (k+2) j).1=k+1:=by rw [z268]; split_ifs <;> omega
     have hnlt1:¬ (finRotate (k+2) j).1 < k:=by omega
     have hne1:(finRotate (k+2) j).1 ≠ k:=by omega
     have hnlt2:¬ j.1 < k:=by omega
     rw [dif_neg hnlt1,if_neg hne1,dif_neg hnlt2,if_pos h3]
     omega
    ·rw [if_neg h3]
     have h4:j.1=k+1:=by omega
     have hrot:(finRotate (k+2) j).1=0:=by rw [z268]; split_ifs <;> omega
     have hlt0:(finRotate (k+2) j).1 < k:=by omega
     have hnlt2:¬ j.1 < k:=by omega
     rw [dif_pos hlt0,dif_neg hnlt2,if_neg h3]
     have hfin:(⟨(finRotate (k+2) j).1,hlt0⟩:Fin k)=⟨0,by omega⟩:=Fin.ext hrot
     rw [hfin,hA2]; omega
 have hf'_diffS:∀ (i':ℕ) (hi:i'+1 < ((k+2)::rest).length)
   (j:Fin (rest[i']'(by simpa using hi))),
   (f' (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - f' ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i'+1,by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i'+1,by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i'+1,by simpa using hi⟩,j⟩)+1:ℕ):ℤ) -
   ((f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1:ℕ):ℤ)=_
  omega
 refine ⟨f',hf'_bound,hf'_inj,?_,?_,?_,?_⟩
 ·intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    rw [hf'_diff0 j₁,hf'_diff0 j₂] at hEq
    have hj1:j₁.1 < k+2:=j₁.2
    have hj2:j₂.1 < k+2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     by_cases a1:j₁.1 < k - 1 <;> by_cases a2:j₂.1 < k - 1
     ·rw [dif_pos a1,dif_pos a2] at hEq
      have hv:=hdiff hEq
      exact congrArg (fun x=> x.2.1) hv
     ·rw [dif_pos a1,dif_neg a2] at hEq
      have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₁.1,by simp; omega⟩⟩)
      have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₁.1,by simp; omega⟩⟩
      split_ifs at hEq
      ·exact absurd hEq (hno_max _)
      ·omega
      ·omega
     ·rw [dif_neg a1,dif_pos a2] at hEq
      have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₂.1,by simp; omega⟩⟩)
      have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₂.1,by simp; omega⟩⟩
      split_ifs at hEq
      ·exact absurd hEq.symm (hno_max _)
      ·omega
      ·omega
     ·rw [dif_neg a1,dif_neg a2] at hEq
      split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂'=>
    rw [hf'_diff0 j₁,hf'_diffS i₂' hi₂ j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩)
    have hb2:=hbound ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩
    by_cases a1:j₁.1 < k - 1
    ·rw [dif_pos a1] at hEq
     have hv:=hdiff hEq
     have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
    ·rw [dif_neg a1] at hEq
     split_ifs at hEq
     ·exact absurd hEq.symm (hno_max _)
     ·omega
     ·omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    rw [hf'_diffS i₁' hi₁ j₁,hf'_diff0 j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩)
    have hb2:=hbound ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩
    by_cases a2:j₂.1 < k - 1
    ·rw [dif_pos a2] at hEq
     have hv:=hdiff hEq
     have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
    ·rw [dif_neg a2] at hEq
     split_ifs at hEq
     ·exact absurd hEq (hno_max _)
     ·omega
     ·omega
   | succ i₂'=>
    rw [hf'_diffS i₁' hi₁ j₁,hf'_diffS i₂' hi₂ j₂] at hEq
    have hv:=hdiff hEq
    have h1:i₁'=i₂':=by have:=congrArg (fun x=> x.1.1) hv; simp at this; exact this
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 ·change (if hj:k+1 < k then _ else if k+1=k then m+1 else 0)=0
  simp
 ·change (if hj:0 < k then f ⟨⟨0,by simp⟩,⟨0,hj⟩⟩+1 else _)=(k+2)+rest.sum - 2
  rw [dif_pos (by omega:0 < k),hA2]
  simp only [List.sum_cons]; omega
 ·intro ⟨⟨i,hi⟩,j⟩ hEq
  cases i with
  | zero=>
   rw [hf'_diff0 j] at hEq
   by_cases a1:j.1 < k - 1
   ·rw [dif_pos a1] at hEq
    exact ⟨⟨⟨0,by simp⟩,⟨j.1,by simp; omega⟩⟩,hEq⟩
   ·rw [dif_neg a1] at hEq
    split_ifs at hEq <;> omega
  | succ i'=>
   rw [hf'_diffS i' hi j] at hEq
   exact ⟨⟨⟨i'+1,by simpa using hi⟩,j⟩,hEq⟩
private lemma z281 {k:ℕ} {rest:List ℕ} (hk:2≤ k)
  (f:Vert (k::rest)→ℕ)
  (hbound:∀ v,f v < (k::rest).sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hB1:f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=0)
  (hB2:f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 2):
  ∃ f':Vert ((k+2)::rest)→ℕ,
   (∀ v,f' v < ((k+2)::rest).sum)∧
   Injective f'∧
   (Injective fun v=> (f' (next v):ℤ) - f' v)∧
   f' ⟨⟨0,by simp⟩,⟨k+1,by simp⟩⟩=1∧
   f' ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩=((k+2)::rest).sum - 1∧
   (∀ v,(f' (next v):ℤ) - f' v=-1→∃ u,(f (next u):ℤ) - f u=-1):=by
 let m:=(k::rest).sum
 have hm:2≤ m:=by simp [m]; omega
 let f':Vert ((k+2)::rest)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=>
   if j.1=0 then m+1
   else if j.1=1 then 0
   else f ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp at this ⊢; omega⟩⟩+1
  | i'+1=> f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1
 have hno_max:∀ u:Vert (k::rest),(f (next u):ℤ) - f u ≠ (m - 1:ℤ):=by
  intro u hEq
  have hu1:=hbound (next u)
  have hu2:=hbound u
  have hfu:f u=0:=by omega
  have hfnu:f (next u)=m - 1:=by omega
  have hu:u=⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:=hinj (by rw [hfu,hB1])
  have hrot:next (⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:Vert (k::rest))=
    ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩:=by
   refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
   change (finRotate k ⟨k - 1,by omega⟩).1=0
   rw [z268]; simp only [Fin.val_mk]; split_ifs <;> omega
  rw [hu,hrot,hB2] at hfnu
  omega
 have hf'_bound:∀ v,f' v < ((k+2)::rest).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change (if j.1=0 then m+1 else if j.1=1 then 0
    else f ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp at this ⊢; omega⟩⟩+1) < (k+2)+rest.sum
   split_ifs
   ·change m+1 < (k+2)+rest.sum; simp only [m,List.sum_cons]; omega
   ·omega
   ·have:=hbound ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp at this ⊢; omega⟩⟩
    rw [List.sum_cons] at this; omega
  | succ i'=>
   have:=hbound ⟨⟨i'+1,by simpa using hi⟩,j⟩
   change f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1 < (k+2)+rest.sum
   rw [List.sum_cons] at this; omega
 have hf'_inj:Injective f':=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change (if j₁.1=0 then m+1 else if j₁.1=1 then 0
     else f ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by have:=j₁.2; simp at this ⊢; omega⟩⟩+1)=
     (if j₂.1=0 then m+1 else if j₂.1=1 then 0
     else f ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by have:=j₂.2; simp at this ⊢; omega⟩⟩+1) at hEq
    have hj1:j₁.1 < k+2:=j₁.2
    have hj2:j₂.1 < k+2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     by_cases a1:j₁.1=0 <;> by_cases a2:j₂.1=0
     ·omega
     ·rw [if_pos a1,if_neg a2] at hEq
      by_cases b2:j₂.1=1
      ·rw [if_pos b2] at hEq; omega
      ·rw [if_neg b2] at hEq; have:=hbound ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩; omega
     ·rw [if_neg a1,if_pos a2] at hEq
      by_cases b1:j₁.1=1
      ·rw [if_pos b1] at hEq; omega
      ·rw [if_neg b1] at hEq; have:=hbound ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩; omega
     ·rw [if_neg a1,if_neg a2] at hEq
      by_cases b1:j₁.1=1 <;> by_cases b2:j₂.1=1
      ·omega
      ·rw [if_pos b1,if_neg b2] at hEq; omega
      ·rw [if_neg b1,if_pos b2] at hEq; omega
      ·rw [if_neg b1,if_neg b2] at hEq
       have hv:=hinj (show f ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩=
         f ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩ by omega)
       have:=congrArg (fun x=> x.2.1) hv
       simp at this; omega)
    subst hj; rfl
   | succ i₂'=>
    change (if j₁.1=0 then m+1 else if j₁.1=1 then 0
     else f ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by have:=j₁.2; simp at this ⊢; omega⟩⟩+1)=
     f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hb:=hbound ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩
    by_cases a1:j₁.1=0
    ·rw [if_pos a1] at hEq; omega
    ·rw [if_neg a1] at hEq
     by_cases b1:j₁.1=1
     ·rw [if_pos b1] at hEq; omega
     ·rw [if_neg b1] at hEq
      have hv:=hinj (show f ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by have:=j₁.2; simp at this ⊢; omega⟩⟩=
        f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩ by omega)
      have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩+1=
     (if j₂.1=0 then m+1 else if j₂.1=1 then 0
     else f ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by have:=j₂.2; simp at this ⊢; omega⟩⟩+1) at hEq
    have hb:=hbound ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩
    by_cases a2:j₂.1=0
    ·rw [if_pos a2] at hEq; omega
    ·rw [if_neg a2] at hEq
     by_cases b2:j₂.1=1
     ·rw [if_pos b2] at hEq; omega
     ·rw [if_neg b2] at hEq
      have hv:=hinj (show f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩=
        f ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by have:=j₂.2; simp at this ⊢; omega⟩⟩ by omega)
      have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
   | succ i₂'=>
    change f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩+1=f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hv:=hinj (show f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩=
      f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=by have:=congrArg (fun x=> x.1.1) hv; simp at this; exact this
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hf'_diff0:∀ j:Fin (k+2),
   (f' (next ⟨⟨0,by simp⟩,j⟩):ℤ) - f' ⟨⟨0,by simp⟩,j⟩=
    if j.1=0 then -(m+1:ℤ)
    else if j.1=1 then (m - 1:ℤ)
    else if j.1=k+1 then (m:ℤ)
    else (f (next ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp; omega⟩⟩):ℤ) -
     f ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp; omega⟩⟩:=by
  intro j
  have hj:j.1 < k+2:=j.2
  change ((if (finRotate (k+2) j).1=0 then m+1 else if (finRotate (k+2) j).1=1 then 0
    else f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1 - 2,by have:=(finRotate (k+2) j).2; simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩+1:ℕ):ℤ) -
   ((if j.1=0 then m+1 else if j.1=1 then 0
    else f ⟨⟨0,by simp⟩,⟨j.1 - 2,by simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩+1:ℕ):ℤ)=_
  by_cases h0:j.1=0
  ·rw [if_pos h0]
   have hrot:(finRotate (k+2) j).1=1:=by rw [z268]; split_ifs <;> omega
   rw [if_neg (by omega:(finRotate (k+2) j).1 ≠ 0),if_pos hrot,if_pos h0]
   omega
  ·rw [if_neg h0]
   by_cases h1:j.1=1
   ·rw [if_pos h1]
    have hrot:(finRotate (k+2) j).1=2:=by rw [z268]; split_ifs <;> omega
    rw [if_neg (by omega:(finRotate (k+2) j).1 ≠ 0),
     if_neg (by omega:(finRotate (k+2) j).1 ≠ 1),if_neg h0,if_pos h1]
    have hfin:(⟨(finRotate (k+2) j).1 - 2,by omega⟩:Fin k)=⟨0,by omega⟩:=
     Fin.ext (by simp only [Fin.val_mk]; omega)
    have hEq1:f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1 - 2,by have:=(finRotate (k+2) j).2; simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩=
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩:=by
     congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
    rw [hEq1,hB2]; omega
   ·rw [if_neg h1]
    by_cases hlast:j.1=k+1
    ·rw [if_pos hlast]
     have hrot:(finRotate (k+2) j).1=0:=by rw [z268]; split_ifs <;> omega
     rw [if_pos hrot,if_neg h0,if_neg h1]
     have hfin:(⟨j.1 - 2,by omega⟩:Fin k)=⟨k - 1,by omega⟩:=
      Fin.ext (by simp only [Fin.val_mk]; omega)
     have hEq1:f ⟨⟨0,by simp⟩,⟨j.1 - 2,by simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩=
       f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:=by
      congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
     rw [hEq1,hB1]; omega
    ·rw [if_neg hlast]
     have hrot:(finRotate (k+2) j).1=j.1+1:=by rw [z268]; split_ifs <;> omega
     rw [if_neg (by omega:(finRotate (k+2) j).1 ≠ 0),
      if_neg (by omega:(finRotate (k+2) j).1 ≠ 1),if_neg h0,if_neg h1]
     have hrotk:(finRotate k ⟨j.1 - 2,by omega⟩).1=j.1 - 1:=by
      rw [z268]; simp only [Fin.val_mk]; split_ifs <;> omega
     have hfin:(⟨(finRotate (k+2) j).1 - 2,by omega⟩:Fin k)=
       finRotate k ⟨j.1 - 2,by omega⟩:=
      Fin.ext (by simp only [Fin.val_mk]; rw [hrot,hrotk]; omega)
     have hEq1:f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1 - 2,by have:=(finRotate (k+2) j).2; simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩=
       f (next ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp; omega⟩⟩):=by
      congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
     rw [hEq1]; omega
 have hf'_diffS:∀ (i':ℕ) (hi:i'+1 < ((k+2)::rest).length)
   (j:Fin (rest[i']'(by simpa using hi))),
   (f' (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - f' ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i'+1,by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i'+1,by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i'+1,by simpa using hi⟩,j⟩)+1:ℕ):ℤ) -
   ((f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1:ℕ):ℤ)=_
  omega
 refine ⟨f',hf'_bound,hf'_inj,?_,?_,?_,?_⟩
 ·intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    rw [hf'_diff0 j₁,hf'_diff0 j₂] at hEq
    have hj1:j₁.1 < k+2:=j₁.2
    have hj2:j₂.1 < k+2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     by_cases a1:j₁.1=0 <;> by_cases a2:j₂.1=0
     ·omega
     ·rw [if_pos a1,if_neg a2] at hEq
      have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩)
      have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩
      split_ifs at hEq <;> omega
     ·rw [if_neg a1,if_pos a2] at hEq
      have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩)
      have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩
      split_ifs at hEq <;> omega
     ·rw [if_neg a1,if_neg a2] at hEq
      by_cases b1:j₁.1=1 <;> by_cases b2:j₂.1=1
      ·omega
      ·rw [if_pos b1,if_neg b2] at hEq
       by_cases c2:j₂.1=k+1
       ·rw [if_pos c2] at hEq; omega
       ·rw [if_neg c2] at hEq; exact absurd hEq.symm (hno_max _)
      ·rw [if_neg b1,if_pos b2] at hEq
       by_cases c1:j₁.1=k+1
       ·rw [if_pos c1] at hEq; omega
       ·rw [if_neg c1] at hEq; exact absurd hEq (hno_max _)
      ·rw [if_neg b1,if_neg b2] at hEq
       by_cases c1:j₁.1=k+1 <;> by_cases c2:j₂.1=k+1
       ·omega
       ·rw [if_pos c1,if_neg c2] at hEq
        have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩)
        have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩
        omega
       ·rw [if_neg c1,if_pos c2] at hEq
        have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩)
        have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩
        omega
       ·rw [if_neg c1,if_neg c2] at hEq
        have hv:=hdiff hEq
        have:=congrArg (fun x=> x.2.1) hv
        simp at this; omega)
    subst hj; rfl
   | succ i₂'=>
    rw [hf'_diff0 j₁,hf'_diffS i₂' hi₂ j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩)
    have hb2:=hbound ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩
    by_cases a1:j₁.1=0
    ·rw [if_pos a1] at hEq; omega
    ·rw [if_neg a1] at hEq
     by_cases b1:j₁.1=1
     ·rw [if_pos b1] at hEq; exact absurd hEq.symm (hno_max _)
     ·rw [if_neg b1] at hEq
      by_cases c1:j₁.1=k+1
      ·rw [if_pos c1] at hEq; omega
      ·rw [if_neg c1] at hEq
       have hv:=hdiff hEq
       have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
  | succ i₁'=>
   cases i₂ with
   | zero=>
    rw [hf'_diffS i₁' hi₁ j₁,hf'_diff0 j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩)
    have hb2:=hbound ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩
    by_cases a2:j₂.1=0
    ·rw [if_pos a2] at hEq; omega
    ·rw [if_neg a2] at hEq
     by_cases b2:j₂.1=1
     ·rw [if_pos b2] at hEq; exact absurd hEq (hno_max _)
     ·rw [if_neg b2] at hEq
      by_cases c2:j₂.1=k+1
      ·rw [if_pos c2] at hEq; omega
      ·rw [if_neg c2] at hEq
       have hv:=hdiff hEq
       have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
   | succ i₂'=>
    rw [hf'_diffS i₁' hi₁ j₁,hf'_diffS i₂' hi₂ j₂] at hEq
    have hv:=hdiff hEq
    have h1:i₁'=i₂':=by have:=congrArg (fun x=> x.1.1) hv; simp at this; exact this
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 ·change (if k+1=0 then m+1 else if k+1=1 then 0
   else f ⟨⟨0,by simp⟩,⟨k+1 - 2,by simp; omega⟩⟩+1)=1
  rw [if_neg (by omega),if_neg (by omega)]
  have hEq1:f ⟨⟨0,by simp⟩,⟨k+1 - 2,by simp; omega⟩⟩=
    f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:=rfl
  rw [hEq1,hB1]
 ·change m+1=(k+2)+rest.sum - 1
  simp only [m,List.sum_cons]; omega
 ·intro ⟨⟨i,hi⟩,j⟩ hEq
  cases i with
  | zero=>
   rw [hf'_diff0 j] at hEq
   by_cases a1:j.1=0
   ·rw [if_pos a1] at hEq; omega
   ·rw [if_neg a1] at hEq
    by_cases b1:j.1=1
    ·rw [if_pos b1] at hEq; omega
    ·rw [if_neg b1] at hEq
     by_cases c1:j.1=k+1
     ·rw [if_pos c1] at hEq; omega
     ·rw [if_neg c1] at hEq
      exact ⟨⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero] at this ⊢; omega⟩⟩,hEq⟩
  | succ i'=>
   rw [hf'_diffS i' hi j] at hEq
   exact ⟨⟨⟨i'+1,by simpa using hi⟩,j⟩,hEq⟩
private lemma z282 {k:ℕ} {rest:List ℕ} (hk:2≤ k) (t:ℕ)
  (f:Vert (k::rest)→ℕ)
  (hbound:∀ v,f v < (k::rest).sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hstate:(f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=1∧
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 1)∨
     (f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=0∧
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 2))
  (hno_neg1:∀ v,(f (next v):ℤ) - f v ≠ -1):
  ∃ f':Vert ((k+2*t)::rest)→ℕ,
   (∀ v,f' v < ((k+2*t)::rest).sum)∧
   Injective f'∧
   (Injective fun v=> (f' (next v):ℤ) - f' v)∧
   (∀ v,(f' (next v):ℤ) - f' v ≠ -1):=by
 induction t generalizing k f with
 | zero=>
  exact ⟨f,hbound,hinj,hdiff,hno_neg1⟩
 | succ t ih=>
  have heq:k+2+2*t=k+2*(t+1):=by omega
  rw [← heq]
  rcases hstate with ⟨hA1,hA2⟩ | ⟨hB1,hB2⟩
  ·rcases z280 hk f hbound hinj hdiff hA1 hA2 with
    ⟨f1,hb1,hi1,hd1,hs1,hs2,hneg1⟩
   exact ih (by omega:2≤ k+2) f1 hb1 hi1 hd1 (Or.inr ⟨hs1,hs2⟩)
    (fun v hv=> by rcases hneg1 v hv with ⟨u,hu⟩; exact hno_neg1 u hu)
  ·rcases z281 hk f hbound hinj hdiff hB1 hB2 with
    ⟨f1,hb1,hi1,hd1,hs1,hs2,hneg1⟩
   exact ih (by omega:2≤ k+2) f1 hb1 hi1 hd1 (Or.inl ⟨hs1,hs2⟩)
    (fun v hv=> by rcases hneg1 v hv with ⟨u,hu⟩; exact hno_neg1 u hu)
private lemma z283 {k:ℕ} {rest:List ℕ} (hk:2≤ k) (t:ℕ)
  (f:Vert (k::rest)→ℕ)
  (hbound:∀ v,f v < (k::rest).sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hstate:(f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=1∧
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 1)∨
     (f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=0∧
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 2)):
  HasGDL ((k+2*t)::rest):=by
 induction t generalizing k f with
 | zero=> exact z266 f hbound hinj hdiff
 | succ t ih=>
  have heq:k+2+2*t=k+2*(t+1):=by omega
  rw [← heq]
  rcases hstate with ⟨hA1,hA2⟩ | ⟨hB1,hB2⟩
  ·rcases z280 hk f hbound hinj hdiff hA1 hA2 with
    ⟨f1,hb1,hi1,hd1,hs1,hs2,_⟩
   exact ih (by omega) f1 hb1 hi1 hd1 (Or.inr ⟨hs1,hs2⟩)
  ·rcases z281 hk f hbound hinj hdiff hB1 hB2 with
    ⟨f1,hb1,hi1,hd1,hs1,hs2,_⟩
   exact ih (by omega) f1 hb1 hi1 hd1 (Or.inl ⟨hs1,hs2⟩)
private lemma z284:HasGDL [4]:=by
 let f:Vert [4]→ℕ:=fun v=>
  match v.2.1 with | 0=> 0 | 1=> 1 | 2=> 3 | _=> 2
 refine z266 f ?_ ?_ ?_
 ·intro ⟨i,j⟩; fin_cases i; fin_cases j <;> decide
 ·intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
 ·intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
private lemma z285:HasGDL [2,2,3]:=by
 let f:Vert [2,2,3]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 0 | 0,_=> 3
  | 1,0=> 2 | 1,_=> 4
  | _,0=> 1 | _,1=> 5 | _,_=> 6
 refine z266 f ?_ ?_ ?_
 ·intro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide
 ·intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
 ·intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
private lemma z286:HasGDL [4,4,3]:=by
 let f:Vert [4,4,3]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 5 | 0,1=> 6 | 0,2=> 0 | 0,_=> 2
  | 1,0=> 7 | 1,1=> 3 | 1,2=> 10 | 1,_=> 8
  | _,0=> 1 | _,1=> 9 | _,_=> 4
 refine z266 f ?_ ?_ ?_
 ·intro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide
 ·intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
 ·intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
private lemma z287:HasGDL [3,3]:=by
 let f:Vert [3,3]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 0 | 0,1=> 1 | 0,_=> 3
  | _,0=> 2 | _,1=> 5 | _,_=> 4
 refine z266 f ?_ ?_ ?_
 ·intro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide
 ·intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
 ·intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
private lemma z288 (t:ℕ) (ht:2≤ t):HasGDL [2*t,3]:=by
 let f:Vert [4,3]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 6 | 0,1=> 0 | 0,2=> 3 | 0,_=> 1
  | _,0=> 2 | _,1=> 4 | _,_=> 5
 have hres:=z283 (by omega:2≤4) (t - 2) f
  (by intro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide)
  (by intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide)
  (by intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide)
  (Or.inl ⟨rfl,rfl⟩)
 have heq:4+2*(t - 2)=2*t:=by omega
 rwa [heq] at hres
private lemma z289 (t:ℕ) (ht:1≤ t):HasGDL [4,2*t+1]:=by
 let f:Vert [3,4]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 6 | 0,1=> 3 | 0,_=> 1
  | _,0=> 0 | _,1=> 2 | _,2=> 5 | _,_=> 4
 have hres:=z283 (by omega:2≤3) (t - 1) f
  (by intro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide)
  (by intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide)
  (by intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide)
  (Or.inl ⟨rfl,rfl⟩)
 have heq:3+2*(t - 1)=2*t+1:=by omega
 rw [heq] at hres
 exact z271 (List.Perm.swap 4 (2*t+1) []) hres
private lemma z290 (a:ℕ) (ha:2≤ a):
  ∃ f:Vert [2*a+1]→ℕ,
   (∀ v,f v < [2*a+1].sum)∧
   Injective f∧
   (Injective fun v=> (f (next v):ℤ) - f v)∧
   (∀ v,(f (next v):ℤ) - f v ≠ -1):=by
 let f:Vert [5]→ℕ:=fun ⟨_,j⟩=>
  match j.1 with | 0=> 4 | 1=> 0 | 2=> 2 | 3=> 3 | _=> 1
 have hres:=z282 (by omega:2≤5) (a - 2) f
  (by intro ⟨i,j⟩; fin_cases i; fin_cases j <;> decide)
  (by intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> decide)
  (by intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> decide)
  (Or.inl ⟨rfl,rfl⟩)
  (by intro ⟨i,j⟩; fin_cases i; fin_cases j <;> decide)
 have heq:5+2*(a - 2)=2*a+1:=by omega
 rwa [heq] at hres
private lemma z291 (n:ℕ) (hn:2≤ n) (hne3:n ≠ 3):HasGDL [n]:=by
 by_cases hev:n % 2=0
 ·by_cases h2:n=2
  ·subst h2; exact z277 z272
  ·by_cases h4:n=4
   ·subst h4; exact z284
   ·have hk:3≤ n / 2:=by omega
    have heq:2*(n / 2)=n:=by omega
    rw [← heq]
    exact z278 (n / 2) hk z272
 ·have ha:2≤ n / 2:=by omega
  have heq:2*(n / 2)+1=n:=by omega
  rw [← heq]
  rcases z290 (n / 2) ha with ⟨f,hb,hi,hd,_⟩
  exact z266 f hb hi hd
private lemma z292 {ks:List ℕ} (hm:1≤ ks.sum)
  (f:Vert ks→ℕ)
  (hbound:∀ v,f v < ks.sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hno1:∀ v,(f (next v):ℤ) - f v ≠ 1):
  ∃ f':Vert (3::ks)→ℕ,
   (∀ v,f' v < (3::ks).sum)∧
   Injective f'∧
   (Injective fun v=> (f' (next v):ℤ) - f' v)∧
   f' ⟨⟨0,by simp⟩,⟨2,by simp⟩⟩=0∧
   f' ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩=(3::ks).sum - 2:=by
 let m:=ks.sum
 let c0:ℕ→ℕ:=fun j=> if j=0 then m+1 else if j=1 then m+2 else 0
 let f':Vert (3::ks)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=> c0 j.1
  | i'+1=> f ⟨⟨i',by simpa using hi⟩,j⟩+1
 have hf'_bound:∀ v,f' v < (3::ks).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change c0 j.1 < 3+m
   dsimp only [c0]; split_ifs <;> omega
  | succ i'=>
   have:=hbound ⟨⟨i',by simpa using hi⟩,j⟩
   change f ⟨⟨i',by simpa using hi⟩,j⟩+1 < 3+m
   omega
 have hf'_inj:Injective f':=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change c0 j₁.1=c0 j₂.1 at hEq
    have hj1:j₁.1 < 3:=j₁.2; have hj2:j₂.1 < 3:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by dsimp only [c0] at hEq; split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂'=>
    change c0 j₁.1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+1 at hEq
    have:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
    dsimp only [c0] at hEq; split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+1=c0 j₂.1 at hEq
    have:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
    dsimp only [c0] at hEq; split_ifs at hEq <;> omega
   | succ i₂'=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hv:=hinj (show f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hf'_diff0:∀ j:Fin 3,
   (f' (next ⟨⟨0,by simp⟩,j⟩):ℤ) - f' ⟨⟨0,by simp⟩,j⟩=
    if j.1=0 then 1 else if j.1=1 then -(m+2:ℤ) else (m+1:ℤ):=by
  intro ⟨j,hj⟩
  change (c0 (finRotate 3 ⟨j,hj⟩).1:ℤ) - (c0 j:ℤ)=_
  rw [z268]
  interval_cases j <;> simp [c0] <;> omega
 have hf'_diffS:∀ (i':ℕ) (hi:i'+1 < (3::ks).length) (j:Fin (ks[i']'(by simpa using hi))),
   (f' (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - f' ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i',by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i',by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i',by simpa using hi⟩,j⟩)+1:ℕ):ℤ) -
   ((f ⟨⟨i',by simpa using hi⟩,j⟩+1:ℕ):ℤ)=_
  omega
 refine ⟨f',hf'_bound,hf'_inj,?_,rfl,by change m+1=3+m - 2; omega⟩
 intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
 dsimp only at hEq
 cases i₁ with
 | zero=>
  cases i₂ with
  | zero=>
   rw [hf'_diff0 j₁,hf'_diff0 j₂] at hEq
   have hj1:j₁.1 < 3:=j₁.2; have hj2:j₂.1 < 3:=j₂.2
   have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
   subst hj; rfl
  | succ i₂'=>
   rw [hf'_diff0 j₁,hf'_diffS i₂' hi₂ j₂] at hEq
   have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
   have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
   split_ifs at hEq
   ·exact absurd hEq.symm (hno1 _)
   ·omega
   ·omega
 | succ i₁'=>
  cases i₂ with
  | zero=>
   rw [hf'_diffS i₁' hi₁ j₁,hf'_diff0 j₂] at hEq
   have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
   have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
   split_ifs at hEq
   ·exact absurd hEq (hno1 _)
   ·omega
   ·omega
  | succ i₂'=>
   rw [hf'_diffS i₁' hi₁ j₁,hf'_diffS i₂' hi₂ j₂] at hEq
   have hv:=hdiff hEq
   have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
   subst h1
   have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
   subst h2; rfl
private lemma z293 (a b:ℕ) (ha:1≤ a) (hb:1≤ b):
  HasGDL [2*a+1,2*b+1]:=by
 by_cases ha1:a=1
 ·subst ha1
  by_cases hb1:b=1
  ·subst hb1; exact z287
  ·have hb2:2≤ b:=by omega
   rcases z290 b hb2 with ⟨f,hbound,hinj,hdiff,hno_neg1⟩
   let m:=[2*b+1].sum
   let f_rev:Vert [2*b+1]→ℕ:=fun v=> m - 1 - f v
   have hrev_bound:∀ v,f_rev v < m:=fun v=> by have:=hbound v; dsimp only [f_rev]; omega
   have hrev_inj:Injective f_rev:=fun u v hEq=> by
    have:=hbound u; have:=hbound v; dsimp only [f_rev] at hEq; exact hinj (by omega)
   have hrev_diff_eq:∀ v,(f_rev (next v):ℤ) - f_rev v=-((f (next v):ℤ) - f v):=
    fun v=> by have:=hbound (next v); have:=hbound v; dsimp only [f_rev]; omega
   have hrev_diff:Injective fun v=> (f_rev (next v):ℤ) - f_rev v:=by
    intro u v hEq; dsimp only at hEq; rw [hrev_diff_eq,hrev_diff_eq] at hEq
    exact hdiff (show (f (next u):ℤ) - f u=(f (next v):ℤ) - f v by omega)
   have hrev_no1:∀ v,(f_rev (next v):ℤ) - f_rev v ≠ 1:=by
    intro v hEq; rw [hrev_diff_eq] at hEq; exact hno_neg1 v (by omega)
   rcases z292 (by simp) f_rev hrev_bound hrev_inj hrev_diff hrev_no1 with
    ⟨f',hb',hi',hd',_,_⟩
   exact z266 f' hb' hi' hd'
 ·have ha2:2≤ a:=by omega
  rcases z290 a ha2 with ⟨f,hbound,hinj,hdiff,hno_neg1⟩
  let m:=[2*a+1].sum
  let f_rev:Vert [2*a+1]→ℕ:=fun v=> m - 1 - f v
  have hrev_bound:∀ v,f_rev v < m:=fun v=> by have:=hbound v; dsimp only [f_rev]; omega
  have hrev_inj:Injective f_rev:=fun u v hEq=> by
   have:=hbound u; have:=hbound v; dsimp only [f_rev] at hEq; exact hinj (by omega)
  have hrev_diff_eq:∀ v,(f_rev (next v):ℤ) - f_rev v=-((f (next v):ℤ) - f v):=
   fun v=> by have:=hbound (next v); have:=hbound v; dsimp only [f_rev]; omega
  have hrev_diff:Injective fun v=> (f_rev (next v):ℤ) - f_rev v:=by
   intro u v hEq; dsimp only at hEq; rw [hrev_diff_eq,hrev_diff_eq] at hEq
   exact hdiff (show (f (next u):ℤ) - f u=(f (next v):ℤ) - f v by omega)
  have hrev_no1:∀ v,(f_rev (next v):ℤ) - f_rev v ≠ 1:=by
   intro v hEq; rw [hrev_diff_eq] at hEq; exact hno_neg1 v (by omega)
  rcases z292 (by simp) f_rev hrev_bound hrev_inj hrev_diff hrev_no1 with
   ⟨f',hb',hi',hd',hB1,hB2⟩
  have hres:=z283 (by omega:2≤3) (b - 1) f' hb' hi' hd' (Or.inr ⟨hB1,hB2⟩)
  have heq:3+2*(b - 1)=2*b+1:=by omega
  rw [heq] at hres
  exact z271 (List.Perm.swap (2*a+1) (2*b+1) []) hres
private lemma z294 {ks:List ℕ} {a:ℕ}:
  (ks:Multiset ℕ)={a}↔ks.Perm [a]:=by
 constructor
 ·intro h
  exact Multiset.coe_eq_coe.mp (by simpa using h)
 ·intro h
  simpa using Multiset.coe_eq_coe.mpr h
private lemma z295 {ks:List ℕ} {a b:ℕ}:
  (ks:Multiset ℕ)={a,b}↔ks.Perm [a,b]:=by
 have heq:({a,b}:Multiset ℕ)=([a,b]:List ℕ):=rfl
 rw [heq,Multiset.coe_eq_coe]
private lemma z296 {ks:List ℕ} {a:ℕ} (ha:a∈ks):
  ∃ rest:List ℕ,ks.Perm (a::rest):=
 ⟨ks.erase a,List.perm_cons_erase ha⟩
private lemma z297 (h1:H1) (h2:H2):
  ∀ n:ℕ,∀ ks:List ℕ,ks.length=n→(∀ k∈ks,2≤ k)→
   ¬ ((ks:Multiset ℕ)={3}∨(ks:Multiset ℕ)={2,3})→ HasGDL ks:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih=>
  intro ks hlen hge hne
  by_cases hev:∃ k∈ks,k % 2=0∧k ≠ 4
  ·rcases hev with ⟨k,hk_mem,hk_ev,hk_ne4⟩
   have hk_ge:2≤ k:=hge k hk_mem
   rcases z296 hk_mem with ⟨rest,hperm⟩
   have hlen_rest:rest.length < n:=by
    have:=hperm.length_eq; simp at this; omega
   have hge_rest:∀ x∈rest,2≤ x:=fun x hx=>
    hge x (hperm.mem_iff.mpr (List.mem_cons_of_mem k hx))
   by_cases hbad:(rest:Multiset ℕ)={3}∨(rest:Multiset ℕ)={2,3}
   ·rcases hbad with h3 | h23
    ·have hp3:rest.Perm [3]:=z294.mp h3
     have hks:ks.Perm [k,3]:=hperm.trans (hp3.cons k)
     by_cases hk2:k=2
     ·subst hk2
      exact absurd (Or.inr (z295.mpr hks)) hne
     ·have ht:3≤ k / 2:=by omega
      have heq:2*(k / 2)=k:=by omega
      have hgoal:HasGDL [k,3]:=by
       rw [← heq]; exact z288 (k / 2) (by omega)
      exact z271 hks.symm hgoal
    ·have hp23:rest.Perm [2,3]:=z295.mp h23
     have hks:ks.Perm [k,2,3]:=hperm.trans (hp23.cons k)
     by_cases hk2:k=2
     ·subst hk2
      exact z271 hks.symm z285
     ·have ht:3≤ k / 2:=by omega
      have heq:2*(k / 2)=k:=by omega
      have hgoal:HasGDL [2,k,3]:=by
       apply z277
       rw [← heq]; exact z288 (k / 2) (by omega)
      exact z271 ((List.Perm.swap k 2 [3]).trans hks.symm) hgoal
   ·have hrest_gdl:HasGDL rest:=ih rest.length hlen_rest rest rfl hge_rest hbad
    have hcons:HasGDL (k::rest):=by
     by_cases hk2:k=2
     ·subst hk2; exact z277 hrest_gdl
     ·have ht:3≤ k / 2:=by omega
      have heq:2*(k / 2)=k:=by omega
      rw [← heq]; exact z278 (k / 2) ht hrest_gdl
    exact z271 hperm.symm hcons
  ·push Not at hev
   by_cases h4:4∈ks
   ·rcases z296 h4 with ⟨rest,hperm⟩
    by_cases h4':4∈rest
    ·rcases z296 h4' with ⟨rest2,hperm2⟩
     have hks:ks.Perm (4::4::rest2):=hperm.trans (hperm2.cons 4)
     have hlen2:rest2.length < n:=by
      have:=hks.length_eq; simp at this; omega
     have hge2:∀ x∈rest2,2≤ x:=fun x hx=>
      hge x (hks.mem_iff.mpr (by simp [hx]))
     by_cases hbad2:(rest2:Multiset ℕ)={3}∨(rest2:Multiset ℕ)={2,3}
     ·rcases hbad2 with h3 | h23
      ·have hp3:rest2.Perm [3]:=z294.mp h3
       have hks3:ks.Perm [4,4,3]:=hks.trans ((hp3.cons 4).cons 4)
       exact z271 hks3.symm z286
      ·have hp23:rest2.Perm [2,3]:=z295.mp h23
       have h2mem:2∈ks:=hks.mem_iff.mpr (by simp [hp23.mem_iff])
       exact absurd (hev 2 h2mem (by decide)) (by decide)
     ·have hrest2_gdl:HasGDL rest2:=ih rest2.length hlen2 rest2 rfl hge2 hbad2
      exact z271 hks.symm (z279 hrest2_gdl)
    ·have hodd:∀ k∈rest,3≤ k∧k % 2=1:=by
      intro k hk
      have hk_mem:k∈ks:=hperm.mem_iff.mpr (List.mem_cons_of_mem 4 hk)
      have hk_ge:2≤ k:=hge k hk_mem
      have hk_ne4:k ≠ 4:=fun hEq=> h4' (hEq ▸ hk)
      have hk_odd:k % 2=1:=by
       by_contra hnot
       have:k % 2=0:=by omega
       exact hk_ne4 (hev k hk_mem this)
      exact ⟨by omega,hk_odd⟩
     match rest with
     | []=> exact z271 hperm.symm z284
     | [a]=>
      have ha:=hodd a (by simp)
      have heq:2*(a / 2)+1=a:=by omega
      have hgoal:HasGDL [4,a]:=by
       rw [← heq]; exact z289 (a / 2) (by omega)
      exact z271 hperm.symm hgoal
     | a::b::tail=>
      exact z271 hperm.symm (h2 (a::b::tail) (by simp) hodd)
   ·have hodd:∀ k∈ks,3≤ k∧k % 2=1:=by
     intro k hk
     have hk_ge:2≤ k:=hge k hk
     have hk_ne4:k ≠ 4:=fun hEq=> h4 (hEq ▸ hk)
     have hk_odd:k % 2=1:=by
      by_contra hnot
      have:k % 2=0:=by omega
      exact hk_ne4 (hev k hk this)
     exact ⟨by omega,hk_odd⟩
    match ks with
    | []=> exact z272
    | [a]=>
     have ha:=hodd a (by simp)
     have hne3:a ≠ 3:=by
      intro h3; subst h3
      exact hne (Or.inl rfl)
     exact z291 a (by omega) hne3
    | [a,b]=>
     have ha:=hodd a (by simp)
     have hb:=hodd b (by simp)
     have hea:2*(a / 2)+1=a:=by omega
     have heb:2*(b / 2)+1=b:=by omega
     rw [← hea,← heb]
     exact z293 (a / 2) (b / 2) (by omega) (by omega)
    | a::b::c::tail=>
     exact h1 (a::b::c::tail) (by simp) hodd
theorem main:H1→ H2→ type_of% @OMA.S_arxiv_1908_11300.main:=by
 intro h1 h2 ks hge
 constructor
 ·intro hgdl hbad
  rcases hbad with h3 | h23
  ·exact z273 (z271 (z294.mp h3) hgdl)
  ·exact z276 (z271 (z295.mp h23) hgdl)
 ·intro hne
  exact z297 h1 h2 ks.length ks rfl hge hne
end
end OMA.R_arxiv_1908_11300_R1
theorem OMA.solution:type_of% @OMA.S_arxiv_1908_11300.main:=
 OMA.R_arxiv_1908_11300_R1.main
  (C3.RP.z264 C3.RC.coverage)
  (C3.RP.z265 C3.RC.coverage)

end
