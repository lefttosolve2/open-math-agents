/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini, Pim Otte, Brandon Dolan (bdolan02)

Exact Lean 4 proof of `OMA.R_opg_universal_steiner_triple_systems_R1.H3`:
every Steiner triple system of order 13 is universal (every finite simple cubic graph
admits a proper edge-coloring whose incident triples are blocks of `S`).

Mathematical sources and attribution:
- D. Král', E. Máčajová, A. Pór, J.-S. Sereni, "Universal Steiner triple systems",
  Canadian Journal of Mathematics 62(2), 2010, pp. 355–381 (doi:10.4153/CJM-2010-021-9).
- M. Pavone, "The two Steiner triple systems of order 13 and their automorphism groups",
  Ars Mathematica Contemporanea / ADAM (2023), Table 1 (two isomorphism classes).
- F. Holroyd, M. Škoviera, "Colouring of cubic graphs by Steiner triple systems",
  Journal of Combinatorial Theory, Series B 91 (2004), 57–66.
- Reduction `opg-universal-steiner-triple-systems.R1` by @Ciphore.
- Graph coloring formalization adapted from our accepted H1 proof (`bdolan02`),
  generalized to arbitrary `S` with `UniversalConfigs S` without cyclic translation,
  and combined with our certified two-class classification of all `STS(13)`.
-/
import OMAReductions.R_opg_universal_steiner_triple_systems_R1
abbrev _mS:=@Finset.mem_singleton
abbrev _mN:=@Finset.mem_inter
abbrev _mF:=@Finset.mem_filter
abbrev _mI:=@Finset.mem_insert
abbrev _mG:=@Finset.mem_image
abbrev _mC:=@Finset.mem_compl
abbrev _mU:=@Finset.mem_univ
abbrev _mE:=@Finset.mem_erase
abbrev _mL:=@Finset.mem_union_left
abbrev _mR:=@Finset.mem_union_right
abbrev _mUn:=@Finset.mem_union
abbrev _mSd:=@Finset.mem_sdiff
abbrev _mIs:=@Finset.mem_insert_self
abbrev _mIm:=@Finset.mem_insert_of_mem
abbrev _mSs:=@Finset.mem_singleton_self
abbrev _nMe:=@Finset.notMem_empty
abbrev _cI:=@Finset.card_insert_of_notMem
abbrev _cS:=@Finset.card_singleton
abbrev _cE:=@Finset.card_empty
abbrev _cP:=@Finset.card_pair
abbrev _c1:=@Finset.card_eq_one
abbrev _c2:=@Finset.card_eq_two
abbrev _cPs:=@Finset.card_pos
abbrev _cL:=@Finset.card_le_card
abbrev _cEr:=@Finset.card_erase_of_mem
abbrev _cB:=@Finset.card_bij
abbrev _cU:=@Finset.card_union_of_disjoint
abbrev _iI:=@Finset.image_insert
abbrev _iS:=@Finset.image_singleton
abbrev _iU:=@Finset.image_union
abbrev _iM:=@Finset.image_image
abbrev _inE:=@Finset.insert_erase
abbrev _dL:=@Finset.disjoint_left
abbrev _dR:=@Finset.disjoint_right
abbrev _eSC:=@Finset.eq_of_subset_of_card_le
abbrev _cIi:=@Finset.card_image_of_injective
abbrev _cIl:=@Finset.card_image_le
abbrev _cSa:=@Finset.card_sdiff_add_card_inter
abbrev _cSs:=@Finset.card_sdiff_of_subset
abbrev _cIn:=@Finset.card_insert_le
abbrev _c0:=@Finset.card_eq_zero
abbrev _uE:=@Finset.union_empty
abbrev _eU:=@Finset.empty_union
abbrev _uS:=@Finset.union_singleton
abbrev _sU:=@Finset.singleton_union
abbrev _sEm:=@Finset.sdiff_empty
abbrev _sUI:=@Finset.sdiff_union_inter
abbrev _iEm:=@Finset.inter_empty
abbrev _iSl:=@Finset.inter_subset_left
abbrev _iSr:=@Finset.inter_subset_right
abbrev _uId:=@Finset.union_inter_distrib_right
abbrev _uC:=@Finset.union_compl
abbrev _uI:=@Finset.univ_inter
abbrev _sUn:=@Finset.subset_univ
abbrev _nNe:=@Finset.nonempty_iff_ne_empty
abbrev _mRg:=@Finset.mem_range
abbrev _yI:=@Sym2.eq_iff
abbrev _yS:=@Sym2.eq_swap
abbrev _cUn:=@Finset.card_univ
abbrev _cF:=@Finset.card_fin
abbrev _pC:=@Finset.pair_comm
abbrev _inC:=@Finset.insert_comm
abbrev _mIm2:=@Finset.mem_image_of_mem
abbrev _oSi:=@Option.some_injective
noncomputable abbrev _cCh:=@Classical.choose
abbrev _cCs:=@Classical.choose_spec
abbrev _sE:=@Subtype.ext
abbrev _cA:=@congrArg
abbrev _CC:=@SimpleGraph.ConnectedComponent
abbrev _STS:=@OMA.S_opg_universal_steiner_triple_systems.IsSteinerTripleSystem
namespace OMA.H3_Class
open Finset OMA.S_opg_universal_steiner_triple_systems
def zn:Finset (Finset (Fin 13)) :=
 (Finset.univ.image fun t:Fin 13=>({t,t + 1,t + 4}:Finset (Fin 13))) ∪
 (Finset.univ.image fun t:Fin 13=>({t,t + 2,t + 7}:Finset (Fin 13)))
def zv:Finset (Finset (Fin 13)) :=
 (zn \ {{0,1,4},{0,2,7},{9,1,7},{9,2,4}}) ∪
 {{0,1,7},{0,2,4},{9,1,4},{9,2,7}}
def z7 (σ:Equiv.Perm (Fin 13)) (S:Finset (Finset (Fin 13))):Finset (Finset (Fin 13)) :=
 S.image (fun b=>b.image σ)
lemma qbb {σ:Equiv.Perm (Fin 13)} {S:Finset (Finset (Fin 13))} {b:Finset (Fin 13)} :
  b.image σ∈z7 σ S↔b∈S:=by
 simp only [z7,_mG];constructor
 .
  rintro ⟨b',hb',p⟩
  have:b'=b:=by
   ext x;have hx:=Finset.ext_iff.mp p (σ x);simp only [_mG,EmbeddingLike.apply_eq_iff_eq,exists_eq_right] at hx;exact hx
  exact this▸hb'
 . intro hb;exact ⟨b,hb,rfl⟩
lemma qf {σ:Equiv.Perm (Fin 13)} {S:Finset (Finset (Fin 13))}
  {a b c:Fin 13} (h:({a,b,c}:Finset (Fin 13))∈S) :
  ({σ a,σ b,σ c}:Finset (Fin 13))∈z7 σ S:=by
 have p:({a,b,c}:Finset (Fin 13)).image σ={σ a,σ b,σ c}:=by
  simp only [_iI,_iS]
 exact p▸qbb.mpr h
lemma xz (σ τ:Equiv.Perm (Fin 13)) (S:Finset (Finset (Fin 13))) :
  z7 σ (z7 τ S)=z7 (τ.trans σ) S:=by
 ext b;simp only [z7,_mG];constructor
 .
  rintro ⟨_,⟨b₀,p,rfl⟩,rfl⟩
  refine ⟨b₀,p,?_⟩;ext y;simp [_mG]
 .
  rintro ⟨b₀,p,rfl⟩
  refine ⟨b₀.image τ,⟨b₀,p,rfl⟩,?_⟩;ext y;simp [_mG]
lemma xb {σ:Equiv.Perm (Fin 13)} {S T:Finset (Finset (Fin 13))}
  (h:z7 σ S=T):S=z7 σ.symm T:=by
 rw [← h,xz];ext b;simp only [z7,_mG,Equiv.self_trans_symm];constructor
 . intro hb;exact ⟨b,hb,by ext x;simp⟩
 .
  rintro ⟨b₀,p,rfl⟩
  have q:b₀.image (Equiv.refl (Fin 13))=b₀:=by ext x;simp
  simpa [q] using p
lemma qaj {S:Finset (Finset (Fin 13))} (hS:_STS S)
  (σ:Equiv.Perm (Fin 13)):_STS (z7 σ S):=by
 refine ⟨?_,?_⟩
 .
  intro b hb;obtain ⟨b₀,p,rfl⟩:=_mG.mp hb;rw [_cIi _ σ.injective];exact hS.1 b₀ p
 .
  intro x y hxy
  have t:σ.symm x≠σ.symm y:=fun h=>hxy (by simpa using _cA σ h)
  obtain ⟨b₀,⟨p,q,r⟩,huniq⟩:=hS.2 (σ.symm x) (σ.symm y) t
  refine ⟨b₀.image σ,⟨qbb.mpr p,?_,?_⟩,?_⟩
  . exact _mG.mpr ⟨σ.symm x,q,σ.apply_symm_apply x⟩
  . exact _mG.mpr ⟨σ.symm y,r,σ.apply_symm_apply y⟩
  .
   rintro b' ⟨hb',hx',hy'⟩;obtain ⟨b₁,hb₁,rfl⟩:=_mG.mp hb';obtain ⟨u,hu,a⟩:=_mG.mp hx';obtain ⟨v,hv,w⟩:=_mG.mp hy'
   have hu':u=σ.symm x:=by rw [← a,σ.symm_apply_apply]
   have hv':v=σ.symm y:=by rw [← w,σ.symm_apply_apply]
   rw [huniq b₁ ⟨hb₁,hu'▸hu,hv'▸hv⟩]
def jh (x y:Fin 13):Fin 13 :=
 let d:=y - x
 x + match d.1 with
  | 1=>4  | 4=>1  | 12=>3 | 3=>12 | 9=>10 | 10=>9
  | 2=>7  | 7=>2  | 11=>5 | 5=>11 | 6=>8  | 8=>6
  | _=>0
def jt (x y:Fin 13):Fin 13 :=
 match x.1,y.1 with
 | 0,1 | 1,0=>7  | 0,7 | 7,0=>1  | 1,7 | 7,1=>0
 | 0,2 | 2,0=>4  | 0,4 | 4,0=>2  | 2,4 | 4,2=>0
 | 9,1 | 1,9=>4  | 9,4 | 4,9=>1  | 1,4 | 4,1=>9
 | 9,2 | 2,9=>7  | 9,7 | 7,9=>2  | 2,7 | 7,2=>9
 | _,_=>jh x y
def qd7 (x y:Nat):Nat :=
 let d:=(y + 13 - x) % 13
 let add:=match d with
  | 1=>4  | 4=>1  | 12=>3 | 3=>12 | 9=>10 | 10=>9
  | 2=>7  | 7=>2  | 11=>5 | 5=>11 | 6=>8  | 8=>6
  | _=>0
 (x + add) % 13
def qec (x y:Nat):Nat :=
 match x,y with
 | 0,1 | 1,0=>7  | 0,7 | 7,0=>1  | 1,7 | 7,1=>0
 | 0,2 | 2,0=>4  | 0,4 | 4,0=>2  | 2,4 | 4,2=>0
 | 9,1 | 1,9=>4  | 9,4 | 4,9=>1  | 1,4 | 4,1=>9
 | 9,2 | 2,9=>7  | 9,7 | 7,9=>2  | 2,7 | 7,2=>9
 | _,_=>qd7 x y
lemma qed (x y:Fin 13):qd7 x.1 y.1=(jh x y).1:=by revert x y;decide
lemma qep (x y:Fin 13):qec x.1 y.1=(jt x y).1:=by revert x y;decide
lemma qcw (x y:Fin 13) (p:x≠y) :
  ({x,y,jh x y}:Finset (Fin 13))∈zn:=by
 revert x y p;decide
lemma qd6 (x y:Fin 13) (p:x≠y) :
  ({x,y,jt x y}:Finset (Fin 13))∈zv:=by
 revert x y p;decide
private lemma xs {a b c x y:Fin 13} (op:Fin 13->Fin 13->Fin 13)
  (hx:x∈({a,b,c}:Finset (Fin 13))) (hy:y∈({a,b,c}:Finset (Fin 13)))
  (p:x≠y)
  (h1:op a b=c) (h2:op a c=b) (h3:op b a=c)
  (h4:op b c=a) (h5:op c a=b) (h6:op c b=a) :
  ({a,b,c}:Finset (Fin 13))={x,y,op x y}:=by
 simp only [_mI,_mS] at hx hy
 rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
 . exact absurd rfl p
 . rw [h1]
 . rw [h2];ext w;simp;tauto
 . rw [h3];ext w;simp;tauto
 . exact absurd rfl p
 . rw [h4];ext w;simp;tauto
 . rw [h5];ext w;simp;tauto
 . rw [h6];ext w;simp;tauto
 . exact absurd rfl p
theorem qb4:_STS zn:=by
 have q:∀ b∈zn,b.card=3:=by
  intro b hb
  rcases _mUn.mp hb with h | h
  .
   obtain ⟨t,_,rfl⟩:=_mG.mp h
   exact (show ∀ s:Fin 13,({s,s + 1,s + 4}:Finset (Fin 13)).card=3 by decide) t
  .
   obtain ⟨t,_,rfl⟩:=_mG.mp h
   exact (show ∀ s:Fin 13,({s,s + 2,s + 7}:Finset (Fin 13)).card=3 by decide) t
 refine ⟨q,fun x y p=>⟨{x,y,jh x y},⟨qcw x y p,by simp,by simp⟩,?_⟩⟩
 rintro b ⟨hb,hx,hy⟩
 rcases _mUn.mp hb with h | h
 .
  obtain ⟨t,_,rfl⟩:=_mG.mp h
  exact xs jh hx hy p
   ((show ∀ s:Fin 13,jh s (s + 1)=s + 4 by decide) t)
   ((show ∀ s:Fin 13,jh s (s + 4)=s + 1 by decide) t)
   ((show ∀ s:Fin 13,jh (s + 1) s=s + 4 by decide) t)
   ((show ∀ s:Fin 13,jh (s + 1) (s + 4)=s by decide) t)
   ((show ∀ s:Fin 13,jh (s + 4) s=s + 1 by decide) t)
   ((show ∀ s:Fin 13,jh (s + 4) (s + 1)=s by decide) t)
 .
  obtain ⟨t,_,rfl⟩:=_mG.mp h
  exact xs jh hx hy p
   ((show ∀ s:Fin 13,jh s (s + 2)=s + 7 by decide) t)
   ((show ∀ s:Fin 13,jh s (s + 7)=s + 2 by decide) t)
   ((show ∀ s:Fin 13,jh (s + 2) s=s + 7 by decide) t)
   ((show ∀ s:Fin 13,jh (s + 2) (s + 7)=s by decide) t)
   ((show ∀ s:Fin 13,jh (s + 7) s=s + 2 by decide) t)
   ((show ∀ s:Fin 13,jh (s + 7) (s + 2)=s by decide) t)
theorem qcf:_STS zv:=by
 have u:∀ b∈zv,b.card=3:=by
  intro b hb
  rcases _mUn.mp hb with h | h
  . exact qb4.1 b (_mSd.mp h).1
  .
   simp only [_mI,_mS] at h
   rcases h with rfl | rfl | rfl | rfl <;> decide
 refine ⟨u,fun x y r=>⟨{x,y,jt x y},⟨qd6 x y r,by simp,by simp⟩,?_⟩⟩
 rintro b ⟨hb,hx,hy⟩
 rcases _mUn.mp hb with h | h
 .
  obtain ⟨v,q⟩:=_mSd.mp h
  rcases _mUn.mp v with h1 | h1
  .
   obtain ⟨t,_,rfl⟩:=_mG.mp h1
   have p:t≠0:=by rintro rfl;exact q (by decide)
   exact xs jt hx hy r
    ((show ∀ s:Fin 13,s≠0->jt s (s + 1)=s + 4 by decide) t p)
    ((show ∀ s:Fin 13,s≠0->jt s (s + 4)=s + 1 by decide) t p)
    ((show ∀ s:Fin 13,s≠0->jt (s + 1) s=s + 4 by decide) t p)
    ((show ∀ s:Fin 13,s≠0->jt (s + 1) (s + 4)=s by decide) t p)
    ((show ∀ s:Fin 13,s≠0->jt (s + 4) s=s + 1 by decide) t p)
    ((show ∀ s:Fin 13,s≠0->jt (s + 4) (s + 1)=s by decide) t p)
  .
   obtain ⟨t,_,rfl⟩:=_mG.mp h1
   have p:t≠0/\t≠2/\t≠7 :=
    ⟨by rintro rfl;exact q (by decide),
    by rintro rfl;exact q (by decide),
    by rintro rfl;exact q (by decide)⟩
   exact xs jt hx hy r
    ((show ∀ s:Fin 13,s≠0/\s≠2/\s≠7->jt s (s + 2)=s + 7 by decide) t p)
    ((show ∀ s:Fin 13,s≠0/\s≠2/\s≠7->jt s (s + 7)=s + 2 by decide) t p)
    ((show ∀ s:Fin 13,s≠0/\s≠2/\s≠7->jt (s + 2) s=s + 7 by decide) t p)
    ((show ∀ s:Fin 13,s≠0/\s≠2/\s≠7->jt (s + 2) (s + 7)=s by decide) t p)
    ((show ∀ s:Fin 13,s≠0/\s≠2/\s≠7->jt (s + 7) s=s + 2 by decide) t p)
    ((show ∀ s:Fin 13,s≠0/\s≠2/\s≠7->jt (s + 7) (s + 2)=s by decide) t p)
 .
  simp only [_mI,_mS] at h
  rcases h with rfl | rfl | rfl | rfl <;>
   exact xs jt hx hy r
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem qd0 {S:Finset (Finset (Fin 13))} (hU:IsUniversal S)
  (σ:Equiv.Perm (Fin 13)):IsUniversal (z7 σ S):=by
 intro m G p;obtain ⟨q,r⟩:=hU m G p
 refine ⟨fun e=>σ (q e),fun v=>?_⟩
 obtain ⟨b,u,t⟩:=r v
 refine ⟨b.image σ,qbb.mpr u,?_⟩
 change (σ ∘ q) '' _=_;rw [Set.image_comp,t,Finset.coe_image]
def qc7 (S:Finset (Finset (Fin 13))):Prop :=
 ∃ a b c d e f:Fin 13,
  a≠f /\
  ({a,b,c}:Finset (Fin 13))∈S /\
  ({a,d,e}:Finset (Fin 13))∈S /\
  ({f,b,d}:Finset (Fin 13))∈S /\
  ({f,c,e}:Finset (Fin 13))∈S
lemma qdd {σ:Equiv.Perm (Fin 13)} {S:Finset (Finset (Fin 13))} :
  qc7 (z7 σ S)↔qc7 S:=by
 constructor
 .
  rintro ⟨a,b,c,d,e,f,p,h1,h2,h3,h4⟩
  have hb:∀ u v w:Fin 13,({u,v,w}:Finset (Fin 13))∈z7 σ S ->
    ({σ.symm u,σ.symm v,σ.symm w}:Finset (Fin 13))∈S:=fun u v w hm=>by
   have q:({σ.symm u,σ.symm v,σ.symm w}:Finset (Fin 13)).image σ={u,v,w}:=by
    simp only [_iI,_iS,Equiv.apply_symm_apply]
   exact qbb.mp (q▸hm)
  exact ⟨σ.symm a,σ.symm b,σ.symm c,σ.symm d,σ.symm e,σ.symm f,
   fun h=>p (by simpa using _cA σ h),
   hb _ _ _ h1,hb _ _ _ h2,hb _ _ _ h3,hb _ _ _ h4⟩
 .
  rintro ⟨a,b,c,d,e,f,p,h1,h2,h3,h4⟩
  exact ⟨σ a,σ b,σ c,σ d,σ e,σ f,fun h=>p (σ.injective h),
   qf h1,qf h2,qf h3,qf h4⟩
lemma xn {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {a b c:Fin 13} (h:({a,b,c}:Finset (Fin 13))∈S) :
  a≠b/\a≠c/\b≠c:=by
 have hc:=hS.1 _ h
 refine ⟨?_,?_,?_⟩
 .
  rintro rfl;rw [show ({a,a,c}:Finset (Fin 13))={a,c} by ext z;simp] at hc
  have:=Finset.card_le_two (a:=a) (b:=c);omega
 .
  rintro rfl;rw [show ({a,b,a}:Finset (Fin 13))={a,b} by ext z;simp [or_comm]] at hc
  have:=Finset.card_le_two (a:=a) (b:=b);omega
 .
  rintro rfl;rw [show ({a,b,b}:Finset (Fin 13))={a,b} by ext z;simp] at hc
  have:=Finset.card_le_two (a:=a) (b:=b);omega
lemma qdn {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {x y:Fin 13} (u:x≠y) {b1 b2:Finset (Fin 13)}
  (r:b1∈S) (w:b2∈S) (q:x∈b1) (t:y∈b1) (v:x∈b2) (a:y∈b2) :
  b1=b2:=by
 obtain ⟨_,_,p⟩:=hS.2 x y u;exact (p b1 ⟨r,q,t⟩).trans (p b2 ⟨w,v,a⟩).symm
lemma qk {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {x y:Fin 13} (hxy:x≠y) {b1 b2:Finset (Fin 13)}
  (hb1:b1∈S) (hb2:b2∈S) (hx1:x∈b1) (hy1:y∈b1) (hx2:x∈b2) (hy2:y∈b2)
  {z:Fin 13} (hz1:z∈b1):z∈b2 :=
 qdn hS hxy hb1 hb2 hx1 hy1 hx2 hy2▸hz1
lemma qct {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {a b c d:Fin 13} (h1:({a,b,c}:Finset (Fin 13))∈S)
  (h2:({a,b,d}:Finset (Fin 13))∈S):c=d:=by
 obtain ⟨q,r,p⟩:=xn hS h1
 have hm:c∈({a,b,d}:Finset (Fin 13)) :=
  qk hS q h1 h2 (by simp) (by simp) (by simp) (by simp) (by simp)
 simp only [_mI,_mS] at hm
 rcases hm with rfl | rfl | rfl
 . exact absurd rfl r
 . exact absurd rfl p
 . rfl
lemma qa2 {S:Finset (Finset (Fin 13))} {a b c x y z:Fin 13}
  (h:({a,b,c}:Finset (Fin 13))∈S)
  (heq:({a,b,c}:Finset (Fin 13))={x,y,z}) :
  ({x,y,z}:Finset (Fin 13))∈S:=heq▸h
lemma qbj (x y z:Fin 13) :
  ({x,y,z}:Finset (Fin 13))={x,z,y}:=by
 ext w;simp only [_mI,_mS];tauto
noncomputable def opS {S:Finset (Finset (Fin 13))} (hS:_STS S)
  (x y:Fin 13):Fin 13 :=
 if hxy:x≠y then
  let b:=(hS.2 x y hxy).choose
  have hpos:((b.erase x).erase y).Nonempty:=by
   have p:=(hS.2 x y hxy).choose_spec.1;have hc:b.card=3:=hS.1 b p.1
   have h1:(b.erase x).card=2:=by rw [_cEr p.2.1,hc]
   have hy':y∈b.erase x:=_mE.mpr ⟨hxy.symm,p.2.2⟩
   have h2:((b.erase x).erase y).card=1:=by rw [_cEr hy',h1]
   exact _cPs.mp (by omega)
  hpos.choose
 else x
lemma j1 {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {x y:Fin 13} (e:x≠y) :
  ({x,y,opS hS x y}:Finset (Fin 13))∈S:=by
 classical
 have q:=(hS.2 x y e).choose_spec.1;set b:=(hS.2 x y e).choose;have hc:b.card=3:=hS.1 b q.1
 have p:opS hS x y∈(b.erase x).erase y:=by
  unfold opS;rw [dif_pos e]
  exact _cCs (show ((b.erase x).erase y).Nonempty by
   have h1:(b.erase x).card=2:=by rw [_cEr q.2.1,hc]
   have hy':y∈b.erase x:=_mE.mpr ⟨e.symm,q.2.2⟩
   exact _cPs.mp (by rw [_cEr hy',h1];omega))
 have u:opS hS x y≠y:=(_mE.mp p).1;have c:opS hS x y≠x:=(_mE.mp (_mE.mp p).2).1;have a:opS hS x y∈b:=(_mE.mp (_mE.mp p).2).2
 have r:({x,y,opS hS x y}:Finset (Fin 13)) ⊆ b:=by
  intro w hw;simp only [_mI,_mS] at hw
  rcases hw with rfl | rfl | rfl
  . exact q.2.1
  . exact q.2.2
  . exact a
 have t:({x,y,opS hS x y}:Finset (Fin 13)).card=3:=by
  rw [_cI,_cI,_cS]
  . simp [u.symm]
  . simp [e,c.symm]
 have v:({x,y,opS hS x y}:Finset (Fin 13))=b :=
  _eSC r (by omega)
 exact v▸q.1
lemma qfm {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {x y z:Fin 13} (h:({x,y,z}:Finset (Fin 13))∈S):opS hS x y=z :=
 qct hS (j1 hS (xn hS h).1) h
lemma zj {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {x y:Fin 13} (hxy:x≠y):opS hS x (opS hS x y)=y :=
 qfm hS (qa2 (j1 hS hxy) (by ext w;simp;tauto))
lemma qac {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {x y:Fin 13} (p:x≠y):opS hS x y≠x/\opS hS x y≠y:=by
 have h:=xn hS (j1 hS p);exact ⟨h.2.1.symm,h.2.2.symm⟩
lemma jb {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {x y:Fin 13} (hxy:x≠y) :
  ∃ z:Fin 13,z=opS hS x y/\({x,y,z}:Finset (Fin 13))∈S/\z≠x/\z≠y :=
 ⟨opS hS x y,rfl,j1 hS hxy,qac hS hxy⟩
lemma qm {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {x y₁ y₂:Fin 13} (h1:x≠y₁) (h2:x≠y₂) (heq:opS hS x y₁=opS hS x y₂):y₁=y₂:=by
 have h:=_cA (opS hS x) heq;rw [zj hS h1,zj hS h2] at h;exact h
lemma qdt {S T:Finset (Finset (Fin 13))}
  (hS:_STS S) (hT:_STS T) (hsub:S ⊆ T):S=T:=by
 ext b;constructor
 . exact fun hb=>hsub hb
 .
  intro hbT;have t:b.card=3:=hT.1 b hbT
  obtain ⟨x,hx⟩:=_cPs.mp (by omega:0 < b.card)
  obtain ⟨y,hy⟩:=_cPs.mp (by rw [_cEr hx,t];omega:0 < (b.erase x).card)
  have v:x≠y:=(_mE.mp hy).1.symm;have a:y∈b:=(_mE.mp hy).2;obtain ⟨b₀,⟨q,r,u⟩,_⟩:=hS.2 x y v;obtain ⟨_,_,p⟩:=hT.2 x y v;have w:b₀=b:=(p b₀ ⟨hsub q,r,u⟩).trans (p b ⟨hbT,hx,a⟩).symm;exact w▸q
lemma qcz (l:List (Fin 13)) (hlen:l.length=13) (hnd:l.Nodup) :
  ∃ σ:Equiv.Perm (Fin 13),∀ i:Fin 13,σ (l[i.1]'(by omega))=i:=by
 let v:Fin 13->Fin 13:=fun i=>l[i.1]'(by omega)
 have p:Function.Injective v:=fun i j q=>Fin.ext (hnd.getElem_inj_iff.mp q);let e:Equiv.Perm (Fin 13):=Equiv.ofBijective v (Finite.injective_iff_bijective.mp p);exact ⟨e.symm,fun i=>e.symm_apply_apply i⟩
def qek (f:Nat->Bool):Bool :=
 f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9 && f 10 && f 11 && f 12
lemma qay {f:Nat->Bool} (h:qek f=true) (i:Fin 13):f i.1=true:=by
 unfold qek at h;simp only [Bool.and_eq_true] at h
 fin_cases i <;> tauto
def jl (m:Nat) (u v:Nat):Bool :=
 m.testBit (u * 13 + v)
def qdp (m:Nat) (u v:Nat):Nat :=
 m ||| (1 <<< (u * 13 + v)) ||| (1 <<< (v * 13 + u))
def qel (m:Nat) (u v w:Nat):Nat :=
 qdp (qdp (qdp m u v) u w) v w
def qa0:List (Nat × Nat × Nat)->Nat
 | []=>0
 | (u,v,w) :: rest=>qel (qa0 rest) u v w
def qby (blks:List (Nat × Nat × Nat)) (a b c:Nat):Bool :=
 blks.any fun (u,v,w) =>
  (u == a && v == b && w == c) || (u == a && v == c && w == b) ||
  (u == b && v == a && w == c) || (u == b && v == c && w == a) ||
  (u == c && v == a && w == b) || (u == c && v == b && w == a)
def qe8 (m:Nat):Bool :=
 qek fun u=>qek fun v=>(u == v) || jl m u v
def qcg (p:List Nat):Bool :=
 p.length == 13 && qek fun i=>p.contains i
def qe4 (isCyc:Bool) (x y:Nat):Nat :=
 if isCyc then qd7 x y else qec x y
inductive qbo where
 | X (u v:Nat)
 | P (a b c d e f:Nat)
 | I (isCyc:Bool) (perm:List Nat)
 | F (u v w:Nat) (child:qbo)
 | S (u v w:Nat) (tEq:qbo) (tNe:qbo)
def xh (pf:Bool) (t:qbo) (m:Nat) (blks:List (Nat × Nat × Nat))
  (eu ev em:Nat):Bool :=
 match t with
 | .X u v =>
  let em':=if u == eu && v == ev then em else 0
  u < 13 && v < 13 && u != v && !jl m u v &&
  qek fun w=>w == u || w == v || jl m u w || jl m v w || em'.testBit w
 | .P a b c d e f =>
  pf && a < 13 && b < 13 && c < 13 && d < 13 && e < 13 && f < 13 && a != f &&
  qby blks a b c && qby blks a d e && qby blks f b d && qby blks f c e
 | .I isCyc perm =>
  qe8 m && qcg perm &&
  blks.all fun (u,v,w) =>
   let pu:=perm.getD u 13
   let pv:=perm.getD v 13
   let pw:=perm.getD w 13
   u < 13 && v < 13 && w < 13 && pu < 13 && pv < 13 && pw < 13 &&
   pu != pv && qe4 isCyc pu pv == pw
 | .F u v w child =>
  let em':=if u == eu && v == ev then em else 0
  u < 13 && v < 13 && w < 13 && u != v && w != u && w != v &&
  !jl m u v && !jl m u w && !jl m v w &&
  (qek fun w'=>w' == u || w' == v || w' == w || jl m u w' || jl m v w' || em'.testBit w') &&
  xh pf child (qel m u v w) ((u,v,w) :: blks) 0 0 0
 | .S u v w tEq tNe =>
  let em':=if u == eu && v == ev then em else 0
  u < 13 && v < 13 && w < 13 && u != v && w != u && w != v &&
  !jl m u v && !jl m u w && !jl m v w &&
  xh pf tEq (qel m u v w) ((u,v,w) :: blks) 0 0 0 &&
  xh pf tNe m blks u v (em' ||| (1 <<< w))
def qbf (S:Finset (Finset (Fin 13))) (m:Nat) (blks:List (Nat × Nat × Nat)):Prop :=
 (∀ t∈blks,∃ hu:t.1 < 13,∃ hv:t.2.1 < 13,∃ hw:t.2.2 < 13,
  ({⟨t.1,hu⟩,⟨t.2.1,hv⟩,⟨t.2.2,hw⟩}:Finset (Fin 13))∈S) /\
 (∀ u v:Fin 13,u≠v ->
  (jl m u.1 v.1=true ↔
   ∃ t∈blks,(t.1=u.1\/t.2.1=u.1\/t.2.2=u.1)/\(t.1=v.1\/t.2.1=v.1\/t.2.2=v.1)))
def qe1 {S:Finset (Finset (Fin 13))} (hS:_STS S)
  (eu ev em:Nat):Prop :=
 ∀ (hu:eu < 13) (hv:ev < 13) (w:Fin 13),
  em.testBit w.1=true->opS hS ⟨eu,hu⟩ ⟨ev,hv⟩≠w
lemma qb6 {S:Finset (Finset (Fin 13))} (hS:_STS S) (eu ev:Nat) :
  qe1 hS eu ev 0:=fun _ _ _ h=>by simp at h
lemma qcy {S:Finset (Finset (Fin 13))} {hS:_STS S}
  {eu ev em:Nat} (hE:qe1 hS eu ev em) (u v:Nat) :
  qe1 hS u v (if u == eu && v == ev then em else 0):=by
 split_ifs with hc
 .
  simp only [Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with ⟨rfl,rfl⟩;exact hE
 . exact qb6 hS u v
lemma xy (k j:Nat) :
  (1 <<< k).testBit j=true↔j=k:=by
 rw [Nat.testBit_shiftLeft];simp only [ge_iff_le,Bool.and_eq_true,decide_eq_true_eq];constructor
 .
  rintro ⟨p,ht⟩;rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht;omega
 . rintro rfl;simp
lemma qev {S:Finset (Finset (Fin 13))} {hS:_STS S}
  {u v em w:Nat} (hu:u < 13) (hv:v < 13) (hw:w < 13)
  (hE:qe1 hS u v em) (hne:opS hS ⟨u,hu⟩ ⟨v,hv⟩≠⟨w,hw⟩) :
  qe1 hS u v (em ||| (1 <<< w)):=by
 intro hu' hv' x hx;rw [Nat.testBit_or,Bool.or_eq_true] at hx
 rcases hx with hx1 | hx2
 . exact hE hu' hv' x hx1
 .
  have q:x.1=w:=(xy w x.1).mp hx2;have p:x=⟨w,hw⟩:=Fin.ext q;exact p▸hne
lemma qat (m:Nat) (a b u v:Fin 13) :
  jl (qdp m a.1 b.1) u.1 v.1=true ↔
   jl m u.1 v.1=true\/(u=a/\v=b)\/(u=b/\v=a):=by
 unfold jl qdp;simp only [Nat.testBit_or,Bool.or_eq_true,xy]
 have h1:∀ x y:Fin 13,x.1 * 13 + y.1=a.1 * 13 + b.1↔x=a/\y=b:=by
  intro x y;constructor
  . intro h;exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  . rintro ⟨rfl,rfl⟩;rfl
 have h2:∀ x y:Fin 13,x.1 * 13 + y.1=b.1 * 13 + a.1↔x=b/\y=a:=by
  intro x y;constructor
  . intro h;exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  . rintro ⟨rfl,rfl⟩;rfl
 rw [h1,h2];tauto
lemma qeo (S:Finset (Finset (Fin 13))):qbf S 0 []:=by
 refine ⟨fun t ht=>absurd ht (by simp),fun u v _=>?_⟩
 simp [jl]
lemma qc0 {S:Finset (Finset (Fin 13))} {m:Nat} {blks:List (Nat × Nat × Nat)}
  (p:qbf S m blks) {u v w:Fin 13} (hmem:({u,v,w}:Finset (Fin 13))∈S) :
  qbf S (qel m u.1 v.1 w.1) ((u.1,v.1,w.1) :: blks):=by
 refine ⟨?_,?_⟩
 .
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht'
  . exact ⟨u.2,v.2,w.2,hmem⟩
  . exact p.1 t ht'
 .
  intro x y hxy;unfold qel;rw [qat,qat,qat,p.2 x y hxy];constructor
  .
   rintro (((⟨t,ht,h1,h2⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
   . exact ⟨t,List.mem_cons_of_mem _ ht,h1,h2⟩
   . exact ⟨(x.1,y.1,w.1),List.mem_cons_self ..,Or.inl rfl,Or.inr (Or.inl rfl)⟩
   . exact ⟨(y.1,x.1,w.1),List.mem_cons_self ..,Or.inr (Or.inl rfl),Or.inl rfl⟩
   . exact ⟨(x.1,v.1,y.1),List.mem_cons_self ..,Or.inl rfl,Or.inr (Or.inr rfl)⟩
   . exact ⟨(y.1,v.1,x.1),List.mem_cons_self ..,Or.inr (Or.inr rfl),Or.inl rfl⟩
   . exact ⟨(u.1,x.1,y.1),List.mem_cons_self ..,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
   . exact ⟨(u.1,y.1,x.1),List.mem_cons_self ..,Or.inr (Or.inr rfl),Or.inr (Or.inl rfl)⟩
  .
   rintro ⟨t,ht,hx,hy⟩
   rcases List.mem_cons.mp ht with rfl | ht'
   .
    rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2
    . exact absurd (Fin.ext (h1.symm.trans h2)) hxy
    . left;left;right;left;exact ⟨Fin.ext h1.symm,Fin.ext h2.symm⟩
    . left;right;left;exact ⟨Fin.ext h1.symm,Fin.ext h2.symm⟩
    . left;left;right;right;exact ⟨Fin.ext h1.symm,Fin.ext h2.symm⟩
    . exact absurd (Fin.ext (h1.symm.trans h2)) hxy
    . right;left;exact ⟨Fin.ext h1.symm,Fin.ext h2.symm⟩
    . left;right;right;exact ⟨Fin.ext h1.symm,Fin.ext h2.symm⟩
    . right;right;exact ⟨Fin.ext h1.symm,Fin.ext h2.symm⟩
    . exact absurd (Fin.ext (h1.symm.trans h2)) hxy
   . left;left;left;exact ⟨t,ht',hx,hy⟩
lemma qaw {S:Finset (Finset (Fin 13))} (hS:_STS S)
  {m:Nat} {blks:List (Nat × Nat × Nat)} (o:qbf S m blks)
  {u v:Fin 13} (k0:u≠v) (k1:jl m u.1 v.1=false) :
  jl m u.1 (opS hS u v).1=false/\jl m v.1 (opS hS u v).1=false:=by
 set w:=opS hS u v;have i:({u,v,w}:Finset (Fin 13))∈S:=j1 hS k0;have a:=qac hS k0
 have b:∀ p q:Fin 13,p≠q->p∈({u,v,w}:Finset (Fin 13)) ->
   q∈({u,v,w}:Finset (Fin 13))->jl m p.1 q.1=false:=by
  intro p q j hp hq
  by_contra h;simp only [Bool.not_eq_false] at h
  obtain ⟨t,ht,g,c⟩:=(o.2 p q j).mp h;obtain ⟨h1,h2,h3,k⟩:=o.1 t ht;obtain ⟨_,_,y⟩:=hS.2 p q j
  have n:p∈({⟨t.1,h1⟩,⟨t.2.1,h2⟩,⟨t.2.2,h3⟩}:Finset (Fin 13)):=by
   simp only [_mI,_mS]
   rcases g with h' | h' | h'
   . exact Or.inl (Fin.ext h'.symm)
   . exact Or.inr (Or.inl (Fin.ext h'.symm))
   . exact Or.inr (Or.inr (Fin.ext h'.symm))
  have l:q∈({⟨t.1,h1⟩,⟨t.2.1,h2⟩,⟨t.2.2,h3⟩}:Finset (Fin 13)):=by
   simp only [_mI,_mS]
   rcases c with h' | h' | h'
   . exact Or.inl (Fin.ext h'.symm)
   . exact Or.inr (Or.inl (Fin.ext h'.symm))
   . exact Or.inr (Or.inr (Fin.ext h'.symm))
  have x:({⟨t.1,h1⟩,⟨t.2.1,h2⟩,⟨t.2.2,h3⟩}:Finset (Fin 13))={u,v,w} :=
   (y _ ⟨k,n,l⟩).trans (y _ ⟨i,hp,hq⟩).symm
  have e:t.1=u.1\/t.2.1=u.1\/t.2.2=u.1:=by
   have hm:u∈({⟨t.1,h1⟩,⟨t.2.1,h2⟩,⟨t.2.2,h3⟩}:Finset (Fin 13)):=x▸by simp
   simp only [_mI,_mS] at hm
   rcases hm with h' | h' | h' <;> simp [_cA Fin.val h']
  have f:t.1=v.1\/t.2.1=v.1\/t.2.2=v.1:=by
   have hm:v∈({⟨t.1,h1⟩,⟨t.2.1,h2⟩,⟨t.2.2,h3⟩}:Finset (Fin 13)):=x▸by simp
   simp only [_mI,_mS] at hm
   rcases hm with h' | h' | h' <;> simp [_cA Fin.val h']
  have r:jl m u.1 v.1=true:=(o.2 u v k0).mpr ⟨t,ht,e,f⟩;rw [k1] at r;exact Bool.false_ne_true r
 exact ⟨b u w a.1.symm (by simp) (by simp),b v w a.2.symm (by simp) (by simp)⟩
lemma qb2 {S:Finset (Finset (Fin 13))} {m:Nat} {blks:List (Nat × Nat × Nat)}
  (r:qbf S m blks) {a b c:Fin 13} (hb:qby blks a.1 b.1 c.1=true) :
  ({a,b,c}:Finset (Fin 13))∈S:=by
 unfold qby at hb;obtain ⟨⟨u,v,w⟩,hmem,hcond⟩:=List.any_eq_true.mp hb;obtain ⟨hu,hv,hw,p⟩:=r.1 (u,v,w) hmem;simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hcond
 have q:({⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩}:Finset (Fin 13))={a,b,c}:=by
  rcases hcond with (((((⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) <;>
   (ext z;simp only [_mI,_mS];try tauto)
 exact q▸p
lemma qdg {p:List Nat} (hp:qcg p=true) :
  ∃ σ:Equiv.Perm (Fin 13),∀ i:Fin 13,(σ i).1=p.getD i.1 13:=by
 unfold qcg at hp;simp only [Bool.and_eq_true,beq_iff_eq] at hp;obtain ⟨e,w⟩:=hp
 have u:∀ i:Fin 13,i.1∈p:=fun i=>by
  have h1:=qay w i;exact List.contains_iff_mem.mp h1
 have c:∀ i:Fin 13,p.getD i.1 13 < 13:=by
  have a:(Finset.univ:Finset (Fin 13)).image (fun i:Fin 13=>i.1) ⊆ p.toFinset:=by
   intro x hx;obtain ⟨i,_,rfl⟩:=_mG.mp hx;exact List.mem_toFinset.mpr (u i)
  have v:p.toFinset.card ≤ 13:=by
   have:=List.toFinset_card_le p;omega
  have t:(Finset.univ:Finset (Fin 13)).image (fun i:Fin 13=>i.1)=p.toFinset :=
   _eSC a
    (by rw [_cIi _ Fin.val_injective,_cUn,Fintype.card_fin];omega)
  intro i
  have r:p.getD i.1 13∈p:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
   simp
  have hmem':p.getD i.1 13∈(Finset.univ:Finset (Fin 13)).image (fun j:Fin 13=>j.1) :=
   t▸List.mem_toFinset.mpr r
  obtain ⟨j,_,hj⟩:=_mG.mp hmem';exact hj▸j.2
 let f:Fin 13->Fin 13:=fun i=>⟨p.getD i.1 13,c i⟩
 have q:Function.Surjective f:=by
  intro y;obtain ⟨k,hk,b⟩:=List.mem_iff_getElem.mp (u y)
  refine ⟨⟨k,by omega⟩,Fin.ext ?_⟩
  dsimp only [f];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk];simpa using b
 exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp q),fun _=>rfl⟩
theorem qbv (pf:Bool) (t:qbo) :
  ∀ {S:Finset (Finset (Fin 13))} (hS:_STS S)
   (_hpf:pf=true->¬ qc7 S) {m:Nat} {blks:List (Nat × Nat × Nat)}
   {eu ev em:Nat},
   qbf S m blks->qe1 hS eu ev em ->
   xh pf t m blks eu ev em=true ->
   (∃ σ:Equiv.Perm (Fin 13),S=z7 σ zn) \/
   (∃ σ:Equiv.Perm (Fin 13),S=z7 σ zv):=by
 induction t with
 | X u v =>
  intro S hS _ m blks eu ev em q r p;unfold xh at p;dsimp only at p;simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true'] at p;obtain ⟨⟨⟨⟨hu,hv⟩,huv⟩,hnuv⟩,hall⟩:=p;let u':Fin 13:=⟨u,hu⟩;let v':Fin 13:=⟨v,hv⟩
  have huv':u'≠v':=fun h=>huv (_cA Fin.val h);have o:=qaw hS q huv' hnuv;have n:=qac hS huv';have hE':=qcy r u v;simp only [Bool.and_eq_true,beq_iff_eq] at hE';have hw:=qay hall (opS hS u' v');simp only [Bool.or_eq_true,beq_iff_eq] at hw
  rcases hw with (((h1 | h2) | h3) | h4) | h5
  . exact absurd (Fin.ext h1) n.1
  . exact absurd (Fin.ext h2) n.2
  . rw [o.1] at h3;exact absurd h3 Bool.false_ne_true
  . rw [o.2] at h4;exact absurd h4 Bool.false_ne_true
  . exact absurd rfl (hE' hu hv (opS hS u' v') h5)
 | P a b c d e f =>
  intro S hS l m blks eu ev em q _ p;unfold xh at p;simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at p;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ke,ha⟩,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,haf⟩,hb1⟩,hb2⟩,hb3⟩,hb4⟩:=p
  exact False.elim (l ke ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩,
   fun h=>haf (_cA Fin.val h),
   qb2 q hb1,qb2 q hb2,
   qb2 q hb3,qb2 q hb4⟩)
 | I isCyc perm =>
  intro S hS _ m blks eu ev em q _ p;unfold xh at p;simp only [Bool.and_eq_true,List.all_eq_true] at p;obtain ⟨⟨kd,k6⟩,hall⟩:=p;obtain ⟨σ,hσ⟩:=qdg k6;let Sref:Finset (Finset (Fin 13)):=if isCyc then zn else zv
  have j:_STS Sref:=by
   dsimp only [Sref];split_ifs
   . exact qb4
   . exact qcf
  have kj:z7 σ S ⊆ Sref:=by
   intro b' hb';obtain ⟨b,ki,rfl⟩:=_mG.mp hb';have k8:b.card=3:=hS.1 b ki
   obtain ⟨x,hx⟩:=_cPs.mp (by omega:0 < b.card)
   obtain ⟨y,hy⟩:=_cPs.mp (by rw [_cEr hx,k8];omega:0 < (b.erase x).card)
   have ka:x≠y:=(_mE.mp hy).1.symm;have km:y∈b:=(_mE.mp hy).2;have k4:=qay kd x;have i:=qay k4 y;simp only [Bool.or_eq_true,beq_iff_eq] at i;have kc:jl m x.1 y.1=true:=i.resolve_left (fun h=>ka (Fin.ext h));obtain ⟨t,k,kb,k9⟩:=(q.2 x y ka).mp kc
   obtain ⟨hu,hv,hw,kn⟩:=q.1 t k;obtain ⟨_,_,k2⟩:=hS.2 x y ka
   have kl:x∈({⟨t.1,hu⟩,⟨t.2.1,hv⟩,⟨t.2.2,hw⟩}:Finset (Fin 13)):=by
    simp only [_mI,_mS]
    rcases kb with h' | h' | h'
    . exact Or.inl (Fin.ext h'.symm)
    . exact Or.inr (Or.inl (Fin.ext h'.symm))
    . exact Or.inr (Or.inr (Fin.ext h'.symm))
   have kp:y∈({⟨t.1,hu⟩,⟨t.2.1,hv⟩,⟨t.2.2,hw⟩}:Finset (Fin 13)):=by
    simp only [_mI,_mS]
    rcases k9 with h' | h' | h'
    . exact Or.inl (Fin.ext h'.symm)
    . exact Or.inr (Or.inl (Fin.ext h'.symm))
    . exact Or.inr (Or.inr (Fin.ext h'.symm))
   have k7:b={⟨t.1,hu⟩,⟨t.2.1,hv⟩,⟨t.2.2,hw⟩} :=
    (k2 b ⟨ki,hx,km⟩).trans (k2 _ ⟨kn,kl,kp⟩).symm
   rw [k7,_iI,_iI,_iS];have kg:=hall t k;simp only [decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at kg;obtain ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,hne_p⟩,hop_p⟩:=kg;have kf:(σ ⟨t.1,hu⟩).1=perm.getD t.1 13:=hσ ⟨t.1,hu⟩
   have kh:(σ ⟨t.2.1,hv⟩).1=perm.getD t.2.1 13:=hσ ⟨t.2.1,hv⟩;have kk:(σ ⟨t.2.2,hw⟩).1=perm.getD t.2.2 13:=hσ ⟨t.2.2,hw⟩
   have hne_σ:σ ⟨t.1,hu⟩≠σ ⟨t.2.1,hv⟩:=fun h=>hne_p (by rw [← kf,← kh,h])
   unfold qe4 at hop_p;rw [← kf,← kh,← kk] at hop_p;dsimp only [Sref];cases isCyc <;> simp only [Bool.false_eq_true,↓reduceIte] at hop_p ⊢
   .
    rw [qep] at hop_p;have g:σ ⟨t.2.2,hw⟩=jt (σ ⟨t.1,hu⟩) (σ ⟨t.2.1,hv⟩):=Fin.ext hop_p.symm;rw [g];exact qd6 _ _ hne_σ
   .
    rw [qed] at hop_p;have g:σ ⟨t.2.2,hw⟩=jh (σ ⟨t.1,hu⟩) (σ ⟨t.2.1,hv⟩):=Fin.ext hop_p.symm;rw [g];exact qcw _ _ hne_σ
  have ko:z7 σ S=Sref:=qdt (qaj hS σ) j kj;have k5:=xb ko
  cases isCyc
  . exact Or.inr ⟨σ.symm,by simpa [Sref] using k5⟩
  . exact Or.inl ⟨σ.symm,by simpa [Sref] using k5⟩
 | F u v w child ih =>
  intro S hS l m blks eu ev em q r p;unfold xh at p;dsimp only at p;simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true'] at p;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,huv⟩,_⟩,_⟩,hnuv⟩,_⟩,_⟩,hall⟩,hchild⟩:=p;let u':Fin 13:=⟨u,hu⟩
  let v':Fin 13:=⟨v,hv⟩;let w':Fin 13:=⟨w,hw⟩;have huv':u'≠v':=fun h=>huv (_cA Fin.val h);have o:=qaw hS q huv' hnuv;have n:=qac hS huv';have hE':=qcy r u v;simp only [Bool.and_eq_true,beq_iff_eq] at hE';have k0:=qay hall (opS hS u' v')
  simp only [Bool.or_eq_true,beq_iff_eq] at k0
  have k3:opS hS u' v'=w':=by
   rcases k0 with ((((h1 | h2) | h3) | h4) | h5) | h6
   . exact absurd (Fin.ext h1) n.1
   . exact absurd (Fin.ext h2) n.2
   . exact Fin.ext h3
   . rw [o.1] at h4;exact absurd h4 Bool.false_ne_true
   . rw [o.2] at h5;exact absurd h5 Bool.false_ne_true
   . exact absurd rfl (hE' hu hv (opS hS u' v') h6)
  have k1:({u',v',w'}:Finset (Fin 13))∈S:=k3▸j1 hS huv';exact ih hS l (qc0 q k1) (qb6 hS 0 0) hchild
 | S u v w tEq tNe ihEq ihNe =>
  intro S hS l m blks eu ev em q r p;unfold xh at p;dsimp only at p;simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true'] at p;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,huv⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hEq⟩,hNe⟩:=p;let u':Fin 13:=⟨u,hu⟩
  let v':Fin 13:=⟨v,hv⟩;let w':Fin 13:=⟨w,hw⟩;have huv':u'≠v':=fun h=>huv (_cA Fin.val h)
  by_cases h:opS hS u' v'=w'
  .
   have k1:({u',v',w'}:Finset (Fin 13))∈S:=h▸j1 hS huv';exact ihEq hS l (qc0 q k1) (qb6 hS 0 0) hEq
  .
   have hE':=qev hu hv hw (qcy r u v) h;simp only [Bool.and_eq_true] at hE';exact ihNe hS l q hE' hNe
def qe5:List (Nat × Nat × Nat):=[(0,1,2),(0,3,4),(0,5,6),(0,7,8),(0,9,10),(0,11,12)]
def qfj:List (Nat × Nat × Nat):=[(1,3,5),(1,6,7),(1,8,9),(1,10,11),(1,12,4)]
def qdy:List (Nat × Nat × Nat):=[(1,3,5),(1,6,7),(1,8,4),(1,9,11),(1,10,12)]
def qdo:List (Nat × Nat × Nat):=(2,9,12) :: (qdy ++ qe5)
def qdw :List (Nat × Nat × Nat):=(2,9,3) :: (qdy ++ qe5)
def qew  :List (Nat × Nat × Nat):=qfj ++ qe5
def qfc:qbo:=(.S 3 9 6 (.F 8 9 5 (.F 4 9 7 (.S 3 12 7 (.F 5 12 4 (.F 6 12 8 (.S 2 3 8 (.F 3 10 11 (.X 8 10)) (.S 2 3 10 (.F 2 8 11 (.F 2 4 6 (.F 2 5 7 (.X 3 8)))) (.F 2 3 11 (.F 2 8 10 (.F 2 4 6 (.F 2 5 7 (.X 3 8))))))))) (.F 3 12 8 (.F 6 12 4 (.F 5 12 7 (.S 2 3 7 (.F 3 10 11 (.X 7 10)) (.S 2 3 10 (.F 2 7 11 (.F 2 4 5 (.F 2 6 8 (.X 3 7)))) (.F 2 3 11 (.F 2 7 10 (.F 2 4 5 (.F 2 6 8 (.X 3 7))))))))))))) (.S 3 9 7 (.S 3 12 6 (.F 8 12 5 (.F 4 12 7 (.F 5 9 4 (.F 6 9 8 (.S 2 3 8 (.F 3 10 11 (.X 8 10)) (.S 2 3 10 (.F 2 8 11 (.F 2 4 6 (.F 2 5 7 (.X 3 8)))) (.F 2 3 11 (.F 2 8 10 (.F 2 4 6 (.F 2 5 7 (.X 3 8))))))))))) (.F 3 12 8 (.F 6 12 4 (.F 4 9 5 (.F 5 12 7 (.F 6 9 8 (.S 2 3 6 (.F 3 10 11 (.X 6 10)) (.S 2 3 10 (.F 2 6 11 (.F 2 4 7 (.F 2 5 8 (.X 3 6)))) (.F 2 3 11 (.F 2 6 10 (.F 2 4 7 (.F 2 5 8 (.X 3 6))))))))))))) (.F 3 9 8 (.F 6 9 4 (.F 5 9 7 (.S 3 12 6 (.F 7 12 4 (.F 5 12 8 (.S 2 3 7 (.F 3 10 11 (.X 7 10)) (.S 2 3 10 (.F 2 7 11 (.F 2 4 5 (.F 2 6 8 (.X 3 7)))) (.F 2 3 11 (.F 2 7 10 (.F 2 4 5 (.F 2 6 8 (.X 3 7))))))))) (.F 3 12 7 (.F 4 12 5 (.F 6 12 8 (.S 2 3 6 (.F 3 10 11 (.X 6 10)) (.S 2 3 10 (.F 2 6 11 (.F 2 4 7 (.F 2 5 8 (.X 3 6)))) (.F 2 3 11 (.F 2 6 10 (.F 2 4 7 (.F 2 5 8 (.X 3 6))))))))))))))))
def qfe:qbo:=(.S 3 7 10 (.S 3 11 6 (.F 3 8 12 (.S 8 9 5 (.S 6 8 2 (.F 6 10 4 (.F 6 9 12 (.F 4 9 7 (.F 8 10 11 (.F 2 10 5 (.S 2 4 11 (.F 2 7 12 (.F 4 5 12 (.F 5 7 11 (.I false [2,1,5,12,11,6,3,8,10,7,9,0,4])))) (.F 2 4 12 (.F 2 7 11 (.F 4 5 11 (.F 5 7 12 (.I false [0,1,7,11,5,10,9,4,2,8,6,3,12]))))))))))) (.F 6 8 10 (.F 2 8 11 (.S 2 6 4 (.F 2 10 5 (.F 2 7 12 (.F 4 10 11 (.F 5 11 7 (.F 4 5 12 (.F 4 7 9 (.F 6 9 12 (.I false [3,2,6,7,4,9,11,12,0,10,5,8,1])))))))) (.F 2 6 12 (.F 4 6 9 (.F 7 9 12 (.F 4 12 5 (.S 2 4 7 (.F 2 5 10 (.F 4 10 11 (.F 5 7 11 (.I false [2,1,5,6,3,12,11,10,8,9,7,4,0])))) (.F 2 4 10 (.F 2 5 7 (.F 4 7 11 (.F 5 10 11 (.I false [3,0,12,7,4,1,8,6,2,5,10,11,9])))))))))))))) (.F 8 9 6 (.S 6 10 2 (.F 4 6 12 (.S 2 8 5 (.F 2 12 7 (.F 2 4 11 (.F 4 10 5 (.F 4 7 9 (.F 5 7 11 (.F 5 9 12 (.F 8 10 11 (.I false [6,3,2,4,11,7,10,5,9,0,8,12,1])))))))) (.F 2 8 11 (.F 5 8 10 (.F 4 10 11 (.F 5 11 7 (.S 2 4 5 (.F 2 7 12 (.F 4 7 9 (.F 5 9 12 (.I true [0,4,1,2,7,9,10,12,3,5,11,8,6])))) (.F 2 4 7 (.F 2 5 12 (.F 4 5 9 (.F 7 9 12 (.I false [0,4,2,10,9,12,3,7,1,8,6,5,11])))))))))))) (.F 6 10 4 (.F 2 6 12 (.S 2 4 5 (.F 2 7 11 (.F 2 8 10 (.X 4 11))) (.S 2 4 7 (.F 4 11 5 (.F 4 9 12 (.F 5 9 7 (.X 5 12)))) (.F 2 4 11 (.F 2 7 5 (.F 2 8 10 (.F 5 8 11 (.X 5 10))))))))))))) (.F 3 11 8 (.F 3 6 12 (.S 6 9 4 (.S 6 8 2 (.F 6 10 11 (.F 8 10 5 (.F 2 10 4 (.F 8 9 12 (.F 5 9 7 (.S 2 5 11 (.F 2 7 12 (.F 4 5 12 (.F 4 7 11 (.I true [0,1,4,11,5,10,9,7,2,6,8,12,3])))) (.F 2 5 12 (.F 2 7 11 (.F 4 5 11 (.F 4 7 12 (.I false [3,0,12,4,7,2,6,8,1,10,5,9,11]))))))))))) (.F 6 8 10 (.F 2 6 11 (.S 2 8 5 (.F 2 10 4 (.F 2 7 12 (.F 4 12 5 (.F 4 7 11 (.F 5 7 9 (.F 5 10 11 (.F 8 9 12 (.I false [3,6,2,5,10,9,11,4,7,1,8,12,0])))))))) (.F 2 8 12 (.F 5 8 9 (.F 7 9 12 (.F 4 12 5 (.S 2 4 7 (.F 2 5 10 (.F 4 10 11 (.F 5 7 11 (.I false [0,1,7,10,9,11,5,2,4,6,8,12,3])))) (.F 2 4 10 (.F 2 5 7 (.F 4 7 11 (.F 5 10 11 (.I true [0,1,4,5,11,2,7,9,10,8,6,3,12])))))))))))))) (.F 6 9 8 (.S 8 10 2 (.F 5 8 12 (.S 2 6 4 (.F 2 12 7 (.F 2 5 11 (.F 4 12 9 (.F 5 9 7 (.F 4 5 10 (.F 4 7 11 (.F 6 10 11 (.I false [2,3,6,0,4,12,11,9,7,8,10,1,5])))))))) (.F 2 6 11 (.F 4 6 10 (.F 5 10 11 (.F 4 11 7 (.S 2 4 5 (.F 2 7 12 (.F 4 9 12 (.F 5 7 9 (.I false [0,9,10,11,5,3,12,8,6,1,7,4,2])))) (.F 2 4 12 (.F 2 5 7 (.F 4 5 9 (.F 7 9 12 (.I false [0,3,12,2,4,6,8,1,7,11,5,9,10])))))))))))) (.F 8 10 5 (.F 2 8 12 (.S 2 5 4 (.F 2 7 11 (.F 2 6 10 (.F 4 6 11 (.X 4 10)))) (.S 2 5 7 (.F 5 11 4 (.F 5 9 12 (.F 4 9 7 (.X 4 12)))) (.F 2 5 11 (.F 2 7 4 (.F 2 6 10 (.F 4 6 11 (.X 4 10))))))))))))))) (.S 3 7 11 (.S 3 10 6 (.F 3 8 12 (.S 8 9 5 (.S 6 8 2 (.F 6 11 4 (.F 6 9 12 (.F 4 9 7 (.F 8 10 11 (.F 2 11 5 (.S 2 4 10 (.F 2 7 12 (.F 4 5 12 (.F 5 7 10 (.I true [0,4,1,12,3,10,9,2,7,6,8,11,5])))) (.F 2 4 12 (.F 2 7 10 (.F 4 5 10 (.F 5 7 12 (.I false [0,3,12,4,2,7,1,8,6,10,9,5,11]))))))))))) (.F 6 8 11 (.F 2 8 10 (.S 2 6 4 (.F 2 11 5 (.F 2 7 12 (.F 4 11 10 (.F 5 10 7 (.F 4 5 12 (.F 4 7 9 (.F 6 9 12 (.I false [6,3,2,5,9,10,7,4,11,1,12,8,0])))))))) (.F 2 6 12 (.F 4 6 9 (.F 7 9 12 (.F 4 12 5 (.S 2 4 7 (.F 2 5 11 (.F 4 10 11 (.F 5 7 10 (.I true [0,4,1,10,9,12,3,7,2,11,5,6,8])))) (.F 2 4 11 (.F 2 5 7 (.F 4 7 10 (.F 5 10 11 (.I false [0,4,2,3,12,7,1,9,10,6,8,11,5])))))))))))))) (.F 8 9 6 (.S 6 11 2 (.F 4 6 12 (.S 2 8 5 (.F 2 12 7 (.F 2 4 10 (.F 4 11 5 (.F 4 7 9 (.F 5 7 10 (.F 5 9 12 (.F 8 10 11 (.I false [3,2,6,0,12,4,7,9,11,8,1,10,5])))))))) (.F 2 8 10 (.F 5 8 11 (.F 4 11 10 (.F 5 10 7 (.S 2 4 5 (.F 2 7 12 (.F 4 7 9 (.F 5 9 12 (.I false [2,1,5,8,10,3,6,12,11,4,0,9,7])))) (.F 2 4 7 (.F 2 5 12 (.F 4 5 9 (.F 7 9 12 (.I false [3,0,12,2,6,4,7,1,8,11,9,5,10])))))))))))) (.F 6 11 4 (.F 2 6 12 (.S 2 4 5 (.F 2 7 10 (.F 2 8 11 (.X 4 10))) (.S 2 4 7 (.F 4 10 5 (.F 4 9 12 (.F 5 9 7 (.X 5 12)))) (.F 2 4 10 (.F 2 7 5 (.F 2 8 11 (.F 5 8 10 (.X 5 11))))))))))))) (.F 3 10 8 (.F 3 6 12 (.S 6 9 4 (.S 6 8 2 (.F 6 10 11 (.F 8 11 5 (.F 2 11 4 (.F 8 9 12 (.F 5 9 7 (.S 2 5 10 (.F 2 7 12 (.F 4 5 12 (.F 4 7 10 (.I false [0,9,10,8,6,12,3,11,5,2,4,7,1])))) (.F 2 5 12 (.F 2 7 10 (.F 4 5 10 (.F 4 7 12 (.I false [0,4,2,12,3,10,9,1,7,11,5,6,8]))))))))))) (.F 6 8 11 (.F 2 6 10 (.S 2 8 5 (.F 2 11 4 (.F 2 7 12 (.F 4 12 5 (.F 4 7 10 (.F 5 7 9 (.F 5 10 11 (.F 8 9 12 (.I false [2,3,6,7,9,4,0,12,11,10,8,5,1])))))))) (.F 2 8 12 (.F 5 8 9 (.F 7 9 12 (.F 4 12 5 (.S 2 4 7 (.F 2 5 11 (.F 4 10 11 (.F 5 7 10 (.I false [0,3,12,7,1,4,2,6,8,5,11,10,9])))) (.F 2 4 11 (.F 2 5 7 (.F 4 7 10 (.F 5 10 11 (.I false [0,9,10,6,8,5,11,3,12,7,1,2,4])))))))))))))) (.F 6 9 8 (.S 8 11 2 (.F 5 8 12 (.S 2 6 4 (.F 2 12 7 (.F 2 5 10 (.F 4 12 9 (.F 5 9 7 (.F 4 5 11 (.F 4 7 10 (.F 6 10 11 (.I false [3,6,2,4,7,11,9,5,10,0,12,8,1])))))))) (.F 2 6 10 (.F 4 6 11 (.F 5 11 10 (.F 4 10 7 (.S 2 4 5 (.F 2 7 12 (.F 4 9 12 (.F 5 7 9 (.I true [0,1,4,7,2,9,10,11,5,3,12,8,6])))) (.F 2 4 12 (.F 2 5 7 (.F 4 5 9 (.F 7 9 12 (.I false [0,1,7,5,11,2,4,9,10,12,3,6,8])))))))))))) (.F 8 11 5 (.F 2 8 12 (.S 2 5 4 (.F 2 7 10 (.F 2 6 11 (.F 4 6 10 (.X 4 11)))) (.S 2 5 7 (.F 5 10 4 (.F 5 9 12 (.F 4 9 7 (.X 4 12)))) (.F 2 5 10 (.F 2 7 4 (.F 2 6 11 (.F 4 6 10 (.X 4 11))))))))))))))) (.F 3 7 12 (.S 7 9 4 (.S 5 9 8 (.F 6 9 12 (.F 8 12 2 (.F 4 12 5 (.S 2 4 6 (.F 4 10 11 (.S 2 10 5 (.F 2 7 11 (.X 5 7)) (.F 2 10 7 (.F 2 5 11 (.X 5 7))))) (.S 2 4 10 (.F 2 6 11 (.F 2 5 7 (.X 4 6))) (.F 2 4 11 (.F 2 6 10 (.F 2 5 7 (.X 4 6))))))))) (.F 5 9 12 (.F 6 9 8 (.F 8 12 2 (.F 4 12 6 (.S 2 6 10 (.F 3 6 11 (.F 3 8 10 (.F 5 8 11 (.S 2 4 5 (.F 2 7 11 (.F 4 10 11 (.F 5 7 10 (.I false [3,0,12,8,1,6,2,4,7,9,11,10,5])))) (.F 2 4 11 (.F 2 5 7 (.F 4 5 10 (.F 7 10 11 (.I false [2,1,5,11,12,10,8,3,6,0,4,7,9]))))))))) (.F 2 6 11 (.F 3 6 10 (.F 3 8 11 (.F 5 8 10 (.S 2 4 5 (.F 2 7 10 (.F 4 10 11 (.F 5 7 11 (.I false [0,4,2,1,7,9,10,12,3,5,11,8,6])))) (.F 2 4 10 (.F 2 5 7 (.F 4 5 11 (.F 7 10 11 (.I true [0,4,1,3,12,7,2,9,10,8,6,5,11])))))))))))))))) (.F 7 9 5 (.S 4 9 6 (.F 8 9 12 (.F 6 12 2 (.F 4 12 5 (.S 2 4 7 (.F 4 10 11 (.X 7 10)) (.S 2 4 10 (.F 2 7 11 (.F 2 5 8 (.X 4 7))) (.F 2 4 11 (.F 2 7 10 (.F 2 5 8 (.X 4 7))))))))) (.F 4 9 12 (.F 6 9 8 (.F 6 12 2 (.F 5 12 8 (.S 2 8 10 (.F 3 8 11 (.F 3 6 10 (.F 4 6 11 (.S 2 4 5 (.F 2 7 11 (.F 4 7 10 (.F 5 10 11 (.I false [0,1,7,4,2,9,10,11,5,3,12,8,6])))) (.F 2 4 7 (.F 2 5 11 (.F 4 5 10 (.F 7 10 11 (.I true [0,1,4,10,9,11,5,2,7,12,3,6,8]))))))))) (.F 2 8 11 (.F 3 8 10 (.F 3 6 11 (.F 4 6 10 (.S 2 4 5 (.F 2 7 10 (.F 4 7 11 (.F 5 10 11 (.I false [0,3,12,8,6,1,7,4,2,9,10,11,5])))) (.F 2 4 7 (.F 2 5 10 (.F 4 5 11 (.F 7 10 11 (.I false [0,9,10,12,3,8,6,5,11,4,2,1,7])))))))))))))))))))))
def qfl:qbo:=(.S 3 7 2 (.S 3 9 6 (.F 3 11 8 (.F 3 10 12 (.S 6 11 2 (.F 6 12 8 (.F 4 6 10 (.P 0 3 4 9 10 6))) (.F 6 11 4 (.S 2 11 5 (.F 7 11 9 (.F 7 12 5 (.F 4 7 10 (.P 1 6 7 11 10 4)))) (.F 2 11 9 (.P 0 9 10 2 1 11))))))) (.S 3 9 11 (.S 7 11 4 (.S 5 11 2 (.F 6 11 8 (.S 3 6 10 (.F 3 8 12 (.S 2 8 4 (.P 0 3 4 7 8 2) (.F 2 8 10 (.P 0 9 10 1 2 8)))) (.F 3 6 12 (.F 3 8 10 (.P 1 8 9 10 11 3))))) (.F 5 11 8 (.P 1 3 5 9 8 11))) (.F 7 11 5 (.S 4 7 9 (.F 7 10 12 (.S 3 10 6 (.F 3 8 12 (.S 5 9 2 (.P 2 9 5 3 7 11) (.F 5 9 12 (.P 1 3 5 8 9 12)))) (.F 3 10 8 (.P 1 8 9 10 11 3)))) (.F 4 7 10 (.F 7 9 12 (.S 5 9 2 (.P 2 3 7 9 5 11) (.F 5 9 4 (.F 2 9 6 (.S 2 4 8 (.P 0 3 4 7 8 2) (.F 2 4 11 (.P 0 11 12 2 1 4))))))))))) (.F 3 9 12 (.S 3 10 6 (.F 3 8 11 (.S 6 12 2 (.F 6 8 4 (.F 6 9 11 (.S 2 8 5 (.F 2 9 4 (.X 2 10)) (.F 2 8 10 (.P 0 9 10 1 2 8))))) (.F 6 12 8 (.S 2 12 5 (.F 7 12 10 (.S 2 8 4 (.P 0 3 4 7 8 2) (.F 2 8 10 (.P 0 9 10 1 2 8)))) (.F 2 12 10 (.P 0 1 2 11 12 10)))))) (.F 3 10 8 (.F 3 6 11 (.S 6 9 2 (.S 4 6 8 (.F 6 10 12 (.F 7 12 5 (.F 2 12 8 (.F 5 8 11 (.P 0 11 12 8 7 5))))) (.F 4 6 10 (.F 6 8 12 (.S 2 10 5 (.P 0 5 6 10 9 2) (.F 2 10 12 (.P 0 11 12 1 2 10)))))) (.F 6 9 4 (.S 2 9 5 (.F 7 9 11 (.S 2 11 4 (.P 0 11 12 2 1 4) (.F 2 11 8 (.F 2 4 10 (.F 2 6 12 (.F 4 7 5 (.X 4 8))))))) (.F 2 9 11 (.P 0 9 10 2 1 11))))))))))) (.S 3 7 9 (.S 3 11 2 (.S 7 11 4 (.S 5 11 8 (.F 6 11 9 (.S 4 9 2 (.P 2 9 4 3 11 7) (.F 4 9 5 (.F 2 9 12 (.S 2 5 7 (.P 0 5 6 2 1 7) (.F 2 5 10 (.P 1 3 5 11 10 2))))))) (.F 5 11 9 (.F 6 11 8 (.S 3 6 10 (.F 3 8 12 (.S 4 6 2 (.F 2 9 12 (.X 4 9)) (.F 4 6 9 (.P 0 3 4 10 9 6)))) (.F 3 6 12 (.F 3 8 10 (.P 0 9 10 7 8 3))))))) (.F 7 11 5 (.S 4 7 2 (.F 7 10 12 (.S 3 10 6 (.F 3 8 12 (.S 2 10 5 (.P 1 3 5 11 10 2) (.F 2 10 8 (.P 0 9 10 1 2 8)))) (.F 3 10 8 (.P 0 9 10 7 8 3)))) (.F 4 7 10 (.P 0 3 4 9 10 7))))) (.S 3 11 6 (.S 2 3 8 (.F 3 10 12 (.S 7 12 2 (.S 5 12 8 (.F 6 12 9 (.F 8 11 4 (.F 6 8 10 (.F 2 6 4 (.P 1 6 7 4 12 2))))) (.F 5 12 9 (.F 6 12 8 (.S 6 9 2 (.F 4 6 10 (.F 2 10 5 (.P 0 5 6 10 9 2))) (.F 6 9 4 (.P 1 8 9 12 4 6)))))) (.F 7 12 5 (.F 8 12 6 (.P 0 8 7 6 5 12))))) (.S 2 3 10 (.F 3 8 12 (.S 6 8 2 (.P 0 1 2 7 8 6) (.S 6 8 4 (.F 6 10 12 (.F 2 6 9 (.F 8 10 5 (.F 2 8 11 (.F 4 10 7 (.P 0 3 4 9 10 7)))))) (.F 6 8 10 (.S 4 6 2 (.F 6 9 12 (.S 2 8 5 (.F 2 9 11 (.P 0 9 10 2 1 11)) (.F 2 8 11 (.P 2 8 11 10 3 6)))) (.F 4 6 9 (.F 2 6 12 (.P 2 10 3 6 12 8)))))))) (.F 2 3 12 (.P 0 3 4 2 1 12)))) (.F 3 11 8 (.S 2 3 6 (.P 0 1 2 5 6 3) (.S 2 3 10 (.F 3 6 12 (.S 6 10 4 (.F 6 8 2 (.P 0 1 2 7 8 6)) (.F 6 10 8 (.S 4 8 2 (.F 5 8 12 (.F 9 12 2 (.P 1 8 9 4 12 2))) (.F 4 8 5 (.F 2 8 12 (.P 2 10 3 8 12 6))))))) (.F 2 3 12 (.P 0 3 4 2 1 12))))))) (.S 3 7 10 (.S 7 12 2 (.S 3 12 6 (.F 9 12 5 (.F 8 12 10 (.S 3 8 2 (.P 2 8 3 12 7 10) (.F 3 8 11 (.F 2 3 9 (.S 5 7 4 (.F 5 8 2 (.P 1 3 5 9 8 2)) (.F 5 7 11 (.P 1 3 5 10 11 7)))))))) (.S 3 12 8 (.S 5 12 9 (.P 1 3 5 8 9 12) (.F 5 12 10 (.F 6 12 9 (.P 0 9 10 6 5 12)))) (.F 3 12 9 (.S 5 12 8 (.P 1 3 5 9 8 12) (.F 5 12 10 (.F 6 12 8 (.S 3 6 2 (.P 0 1 2 5 6 3) (.F 3 6 11 (.P 1 6 7 11 10 3))))))))) (.S 7 12 5 (.S 2 7 4 (.F 7 9 11 (.S 4 9 5 (.S 4 10 6 (.P 0 9 10 5 6 4) (.F 4 10 8 (.P 0 3 4 7 8 10))) (.F 4 9 6 (.F 5 9 2 (.F 3 9 12 (.S 4 10 5 (.P 0 5 6 10 9 4) (.F 4 10 8 (.P 0 3 4 7 8 10)))))))) (.S 2 7 9 (.P 0 1 2 8 7 9) (.F 2 7 11 (.F 4 7 9 (.P 0 3 4 10 9 7))))) (.F 7 12 9 (.S 2 7 4 (.F 5 7 11 (.P 1 3 5 10 11 7)) (.S 2 7 5 (.P 0 1 2 6 5 7) (.F 2 7 11 (.F 4 7 5 (.S 5 9 2 (.F 5 11 8 (.F 5 10 12 (.S 3 9 6 (.X 3 11) (.F 3 9 11 (.P 1 3 5 9 8 11))))) (.F 5 9 11 (.S 3 9 2 (.F 4 9 6 (.P 1 12 4 7 6 9)) (.F 3 9 6 (.F 2 9 4 (.P 2 11 7 9 4 5))))))))))))) (.S 3 7 11 (.S 3 9 2 (.S 3 6 8 (.F 3 10 12 (.S 6 10 2 (.F 6 12 9 (.P 2 9 3 6 10 12)) (.F 6 10 4 (.S 2 6 11 (.F 6 9 12 (.S 7 9 4 (.P 1 6 7 12 4 9) (.F 7 9 5 (.F 4 7 2 (.F 4 9 11 (.P 2 9 3 4 7 11)))))) (.F 2 6 12 (.F 6 9 11 (.F 8 12 5 (.F 7 12 9 (.F 4 9 5 (.P 0 5 6 9 10 4)))))))))) (.S 3 6 10 (.P 1 6 7 10 11 3) (.F 3 6 12 (.F 3 8 10 (.S 6 9 4 (.F 6 10 2 (.F 6 8 11 (.F 9 11 5 (.F 2 11 4 (.P 0 11 12 2 1 4))))) (.F 6 9 11 (.S 4 9 5 (.F 7 9 12 (.P 3 11 7 6 12 9)) (.F 4 9 7 (.F 5 9 12 (.P 0 11 12 6 5 9)))))))))) (.S 3 9 6 (.S 2 3 8 (.F 3 10 12 (.S 6 12 2 (.F 8 12 5 (.F 7 12 9 (.S 6 10 4 (.P 0 3 4 9 10 6) (.F 6 10 8 (.P 2 12 6 3 8 10))))) (.F 6 12 8 (.S 6 10 2 (.P 2 10 6 3 8 12) (.F 6 10 4 (.P 0 3 4 9 10 6)))))) (.S 2 3 10 (.F 3 8 12 (.P 0 11 12 7 8 3)) (.F 2 3 12 (.P 0 3 4 2 1 12)))) (.F 3 9 12 (.S 2 3 6 (.P 0 1 2 5 6 3) (.S 2 3 8 (.F 3 6 10 (.P 1 6 7 10 11 3)) (.F 2 3 10 (.F 3 6 8 (.S 6 10 4 (.F 6 12 2 (.F 6 9 11 (.S 7 10 5 (.P 1 3 5 11 10 7) (.F 7 10 12 (.P 1 6 7 4 12 10))))) (.F 6 10 12 (.S 7 10 4 (.P 1 6 7 12 4 10) (.F 7 10 5 (.P 1 3 5 11 10 7)))))))))))) (.F 3 7 12 (.S 3 9 2 (.S 3 10 6 (.F 3 8 11 (.P 0 11 12 8 7 3)) (.F 3 10 8 (.F 3 6 11 (.S 6 9 4 (.F 9 12 5 (.F 7 9 11 (.S 6 8 2 (.P 0 1 2 7 8 6) (.F 6 8 12 (.P 1 8 9 12 4 6))))) (.F 6 9 12 (.S 6 8 2 (.P 0 1 2 7 8 6) (.F 6 8 4 (.P 1 8 9 4 12 6)))))))) (.S 3 9 6 (.S 3 10 2 (.F 3 8 11 (.P 0 11 12 8 7 3)) (.F 3 10 8 (.F 2 3 11 (.S 6 11 4 (.F 8 11 5 (.P 1 3 5 10 11 8)) (.F 6 11 8 (.S 4 6 2 (.F 4 8 5 (.F 2 8 12 (.F 4 10 7 (.P 0 3 4 8 7 10)))) (.F 4 6 10 (.P 0 3 4 9 10 6)))))))) (.F 3 9 11 (.S 2 3 6 (.P 0 1 2 5 6 3) (.S 2 3 8 (.F 3 6 10 (.S 6 8 4 (.F 6 11 2 (.F 6 9 12 (.P 1 8 9 4 12 6))) (.S 6 8 11 (.S 4 6 2 (.F 6 9 12 (.S 2 9 5 (.P 1 3 5 8 9 2) (.F 2 9 7 (.P 0 1 2 8 7 9)))) (.F 4 6 9 (.P 0 3 4 10 9 6))) (.F 6 8 12 (.S 6 9 2 (.F 4 6 11 (.F 8 11 5 (.P 0 5 6 11 12 8))) (.F 6 9 4 (.P 0 3 4 10 9 6))))))) (.F 2 3 10 (.F 3 6 8 (.S 6 10 4 (.F 6 11 2 (.F 6 9 12 (.F 7 10 5 (.F 7 11 4 (.P 0 11 12 4 3 7))))) (.F 6 10 12 (.S 6 9 2 (.F 4 6 11 (.P 1 10 11 12 4 6)) (.F 6 9 4 (.F 2 6 11 (.S 7 9 2 (.P 0 1 2 8 7 9) (.F 7 9 5 (.F 2 7 4 (.F 2 9 12 (.F 2 5 8 (.F 5 10 4 (.P 0 5 6 10 9 4))))))))))))))))))))))))
theorem qen :
  xh false qfc (qa0 qdo) qdo 0 0 0=true:=by decide
theorem qey :
  xh false qfe (qa0 qdw) qdw 0 0 0=true:=by decide
theorem qf5 :
  xh true qfl (qa0 qew) qew 0 0 0=true:=by decide
lemma qaz {S:Finset (Finset (Fin 13))} :
  ∀ l:List (Nat × Nat × Nat),
   (∀ t∈l,∃ hu:t.1 < 13,∃ hv:t.2.1 < 13,∃ hw:t.2.2 < 13,
    ({⟨t.1,hu⟩,⟨t.2.1,hv⟩,⟨t.2.2,hw⟩}:Finset (Fin 13))∈S) ->
   qbf S (qa0 l) l
 | [],_=>qeo S
 | (u,v,w) :: rest,hall=>by
  obtain ⟨hu,hv,hw,hhead⟩:=hall (u,v,w) (List.mem_cons_self ..)
  exact qc0 (u:=⟨u,hu⟩) (v:=⟨v,hv⟩) (w:=⟨w,hw⟩)
   (qaz rest fun t ht=>hall t (List.mem_cons_of_mem _ ht)) hhead
def qc1 (w:Fin 13):Fin 13->Fin 13 :=
 match w.1 with
 | 4=>![0,1,2,4,3,8,7,6,5,9,10,11,12]
 | 5=>![0,1,2,5,6,3,4,8,7,9,10,11,12]
 | 6=>![0,1,2,8,7,4,3,5,6,9,10,11,12]
 | 7=>![0,1,2,7,8,6,5,3,4,9,10,11,12]
 | 8=>![0,1,2,6,5,7,8,4,3,9,10,11,12]
 | _=>![0,1,2,3,4,5,6,7,8,9,10,11,12]
def qff (w:Fin 13):Fin 13->Fin 13 :=
 match w.1 with
 | 4=>qc1 4
 | 5=>qc1 5
 | 6=>qc1 8
 | 7=>qc1 7
 | 8=>qc1 6
 | _=>qc1 3
def qah (w:Fin 13):Equiv.Perm (Fin 13) where
 toFun:=qc1 w
 invFun:=qff w
 left_inv:=by revert w;decide
 right_inv:=by revert w;decide
theorem qcm {S:Finset (Finset (Fin 13))}
  (hS:_STS S) (hP:qc7 S) :
  ∃ σ:Equiv.Perm (Fin 13),
   qbf (z7 σ S) (qa0 qdo) qdo \/
   qbf (z7 σ S) (qa0 qdw) qdw:=by
 obtain ⟨a,b,c,d,e,f,kh,k6,kb,ko,ks⟩:=hP;have q:=xn hS k6;have j:=xn hS kb;have r:=xn hS ko;have g:=xn hS ks
 have v5:b≠e:=fun h=>by
  subst h;have vh:c=d:=qct hS k6 (qa2 kb (qbj a d b));subst vh
  have kd:a∈({f,b,c}:Finset (Fin 13)) :=
   qk hS q.2.2 k6 ko (by simp) (by simp) (by simp) (by simp) (by simp)
  simp only [_mI,_mS] at kd
  rcases kd with h1 | h2 | h3
  . exact kh h1
  . exact q.1 h2
  . exact q.2.1 h3
 have vh:c≠d:=fun h=>by
  subst h;have hbe':b=e:=qct hS (qa2 k6 (qbj a b c)) kb;exact v5 hbe'
 obtain ⟨p2,_,m,ki,kc⟩:=jb hS kh
 have n:p2≠b/\p2≠c/\p2≠d/\p2≠e:=by
  refine ⟨?_,?_,?_,?_⟩
  .
   intro h
   have o:f∈({a,b,c}:Finset (Fin 13)) :=
    qk hS q.1 m k6 (by simp) (by simp [h]) (by simp) (by simp) (by simp)
   simp only [_mI,_mS] at o
   rcases o with h1 | h2 | h3
   . exact kh h1.symm
   . exact r.1 h2
   . exact g.1 h3
  .
   intro h
   have o:f∈({a,b,c}:Finset (Fin 13)) :=
    qk hS q.2.1 m k6 (by simp) (by simp [h]) (by simp) (by simp) (by simp)
   simp only [_mI,_mS] at o
   rcases o with h1 | h2 | h3
   . exact kh h1.symm
   . exact r.1 h2
   . exact g.1 h3
  .
   intro h
   have o:f∈({a,d,e}:Finset (Fin 13)) :=
    qk hS j.1 m kb (by simp) (by simp [h]) (by simp) (by simp) (by simp)
   simp only [_mI,_mS] at o
   rcases o with h1 | h2 | h3
   . exact kh h1.symm
   . exact r.2.1 h2
   . exact g.2.1 h3
  .
   intro h
   have o:f∈({a,d,e}:Finset (Fin 13)) :=
    qk hS j.2.1 m kb (by simp) (by simp [h]) (by simp) (by simp) (by simp)
   simp only [_mI,_mS] at o
   rcases o with h1 | h2 | h3
   . exact kh h1.symm
   . exact r.2.1 h2
   . exact g.2.1 h3
 let A7:Finset (Fin 13):={a,f,p2,b,c,d,e}
 have kk:A7.card=7:=by
  rw [_cI,_cI,_cI,
    _cI,_cI,_cI,
    _cS]
  . simp [j.2.2]
  . simp [vh,g.2.2]
  . simp [q.2.2,r.2.2,v5]
  . simp [n.1,n.2.1,n.2.2.1,n.2.2.2]
  . simp [kc.symm,r.1,g.1,r.2.1,g.2.1]
  . simp [kh,ki.symm,q.1,q.2.1,j.1,j.2.1]
 have vy:(Finset.univ \ A7).Nonempty:=by
  rw [← _cPs,_cSs (_sUn _),_cUn,Fintype.card_fin,kk];omega
 have k9:∀ x:Fin 13,x∉A7->opS hS a x∉A7:=by
  intro x hx hm
  have wd:a≠x:=fun h=>hx (by simp [A7,h])
  have ka:=j1 hS wd;simp only [A7,_mI,_mS] at hm
  rcases hm with h | h | h | h | h | h | h
  . exact (qac hS wd).1 h
  .
   have p:=qk hS kh ka m (by simp) (by simp [h]) (by simp) (by simp) (show x∈{a,x,opS hS a x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  .
   have p:=qk hS ki.symm ka m (by simp) (by simp [h]) (by simp) (by simp) (show x∈{a,x,opS hS a x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  .
   have p:=qk hS q.1 ka k6 (by simp) (by simp [h]) (by simp) (by simp) (show x∈{a,x,opS hS a x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  .
   have p:=qk hS q.2.1 ka k6 (by simp) (by simp [h]) (by simp) (by simp) (show x∈{a,x,opS hS a x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  .
   have p:=qk hS j.1 ka kb (by simp) (by simp [h]) (by simp) (by simp) (show x∈{a,x,opS hS a x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  .
   have p:=qk hS j.2.1 ka kb (by simp) (by simp [h]) (by simp) (by simp) (show x∈{a,x,opS hS a x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
 have kj:∀ x:Fin 13,x∉A7->opS hS f x∉A7:=by
  intro x hx hm
  have wm:f≠x:=fun h=>hx (by simp [A7,h])
  have ka:=j1 hS wm;simp only [A7,_mI,_mS] at hm
  rcases hm with h | h | h | h | h | h | h
  .
   have p:=qk hS kh.symm ka m (by simp) (by simp [h]) (by simp) (by simp) (show x∈{f,x,opS hS f x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  . exact (qac hS wm).1 h
  .
   have p:=qk hS kc.symm ka m (by simp) (by simp [h]) (by simp) (by simp) (show x∈{f,x,opS hS f x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  .
   have p:=qk hS r.1 ka ko (by simp) (by simp [h]) (by simp) (by simp) (show x∈{f,x,opS hS f x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  .
   have p:=qk hS g.1 ka ks (by simp) (by simp [h]) (by simp) (by simp) (show x∈{f,x,opS hS f x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  .
   have p:=qk hS r.2.1 ka ko (by simp) (by simp [h]) (by simp) (by simp) (show x∈{f,x,opS hS f x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
  .
   have p:=qk hS g.2.1 ka ks (by simp) (by simp [h]) (by simp) (by simp) (show x∈{f,x,opS hS f x} by simp)
   exact hx (by simp only [_mI,_mS] at p;rcases p with rfl | rfl | rfl <;> simp [A7])
 have kf:∀ x:Fin 13,x∉A7->opS hS a x≠opS hS f x:=fun x hx vx=>by
  have vm:a≠x:=fun h=>hx (by simp [A7,h])
  have ws:f≠x:=fun h=>hx (by simp [A7,h])
  have kd:=qk hS (qac hS vm).2 (j1 hS vm) (vx▸j1 hS ws)
   (by simp) (by simp) (by simp) (by simp) (show a∈{a,x,opS hS a x} by simp)
  simp only [_mI,_mS] at kd
  rcases kd with h1 | h2 | h3
  . exact kh h1
  . exact vm h2
  . exact (qac hS vm).1 h3.symm
 obtain ⟨x3,w3⟩:=vy;have ku:x3∉A7:=(_mSd.mp w3).2
 have vj:a≠x3:=fun h=>ku (by simp [A7,h])
 have w4:f≠x3:=fun h=>ku (by simp [A7,h])
 obtain ⟨x4,k0,v0,_,v7⟩:=jb hS vj;have y0:x4∉A7:=k0▸k9 x3 ku;obtain ⟨x5,k5,ky,_,v3⟩:=jb hS w4;have vw:x5∉A7:=k5▸kj x3 ku
 have v4:a≠x5:=fun h=>vw (by simp [A7,h])
 obtain ⟨x6,k2,v6,_,v2⟩:=jb hS v4;have vr:x6∉A7:=k2▸k9 x5 vw
 have vf:f≠x6:=fun h=>vr (by simp [A7,h])
 obtain ⟨x7,k8,vd,_,kw⟩:=jb hS vf;have vq:x7∉A7:=k8▸kj x6 vr
 have va:a≠x7:=fun h=>vq (by simp [A7,h])
 obtain ⟨x8,k7,vc,_,v8⟩:=jb hS va;have wp:x8∉A7:=k7▸k9 x7 vq;have wh:x3≠x4:=v7.symm;have w1:x3≠x5:=v3.symm;have vp:x4≠x5:=fun h=>kf x3 ku (k0.symm.trans (h.trans k5));have vv:x5≠x6:=v2.symm
 have w2:x3≠x6:=fun h=>vp (by rw [k0,h,k2,zj hS v4])
 have w9:x4≠x6:=fun h=>w1 (qm hS vj v4 (k0.symm.trans (h.trans k2)));have wk:x6≠x7:=kw.symm;have wb:x5≠x7:=fun h=>w2 (qm hS w4 vf (k5.symm.trans (h.trans k8)))
 have wl:x3≠x7:=fun h=>vv (by rw [k5,h,k8,zj hS vf])
 have wa:x4≠x7:=by
  intro kr;let B11:Finset (Fin 13):=A7∪{x3,x4,x5,x6}
  have w0:Disjoint A7 {x3,x4,x5,x6}:=by
   rw [_dR];intro z hz;simp only [_mI,_mS] at hz
   rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have wx:({x3,x4,x5,x6}:Finset (Fin 13)).card=4:=by
   rw [_cI,_cI,_cI,_cS]
   . simp [vv]
   . simp [vp,w9]
   . simp [wh,w1,w2]
  have kq:B11.card=11:=by rw [_cU w0,kk,wx]
  have vs:(Finset.univ \ B11).card=2:=by
   rw [_cSs (_sUn _),_cUn,Fintype.card_fin,kq]
  have kt:∀ y:Fin 13,y∉B11->opS hS a y∉B11/\opS hS f y∉B11:=by
   intro y kn;have vk:y∉A7:=fun h=>kn (_mL _ h)
   have ve:a≠y:=fun h=>vk (by simp [A7,h])
   have vg:f≠y:=fun h=>vk (by simp [A7,h])
   constructor
   .
    intro hm;rcases _mUn.mp hm with hmA | hm4
    . exact k9 y vk hmA
    .
     simp only [_mI,_mS] at hm4
     rcases hm4 with h | h | h | h
     . exact kn (_mR _ (by have:=zj hS ve;rw [h,← k0] at this;simp [← this]))
     . exact kn (_mR _ (by have:=qm hS ve vj (h.trans k0);simp [this]))
     . exact kn (_mR _ (by have:=zj hS ve;rw [h,← k2] at this;simp [← this]))
     . exact kn (_mR _ (by have:=qm hS ve v4 (h.trans k2);simp [this]))
   .
    intro hm;rcases _mUn.mp hm with hmA | hm4
    . exact kj y vk hmA
    .
     simp only [_mI,_mS] at hm4
     rcases hm4 with h | h | h | h
     . exact kn (_mR _ (by have:=zj hS vg;rw [h,← k5] at this;simp [← this]))
     . exact kn (_mR _ (by have:=qm hS vg vf ((h.trans kr).trans k8);simp [this]))
     . exact kn (_mR _ (by have:=qm hS vg w4 (h.trans k5);simp [this]))
     . exact kn (_mR _ (by have:=zj hS vg;rw [h,← k8,← kr] at this;simp [← this]))
  obtain ⟨u,vo⟩:=_cPs.mp (by omega:0 < (Finset.univ \ B11).card)
  have vt:u∉B11:=(_mSd.mp vo).2;have vu:u∉A7:=fun h=>vt (_mL _ h)
  have wz:a≠u:=fun h=>vu (by simp [A7,h])
  have y2:f≠u:=fun h=>vu (by simp [A7,h])
  have wr:opS hS a u∈(Finset.univ \ B11).erase u :=
   _mE.mpr ⟨(qac hS wz).2,_mSd.mpr ⟨_mU _,(kt u vt).1⟩⟩
  have wq:opS hS f u∈(Finset.univ \ B11).erase u :=
   _mE.mpr ⟨(qac hS y2).2,_mSd.mpr ⟨_mU _,(kt u vt).2⟩⟩
  obtain ⟨v,kz⟩:=_c1.mp (by rw [_cEr vo,vs]:((Finset.univ \ B11).erase u).card=1)
  have vl:opS hS a u=opS hS f u :=
   (_mS.mp (kz▸wr)).trans (_mS.mp (kz▸wq)).symm
  exact kf u vu vl
 have wt:x7≠x8:=v8.symm
 have ww:x3≠x8:=fun h=>wa (by rw [k0,h,k7,zj hS va])
 have y3:x4≠x8:=fun h=>wl (qm hS vj va (k0.symm.trans (h.trans k7)))
 have wu:x5≠x8:=fun h=>wk (by rw [k2,h,k7,zj hS va])
 have wo:x6≠x8:=fun h=>wb (qm hS v4 va (k2.symm.trans (h.trans k7)))
 have k4:∀ x:Fin 13,x∉A7->x≠a/\x≠f/\x≠p2/\x≠b/\x≠c/\x≠d/\x≠e:=fun x hx =>
  ⟨fun h=>hx (by simp [A7,h]),fun h=>hx (by simp [A7,h]),fun h=>hx (by simp [A7,h]),
  fun h=>hx (by simp [A7,h]),fun h=>hx (by simp [A7,h]),fun h=>hx (by simp [A7,h]),
  fun h=>hx (by simp [A7,h])⟩
 have n3:=k4 x3 ku;have n4:=k4 x4 y0;have n5:=k4 x5 vw;have n6:=k4 x6 vr;have n7:=k4 x7 vq;have n8:=k4 x8 wp;let l:List (Fin 13):=[a,f,p2,x3,x4,x5,x6,x7,x8,b,c,d,e]
 have wy:l.Nodup:=by
  simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,List.nodup_nil,and_true]
  exact ⟨⟨kh,ki.symm,n3.1.symm,n4.1.symm,n5.1.symm,n6.1.symm,n7.1.symm,n8.1.symm,
      q.1,q.2.1,j.1,j.2.1⟩,
     ⟨kc.symm,n3.2.1.symm,n4.2.1.symm,n5.2.1.symm,n6.2.1.symm,n7.2.1.symm,n8.2.1.symm,
      r.1,g.1,r.2.1,g.2.1⟩,
     ⟨n3.2.2.1.symm,n4.2.2.1.symm,n5.2.2.1.symm,n6.2.2.1.symm,n7.2.2.1.symm,n8.2.2.1.symm,
      n.1,n.2.1,n.2.2.1,n.2.2.2⟩,
     ⟨wh,w1,w2,wl,ww,n3.2.2.2.1,n3.2.2.2.2.1,n3.2.2.2.2.2.1,n3.2.2.2.2.2.2⟩,
     ⟨vp,w9,wa,y3,n4.2.2.2.1,n4.2.2.2.2.1,n4.2.2.2.2.2.1,n4.2.2.2.2.2.2⟩,
     ⟨vv,wb,wu,n5.2.2.2.1,n5.2.2.2.2.1,n5.2.2.2.2.2.1,n5.2.2.2.2.2.2⟩,
     ⟨wk,wo,n6.2.2.2.1,n6.2.2.2.2.1,n6.2.2.2.2.2.1,n6.2.2.2.2.2.2⟩,
     ⟨wt,n7.2.2.2.1,n7.2.2.2.2.1,n7.2.2.2.2.2.1,n7.2.2.2.2.2.2⟩,
     ⟨n8.2.2.2.1,n8.2.2.2.2.1,n8.2.2.2.2.2.1,n8.2.2.2.2.2.2⟩,
     ⟨q.2.2,r.2.2,v5⟩,
     ⟨vh,g.2.2⟩,
     j.2.2⟩
 obtain ⟨σ,hσ⟩:=qcz l rfl wy;have hσ0:σ a=0:=hσ 0;have hσ1:σ f=1:=hσ 1;have hσ2:σ p2=2:=hσ 2;have hσ3:σ x3=3:=hσ 3;have hσ4:σ x4=4:=hσ 4;have hσ5:σ x5=5:=hσ 5;have hσ6:σ x6=6:=hσ 6;have hσ7:σ x7=7:=hσ 7;have hσ8:σ x8=8:=hσ 8
 have hσ9:σ b=9:=hσ 9;have hσ10:σ c=10:=hσ 10;have hσ11:σ d=11:=hσ 11;have hσ12:σ e=12:=hσ 12;have hS':=qaj hS σ;set S':=z7 σ S
 have kp:({0,1,2}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ1,hσ2] using qf (σ:=σ) m
 have wn:({0,3,4}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ3,hσ4] using qf (σ:=σ) v0
 have wf:({0,5,6}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ5,hσ6] using qf (σ:=σ) v6
 have w5:({0,7,8}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ7,hσ8] using qf (σ:=σ) vc
 have v1:({0,9,10}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ9,hσ10] using qf (σ:=σ) k6
 have vi:({0,11,12}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ11,hσ12] using qf (σ:=σ) kb
 have kx:({1,3,5}:Finset (Fin 13))∈S':=by simpa [S',hσ1,hσ3,hσ5] using qf (σ:=σ) ky
 have v9:({1,6,7}:Finset (Fin 13))∈S':=by simpa [S',hσ1,hσ6,hσ7] using qf (σ:=σ) vd
 have kl:({1,9,11}:Finset (Fin 13))∈S':=by simpa [S',hσ1,hσ9,hσ11] using qf (σ:=σ) ko
 have km:({1,10,12}:Finset (Fin 13))∈S':=by simpa [S',hσ1,hσ10,hσ12] using qf (σ:=σ) ks
 have w6:({1,8,4}:Finset (Fin 13))∈S':=by
  obtain ⟨z,_,k3,wc,wi⟩:=jb hS' (by decide:(1:Fin 13)≠8)
  have hz:z=4:=by
   fin_cases z
   . have h8:=qk hS' (by decide:(1:Fin 13)≠0) k3 kp (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,0}:Finset (Fin 13)) by simp);simp at h8
   . exact absurd rfl wc
   . have h8:=qk hS' (by decide:(1:Fin 13)≠2) k3 kp (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,2}:Finset (Fin 13)) by simp);simp at h8
   . have h8:=qk hS' (by decide:(1:Fin 13)≠3) k3 kx (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,3}:Finset (Fin 13)) by simp);simp at h8
   . rfl
   . have h8:=qk hS' (by decide:(1:Fin 13)≠5) k3 kx (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,5}:Finset (Fin 13)) by simp);simp at h8
   . have h8:=qk hS' (by decide:(1:Fin 13)≠6) k3 v9 (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,6}:Finset (Fin 13)) by simp);simp at h8
   . have h8:=qk hS' (by decide:(1:Fin 13)≠7) k3 v9 (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,7}:Finset (Fin 13)) by simp);simp at h8
   . exact absurd rfl wi
   . have h8:=qk hS' (by decide:(1:Fin 13)≠9) k3 kl (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,9}:Finset (Fin 13)) by simp);simp at h8
   . have h8:=qk hS' (by decide:(1:Fin 13)≠10) k3 km (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,10}:Finset (Fin 13)) by simp);simp at h8
   . have h8:=qk hS' (by decide:(1:Fin 13)≠11) k3 kl (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,11}:Finset (Fin 13)) by simp);simp at h8
   . have h8:=qk hS' (by decide:(1:Fin 13)≠12) k3 km (by simp) (by simp) (by simp) (by simp) (show (8:Fin 13)∈({1,8,12}:Finset (Fin 13)) by simp);simp at h8
  exact hz▸k3
 obtain ⟨w,_,k1,vb,kv⟩:=jb hS' (by decide:(2:Fin 13)≠9)
 have kg:∀ t∈qdy ++ qe5,∃ hu:t.1 < 13,∃ hv:t.2.1 < 13,∃ hw:t.2.2 < 13,
   ({⟨t.1,hu⟩,⟨t.2.1,hv⟩,⟨t.2.2,hw⟩}:Finset (Fin 13))∈S':=by
  intro t ht
  simp only [qdy,qe5,List.cons_append,List.nil_append,
   List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  . exact ⟨by decide,by decide,by decide,kx⟩
  . exact ⟨by decide,by decide,by decide,v9⟩
  . exact ⟨by decide,by decide,by decide,w6⟩
  . exact ⟨by decide,by decide,by decide,kl⟩
  . exact ⟨by decide,by decide,by decide,km⟩
  . exact ⟨by decide,by decide,by decide,kp⟩
  . exact ⟨by decide,by decide,by decide,wn⟩
  . exact ⟨by decide,by decide,by decide,wf⟩
  . exact ⟨by decide,by decide,by decide,w5⟩
  . exact ⟨by decide,by decide,by decide,v1⟩
  . exact ⟨by decide,by decide,by decide,vi⟩
 have i:∀ k:Fin 13,k∈({3,4,5,6,7,8}:Finset (Fin 13))->w=k ->
   ∃ σ':Equiv.Perm (Fin 13),qbf (z7 σ' S) (qa0 qdw) qdw:=by
  intro k hk wv
  refine ⟨σ.trans (qah k),?_⟩
  rw [← xz];apply qaz;intro t ht
  rcases List.mem_cons.mp ht with rfl | ht'
  .
   refine ⟨by decide,by decide,by decide,?_⟩
   have we:({2,9,k}:Finset (Fin 13))∈S':=wv▸k1;have vn:=qf (σ:=qah k) we
   have w7:qah k 2=2:=by
    simp only [_mI,_mS] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
   have wj:qah k 9=9:=by
    simp only [_mI,_mS] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
   have w8:qah k k=3:=by
    simp only [_mI,_mS] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
   rw [w7,wj,w8] at vn;exact vn
  .
   have vz:∀ t∈qdy ++ qe5,∃ hu:t.1 < 13,∃ hv:t.2.1 < 13,∃ hw:t.2.2 < 13,
     ∃ t0∈qdy ++ qe5,∃ h1:t0.1 < 13,∃ h2:t0.2.1 < 13,∃ h3:t0.2.2 < 13,
     ({qah k ⟨t0.1,h1⟩,qah k ⟨t0.2.1,h2⟩,qah k ⟨t0.2.2,h3⟩}:Finset (Fin 13)) =
      {⟨t.1,hu⟩,⟨t.2.1,hv⟩,⟨t.2.2,hw⟩}:=by
    simp only [_mI,_mS] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
   obtain ⟨hu,hv,hw,t0,y1,h1,h2,h3,vx⟩:=vz t ht';obtain ⟨_,_,_,ht0S'⟩:=kg t0 y1;exact ⟨hu,hv,hw,vx▸qf (σ:=qah k) ht0S'⟩
 fin_cases w
 . have h9:=qk hS' (by decide:(2:Fin 13)≠0) k1 kp (by simp) (by simp) (by simp) (by simp) (show (9:Fin 13)∈({2,9,0}:Finset (Fin 13)) by simp);simp at h9
 . have h9:=qk hS' (by decide:(2:Fin 13)≠1) k1 kp (by simp) (by simp) (by simp) (by simp) (show (9:Fin 13)∈({2,9,1}:Finset (Fin 13)) by simp);simp at h9
 . exact absurd rfl vb
 . obtain ⟨σ',ke⟩:=i 3 (by decide) rfl;exact ⟨σ',Or.inr ke⟩
 . obtain ⟨σ',ke⟩:=i 4 (by decide) rfl;exact ⟨σ',Or.inr ke⟩
 . obtain ⟨σ',ke⟩:=i 5 (by decide) rfl;exact ⟨σ',Or.inr ke⟩
 . obtain ⟨σ',ke⟩:=i 6 (by decide) rfl;exact ⟨σ',Or.inr ke⟩
 . obtain ⟨σ',ke⟩:=i 7 (by decide) rfl;exact ⟨σ',Or.inr ke⟩
 . obtain ⟨σ',ke⟩:=i 8 (by decide) rfl;exact ⟨σ',Or.inr ke⟩
 . exact absurd rfl kv
 . have h2:=qk hS' (by decide:(9:Fin 13)≠10) k1 v1 (by simp) (by simp) (by simp) (by simp) (show (2:Fin 13)∈({2,9,10}:Finset (Fin 13)) by simp);simp at h2
 . have h2:=qk hS' (by decide:(9:Fin 13)≠11) k1 kl (by simp) (by simp) (by simp) (by simp) (show (2:Fin 13)∈({2,9,11}:Finset (Fin 13)) by simp);simp at h2
 .
  refine ⟨σ,Or.inl (qaz qdo fun t ht=>?_)⟩
  rcases List.mem_cons.mp ht with rfl | ht'
  . exact ⟨by decide,by decide,by decide,k1⟩
  . exact kg t ht'
theorem qbq {S:Finset (Finset (Fin 13))}
  (hS:_STS S) (hnoP:¬ qc7 S) :
  ∃ σ:Equiv.Perm (Fin 13),
   qbf (z7 σ S) (qa0 qew) qew/\¬ qc7 (z7 σ S):=by
 let a:Fin 13:=0;let f:Fin 13:=1
 have kz:a≠f:=by decide
 obtain ⟨p2,_,o,ks,kj⟩:=jb hS kz;let A3:Finset (Fin 13):={a,f,p2};have k9:A3.card=3:=hS.1 _ o
 have m:∀ x:Fin 13,x∉A3->opS hS a x∉A3:=by
  intro x hx hm
  have yt:a≠x:=fun h=>hx (by simp [A3,h])
  have vk:=j1 hS yt;simp only [A3,_mI,_mS] at hm
  rcases hm with h | h | h
  . exact (qac hS yt).1 h
  .
   have kd:=qk hS kz vk o (by simp) (by simp [h]) (by simp) (by simp) (show x∈{a,x,opS hS a x} by simp)
   exact hx kd
  .
   have kd:=qk hS ks.symm vk o (by simp) (by simp [h]) (by simp) (by simp) (show x∈{a,x,opS hS a x} by simp)
   exact hx kd
 have k0:∀ x:Fin 13,x∉A3->opS hS f x∉A3:=by
  intro x hx hm
  have hxf:f≠x:=fun h=>hx (by simp [A3,h])
  have vk:=j1 hS hxf;simp only [A3,_mI,_mS] at hm
  rcases hm with h | h | h
  .
   have kd:=qk hS kz.symm vk o (by simp) (by simp [h]) (by simp) (by simp) (show x∈{f,x,opS hS f x} by simp)
   exact hx kd
  . exact (qac hS hxf).1 h
  .
   have kd:=qk hS kj.symm vk o (by simp) (by simp [h]) (by simp) (by simp) (show x∈{f,x,opS hS f x} by simp)
   exact hx kd
 have k5:∀ x:Fin 13,x∉A3->opS hS a x≠opS hS f x:=fun x hx heq=>by
  have wh:a≠x:=fun h=>hx (by simp [A3,h])
  have hfx:f≠x:=fun h=>hx (by simp [A3,h])
  have vh:=qk hS (qac hS wh).2 (j1 hS wh) (heq▸j1 hS hfx)
   (by simp) (by simp) (by simp) (by simp) (show a∈{a,x,opS hS a x} by simp)
  simp only [_mI,_mS] at vh
  rcases vh with h1 | h2 | h3
  . exact kz h1
  . exact wh h2
  . exact (qac hS wh).1 h3.symm
 have yf:(Finset.univ \ A3).Nonempty:=by
  rw [← _cPs,_cSs (_sUn _),_cUn,Fintype.card_fin,k9];omega
 obtain ⟨x3,yn⟩:=yf;have v3:x3∉A3:=(_mSd.mp yn).2
 have kw:a≠x3:=fun h=>v3 (by simp [A3,h])
 have va:f≠x3:=fun h=>v3 (by simp [A3,h])
 obtain ⟨x4,p,km,_,w0⟩:=jb hS kw;have hx4:x4∉A3:=p▸m x3 v3;obtain ⟨x5,b,kl,_,vm⟩:=jb hS va;have ye:x5∉A3:=b▸k0 x3 v3
 have ko:a≠x5:=fun h=>ye (by simp [A3,h])
 obtain ⟨x6,r,kp,_,vl⟩:=jb hS ko;have y1:x6∉A3:=r▸m x5 ye
 have ku:f≠x6:=fun h=>y1 (by simp [A3,h])
 obtain ⟨x7,j,kq,_,vc⟩:=jb hS ku;have wy:x7∉A3:=j▸k0 x6 y1
 have ki:a≠x7:=fun h=>wy (by simp [A3,h])
 obtain ⟨x8,w,w3,_,w1⟩:=jb hS ki;have y0:x8∉A3:=w▸m x7 wy
 have kk:f≠x8:=fun h=>y0 (by simp [A3,h])
 obtain ⟨x9,i,vx,_,vy⟩:=jb hS kk;have yi:x9∉A3:=i▸k0 x8 y0
 have kf:a≠x9:=fun h=>yi (by simp [A3,h])
 obtain ⟨k1,q,v7,_,v4⟩:=jb hS kf;have vs:k1∉A3:=q▸m x9 yi
 have ka:f≠k1:=fun h=>vs (by simp [A3,h])
 obtain ⟨k6,e,v6,_,kx⟩:=jb hS ka;have vw:k6∉A3:=e▸k0 k1 vs
 have k7:a≠k6:=fun h=>vw (by simp [A3,h])
 obtain ⟨k8,g,v8,_,v0⟩:=jb hS k7;have yx:k8∉A3:=g▸m k6 vw;have v5:x3≠x4:=w0.symm;have wl:x3≠x5:=vm.symm;have w8:x4≠x5:=fun h=>k5 x3 v3 (p.symm.trans (h.trans b));have wf:x5≠x6:=vl.symm
 have wm:x3≠x6:=fun h=>w8 (by rw [p,h,r,zj hS ko])
 have wz:x4≠x6:=fun h=>wl (qm hS kw ko (p.symm.trans (h.trans r)));have wj:x6≠x7:=vc.symm;have wb:x5≠x7:=fun h=>wm (qm hS va ku (b.symm.trans (h.trans j)))
 have wk:x3≠x7:=fun h=>wf (by rw [b,h,j,zj hS ku])
 have wa:x4≠x7:=fun h=>hnoP ⟨a,x3,x4,x5,x6,f,kz,km,kp,kl,
  qa2 (h▸kq) (qbj f x6 x4)⟩
 have wd:x7≠x8:=w1.symm
 have wi:x3≠x8:=fun h=>wa (by rw [p,h,w,zj hS ki])
 have yo:x4≠x8:=fun h=>wk (qm hS kw ki (p.symm.trans (h.trans w)))
 have we:x5≠x8:=fun h=>wj (by rw [r,h,w,zj hS ki])
 have w9:x6≠x8:=fun h=>wb (qm hS ko ki (r.symm.trans (h.trans w)));have ya:x8≠x9:=vy.symm
 have ym:x3≠x9:=fun h=>we (by rw [b,h,i,zj hS kk])
 have yb:x5≠x9:=fun h=>wi (qm hS va kk (b.symm.trans (h.trans i)))
 have yj:x6≠x9:=fun h=>wd (by rw [j,h,i,zj hS kk])
 have yh:x7≠x9:=fun h=>w9 (qm hS ku kk (j.symm.trans (h.trans i)))
 have yg:x4≠x9:=by
  intro v2;let B9:Finset (Fin 13):=A3∪{x3,x4,x5,x6,x7,x8}
  have ky:Disjoint A3 {x3,x4,x5,x6,x7,x8}:=by
   rw [_dR];intro z hz;simp only [_mI,_mS] at hz
   rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h6c:({x3,x4,x5,x6,x7,x8}:Finset (Fin 13)).card=6:=by
   rw [_cI,_cI,_cI,
     _cI,_cI,_cS]
   . simp [wd]
   . simp [wj,w9]
   . simp [wf,wb,we]
   . simp [w8,wz,wa,yo]
   . simp [v5,wl,wm,wk,wi]
  have v9:B9.card=9:=by rw [_cU ky,k9,h6c]
  have hrem4:(Finset.univ \ B9).card=4:=by
   rw [_cSs (_sUn _),_cUn,Fintype.card_fin,v9]
  have kv:∀ y:Fin 13,y∉B9->opS hS a y∉B9/\opS hS f y∉B9:=by
   intro y c;have kh:y∉A3:=fun h=>c (_mL _ h)
   have k3:a≠y:=fun h=>kh (by simp [A3,h])
   have k4:f≠y:=fun h=>kh (by simp [A3,h])
   constructor
   .
    intro hm;rcases _mUn.mp hm with hmA | hm6
    . exact m y kh hmA
    .
     simp only [_mI,_mS] at hm6
     rcases hm6 with h | h | h | h | h | h
     . exact c (_mR _ (by have:=zj hS k3;rw [h,← p] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k3 kw (h.trans p);simp [this]))
     . exact c (_mR _ (by have:=zj hS k3;rw [h,← r] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k3 ko (h.trans r);simp [this]))
     . exact c (_mR _ (by have:=zj hS k3;rw [h,← w] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k3 ki (h.trans w);simp [this]))
   .
    intro hm;rcases _mUn.mp hm with hmA | hm6
    . exact k0 y kh hmA
    .
     simp only [_mI,_mS] at hm6
     rcases hm6 with h | h | h | h | h | h
     . exact c (_mR _ (by have:=zj hS k4;rw [h,← b] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k4 kk ((h.trans v2).trans i);simp [this]))
     . exact c (_mR _ (by have:=qm hS k4 va (h.trans b);simp [this]))
     . exact c (_mR _ (by have:=zj hS k4;rw [h,← j] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k4 ku (h.trans j);simp [this]))
     . exact c (_mR _ (by have:=zj hS k4;rw [h,← i,← v2] at this;simp [← this]))
  obtain ⟨u1,yl⟩:=_cPs.mp (by omega:0 < (Finset.univ \ B9).card)
  have vn:u1∉B9:=(_mSd.mp yl).2;have vi:u1∉A3:=fun h=>vn (_mL _ h)
  have wu:a≠u1:=fun h=>vi (by simp [A3,h])
  have wt:f≠u1:=fun h=>vi (by simp [A3,h])
  obtain ⟨u2,kb,vv,_,vz⟩:=jb hS wu;have yv:u2∉B9:=kb▸(kv u1 vn).1;obtain ⟨u3,kc,vr,_,vo⟩:=jb hS wt;have hu3:u3∉B9:=kc▸(kv u1 vn).2;have hu3A:u3∉A3:=fun h=>hu3 (_mL _ h)
  have w6:a≠u3:=fun h=>hu3A (by simp [A3,h])
  obtain ⟨u4,kg,w4,_,vd⟩:=jb hS w6;have yy:u4∉B9:=kg▸(kv u3 hu3).1;have hu4A:u4∉A3:=fun h=>yy (_mL _ h)
  have v1:f≠u4:=fun h=>hu4A (by simp [A3,h])
  have n:u1≠u2:=vz.symm;have yr:u1≠u3:=vo.symm;have yu:u2≠u3:=fun h=>k5 u1 vi (kb.symm.trans (h.trans kc));have h34':u3≠u4:=vd.symm
  have h14':u1≠u4:=fun h=>yu (by rw [kb,h,kg,zj hS w6])
  have h24':u2≠u4:=fun h=>yr (qm hS wu w6 (kb.symm.trans (h.trans kg)))
  have yd:({u1,u2,u3,u4}:Finset (Fin 13)) ⊆ Finset.univ \ B9:=by
   intro z hz;simp only [_mI,_mS] at hz
   rcases hz with rfl | rfl | rfl | rfl <;> exact _mSd.mpr ⟨_mU _,by assumption⟩
  have hcard4:({u1,u2,u3,u4}:Finset (Fin 13)).card=4:=by
   rw [_cI,_cI,_cI,_cS]
   . simp [h34']
   . simp [yu,h24']
   . simp [n,yr,h14']
  have heq4:({u1,u2,u3,u4}:Finset (Fin 13))=Finset.univ \ B9 :=
   _eSC yd (by omega)
  have kr:opS hS f u4∈({u1,u2,u3,u4}:Finset (Fin 13)) :=
   heq4.symm▸_mSd.mpr ⟨_mU _,(kv u4 yy).2⟩
  simp only [_mI,_mS] at kr
  rcases kr with h | h | h | h
  . exact h34' (by have:=zj hS v1;rw [h,← kc] at this;exact this)
  .
   exact hnoP ⟨a,u1,u2,u3,u4,f,kz,vv,w4,vr,
    qa2 (h▸j1 hS v1) (qbj f u4 u2)⟩
  . exact h14' (qm hS wt v1 (kc.symm.trans h.symm))
  . exact (qac hS v1).2 h
 have vq:x9≠k1:=v4.symm
 have ve:x3≠k1:=fun h=>yg (by rw [p,h,q,zj hS kf])
 have wq:x4≠k1:=fun h=>ym (qm hS kw kf (p.symm.trans (h.trans q)))
 have w5:x5≠k1:=fun h=>yj (by rw [r,h,q,zj hS kf])
 have w7:x6≠k1:=fun h=>yb (qm hS ko kf (r.symm.trans (h.trans q)))
 have vp:x7≠k1:=fun h=>ya (by rw [w,h,q,zj hS kf])
 have vb:x8≠k1:=fun h=>yh (qm hS ki kf (w.symm.trans (h.trans q)));have vf:k1≠k6:=kx.symm
 have wx:x3≠k6:=fun h=>w5 (by rw [b,h,e,zj hS ka])
 have wp:x5≠k6:=fun h=>ve (qm hS va ka (b.symm.trans (h.trans e)))
 have ws:x6≠k6:=fun h=>vp (by rw [j,h,e,zj hS ka])
 have wv:x7≠k6:=fun h=>w7 (qm hS ku ka (j.symm.trans (h.trans e)))
 have wn:x8≠k6:=fun h=>vq (by rw [i,h,e,zj hS ka])
 have wo:x9≠k6:=fun h=>vb (qm hS kk ka (i.symm.trans (h.trans e)))
 have wr:x4≠k6:=by
  intro kn;let B11:Finset (Fin 13):=A3∪{x3,x4,x5,x6,x7,x8,x9,k1}
  have ky:Disjoint A3 {x3,x4,x5,x6,x7,x8,x9,k1}:=by
   rw [_dR];intro z hz;simp only [_mI,_mS] at hz
   rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h8c:({x3,x4,x5,x6,x7,x8,x9,k1}:Finset (Fin 13)).card=8:=by
   rw [_cI,_cI,_cI,
     _cI,_cI,_cI,
     _cI,_cS]
   . simp [vq]
   . simp [ya,vb]
   . simp [wd,yh,vp]
   . simp [wj,w9,yj,w7]
   . simp [wf,wb,we,yb,w5]
   . simp [w8,wz,wa,yo,yg,wq]
   . simp [v5,wl,wm,wk,wi,ym,ve]
  have kt:B11.card=11:=by rw [_cU ky,k9,h8c]
  have y2:(Finset.univ \ B11).card=2:=by
   rw [_cSs (_sUn _),_cUn,Fintype.card_fin,kt]
  have kv:∀ y:Fin 13,y∉B11->opS hS a y∉B11/\opS hS f y∉B11:=by
   intro y c;have kh:y∉A3:=fun h=>c (_mL _ h)
   have k3:a≠y:=fun h=>kh (by simp [A3,h])
   have k4:f≠y:=fun h=>kh (by simp [A3,h])
   constructor
   .
    intro hm;rcases _mUn.mp hm with hmA | hm8
    . exact m y kh hmA
    .
     simp only [_mI,_mS] at hm8
     rcases hm8 with h | h | h | h | h | h | h | h
     . exact c (_mR _ (by have:=zj hS k3;rw [h,← p] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k3 kw (h.trans p);simp [this]))
     . exact c (_mR _ (by have:=zj hS k3;rw [h,← r] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k3 ko (h.trans r);simp [this]))
     . exact c (_mR _ (by have:=zj hS k3;rw [h,← w] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k3 ki (h.trans w);simp [this]))
     . exact c (_mR _ (by have:=zj hS k3;rw [h,← q] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k3 kf (h.trans q);simp [this]))
   .
    intro hm;rcases _mUn.mp hm with hmA | hm8
    . exact k0 y kh hmA
    .
     simp only [_mI,_mS] at hm8
     rcases hm8 with h | h | h | h | h | h | h | h
     . exact c (_mR _ (by have:=zj hS k4;rw [h,← b] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k4 ka ((h.trans kn).trans e);simp [this]))
     . exact c (_mR _ (by have:=qm hS k4 va (h.trans b);simp [this]))
     . exact c (_mR _ (by have:=zj hS k4;rw [h,← j] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k4 ku (h.trans j);simp [this]))
     . exact c (_mR _ (by have:=zj hS k4;rw [h,← i] at this;simp [← this]))
     . exact c (_mR _ (by have:=qm hS k4 kk (h.trans i);simp [this]))
     . exact c (_mR _ (by have:=zj hS k4;rw [h,← e,← kn] at this;simp [← this]))
  obtain ⟨u,ww⟩:=_cPs.mp (by omega:0 < (Finset.univ \ B11).card)
  have y5:u∉B11:=(_mSd.mp ww).2;have y8:u∉A3:=fun h=>y5 (_mL _ h)
  have hau:a≠u:=fun h=>y8 (by simp [A3,h])
  have hfu:f≠u:=fun h=>y8 (by simp [A3,h])
  have vn:opS hS a u∈(Finset.univ \ B11).erase u :=
   _mE.mpr ⟨(qac hS hau).2,_mSd.mpr ⟨_mU _,(kv u y5).1⟩⟩
  have yv:opS hS f u∈(Finset.univ \ B11).erase u :=
   _mE.mpr ⟨(qac hS hfu).2,_mSd.mpr ⟨_mU _,(kv u y5).2⟩⟩
  obtain ⟨v,vj⟩:=_c1.mp (by rw [_cEr ww,y2]:((Finset.univ \ B11).erase u).card=1)
  have wg:opS hS a u=opS hS f u :=
   (_mS.mp (vj▸vn)).trans (_mS.mp (vj▸yv)).symm
  exact k5 u y8 wg
 have y6:k6≠k8:=v0.symm
 have h312:x3≠k8:=fun h=>wr (by rw [p,h,g,zj hS k7])
 have h412:x4≠k8:=fun h=>wx (qm hS kw k7 (p.symm.trans (h.trans g)))
 have yz:x5≠k8:=fun h=>ws (by rw [r,h,g,zj hS k7])
 have h612:x6≠k8:=fun h=>wp (qm hS ko k7 (r.symm.trans (h.trans g)))
 have yq:x7≠k8:=fun h=>wn (by rw [w,h,g,zj hS k7])
 have h812:x8≠k8:=fun h=>wv (qm hS ki k7 (w.symm.trans (h.trans g)))
 have h912:x9≠k8:=fun h=>vf (by rw [q,h,g,zj hS k7])
 have yc:k1≠k8:=fun h=>wo (qm hS kf k7 (q.symm.trans (h.trans g)))
 have k:∀ x:Fin 13,x∉A3->x≠a/\x≠f/\x≠p2:=fun x hx =>
  ⟨fun h=>hx (by simp [A3,h]),fun h=>hx (by simp [A3,h]),fun h=>hx (by simp [A3,h])⟩
 have n3:=k x3 v3;have n4:=k x4 hx4;have n5:=k x5 ye;have n6:=k x6 y1;have n7:=k x7 wy;have n8:=k x8 y0;have n9:=k x9 yi;have y7:=k k1 vs;have yk:=k k6 vw;have y9:=k k8 yx;let l:List (Fin 13):=[a,f,p2,x3,x4,x5,x6,x7,x8,x9,k1,k6,k8]
 have hnd:l.Nodup:=by
  simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,List.nodup_nil,and_true]
  exact ⟨⟨kz,ks.symm,n3.1.symm,n4.1.symm,n5.1.symm,n6.1.symm,n7.1.symm,n8.1.symm,
      n9.1.symm,y7.1.symm,yk.1.symm,y9.1.symm⟩,
     ⟨kj.symm,n3.2.1.symm,n4.2.1.symm,n5.2.1.symm,n6.2.1.symm,n7.2.1.symm,n8.2.1.symm,
      n9.2.1.symm,y7.2.1.symm,yk.2.1.symm,y9.2.1.symm⟩,
     ⟨n3.2.2.symm,n4.2.2.symm,n5.2.2.symm,n6.2.2.symm,n7.2.2.symm,n8.2.2.symm,
      n9.2.2.symm,y7.2.2.symm,yk.2.2.symm,y9.2.2.symm⟩,
     ⟨v5,wl,wm,wk,wi,ym,ve,wx,h312⟩,
     ⟨w8,wz,wa,yo,yg,wq,wr,h412⟩,
     ⟨wf,wb,we,yb,w5,wp,yz⟩,
     ⟨wj,w9,yj,w7,ws,h612⟩,
     ⟨wd,yh,vp,wv,yq⟩,
     ⟨ya,vb,wn,h812⟩,
     ⟨vq,wo,h912⟩,
     ⟨vf,yc⟩,
     y6⟩
 obtain ⟨σ,hσ⟩:=qcz l rfl hnd;have hσ0:σ a=0:=hσ 0;have hσ1:σ f=1:=hσ 1;have hσ2:σ p2=2:=hσ 2;have hσ3:σ x3=3:=hσ 3;have hσ4:σ x4=4:=hσ 4;have hσ5:σ x5=5:=hσ 5;have hσ6:σ x6=6:=hσ 6;have hσ7:σ x7=7:=hσ 7;have hσ8:σ x8=8:=hσ 8
 have hσ9:σ x9=9:=hσ 9;have hσ10:σ k1=10:=hσ 10;have hσ11:σ k6=11:=hσ 11;have hσ12:σ k8=12:=hσ 12;have hS':=qaj hS σ;set S':=z7 σ S
 have vt:({0,1,2}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ1,hσ2] using qf (σ:=σ) o
 have h034:({0,3,4}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ3,hσ4] using qf (σ:=σ) km
 have yw:({0,5,6}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ5,hσ6] using qf (σ:=σ) kp
 have yp:({0,7,8}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ7,hσ8] using qf (σ:=σ) w3
 have y3:({0,9,10}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ9,hσ10] using qf (σ:=σ) v7
 have wc:({0,11,12}:Finset (Fin 13))∈S':=by simpa [S',hσ0,hσ11,hσ12] using qf (σ:=σ) v8
 have vg:({1,3,5}:Finset (Fin 13))∈S':=by simpa [S',hσ1,hσ3,hσ5] using qf (σ:=σ) kl
 have w2:({1,6,7}:Finset (Fin 13))∈S':=by simpa [S',hσ1,hσ6,hσ7] using qf (σ:=σ) kq
 have vu:({1,8,9}:Finset (Fin 13))∈S':=by simpa [S',hσ1,hσ8,hσ9] using qf (σ:=σ) vx
 have ke:({1,10,11}:Finset (Fin 13))∈S':=by simpa [S',hσ1,hσ10,hσ11] using qf (σ:=σ) v6
 have y4:({1,12,4}:Finset (Fin 13))∈S':=by
  obtain ⟨z,_,k2,ys,hne2⟩:=jb hS' (by decide:(1:Fin 13)≠12)
  have hz:z=4:=by
   fin_cases z
   . have n:=qk hS' (by decide:(1:Fin 13)≠0) k2 vt (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,0}:Finset (Fin 13)) by simp);simp at n
   . exact absurd rfl ys
   . have n:=qk hS' (by decide:(1:Fin 13)≠2) k2 vt (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,2}:Finset (Fin 13)) by simp);simp at n
   . have n:=qk hS' (by decide:(1:Fin 13)≠3) k2 vg (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,3}:Finset (Fin 13)) by simp);simp at n
   . rfl
   . have n:=qk hS' (by decide:(1:Fin 13)≠5) k2 vg (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,5}:Finset (Fin 13)) by simp);simp at n
   . have n:=qk hS' (by decide:(1:Fin 13)≠6) k2 w2 (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,6}:Finset (Fin 13)) by simp);simp at n
   . have n:=qk hS' (by decide:(1:Fin 13)≠7) k2 w2 (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,7}:Finset (Fin 13)) by simp);simp at n
   . have n:=qk hS' (by decide:(1:Fin 13)≠8) k2 vu (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,8}:Finset (Fin 13)) by simp);simp at n
   . have n:=qk hS' (by decide:(1:Fin 13)≠9) k2 vu (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,9}:Finset (Fin 13)) by simp);simp at n
   . have n:=qk hS' (by decide:(1:Fin 13)≠10) k2 ke (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,10}:Finset (Fin 13)) by simp);simp at n
   . have n:=qk hS' (by decide:(1:Fin 13)≠11) k2 ke (by simp) (by simp) (by simp) (by simp) (show (12:Fin 13)∈({1,12,11}:Finset (Fin 13)) by simp);simp at n
   . exact absurd rfl hne2
  exact hz▸k2
 refine ⟨σ,qaz qew fun t ht=>?_,fun h=>hnoP (qdd.mp h)⟩
 simp only [qew,qfj,qe5,List.cons_append,List.nil_append,
  List.mem_cons,List.not_mem_nil,or_false] at ht
 rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 . exact ⟨by decide,by decide,by decide,vg⟩
 . exact ⟨by decide,by decide,by decide,w2⟩
 . exact ⟨by decide,by decide,by decide,vu⟩
 . exact ⟨by decide,by decide,by decide,ke⟩
 . exact ⟨by decide,by decide,by decide,y4⟩
 . exact ⟨by decide,by decide,by decide,vt⟩
 . exact ⟨by decide,by decide,by decide,h034⟩
 . exact ⟨by decide,by decide,by decide,yw⟩
 . exact ⟨by decide,by decide,by decide,yp⟩
 . exact ⟨by decide,by decide,by decide,y3⟩
 . exact ⟨by decide,by decide,by decide,wc⟩
theorem qdu (S:Finset (Finset (Fin 13))) (hS:_STS S) :
  (∃ σ:Equiv.Perm (Fin 13),S=z7 σ zn) \/
  (∃ σ:Equiv.Perm (Fin 13),S=z7 σ zv):=by
 by_cases hP:qc7 S
 .
  obtain ⟨σ,r | t⟩:=qcm hS hP
  .
   have p:=qbv false qfc (qaj hS σ) (by simp) r
    (qb6 _ 0 0) qen
   rcases p with ⟨τ,hτ⟩ | ⟨τ,hτ⟩
   . exact Or.inl ⟨τ.trans σ.symm,by rw [← xz,← hτ];exact xb rfl⟩
   . exact Or.inr ⟨τ.trans σ.symm,by rw [← xz,← hτ];exact xb rfl⟩
  .
   have p:=qbv false qfe (qaj hS σ) (by simp) t
    (qb6 _ 0 0) qey
   rcases p with ⟨τ,hτ⟩ | ⟨τ,hτ⟩
   . exact Or.inl ⟨τ.trans σ.symm,by rw [← xz,← hτ];exact xb rfl⟩
   . exact Or.inr ⟨τ.trans σ.symm,by rw [← xz,← hτ];exact xb rfl⟩
 .
  obtain ⟨σ,hA,hnoP'⟩:=qbq hS hP
  have p:=qbv true qfl (qaj hS σ) (fun _=>hnoP') hA
   (qb6 _ 0 0) qf5
  rcases p with ⟨τ,hτ⟩ | ⟨τ,hτ⟩
  . exact Or.inl ⟨τ.trans σ.symm,by rw [← xz,← hτ];exact xb rfl⟩
  . exact Or.inr ⟨τ.trans σ.symm,by rw [← xz,← hτ];exact xb rfl⟩
theorem qdr (p:IsUniversal zn) (q:IsUniversal zv) :
  OMA.R_opg_universal_steiner_triple_systems_R1.H3:=by
 intro S hS
 rcases qdu S hS with ⟨σ,rfl⟩ | ⟨σ,rfl⟩
 . exact qd0 p σ
 . exact qd0 q σ
def qc3 (k:Fin 6):Fin 13->Fin 13 :=
 match k.1 with
 | 0=>![0,1,2,3,4,5,6,7,8,9,10,11,12]
 | 1=>![1,4,7,10,0,3,6,9,12,2,5,8,11]
 | 2=>![4,0,9,5,1,10,6,2,11,7,3,12,8]
 | 3=>![8,11,9,5,12,3,6,7,0,2,10,1,4]
 | 4=>![11,12,7,10,8,5,6,2,4,9,3,0,1]
 | _=>![12,8,2,3,11,10,6,9,1,7,5,4,0]
def qfk (k:Fin 6):Fin 13->Fin 13 :=
 match k.1 with
 | 0=>qc3 0
 | 1=>qc3 2
 | 2=>qc3 1
 | 3=>qc3 3
 | 4=>qc3 4
 | _=>qc3 5
def qe6 (k:Fin 6):Equiv.Perm (Fin 13) where
 toFun:=qc3 k
 invFun:=qfk k
 left_inv:=by revert k;decide
 right_inv:=by revert k;decide
theorem xj (k:Fin 6):z7 (qe6 k) zv=zv:=by
 revert k;decide
def qb3:Fin 4->Fin 13
 | 0=>0
 | 1=>2
 | 2=>3
 | 3=>6
def js (c:Fin 13):Fin 4 × Fin 6 :=
 match c.1 with
 | 0=>(0,0) | 1=>(0,1) | 4=>(0,2) | 8=>(0,3) | 11=>(0,4) | 12=>(0,5)
 | 2=>(1,0) | 7=>(1,1) | 9=>(1,2)
 | 3=>(2,0) | 10=>(2,1) | 5=>(2,2)
 | _=>(3,0)
theorem xt (c:Fin 13) :
  qe6 (js c).2 (qb3 (js c).1)=c:=by
 revert c;decide
structure qe2 (S:Finset (Finset (Fin 13))) (c_root:Fin 13) where
 a1:Fin 13
 b1:Fin 13
 b2:Fin 13
 a2:Fin 13
 g1:Fin 13
 g2:Fin 13
 d :Fin 13
 h1:({c_root,a1,a2}:Finset (Fin 13))∈S
 h2:({c_root,b1,b2}:Finset (Fin 13))∈S
 h3:({g1,a1,b1}:Finset (Fin 13))∈S
 h4:({g2,a2,b2}:Finset (Fin 13))∈S
 h5:({d,a2,b1}:Finset (Fin 13))∈S
 h6:({d,a1,b2}:Finset (Fin 13))∈S
structure qe0 (S:Finset (Finset (Fin 13))) (bs:Bool) (c_root:Fin 13) where
 xi:Fin 13
 a1:Fin 13
 b1:Fin 13
 b2:Fin 13
 a2:Fin 13
 g1:Fin 13
 g2:Fin 13
 d :Fin 13
 x1:Fin 13
 x2:Fin 13
 m1:Fin 13
 m0:Fin 13
 hc1:({xi,a1,a2}:Finset (Fin 13))∈S
 hc2:({xi,b1,b2}:Finset (Fin 13))∈S
 hc3:({g1,a1,b1}:Finset (Fin 13))∈S
 hc4:({g2,a2,b2}:Finset (Fin 13))∈S
 hc5:({d,a2,b1}:Finset (Fin 13))∈S
 hc6:({d,a1,b2}:Finset (Fin 13))∈S
 hz :({g2,x1,b1}:Finset (Fin 13))∈S
 hm1:({m1,x2,a1}:Finset (Fin 13))∈S
 hm0:({m0,x1,a2}:Finset (Fin 13))∈S
 hpc:({xi,x1,x2}:Finset (Fin 13))∈S
 hvs:({if bs then m1 else m0,xi,c_root}:Finset (Fin 13))∈S
structure qcr (S:Finset (Finset (Fin 13))) (c_root:Fin 13) where
 p0:Fin 13
 p1:Fin 13
 p2:Fin 13
 p4:Fin 13
 p7:Fin 13
 p5:Fin 13
 p3:Fin 13
 h1:({p0,p1,p4}:Finset (Fin 13))∈S
 h2:({p0,p2,p7}:Finset (Fin 13))∈S
 h3:({p1,p2,p5}:Finset (Fin 13))∈S
 h4:({p4,p7,p3}:Finset (Fin 13))∈S
 h5:({p5,p3,c_root}:Finset (Fin 13))∈S
structure qcq (S:Finset (Finset (Fin 13))) (c_root:Fin 13) where
 p0 :Fin 13
 p1 :Fin 13
 p2 :Fin 13
 p4 :Fin 13
 p7 :Fin 13
 p5 :Fin 13
 p3 :Fin 13
 p8 :Fin 13
 p6 :Fin 13
 p10:Fin 13
 h1 :({p0,p1,p4}:Finset (Fin 13))∈S
 h2 :({p0,p2,p7}:Finset (Fin 13))∈S
 h3 :({p1,p2,p5}:Finset (Fin 13))∈S
 h4 :({p4,p7,p3}:Finset (Fin 13))∈S
 h5 :({p4,p8,p5}:Finset (Fin 13))∈S
 h6 :({p0,p8,p6}:Finset (Fin 13))∈S
 h7 :({p6,p7,p10}:Finset (Fin 13))∈S
 h8 :({p0,p10,c_root}:Finset (Fin 13))∈S
structure qcp (S:Finset (Finset (Fin 13))) (c_root:Fin 13) where
 p0 :Fin 13
 p1 :Fin 13
 p2 :Fin 13
 p3 :Fin 13
 p4 :Fin 13
 p5 :Fin 13
 p6 :Fin 13
 p7 :Fin 13
 p8 :Fin 13
 p10:Fin 13
 p11:Fin 13
 p12:Fin 13
 h1 :({p0,p6,p8}:Finset (Fin 13))∈S
 h2 :({p0,p1,p4}:Finset (Fin 13))∈S
 h3 :({p0,p2,p7}:Finset (Fin 13))∈S
 h4 :({p0,p12,p3}:Finset (Fin 13))∈S
 h5 :({p0,p11,p5}:Finset (Fin 13))∈S
 h6 :({p10,p6,p7}:Finset (Fin 13))∈S
 h7 :({p10,p4,p12}:Finset (Fin 13))∈S
 h8 :({p12,p6,p1}:Finset (Fin 13))∈S
 h9 :({p11,p2,p12}:Finset (Fin 13))∈S
 h10:({p12,p11,c_root}:Finset (Fin 13))∈S
structure qc6 (S:Finset (Finset (Fin 13))) (kOdd:Bool) (c_root:Fin 13) where
 p0 :Fin 13
 p1 :Fin 13
 p2 :Fin 13
 p3 :Fin 13
 p4 :Fin 13
 p5 :Fin 13
 p6 :Fin 13
 p7 :Fin 13
 p8 :Fin 13
 p10:Fin 13
 p11:Fin 13
 p12:Fin 13
 cL :Fin 13
 cR :Fin 13
 h1 :({p0,p6,p8}:Finset (Fin 13))∈S
 h2 :({p0,p1,p4}:Finset (Fin 13))∈S
 h3 :({p0,p2,p7}:Finset (Fin 13))∈S
 h4 :({p0,p12,p3}:Finset (Fin 13))∈S
 h5 :({p0,p11,p5}:Finset (Fin 13))∈S
 h6 :({p10,p6,p7}:Finset (Fin 13))∈S
 h7 :({p10,p4,p12}:Finset (Fin 13))∈S
 h8 :({p12,p6,p1}:Finset (Fin 13))∈S
 h9 :({p11,p2,p12}:Finset (Fin 13))∈S
 hL :({p1,if kOdd then p12 else p3,cL}:Finset (Fin 13))∈S
 hR :({p1,if kOdd then p11 else p5,cR}:Finset (Fin 13))∈S
 hvs:({cL,cR,c_root}:Finset (Fin 13))∈S
structure zc (S:Finset (Finset (Fin 13))) where
 c14  :∀ c:Fin 13,qe2 S c
 l12  :∀ (bs:Bool) (c:Fin 13),qe0 S bs c
 l13c1:∀ c:Fin 13,qcr S c
 l13c2:∀ c:Fin 13,qcq S c
 l14c1:∀ c:Fin 13,qcp S c
 l14c2:∀ (kOdd:Bool) (c:Fin 13),qc6 S kOdd c
def qe2.map {S:Finset (Finset (Fin 13))} {c:Fin 13} (σ:Equiv.Perm (Fin 13))
  (x:qe2 S c):qe2 (z7 σ S) (σ c) :=
 ⟨σ x.a1,σ x.b1,σ x.b2,σ x.a2,σ x.g1,σ x.g2,σ x.d,
 qf x.h1,qf x.h2,qf x.h3,
 qf x.h4,qf x.h5,qf x.h6⟩
def qe0.map {S:Finset (Finset (Fin 13))} {bs:Bool} {c:Fin 13} (σ:Equiv.Perm (Fin 13))
  (x:qe0 S bs c):qe0 (z7 σ S) bs (σ c) :=
 ⟨σ x.xi,σ x.a1,σ x.b1,σ x.b2,σ x.a2,σ x.g1,σ x.g2,σ x.d,σ x.x1,σ x.x2,σ x.m1,σ x.m0,
 qf x.hc1,qf x.hc2,qf x.hc3,
 qf x.hc4,qf x.hc5,qf x.hc6,
 qf x.hz,qf x.hm1,qf x.hm0,
 qf x.hpc,by cases bs <;> exact qf x.hvs⟩
def qcr.map {S:Finset (Finset (Fin 13))} {c:Fin 13} (σ:Equiv.Perm (Fin 13))
  (x:qcr S c):qcr (z7 σ S) (σ c) :=
 ⟨σ x.p0,σ x.p1,σ x.p2,σ x.p4,σ x.p7,σ x.p5,σ x.p3,
 qf x.h1,qf x.h2,qf x.h3,
 qf x.h4,qf x.h5⟩
def qcq.map {S:Finset (Finset (Fin 13))} {c:Fin 13} (σ:Equiv.Perm (Fin 13))
  (x:qcq S c):qcq (z7 σ S) (σ c) :=
 ⟨σ x.p0,σ x.p1,σ x.p2,σ x.p4,σ x.p7,σ x.p5,σ x.p3,σ x.p8,σ x.p6,σ x.p10,
 qf x.h1,qf x.h2,qf x.h3,
 qf x.h4,qf x.h5,qf x.h6,
 qf x.h7,qf x.h8⟩
def qcp.map {S:Finset (Finset (Fin 13))} {c:Fin 13} (σ:Equiv.Perm (Fin 13))
  (x:qcp S c):qcp (z7 σ S) (σ c) :=
 ⟨σ x.p0,σ x.p1,σ x.p2,σ x.p3,σ x.p4,σ x.p5,σ x.p6,σ x.p7,σ x.p8,σ x.p10,σ x.p11,σ x.p12,
 qf x.h1,qf x.h2,qf x.h3,
 qf x.h4,qf x.h5,qf x.h6,
 qf x.h7,qf x.h8,qf x.h9,qf x.h10⟩
def qc6.map {S:Finset (Finset (Fin 13))} {kOdd:Bool} {c:Fin 13} (σ:Equiv.Perm (Fin 13))
  (x:qc6 S kOdd c):qc6 (z7 σ S) kOdd (σ c) :=
 ⟨σ x.p0,σ x.p1,σ x.p2,σ x.p3,σ x.p4,σ x.p5,σ x.p6,σ x.p7,σ x.p8,σ x.p10,σ x.p11,σ x.p12,
 σ x.cL,σ x.cR,
 qf x.h1,qf x.h2,qf x.h3,
 qf x.h4,qf x.h5,qf x.h6,
 qf x.h7,qf x.h8,qf x.h9,
 by cases kOdd <;> exact qf x.hL,
 by cases kOdd <;> exact qf x.hR,
 qf x.hvs⟩
private lemma cO {a b c:Fin 13} (h1:a≠b:=by decide) (h2:jh a b=c:=by decide) :
  ({a,b,c}:Finset (Fin 13))∈zn:=h2▸qcw a b h1
private lemma nO {a b c:Fin 13} (h1:a≠b:=by decide) (h2:jt a b=c:=by decide) :
  ({a,b,c}:Finset (Fin 13))∈zv:=h2▸qd6 a b h1
private def qam (t:Fin 13):Equiv.Perm (Fin 13):=Equiv.addRight t
private lemma jc (t:Fin 13):z7 (qam t) zn=zn:=by
 revert t;decide
private def qfi:qe2 zn 0 :=
 ⟨3,6,8,12,2,9,1,cO,cO,cO,cO,cO,cO⟩
private def qfg:∀ bs:Bool,qe0 zn bs 0
 | true =>⟨6,12,8,0,1,9,4,3,5,9,8,2,
   cO,cO,cO,cO,cO,cO,
   cO,cO,cO,cO,cO⟩
 | false=>⟨1,3,6,12,8,2,9,0,5,2,6,4,
   cO,cO,cO,cO,cO,cO,
   cO,cO,cO,cO,cO⟩
private def qf9:qcr zn 0 :=
 ⟨1,6,10,12,11,7,2,cO,cO,cO,cO,cO⟩
private def qf8:qcq zn 0 :=
 ⟨1,9,2,7,5,4,12,3,8,4,
 cO,cO,cO,cO,cO,cO,cO,cO⟩
private def qf7:qcp zn 0 :=
 ⟨1,6,0,7,12,11,5,4,2,8,10,9,
 cO,cO,cO,cO,cO,
 cO,cO,cO,cO,cO⟩
private def qf6:∀ kOdd:Bool,qc6 zn kOdd 0
 | true =>⟨0,3,11,8,12,1,2,5,7,1,4,6,2,7,
   cO,cO,cO,cO,cO,cO,
   cO,cO,cO,cO,cO,cO⟩
 | false=>⟨0,7,5,1,2,6,3,11,12,9,8,4,9,10,
   cO,cO,cO,cO,cO,cO,
   cO,cO,cO,cO,cO,cO⟩
def qd5:zc zn where
 c14 c:=by
  have h:=qfi.map (qam c);rw [jc] at h;simpa [qam] using h
 l12 bs c:=by
  have h:=(qfg bs).map (qam c);rw [jc] at h;simpa [qam] using h
 l13c1 c:=by
  have h:=qf9.map (qam c);rw [jc] at h;simpa [qam] using h
 l13c2 c:=by
  have h:=qf8.map (qam c);rw [jc] at h;simpa [qam] using h
 l14c1 c:=by
  have h:=qf7.map (qam c);rw [jc] at h;simpa [qam] using h
 l14c2 kOdd c:=by
  have h:=(qf6 kOdd).map (qam c);rw [jc] at h;simpa [qam] using h
private def qfb:∀ r:Fin 4,qe2 zv (qb3 r)
 | 0=>⟨3,6,8,12,2,9,1,nO,nO,nO,nO,nO,nO⟩
 | 1=>⟨7,12,11,9,5,3,8,nO,nO,nO,nO,nO,nO⟩
 | 2=>⟨0,1,8,12,7,9,6,nO,nO,nO,nO,nO,nO⟩
 | 3=>⟨0,1,12,8,7,9,3,nO,nO,nO,nO,nO,nO⟩
private def qfa:∀ (bs:Bool) (r:Fin 4),qe0 zv bs (qb3 r)
 | true,0=>⟨1,6,3,8,12,2,9,0,11,10,7,2,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | true,1=>⟨0,8,12,3,6,9,2,1,11,5,4,4,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | true,2=>⟨4,11,12,10,6,2,7,1,5,8,7,9,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | true,3=>⟨0,12,8,6,3,9,2,1,10,9,8,5,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | false,0=>⟨1,12,8,3,6,9,2,0,10,11,2,7,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | false,1=>⟨0,8,12,3,6,9,2,1,11,5,4,4,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | false,2=>⟨4,6,10,12,11,7,2,1,8,5,9,7,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | false,3=>⟨3,1,0,12,8,7,9,6,10,5,2,2,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
private def qf3:∀ r:Fin 4,qcr zv (qb3 r)
 | 0=>⟨1,2,11,5,10,12,3,nO,nO,nO,nO,nO⟩
 | 1=>⟨0,5,12,11,3,7,9,nO,nO,nO,nO,nO⟩
 | 2=>⟨0,9,4,10,2,1,8,nO,nO,nO,nO,nO⟩
 | 3=>⟨0,9,3,10,12,11,4,nO,nO,nO,nO,nO⟩
private def qf2:∀ r:Fin 4,qcq zv (qb3 r)
 | 0=>⟨1,7,12,0,6,5,8,11,10,7,
   nO,nO,nO,nO,nO,nO,nO,nO⟩
 | 1=>⟨0,5,1,11,7,2,8,12,3,4,
   nO,nO,nO,nO,nO,nO,nO,nO⟩
 | 2=>⟨0,9,7,10,1,2,11,8,6,12,
   nO,nO,nO,nO,nO,nO,nO,nO⟩
 | 3=>⟨0,5,9,11,10,6,1,4,2,8,
   nO,nO,nO,nO,nO,nO,nO,nO⟩
private def qf1:∀ r:Fin 4,qcp zv (qb3 r)
 | 0=>⟨1,2,0,8,5,6,6,7,12,10,12,3,
   nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | 1=>⟨0,1,2,9,7,6,11,4,5,6,8,10,
   nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | 2=>⟨0,9,3,8,10,4,5,12,11,7,2,6,
   nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
 | 3=>⟨0,11,6,9,5,1,1,8,7,3,7,10,
   nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO⟩
private def qf0:∀ (kOdd:Bool) (r:Fin 4),qc6 zv kOdd (qb3 r)
 | true,0=>⟨0,5,6,9,11,1,3,8,12,1,7,10,3,12,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO,nO⟩
 | true,1=>⟨0,7,4,5,1,8,8,2,6,10,6,11,8,10,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO,nO⟩
 | true,2=>⟨0,11,6,9,5,1,1,8,7,3,7,10,1,8,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO,nO⟩
 | true,3=>⟨0,11,8,4,5,9,12,6,3,1,10,2,12,1,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO,nO⟩
 | false,0=>⟨0,5,8,4,11,9,1,6,7,12,10,2,8,6,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO,nO⟩
 | false,1=>⟨0,11,8,4,5,9,12,6,3,1,10,2,6,3,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO,nO⟩
 | false,2=>⟨0,5,6,9,11,1,3,8,12,1,7,10,6,2,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO,nO⟩
 | false,3=>⟨0,11,10,1,5,8,8,9,6,12,6,7,10,7,
   nO,nO,nO,nO,nO,nO,
   nO,nO,nO,nO,nO,nO⟩
def qda:zc zv where
 c14 c:=by
  have h:=(qfb (js c).1).map (qe6 (js c).2);rw [xj,xt] at h;exact h
 l12 bs c:=by
  have h:=(qfa bs (js c).1).map (qe6 (js c).2);rw [xj,xt] at h;exact h
 l13c1 c:=by
  have h:=(qf3 (js c).1).map (qe6 (js c).2);rw [xj,xt] at h;exact h
 l13c2 c:=by
  have h:=(qf2 (js c).1).map (qe6 (js c).2);rw [xj,xt] at h;exact h
 l14c1 c:=by
  have h:=(qf1 (js c).1).map (qe6 (js c).2);rw [xj,xt] at h;exact h
 l14c2 kOdd c:=by
  have h:=(qf0 kOdd (js c).1).map (qe6 (js c).2);rw [xj,xt] at h;exact h
end OMA.H3_Class
open Finset Fintype SimpleGraph Function
namespace NashWilliamsTutte
variable {V:Type*}
theorem jg {W:Type*} {A:SimpleGraph V} {B:SimpleGraph W} (g:V->W)
  (h:∀ a b,A.Adj a b->B.Reachable (g a) (g b)) {a b:V} (q:A.Reachable a b) :
  B.Reachable (g a) (g b):=by
 obtain ⟨p⟩:=q
 induction p with
 | nil=>rfl
 | cons hadj _ ih=>exact (h _ _ hadj).trans ih
theorem qdv {A:SimpleGraph V} (P:V->Prop) (h:∀ a b,A.Adj a b->P a->P b)
  {a b:V} (q:A.Reachable a b) (ha:P a):P b:=by
 obtain ⟨p⟩:=q
 induction p with
 | nil=>exact ha
 | cons hadj _ ih=>exact ih (h _ _ hadj ha)
theorem qak {A B:SimpleGraph V} :
  Disjoint A B↔∀ a b,A.Adj a b->¬ B.Adj a b:=by
 rw [← disjoint_edgeSet,Set.disjoint_left];constructor
 .
  intro h a b ha hb;exact h (show s(a,b)∈A.edgeSet from ha) hb
 .
  intro h e
  induction e using Sym2.ind with
  | _ a b=>exact fun ha hb=>h a b ha hb
theorem qb9 {ι α:Type*} [Fintype ι] [Finite α] (A:ι->Set α)
  (B:Set α) (p:∀ i,A i ⊆ B) (hd:Pairwise (Disjoint on A)) :
  ∑ i,(A i).ncard ≤ B.ncard:=by
 have h:=Set.ncard_iUnion_of_finite (s:=A) (fun i=>Set.toFinite _) hd;rw [finsum_eq_sum_of_fintype] at h;rw [← h];exact Set.ncard_le_ncard (Set.iUnion_subset p)
theorem IsAcyclic.ncard_edgeSet_add_one_le [Finite V] [Nonempty V] {F:SimpleGraph V}
  (hF:F.IsAcyclic) :
  F.edgeSet.ncard + 1 ≤ Nat.card V/\(Nat.card V ≤ F.edgeSet.ncard + 1->F.IsTree):=by
 obtain ⟨T,u,hT⟩:=exists_maximal_isAcyclic_of_le_isAcyclic (le_top:F ≤ ⊤) hF
 have hT':T.IsTree:=by
  rw [← maximal_isAcyclic_iff_isTree];exact ⟨hT.1.2,fun H hH r=>hT.2 ⟨le_top,hH⟩ r⟩
 have q:=(isTree_iff_connected_and_card.1 hT').2;rw [Nat.card_coe_set_eq] at q;have p:F.edgeSet ⊆ T.edgeSet:=edgeSet_mono u;have r:F.edgeSet.ncard ≤ T.edgeSet.ncard:=Set.ncard_le_ncard p
 refine ⟨by omega,fun h=>?_⟩
 have t:F.edgeSet=T.edgeSet:=Set.eq_of_subset_of_ncard_le p (by omega)
 rwa [edgeSet_inj.1 t]
theorem jz [Fintype V] [DecidableEq V] [Nonempty V]
  (K:SimpleGraph V) (f:V->V) (hf:∀ v,K.Reachable v (f v)) :
  Nat.card V ≤ K.edgeSet.ncard + #(univ.image f):=by
 set r0:=f (Classical.arbitrary V);have q:r0∈univ.image f:=_mIm2 _ (_mU _);set St:Set (Sym2 V):=(fun r=>s(r0,r)) '' ↑((univ.image f).erase r0);set L:=K ⊔ fromEdgeSet St
 have p:∀ a,L.Reachable a r0:=by
  intro a
  refine ((hf a).mono le_sup_left).trans ?_
  by_cases ha:f a=r0
  . rw [ha]
  .
   refine Adj.reachable (Or.inr ?_)
   refine ⟨⟨f a,?_,?_⟩,ha⟩
   . simp [ha]
   . exact _yS
 have hL:L.Connected:=by
  have:Nonempty V:=inferInstance
  exact Connected.mk fun a b=>(p a).trans (p b).symm
 have h1:=hL.card_vert_le_card_edgeSet_add_one;rw [Nat.card_coe_set_eq] at h1
 have h2:L.edgeSet.ncard ≤ K.edgeSet.ncard + St.ncard:=by
  refine (Set.ncard_le_ncard (t:=K.edgeSet∪St) ?_).trans (Set.ncard_union_le _ _)
  rw [edgeSet_sup,edgeSet_fromEdgeSet];exact Set.union_subset_union_right _ Set.sdiff_subset
 have h3:St.ncard ≤ #(univ.image f) - 1:=by
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset,_cEr q]
 have h4:1 ≤ #(univ.image f):=_cPs.2 ⟨_,q⟩;omega
theorem qau [Fintype V] [DecidableEq V] {T:SimpleGraph V}
  (hT:T.Connected) (f:V->V) :
  #(univ.image f) ≤ (T.edgeSet∩((⊤:SimpleGraph V).comap f).edgeSet).ncard + 1:=by
 set W:=↥(univ.image f);let g:V->W:=fun a=>⟨f a,_mIm2 _ (_mU a)⟩;let Q:SimpleGraph W:=SimpleGraph.fromRel fun p q=>∃ a b,T.Adj a b/\g a=p/\g b=q
 have hg:∀ p:W,∃ a,g a=p:=by
  rintro ⟨p,hp⟩;obtain ⟨a,-,rfl⟩:=_mG.1 hp;exact ⟨a,rfl⟩
 have hQ:Q.Connected:=by
  have:Nonempty V:=hT.nonempty
  have:Nonempty W:=⟨g (Classical.arbitrary V)⟩
  refine Connected.mk fun p q=>?_
  obtain ⟨a,rfl⟩:=hg p;obtain ⟨b,rfl⟩:=hg q
  refine jg g (fun x y r=>?_) (hT.preconnected a b)
  by_cases hxy':g x=g y
  . rw [hxy']
  . exact Adj.reachable ((fromRel_adj _ _ _).2 ⟨hxy',Or.inl ⟨x,y,r,rfl,rfl⟩⟩)
 have h1:=hQ.card_vert_le_card_edgeSet_add_one;rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_coe] at h1
 have h2:Q.edgeSet ⊆ Sym2.map g '' (T.edgeSet∩((⊤:SimpleGraph V).comap f).edgeSet):=by
  intro e he
  induction e using Sym2.ind with
  | _ p q =>
   have he':Q.Adj p q:=he;obtain ⟨u,h | h⟩:=(fromRel_adj _ _ _).1 he'
   .
    obtain ⟨a,b,t,rfl,rfl⟩:=h
    refine ⟨s(a,b),⟨t,?_⟩,rfl⟩
    exact fun h'=>u (_sE h')
   .
    obtain ⟨a,b,t,rfl,rfl⟩:=h
    refine ⟨s(a,b),⟨t,?_⟩,_yS⟩
    exact fun h'=>u (_sE h'.symm)
 have h3:=(Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _));omega
theorem zb {F:SimpleGraph V} (hF:F.IsAcyclic) {u v x y:V}
  (p:F.Walk u v) (hp:p.IsPath) (he:s(x,y)∈p.edges) :
  ¬ (F.deleteEdges {s(x,y)}).Reachable u v:=by
 classical
 rintro ⟨q⟩;have hq:(q.bypass.mapLe (deleteEdges_le _)).IsPath:=(Walk.isPath_mapLe _).2 q.bypass_isPath
 have:=(hF.subsingleton_path u v).elim ⟨p,hp⟩ ⟨_,hq⟩
 simp only [Subtype.mk.injEq] at this;rw [this,Walk.edges_mapLe_eq_edges] at he
 have:=q.bypass.edges_subset_edgeSet he
 simp [edgeSet_deleteEdges] at this
section Exchange
variable (G:SimpleGraph V) {k:ℕ}
def z3 (F:Fin k->SimpleGraph V):Prop :=
 (∀ i,F i ≤ G/\(F i).IsAcyclic)/\Pairwise fun i j=>Disjoint (F i) (F j)
noncomputable def jw (F:Fin k->SimpleGraph V):ℕ:=∑ i,(F i).edgeSet.ncard
def qao (F:Fin k->SimpleGraph V) (u v:V):Prop:=G.Adj u v/\∀ j,¬ (F j).Adj u v
def zy (F F':Fin k->SimpleGraph V):Prop :=
 ∃ i u v x y,qao G F u v/\(F i).Adj x y /\
  ((F i).deleteEdges {s(x,y)} ⊔ edge u v).IsAcyclic /\
  F'=update F i ((F i).deleteEdges {s(x,y)} ⊔ edge u v)
variable {G}
theorem qdm (F:Fin k->SimpleGraph V) (i:Fin k) (X:SimpleGraph V) :
  jw (update F i X) + (F i).edgeSet.ncard=jw F + X.edgeSet.ncard:=by
 simp only [jw]
 rw [show (fun j=>(update F i X j).edgeSet.ncard) =
   update (fun j=>(F j).edgeSet.ncard) i X.edgeSet.ncard from
  funext fun j=>apply_update (fun _ (H:SimpleGraph V)=>H.edgeSet.ncard) F i X j]
 rw [Finset.sum_update_of_mem (_mU i),Finset.sdiff_singleton_eq_erase]
 have:=Finset.add_sum_erase univ (fun j=>(F j).edgeSet.ncard) (_mU i)
 omega
theorem qao.adj_iff {F:Fin k->SimpleGraph V} {u v:V} (h:qao G F u v) {j:Fin k}
  {a b:V} (p:s(a,b)=s(u,v)):¬ (F j).Adj a b:=by
 rcases _yI.1 p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 . exact h.2 j
 . exact fun h'=>h.2 j h'.symm
theorem qf4 {F:SimpleGraph V} {x y u v a b:V}
  (h:(F.deleteEdges {s(x,y)} ⊔ edge u v).Adj a b) :
  (F.Adj a b/\s(a,b)≠s(x,y))\/s(a,b)=s(u,v):=by
 rcases h with h | h
 .
  rw [deleteEdges_adj] at h;exact Or.inl ⟨h.1,h.2⟩
 .
  rw [edge_adj] at h;right
  rcases h.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  . rfl
  . exact _yS
theorem z3.update {F:Fin k->SimpleGraph V} (hF:z3 G F)
  (i:Fin k) {X:SimpleGraph V}
  (u:X ≤ G) (hX:X.IsAcyclic)
  (t:∀ a b,X.Adj a b->(F i).Adj a b\/∀ j,¬ (F j).Adj a b) :
  z3 G (update F i X):=by
 refine ⟨fun j=>?_,fun j₁ j₂ hj=>?_⟩
 .
  by_cases hj:j=i
  . subst hj;simpa using ⟨u,hX⟩
  . simpa [hj] using hF.1 j
 .
  have p:∀ j,j≠i->Disjoint X (F j):=by
   intro j r;rw [qak];intro a b q
   rcases t a b q with h | h
   . exact (qak.1 (hF.2 (Ne.symm r))) a b h
   . exact h j
  by_cases h₁:j₁=i
  .
   subst h₁;simpa [Ne.symm hj] using p j₂ (Ne.symm hj)
  .
   by_cases h₂:j₂=i
   .
    subst h₂;simpa [h₁] using (p j₁ h₁).symm
   . simpa [h₁,h₂] using hF.2 hj
theorem zy.valid {F F':Fin k->SimpleGraph V} (hF:z3 G F)
  (h:zy G F F') :
  z3 G F':=by
 obtain ⟨i,u,v,x,y,p,t,r,rfl⟩:=h
 refine hF.update i (sup_le ((deleteEdges_le _).trans (hF.1 i).1)
  ((edge_le_iff _).2 (Or.inr p.1))) r fun a b q=>?_
 rcases qf4 q with h | h
 . exact Or.inl h.1
 . exact Or.inr fun j=>p.adj_iff h
theorem zy.total_eq [Finite V] {F F':Fin k->SimpleGraph V} (h:zy G F F') :
  jw F'=jw F:=by
 obtain ⟨i,u,v,x,y,p,r,t,rfl⟩:=h;have h1:=qdm F i ((F i).deleteEdges {s(x,y)} ⊔ edge u v);have q:u≠v:=p.1.ne
 have h2:((F i).deleteEdges {s(x,y)} ⊔ edge u v).edgeSet.ncard=(F i).edgeSet.ncard:=by
  rw [edgeSet_sup,edgeSet_deleteEdges,edgeSet_edge_of_ne q,
   Set.ncard_union_eq (s:=(F i).edgeSet \ {s(x,y)})
    (Set.disjoint_singleton_right.2 fun h=>p.2 i h.1) (Set.toFinite _)
    (Set.toFinite _),Set.ncard_singleton]
  exact Set.ncard_sdiff_singleton_add_one (show s(x,y)∈(F i).edgeSet from r)
   (Set.toFinite _)
 omega
theorem qcu [Finite V] {F:Fin k->SimpleGraph V} (hF:z3 G F)
  (t:∀ F':Fin k->SimpleGraph V,z3 G F'->jw F' ≤ jw F)
  {u v:V}
  (r:qao G F u v) (i:Fin k) :
  (F i).Reachable u v:=by
 by_contra h
 have q:z3 G (update F i (F i ⊔ edge u v)):=by
  refine hF.update i (sup_le (hF.1 i).1 ((edge_le_iff _).2 (Or.inr r.1)))
   ((hF.1 i).2.sup_edge_of_not_reachable h) fun a b p=>?_
  rcases p with p | p
  . exact Or.inl p
  .
   right;intro j;apply r.adj_iff;rw [edge_adj] at p
   rcases p.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . rfl
   . exact _yS
 have h1:=qdm F i (F i ⊔ edge u v)
 have h2:(F i ⊔ edge u v).edgeSet.ncard=(F i).edgeSet.ncard + 1:=by
  rw [edgeSet_sup,edgeSet_edge_of_ne r.1.ne,
   Set.ncard_union_eq
    (Set.disjoint_singleton_right.2 (show s(u,v)∉(F i).edgeSet from r.2 i))
    (Set.toFinite _)
    (Set.toFinite _),Set.ncard_singleton]
 have h3:=t _ q;omega
theorem zy.uncovered {F:Fin k->SimpleGraph V} (hF:z3 G F)
  {i:Fin k} {u v x y:V}
  (q:qao G F u v) (p:(F i).Adj x y) :
  qao G (update F i ((F i).deleteEdges {s(x,y)} ⊔ edge u v)) x y:=by
 refine ⟨(hF.1 i).1 p,fun j=>?_⟩
 by_cases hj:j=i
 .
  subst hj;simp only [update_self];intro h
  rcases qf4 h with h | h
  . exact h.2 rfl
  . exact q.adj_iff h p
 .
  simp only [update_of_ne hj];exact qak.1 (hF.2 (Ne.symm hj)) x y p
end Exchange
section Core
variable {G:SimpleGraph V} {k:ℕ}
def xo (G:SimpleGraph V) (F0:Fin k->SimpleGraph V):SimpleGraph V where
 Adj a b:=∃ F,Relation.ReflTransGen (zy G) F0 F/\qao G F a b
 symm:=⟨fun _ _ ⟨F,h,hu⟩=>⟨F,h,hu.1.symm,fun j h'=>hu.2 j h'.symm⟩⟩
 loopless:=⟨fun _ ⟨_,_,hu⟩=>hu.1.ne rfl⟩
theorem qa9 {F0:Fin k->SimpleGraph V} {a b:V} :
  (xo G F0).Adj a b ↔
   ∃ F,Relation.ReflTransGen (zy G) F0 F/\qao G F a b :=
 Iff.rfl
variable [Finite V] {F0:Fin k->SimpleGraph V} (hF0:z3 G F0)
 (hmax:∀ F:Fin k->SimpleGraph V,z3 G F->jw F ≤ jw F0)
include hF0 hmax
omit hmax in
theorem qe3 {F:Fin k->SimpleGraph V} (hF:Relation.ReflTransGen (zy G) F0 F) :
  z3 G F/\jw F=jw F0:=by
 induction hF with
 | refl=>exact ⟨hF0,rfl⟩
 | tail _ hstep ih=>exact ⟨hstep.valid ih.1,hstep.total_eq.trans ih.2⟩
theorem xg {F:Fin k->SimpleGraph V}
  (hF:Relation.ReflTransGen (zy G) F0 F) {u v:V}
  (a:qao G F u v) (i:Fin k) :
  (F i ⊓ xo G F0).Reachable u v:=by
 classical
 obtain ⟨q,t⟩:=qe3 hF0 hF;have hr:=qcu q (fun F' hF'=>t▸hmax F' hF') a i;obtain ⟨w⟩:=hr;set p:=w.bypass;have hp:p.IsPath:=w.bypass_isPath
 refine ⟨p.transfer _ fun e he=>?_⟩
 induction e using Sym2.ind with
 | _ x y =>
  have r:(F i).Adj x y:=p.edges_subset_edgeSet he
  refine ⟨r,qa9.2
   ⟨update F i ((F i).deleteEdges {s(x,y)} ⊔ edge u v),?_,
    zy.uncovered q a r⟩⟩
  refine hF.tail ⟨i,u,v,x,y,a,r,?_,rfl⟩
  exact ((q.1 i).2.anti (deleteEdges_le _)).sup_edge_of_not_reachable
   (zb (q.1 i).2 p hp he)
theorem qdi {F F':Fin k->SimpleGraph V}
  (hF:Relation.ReflTransGen (zy G) F0 F) (hstep:zy G F F')
  (j:Fin k) (a b:V) :
  (F j ⊓ xo G F0).Reachable a b↔(F' j ⊓ xo G F0).Reachable a b:=by
 classical
 have hF':Relation.ReflTransGen (zy G) F0 F':=hF.tail hstep;have q:=(qe3 hF0 hF).1;obtain ⟨i,u,v,x,y,r,t,w,rfl⟩:=hstep
 by_cases hj:j=i
 swap
 . simp only [update_of_ne hj]
 subst hj;simp only [update_self];constructor
 .
  refine jg id fun c d p=>?_
  by_cases hc:s(c,d)=s(x,y)
  .
   have h:=xg hF0 hmax hF' (zy.uncovered q r t) j;simp only [update_self] at h
   rcases _yI.1 hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . exact h
   . exact h.symm
  .
   exact Adj.reachable
    ⟨Or.inl (deleteEdges_adj.2 ⟨p.1,fun h=>hc (Set.mem_singleton_iff.1 h)⟩),p.2⟩
 .
  refine jg id fun c d p=>?_
  rcases qf4 p.1 with h | h
  . exact Adj.reachable ⟨h.1,p.2⟩
  .
   have h':=xg hF0 hmax hF r j
   rcases _yI.1 h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . exact h'
   . exact h'.symm
theorem qdb {F:Fin k->SimpleGraph V}
  (hF:Relation.ReflTransGen (zy G) F0 F) (j:Fin k) (a b:V) :
  (F j ⊓ xo G F0).Reachable a b↔(F0 j ⊓ xo G F0).Reachable a b:=by
 induction hF with
 | refl=>rfl
 | tail h hstep ih=>exact (qdi hF0 hmax h hstep j a b).symm.trans ih
end Core
theorem qde [Finite V] (G:SimpleGraph V) (k:ℕ) :
  ∃ (F:Fin k->SimpleGraph V) (H:SimpleGraph V),(∀ i,F i ≤ G/\(F i).IsAcyclic) /\
   (Pairwise fun i j=>Disjoint (F i) (F j))/\H ≤ G /\
   (∀ i a b,H.Reachable a b->(F i ⊓ H).Reachable a b) /\
   (∀ a b,G.Adj a b->¬ H.Adj a b->∃ i,(F i).Adj a b):=by
 have:Finite (SimpleGraph V):=Finite.of_injective _ fun _ _ h=>SimpleGraph.ext h
 have r:z3 G (fun _:Fin k=>(⊥:SimpleGraph V)) :=
  ⟨fun _=>⟨bot_le,isAcyclic_bot⟩,fun _ _ _=>disjoint_bot_left⟩
 obtain ⟨F0,p,q⟩:=Set.exists_max_image
  {F:Fin k->SimpleGraph V | z3 G F} jw (Set.toFinite _) ⟨_,r⟩
 refine ⟨F0,xo G F0,p.1,p.2,fun a b h=>?_,fun i a b t=>?_,
  fun a b t hH=>?_⟩
 .
  obtain ⟨_,_,hu⟩:=qa9.1 h;exact hu.1
 .
  refine jg id (fun c d h=>?_) t
  obtain ⟨F,hF,hu⟩:=qa9.1 h;exact (qdb p q hF i c d).1 (xg p q hF hu i)
 .
  by_contra h
  exact hH (qa9.2 ⟨F0,.refl,t,fun j hj=>h ⟨j,hj⟩⟩)
end NashWilliamsTutte
open Finset Fintype SimpleGraph
namespace NashWilliamsTutte
theorem qex {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G:SimpleGraph V)
  (k:ℕ) :
  (∃ T:Fin k->SimpleGraph V,(∀ i,T i ≤ G/\(T i).IsTree) /\
    Pairwise fun i j=>Disjoint (T i) (T j)) ↔
   ∀ f:V->V,
    k * (#(univ.image f) - 1) ≤ (G ⊓ (⊤:SimpleGraph V).comap f).edgeSet.ncard:=by
 constructor
 .
  rintro ⟨T,hT,p⟩ f
  have h1:∀ i,#(univ.image f) - 1 ≤
    ((T i).edgeSet∩((⊤:SimpleGraph V).comap f).edgeSet).ncard:=fun i=>by
   have:=qau (hT i).2.connected f
   omega
  have h2:=qb9
   (fun i=>(T i).edgeSet∩((⊤:SimpleGraph V).comap f).edgeSet)
   (G ⊓ (⊤:SimpleGraph V).comap f).edgeSet
   (fun i=>by rw [edgeSet_inf];exact Set.inter_subset_inter_left _ (edgeSet_mono (hT i).1))
   (fun i j l=>(disjoint_edgeSet.2 (p l)).mono Set.inter_subset_left
    Set.inter_subset_left)
  calc k * (#(univ.image f) - 1)=∑ _i:Fin k,(#(univ.image f) - 1):=by simp
   _ ≤ ∑ i,((T i).edgeSet∩((⊤:SimpleGraph V).comap f).edgeSet).ncard :=
     sum_le_sum fun i _=>h1 i
   _ ≤ _:=h2
 .
  intro hcond;obtain ⟨F,H,hF,p,-,r,w⟩:=qde G k
  refine ⟨F,fun i=>⟨(hF i).1,?_⟩,p⟩
  let f:V->V:=fun v=>Quot.out (H.connectedComponentMk v)
  have g:∀ v,H.Reachable v (f v):=fun v =>
   (ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v))).symm
  have t:∀ a b,H.Adj a b->f a=f b:=fun a b x=>by
   simp only [f,ConnectedComponent.sound x.reachable]
  have hcf:=hcond f;set m:=#(univ.image f);set C:=(G ⊓ (⊤:SimpleGraph V).comap f).edgeSet
  have hC:C ⊆ ⋃ j,(F j).edgeSet∩C:=by
   intro e he
   induction e using Sym2.ind with
   | _ a b =>
    have he':G.Adj a b/\f a≠f b:=by simpa [C] using he
    obtain ⟨j,hj⟩:=w a b he'.1 fun h=>he'.2 (t a b h);exact Set.mem_iUnion.2 ⟨j,hj,he⟩
  have o:C.ncard ≤ ∑ j,((F j).edgeSet∩C).ncard :=
   (Set.ncard_le_ncard hC (Set.toFinite _)).trans (Set.ncard_iUnion_le_of_fintype _)
  have q:∀ j,((F j).edgeSet∩C).ncard + Nat.card V ≤
    (F j).edgeSet.ncard + m:=by
   intro j
   have hLB:=jz (F j ⊓ H) f
    fun v=>r j _ _ (g v)
   have c:Disjoint ((F j).edgeSet∩C) (F j ⊓ H).edgeSet:=by
    rw [Set.disjoint_left];intro e he he'
    induction e using Sym2.ind with
    | _ a b =>
     have h1:G.Adj a b/\f a≠f b:=by simpa [C] using he.2
     exact h1.2 (t a b he'.2)
   have u:(F j).edgeSet∩C∪(F j ⊓ H).edgeSet ⊆ (F j).edgeSet :=
    Set.union_subset Set.inter_subset_left (edgeSet_mono inf_le_left)
   have:=Set.ncard_le_ncard u (Set.toFinite _)
   rw [Set.ncard_union_eq c (Set.toFinite _) (Set.toFinite _)] at this;omega
  by_contra y
  have n:∑ j,((F j).edgeSet∩C).ncard < ∑ _j:Fin k,(m - 1):=by
   refine Finset.sum_lt_sum (fun j _=>?_) ⟨i,_mU i,?_⟩
   .
    have:=(IsAcyclic.ncard_edgeSet_add_one_le (hF j).2).1
    have:=q j
    omega
   .
    have h1:=IsAcyclic.ncard_edgeSet_add_one_le (hF i).2;have h2:¬ Nat.card V ≤ (F i).edgeSet.ncard + 1:=fun h=>y (h1.2 h)
    have:=q i
    omega
  simp only [sum_const,_cUn,Fintype.card_fin,smul_eq_mul] at n;omega
end NashWilliamsTutte
namespace OMA.H3_Exact
open OMA.H3_Class OMA.S_opg_universal_steiner_triple_systems
open Finset Fintype SimpleGraph
structure qe (V E:Type) where
 ends:E->V × V
 loopless:∀ e,(ends e).1≠(ends e).2
namespace qe
variable {V E:Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
def qa (G:qe V E) (v:V):Finset E :=
 Finset.univ.filter fun e=>(G.ends e).1=v\/(G.ends e).2=v
def qc (G:qe V E) (U:Finset V):Finset E :=
 Finset.univ.filter fun e =>
  ((G.ends e).1∈U/\(G.ends e).2∉U)\/((G.ends e).1∉U/\(G.ends e).2∈U)
def qg (G:qe V E) (U:Finset V):Finset E :=
 Finset.univ.filter fun e=>(G.ends e).1∈U/\(G.ends e).2∈U
def qal (G:qe V E) (B C:Finset V):Finset E :=
 Finset.univ.filter fun e =>
  ((G.ends e).1∈B/\(G.ends e).2∈C)\/((G.ends e).1∈C/\(G.ends e).2∈B)
def q4 (G:qe V E):Prop :=
 ∀ v:V,(G.qa v).card=3
def j3 (G:qe V E):Prop :=
 ∀ U:Finset V,(G.qc U).card≠1
def IsPerfectMatching (G:qe V E) (M:Finset E):Prop :=
 ∀ v:V,(M∩G.qa v).card=1
omit [Fintype V] [DecidableEq E] in
lemma qb (G:qe V E) (v:V) (e:E) :
  e∈G.qa v↔(G.ends e).1=v\/(G.ends e).2=v:=by
 simp [qa]
omit [Fintype V] [DecidableEq E] in
lemma qd (G:qe V E) (U:Finset V) (e:E) :
  e∈G.qc U ↔
   ((G.ends e).1∈U/\(G.ends e).2∉U)\/((G.ends e).1∉U/\(G.ends e).2∈U):=by
 simp [qc]
omit [DecidableEq E] in
lemma qp (G:qe V E) (U:Finset V) :
  G.qc Uᶜ=G.qc U:=by
 ext e;simp only [qd,_mC];tauto
omit [Fintype V] [DecidableEq E] in
lemma jf (G:qe V E) (v:V) :
  G.qc {v}=G.qa v:=by
 ext e;have p:=G.loopless e;simp only [qd,qb,_mS];constructor
 .
  rintro (⟨h1,_⟩ | ⟨_,h2⟩)
  . exact Or.inl h1
  . exact Or.inr h2
 .
  rintro (h1 | h2)
  . exact Or.inl ⟨h1,fun h2=>p (h1.trans h2.symm)⟩
  . exact Or.inr ⟨fun h1=>p (h1.trans h2.symm),h2⟩
omit [Fintype V] in
theorem qa1 (G:qe V E) (U:Finset V) :
  ∑ v∈U,(G.qa v).card=2 * (G.qg U).card + (G.qc U).card:=by
 have h1:∀ e:E,
   (U.filter fun v=>e∈G.qa v).card =
    (if e∈G.qg U then 2 else 0) + (if e∈G.qc U then 1 else 0):=by
  intro e;have x:=G.loopless e
  by_cases q:(G.ends e).1∈U <;> by_cases p:(G.ends e).2∈U
  .
   have t:e∈G.qg U:=_mF.mpr ⟨_mU _,q,p⟩
   have r:e∉G.qc U:=by simp [qd,q,p]
   rw [if_pos t,if_neg r,add_zero]
   have w:(U.filter fun v=>e∈G.qa v)={(G.ends e).1,(G.ends e).2}:=by
    ext v;simp only [qb,_mF,_mI,_mS];constructor
    .
     rintro ⟨_,h | h⟩
     . exact Or.inl h.symm
     . exact Or.inr h.symm
    .
     rintro (rfl | rfl)
     . exact ⟨q,Or.inl rfl⟩
     . exact ⟨p,Or.inr rfl⟩
   rw [w,_cP x]
  .
   have t:e∉G.qg U:=by simp [qg,q,p]
   have r:e∈G.qc U:=(qd G U e).mpr (Or.inl ⟨q,p⟩);rw [if_neg t,if_pos r,zero_add]
   have w:(U.filter fun v=>e∈G.qa v)={(G.ends e).1}:=by
    ext v;simp only [qb,_mF,_mS];constructor
    .
     rintro ⟨u,h | h⟩
     . exact h.symm
     . exact False.elim (p (h▸u))
    .
     rintro rfl;exact ⟨q,Or.inl rfl⟩
   rw [w,_cS]
  .
   have t:e∉G.qg U:=by simp [qg,q,p]
   have r:e∈G.qc U:=(qd G U e).mpr (Or.inr ⟨q,p⟩);rw [if_neg t,if_pos r,zero_add]
   have w:(U.filter fun v=>e∈G.qa v)={(G.ends e).2}:=by
    ext v;simp only [qb,_mF,_mS];constructor
    .
     rintro ⟨u,h | h⟩
     . exact False.elim (q (h▸u))
     . exact h.symm
    .
     rintro rfl;exact ⟨p,Or.inr rfl⟩
   rw [w,_cS]
  .
   have t:e∉G.qg U:=by simp [qg,q,p]
   have r:e∉G.qc U:=by simp [qd,q,p]
   rw [if_neg t,if_neg r,add_zero,_c0,Finset.filter_eq_empty_iff];intro v u;simp only [qb,not_or];exact ⟨fun h=>q (h▸u),fun h=>p (h▸u)⟩
 calc ∑ v∈U,(G.qa v).card
  _ = ∑ v∈U,∑ e:E,if e∈G.qa v then 1 else 0:=by
    apply Finset.sum_congr rfl;intro v _;rw [Finset.card_eq_sum_ones,← Finset.sum_filter];simp
  _=∑ e:E,∑ v∈U,if e∈G.qa v then 1 else 0:=Finset.sum_comm
  _=∑ e:E,(U.filter fun v=>e∈G.qa v).card:=by
    apply Finset.sum_congr rfl;intro e _;rw [Finset.card_filter]
  _=∑ e:E,((if e∈G.qg U then 2 else 0) + (if e∈G.qc U then 1 else 0)):=by
    apply Finset.sum_congr rfl;intro e _;exact h1 e
  _=(∑ e:E,if e∈G.qg U then 2 else 0) +
    (∑ e:E,if e∈G.qc U then 1 else 0):=Finset.sum_add_distrib
  _=2 * (G.qg U).card + (G.qc U).card:=by
    simp [Nat.mul_comm]
theorem qb1 {G:qe V E} (r:G.q4) :
  Even (Fintype.card V):=by
 have h:=G.qa1 Finset.univ
 have p:G.qc Finset.univ=∅:=by ext e;simp [qd]
 have q:∑ v∈(Finset.univ:Finset V),(G.qa v).card=3 * Fintype.card V:=by
  calc ∑ v∈(Finset.univ:Finset V),(G.qa v).card
   _ = ∑ _v∈(Finset.univ:Finset V),3:=Finset.sum_congr rfl fun v _=>r v
   _=3 * Fintype.card V:=by simp [Nat.mul_comm]
 rw [q,p,_cE,add_zero] at h;rw [Nat.even_iff];omega
omit [Fintype V] in
theorem xl {G:qe V E} (q:G.q4) (U:Finset V) :
  Odd (G.qc U).card↔Odd U.card:=by
 have h:=G.qa1 U
 have p:∑ v∈U,(G.qa v).card=3 * U.card:=by
  calc ∑ v∈U,(G.qa v).card
   _ = ∑ _v∈U,3:=Finset.sum_congr rfl fun v _=>q v
   _=3 * U.card:=by simp [Nat.mul_comm]
 rw [p] at h;simp only [Nat.odd_iff];omega
omit [Fintype V] in
theorem jk {G:qe V E}
  (t:G.q4) (r:G.j3) {U:Finset V} (hodd:Odd U.card) :
  3 ≤ (G.qc U).card:=by
 have p:Odd (G.qc U).card:=(xl t U).mpr hodd;have q:(G.qc U).card≠1:=r U;rw [Nat.odd_iff] at p;omega
abbrev qdq (G:qe V E) (e0:E) :=
 { v:V // v≠(G.ends e0).1/\v≠(G.ends e0).2 }
def qch (G:qe V E) (e0:E):SimpleGraph (qdq G e0) where
 Adj u v:=u≠v/\∃ e:E,
  ((G.ends e).1=u.1/\(G.ends e).2=v.1)\/((G.ends e).1=v.1/\(G.ends e).2=u.1)
 symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.imp fun _ he=>he.symm⟩⟩
 loopless:=⟨fun _ h=>h.1 rfl⟩
theorem qbk {G:qe V E}
  (vj:G.q4) (vk:G.j3) (e0:E)
  (u:Set (qdq G e0)) :
  ¬ (qch G e0).IsTutteViolator u:=by
 classical
 set x:=(G.ends e0).1;set y:=(G.ends e0).2;have vb:x≠y:=G.loopless e0;set H:=qch G e0;set Hdel:=((⊤:H.Subgraph).deleteVerts u).coe;change ¬ u.ncard < Hdel.oddComponents.ncard;rw [not_lt]
 let S:Finset V:=Finset.univ.filter fun v=>∃ hv:v≠x/\v≠y,(⟨v,hv⟩:qdq G e0)∈u
 have ki:S.card=u.ncard:=by
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine _cB (fun (w:qdq G e0) _=>w.1) ?_ ?_ ?_
  .
   intro w hw;rw [Set.mem_toFinset] at hw;exact _mF.mpr ⟨_mU _,w.2,hw⟩
  . intro w₁ _ w₂ _ h;exact _sE h
  .
   intro v hv;obtain ⟨_,f,k2⟩:=_mF.mp hv;exact ⟨⟨v,f⟩,Set.mem_toFinset.mpr k2,rfl⟩
 have k5:Odd Hdel.oddComponents.ncard↔Odd S.card:=by
  rw [SimpleGraph.odd_ncard_oddComponents]
  have v3:Nat.card (((⊤:H.Subgraph).deleteVerts u).verts) + S.card + 2=Fintype.card V:=by
   let W:Finset V:=Finset.univ.filter fun v =>
    ∃ hv:v≠x/\v≠y,(⟨v,hv⟩:qdq G e0)∉u
   have kj:Nat.card (((⊤:H.Subgraph).deleteVerts u).verts)=W.card:=by
    rw [Nat.card_eq_fintype_card,← _cUn]
    refine _cB (fun (w:((⊤:H.Subgraph).deleteVerts u).verts) _=>w.1.1) ?_ ?_ ?_
    .
     intro w _
     have hw:w.1∉u:=by
      have:=w.2
      simpa [SimpleGraph.Subgraph.deleteVerts] using this
     exact _mF.mpr ⟨_mU _,w.1.2,hw⟩
    .
     intro w₁ _ w₂ _ h;exact _sE (_sE h)
    .
     intro v hv;obtain ⟨_,f,k2⟩:=_mF.mp hv
     have k9:(⟨v,f⟩:qdq G e0)∈((⊤:H.Subgraph).deleteVerts u).verts:=by
      simpa [SimpleGraph.Subgraph.deleteVerts] using k2
     exact ⟨⟨⟨v,f⟩,k9⟩,_mU _,rfl⟩
   rw [kj]
   have kg:Disjoint W S:=by
    rw [_dL];intro v ve kq;obtain ⟨_,_,v9⟩:=_mF.mp ve;obtain ⟨_,_,hu⟩:=_mF.mp kq;exact v9 hu
   have kf:Disjoint (W∪S) ({x,y}:Finset V):=by
    rw [_dL];intro v kn f;simp only [_mI,_mS] at f;simp only [_mUn,W,S,_mF,_mU,true_and] at kn
    rcases kn with ⟨⟨h1,h2⟩,_⟩ | ⟨⟨h1,h2⟩,_⟩ <;> rcases f with rfl | rfl <;> contradiction
   have kb:(W∪S)∪({x,y}:Finset V)=Finset.univ:=by
    ext v;simp only [_mU,iff_true,_mUn,_mI,_mS]
    by_cases ke:v=x
    . exact Or.inr (Or.inl ke)
    .
     by_cases kd:v=y
     . exact Or.inr (Or.inr kd)
     .
      by_cases k2:(⟨v,ke,kd⟩:qdq G e0)∈u
      . exact Or.inl (Or.inr (_mF.mpr ⟨_mU _,⟨ke,kd⟩,k2⟩))
      . exact Or.inl (Or.inl (_mF.mpr ⟨_mU _,⟨ke,kd⟩,k2⟩))
   have ko:=_cA Finset.card kb
   rw [_cU kf,_cU kg,
    _cP vb,_cUn] at ko
   exact ko
  have ks:Even (Fintype.card V):=qb1 vj;rw [Nat.even_iff] at ks;simp only [Nat.odd_iff];omega
 let p:Hdel.ConnectedComponent->Finset V:=fun C =>
  C.supp.toFinset.image (fun w=>w.1.1)
 have j:∀ C:Hdel.ConnectedComponent,(p C).card=C.supp.ncard:=by
  intro C;rw [Set.ncard_eq_toFinset_card'];apply _cIi;intro a b vh;exact _sE (_sE vh)
 have q:∀ (C:Hdel.ConnectedComponent) (e:E),
   e∈G.qc (p C) ->
    e≠e0/\(((G.ends e).1∈p C/\(G.ends e).2∈S∪({x,y}:Finset V)) \/
         ((G.ends e).2∈p C/\(G.ends e).1∈S∪({x,y}:Finset V))):=by
  intro C e he;rw [qd] at he
  have k7:∀ {a b:V},a∈p C->b∉p C ->
    (((G.ends e).1=a/\(G.ends e).2=b)\/((G.ends e).1=b/\(G.ends e).2=a)) ->
    e≠e0/\b∈S∪({x,y}:Finset V):=by
   intro a b ha hb m;obtain ⟨wa,r,t⟩:=_mG.mp ha;rw [Set.mem_toFinset] at r;have vf:a≠x:=t▸wa.1.2.1;have v5:a≠y:=t▸wa.1.2.2
   have km:e≠e0:=by
    intro vd;rw [vd] at m
    rcases m with ⟨h1,_⟩ | ⟨_,h2⟩
    . exact vf h1.symm
    . exact v5 h2.symm
   refine ⟨km,?_⟩
   by_contra ka
   simp only [_mUn,_mI,_mS,not_or] at ka;obtain ⟨vc,kl,kk⟩:=ka
   have v0:(⟨b,kl,kk⟩:qdq G e0)∉u:=by
    intro k9;exact vc (_mF.mpr ⟨_mU _,⟨kl,kk⟩,k9⟩)
   have k4:(⟨b,kl,kk⟩:qdq G e0)∈((⊤:H.Subgraph).deleteVerts u).verts:=by
    simpa [SimpleGraph.Subgraph.deleteVerts] using v0
   let wb:((⊤:H.Subgraph).deleteVerts u).verts:=⟨⟨b,kl,kk⟩,k4⟩
   have kc:wa.1≠wb.1:=by
    intro h
    have:a=b:=t.symm.trans (_cA Subtype.val h)
    exact hb (this▸ha)
   have kr:H.Adj wa.1 wb.1:=by
    refine ⟨kc,e,?_⟩
    simpa [t,wb] using m
   have k6:Hdel.Adj wa wb:=by
    simp only [Hdel,SimpleGraph.Subgraph.coe_adj,SimpleGraph.Subgraph.deleteVerts_adj,
     SimpleGraph.Subgraph.top_adj,SimpleGraph.Subgraph.verts_top,Set.mem_univ,true_and]
    have kh:wa.1∉u:=by
     have:=wa.2;simpa [SimpleGraph.Subgraph.deleteVerts] using this
    exact ⟨kh,v0,kr⟩
   have k3:wb∈C.supp:=by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at r ⊢;exact (SimpleGraph.ConnectedComponent.eq.mpr k6.reachable).symm.trans r
   exact hb (_mG.mpr ⟨wb,Set.mem_toFinset.mpr k3,rfl⟩)
  rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  .
   obtain ⟨i,hb⟩:=k7 h1 h2 (Or.inl ⟨rfl,rfl⟩);exact ⟨i,Or.inl ⟨h1,hb⟩⟩
  .
   obtain ⟨i,hb⟩:=k7 h2 h1 (Or.inr ⟨rfl,rfl⟩);exact ⟨i,Or.inr ⟨h2,hb⟩⟩
 have o:Set.PairwiseDisjoint (Hdel.oddComponents.toFinset:Set Hdel.ConnectedComponent)
   (fun C=>G.qc (p C)):=by
  intro C1 _ C2 _ v4;dsimp only [Function.onFun];rw [_dL];intro e v7 v8
  have k0:Disjoint (p C1) (p C2):=by
   rw [_dL];intro v va vi;obtain ⟨w1,kx,rfl⟩:=_mG.mp va;obtain ⟨w2,kw,kz⟩:=_mG.mp vi;have ky:w1=w2:=_sE (_sE kz.symm);subst ky;rw [Set.mem_toFinset,SimpleGraph.ConnectedComponent.mem_supp_iff] at kx kw;exact v4 (kx.symm.trans kw)
  have k1:∀ C,Disjoint (p C) (S∪({x,y}:Finset V)):=by
   intro C;rw [_dL];intro v vg c;obtain ⟨w,_,rfl⟩:=_mG.mp vg
   have v1:w.1∉u:=by
    have:=w.2;simpa [SimpleGraph.Subgraph.deleteVerts] using this
   simp only [_mUn,_mI,_mS,S,
    _mF,_mU,true_and] at c
   rcases c with ⟨_,hwu⟩ | hwx | hwy
   . exact v1 hwu
   . exact w.1.2.1 hwx
   . exact w.1.2.2 hwy
  obtain ⟨_,h1⟩:=q C1 e v7;obtain ⟨_,h2⟩:=q C2 e v8
  rcases h1 with ⟨ha1,hb1⟩ | ⟨ha1,hb1⟩ <;> rcases h2 with ⟨ha2,hb2⟩ | ⟨ha2,hb2⟩
  . exact _dL.mp k0 ha1 ha2
  . exact _dL.mp (k1 C2) ha2 hb1
  . exact _dL.mp (k1 C1) ha1 hb2
  . exact _dL.mp k0 ha1 ha2
 let Ebound:Finset E :=
  ((G.qa x).erase e0∪(G.qa y).erase e0)∪S.biUnion G.qa
 have k:Hdel.oddComponents.toFinset.biUnion (fun C=>G.qc (p C)) ⊆ Ebound:=by
  intro e he;obtain ⟨C,_,v6⟩:=Finset.mem_biUnion.mp he;obtain ⟨i,ku⟩:=q C e v6
  have l:∀ v∈S∪({x,y}:Finset V),e∈G.qa v->e∈Ebound:=by
   intro v c n;simp only [_mUn,_mI,_mS] at c
   rcases c with kq | rfl | rfl
   . exact _mR _ (Finset.mem_biUnion.mpr ⟨v,kq,n⟩)
   . exact _mL _ (_mL _ (_mE.mpr ⟨i,n⟩))
   . exact _mL _ (_mR _ (_mE.mpr ⟨i,n⟩))
  rcases ku with ⟨_,hb⟩ | ⟨_,ha⟩
  . exact l _ hb ((qb G _ e).mpr (Or.inr rfl))
  . exact l _ ha ((qb G _ e).mpr (Or.inl rfl))
 have kp:e0∈G.qa x:=(qb G x e0).mpr (Or.inl rfl);have kv:e0∈G.qa y:=(qb G y e0).mpr (Or.inr rfl)
 have g:Ebound.card ≤ 3 * S.card + 4:=by
  have hx2:((G.qa x).erase e0).card=2:=by
   have h1:=Finset.card_erase_add_one kp;have h2:=vj x;omega
  have hy2:((G.qa y).erase e0).card=2:=by
   have h1:=Finset.card_erase_add_one kv;have h2:=vj y;omega
  have hS3:(S.biUnion G.qa).card ≤ 3 * S.card:=by
   calc (S.biUnion G.qa).card
     ≤ ∑ v∈S,(G.qa v).card:=Finset.card_biUnion_le
    _=∑ _v∈S,3:=Finset.sum_congr rfl fun v _=>vj v
    _=3 * S.card:=by simp [Nat.mul_comm]
  calc Ebound.card
    ≤ ((G.qa x).erase e0∪(G.qa y).erase e0).card + (S.biUnion G.qa).card :=
     Finset.card_union_le _ _
   _ ≤ ((G.qa x).erase e0).card + ((G.qa y).erase e0).card + (S.biUnion G.qa).card:=by
     gcongr;exact Finset.card_union_le _ _
   _ ≤ 3 * S.card + 4:=by omega
 have v2:3 * Hdel.oddComponents.ncard ≤ 3 * S.card + 4:=by
  have k8:Hdel.oddComponents.toFinset.card=Hdel.oddComponents.ncard :=
   (Set.ncard_eq_toFinset_card' _).symm
  calc 3 * Hdel.oddComponents.ncard
   _ = ∑ _C∈Hdel.oddComponents.toFinset,3:=by rw [← k8];simp [Nat.mul_comm]
   _ ≤ ∑ C∈Hdel.oddComponents.toFinset,(G.qc (p C)).card:=by
     apply Finset.sum_le_sum;intro C hC;rw [Set.mem_toFinset] at hC
     have kt:Odd (p C).card:=by rw [j C];exact hC
     exact jk vj vk kt
   _=(Hdel.oddComponents.toFinset.biUnion (fun C=>G.qc (p C))).card :=
     (Finset.card_biUnion o).symm
   _ ≤ Ebound.card:=_cL k
   _ ≤ 3 * S.card + 4:=g
 rw [← ki];simp only [Nat.odd_iff] at k5;omega
theorem qci {G:qe V E}
  (kf:G.q4) (ke:G.j3) (e0:E) :
  ∃ M:Finset E,G.IsPerfectMatching M/\e0∈M:=by
 classical
 set x:=(G.ends e0).1;set y:=(G.ends e0).2;set H:=qch G e0
 have kd:∃ M_H:H.Subgraph,M_H.IsPerfectMatching :=
  SimpleGraph.tutte.mpr (qbk kf ke e0)
 obtain ⟨M_H,k5⟩:=kd;have m:=(SimpleGraph.Subgraph.isPerfectMatching_iff (M:=M_H)).mp k5
 have n:∀ s:Sym2 (qdq G e0),s∈M_H.edgeSet ->
   ∃ e:E,s((G.ends e).1,(G.ends e).2)=Sym2.map Subtype.val s:=by
  intro s hs
  induction s using Sym2.ind with
  | _ a b =>
   have k4:H.Adj a b:=M_H.adj_sub hs;obtain ⟨_,e,he⟩:=k4
   refine ⟨e,?_⟩
   simp only [Sym2.map_mk]
   rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . rw [h1,h2]
   . rw [h1,h2,_yS]
 let r:{ s:Sym2 (qdq G e0) // s∈M_H.edgeSet.toFinset }->E:=fun s =>
  _cCh (n s.1 (Set.mem_toFinset.mp s.2))
 have t:∀ s:{ s:Sym2 (qdq G e0) // s∈M_H.edgeSet.toFinset },
   s((G.ends (r s)).1,(G.ends (r s)).2)=Sym2.map Subtype.val s.1:=fun s =>
  _cCs (n s.1 (Set.mem_toFinset.mp s.2))
 let Mres:Finset E:=M_H.edgeSet.toFinset.attach.image r;let M:Finset E:=insert e0 Mres
 refine ⟨M,?_,_mIs e0 Mres⟩
 intro v
 by_cases k2:v=x
 .
  subst k2
  have j:M∩G.qa x={e0}:=by
   ext e;simp only [_mN,_mS,M,_mI];constructor
   .
    rintro ⟨rfl | i,c⟩
    . rfl
    .
     obtain ⟨s,_,rfl⟩:=_mG.mp i;have f:=t s
     have o:x∈s((G.ends (r s)).1,(G.ends (r s)).2):=by
      rw [qb] at c;rw [Sym2.mem_iff];exact c.imp Eq.symm Eq.symm
     rw [f,Sym2.mem_map] at o;obtain ⟨w,_,k9⟩:=o;exact False.elim (w.2.1 k9)
   .
    intro j;rw [j];exact ⟨Or.inl rfl,(qb G x e0).mpr (Or.inl rfl)⟩
  rw [j,_cS]
 .
  by_cases k1:v=y
  .
   subst k1
   have j:M∩G.qa y={e0}:=by
    ext e;simp only [_mN,_mS,M,_mI];constructor
    .
     rintro ⟨rfl | i,c⟩
     . rfl
     .
      obtain ⟨s,_,rfl⟩:=_mG.mp i;have f:=t s
      have l:y∈s((G.ends (r s)).1,(G.ends (r s)).2):=by
       rw [qb] at c;rw [Sym2.mem_iff];exact c.imp Eq.symm Eq.symm
      rw [f,Sym2.mem_map] at l;obtain ⟨w,_,ka⟩:=l;exact False.elim (w.2.2 ka)
    .
     intro j;rw [j];exact ⟨Or.inl rfl,(qb G y e0).mpr (Or.inr rfl)⟩
   rw [j,_cS]
  .
   let u:qdq G e0:=⟨v,k2,k1⟩;obtain ⟨w,kb,k0⟩:=m u
   let s0:{ s:Sym2 (qdq G e0) // s∈M_H.edgeSet.toFinset } :=
    ⟨s(u,w),Set.mem_toFinset.mpr kb⟩
   have j:M∩G.qa v={r s0}:=by
    ext e;simp only [_mN,_mS,M,_mI];constructor
    .
     rintro ⟨rfl | i,c⟩
     .
      rw [qb] at c
      rcases c with h1 | h2
      . exact False.elim (k2 h1.symm)
      . exact False.elim (k1 h2.symm)
     .
      obtain ⟨s,_,rfl⟩:=_mG.mp i;have f:=t s
      have g:v∈s((G.ends (r s)).1,(G.ends (r s)).2):=by
       rw [qb] at c;rw [Sym2.mem_iff];exact c.imp Eq.symm Eq.symm
      rw [f,Sym2.mem_map] at g;obtain ⟨a,k,k6⟩:=g;have kc:a=u:=_sE k6;subst kc
      have k3:s=s0:=by
       apply _sE;have h:s.1∈M_H.edgeSet:=Set.mem_toFinset.mp s.2
       rcases s with ⟨sval,hsval⟩
       induction sval using Sym2.ind with
       | _ p q =>
        dsimp only at k h ⊢
        rcases Sym2.mem_iff.mp k with rfl | rfl
        .
         have k7:q=w:=k0 q h;rw [k7]
        .
         have k8:p=w:=k0 p h.symm;rw [k8,_yS]
      rw [k3]
    .
     rintro rfl
     refine ⟨Or.inr (_mG.mpr ⟨s0,Finset.mem_attach _ _,rfl⟩),?_⟩
     have f:=t s0
     have g:v∈Sym2.map Subtype.val s0.1:=by
      simp [s0,u]
     rw [← f,Sym2.mem_iff] at g;exact (qb G v _).mpr (g.imp Eq.symm Eq.symm)
   rw [j,_cS]
theorem qd1 (G:qe V E) (F:Finset E) (U W:Finset V) :
  (F∩G.qc U).card + (F∩G.qc W).card =
   (F∩G.qc (U∩W)).card + (F∩G.qc (U∪W)ᶜ).card +
    2 * (F∩G.qal (U \ W) (W \ U)).card:=by
 have r:∀ e:E,
   (if e∈F∩G.qc U then 1 else 0) + (if e∈F∩G.qc W then 1 else 0) =
    (if e∈F∩G.qc (U∩W) then 1 else 0) +
    (if e∈F∩G.qc (U∪W)ᶜ then 1 else 0) +
    2 * (if e∈F∩G.qal (U \ W) (W \ U) then 1 else 0):=by
  intro e
  by_cases q:e∈F
  .
   simp only [_mN,q,true_and,qd,qal,
    _mF,_mU,_mUn,_mC,_mSd]
   by_cases w:(G.ends e).1∈U <;> by_cases t:(G.ends e).1∈W <;>
    by_cases v:(G.ends e).2∈U <;> by_cases u:(G.ends e).2∈W <;>
    simp [w,t,v,u]
  . simp [q]
 have p :
   ∑ e:E,((if e∈F∩G.qc U then 1 else 0) + (if e∈F∩G.qc W then 1 else 0)) =
   ∑ e:E,((if e∈F∩G.qc (U∩W) then 1 else 0) +
    (if e∈F∩G.qc (U∪W)ᶜ then 1 else 0) +
    2 * (if e∈F∩G.qal (U \ W) (W \ U) then 1 else 0)) :=
  Finset.sum_congr rfl fun e _=>r e
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.filter_mem_eq_inter,
  _uI] at p
 exact p
def zu (G:qe V E) (U:Finset V):Finset E :=
 Finset.univ.filter fun e=>(G.ends e).1∈U\/(G.ends e).2∈U
omit [Fintype V] [DecidableEq E] in
lemma zk (G:qe V E) (U:Finset V) (e:E) :
  e∈G.zu U↔(G.ends e).1∈U\/(G.ends e).2∈U:=by
 simp [zu]
def zl (U:Finset V) (v:V):Option { x:V // x∈U } :=
 if hv:v∈U then some ⟨v,hv⟩ else none
def zo (G:qe V E) (U:Finset V) :
  qe (Option { x:V // x∈U }) { e:E // e∈G.zu U } where
 ends e:=(zl U (G.ends e.1).1,zl U (G.ends e.1).2)
 loopless e:=by
  have he:=(zk G U e.1).mp e.2;have p:=G.loopless e.1;dsimp only [zl]
  by_cases h1:(G.ends e.1).1∈U <;> by_cases h2:(G.ends e.1).2∈U
  .
   simp only [dif_pos h1,dif_pos h2];intro h;exact p (_cA Subtype.val (Option.some.inj h))
  . simp [h1,h2]
  . simp [h1,h2]
  . exact False.elim (he.elim h1 h2)
omit [Fintype V] [DecidableEq E] in
lemma zr (G:qe V E) (U:Finset V)
  (e:{ e:E // e∈G.zu U }) :
  e∈(G.zo U).qa none↔e.1∈G.qc U:=by
 rw [qb,qd];have p:=(zk G U e.1).mp e.2;dsimp only [zo,zl]
 by_cases h1:(G.ends e.1).1∈U <;> by_cases h2:(G.ends e.1).2∈U <;>
  simp [h1,h2] at p ⊢
omit [Fintype V] [DecidableEq E] in
lemma zq (G:qe V E) (U:Finset V)
  (u:{ x:V // x∈U }) (e:{ e:E // e∈G.zu U }) :
  e∈(G.zo U).qa (some u)↔e.1∈G.qa u.1:=by
 rw [qb,qb];dsimp only [zo,zl]
 by_cases h1:(G.ends e.1).1∈U <;> by_cases h2:(G.ends e.1).2∈U
 . simp [h1,h2,Subtype.ext_iff]
 .
  simp only [dif_pos h1,dif_neg h2,Option.some.injEq,reduceCtorEq,or_false,Subtype.ext_iff];exact ⟨Or.inl,fun h=>h.elim id fun r=>False.elim (h2 (r.symm▸u.2))⟩
 .
  simp only [dif_neg h1,dif_pos h2,reduceCtorEq,Option.some.injEq,false_or,Subtype.ext_iff];exact ⟨Or.inr,fun h=>h.elim (fun q=>False.elim (h1 (q.symm▸u.2))) id⟩
 .
  have p:=(zk G U e.1).mp e.2;exact False.elim (p.elim h1 h2)
omit [Fintype V] [DecidableEq E] in
lemma qb7 {G:qe V E} (q:G.q4)
  {U:Finset V} (r:(G.qc U).card=3) :
  (G.zo U).q4:=by
 intro v
 cases v with
 | none =>
  rw [← r]
  refine _cB (fun e _=>e.1) ?_ ?_ ?_
  . intro e he;exact (zr G U e).mp he
  . intro e₁ _ e₂ _ h;exact _sE h
  .
   intro e he
   have p:e∈G.zu U:=by
    rw [qd] at he;rw [zk];tauto
   exact ⟨⟨e,p⟩,(zr G U ⟨e,p⟩).mpr he,rfl⟩
 | some u =>
  rw [← q u.1]
  refine _cB (fun e _=>e.1) ?_ ?_ ?_
  . intro e he;exact (zq G U u e).mp he
  . intro e₁ _ e₂ _ h;exact _sE h
  .
   intro e he
   have p:e∈G.zu U:=by
    rw [qb] at he;rw [zk]
    rcases he with h1 | h2
    . exact Or.inl (h1.symm▸u.2)
    . exact Or.inr (h2.symm▸u.2)
   exact ⟨⟨e,p⟩,(zq G U u ⟨e,p⟩).mpr he,rfl⟩
omit [DecidableEq E] in
lemma jq (G:qe V E) (U:Finset V)
  (S:Finset (Option { x:V // x∈U })) :
  ((G.zo U).qc S).card =
   (G.qc (Finset.univ.filter fun v=>zl U v∈S)).card:=by
 refine _cB (fun e _=>e.1) ?_ ?_ ?_
 .
  intro e he;rw [qd] at he ⊢;simpa [zo] using he
 . intro e₁ _ e₂ _ h;exact _sE h
 .
  intro e he;rw [qd] at he;simp only [_mF,_mU,true_and] at he
  have q:e∈G.zu U:=by
   rw [zk]
   by_contra p
   push Not at p
   have h1:zl U (G.ends e).1=none:=by simp [zl,p.1]
   have h2:zl U (G.ends e).2=none:=by simp [zl,p.2]
   rw [h1,h2] at he;tauto
  refine ⟨⟨e,q⟩,?_,rfl⟩
  rw [qd];exact he
omit [DecidableEq E] in
lemma qa3 {G:qe V E} (p:G.j3) (U:Finset V) :
  (G.zo U).j3:=by
 intro S;rw [jq];exact p _
theorem qbl :
  ∀ (k:ℕ) {V E:Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (G:qe V E),Fintype.card V=k ->
   G.q4->G.j3->∀ e0:E,
   ∃ M:Finset E,G.IsPerfectMatching M/\e0∈M /\
    ∀ U:Finset V,(G.qc U).card=3->(M∩G.qc U).card=1:=by
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
  intro V E _ _ _ _ G hk r y e0
  classical
  by_cases n:∃ U:Finset V,(G.qc U).card=3/\2 ≤ U.card/\2 ≤ Uᶜ.card
  .
   obtain ⟨U0,v4,ku,kh⟩:=n
   have km:∃ U:Finset V,(G.qc U).card=3/\2 ≤ U.card/\2 ≤ Uᶜ.card /\
     e0∈G.zu U:=by
    by_cases v7:e0∈G.zu U0
    . exact ⟨U0,v4,ku,kh,v7⟩
    .
     refine ⟨U0ᶜ,by rwa [G.qp],kh,by simpa using ku,?_⟩
     rw [zk,not_or] at v7;rw [zk,_mC];exact Or.inl v7.1
   obtain ⟨U,m,wb,w3,k5⟩:=km
   have vj:U.card + Uᶜ.card=k:=by
    rw [Finset.card_add_card_compl,hk]
   let G1:=G.zo U;let G2:=G.zo Uᶜ
   have v0:Fintype.card (Option { x:V // x∈U }) < k:=by
    simp only [Fintype.card_option,Fintype.card_coe];omega
   have kv:Fintype.card (Option { x:V // x∈Uᶜ }) < k:=by
    simp only [Fintype.card_option,Fintype.card_coe];omega
   have kk:=qb7 r m;have kc:=qa3 y U
   have v5:(G.qc Uᶜ).card=3:=by rwa [G.qp]
   have kj:=qb7 r v5;have kf:=qa3 y Uᶜ
   obtain ⟨M1,kq,vf,kx⟩ :=
    ih _ v0 G1 rfl kk kc ⟨e0,k5⟩
   have vk:(M1∩G1.qa none).card=1:=kq none;obtain ⟨f₁,kp⟩:=_c1.mp vk;have kb:f₁∈M1∩G1.qa none:=kp.symm▸_mSs f₁;have kr:f₁∈M1:=(_mN.mp kb).1
   have k2:f₁.1∈G.qc U :=
    (zr G U f₁).mp (_mN.mp kb).2
   have q:f₁.1∈G.zu Uᶜ:=by
    rw [qd] at k2;rw [zk];simp only [_mC];tauto
   obtain ⟨M2,kt,k8,v2⟩ :=
    ih _ kv G2 rfl kj kf ⟨f₁.1,q⟩
   let M1E:Finset E:=M1.image Subtype.val;let M2E:Finset E:=M2.image Subtype.val;let M:Finset E:=M1E∪M2E
   have k4:M1E∩G.qc U={f₁.1}:=by
    ext e;simp only [_mN,_mS,M1E,_mG];constructor
    .
     rintro ⟨⟨⟨e',he'⟩,c,rfl⟩,p⟩
     have k6:(⟨e',he'⟩:{ e:E // e∈G.zu U })∈G1.qa none :=
      (zr G U ⟨e',he'⟩).mpr p
     have kg:(⟨e',he'⟩:{ e:E // e∈G.zu U })∈M1∩G1.qa none :=
      _mN.mpr ⟨c,k6⟩
     rw [kp,_mS] at kg;exact _cA Subtype.val kg
    .
     rintro rfl;exact ⟨⟨f₁,kr,rfl⟩,k2⟩
   have ky:M2E∩G.qc U={f₁.1}:=by
    have vi:(M2∩G2.qa none).card=1:=kt none
    have kz:f₁.1∈G.qc Uᶜ:=by rwa [G.qp]
    have v1:(⟨f₁.1,q⟩:{ e:E // e∈G.zu Uᶜ })∈G2.qa none :=
     (zr G Uᶜ ⟨f₁.1,q⟩).mpr kz
    have w:(⟨f₁.1,q⟩:{ e:E // e∈G.zu Uᶜ })∈M2∩G2.qa none :=
     _mN.mpr ⟨k8,v1⟩
    have vl:M2∩G2.qa none={⟨f₁.1,q⟩}:=by
     obtain ⟨g,hg⟩:=_c1.mp vi;rw [hg] at w ⊢;rw [_mS.mp w]
    ext e;simp only [_mN,_mS,M2E,_mG];constructor
    .
     rintro ⟨⟨⟨e',he'⟩,f,rfl⟩,p⟩
     have vg:e'∈G.qc Uᶜ:=by rwa [G.qp]
     have k6:(⟨e',he'⟩:{ e:E // e∈G.zu Uᶜ })∈G2.qa none :=
      (zr G Uᶜ ⟨e',he'⟩).mpr vg
     have kg:(⟨e',he'⟩:{ e:E // e∈G.zu Uᶜ })∈M2∩G2.qa none :=
      _mN.mpr ⟨f,k6⟩
     rw [vl,_mS] at kg;exact _cA Subtype.val kg
    .
     rintro rfl;exact ⟨⟨⟨f₁.1,q⟩,k8,rfl⟩,k2⟩
   have k0:∀ X:Finset E,X ⊆ G.zu U->M∩X=M1E∩X:=by
    intro X hX;ext e;simp only [_mN,M,_mUn];constructor
    .
     rintro ⟨h1 | h2,k1⟩
     . exact ⟨h1,k1⟩
     .
      obtain ⟨⟨e',ks⟩,f,rfl⟩:=_mG.mp h2;dsimp only at k1 ⊢;have v3:=(zk G U e').mp (hX k1);have vq:=(zk G Uᶜ e').mp ks;simp only [_mC] at vq
      have p:e'∈G.qc U:=by
       rw [qd];tauto
      have kl:e'=f₁.1:=by
       have:e'∈M2E∩G.qc U :=
        _mN.mpr ⟨_mG.mpr ⟨⟨e',ks⟩,f,rfl⟩,p⟩
       rwa [ky,_mS] at this
      exact ⟨kl▸_mG.mpr ⟨f₁,kr,rfl⟩,k1⟩
    .
     rintro ⟨h1,k1⟩;exact ⟨Or.inl h1,k1⟩
   have k3:∀ X:Finset E,X ⊆ G.zu Uᶜ->M∩X=M2E∩X:=by
    intro X hX;ext e;simp only [_mN,M,_mUn];constructor
    .
     rintro ⟨h1 | h2,k1⟩
     .
      obtain ⟨⟨e',v3⟩,c,rfl⟩:=_mG.mp h1;dsimp only at k1 ⊢;have ks:=(zk G Uᶜ e').mp (hX k1);have wc:=(zk G U e').mp v3;simp only [_mC] at ks
      have p:e'∈G.qc U:=by
       rw [qd];tauto
      have kl:e'=f₁.1:=by
       have:e'∈M1E∩G.qc U :=
        _mN.mpr ⟨_mG.mpr ⟨⟨e',v3⟩,c,rfl⟩,p⟩
       rwa [k4,_mS] at this
      exact ⟨kl▸_mG.mpr ⟨⟨f₁.1,q⟩,k8,rfl⟩,k1⟩
     . exact ⟨h2,k1⟩
    .
     rintro ⟨h2,k1⟩;exact ⟨Or.inr h2,k1⟩
   refine ⟨M,?_,_mL _ (_mG.mpr ⟨⟨e0,k5⟩,vf,rfl⟩),?_⟩
   .
    intro v
    by_cases hv:v∈U
    .
     have ke:G.qa v ⊆ G.zu U:=by
      intro e he;rw [qb] at he;rw [zk]
      rcases he with h1 | h2
      . exact Or.inl (h1.symm▸hv)
      . exact Or.inr (h2.symm▸hv)
     rw [k0 _ ke,← kq (some ⟨v,hv⟩)]
     symm
     refine _cB (fun e _=>e.1) ?_ ?_ ?_
     .
      intro e he;obtain ⟨vb,j⟩:=_mN.mp he
      exact _mN.mpr
       ⟨_mG.mpr ⟨e,vb,rfl⟩,(zq G U ⟨v,hv⟩ e).mp j⟩
     . intro e₁ _ e₂ _ h;exact _sE h
     .
      intro e he;obtain ⟨ko,j⟩:=_mN.mp he;obtain ⟨e',c,rfl⟩:=_mG.mp ko;exact ⟨e',_mN.mpr ⟨c,(zq G U ⟨v,hv⟩ e').mpr j⟩,rfl⟩
    .
     have hv':v∈Uᶜ:=_mC.mpr hv
     have ke:G.qa v ⊆ G.zu Uᶜ:=by
      intro e he;rw [qb] at he;rw [zk]
      rcases he with h1 | h2
      . exact Or.inl (h1.symm▸hv')
      . exact Or.inr (h2.symm▸hv')
     rw [k3 _ ke,← kt (some ⟨v,hv'⟩)]
     symm
     refine _cB (fun e _=>e.1) ?_ ?_ ?_
     .
      intro e he;obtain ⟨va,j⟩:=_mN.mp he
      exact _mN.mpr
       ⟨_mG.mpr ⟨e,va,rfl⟩,(zq G Uᶜ ⟨v,hv'⟩ e).mp j⟩
     . intro e₁ _ e₂ _ h;exact _sE h
     .
      intro e he;obtain ⟨kn,j⟩:=_mN.mp he;obtain ⟨e',f,rfl⟩:=_mG.mp kn;exact ⟨e',_mN.mpr ⟨f,(zq G Uᶜ ⟨v,hv'⟩ e').mpr j⟩,rfl⟩
   .
    intro W0 ka
    have vp:∀ A:Finset V,A ⊆ U->(G.qc A).card=3->(M∩G.qc A).card=1:=by
     intro A vo vt
     let SA:Finset (Option { x:V // x∈U }) :=
      Finset.univ.filter fun o=>match o with | some u=>u.1∈A | none=>False
     have a:(Finset.univ.filter fun v=>zl U v∈SA)=A:=by
      ext v;simp only [_mF,_mU,true_and,SA,zl];split_ifs with hvU
      . simp
      . simp only [false_iff];exact fun wd=>hvU (vo wd)
     have vz:(G1.qc SA).card=3:=by
      rw [jq,a,vt]
     have w0:=kx SA vz
     have vc:G.qc A ⊆ G.zu U:=by
      intro e he;rw [qd] at he;rw [zk]
      rcases he with ⟨h1,_⟩ | ⟨_,h2⟩
      . exact Or.inl (vo h1)
      . exact Or.inr (vo h2)
     rw [k0 _ vc,← w0]
     symm
     refine _cB (fun e _=>e.1) ?_ ?_ ?_
     .
      intro e he;obtain ⟨vb,p⟩:=_mN.mp he
      refine _mN.mpr ⟨_mG.mpr ⟨e,vb,rfl⟩,?_⟩
      rw [qd] at p ⊢
      have i:zl U (G.ends e.1).1∈SA↔(G.ends e.1).1∈A:=by
       have:=_cA (fun S=>(G.ends e.1).1∈S) a;simpa using this
      have w:zl U (G.ends e.1).2∈SA↔(G.ends e.1).2∈A:=by
       have:=_cA (fun S=>(G.ends e.1).2∈S) a;simpa using this
      dsimp only [G1,zo] at p;rwa [i,w] at p
     . intro e₁ _ e₂ _ h;exact _sE h
     .
      intro e he;obtain ⟨ko,p⟩:=_mN.mp he;obtain ⟨e',c,rfl⟩:=_mG.mp ko
      refine ⟨e',_mN.mpr ⟨c,?_⟩,rfl⟩
      rw [qd] at p ⊢
      have i:zl U (G.ends e'.1).1∈SA↔(G.ends e'.1).1∈A:=by
       have:=_cA (fun S=>(G.ends e'.1).1∈S) a;simpa using this
      have w:zl U (G.ends e'.1).2∈SA↔(G.ends e'.1).2∈A:=by
       have:=_cA (fun S=>(G.ends e'.1).2∈S) a;simpa using this
      dsimp only [G1,zo];rwa [i,w]
    have vh:∀ D:Finset V,D ⊆ Uᶜ->(G.qc D).card=3->(M∩G.qc D).card=1:=by
     intro D vd vr
     let SD:Finset (Option { x:V // x∈Uᶜ }) :=
      Finset.univ.filter fun o=>match o with | some u=>u.1∈D | none=>False
     have a:(Finset.univ.filter fun v=>zl Uᶜ v∈SD)=D:=by
      ext v;simp only [_mF,_mU,true_and,SD,zl];split_ifs with hvUc
      . simp
      . simp only [false_iff];exact fun w9=>hvUc (vd w9)
     have vv:(G2.qc SD).card=3:=by
      rw [jq,a,vr]
     have w1:=v2 SD vv
     have v9:G.qc D ⊆ G.zu Uᶜ:=by
      intro e he;rw [qd] at he;rw [zk]
      rcases he with ⟨h1,_⟩ | ⟨_,h2⟩
      . exact Or.inl (vd h1)
      . exact Or.inr (vd h2)
     rw [k3 _ v9,← w1]
     symm
     refine _cB (fun e _=>e.1) ?_ ?_ ?_
     .
      intro e he;obtain ⟨va,p⟩:=_mN.mp he
      refine _mN.mpr ⟨_mG.mpr ⟨e,va,rfl⟩,?_⟩
      rw [qd] at p ⊢
      have i:zl Uᶜ (G.ends e.1).1∈SD↔(G.ends e.1).1∈D:=by
       have:=_cA (fun S=>(G.ends e.1).1∈S) a;simpa using this
      have w:zl Uᶜ (G.ends e.1).2∈SD↔(G.ends e.1).2∈D:=by
       have:=_cA (fun S=>(G.ends e.1).2∈S) a;simpa using this
      dsimp only [G2,zo] at p;rwa [i,w] at p
     . intro e₁ _ e₂ _ h;exact _sE h
     .
      intro e he;obtain ⟨kn,p⟩:=_mN.mp he;obtain ⟨e',f,rfl⟩:=_mG.mp kn
      refine ⟨e',_mN.mpr ⟨f,?_⟩,rfl⟩
      rw [qd] at p ⊢
      have i:zl Uᶜ (G.ends e'.1).1∈SD↔(G.ends e'.1).1∈D:=by
       have:=_cA (fun S=>(G.ends e'.1).1∈S) a;simpa using this
      have w:zl Uᶜ (G.ends e'.1).2∈SD↔(G.ends e'.1).2∈D:=by
       have:=_cA (fun S=>(G.ends e'.1).2∈S) a;simpa using this
      dsimp only [G2,zo];rwa [i,w]
    have b:Odd U.card:=(xl r U).mp (by rw [m];exact ⟨1,rfl⟩)
    have kd:Odd W0.card:=(xl r W0).mp (by rw [ka];exact ⟨1,rfl⟩)
    have ki:∃ W:Finset V,G.qc W=G.qc W0/\Odd (U∩W).card/\Odd (U∪W)ᶜ.card:=by
     have l:=qb1 r;have w6:(U∩W0).card + (U \ W0).card=U.card:=Finset.card_inter_add_card_sdiff U W0
     by_cases k9:Odd (U∩W0).card
     .
      refine ⟨W0,rfl,k9,?_⟩
      have h1:=Finset.card_union_add_card_inter U W0;have h2:=Finset.card_add_card_compl (U∪W0);rw [Nat.even_iff] at l;simp only [Nat.odd_iff] at b kd k9 ⊢;omega
     .
      refine ⟨W0ᶜ,G.qp W0,?_,?_⟩
      .
       have vs:U∩W0ᶜ=U \ W0:=by ext v;simp [_mSd]
       rw [vs];simp only [Nat.odd_iff] at b k9 ⊢;omega
      .
       have kw:Odd W0ᶜ.card:=by
        have:=Finset.card_add_card_compl W0
        rw [Nat.even_iff] at l;simp only [Nat.odd_iff] at kd ⊢;omega
       have vs:U∩W0ᶜ=U \ W0:=by ext v;simp [_mSd]
       have h1:=Finset.card_union_add_card_inter U W0ᶜ;have h2:=Finset.card_add_card_compl (U∪W0ᶜ);rw [vs] at h1;rw [Nat.even_iff] at l;simp only [Nat.odd_iff] at b kw k9 ⊢;omega
    obtain ⟨W,v8,vm,ve⟩:=ki;rw [← v8]
    have w7:(G.qc W).card=3:=by rw [v8,ka]
    have w4:=jk r y vm;have w5:=jk r y ve;have k7:=G.qd1 Finset.univ U W;simp only [_uI] at k7
    have vt:(G.qc (U∩W)).card=3:=by omega
    have vr:(G.qc (U∪W)ᶜ).card=3:=by omega
    have vy:(G.qal (U \ W) (W \ U)).card=0:=by omega
    have wa:(M∩G.qal (U \ W) (W \ U)).card=0 :=
     Nat.eq_zero_of_le_zero ((_cL _iSr).trans vy.le)
    have wf:(M∩G.qc (U∩W)).card=1 :=
     vp (U∩W) _iSl vt
    have wg:(M∩G.qc (U∪W)ᶜ).card=1:=by
     apply vh (U∪W)ᶜ _ vr;intro v hv;simp only [_mC,_mUn,not_or] at hv ⊢;exact hv.1
    have wh:(M∩G.qc U).card=1:=by
     have ke:G.qc U ⊆ G.zu U:=by
      intro e he;rw [qd] at he;rw [zk];tauto
     rw [k0 _ ke,k4,_cS]
    have vn:=G.qd1 M U W;omega
  .
   push Not at n;obtain ⟨M,hM_pm,he0_M⟩:=qci r y e0
   refine ⟨M,hM_pm,he0_M,?_⟩
   intro U m
   have b:Odd U.card:=(xl r U).mp (by rw [m];exact ⟨1,rfl⟩)
   have l:=qb1 r
   have v6:Odd Uᶜ.card:=by
    have:=Finset.card_add_card_compl U
    rw [Nat.even_iff] at l;simp only [Nat.odd_iff] at b ⊢;omega
   have w2:1 ≤ U.card:=by obtain ⟨t,ht⟩:=b;omega
   have vx:1 ≤ Uᶜ.card:=by obtain ⟨t,ht⟩:=v6;omega
   by_cases w8:U.card=1
   .
    obtain ⟨v,rfl⟩:=_c1.mp w8;rw [G.jf v];exact hM_pm v
   .
    have we:2 ≤ U.card:=by omega
    have vu:=n U m we
    have vw:Uᶜ.card=1:=by omega
    obtain ⟨v,hv⟩:=_c1.mp vw;rw [← G.qp U,hv,G.jf v];exact hM_pm v
theorem qc9 {G:qe V E}
  (hcubic:G.q4) (hbridge:G.j3) (e0:E) :
  ∃ M:Finset E,G.IsPerfectMatching M/\e0∈M /\
   ∀ U:Finset V,(G.qc U).card=3->(M∩G.qc U).card=1 :=
 qbl (Fintype.card V) G rfl hcubic hbridge e0
def xa (G:qe V E) (g:V->V):Finset E :=
 Finset.univ.filter fun e=>g (G.ends e).1≠g (G.ends e).2
def qh (G:qe V E) (F:Finset E):SimpleGraph V where
 Adj u v:=∃ e∈F,((G.ends e).1=u/\(G.ends e).2=v)\/((G.ends e).1=v/\(G.ends e).2=u)
 symm:=⟨fun _ _ ⟨e,he,h⟩=>⟨e,he,h.symm⟩⟩
 loopless:=⟨fun _ ⟨e,_,h⟩=>by rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> exact G.loopless e (h1.trans h2.symm)⟩
def qbg (G:qe V E) (F:Finset E):Prop :=
 (G.qh F).IsTree/\F.card=Fintype.card V - 1
abbrev Bag (E:Type) (k:ℕ):=Fin (2 * k + 1) ⊕ E
abbrev qem (V E:Type) (k:ℕ):=V × Bag E k
def qej (G:qe V E) (k:ℕ):SimpleGraph (qem V E k) where
 Adj p q :=
  (p.1=q.1/\p.2≠q.2) \/
  ∃ e:E,p.2=Sum.inr e/\q.2=Sum.inr e /\
   ((p.1=(G.ends e).1/\q.1=(G.ends e).2)\/(p.1=(G.ends e).2/\q.1=(G.ends e).1))
 symm:=⟨fun _ _ h=>by
  rcases h with ⟨h1,h2⟩ | ⟨e,hp2,hq2,h12⟩
  . exact Or.inl ⟨h1.symm,h2.symm⟩
  . exact Or.inr ⟨e,hq2,hp2,h12.elim (fun ⟨a,b⟩=>Or.inr ⟨b,a⟩) (fun ⟨a,b⟩=>Or.inl ⟨b,a⟩)⟩⟩
 loopless:=⟨fun _ h=>by
  rcases h with ⟨_,h2⟩ | ⟨e,_,_,h12⟩
  . exact h2 rfl
  .
   rcases h12 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact G.loopless e (h1.symm.trans h2)
   . exact G.loopless e (h2.symm.trans h1)⟩
theorem qd4 {B α:Type*} [Fintype B] [DecidableEq B] [DecidableEq α]
  (k:ℕ) (hB:2 * k + 1 ≤ Fintype.card B) (h:B->α) :
  k * (#(Finset.univ.image h) - 1) ≤
   ((⊤:SimpleGraph B) ⊓ (⊤:SimpleGraph α).comap h).edgeSet.ncard:=by
 classical
 set t:=#(Finset.univ.image h)
 by_cases ht:t ≤ 1
 . simp [Nat.sub_eq_zero_of_le ht]
 push Not at ht;set K:SimpleGraph B:=(⊤:SimpleGraph B) ⊓ (⊤:SimpleGraph α).comap h;have h2:=K.dart_card_eq_twice_card_edges;simp only [edgeFinset_card,Fintype.card_eq_nat_card,Nat.card_coe_set_eq] at h2
 have u :
   Fintype.card K.Dart =
    ∑ r∈Finset.univ.image h,
     #(Finset.univ.filter fun b:B=>h b=r) *
      (Fintype.card B - #(Finset.univ.filter fun b:B=>h b=r)):=by
  rw [← _cUn,Finset.card_eq_sum_card_fiberwise (f:=fun d:K.Dart=>h d.fst)
   (t:=Finset.univ.image h) (fun d _=>_mIm2 _ (_mU _))]
  apply Finset.sum_congr rfl;intro r _;let A:=Finset.univ.filter fun b:B=>h b=r;let Ac:=Finset.univ.filter fun b:B=>h b≠r
  have k3:Ac.card=Fintype.card B - A.card:=by
   have j:Disjoint A Ac:=by
    rw [_dL];intro b hb1 hb2;exact (_mF.mp hb2).2 (_mF.mp hb1).2
   have y:A∪Ac=Finset.univ:=by
    ext b;simp [A,Ac,em]
   have hc:=_cA Finset.card y;rw [_cU j,_cUn] at hc;omega
  rw [← k3,← Finset.card_product]
  refine _cB (fun d _=>(d.fst,d.snd)) ?_ ?_ ?_
  .
   intro d hd;have e:h d.fst=r:=(_mF.mp hd).2;have l:d.fst≠d.snd/\h d.fst≠h d.snd:=d.adj
   exact Finset.mem_product.mpr
    ⟨_mF.mpr ⟨_mU _,e⟩,
    _mF.mpr ⟨_mU _,fun h2=>l.2 (e.trans h2.symm)⟩⟩
  .
   intro d1 _ d2 _ c
   cases d1;cases d2;simp at c;subst c;rfl
  .
   intro p hp;obtain ⟨k4,k5⟩:=Finset.mem_product.mp hp;have h1:h p.1=r:=(_mF.mp k4).2;have h2:h p.2≠r:=(_mF.mp k5).2;have v:h p.1≠h p.2:=fun eq=>h2 (eq.symm.trans h1);have i:p.1≠p.2:=fun eq=>v (_cA h eq)
   refine ⟨⟨p,⟨i,v⟩⟩,_mF.mpr ⟨_mU _,h1⟩,rfl⟩
 have w:∀ r∈Finset.univ.image h,
   2 * k ≤ #(Finset.univ.filter fun b:B=>h b=r) *
    (Fintype.card B - #(Finset.univ.filter fun b:B=>h b=r)):=by
  intro r hr;obtain ⟨a,_,ha⟩:=_mG.mp hr;obtain ⟨r',hr',n⟩:=Finset.exists_mem_ne ht r;obtain ⟨b,_,hb⟩:=_mG.mp hr';set sr:=#(Finset.univ.filter fun x:B=>h x=r);have o:1 ≤ sr:=_cPs.mpr ⟨a,_mF.mpr ⟨_mU _,ha⟩⟩
  have k1:sr < Fintype.card B:=by
   have k0:(Finset.univ.filter fun x:B=>h x=r) ⊂ Finset.univ:=by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨_sUn _,fun c=>?_⟩
    have g:b∈Finset.univ.filter (fun x:B=>h x=r):=by
     rw [c];exact _mU b
    exact n (hb.symm.trans (_mF.mp g).2)
   simpa [_cUn] using Finset.card_lt_card k0
  have k7:Fintype.card B - 1 ≤ sr * (Fintype.card B - sr):=by
   have h1:1 ≤ Fintype.card B - sr:=by omega
   have h2:(sr - 1) * (Fintype.card B - sr - 1) ≥ 0:=Nat.zero_le _
   have h3:sr * (Fintype.card B - sr) =
     (sr - 1) * (Fintype.card B - sr - 1) + (Fintype.card B - 1):=by
    have k6:sr=(sr - 1) + 1:=by omega
    have k2:Fintype.card B - sr=(Fintype.card B - sr - 1) + 1:=by omega
    have m:(sr - 1) + (Fintype.card B - sr - 1) + 1=Fintype.card B - 1:=by omega
    calc sr * (Fintype.card B - sr)
     _ = ((sr - 1) + 1) * ((Fintype.card B - sr - 1) + 1):=by rw [← k6,← k2]
     _=(sr - 1) * (Fintype.card B - sr - 1) + ((sr - 1) + (Fintype.card B - sr - 1) + 1):=by ring
     _=(sr - 1) * (Fintype.card B - sr - 1) + (Fintype.card B - 1):=by rw [m]
   omega
  omega
 have q:t * (2 * k) ≤ Fintype.card K.Dart:=by
  rw [u]
  calc t * (2 * k)=∑ _r∈Finset.univ.image h,(2 * k):=by simp [t]
   _ ≤ ∑ r∈Finset.univ.image h,
      #(Finset.univ.filter fun b:B=>h b=r) *
       (Fintype.card B - #(Finset.univ.filter fun b:B=>h b=r)) :=
     Finset.sum_le_sum w
 have h2k:2 * (k * (t - 1)) ≤ t * (2 * k):=by
  have:2 * (k * (t - 1))=(t - 1) * (2 * k):=by ring
  rw [this];exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
 rw [Fintype.card_eq_nat_card] at q;rw [h2] at q;omega
theorem qck [Nonempty V] (G:qe V E) (k:ℕ)
  (kr:∀ g:V->V,k * (#(Finset.univ.image g) - 1) ≤ (G.xa g).card)
  (f:qem V E k->qem V E k) :
  k * (#(Finset.univ.image f) - 1) ≤
   (G.qej k ⊓ (⊤:SimpleGraph (qem V E k)).comap f).edgeSet.ncard:=by
 classical
 set P:=Finset.univ.image f;set p:=P.card
 let Bip:SimpleGraph (V ⊕ ↥P):={
  Adj:=fun x y =>
   match x,y with
   | Sum.inl v,Sum.inr r=>∃ b:Bag E k,f (v,b)=r.1
   | Sum.inr r,Sum.inl v=>∃ b:Bag E k,f (v,b)=r.1
   | _,_=>False
  symm:=⟨fun x y h=>by cases x <;> cases y <;> exact h⟩
  loopless:=⟨fun x h=>by cases x <;> exact h⟩
 }
 let Pv:V->Finset (qem V E k):=fun v=>Finset.univ.image (fun b:Bag E k=>f (v,b))
 have m:Bip.edgeSet.ncard=∑ v:V,(Pv v).card:=by
  rw [Set.ncard_eq_toFinset_card']
  have kb:(∑ v:V,(Pv v).card)=(Finset.univ.sigma Pv).card:=by
   rw [Finset.card_sigma]
  rw [kb]
  symm
  refine _cB
   (fun (vr:Σ _:V,qem V E k) hvr =>
    s(Sum.inl vr.1,Sum.inr ⟨vr.2,by
     have k7:=(Finset.mem_sigma.mp hvr).2;obtain ⟨b,_,hb⟩:=_mG.mp k7
     exact _mG.mpr ⟨(vr.1,b),_mU _,hb⟩⟩))
   ?_ ?_ ?_
  .
   intro vr hvr;rw [Set.mem_toFinset];have k7:=(Finset.mem_sigma.mp hvr).2;obtain ⟨b,_,hb⟩:=_mG.mp k7;exact ⟨b,hb⟩
  .
   intro vr1 _ vr2 _ i
   rcases _yI.mp i with ⟨h1,h2⟩ | ⟨h1,_⟩
   .
    have hv:vr1.1=vr2.1:=Sum.inl.inj h1;have hr:vr1.2=vr2.2:=_cA Subtype.val (Sum.inr.inj h2)
    cases vr1;cases vr2;dsimp at hv hr;subst hv;subst hr;rfl
   . simp at h1
  .
   intro s hs;rw [Set.mem_toFinset] at hs
   induction s using Sym2.ind with
   | _ x y =>
    cases x with
    | inl v =>
     cases y with
     | inl _=>exact False.elim hs
     | inr r =>
      obtain ⟨b,hb⟩:=hs
      refine ⟨⟨v,r.1⟩,Finset.mem_sigma.mpr ⟨_mU _,
       _mG.mpr ⟨b,_mU _,hb⟩⟩,?_⟩
      rfl
    | inr r =>
     cases y with
     | inl v =>
      obtain ⟨b,hb⟩:=hs
      refine ⟨⟨v,r.1⟩,Finset.mem_sigma.mpr ⟨_mU _,
       _mG.mpr ⟨b,_mU _,hb⟩⟩,?_⟩
      exact _yS
     | inr _=>exact False.elim hs
 let g₀:V ⊕ ↥P->V ⊕ ↥P:=fun z=>Quot.out (Bip.connectedComponentMk z)
 have t:∀ z,Bip.Reachable z (g₀ z):=fun z =>
  (ConnectedComponent.exact (Quot.out_eq (Bip.connectedComponentMk z))).symm
 have:Nonempty (V ⊕ ↥P):=⟨Sum.inl (Classical.arbitrary V)⟩
 have k6:=NashWilliamsTutte.jz Bip g₀ t;rw [m,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe] at k6;set c:=#(Finset.univ.image g₀)
 have q:∀ z:V ⊕ ↥P,∃ v:V,Bip.Reachable z (Sum.inl v):=by
  intro z
  cases z with
  | inl v=>exact ⟨v,Reachable.refl _⟩
  | inr r =>
   obtain ⟨⟨v,b⟩,_,hvb⟩:=_mG.mp r.2;exact ⟨v,Adj.reachable (show Bip.Adj (Sum.inr r) (Sum.inl v) from ⟨b,hvb⟩)⟩
 let g:V->V:=fun v=>_cCh (q (g₀ (Sum.inl v)))
 have j:∀ v:V,Bip.Reachable (Sum.inl v) (Sum.inl (g v)):=fun v =>
  (t (Sum.inl v)).trans (_cCs (q (g₀ (Sum.inl v))))
 have l:∀ u v:V,g u=g v↔g₀ (Sum.inl u)=g₀ (Sum.inl v):=by
  intro u v;constructor
  .
   intro h
   have hr:Bip.Reachable (Sum.inl u) (Sum.inl v) :=
    (j u).trans (h▸(j v).symm)
   simp only [g₀,ConnectedComponent.sound hr]
  .
   intro h;dsimp only [g];rw [h]
 have k8:#(Finset.univ.image g)=c:=by
  refine _cB
   (fun w hw=>g₀ (Sum.inl (_cCh (_mG.mp hw))))
   ?_ ?_ ?_
  .
   intro w hw;exact _mIm2 _ (_mU _)
  .
   intro w₁ hw₁ w₂ hw₂ i;have h1:=(_cCs (_mG.mp hw₁)).2;have h2:=(_cCs (_mG.mp hw₂)).2;rw [← h1,← h2];exact (l _ _).mpr i
  .
   intro z hz;obtain ⟨x,_,rfl⟩:=_mG.mp hz;obtain ⟨v,hv⟩:=q x;have ki:g v∈Finset.univ.image g:=_mIm2 _ (_mU _)
   refine ⟨g v,ki,?_⟩
   have kf:=(_cCs (_mG.mp ki)).2;have kj:=(l _ _).mp kf;rw [kj];simp only [g₀,ConnectedComponent.sound hv.symm]
 have k5:∀ v:V,1 ≤ (Pv v).card:=fun v =>
  _cPs.mpr ⟨f (v,Sum.inl 0),_mIm2 _ (_mU _)⟩
 have km:(∑ v:V,((Pv v).card - 1)) + Fintype.card V=∑ v:V,(Pv v).card:=by
  have h1:∑ v:V,(((Pv v).card - 1) + 1)=∑ v:V,(Pv v).card :=
   Finset.sum_congr rfl fun v _=>by have:=k5 v;omega
  rw [Finset.sum_add_distrib] at h1;simpa using h1
 have kd:p ≤ (∑ v:V,((Pv v).card - 1)) + c:=by omega
 have kl:1 ≤ c:=_cPs.mpr ⟨g₀ (Sum.inl (Classical.arbitrary V)),
  _mIm2 _ (_mU _)⟩
 set C:=(G.qej k ⊓ (⊤:SimpleGraph (qem V E k)).comap f).edgeSet
 let IntSet:V->Set (Sym2 (qem V E k)):=fun v =>
  Sym2.map (fun b:Bag E k=>(v,b)) ''
   ((⊤:SimpleGraph (Bag E k)) ⊓ (⊤:SimpleGraph (qem V E k)).comap (fun b=>f (v,b))).edgeSet
 let ExtSet:Set (Sym2 (qem V E k)) :=
  (fun e:E=>s(((G.ends e).1,Sum.inr e),((G.ends e).2,Sum.inr e))) ''
   (G.xa g:Set E)
 have k4:∀ v:V,IntSet v ⊆ C:=by
  intro v s hs;obtain ⟨e,he,rfl⟩:=hs
  induction e using Sym2.ind with
  | _ b₁ b₂ =>
   have he':b₁≠b₂/\f (v,b₁)≠f (v,b₂):=he;exact ⟨Or.inl ⟨rfl,he'.1⟩,he'.2⟩
 have k3:ExtSet ⊆ C:=by
  intro s hs;obtain ⟨e,he,rfl⟩:=hs;have kc:g (G.ends e).1≠g (G.ends e).2:=(_mF.mp he).2
  have kk:f ((G.ends e).1,Sum.inr e)≠f ((G.ends e).2,Sum.inr e):=by
   intro kh;apply kc;rw [l];set r:↥P:=⟨f ((G.ends e).1,Sum.inr e),_mIm2 _ (_mU _)⟩;have h1:Bip.Adj (Sum.inl (G.ends e).1) (Sum.inr r):=⟨Sum.inr e,rfl⟩;have h2:Bip.Adj (Sum.inr r) (Sum.inl (G.ends e).2):=⟨Sum.inr e,kh.symm⟩
   simp only [g₀,ConnectedComponent.sound (h1.reachable.trans h2.reachable)]
  exact ⟨Or.inr ⟨e,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩,kk⟩
 have o:Pairwise (Disjoint on IntSet):=by
  intro v₁ v₂ kg;rw [Function.onFun,Set.disjoint_left];intro s kp ko;obtain ⟨e₁,_,rfl⟩:=kp;obtain ⟨e₂,_,i⟩:=ko
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
   induction e₂ using Sym2.ind with
   | _ a₂ b₂ =>
    simp only [Sym2.map_mk] at i
    rcases _yI.mp i with ⟨h1,_⟩ | ⟨h1,_⟩
    . exact kg (_cA Prod.fst h1).symm
    . exact kg (_cA Prod.fst h1).symm
 have k0:∀ v:V,Disjoint (IntSet v) ExtSet:=by
  intro v;rw [Set.disjoint_left];intro s kn kq;obtain ⟨e₁,_,rfl⟩:=kn;obtain ⟨e₂,_,i⟩:=kq
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
   simp only [Sym2.map_mk] at i
   rcases _yI.mp i with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact G.loopless e₂ ((_cA Prod.fst h1).trans (_cA Prod.fst h2).symm)
   . exact G.loopless e₂ ((_cA Prod.fst h1).trans (_cA Prod.fst h2).symm)
 have n:2 * k + 1 ≤ Fintype.card (Bag E k):=by
  simp [Bag]
 have k2:∀ v:V,k * ((Pv v).card - 1) ≤ (IntSet v).ncard:=by
  intro v
  have k9:Function.Injective (Sym2.map (fun b:Bag E k=>(v,b))) :=
   Sym2.map.injective (fun _ _ h=>_cA Prod.snd h)
  rw [Set.ncard_image_of_injective _ k9];exact qd4 k n (fun b=>f (v,b))
 have k1:k * (c - 1) ≤ ExtSet.ncard:=by
  have k9:Function.Injective
    (fun e:E=>s(((G.ends e).1,(Sum.inr e:Bag E k)),((G.ends e).2,Sum.inr e))):=by
   intro e₁ e₂ i
   rcases _yI.mp i with ⟨h1,_⟩ | ⟨h1,_⟩
   . exact Sum.inr.inj (_cA Prod.snd h1)
   . exact Sum.inr.inj (_cA Prod.snd h1)
  rw [Set.ncard_image_of_injective _ k9,Set.ncard_coe_finset];rw [← k8];exact kr g
 have a:Disjoint (⋃ v:V,IntSet v) ExtSet:=by
  rw [Set.disjoint_iUnion_left];exact k0
 have ka:(⋃ v:V,IntSet v)∪ExtSet ⊆ C :=
  Set.union_subset (Set.iUnion_subset k4) k3
 have ke:(∑ v:V,(IntSet v).ncard) + ExtSet.ncard ≤ C.ncard:=by
  have h1:=Set.ncard_le_ncard ka (Set.toFinite _);rw [Set.ncard_union_eq a (Set.toFinite _) (Set.toFinite _)] at h1;have h2:=Set.ncard_iUnion_of_finite (s:=IntSet) (fun _=>Set.toFinite _) o;rw [finsum_eq_sum_of_fintype] at h2;rw [h2] at h1
  exact h1
 calc k * (p - 1)
   ≤ k * ((∑ v:V,((Pv v).card - 1)) + (c - 1)):=by apply Nat.mul_le_mul_left;omega
  _=(∑ v:V,k * ((Pv v).card - 1)) + k * (c - 1):=by
    rw [Nat.mul_add,Finset.mul_sum]
  _ ≤ (∑ v:V,(IntSet v).ncard) + ExtSet.ncard :=
    Nat.add_le_add (Finset.sum_le_sum fun v _=>k2 v) k1
  _ ≤ C.ncard:=ke
theorem qcn [Nonempty V] (G:qe V E) (k:ℕ)
  (kk:∀ g:V->V,k * (#(Finset.univ.image g) - 1) ≤ (G.xa g).card) :
  ∃ F:Fin k->Finset E,
   (∀ i,G.qbg (F i))/\Pairwise fun i j=>Disjoint (F i) (F j):=by
 classical
 have:Nonempty (qem V E k):=⟨(Classical.arbitrary V,Sum.inl 0)⟩
 obtain ⟨T,hT,k2⟩ :=
  (NashWilliamsTutte.qex (G.qej k) k).mpr (qck G k kk)
 let S:Fin k->Finset E:=fun i =>
  Finset.univ.filter fun e=>(T i).Adj ((G.ends e).1,Sum.inr e) ((G.ends e).2,Sum.inr e)
 have k1:Pairwise fun i j=>Disjoint (S i) (S j):=by
  intro i j k6;rw [_dL];intro e kg ki
  have h1:(T i).Adj ((G.ends e).1,Sum.inr e) ((G.ends e).2,Sum.inr e) :=
   (_mF.mp kg).2
  have h2:(T j).Adj ((G.ends e).1,Sum.inr e) ((G.ends e).2,Sum.inr e) :=
   (_mF.mp ki).2
  exact NashWilliamsTutte.qak.mp (k2 k6) _ _ h1 h2
 have k0:∀ i,(G.qh (S i)).Connected:=by
  intro i
  refine Connected.mk fun u v=>?_
  have k5:=(hT i).2.connected.preconnected (u,Sum.inl 0) (v,Sum.inl 0)
  exact NashWilliamsTutte.jg Prod.fst (fun p q kb=>by
   have ke:=(hT i).1 kb
   rcases ke with ⟨hpq1,_⟩ | ⟨e,hp2,hq2,l⟩
   . rw [hpq1]
   .
    have k7:e∈S i:=by
     refine _mF.mpr ⟨_mU _,?_⟩
     rcases l with ⟨hp1,hq1⟩ | ⟨hp1,hq1⟩
     .
      have hp:p=((G.ends e).1,Sum.inr e):=Prod.ext hp1 hp2;have hq:q=((G.ends e).2,Sum.inr e):=Prod.ext hq1 hq2;rwa [← hp,← hq]
     .
      have hp:p=((G.ends e).2,Sum.inr e):=Prod.ext hp1 hp2;have hq:q=((G.ends e).1,Sum.inr e):=Prod.ext hq1 hq2;exact (hp▸hq▸kb).symm
    exact Adj.reachable ⟨e,k7,by rcases l with ⟨h1,h2⟩ | ⟨h1,h2⟩;exact Or.inl ⟨h1.symm,h2.symm⟩;exact Or.inr ⟨h2.symm,h1.symm⟩⟩)
   k5
 have n:∀ i,∃ Fi:Finset E,Fi ⊆ S i/\G.qbg Fi:=by
  intro i
  obtain ⟨T',kj,t⟩ :=
   exists_maximal_isAcyclic_of_le_isAcyclic (bot_le:(⊥:SimpleGraph V) ≤ G.qh (S i)) isAcyclic_bot
  have y:T'.IsTree:=by
   refine ⟨?_,t.1.2⟩
   refine Connected.mk fun u v=>?_
   refine NashWilliamsTutte.jg id (fun a b k4=>?_) ((k0 i).preconnected u v)
   by_contra kd
   have kh:(T' ⊔ edge a b).IsAcyclic:=t.1.2.sup_edge_of_not_reachable kd
   have kf:T' ⊔ edge a b ≤ G.qh (S i) :=
    sup_le t.1.1 ((edge_le_iff _).mpr (Or.inr k4))
   have k8:=t.2 ⟨kf,kh⟩ le_sup_left;exact kd (Adj.reachable (k8 (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,k4.ne⟩))))
  have h:∀ s:Sym2 V,s∈T'.edgeSet->∃ e∈S i,s((G.ends e).1,(G.ends e).2)=s:=by
   intro s hs
   induction s using Sym2.ind with
   | _ a b =>
    obtain ⟨e,k7,l⟩:=t.1.1 hs
    refine ⟨e,k7,?_⟩
    rcases l with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . rw [h1,h2]
    . rw [h1,h2,_yS]
  let w:{ s:Sym2 V // s∈T'.edgeSet.toFinset }->E:=fun s =>
   _cCh (h s.1 (Set.mem_toFinset.mp s.2))
  have f:∀ s,w s∈S i:=fun s =>
   (_cCs (h s.1 (Set.mem_toFinset.mp s.2))).1
  have r:∀ s,s((G.ends (w s)).1,(G.ends (w s)).2)=s.1:=fun s =>
   (_cCs (h s.1 (Set.mem_toFinset.mp s.2))).2
  let Fi:Finset E:=T'.edgeSet.toFinset.attach.image w
  have o:Fi ⊆ S i:=by
   intro e he;obtain ⟨s,_,rfl⟩:=_mG.mp he;exact f s
  have x:G.qh Fi=T':=by
   ext a b;constructor
   .
    rintro ⟨e,ka,l⟩;obtain ⟨s,_,rfl⟩:=_mG.mp ka;have k9:=r s
    have kc:s.1=s(a,b):=by
     rw [← k9]
     rcases l with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rw [h1,h2]
     . rw [h1,h2,_yS]
    have k3:s(a,b)∈T'.edgeSet:=kc▸Set.mem_toFinset.mp s.2;exact k3
   .
    intro k4
    let s:{ s:Sym2 V // s∈T'.edgeSet.toFinset } :=
     ⟨s(a,b),Set.mem_toFinset.mpr k4⟩
    refine ⟨w s,_mG.mpr ⟨s,Finset.mem_attach _ _,rfl⟩,?_⟩
    exact _yI.mp (r s)
  have m:Fi.card=Fintype.card V - 1:=by
   have c:Function.Injective w:=by
    intro s1 s2 k8;apply _sE;rw [← r s1,← r s2,k8]
   have hc1:Fi.card=T'.edgeSet.ncard:=by
    rw [_cIi _ c,Finset.card_attach,
     ← Set.ncard_eq_toFinset_card']
   have hc2:=(isTree_iff_connected_and_card.mp y).2;rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at hc2;omega
  exact ⟨Fi,o,x.symm▸y,m⟩
 choose F hFsub hFtree using n
 refine ⟨F,hFtree,fun i j k6=>(k1 k6).mono (hFsub i) (hFsub j)⟩
theorem qdh (T:SimpleGraph V) (hT:T.IsTree)
  (O:Finset V) (hO:Even O.card) :
  ∃ P:SimpleGraph V,P ≤ T/\P.IsAcyclic /\
   ∀ v:V,Odd (P.neighborSet v).ncard↔v∈O:=by
 classical
 let r:V->V->Finset V:=fun u v =>
  Finset.univ.filter fun x=>(T.deleteEdges {s(u,v)}).Reachable u x
 have kf:∀ u v:V,T.Adj u v ->
   Disjoint (r u v) (r v u)/\r u v∪r v u=Finset.univ:=by
  intro u v m
  have ks:¬ (T.deleteEdges {s(u,v)}).Reachable u v:=by
   have hp:(Walk.cons m Walk.nil).IsPath:=by simp [Walk.cons_isPath_iff,m.ne]
   exact NashWilliamsTutte.zb hT.isAcyclic
    (Walk.cons m Walk.nil) hp (by simp)
  constructor
  .
   rw [_dL];intro x kz k4;have h1:(T.deleteEdges {s(u,v)}).Reachable u x:=(_mF.mp kz).2;have h2:(T.deleteEdges {s(v,u)}).Reachable v x:=(_mF.mp k4).2
   have h2':(T.deleteEdges {s(u,v)}).Reachable v x:=by simpa [_yS] using h2
   exact ks (h1.trans h2'.symm)
  .
   ext x;simp only [_mUn,_mU,iff_true,r,_mF,true_and];obtain ⟨w⟩:=hT.connected.preconnected u x;set p:=w.bypass;have t:p.IsPath:=w.bypass_isPath
   by_cases he:s(u,v)∈p.edges
   .
    right
    cases hp:p with
    | nil=>rw [hp] at he;simp at he
    | cons hadj tail =>
     rename_i a
     rw [hp] at t he
     have kx:a=v:=by
      by_cases k2:s(u,v)=s(u,a)
      .
       rcases _yI.mp k2 with ⟨_,rfl⟩ | ⟨hua,_⟩
       . rfl
       . exact False.elim (hadj.ne hua)
      .
       exfalso
       have ko:s(u,v)∈tail.edges:=by
        simp only [Walk.edges_cons,List.mem_cons] at he;exact he.resolve_left (fun h=>k2 h)
       have i:u∈tail.support:=Walk.fst_mem_support_of_mem_edges tail ko;exact ((Walk.cons_isPath_iff _ _).mp t).2 i
     subst a
     refine ⟨tail.transfer (T.deleteEdges {s(v,u)}) fun e he'=>?_⟩
     rw [edgeSet_deleteEdges]
     refine ⟨tail.edges_subset_edgeSet he',fun f=>?_⟩
     rw [Set.mem_singleton_iff] at f;have h1:s(v,u)∈tail.edges:=f▸he';have i:u∈tail.support:=Walk.snd_mem_support_of_mem_edges tail h1;exact ((Walk.cons_isPath_iff _ _).mp t).2 i
   .
    left
    refine ⟨p.transfer (T.deleteEdges {s(u,v)}) fun e he'=>?_⟩
    rw [edgeSet_deleteEdges];exact ⟨p.edges_subset_edgeSet he',fun h=>he (Set.mem_singleton_iff.mp h▸he')⟩
 have y:∀ u v:V,T.Adj u v ->
   (Odd (O∩r u v).card↔Odd (O∩r v u).card):=by
  intro u v m;obtain ⟨hd,hu⟩:=kf u v m
  have kq:Disjoint (O∩r u v) (O∩r v u) :=
   hd.mono _iSr _iSr
  have kd:(O∩r u v)∪(O∩r v u)=O:=by
   rw [← Finset.inter_union_distrib_left,hu,Finset.inter_univ]
  have kn:=_cA Finset.card kd;rw [_cU kq] at kn;rw [Nat.even_iff] at hO;simp only [Nat.odd_iff];omega
 let P:SimpleGraph V:={
  Adj:=fun u v=>T.Adj u v/\Odd (O∩r u v).card
  symm:=⟨fun u v ⟨m,n⟩=>⟨m.symm,(y u v m).mp n⟩⟩
  loopless:=⟨fun u ⟨huu,_⟩=>T.ne_of_adj huu rfl⟩
 }
 have kh:P ≤ T:=fun _ _ h=>h.1
 refine ⟨P,kh,hT.isAcyclic.anti kh,?_⟩
 intro v;let Nv:Finset V:=Finset.univ.filter fun w=>T.Adj v w
 have k3:Set.PairwiseDisjoint (Nv:Set V) (fun w=>r w v):=by
  intro w₁ k w₂ j kk;dsimp only [Function.onFun];rw [_dL];intro x km kp;have h1:(T.deleteEdges {s(w₁,v)}).Reachable w₁ x:=(_mF.mp km).2;have h2:(T.deleteEdges {s(w₂,v)}).Reachable w₂ x:=(_mF.mp kp).2
  have k8:∀ w∈Nv,¬ (T.deleteEdges {s(w,v)}).Reachable w v:=by
   intro w hw;have b:T.Adj v w:=(_mF.mp hw).2
   have hp:(Walk.cons b.symm Walk.nil).IsPath:=by simp [Walk.cons_isPath_iff,b.ne.symm]
   exact NashWilliamsTutte.zb hT.isAcyclic
    (Walk.cons b.symm Walk.nil) hp (by simp)
  have ki:T.Adj v w₁:=(_mF.mp k).2;have kj:T.Adj v w₂:=(_mF.mp j).2;obtain ⟨q₁⟩:=h1;obtain ⟨q₂⟩:=h2;have kc:v∉q₁.support:=fun hv=>k8 w₁ k ⟨q₁.takeUntil v hv⟩;have k7:v∉q₂.support:=fun hv=>k8 w₂ j ⟨q₂.takeUntil v hv⟩
  let q:T.Walk w₁ w₂:=(q₁.mapLe (deleteEdges_le _)).append (q₂.reverse.mapLe (deleteEdges_le _))
  have kg:v∉q.support:=by
   intro hv;rw [Walk.support_append] at hv
   rcases List.mem_append.mp hv with h | h
   . exact kc (by simpa using h)
   . exact k7 (by simpa using List.mem_of_mem_tail h)
  have ke:(Walk.cons ki.symm (Walk.cons kj Walk.nil)).IsPath:=by
   simp [Walk.cons_isPath_iff,ki.ne.symm,kj.ne,kk]
  have kr:=(hT.isAcyclic.subsingleton_path w₁ w₂).elim
   ⟨q.bypass,q.bypass_isPath⟩ ⟨_,ke⟩
  simp only [Subtype.mk.injEq] at kr
  have kl:v∈q.bypass.support:=by rw [kr];simp
  exact kg (Walk.support_bypass_subset_support q kl)
 have k0:insert v (Nv.biUnion fun w=>r w v)=Finset.univ:=by
  ext x;simp only [_mI,Finset.mem_biUnion,_mU,iff_true]
  by_cases k4:x=v
  . exact Or.inl k4
  .
   right;obtain ⟨p⟩:=hT.connected.preconnected v x;set q:=p.bypass;have l:q.IsPath:=p.bypass_isPath
   cases hq:q with
   | nil=>exact False.elim (k4 rfl)
   | cons hadj tail =>
    rename_i w
    rw [hq] at l
    refine ⟨w,_mF.mpr ⟨_mU _,hadj⟩,?_⟩
    refine _mF.mpr ⟨_mU _,?_⟩
    refine ⟨tail.transfer (T.deleteEdges {s(w,v)}) fun e he=>?_⟩
    rw [edgeSet_deleteEdges]
    refine ⟨tail.edges_subset_edgeSet he,fun f=>?_⟩
    rw [Set.mem_singleton_iff] at f;have kb:v∈tail.support:=Walk.snd_mem_support_of_mem_edges tail (f▸he);exact ((Walk.cons_isPath_iff _ _).mp l).2 kb
 have c:v∉Nv.biUnion fun w=>r w v:=by
  intro k2;obtain ⟨w,hw,o⟩:=Finset.mem_biUnion.mp k2;have b:T.Adj v w:=(_mF.mp hw).2
  have hp:(Walk.cons b.symm Walk.nil).IsPath:=by simp [Walk.cons_isPath_iff,b.ne.symm]
  exact NashWilliamsTutte.zb hT.isAcyclic
   (Walk.cons b.symm Walk.nil) hp (by simp) (_mF.mp o).2
 have k1:(O∩{v}).card + ∑ w∈Nv,(O∩r w v).card=O.card:=by
  have h1:(O∩{v})∪(Nv.biUnion fun w=>O∩r w v)=O:=by
   have ku:(Nv.biUnion fun w=>O∩r w v)=O∩(Nv.biUnion fun w=>r w v):=by
    ext x;simp only [Finset.mem_biUnion,_mN];exact ⟨fun ⟨a,ha,hxO,hxa⟩=>⟨hxO,a,ha,hxa⟩,fun ⟨hxO,a,ha,hxa⟩=>⟨a,ha,hxO,hxa⟩⟩
   rw [ku,← Finset.inter_union_distrib_left]
   have kw:({v}:Finset V)∪(Nv.biUnion fun w=>r w v)=Finset.univ:=by
    rw [← Finset.insert_eq];exact k0
   rw [kw,Finset.inter_univ]
  have ky:Disjoint (O∩{v}) (Nv.biUnion fun w=>O∩r w v):=by
   rw [_dL];intro x km kp;have k4:x=v:=_mS.mp (_mN.mp km).2;subst k4;obtain ⟨w,hw,kv⟩:=Finset.mem_biUnion.mp kp;exact c (Finset.mem_biUnion.mpr ⟨w,hw,(_mN.mp kv).2⟩)
  have kt:Set.PairwiseDisjoint (Nv:Set V) (fun w=>O∩r w v):=fun w₁ k w₂ j kk =>
   (k3 k j kk).mono _iSr _iSr
  have hc:=_cA Finset.card h1;rw [_cU ky,Finset.card_biUnion kt] at hc;exact hc
 have ka:(P.neighborSet v).toFinset=Nv.filter fun w=>Odd (O∩r w v).card:=by
  ext w;simp only [Set.mem_toFinset,mem_neighborSet,_mF,_mU,true_and,Nv,P];constructor
  . rintro ⟨b,n⟩;exact ⟨b,(y v w b).mp n⟩
  . rintro ⟨b,n⟩;exact ⟨b,(y v w b).mpr n⟩
 have k6:∀ (S:Finset V) (g:V->ℕ),
   Odd (∑ w∈S,g w)↔Odd (S.filter fun w=>Odd (g w)).card:=by
  intro S g
  induction S using Finset.induction with
  | empty=>simp
  | @insert a s has ih =>
   rw [Finset.sum_insert has,Finset.filter_insert]
   by_cases ha:Odd (g a)
   .
    rw [if_pos ha,_cI (by simp [has])]
    simp only [Nat.odd_iff] at ha ih ⊢;omega
   .
    rw [if_neg ha];simp only [Nat.odd_iff] at ha ih ⊢;omega
 rw [Set.ncard_eq_toFinset_card',ka,← k6]
 have k9:(O∩{v}).card=if v∈O then 1 else 0:=by
  by_cases k5:v∈O
  .
   have:O∩{v}={v}:=by ext x;simp [k5]
   rw [if_pos k5,this,_cS]
  .
   have:O∩{v}=∅:=by ext x;simp [k5]
   rw [if_neg k5,this,_cE]
 rw [k9] at k1;rw [Nat.even_iff] at hO
 by_cases k5:v∈O <;> simp [k5,Nat.odd_iff] at k1 ⊢ <;> omega
def zw (G:qe V E):Prop :=
 ∀ U:Finset V,U.Nonempty->U≠Finset.univ->3 ≤ (G.qc U).card
omit [DecidableEq E] in
lemma qas {G:qe V E} (u:G.zw) :
  G.j3:=by
 intro U h1
 have t:U.Nonempty:=by
  by_contra p
  rw [Finset.not_nonempty_iff_eq_empty] at p;subst p
  have:G.qc ∅=∅:=by ext e;simp [qd]
  rw [this,_cE] at h1;omega
 have q:U≠Finset.univ:=by
  intro r;subst r
  have:G.qc Finset.univ=∅:=by ext e;simp [qd]
  rw [this,_cE] at h1;omega
 have:=u U t q
 omega
def qv (G:qe V E) (M:Finset E) (F:Finset E) :
  SimpleGraph (G.qh Mᶜ).ConnectedComponent :=
 let q:=(G.qh Mᶜ).connectedComponentMk
 {
  Adj:=fun c₁ c2 =>
   c₁≠c2/\∃ e∈F,(q (G.ends e).1=c₁/\q (G.ends e).2=c2) \/
    (q (G.ends e).1=c2/\q (G.ends e).2=c₁)
  symm:=⟨fun _ _ ⟨hne,e,he,h⟩=>⟨hne.symm,e,he,h.symm⟩⟩
  loopless:=⟨fun _ ⟨hne,_⟩=>hne rfl⟩ }
def q7 (G:qe V E) (M:Finset E)
  (c:(G.qh Mᶜ).ConnectedComponent):Set E :=
 {
  e:E | ((G.ends e).1∈c.supp/\(G.ends e).2∉c.supp) \/
      ((G.ends e).1∉c.supp/\(G.ends e).2∈c.supp) }
lemma qbg.injOn_ends {G:qe V E} {F:Finset E} [Nonempty V]
  (hF:G.qbg F) :
  Set.InjOn (fun e:E=>s((G.ends e).1,(G.ends e).2)) (F:Set E):=by
 classical
 set T:=G.qh F
 have t:F.image (fun e:E=>s((G.ends e).1,(G.ends e).2))=T.edgeSet.toFinset:=by
  ext s;simp only [_mG,Set.mem_toFinset]
  induction s using Sym2.ind with
  | _ u v =>
   constructor
   .
    rintro ⟨e,r,x⟩;exact ⟨e,r,_yI.mp x⟩
   .
    rintro ⟨e,r,y⟩
    refine ⟨e,r,?_⟩
    rcases y with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . rw [h1,h2]
    . rw [h1,h2,_yS]
 have p:(F.image (fun e:E=>s((G.ends e).1,(G.ends e).2))).card=F.card:=by
  rw [t,← Set.ncard_eq_toFinset_card'];have q:=(isTree_iff_connected_and_card.mp hF.1).2;rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at q;change T.edgeSet.ncard + 1=Fintype.card V at q;have a:=hF.2
  have w:1 ≤ Fintype.card V:=Fintype.card_pos;omega
 exact Finset.injOn_of_card_image_eq p
structure jp (G:qe V E) (e0:E) where
 M:Finset E
 T1:Finset E
 T2:Finset E
 S1:Finset E
 S2:Finset E
 hM_pm:G.IsPerfectMatching M
 he0_M:e0∈M
 hT1_sub:T1 ⊆ S1
 hT2_sub:T2 ⊆ S2
 hS1_M:S1 ⊆ M
 hS2_M:S2 ⊆ M
 hdisj12:Disjoint S1 T2
 hdisj21:Disjoint S2 T1
 he0_S1:e0∉S1
 he0_S2:e0∉S2
 hS1_nl:∀ e∈S1,(G.qh Mᶜ).connectedComponentMk (G.ends e).1 ≠
  (G.qh Mᶜ).connectedComponentMk (G.ends e).2
 hS2_nl:∀ e∈S2,(G.qh Mᶜ).connectedComponentMk (G.ends e).1 ≠
  (G.qh Mᶜ).connectedComponentMk (G.ends e).2
 hS1_inj:Set.InjOn (fun e=>s((G.qh Mᶜ).connectedComponentMk (G.ends e).1,
  (G.qh Mᶜ).connectedComponentMk (G.ends e).2)) (S1:Set E)
 hS2_inj:Set.InjOn (fun e=>s((G.qh Mᶜ).connectedComponentMk (G.ends e).1,
  (G.qh Mᶜ).connectedComponentMk (G.ends e).2)) (S2:Set E)
 hS1_ac:(G.qv M S1).IsAcyclic
 hS2_ac:(G.qv M S2).IsAcyclic
 hS1_reach:(G.qv M S1).Reachable
  ((G.qh Mᶜ).connectedComponentMk (G.ends e0).1)
  ((G.qh Mᶜ).connectedComponentMk (G.ends e0).2)
 hS2_reach:(G.qv M S2).Reachable
  ((G.qh Mᶜ).connectedComponentMk (G.ends e0).1)
  ((G.qh Mᶜ).connectedComponentMk (G.ends e0).2)
 hT1_odd:∀ c:(G.qh Mᶜ).ConnectedComponent,
  Odd ((T1:Set E)∩G.q7 M c).ncard↔Odd c.supp.ncard
 hT2_odd:∀ c:(G.qh Mᶜ).ConnectedComponent,
  Odd ((T2:Set E)∩G.q7 M c).ncard↔Odd c.supp.ncard
def jp.swap {G:qe V E} {e0:E}
  (D:jp G e0):jp G e0 where
 M:=D.M;T1:=D.T2;T2:=D.T1;S1:=D.S2;S2:=D.S1
 hM_pm:=D.hM_pm;he0_M:=D.he0_M
 hT1_sub:=D.hT2_sub;hT2_sub:=D.hT1_sub
 hS1_M:=D.hS2_M;hS2_M:=D.hS1_M
 hdisj12:=D.hdisj21;hdisj21:=D.hdisj12
 he0_S1:=D.he0_S2;he0_S2:=D.he0_S1
 hS1_nl:=D.hS2_nl;hS2_nl:=D.hS1_nl
 hS1_inj:=D.hS2_inj;hS2_inj:=D.hS1_inj
 hS1_ac:=D.hS2_ac;hS2_ac:=D.hS1_ac
 hS1_reach:=D.hS2_reach;hS2_reach:=D.hS1_reach
 hT1_odd:=D.hT2_odd;hT2_odd:=D.hT1_odd
theorem xv {G:qe V E}
  (vq:G.q4) (vr:G.zw) (e0:E) :
  Nonempty (jp G e0):=by
 classical
 have ko:G.j3:=qas vr;obtain ⟨M,hM_pm,he0_M,kl⟩:=qc9 vq ko e0;set Gc:=G.qh Mᶜ;set q:V->Gc.ConnectedComponent:=Gc.connectedComponentMk
 have k5:Function.Surjective q:=fun c =>
  c.nonempty_supp.imp fun v hv=>(ConnectedComponent.mem_supp_iff _ _).mp hv
 have:Nonempty V:=⟨(G.ends e0).1⟩
 have:Nonempty Gc.ConnectedComponent:=⟨q (G.ends e0).1⟩
 have k0:∀ e:E,e∉M->q (G.ends e).1=q (G.ends e).2:=by
  intro e v6
  have y:Gc.Adj (G.ends e).1 (G.ends e).2 :=
   ⟨e,_mC.mpr v6,Or.inl ⟨rfl,rfl⟩⟩
  exact ConnectedComponent.sound y.reachable
 let E_del:={ e:E // e∈M/\e≠e0/\q (G.ends e).1≠q (G.ends e).2 }
 let H_del:qe Gc.ConnectedComponent E_del:={
  ends:=fun e=>(q (G.ends e.1).1,q (G.ends e.1).2)
  loopless:=fun e=>e.2.2.2
 }
 have vb:∀ S:Finset Gc.ConnectedComponent,
   S.Nonempty->S≠Finset.univ ->
   4 ≤ (G.qc (Finset.univ.filter fun v=>q v∈S)).card:=by
  intro S vg ky;let U:Finset V:=Finset.univ.filter fun v=>q v∈S
  have va:U.Nonempty:=by
   obtain ⟨c,hc⟩:=vg;obtain ⟨v,rfl⟩:=k5 c;exact ⟨v,_mF.mpr ⟨_mU _,hc⟩⟩
  have kw:U≠Finset.univ:=by
   intro k6;apply ky;ext c;simp only [_mU,iff_true];obtain ⟨v,rfl⟩:=k5 c
   have hv:v∈U:=by rw [k6];exact _mU v
   exact (_mF.mp hv).2
  have vn:3 ≤ (G.qc U).card:=vr U va kw
  have v5:G.qc U ⊆ M:=by
   intro e he
   by_contra k8
   have vh:=k0 e k8;rw [qd] at he;simp only [U,_mF,_mU,true_and,vh] at he;tauto
  have vo:(G.qc U).card≠3:=by
   intro h3;have h1:=kl U h3;have kv:M∩G.qc U=G.qc U:=Finset.inter_eq_right.mpr v5;rw [kv,h3] at h1;omega
  change 4 ≤ (G.qc U).card;omega
 have vc:∀ g:Gc.ConnectedComponent->Gc.ConnectedComponent,
   2 * (#(Finset.univ.image g) - 1) ≤ (H_del.xa g).card:=by
  intro g;set P:=Finset.univ.image g;set p:=P.card
  by_cases hp:p ≤ 1
  . simp [Nat.sub_eq_zero_of_le hp]
  push Not at hp;let CrossG:Finset E:=Finset.univ.filter fun e=>g (q (G.ends e).1)≠g (q (G.ends e).2)
  have vf :
    ∑ r∈P,(G.qc (Finset.univ.filter fun v=>g (q v)=r)).card=2 * CrossG.card:=by
   have h1:∀ e:E,
     (P.filter fun r=>e∈G.qc (Finset.univ.filter fun v=>g (q v)=r)).card =
      if e∈CrossG then 2 else 0:=by
    intro e
    by_cases t:g (q (G.ends e).1)≠g (q (G.ends e).2)
    .
     have ke:e∈CrossG:=_mF.mpr ⟨_mU _,t⟩;rw [if_pos ke]
     have k:(P.filter fun r =>
       e∈G.qc (Finset.univ.filter fun v=>g (q v)=r)) =
       {g (q (G.ends e).1),g (q (G.ends e).2)}:=by
      ext r
      simp only [_mF,qd,_mU,true_and,
       _mI,_mS]
      constructor
      .
       rintro ⟨_,⟨h1,_⟩ | ⟨_,h2⟩⟩
       . exact Or.inl h1.symm
       . exact Or.inr h2.symm
      .
       rintro (rfl | rfl)
       . exact ⟨_mIm2 _ (_mU _),Or.inl ⟨rfl,Ne.symm t⟩⟩
       . exact ⟨_mIm2 _ (_mU _),Or.inr ⟨t,rfl⟩⟩
     rw [k,_cP t]
    .
     push Not at t
     rw [if_neg (by simp [CrossG,t])]
     rw [_c0,Finset.filter_eq_empty_iff];intro r _;simp only [qd,_mF,_mU,true_and,t];tauto
   calc ∑ r∈P,(G.qc (Finset.univ.filter fun v=>g (q v)=r)).card
    _ = ∑ r∈P,∑ e:E,
       if e∈G.qc (Finset.univ.filter fun v=>g (q v)=r) then 1 else 0:=by
      apply Finset.sum_congr rfl;intro r _;rw [Finset.card_eq_sum_ones,← Finset.sum_filter];simp
    _=∑ e:E,∑ r∈P,
       if e∈G.qc (Finset.univ.filter fun v=>g (q v)=r) then 1 else 0 :=
      Finset.sum_comm
    _=∑ e:E,(P.filter fun r =>
       e∈G.qc (Finset.univ.filter fun v=>g (q v)=r)).card:=by
      apply Finset.sum_congr rfl;intro e _;rw [Finset.card_filter]
    _=∑ e:E,if e∈CrossG then 2 else 0:=by
      apply Finset.sum_congr rfl;intro e _;exact h1 e
    _=2 * CrossG.card:=by simp [Nat.mul_comm]
  have h4p:4 * p ≤ ∑ r∈P,(G.qc (Finset.univ.filter fun v=>g (q v)=r)).card:=by
   calc 4 * p=∑ _r∈P,4:=by simp [p,Nat.mul_comm]
    _ ≤ ∑ r∈P,(G.qc (Finset.univ.filter fun v=>g (q v)=r)).card:=by
      apply Finset.sum_le_sum;intro r hr;let Sr:Finset Gc.ConnectedComponent:=Finset.univ.filter fun c=>g c=r
      have ku:Sr.Nonempty:=by
       obtain ⟨c,_,hc⟩:=_mG.mp hr;exact ⟨c,_mF.mpr ⟨_mU _,hc⟩⟩
      have kg:Sr≠Finset.univ:=by
       obtain ⟨r',hr',vd⟩:=Finset.exists_mem_ne hp r;obtain ⟨c',_,hc'⟩:=_mG.mp hr';intro k6
       have kz:c'∈Sr:=by rw [k6];exact _mU c'
       exact vd (hc'.symm.trans (_mF.mp kz).2)
      have vj:(Finset.univ.filter fun v=>q v∈Sr) =
        (Finset.univ.filter fun v=>g (q v)=r):=by
       ext v;simp [Sr]
      rw [← vj];exact vb Sr ku kg
  have vp:(CrossG.erase e0).card=(H_del.xa g).card:=by
   symm
   refine _cB (fun e _=>e.1) ?_ ?_ ?_
   .
    intro e he;have t:g (q (G.ends e.1).1)≠g (q (G.ends e.1).2):=(_mF.mp he).2;exact _mE.mpr ⟨e.2.2.1,_mF.mpr ⟨_mU _,t⟩⟩
   . intro e₁ _ e₂ _ h;exact _sE h
   .
    intro e he;obtain ⟨ve,hcross'⟩:=_mE.mp he;have t:g (q (G.ends e).1)≠g (q (G.ends e).2):=(_mF.mp hcross').2;have v1:q (G.ends e).1≠q (G.ends e).2:=fun h=>t (_cA g h)
    have v6:e∈M:=by
     by_contra k8
     exact v1 (k0 e k8)
    exact ⟨⟨e,v6,ve,v1⟩,_mF.mpr ⟨_mU _,t⟩,rfl⟩
  have vk:CrossG.card - 1 ≤ (CrossG.erase e0).card:=by
   by_cases ke:e0∈CrossG
   . have:=Finset.card_erase_add_one ke;omega
   . rw [Finset.erase_eq_of_notMem ke];omega
  omega
 obtain ⟨S,a,kx⟩:=qcn H_del 2 vc
 let w:Finset Gc.ConnectedComponent :=
  Finset.univ.filter fun c=>Odd c.supp.ncard
 have ka:Even w.card:=by
  have h1:=SimpleGraph.odd_ncard_oddComponents (G:=Gc);have h2:Even (Fintype.card V):=qb1 vq
  have kf:w.card=Gc.oddComponents.ncard:=by
   rw [Set.ncard_eq_toFinset_card'];congr 1;ext c
   simp only [w,_mF,_mU,true_and,Set.mem_toFinset,
    SimpleGraph.oddComponents,Set.mem_ofPred_eq]
  rw [Nat.card_eq_fintype_card] at h1;rw [← kf] at h1;rw [Nat.even_iff] at h2 ⊢;simp only [Nat.odd_iff] at h1;omega
 have b:∀ i:Fin 2,
   ∃ Ti:Finset E,
    Ti ⊆ (S i).image Subtype.val /\
    (G.qv M Ti).IsAcyclic /\
    (∀ c:Gc.ConnectedComponent,
     Odd ((Ti:Set E)∩G.q7 M c).ncard↔Odd c.supp.ncard):=by
  intro i
  obtain ⟨Pi,kd,ki,kq⟩ :=
   qdh (H_del.qh (S i)) (a i).1 w ka
  let Ti_sub:Finset E_del:=(S i).filter fun e=>Pi.Adj (H_del.ends e).1 (H_del.ends e).2;let Ti:Finset E:=Ti_sub.image Subtype.val
  have kt:Ti ⊆ (S i).image Subtype.val :=
   Finset.image_subset_image (Finset.filter_subset _ _)
  have kh:G.qv M Ti=Pi:=by
   ext c₁ c2;constructor
   .
    rintro ⟨_,e,kr,f⟩;obtain ⟨e',k3,rfl⟩:=_mG.mp kr;have y:Pi.Adj (q (G.ends e'.1).1) (q (G.ends e'.1).2):=(_mF.mp k3).2
    change (q (G.ends e'.1).1=c₁/\q (G.ends e'.1).2=c2) \/
       (q (G.ends e'.1).1=c2/\q (G.ends e'.1).2=c₁) at f
    rcases f with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . rwa [h1,h2] at y
    . rw [h1,h2] at y;exact y.symm
   .
    intro y;have kb:(H_del.qh (S i)).Adj c₁ c2:=kd y;obtain ⟨e',n,f⟩:=kb
    have k7:Pi.Adj (H_del.ends e').1 (H_del.ends e').2:=by
     rcases f with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rwa [h1,h2]
     . rw [h1,h2];exact y.symm
    refine ⟨Pi.ne_of_adj y,e'.1,
     _mG.mpr ⟨e',_mF.mpr ⟨n,k7⟩,rfl⟩,f⟩
  refine ⟨Ti,kt,kh.symm▸ki,?_⟩
  intro c;have vi:=(a i).injOn_ends
  have kk:((Ti:Set E)∩G.q7 M c).ncard=(Pi.neighborSet c).ncard:=by
   rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card']
   refine _cB
    (fun e _=>if q (G.ends e).1=c then q (G.ends e).2 else q (G.ends e).1)
    ?_ ?_ ?_
   .
    intro e he;rw [Set.mem_toFinset] at he;obtain ⟨kr,k9⟩:=he;obtain ⟨e',k3,rfl⟩:=_mG.mp kr;have y:Pi.Adj (q (G.ends e'.1).1) (q (G.ends e'.1).2):=(_mF.mp k3).2
    have hecut':(q (G.ends e'.1).1=c/\q (G.ends e'.1).2≠c) \/
      (q (G.ends e'.1).1≠c/\q (G.ends e'.1).2=c):=by
     simpa only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff,q,Gc] using k9
    rw [Set.mem_toFinset,mem_neighborSet];split_ifs with h1
    . rwa [h1] at y
    .
     rcases hecut' with ⟨h1',_⟩ | ⟨_,h2'⟩
     . exact False.elim (h1 h1')
     . rw [h2'] at y;exact y.symm
   .
    intro e₁ k2 e₂ k4 k;rw [Set.mem_toFinset] at k2 k4;obtain ⟨v7,l⟩:=k2;obtain ⟨v4,m⟩:=k4;obtain ⟨e1',kp,rfl⟩:=_mG.mp v7;obtain ⟨e2',kj,rfl⟩:=_mG.mp v4;have o:e1'∈S i:=(_mF.mp kp).1;have k1:e2'∈S i:=(_mF.mp kj).1
    have he1cut':(q (G.ends e1'.1).1=c/\q (G.ends e1'.1).2≠c) \/
      (q (G.ends e1'.1).1≠c/\q (G.ends e1'.1).2=c):=by
     simpa only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff,q,Gc] using l
    have he2cut':(q (G.ends e2'.1).1=c/\q (G.ends e2'.1).2≠c) \/
      (q (G.ends e2'.1).1≠c/\q (G.ends e2'.1).2=c):=by
     simpa only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff,q,Gc] using m
    have ks:s((H_del.ends e1').1,(H_del.ends e1').2) =
      s((H_del.ends e2').1,(H_del.ends e2').2):=by
     dsimp only [H_del]
     by_cases h1:q (G.ends e1'.1).1=c <;> by_cases h2:q (G.ends e2'.1).1=c
     .
      simp only [if_pos h1,if_pos h2] at k;rw [h1,h2,k]
     .
      simp only [if_pos h1,if_neg h2] at k
      rcases he2cut' with ⟨h2a,_⟩ | ⟨_,h2b⟩
      . exact False.elim (h2 h2a)
      . rw [h1,h2b,k,_yS]
     .
      simp only [if_neg h1,if_pos h2] at k
      rcases he1cut' with ⟨h1a,_⟩ | ⟨_,h1b⟩
      . exact False.elim (h1 h1a)
      . rw [h1b,h2,k,_yS]
     .
      simp only [if_neg h1,if_neg h2] at k
      rcases he1cut' with ⟨h1a,_⟩ | ⟨_,h1b⟩
      . exact False.elim (h1 h1a)
      .
       rcases he2cut' with ⟨h2a,_⟩ | ⟨_,h2b⟩
       . exact False.elim (h2 h2a)
       . rw [h1b,h2b,k]
    exact _cA Subtype.val (vi o k1 ks)
   .
    intro c' hc';rw [Set.mem_toFinset,mem_neighborSet] at hc';have kb:(H_del.qh (S i)).Adj c c':=kd hc';obtain ⟨e',n,f⟩:=kb
    have k7:Pi.Adj (H_del.ends e').1 (H_del.ends e').2:=by
     rcases f with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rwa [h1,h2]
     . rw [h1,h2];exact hc'.symm
    have v2:e'.1∈Ti :=
     _mG.mpr ⟨e',_mF.mpr ⟨n,k7⟩,rfl⟩
    have kn:c≠c':=Pi.ne_of_adj hc'
    have h12':(q (G.ends e'.1).1=c/\q (G.ends e'.1).2=c') \/
      (q (G.ends e'.1).1=c'/\q (G.ends e'.1).2=c):=f
    have v0:e'.1∈G.q7 M c:=by
     simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff]
     change (q (G.ends e'.1).1=c/\q (G.ends e'.1).2≠c) \/
        (q (G.ends e'.1).1≠c/\q (G.ends e'.1).2=c)
     rcases h12' with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact Or.inl ⟨h1,h2.symm▸kn.symm⟩
     . exact Or.inr ⟨h1.symm▸kn.symm,h2⟩
    refine ⟨e'.1,Set.mem_toFinset.mpr ⟨v2,v0⟩,?_⟩
    rcases h12' with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . rw [if_pos h1,h2]
    . rw [if_neg (h1.symm▸kn.symm),h1]
  rw [kk,kq c];simp [w]
 obtain ⟨T1,hT1_sub,v9,hT1_odd⟩:=b 0;obtain ⟨T2,hT2_sub,v8,hT2_odd⟩:=b 1
 have u:∀ (i:Fin 2) (e:E),e∈(S i).image Subtype.val ->
   e∈M/\e≠e0/\q (G.ends e).1≠q (G.ends e).2:=by
  intro i e he;obtain ⟨e',_,rfl⟩:=_mG.mp he;exact e'.2
 have kc:∀ (i:Fin 2),
   Set.InjOn (fun e:E=>s(q (G.ends e).1,q (G.ends e).2)) (((S i).image Subtype.val:Finset E):Set E):=by
  intro i e₁ k2 e₂ k4 k;obtain ⟨e1',o,rfl⟩:=_mG.mp k2;obtain ⟨e2',k1,rfl⟩:=_mG.mp k4;exact _cA Subtype.val ((a i).injOn_ends o k1 k)
 have x:∀ i:Fin 2,G.qv M ((S i).image Subtype.val)=H_del.qh (S i):=by
  intro i;ext c₁ c2;simp only [qv,qh];constructor
  .
   rintro ⟨hne,e,v3,f⟩;obtain ⟨e',n,rfl⟩:=_mG.mp v3;exact ⟨e',n,f⟩
  .
   rintro ⟨e',n,f⟩
   refine ⟨?_,e'.1,_mG.mpr ⟨e',n,rfl⟩,f⟩
   rcases f with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact h1▸h2▸e'.2.2.2
   . exact h1▸h2▸e'.2.2.2.symm
 have j:Disjoint ((S 0).image Subtype.val) ((S 1).image Subtype.val):=by
  rw [_dL];intro e vl vm;obtain ⟨e1',o,rfl⟩:=_mG.mp vl;obtain ⟨e2',k1,k⟩:=_mG.mp vm;have km:e1'=e2':=_sE k.symm;subst km
  exact _dL.mp (kx (by decide:(0:Fin 2)≠1)) o k1
 refine ⟨{
  M:=M
  T1:=T1
  T2:=T2
  S1:=(S 0).image Subtype.val
  S2:=(S 1).image Subtype.val
  hM_pm:=hM_pm
  he0_M:=he0_M
  hT1_sub:=hT1_sub
  hT2_sub:=hT2_sub
  hS1_M:=fun e he=>(u 0 e he).1
  hS2_M:=fun e he=>(u 1 e he).1
  hdisj12:=j.mono_right hT2_sub
  hdisj21:=j.symm.mono_right hT1_sub
  he0_S1:=fun h=>(u 0 e0 h).2.1 rfl
  he0_S2:=fun h=>(u 1 e0 h).2.1 rfl
  hS1_nl:=fun e he=>(u 0 e he).2.2
  hS2_nl:=fun e he=>(u 1 e he).2.2
  hS1_inj:=kc 0
  hS2_inj:=kc 1
  hS1_ac:=(x 0).symm▸(a 0).1.isAcyclic
  hS2_ac:=(x 1).symm▸(a 1).1.isAcyclic
  hS1_reach:=(x 0).symm▸(a 0).1.connected.preconnected _ _
  hS2_reach:=(x 1).symm▸(a 1).1.connected.preconnected _ _
  hT1_odd:=hT1_odd
  hT2_odd:=hT2_odd
 }⟩
def zp (S:Finset (Finset (Fin 13))) (G:qe V E) (color:E->Fin 13):Prop :=
 ∀ v:V,(G.qa v).image color∈S
def jn (a1 b1 b2 a2:Fin 13) (p₁ p₂:Bool):Fin 13 :=
 match p₁,p₂ with
 | false,false=>a1
 | false,true =>b1
 | true, false=>b2
 | true, true =>a2
theorem qdj {G:qe V E} (yw:G.q4)
  {M:Finset E} (hM_pm:G.IsPerfectMatching M)
  (c:(G.qh Mᶜ).ConnectedComponent)
  (B:Finset V) (yy:∀ v∈B,v∈c.supp) (yx:Even B.card) :
  ∃ b:E->Bool,∀ v:V,v∈c.supp ->
   ∀ f₁ f₂:E,f₁∈Mᶜ->f₂∈Mᶜ->f₁∈G.qa v->f₂∈G.qa v->f₁≠f₂ ->
    (b f₁≠b f₂↔v∈B):=by
 classical
 let Gc:=G.qh Mᶜ;let Vc:Finset V:=c.supp.toFinset;let Ec:Finset E:=Mᶜ.filter fun e=>(G.ends e).1∈Vc/\(G.ends e).2∈Vc
 have k4:∀ v∈Vc,Mᶜ∩G.qa v ⊆ Ec:=by
  intro v hv e he;obtain ⟨v4,wh⟩:=_mN.mp he
  refine _mF.mpr ⟨v4,?_,?_⟩
  .
   rw [qb] at wh
   rcases wh with h1 | h2
   . rwa [h1]
   .
    have j:Gc.Adj (G.ends e).1 v:=⟨e,v4,Or.inl ⟨rfl,h2⟩⟩;rw [Set.mem_toFinset,ConnectedComponent.mem_supp_iff] at hv ⊢;exact (ConnectedComponent.sound j.reachable).trans hv
  .
   rw [qb] at wh
   rcases wh with h1 | h2
   .
    have j:Gc.Adj v (G.ends e).2:=⟨e,v4,Or.inl ⟨h1,rfl⟩⟩;rw [Set.mem_toFinset,ConnectedComponent.mem_supp_iff] at hv ⊢;exact (ConnectedComponent.sound j.reachable.symm).trans hv
   . rwa [h2]
 have ka:∀ v∈Vc,(Ec∩G.qa v).card=2:=by
  intro v hv
  have g:Ec∩G.qa v=Mᶜ∩G.qa v:=by
   apply Finset.Subset.antisymm
   . exact Finset.inter_subset_inter_right (Finset.filter_subset (fun e=>(G.ends e).1∈Vc/\(G.ends e).2∈Vc) Mᶜ)
   . exact Finset.subset_inter (k4 v hv) _iSr
  rw [g]
  have wz:Disjoint (M∩G.qa v) (Mᶜ∩G.qa v) :=
   disjoint_compl_right.mono _iSl _iSl
  have w8:(M∩G.qa v)∪(Mᶜ∩G.qa v)=G.qa v:=by
   rw [← _uId,_uC,_uI]
  have hc:=_cA Finset.card w8;rw [_cU wz,hM_pm v,yw v] at hc;omega
 have wc:Vc.Nonempty:=by
  obtain ⟨v,hv⟩:=c.nonempty_supp;exact ⟨v,Set.mem_toFinset.mpr hv⟩
 obtain ⟨vg,vu⟩:=wc
 have w9:Ec.Nonempty:=by
  have yl:0 < (Ec∩G.qa vg).card:=by rw [ka vg vu];omega
  obtain ⟨e,he⟩:=_cPs.mp yl;exact ⟨e,(_mN.mp he).1⟩
 obtain ⟨e0,k9⟩:=w9;let Ec':Finset E:=Ec.erase e0;let u0:↥Vc:=⟨(G.ends e0).1,(_mF.mp k9).2.1⟩;let v₀:↥Vc:=⟨(G.ends e0).2,(_mF.mp k9).2.2⟩;have kz:u0≠v₀:=fun h=>G.loopless e0 (_cA Subtype.val h)
 let Gc_sub:SimpleGraph ↥Vc:={
  Adj:=fun a b=>∃ e∈Ec',((G.ends e).1=a.1/\(G.ends e).2=b.1) \/
   ((G.ends e).1=b.1/\(G.ends e).2=a.1)
  symm:=⟨fun _ _ ⟨e,he,h⟩=>⟨e,he,h.symm⟩⟩
  loopless:=⟨fun _ ⟨e,_,h⟩=>by
   rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> exact G.loopless e (h1.trans h2.symm)⟩
 }
 have ku:∀ S:Finset V,S ⊆ Vc->Even (Ec∩G.qc S).card:=by
  intro S yf
  let G_Ec:qe V ↥Ec:={
   ends:=fun e=>G.ends e.1
   loopless:=fun e=>G.loopless e.1
  }
  have wv:=G_Ec.qa1 S
  have vr:∀ v∈S,(G_Ec.qa v).card=2:=by
   intro v hv;rw [← ka v (yf hv)]
   refine _cB (fun e _=>e.1) ?_ ?_ ?_
   .
    intro e he;rw [qb] at he;exact _mN.mpr ⟨e.2,(qb G v e.1).mpr he⟩
   . intro e₁ _ e₂ _ h;exact _sE h
   .
    intro e he;obtain ⟨t,k3⟩:=_mN.mp he;exact ⟨⟨e,t⟩,(qb G_Ec v ⟨e,t⟩).mpr ((qb G v e).mp k3),rfl⟩
  have w5:(G_Ec.qc S).card=(Ec∩G.qc S).card:=by
   refine _cB (fun e _=>e.1) ?_ ?_ ?_
   .
    intro e he;rw [qd] at he;exact _mN.mpr ⟨e.2,(qd G S e.1).mpr he⟩
   . intro e₁ _ e₂ _ h;exact _sE h
   .
    intro e he;obtain ⟨t,kb⟩:=_mN.mp he;exact ⟨⟨e,t⟩,(qd G_Ec S ⟨e,t⟩).mpr ((qd G S e).mp kb),rfl⟩
  have w2:∑ v∈S,(G_Ec.qa v).card=2 * S.card:=by
   calc ∑ v∈S,(G_Ec.qa v).card=∑ _v∈S,2:=Finset.sum_congr rfl vr
    _=2 * S.card:=by simp [Nat.mul_comm]
  rw [w2,w5] at wv;rw [Nat.even_iff];omega
 have l:Gc_sub.Connected:=by
  have:Nonempty ↥Vc:=⟨u0⟩
  let S:Finset V:=Finset.univ.filter fun x=>∃ hx:x∈Vc,Gc_sub.Reachable u0 ⟨x,hx⟩;have vb:S ⊆ Vc:=fun x hx=>(_mF.mp hx).2.1;have y8:u0.1∈S:=_mF.mpr ⟨_mU _,u0.2,Reachable.refl u0⟩
  have vj:Ec∩G.qc S ⊆ {e0}:=by
   intro e he;obtain ⟨t,kb⟩:=_mN.mp he;rw [_mS]
   by_contra ye
   have heEc':e∈Ec':=_mE.mpr ⟨ye,t⟩;have wj:(G.ends e).1∈Vc:=(_mF.mp t).2.1;have wl:(G.ends e).2∈Vc:=(_mF.mp t).2.2
   have j:Gc_sub.Adj ⟨(G.ends e).1,wj⟩ ⟨(G.ends e).2,wl⟩ :=
    ⟨e,heEc',Or.inl ⟨rfl,rfl⟩⟩
   rw [qd] at kb
   rcases kb with ⟨h1S,h2nS⟩ | ⟨h1nS,h2S⟩
   .
    have ws:=(_mF.mp h1S).2.2;exact h2nS (_mF.mpr ⟨_mU _,wl,ws.trans j.reachable⟩)
   .
    have y4:=(_mF.mp h2S).2.2;exact h1nS (_mF.mpr ⟨_mU _,wj,y4.trans j.symm.reachable⟩)
  have v9:Ec∩G.qc S=∅:=by
   have ww:=ku S vb
   have yv:(Ec∩G.qc S).card ≤ 1 :=
    (_cL vj).trans (by simp)
   rw [Nat.even_iff] at ww
   exact _c0.mp (by omega)
  have v7:S=Vc:=by
   apply Finset.Subset.antisymm vb;intro x m
   have wi:Gc.Reachable u0.1 x:=by
    have h1:Gc.connectedComponentMk u0.1=c :=
     (ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp u0.2)
    have h2:Gc.connectedComponentMk x=c :=
     (ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp m)
    exact ConnectedComponent.exact (h1.trans h2.symm)
   refine NashWilliamsTutte.qdv (fun y=>y∈S) (fun a b yt wn=>?_) wi y8
   obtain ⟨e,v4,n⟩:=yt;have yh:a∈Vc:=vb wn
   have t:e∈Ec:=k4 a yh (_mN.mpr ⟨v4,(qb G a e).mpr
    (by rcases n with ⟨h1,_⟩ | ⟨_,h2⟩;exact Or.inl h1;exact Or.inr h2)⟩)
   by_contra yu
   have kb:e∈G.qc S:=by
    rw [qd]
    rcases n with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . exact Or.inl ⟨by rwa [h1],by rwa [h2]⟩
    . exact Or.inr ⟨by rwa [h1],by rwa [h2]⟩
   have:e∈Ec∩G.qc S:=_mN.mpr ⟨t,kb⟩
   rw [v9] at this;exact _nMe e this
  refine Connected.mk fun a b=>?_
  have wn:a.1∈S:=by rw [v7];exact a.2
  have yr:b.1∈S:=by rw [v7];exact b.2
  have ha:Gc_sub.Reachable u0 a:=(_mF.mp wn).2.2;have hb:Gc_sub.Reachable u0 b:=(_mF.mp yr).2.2;exact ha.symm.trans hb
 have y5:Ec.card=Vc.card:=by
  let G_Ec:qe V ↥Ec:={ ends:=fun e=>G.ends e.1,loopless:=fun e=>G.loopless e.1 };have wv:=G_Ec.qa1 Vc
  have y3:G_Ec.qc Vc=∅:=by
   ext ⟨e,t⟩;simp only [qd,_nMe,iff_false];have h1:=(_mF.mp t).2.1;have h2:=(_mF.mp t).2.2;dsimp [G_Ec];tauto
  have yg:(G_Ec.qg Vc).card=Ec.card:=by
   have g:G_Ec.qg Vc=Finset.univ:=by
    ext ⟨e,t⟩;simp only [qg,_mF,_mU,true_and,iff_true];exact (_mF.mp t).2
   rw [g,_cUn,Fintype.card_coe]
  have w2:∑ v∈Vc,(G_Ec.qa v).card=2 * Vc.card:=by
   calc ∑ v∈Vc,(G_Ec.qa v).card
    _ = ∑ _v∈Vc,2:=Finset.sum_congr rfl fun v hv=>by
       rw [← ka v hv]
       refine _cB (fun e _=>e.1) ?_ ?_ ?_
       . intro e he;exact _mN.mpr ⟨e.2,(qb G v e.1).mpr ((qb G_Ec v e).mp he)⟩
       . intro e₁ _ e₂ _ h;exact _sE h
       .
        intro e he;obtain ⟨t,k3⟩:=_mN.mp he;exact ⟨⟨e,t⟩,(qb G_Ec v ⟨e,t⟩).mpr ((qb G v e).mp k3),rfl⟩
    _=2 * Vc.card:=by simp [Nat.mul_comm]
  rw [w2,yg,y3,_cE,add_zero] at wv;omega
 have wt:Ec'.card + 1=Vc.card:=by
  have h1:Ec'.card + 1=Ec.card:=Finset.card_erase_add_one k9;omega
 have vn:Gc_sub.edgeSet.ncard ≤ Ec'.card:=by
  let ki:E->Sym2 ↥Vc:=fun e =>
   if h:(G.ends e).1∈Vc/\(G.ends e).2∈Vc then
    s(⟨(G.ends e).1,h.1⟩,⟨(G.ends e).2,h.2⟩)
   else s(u0,u0)
  have kp:Gc_sub.edgeSet ⊆ ki '' (Ec':Set E):=by
   intro s hs
   induction s using Sym2.ind with
   | _ a b =>
    obtain ⟨e,heEc',n⟩:=hs
    have k2:(G.ends e).1∈Vc/\(G.ends e).2∈Vc :=
     (_mF.mp (Finset.mem_of_mem_erase heEc')).2
    refine ⟨e,heEc',?_⟩
    simp only [ki,dif_pos k2]
    rcases n with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . congr 1 <;> exact _sE (by assumption)
    . rw [_yS];congr 1 <;> exact _sE (by assumption)
  exact (Set.ncard_le_ncard kp (Set.toFinite _)).trans
   ((Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset]))
 have kd:=l.card_vert_le_card_edgeSet_add_one;rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_coe] at kd
 have kt:Gc_sub.IsTree:=by
  rw [isTree_iff_connected_and_card,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact ⟨l,by omega⟩
 let u:Sym2 ↥Vc->Finset V:=fun s =>
  Finset.univ.filter fun x=>∃ hx:x∈Vc,(Gc_sub.deleteEdges {s}).Reachable u0 ⟨x,hx⟩
 let b:E->Bool:=fun e =>
  if h:e∈Ec' then
   have n:(G.ends e).1∈Vc/\(G.ends e).2∈Vc :=
    (_mF.mp (Finset.mem_of_mem_erase h)).2
   decide (Odd (B∩u s(⟨(G.ends e).1,n.1⟩,⟨(G.ends e).2,n.2⟩)).card)
  else false
 have kw:∀ e₁∈Ec',∀ e₂∈Ec',
   s((G.ends e₁).1,(G.ends e₁).2)=s((G.ends e₂).1,(G.ends e₂).2)->e₁=e₂:=by
  let ki:E->Sym2 ↥Vc:=fun e =>
   if h:(G.ends e).1∈Vc/\(G.ends e).2∈Vc then
    s(⟨(G.ends e).1,h.1⟩,⟨(G.ends e).2,h.2⟩)
   else s(u0,u0)
  have ym:Ec'.image ki=Gc_sub.edgeSet.toFinset:=by
   ext s;simp only [_mG,Set.mem_toFinset]
   induction s using Sym2.ind with
   | _ a b =>
    constructor
    .
     rintro ⟨e,heEc',g⟩
     have n:(G.ends e).1∈Vc/\(G.ends e).2∈Vc :=
      (_mF.mp (Finset.mem_of_mem_erase heEc')).2
     simp only [ki,dif_pos n] at g
     rcases _yI.mp g with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact ⟨e,heEc',Or.inl ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩⟩
     . exact ⟨e,heEc',Or.inr ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩⟩
    .
     rintro ⟨e,heEc',n⟩
     have k2:(G.ends e).1∈Vc/\(G.ends e).2∈Vc :=
      (_mF.mp (Finset.mem_of_mem_erase heEc')).2
     refine ⟨e,heEc',?_⟩
     simp only [ki,dif_pos k2]
     rcases n with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . congr 1 <;> exact _sE (by assumption)
     . rw [_yS];congr 1 <;> exact _sE (by assumption)
  have yo:=Finset.injOn_of_card_image_eq (s:=Ec') (f:=ki) (by
   rw [ym,← Set.ncard_eq_toFinset_card'];omega)
  intro e₁ we e₂ wf yj;apply yo we wf
  have h1:(G.ends e₁).1∈Vc/\(G.ends e₁).2∈Vc :=
   (_mF.mp (Finset.mem_of_mem_erase we)).2
  have h2:(G.ends e₂).1∈Vc/\(G.ends e₂).2∈Vc :=
   (_mF.mp (Finset.mem_of_mem_erase wf)).2
  simp only [ki,dif_pos h1,dif_pos h2]
  rcases _yI.mp yj with ⟨ha,hb⟩ | ⟨ha,hb⟩
  . congr 1 <;> exact _sE (by assumption)
  . rw [_yS];congr 1 <;> exact _sE (by assumption)
 have k1:∀ a:↥Vc,
   (Gc_sub.neighborSet a).toFinset.card=if a=u0\/a=v₀ then 1 else 2:=by
  intro a
  have vf:(Ec'∩G.qa a.1).card=if a=u0\/a=v₀ then 1 else 2:=by
   have v6:e0∈G.qa a.1↔a=u0\/a=v₀:=by
    rw [qb];simp only [u0,v₀,Subtype.ext_iff];tauto
   have h2:=ka a.1 a.2
   by_cases h:a=u0\/a=v₀
   .
    rw [if_pos h];have vz:e0∈Ec∩G.qa a.1:=_mN.mpr ⟨k9,v6.mpr h⟩
    have g:Ec'∩G.qa a.1=(Ec∩G.qa a.1).erase e0:=by
     ext e;simp [Ec',_mE,_mN]
    rw [g];have:=Finset.card_erase_add_one vz;omega
   .
    rw [if_neg h];have yk:e0∉Ec∩G.qa a.1:=fun hm=>h (v6.mp (_mN.mp hm).2)
    have g:Ec'∩G.qa a.1=Ec∩G.qa a.1:=by
     ext e;simp only [Ec',_mN,_mE];constructor
     . rintro ⟨⟨_,h1⟩,h2⟩;exact ⟨h1,h2⟩
     . rintro ⟨h1,h2⟩;exact ⟨⟨fun g=>yk (g▸_mN.mpr ⟨h1,h2⟩),h1⟩,h2⟩
    rw [g,h2]
  rw [← vf]
  symm
  refine _cB
   (fun e he =>
    have n:=(_mF.mp (Finset.mem_of_mem_erase (_mN.mp he).1)).2
    if (G.ends e).1=a.1 then ⟨(G.ends e).2,n.2⟩ else ⟨(G.ends e).1,n.1⟩)
   ?_ ?_ ?_
  .
   intro e he;obtain ⟨heEc',k3⟩:=_mN.mp he;rw [Set.mem_toFinset,mem_neighborSet];rw [qb] at k3;split_ifs with h1
   . exact ⟨e,heEc',Or.inl ⟨h1,rfl⟩⟩
   . exact ⟨e,heEc',Or.inr ⟨rfl,k3.resolve_left h1⟩⟩
  .
   intro e₁ we e₂ wf g;obtain ⟨he1Ec',v1⟩:=_mN.mp we;obtain ⟨he2Ec',v2⟩:=_mN.mp wf;rw [qb] at v1 v2;apply kw e₁ he1Ec' e₂ he2Ec'
   by_cases h1:(G.ends e₁).1=a.1 <;> by_cases h2:(G.ends e₂).1=a.1
   .
    simp only [if_pos h1,if_pos h2,Subtype.mk.injEq] at g;rw [h1,h2,g]
   .
    simp only [if_pos h1,if_neg h2,Subtype.mk.injEq] at g;rw [h1,v2.resolve_left h2,g,_yS]
   .
    simp only [if_neg h1,if_pos h2,Subtype.mk.injEq] at g;rw [v1.resolve_left h1,h2,g,_yS]
   .
    simp only [if_neg h1,if_neg h2,Subtype.mk.injEq] at g;rw [v1.resolve_left h1,v2.resolve_left h2,g]
  .
   intro x hx;rw [Set.mem_toFinset,mem_neighborSet] at hx;obtain ⟨e,heEc',n⟩:=hx
   have k3:e∈G.qa a.1:=by
    rw [qb];rcases n with ⟨h1,_⟩ | ⟨_,h2⟩;exact Or.inl h1;exact Or.inr h2
   refine ⟨e,_mN.mpr ⟨heEc',k3⟩,?_⟩
   rcases n with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . simp [h1,h2]
   .
    have ys:(G.ends e).1≠a.1:=fun g=>G.loopless e (g.trans h2.symm);rw [if_neg ys];exact _sE h1
 refine ⟨b,?_⟩
 intro v hv f₁ f₂ wx wp kk kh kr;have k5:v∈Vc:=Set.mem_toFinset.mpr hv;let av:↥Vc:=⟨v,k5⟩;have kn:f₁∈Ec:=k4 v k5 (_mN.mpr ⟨wx,kk⟩);have ks:f₂∈Ec:=k4 v k5 (_mN.mpr ⟨wp,kh⟩)
 have hb_of_Ec':∀ f∈Ec',f∈G.qa v ->
   ∃ w:↥Vc,Gc_sub.Adj av w /\
    s((G.ends f).1,(G.ends f).2)=s(v,w.1) /\
    b f=decide (Odd (B∩u s(av,w)).card):=by
  intro f hfEc' vo;have k2:=(_mF.mp (Finset.mem_of_mem_erase hfEc')).2;rw [qb] at vo
  rcases vo with h1 | h2
  .
   let w:↥Vc:=⟨(G.ends f).2,k2.2⟩;have j:Gc_sub.Adj av w:=⟨f,hfEc',Or.inl ⟨h1,rfl⟩⟩
   refine ⟨w,j,by rw [h1],?_⟩
   simp only [b,dif_pos hfEc'];have g:(⟨(G.ends f).1,k2.1⟩:↥Vc)=av:=_sE h1;rw [g]
  .
   let w:↥Vc:=⟨(G.ends f).1,k2.1⟩;have j:Gc_sub.Adj av w:=⟨f,hfEc',Or.inr ⟨rfl,h2⟩⟩
   refine ⟨w,j,by rw [h2,_yS],?_⟩
   simp only [b,dif_pos hfEc'];have g:(⟨(G.ends f).2,k2.2⟩:↥Vc)=av:=_sE h2;rw [g,_yS]
 have kg:∀ (x w:↥Vc),Gc_sub.Adj x w->(Gc_sub.neighborSet x).toFinset.card=1 ->
   ∀ y:↥Vc,(Gc_sub.deleteEdges {s(x,w)}).Reachable x y↔y=x:=by
  intro x w yq kc y
  have i:(Gc_sub.neighborSet x).toFinset={w}:=by
   obtain ⟨z,hz⟩:=_c1.mp kc;have hw:w∈(Gc_sub.neighborSet x).toFinset:=Set.mem_toFinset.mpr yq;rw [hz,_mS] at hw;rw [hz,hw]
  constructor
  .
   rintro ⟨p⟩
   cases p with
   | nil=>rfl
   | cons j _ =>
    rename_i z _
    rw [deleteEdges_adj] at j;have hz:z∈(Gc_sub.neighborSet x).toFinset:=Set.mem_toFinset.mpr j.1;rw [i,_mS] at hz;subst hz;exact False.elim (j.2 (Set.mem_singleton _))
  . intro hy;rw [hy]
 by_cases kf:av=u0
 .
  have kc:(Gc_sub.neighborSet u0).toFinset.card=1:=by
   rw [k1 u0,if_pos (Or.inl rfl)]
  have ky:∀ f∈Ec',f∈G.qa v->(b f≠false↔v∈B):=by
   intro f hfEc' vo;obtain ⟨w,j,_,w3⟩:=hb_of_Ec' f hfEc' vo;rw [kf] at j w3
   have ke:u s(u0,w)={v}:=by
    ext x;simp only [u,_mF,_mU,true_and,_mS];constructor
    .
     rintro ⟨m,hr⟩
     have:=(kg u0 w j kc ⟨x,m⟩).mp hr
     exact (_cA Subtype.val this).trans (_cA Subtype.val kf.symm)
    .
     intro v8;rw [v8]
     exact ⟨k5,by rw [show (⟨v,k5⟩:↥Vc)=u0 from kf]⟩
   rw [w3,ke]
   by_cases k0:v∈B
   .
    have:B∩{v}={v}:=by ext z;simp [k0]
    simp [this,k0]
   .
    have:B∩{v}=∅:=by ext z;simp [k0]
    simp [this,k0]
  have ve:f₁=e0\/f₂=e0:=by
   have v3:e0∈Ec∩G.qa v:=_mN.mpr
    ⟨k9,(qb G v e0).mpr (Or.inl (_cA Subtype.val kf.symm))⟩
   have kp:{f₁,f₂} ⊆ Ec∩G.qa v:=by
    intro e he;simp only [_mI,_mS] at he
    rcases he with rfl | rfl
    . exact _mN.mpr ⟨kn,kk⟩
    . exact _mN.mpr ⟨ks,kh⟩
   have g:{f₁,f₂}=Ec∩G.qa v :=
    _eSC kp (by rw [_cP kr,ka v k5])
   rw [← g,_mI,_mS] at v3;exact v3.imp Eq.symm Eq.symm
  rcases ve with hf1e0 | hf2e0
  .
   have hf2':f₂∈Ec':=_mE.mpr ⟨fun h=>kr (hf1e0.trans h.symm),ks⟩
   have kl:b f₁=false:=by rw [hf1e0];dsimp only [b];rw [dif_neg (Finset.notMem_erase e0 Ec)]
   rw [kl,ne_comm];exact ky f₂ hf2' kh
  .
   have hf1':f₁∈Ec':=_mE.mpr ⟨fun h=>kr (h.trans hf2e0.symm),kn⟩
   have kl:b f₂=false:=by rw [hf2e0];dsimp only [b];rw [dif_neg (Finset.notMem_erase e0 Ec)]
   rw [kl];exact ky f₁ hf1' kk
 .
  by_cases v0:av=v₀
  .
   have kc:(Gc_sub.neighborSet v₀).toFinset.card=1:=by
    rw [k1 v₀,if_pos (Or.inr rfl)]
   have kv:∀ f∈Ec',f∈G.qa v->(b f≠false↔v∈B):=by
    intro f hfEc' vo;obtain ⟨w,j,_,w3⟩:=hb_of_Ec' f hfEc' vo;rw [v0] at j w3
    have ke:u s(v₀,w)=Vc.erase v:=by
     ext x;simp only [u,_mF,_mU,true_and,_mE];constructor
     .
      rintro ⟨m,hr⟩
      refine ⟨fun v8=>?_,m⟩
      have yn:(⟨x,m⟩:↥Vc)=v₀:=_sE (v8.trans (_cA Subtype.val v0));rw [yn] at hr;have wd:=(kg v₀ w j kc u0).mp hr.symm;exact kz wd
     .
      rintro ⟨v8,m⟩
      refine ⟨m,?_⟩
      obtain ⟨p⟩:=Gc_sub.connected_iff.mp l |>.1 u0 ⟨x,m⟩;set q:=p.bypass;have k6:q.IsPath:=p.bypass_isPath
      refine ⟨q.transfer (Gc_sub.deleteEdges {s(v₀,w)}) fun e he=>?_⟩
      rw [edgeSet_deleteEdges]
      refine ⟨q.edges_subset_edgeSet he,fun i=>?_⟩
      rw [Set.mem_singleton_iff] at i;have vl:v₀∈q.support:=Walk.fst_mem_support_of_mem_edges q (i▸he);have w1:(⟨x,m⟩:↥Vc)≠v₀:=fun h=>v8 ((_cA Subtype.val h).trans (_cA Subtype.val v0.symm))
      have v5:(Gc_sub.neighborSet v₀).toFinset={w}:=by
       obtain ⟨z,hz⟩:=_c1.mp kc;have hw:w∈(Gc_sub.neighborSet v₀).toFinset:=Set.mem_toFinset.mpr j;rw [hz,_mS] at hw;rw [hz,hw]
      have yc:∀ {a b:↥Vc} (r:Gc_sub.Walk a b),r.IsPath->v₀∈r.support->a≠v₀->b≠v₀->False:=by
       intro a b r hr w7 ha hb
       induction r with
       | nil=>simp at w7;exact ha w7.symm
       | @cons a₁ a₂ b₁ n tail ih =>
        by_cases vq:a₂=v₀
        .
         subst vq
         cases tail with
         | nil=>exact hb rfl
         | @cons _ a3 _ h23 tail' =>
          have wm:a₁=w:=by
           have:a₁∈(Gc_sub.neighborSet v₀).toFinset:=Set.mem_toFinset.mpr n.symm
           rwa [v5,_mS] at this
          have y2:a3=w:=by
           have:a3∈(Gc_sub.neighborSet v₀).toFinset:=Set.mem_toFinset.mpr h23
           rwa [v5,_mS] at this
          have va:a₁≠a3:=fun h =>
           ((Walk.cons_isPath_iff _ _).mp hr).2 (by rw [h];simp)
          exact va (wm.trans y2.symm)
        .
         have vi:v₀∈tail.support:=by
          simp only [Walk.support_cons,List.mem_cons] at w7;exact w7.resolve_left ha.symm
         exact ih ((Walk.cons_isPath_iff _ _).mp hr).1 vi vq hb
      exact yc q k6 vl kz w1
    rw [w3,ke];have vy:B ⊆ Vc:=fun z hz=>Set.mem_toFinset.mpr (yy z hz)
    have yd:B∩Vc.erase v=B.erase v:=by
     ext z;simp only [_mN,_mE];exact ⟨fun ⟨h1,h2,_⟩=>⟨h2,h1⟩,fun ⟨h1,h2⟩=>⟨h2,h1,vy h2⟩⟩
    rw [yd];rw [Nat.even_iff] at yx
    by_cases k0:v∈B
    .
     have:=Finset.card_erase_add_one k0
     simp [k0,Nat.odd_iff];omega
    .
     rw [Finset.erase_eq_of_notMem k0];simp [k0,Nat.odd_iff];omega
   have ve:f₁=e0\/f₂=e0:=by
    have v3:e0∈Ec∩G.qa v:=_mN.mpr
     ⟨k9,(qb G v e0).mpr (Or.inr (_cA Subtype.val v0.symm))⟩
    have kp:{f₁,f₂} ⊆ Ec∩G.qa v:=by
     intro e he;simp only [_mI,_mS] at he
     rcases he with rfl | rfl
     . exact _mN.mpr ⟨kn,kk⟩
     . exact _mN.mpr ⟨ks,kh⟩
    have g:{f₁,f₂}=Ec∩G.qa v :=
     _eSC kp (by rw [_cP kr,ka v k5])
    rw [← g,_mI,_mS] at v3;exact v3.imp Eq.symm Eq.symm
   rcases ve with hf1e0 | hf2e0
   .
    have hf2':f₂∈Ec':=_mE.mpr ⟨fun h=>kr (hf1e0.trans h.symm),ks⟩
    have kl:b f₁=false:=by rw [hf1e0];dsimp only [b];rw [dif_neg (Finset.notMem_erase e0 Ec)]
    rw [kl,ne_comm];exact kv f₂ hf2' kh
   .
    have hf1':f₁∈Ec':=_mE.mpr ⟨fun h=>kr (h.trans hf2e0.symm),kn⟩
    have kl:b f₂=false:=by rw [hf2e0];dsimp only [b];rw [dif_neg (Finset.notMem_erase e0 Ec)]
    rw [kl];exact kv f₁ hf1' kk
  .
   have hf1':f₁∈Ec':=_mE.mpr ⟨fun g=>by
    subst g;rw [qb] at kk
    rcases kk with h1 | h2
    . exact kf (_sE h1.symm)
    . exact v0 (_sE h2.symm),kn⟩
   have hf2':f₂∈Ec':=_mE.mpr ⟨fun g=>by
    subst g;rw [qb] at kh
    rcases kh with h1 | h2
    . exact kf (_sE h1.symm)
    . exact v0 (_sE h2.symm),ks⟩
   obtain ⟨w₁,km,w0,yp⟩:=hb_of_Ec' f₁ hf1' kk;obtain ⟨w₂,ko,vw,y9⟩:=hb_of_Ec' f₂ hf2' kh
   have kq:w₁≠w₂:=by
    intro g;subst g;exact kr (kw f₁ hf1' f₂ hf2' (w0.trans vw.symm))
   have o:(Gc_sub.neighborSet av).toFinset={w₁,w₂}:=by
    have wg:(Gc_sub.neighborSet av).toFinset.card=2:=by
     rw [k1 av,if_neg (by tauto)]
    have kp:{w₁,w₂} ⊆ (Gc_sub.neighborSet av).toFinset:=by
     intro z hz;simp only [_mI,_mS] at hz
     rcases hz with rfl | rfl
     . exact Set.mem_toFinset.mpr km
     . exact Set.mem_toFinset.mpr ko
    exact (_eSC kp (by rw [_cP kq,wg])).symm
   have kj:∀ (wa wb:↥Vc),
     Gc_sub.Adj av wa->Gc_sub.Adj av wb->wa≠wb ->
     (Gc_sub.neighborSet av).toFinset={wa,wb} ->
     (Gc_sub.deleteEdges {s(av,wa)}).Reachable u0 wa ->
     u s(av,wb)=insert v (u s(av,wa))/\v∉u s(av,wa):=by
    intro wa wb vt hwb yi y7 vp
    have vx:¬ (Gc_sub.deleteEdges {s(av,wa)}).Reachable av wa:=by
     have hp:(Walk.cons vt Walk.nil).IsPath:=by simp [Walk.cons_isPath_iff,vt.ne]
     exact NashWilliamsTutte.zb kt.isAcyclic
      (Walk.cons vt Walk.nil) hp (by simp)
    have k8:v∉u s(av,wa):=by
     intro vz;have y0:(Gc_sub.deleteEdges {s(av,wa)}).Reachable u0 av:=(_mF.mp vz).2.2;exact vx (y0.symm.trans vp)
    have vd:(Gc_sub.deleteEdges {s(av,wb)}).Reachable u0 wa:=by
     obtain ⟨p⟩:=vp;set q:=p.bypass;have k6:q.IsPath:=p.bypass_isPath
     refine ⟨q.transfer (Gc_sub.deleteEdges {s(av,wb)}) fun e he=>?_⟩
     rw [edgeSet_deleteEdges]
     refine ⟨edgeSet_mono (deleteEdges_le _) (q.edges_subset_edgeSet he),fun i=>?_⟩
     rw [Set.mem_singleton_iff] at i;have k:av∈q.support:=Walk.fst_mem_support_of_mem_edges q (i▸he);exact k8 (_mF.mpr ⟨_mU _,k5,⟨q.takeUntil av k⟩⟩)
    have vc:(Gc_sub.deleteEdges {s(av,wb)}).Adj wa av :=
     deleteEdges_adj.mpr ⟨vt.symm,fun i=>by
      rw [Set.mem_singleton_iff] at i
      rcases _yI.mp i with ⟨h1,_⟩ | ⟨h1,_⟩
      . exact vt.ne h1.symm
      . exact yi h1⟩
    have vk:(Gc_sub.deleteEdges {s(av,wb)}).Reachable u0 av :=
     vd.trans vc.reachable
    refine ⟨?_,k8⟩
    ext x;simp only [u,_mI,_mF,_mU,true_and];constructor
    .
     rintro ⟨m,wr⟩
     by_cases v8:x=v
     . exact Or.inl v8
     .
      right
      refine ⟨m,?_⟩
      obtain ⟨p⟩:=wr;set q:=p.bypass;have k6:q.IsPath:=p.bypass_isPath
      refine ⟨q.transfer (Gc_sub.deleteEdges {s(av,wa)}) fun e he=>?_⟩
      rw [edgeSet_deleteEdges]
      refine ⟨edgeSet_mono (deleteEdges_le _) (q.edges_subset_edgeSet he),fun i=>?_⟩
      rw [Set.mem_singleton_iff] at i;have k:av∈q.support:=Walk.fst_mem_support_of_mem_edges q (i▸he);have wq:(⟨x,m⟩:↥Vc)≠av:=fun h=>v8 (_cA Subtype.val h)
      have vs:∀ {a b:↥Vc} (r:(Gc_sub.deleteEdges {s(av,wb)}).Walk a b),
        r.IsPath->av∈r.support->a≠av->b≠av->False:=by
       intro a b r hr w6 ha hb
       induction r with
       | nil=>simp at w6;exact ha w6.symm
       | @cons a₁ a₂ b₁ n tail ih =>
        by_cases vq:a₂=av
        .
         subst vq
         cases tail with
         | nil=>exact hb rfl
         | @cons _ a3 _ h23 tail' =>
          have yb:a₁=wa:=by
           rw [deleteEdges_adj] at n;have hm:a₁∈(Gc_sub.neighborSet av).toFinset:=Set.mem_toFinset.mpr n.1.symm;rw [y7,_mI,_mS] at hm
           exact hm.resolve_right fun h=>n.2 (by rw [h,_yS];exact Set.mem_singleton _)
          have y6:a3=wa:=by
           rw [deleteEdges_adj] at h23;have hm:a3∈(Gc_sub.neighborSet av).toFinset:=Set.mem_toFinset.mpr h23.1;rw [y7,_mI,_mS] at hm
           exact hm.resolve_right fun h=>h23.2 (by rw [h];exact Set.mem_singleton _)
          have va:a₁≠a3:=fun h =>
           ((Walk.cons_isPath_iff _ _).mp hr).2 (by rw [h];simp)
          exact va (yb.trans y6.symm)
        .
         have vm:av∈tail.support:=by
          simp only [Walk.support_cons,List.mem_cons] at w6;exact w6.resolve_left ha.symm
         exact ih ((Walk.cons_isPath_iff _ _).mp hr).1 vm vq hb
      exact vs q k6 k (Ne.symm kf) wq
    .
     rintro (rfl | ⟨m,wr⟩)
     . exact ⟨k5,vk⟩
     .
      refine ⟨m,?_⟩
      obtain ⟨p⟩:=wr;set q:=p.bypass
      refine ⟨q.transfer (Gc_sub.deleteEdges {s(av,wb)}) fun e he=>?_⟩
      rw [edgeSet_deleteEdges]
      refine ⟨edgeSet_mono (deleteEdges_le _) (q.edges_subset_edgeSet he),fun i=>?_⟩
      rw [Set.mem_singleton_iff] at i;have k:av∈q.support:=Walk.fst_mem_support_of_mem_edges q (i▸he);exact k8 (_mF.mpr ⟨_mU _,k5,⟨q.takeUntil av k⟩⟩)
   have w4:(Gc_sub.deleteEdges {s(av,w₁)}).Reachable u0 w₁ \/
     (Gc_sub.deleteEdges {s(av,w₂)}).Reachable u0 w₂:=by
    have ya:∀ (wu:↥Vc) (r:Gc_sub.Walk av wu),r.IsPath->wu=u0 ->
      (Gc_sub.deleteEdges {s(av,w₁)}).Reachable u0 w₁ \/
      (Gc_sub.deleteEdges {s(av,w₂)}).Reachable u0 w₂:=by
     intro wu r hr wk
     cases r with
     | nil=>exact False.elim (kf wk)
     | @cons _ w _ j tail =>
      subst wk;have vh:w∈(Gc_sub.neighborSet av).toFinset:=Set.mem_toFinset.mpr j;rw [o,_mI,_mS] at vh
      have kx:(Gc_sub.deleteEdges {s(av,w)}).Reachable w u0:=by
       refine ⟨tail.transfer (Gc_sub.deleteEdges {s(av,w)}) fun e he=>?_⟩
       rw [edgeSet_deleteEdges]
       refine ⟨tail.edges_subset_edgeSet he,fun i=>?_⟩
       rw [Set.mem_singleton_iff] at i;have k:av∈tail.support:=Walk.fst_mem_support_of_mem_edges tail (i▸he);exact ((Walk.cons_isPath_iff _ _).mp hr).2 k
      rcases vh with rfl | rfl
      . exact Or.inl kx.symm
      . exact Or.inr kx.symm
    obtain ⟨p⟩:=Gc_sub.connected_iff.mp l |>.1 av u0;exact ya u0 p.bypass p.bypass_isPath rfl
   rw [yp,y9]
   rcases w4 with ws | y4
   .
    obtain ⟨vv,y1⟩:=kj w₁ w₂ km ko kq o ws;rw [vv]
    by_cases k0:v∈B
    .
     have g:B∩insert v (u s(av,w₁))=insert v (B∩u s(av,w₁)):=by
      ext z;simp [_mN,_mI,k0]
     rw [g,_cI (fun hm=>y1 (_mN.mp hm).2)];simp [k0,Nat.odd_iff];omega
    .
     have g:B∩insert v (u s(av,w₁))=B∩u s(av,w₁):=by
      ext z;simp only [_mN,_mI]
      exact ⟨fun ⟨hzB,h⟩=>⟨hzB,h.resolve_left (fun g=>k0 (g▸hzB))⟩,
       fun ⟨hzB,hzC⟩=>⟨hzB,Or.inr hzC⟩⟩
     rw [g];simp [k0]
   .
    have hdeg2_av':(Gc_sub.neighborSet av).toFinset={w₂,w₁}:=by
     rw [o,_pC]
    obtain ⟨vv,y1⟩:=kj w₂ w₁ ko km kq.symm hdeg2_av' y4;rw [vv]
    by_cases k0:v∈B
    .
     have g:B∩insert v (u s(av,w₂))=insert v (B∩u s(av,w₂)):=by
      ext z;simp [_mN,_mI,k0]
     rw [g,_cI (fun hm=>y1 (_mN.mp hm).2)];simp [k0,Nat.odd_iff];omega
    .
     have g:B∩insert v (u s(av,w₂))=B∩u s(av,w₂):=by
      ext z;simp only [_mN,_mI]
      exact ⟨fun ⟨hzB,h⟩=>⟨hzB,h.resolve_left (fun g=>k0 (g▸hzB))⟩,
       fun ⟨hzB,hzC⟩=>⟨hzB,Or.inr hzC⟩⟩
     rw [g];simp [k0]
theorem qd3 {W:Type*} [Fintype W] (F:SimpleGraph W) (hF:F.IsAcyclic)
  (kb:Sym2 W->Bool) :
  ∃ flip:W->Bool,∀ u v:W,F.Adj u v->xor (flip u) (flip v)=kb s(u,v):=by
 classical
 let r:W->W:=fun u=>Quot.out (F.connectedComponentMk u)
 have hr:∀ u:W,F.Reachable (r u) u:=fun u =>
  ConnectedComponent.exact (Quot.out_eq (F.connectedComponentMk u))
 let w:∀ u:W,F.Walk (r u) u:=fun u=>(Classical.choice (hr u)).bypass;have x:∀ u:W,(w u).IsPath:=fun u=>(Classical.choice (hr u)).bypass_isPath;let q:List (Sym2 W)->Bool:=List.foldl (fun k7 s=>xor k7 (kb s)) false
 have f:∀ l₁ l₂:List (Sym2 W),q (l₁ ++ l₂)=xor (q l₁) (q l₂):=by
  have k8:∀ (l:List (Sym2 W)) (k:Bool),
    List.foldl (fun k7 s=>xor k7 (kb s)) k l=xor k (q l):=by
   intro l
   induction l with
   | nil=>intro k;cases k <;> rfl
   | cons a t ih =>
    intro k;simp only [q,List.foldl_cons];rw [ih,ih (xor false (kb a))]
    cases k <;> cases kb a <;> cases q t <;> rfl
  intro l₁ l₂;simp only [q,List.foldl_append];exact k8 l₂ _
 let flip:W->Bool:=fun u=>q (w u).edges
 refine ⟨flip,?_⟩
 intro u v k4
 have k2:r u=r v:=by simp only [r,ConnectedComponent.sound k4.reachable]
 let j:F.Walk (r v) u:=k2▸w u
 have o:∀ {a b:W} (h:a=b) (p:F.Walk a u),(h▸p).IsPath↔p.IsPath:=by rintro _ _ rfl _;rfl
 have n:∀ {a b:W} (h:a=b) (p:F.Walk a u),(h▸p).edges=p.edges:=by rintro _ _ rfl _;rfl
 have y:j.IsPath:=(o k2 (w u)).mpr (x u);have i:j.edges=(w u).edges:=n k2 (w u);let g:F.Walk (r v) v:=j.append (Walk.cons k4 Walk.nil)
 by_cases c:v∈j.support
 .
  have k0:j.takeUntil v c=w v:=by
   have:=(hF.subsingleton_path (r v) v).elim
    ⟨j.takeUntil v c,y.takeUntil c⟩ ⟨w v,x v⟩
   exact _cA Subtype.val this
  have k1:j.dropUntil v c=Walk.cons k4.symm Walk.nil:=by
   have h1:(Walk.cons k4.symm Walk.nil).IsPath:=by simp [Walk.cons_isPath_iff,k4.ne.symm]
   have:=(hF.subsingleton_path v u).elim
    ⟨j.dropUntil v c,y.dropUntil c⟩ ⟨_,h1⟩
   exact _cA Subtype.val this
  have k6:=Walk.take_spec j c;have e:=_cA Walk.edges k6;rw [Walk.edges_append,k0,k1] at e;simp only [Walk.edges_cons,Walk.edges_nil] at e
  have ka:flip u=xor (flip v) (kb s(u,v)):=by
   dsimp only [flip];rw [← i,← e,f];simp [q,_yS]
  rw [ka]
  cases flip v <;> cases kb s(u,v) <;> rfl
 .
  have m:g.IsPath:=by
   rw [Walk.isPath_def]
   have k5:g.support=j.support ++ [v]:=by
    simp [g,Walk.support_append]
   rw [k5,List.nodup_append]
   refine ⟨y.support_nodup,List.nodup_singleton v,fun a ha b hb=>?_⟩
   rw [List.mem_singleton.mp hb];intro hab;exact c (hab▸ha)
  have k3:g=w v:=by
   have:=(hF.subsingleton_path (r v) v).elim ⟨g,m⟩ ⟨w v,x v⟩
   exact _cA Subtype.val this
  have e:=_cA Walk.edges k3
  rw [show g.edges=j.edges ++ [s(u,v)] by simp [g,Walk.edges_append]] at e
  have k9:flip v=xor (flip u) (kb s(u,v)):=by
   dsimp only [flip];rw [← e,f,i];simp [q]
  rw [k9]
  cases flip u <;> cases kb s(u,v) <;> rfl
theorem jm {G:qe V E} (va:G.q4)
  {M T:Finset E} (hM_pm:G.IsPerfectMatching M) (ve:T ⊆ M)
  (v8:∀ e∈T,
   (G.qh Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.qh Mᶜ).connectedComponentMk (G.ends e).2)
  (vc:Set.InjOn (fun e:E =>
   s((G.qh Mᶜ).connectedComponentMk (G.ends e).1,
    (G.qh Mᶜ).connectedComponentMk (G.ends e).2)) (T:Set E))
  (vb:(G.qv M T).IsAcyclic)
  (vd:∀ c:(G.qh Mᶜ).ConnectedComponent,
   Odd ((T:Set E)∩G.q7 M c).ncard↔Odd c.supp.ncard) :
  ∃ (b:E->Bool) (v9:E->Bool),
   ∀ v:V,∀ m∈M,m∈G.qa v ->
    ∀ f₁ f₂:E,f₁∈Mᶜ->f₂∈Mᶜ->f₁∈G.qa v->f₂∈G.qa v->f₁≠f₂ ->
     (m∉T->b f₁≠b f₂) /\
     (m∈T->b f₁=v9 m/\b f₂=v9 m):=by
 classical
 set Gc:=G.qh Mᶜ;set q:V->Gc.ConnectedComponent:=Gc.connectedComponentMk;let w:V->Prop:=fun v=>∃ e∈T,e∈G.qa v
 have k7:∀ c:Gc.ConnectedComponent,
   Even (c.supp.toFinset.filter fun v=>¬ w v).card:=by
  intro c;let Ac:Finset V:=c.supp.toFinset.filter fun v=>w v;let Bc:Finset V:=c.supp.toFinset.filter fun v=>¬ w v
  have kg:Ac.card=((T:Set E)∩G.q7 M c).ncard:=by
   rw [Set.ncard_eq_toFinset_card']
   symm
   refine _cB
    (fun e he =>
     if (G.ends e).1∈c.supp then (G.ends e).1 else (G.ends e).2)
    ?_ ?_ ?_
   .
    intro e he;rw [Set.mem_toFinset] at he;obtain ⟨a,k3⟩:=he
    refine _mF.mpr ⟨Set.mem_toFinset.mpr ?_,?_⟩
    .
     split_ifs with h1
     . exact h1
     . rcases k3 with ⟨h1',_⟩ | ⟨_,h2'⟩;exact False.elim (h1 h1');exact h2'
    .
     refine ⟨e,a,(qb G _ e).mpr ?_⟩
     split_ifs <;> simp
   .
    intro e₁ he1 e₂ he2 kv;rw [Set.mem_toFinset] at he1 he2;set v:=if (G.ends e₁).1∈c.supp then (G.ends e₁).1 else (G.ends e₁).2
    have ko:e₁∈M∩G.qa v:=_mN.mpr
     ⟨ve he1.1,(qb G v e₁).mpr (by dsimp [v];split_ifs <;> simp)⟩
    have kl:e₂∈M∩G.qa v:=_mN.mpr
     ⟨ve he2.1,(qb G v e₂).mpr (by
      have v6:v=if (G.ends e₂).1∈c.supp then (G.ends e₂).1 else (G.ends e₂).2:=kv
      rw [v6];split_ifs <;> simp)⟩
    obtain ⟨kk,x⟩:=_c1.mp (hM_pm v);rw [x,_mS] at ko kl;exact ko.trans kl.symm
   .
    intro v hv;obtain ⟨k9,e,a,k6⟩:=_mF.mp hv;have hvc':v∈c.supp:=Set.mem_toFinset.mp k9;have u:=v8 e a
    have k3:e∈G.q7 M c:=by
     rw [qb] at k6;simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff];have kf:q v=c:=(ConnectedComponent.mem_supp_iff _ _).mp hvc'
     rcases k6 with h1 | h2
     . exact Or.inl ⟨h1.symm▸kf,fun h2=>u ((h1.symm▸kf).trans h2.symm)⟩
     . exact Or.inr ⟨fun h1=>u (h1.trans (h2.symm▸kf).symm),h2.symm▸kf⟩
    refine ⟨e,Set.mem_toFinset.mpr ⟨a,k3⟩,?_⟩
    rw [qb] at k6
    rcases k6 with h1 | h2
    . rw [if_pos (h1.symm▸hvc'),h1]
    .
     have kt:(G.ends e).1∉c.supp:=by
      intro h1;have v4:q (G.ends e).1=c:=(ConnectedComponent.mem_supp_iff _ _).mp h1;have v5:q (G.ends e).2=c:=(ConnectedComponent.mem_supp_iff _ _).mp (h2.symm▸hvc');exact u (v4.trans v5.symm)
     rw [if_neg kt,h2]
  have v1:Ac.card + Bc.card=c.supp.ncard:=by
   rw [Set.ncard_eq_toFinset_card'];exact Finset.card_filter_add_card_filter_not _
  have kq:=vd c;rw [← kg] at kq;change Even Bc.card;rw [Nat.even_iff];simp only [Nat.odd_iff] at kq;omega
 have ka:∀ c:Gc.ConnectedComponent,
   ∃ bc:E->Bool,∀ v:V,v∈c.supp ->
    ∀ f₁ f₂:E,f₁∈Mᶜ->f₂∈Mᶜ->f₁∈G.qa v->f₂∈G.qa v->f₁≠f₂ ->
     (bc f₁≠bc f₂↔¬ w v):=by
  intro c
  obtain ⟨bc,ki⟩:=qdj va hM_pm c
   (c.supp.toFinset.filter fun v=>¬ w v)
   (fun v hv=>Set.mem_toFinset.mp (_mF.mp hv).1)
   (k7 c)
  refine ⟨bc,fun v hv f₁ f₂ h1 h2 h3 h4 h5=>?_⟩
  rw [ki v hv f₁ f₂ h1 h2 h3 h4 h5];simp [Set.mem_toFinset.mpr hv]
 choose bc ki using ka
 let b₀:E->Bool:=fun f=>bc (q (G.ends f).1) f
 have r:∀ (v:V) (f:E),f∈Mᶜ->f∈G.qa v->b₀ f=bc (q v) f:=by
  intro v f i o
  have k2:q (G.ends f).1=q v:=by
   rw [qb] at o
   rcases o with h1 | h2
   . rw [h1]
   . exact ConnectedComponent.sound (Adj.reachable ⟨f,i,Or.inl ⟨rfl,h2⟩⟩)
  simp only [b₀,k2]
 have y:∀ v:V,∃ f:E,f∈Mᶜ/\f∈G.qa v:=by
  intro v
  have kw:Disjoint (M∩G.qa v) (Mᶜ∩G.qa v) :=
   disjoint_compl_right.mono _iSl _iSl
  have kc:(M∩G.qa v)∪(Mᶜ∩G.qa v)=G.qa v:=by
   rw [← _uId,_uC,_uI]
  have hc:=_cA Finset.card kc;rw [_cU kw,hM_pm v,va v] at hc
  have ky:0 < (Mᶜ∩G.qa v).card:=by omega
  obtain ⟨f,hf⟩:=_cPs.mp ky;exact ⟨f,_mN.mp hf⟩
 let p:V->Bool:=fun v=>b₀ (_cCh (y v))
 have t:∀ v:V,w v->∀ f:E,f∈Mᶜ->f∈G.qa v->b₀ f=p v:=by
  intro v kd f i o;set f₀:=_cCh (y v);obtain ⟨k8,kn⟩:=_cCs (y v)
  by_cases kp:f=f₀
  . rw [kp]
  .
   have n:=ki (q v) v ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) f f₀ i k8 o kn kp;rw [← r v f i o,← r v f₀ k8 kn] at n
   by_contra v2
   exact (n.mp v2) kd
 let kb:Sym2 Gc.ConnectedComponent->Bool:=fun s =>
  if h:∃ e∈T,s(q (G.ends e).1,q (G.ends e).2)=s then
   let e:=_cCh h
   xor (p (G.ends e).1) (p (G.ends e).2)
  else false
 have k0:∀ e∈T,
   kb s(q (G.ends e).1,q (G.ends e).2)=xor (p (G.ends e).1) (p (G.ends e).2):=by
  intro e a
  have ks:∃ e'∈T,s(q (G.ends e').1,q (G.ends e').2)=s(q (G.ends e).1,q (G.ends e).2) :=
   ⟨e,a,rfl⟩
  simp only [kb,dif_pos ks];obtain ⟨v0,ke⟩:=_cCs ks;have kv:_cCh ks=e:=vc v0 a ke;rw [kv]
 obtain ⟨g,ku⟩:=qd3 (G.qv M T) vb kb;let b:E->Bool:=fun f=>xor (g (q (G.ends f).1)) (b₀ f);let v9:E->Bool:=fun e=>xor (g (q (G.ends e).1)) (p (G.ends e).1)
 have l:∀ (v:V) (f:E),f∈Mᶜ->f∈G.qa v ->
   b f=xor (g (q v)) (b₀ f):=by
  intro v f i o
  have k2:q (G.ends f).1=q v:=by
   rw [qb] at o
   rcases o with h1 | h2
   . rw [h1]
   . exact ConnectedComponent.sound (Adj.reachable ⟨f,i,Or.inl ⟨rfl,h2⟩⟩)
  simp only [b,k2]
 refine ⟨b,v9,?_⟩
 intro v m v3 kh f₁ f₂ k j k5 k4 kz;rw [l v f₁ k k5,l v f₂ j k4];constructor
 .
  intro hmNotT
  have kj:¬ w v:=by
   rintro ⟨e,a,k6⟩;have km:e∈M∩G.qa v:=_mN.mpr ⟨ve a,k6⟩;have kr:m∈M∩G.qa v:=_mN.mpr ⟨v3,kh⟩;obtain ⟨kk,x⟩:=_c1.mp (hM_pm v);rw [x,_mS] at km kr;exact hmNotT (kr.trans km.symm▸a)
  have v7:b₀ f₁≠b₀ f₂:=by
   have n:=ki (q v) v ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) f₁ f₂ k j k5 k4 kz;rw [← r v f₁ k k5,← r v f₂ j k4] at n;exact n.mpr kj
  cases g (q v) <;> cases h1:b₀ f₁ <;> cases h2:b₀ f₂ <;> simp_all
 .
  intro hmT;have kd:w v:=⟨m,hmT,kh⟩;rw [t v kd f₁ k k5,t v kd f₂ j k4,and_self];rw [qb] at kh
  rcases kh with h1 | h2
  . simp only [v9,h1]
  .
   have kx:(G.qv M T).Adj (q (G.ends m).1) (q (G.ends m).2) :=
    ⟨v8 m hmT,m,hmT,Or.inl ⟨rfl,rfl⟩⟩
   have k1:=ku _ _ kx;rw [k0 m hmT] at k1;rw [← h2];dsimp only [v9];generalize g (q (G.ends m).1)=a1 at k1 ⊢;generalize g (q (G.ends m).2)=a2 at k1 ⊢;generalize p (G.ends m).1=l1 at k1 ⊢;generalize p (G.ends m).2=l2 at k1 ⊢
   cases a1 <;> cases a2 <;> cases l1 <;> cases l2 <;> simp_all
private lemma qy {a b:Bool} (h:a≠b):b=!a:=by
 cases a <;> cases b <;> simp_all
lemma qbz {S:Finset (Finset (Fin 13))} {a b c:Fin 13}
  (h:({a,b,c}:Finset (Fin 13))∈S):({b,a,c}:Finset (Fin 13))∈S:=by
 rwa [show ({b,a,c}:Finset (Fin 13))={a,b,c} by ext x;simp;tauto]
lemma xk {S:Finset (Finset (Fin 13))} {a b c:Fin 13}
  (h:({a,b,c}:Finset (Fin 13))∈S):({a,c,b}:Finset (Fin 13))∈S:=by
 rwa [show ({a,c,b}:Finset (Fin 13))={a,b,c} by ext x;simp;tauto]
lemma qcl {S:Finset (Finset (Fin 13))} {a b c:Fin 13}
  (h:({a,b,c}:Finset (Fin 13))∈S):({c,b,a}:Finset (Fin 13))∈S:=by
 rwa [show ({c,b,a}:Finset (Fin 13))={a,b,c} by ext x;simp;tauto]
lemma qea {S:Finset (Finset (Fin 13))} {a b c:Fin 13}
  (h:({a,b,c}:Finset (Fin 13))∈S):({b,c,a}:Finset (Fin 13))∈S:=by
 rwa [show ({b,c,a}:Finset (Fin 13))={a,b,c} by ext x;simp;tauto]
lemma qfn {S:Finset (Finset (Fin 13))} {a b c:Fin 13}
  (h:({a,b,c}:Finset (Fin 13))∈S):({c,a,b}:Finset (Fin 13))∈S:=by
 rwa [show ({c,a,b}:Finset (Fin 13))={a,b,c} by ext x;simp;tauto]
lemma qeg (a b c:Fin 13):({a,b,c}:Finset (Fin 13)).card ≤ 3 :=
 (_cIn _ _).trans (by have:=_cIn b {c};simp at this;omega)
lemma qef (a b c d:Fin 13):({a,b,c,d}:Finset (Fin 13)).card ≤ 4 :=
 (_cIn _ _).trans (by have:=qeg b c d;omega)
lemma qfh (a b c d e:Fin 13):({a,b,c,d,e}:Finset (Fin 13)).card ≤ 5 :=
 (_cIn _ _).trans (by have:=qef b c d e;omega)
def qj (G:qe V E):Prop :=
 ∀ U:Finset V,U.Nonempty->Uᶜ.Nonempty->2 ≤ (G.qc U).card
omit [Fintype V] [DecidableEq E] in
lemma qi (G:qe V E) (U:Finset V) (e:E) :
  e∈G.qg U↔(G.ends e).1∈U/\(G.ends e).2∈U:=by
 simp [qg]
def ql (G:qe V E) (U:Finset V) (e:E):V :=
 if (G.ends e).1∈U then (G.ends e).1 else (G.ends e).2
omit [Fintype V] [DecidableEq E] in
lemma zh {G:qe V E} {U:Finset V} {e:E} (he:e∈G.qc U) :
  G.ql U e∈U:=by
 rw [qd] at he;unfold ql
 rcases he with ⟨h1,_⟩ | ⟨h1,h2⟩
 . rwa [if_pos h1]
 . rwa [if_neg h1]
omit [Fintype V] [DecidableEq E] in
lemma qn {G:qe V E} {U:Finset V} {e:E} {v:V}
  (he:e∈G.qc U) (hv:v∈U) :
  e∈G.qa v↔v=G.ql U e:=by
 rw [qd] at he;rw [qb];unfold ql
 rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
 .
  rw [if_pos h1];constructor
  .
   rintro (rfl | rfl)
   . rfl
   . exact False.elim (h2 hv)
  . rintro rfl;exact Or.inl rfl
 .
  rw [if_neg h1];constructor
  .
   rintro (rfl | rfl)
   . exact False.elim (h1 hv)
   . rfl
  . rintro rfl;exact Or.inr rfl
omit [Fintype V] [DecidableEq E] in
lemma qz {G:qe V E} {U:Finset V} {e:E} (he:e∈G.qc U) :
  e∈G.qa (G.ql U e) :=
 (qn he (zh he)).mpr rfl
lemma xq {G:qe V E}
  (k5:G.q4) (k6:G.qj)
  {U:Finset V} (hU:U.Nonempty) (hUc:Uᶜ.Nonempty)
  {e₁ e₂:E} (hne:e₁≠e₂) (k4:G.qc U={e₁,e₂}) :
  2 ≤ U.card/\G.ql U e₁≠G.ql U e₂:=by
 have c:2 ≤ U.card:=by
  by_contra hlt
  have h1:U.card=1:=by
   have k1:0 < U.card:=_cPs.mpr hU;omega
  obtain ⟨v,rfl⟩:=_c1.mp h1;have n:=G.jf v;rw [k4] at n;have hc:=_cA Finset.card n;rw [_cP hne,k5 v] at hc;omega
 refine ⟨c,?_⟩
 intro j;set u:V:=G.ql U e₁;have q:e₁∈G.qc U:=k4▸_mIs e₁ {e₂};have r:e₂∈G.qc U:=k4▸_mIm (_mSs e₂);have k0:u∈U:=zh q;have a:e₁∈G.qa u:=qz q
 have b:e₂∈G.qa u:=by
  rw [j];exact qz r
 set U':Finset V:=U.erase u
 have f:U'.Nonempty:=by
  rw [_nNe];intro o;have hc:U'.card=U.card - 1:=_cEr k0;rw [o,_cE] at hc;omega
 have y:U'ᶜ.Nonempty:=⟨u,_mC.mpr (Finset.notMem_erase u U)⟩;have i:2 ≤ (G.qc U').card:=k6 U' f y
 have t:G.qc U' ⊆ ((G.qa u).erase e₁).erase e₂:=by
  intro e he
  have w:e≠e₁:=by
   intro h;rw [h] at he;rw [qd] at he q
   rcases q with ⟨h1U,h2nU⟩ | ⟨h1nU,h2U⟩
   .
    have g:(G.ends e₁).1=u:=by unfold u ql;rw [if_pos h1U]
    have h1nU':(G.ends e₁).1∉U':=by rw [g];exact Finset.notMem_erase u U
    have h2nU':(G.ends e₁).2∉U':=fun hm=>h2nU (Finset.mem_of_mem_erase hm);tauto
   .
    have k:(G.ends e₁).2=u:=by unfold u ql;rw [if_neg h1nU]
    have h1nU':(G.ends e₁).1∉U':=fun hm=>h1nU (Finset.mem_of_mem_erase hm)
    have h2nU':(G.ends e₁).2∉U':=by rw [k];exact Finset.notMem_erase u U
    tauto
  have x:e≠e₂:=by
   intro h;rw [h] at he;rw [qd] at he r
   rcases r with ⟨h1U,h2nU⟩ | ⟨h1nU,h2U⟩
   .
    have g:(G.ends e₂).1=u:=by
     have:G.ql U e₂=(G.ends e₂).1:=by unfold ql;rw [if_pos h1U]
     exact this.symm.trans j.symm
    have h1nU':(G.ends e₂).1∉U':=by rw [g];exact Finset.notMem_erase u U
    have h2nU':(G.ends e₂).2∉U':=fun hm=>h2nU (Finset.mem_of_mem_erase hm);tauto
   .
    have k:(G.ends e₂).2=u:=by
     have:G.ql U e₂=(G.ends e₂).2:=by unfold ql;rw [if_neg h1nU]
     exact this.symm.trans j.symm
    have h1nU':(G.ends e₂).1∉U':=fun hm=>h1nU (Finset.mem_of_mem_erase hm)
    have h2nU':(G.ends e₂).2∉U':=by rw [k];exact Finset.notMem_erase u U
    tauto
  refine _mE.mpr ⟨x,_mE.mpr ⟨w,?_⟩⟩
  by_contra p
  rw [qb] at p;push Not at p;rw [qd] at he
  have l:e∈G.qc U:=by
   rw [qd]
   rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . refine Or.inl ⟨Finset.mem_of_mem_erase h1,fun hm=>h2 (_mE.mpr ⟨p.2,hm⟩)⟩
   . refine Or.inr ⟨fun hm=>h1 (_mE.mpr ⟨p.1,hm⟩),Finset.mem_of_mem_erase h2⟩
  rw [k4,_mI,_mS] at l
  rcases l with rfl | rfl
  . exact w rfl
  . exact x rfl
 have k2:(G.qc U').card ≤ 1:=by
  have k3:=_cL t;have m:e₂∈(G.qa u).erase e₁:=_mE.mpr ⟨hne.symm,b⟩;have hc2:=_cEr m;have hc1:=_cEr a;rw [k5 u] at hc1;omega
 omega
theorem j7 {G:qe V E}
  (w:G.q4) (y:G.qj)
  {U:Finset V} (hU:U.Nonempty) (a:Uᶜ.Nonempty)
  {e₁ e₂:E} (hne:e₁≠e₂) (x:G.qc U={e₁,e₂}) :
  2 ≤ U.card/\2 ≤ Uᶜ.card /\
  G.ql U e₁≠G.ql U e₂ /\
  G.ql Uᶜ e₁≠G.ql Uᶜ e₂:=by
 obtain ⟨v,q⟩:=xq w y hU a hne x;have r:G.qc Uᶜ={e₁,e₂}:=(G.qp U).trans x
 have t:(Uᶜ)ᶜ.Nonempty:=by rwa [compl_compl]
 obtain ⟨u,p⟩:=xq w y a t hne r;exact ⟨v,u,q,p⟩
def z6 (G:qe V E) (U:Finset V) (e₁ e₂:E)
  (he₁:e₁∈G.qc U) (he₂:e₂∈G.qc U)
  (hdisj:G.ql U e₁≠G.ql U e₂) :
  qe ↥U (Option ↥(G.qg U)) where
 ends:=fun
  | none=>(⟨G.ql U e₁,zh he₁⟩,⟨G.ql U e₂,zh he₂⟩)
  | some e =>
    (⟨(G.ends e.1).1,((qi G U e.1).mp e.2).1⟩,
    ⟨(G.ends e.1).2,((qi G U e.1).mp e.2).2⟩)
 loopless:=fun
  | none=>fun h=>hdisj (_cA Subtype.val h)
  | some e=>fun h=>G.loopless e.1 (_cA Subtype.val h)
theorem j8 {U:Finset V} (r:Uᶜ.Nonempty) :
  Fintype.card ↥U < Fintype.card V:=by
 rw [Fintype.card_coe];have p:U.card + Uᶜ.card=Fintype.card V:=Finset.card_add_card_compl U;have q:0 < Uᶜ.card:=_cPs.mpr r;omega
omit [Fintype V] in
theorem je {G:qe V E}
  (c:G.q4) {U:Finset V} {e₁ e₂:E}
  (b:G.qc U={e₁,e₂})
  (x:e₁∈G.qc U) (y:e₂∈G.qc U)
  (a:G.ql U e₁≠G.ql U e₂) :
  (G.z6 U e₁ e₂ x y a).q4:=by
 set G_L:=G.z6 U e₁ e₂ x y a;intro u;rw [← c u.1]
 by_cases v:u.1=G.ql U e₁
 .
  refine _cB
   (fun oe _=>match oe with | none=>e₁ | some e=>e.1) ?_ ?_ ?_
  .
   intro oe hoe
   cases oe with
   | none =>
    rw [v];exact qz x
   | some e =>
    rw [qb] at hoe ⊢
    rcases hoe with h1 | h2
    . exact Or.inl (_cA Subtype.val h1)
    . exact Or.inr (_cA Subtype.val h2)
  .
   intro oe1 hoe1 oe2 hoe2 heq
   cases oe1 with
   | none =>
    cases oe2 with
    | none=>rfl
    | some e =>
     exfalso;dsimp only at heq;have q:e₁∈G.qg U:=heq▸e.2;rw [qi] at q;rw [qd] at x;tauto
   | some e =>
    cases oe2 with
    | none =>
     exfalso;dsimp only at heq;have q:e₁∈G.qg U:=heq.symm▸e.2;rw [qi] at q;rw [qd] at x;tauto
    | some e' =>
     dsimp only at heq;exact _cA some (_sE heq)
  .
   intro e he
   by_cases h1:e=e₁
   .
    subst h1
    refine ⟨none,?_,rfl⟩
    rw [qb];exact Or.inl (_sE v.symm)
   .
    have p:e∉G.qc U:=by
     intro hc;rw [b,_mI,_mS] at hc
     rcases hc with rfl | rfl
     . exact h1 rfl
     .
      have:=(qn y u.2).mp he
      exact a (v.symm.trans this)
    have t:e∈G.qg U:=by
     rw [qi];rw [qd] at p;rw [qb] at he
     rcases he with ha | hb
     . exact ⟨ha.symm▸u.2,by by_contra hn;exact p (Or.inl ⟨ha.symm▸u.2,hn⟩)⟩
     . exact ⟨by by_contra hn;exact p (Or.inr ⟨hn,hb.symm▸u.2⟩),hb.symm▸u.2⟩
    refine ⟨some ⟨e,t⟩,?_,rfl⟩
    rw [qb] at he ⊢
    rcases he with ha | hb
    . exact Or.inl (_sE ha)
    . exact Or.inr (_sE hb)
 .
  by_cases w:u.1=G.ql U e₂
  .
   refine _cB
    (fun oe _=>match oe with | none=>e₂ | some e=>e.1) ?_ ?_ ?_
   .
    intro oe hoe
    cases oe with
    | none =>
     rw [w];exact qz y
    | some e =>
     rw [qb] at hoe ⊢
     rcases hoe with h1 | h2
     . exact Or.inl (_cA Subtype.val h1)
     . exact Or.inr (_cA Subtype.val h2)
   .
    intro oe1 hoe1 oe2 hoe2 heq
    cases oe1 with
    | none =>
     cases oe2 with
     | none=>rfl
     | some e =>
      exfalso;dsimp only at heq;have r:e₂∈G.qg U:=heq▸e.2;rw [qi] at r;rw [qd] at y;tauto
    | some e =>
     cases oe2 with
     | none =>
      exfalso;dsimp only at heq;have r:e₂∈G.qg U:=heq.symm▸e.2;rw [qi] at r;rw [qd] at y;tauto
     | some e' =>
      dsimp only at heq;exact _cA some (_sE heq)
   .
    intro e he
    by_cases h2:e=e₂
    .
     subst h2
     refine ⟨none,?_,rfl⟩
     rw [qb];exact Or.inr (_sE w.symm)
    .
     have p:e∉G.qc U:=by
      intro hc;rw [b,_mI,_mS] at hc
      rcases hc with rfl | rfl
      . exact v ((qn x u.2).mp he)
      . exact h2 rfl
     have t:e∈G.qg U:=by
      rw [qi];rw [qd] at p;rw [qb] at he
      rcases he with ha | hb
      . exact ⟨ha.symm▸u.2,by by_contra hn;exact p (Or.inl ⟨ha.symm▸u.2,hn⟩)⟩
      . exact ⟨by by_contra hn;exact p (Or.inr ⟨hn,hb.symm▸u.2⟩),hb.symm▸u.2⟩
     refine ⟨some ⟨e,t⟩,?_,rfl⟩
     rw [qb] at he ⊢
     rcases he with ha | hb
     . exact Or.inl (_sE ha)
     . exact Or.inr (_sE hb)
  .
   refine _cB
    (fun oe _=>match oe with | none=>e₁ | some e=>e.1) ?_ ?_ ?_
   .
    intro oe hoe
    cases oe with
    | none =>
     exfalso;rw [qb] at hoe
     rcases hoe with h1 | h2
     . exact v (_cA Subtype.val h1.symm)
     . exact w (_cA Subtype.val h2.symm)
    | some e =>
     rw [qb] at hoe ⊢
     rcases hoe with h1 | h2
     . exact Or.inl (_cA Subtype.val h1)
     . exact Or.inr (_cA Subtype.val h2)
   .
    intro oe1 hoe1 oe2 hoe2 heq
    cases oe1 with
    | none =>
     exfalso;rw [qb] at hoe1
     rcases hoe1 with h1 | h2
     . exact v (_cA Subtype.val h1.symm)
     . exact w (_cA Subtype.val h2.symm)
    | some e =>
     cases oe2 with
     | none =>
      exfalso;rw [qb] at hoe2
      rcases hoe2 with h1 | h2
      . exact v (_cA Subtype.val h1.symm)
      . exact w (_cA Subtype.val h2.symm)
     | some e' =>
      dsimp only at heq;exact _cA some (_sE heq)
   .
    intro e he
    have p:e∉G.qc U:=by
     intro hc;rw [b,_mI,_mS] at hc
     rcases hc with rfl | rfl
     . exact v ((qn x u.2).mp he)
     . exact w ((qn y u.2).mp he)
    have t:e∈G.qg U:=by
     rw [qi];rw [qd] at p;rw [qb] at he
     rcases he with ha | hb
     . exact ⟨ha.symm▸u.2,by by_contra hn;exact p (Or.inl ⟨ha.symm▸u.2,hn⟩)⟩
     . exact ⟨by by_contra hn;exact p (Or.inr ⟨hn,hb.symm▸u.2⟩),hb.symm▸u.2⟩
    refine ⟨some ⟨e,t⟩,?_,rfl⟩
    rw [qb] at he ⊢
    rcases he with ha | hb
    . exact Or.inl (_sE ha)
    . exact Or.inr (_sE hb)
theorem zi {G:qe V E}
  (k0:G.qj) {U:Finset V} (k1:Uᶜ.Nonempty)
  {e₁ e₂:E} (o:G.qc U={e₁,e₂})
  (l:e₁∈G.qc U) (m:e₂∈G.qc U)
  (n:G.ql U e₁≠G.ql U e₂) :
  (G.z6 U e₁ e₂ l m n).qj:=by
 set G_L:=G.z6 U e₁ e₂ l m n;let u₁:↥U:=⟨G.ql U e₁,zh l⟩;let u₂:↥U:=⟨G.ql U e₂,zh m⟩
 have v:∀ A:Finset ↥U,A.Nonempty->Aᶜ.Nonempty->u₂∉A ->
   2 ≤ (G_L.qc A).card:=by
  intro A hA g r;let A_V:Finset V:=A.map ⟨Subtype.val,Subtype.val_injective⟩
  have p:∀ x:V,x∈A_V↔∃ hx:x∈U,(⟨x,hx⟩:↥U)∈A:=by
   intro x;simp only [A_V,Finset.mem_map,Function.Embedding.coeFn_mk]
   exact ⟨fun ⟨⟨a,ha'⟩,ha,hax⟩=>by dsimp only at hax;subst hax;exact ⟨ha',ha⟩,
      fun ⟨hx,ha⟩=>⟨⟨x,hx⟩,ha,rfl⟩⟩
  have q:A_V ⊆ U:=fun x hx=>((p x).mp hx).1
  have c:A_V.Nonempty:=by
   obtain ⟨a,ha⟩:=hA;exact ⟨a.1,(p a.1).mpr ⟨a.2,ha⟩⟩
  have y:A_Vᶜ.Nonempty:=by
   obtain ⟨w,hw⟩:=k1;exact ⟨w,_mC.mpr fun hm=>(_mC.mp hw) (q hm)⟩
  have k:2 ≤ (G.qc A_V).card:=k0 A_V c y
  have h:(G_L.qc A).card=(G.qc A_V).card:=by
   refine _cB
    (fun oe _=>match oe with | none=>e₁ | some e=>e.1) ?_ ?_ ?_
   .
    intro oe hoe
    cases oe with
    | none =>
     rw [qd] at hoe
     have f:u₁∈A:=by
      rcases hoe with ⟨h1,_⟩ | ⟨_,h2⟩
      . exact h1
      . exact False.elim (r h2)
     rw [qd] at l ⊢
     rcases l with ⟨h1U,h2nU⟩ | ⟨h1nU,h2U⟩
     .
      refine Or.inl ⟨(p _).mpr ⟨h1U,?_⟩,fun hm=>h2nU (q hm)⟩
      have:(⟨(G.ends e₁).1,h1U⟩:↥U)=u₁ :=
       _sE (show (G.ends e₁).1=G.ql U e₁ by unfold ql;rw [if_pos h1U])
      rwa [this]
     .
      refine Or.inr ⟨fun hm=>h1nU (q hm),(p _).mpr ⟨h2U,?_⟩⟩
      have:(⟨(G.ends e₁).2,h2U⟩:↥U)=u₁ :=
       _sE (show (G.ends e₁).2=G.ql U e₁ by unfold ql;rw [if_neg h1nU])
      rwa [this]
    | some e =>
     rw [qd] at hoe ⊢
     rcases hoe with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . refine Or.inl ⟨(p _).mpr ⟨_,h1⟩,fun hm=>h2 ((p _).mp hm).2⟩
     . refine Or.inr ⟨fun hm=>h1 ((p _).mp hm).2,(p _).mpr ⟨_,h2⟩⟩
   .
    intro oe1 hoe1 oe2 hoe2 heq
    cases oe1 with
    | none =>
     cases oe2 with
     | none=>rfl
     | some e =>
      exfalso;dsimp only at heq;have h1:e₁∈G.qg U:=heq▸e.2;rw [qi] at h1;rw [qd] at l;tauto
    | some e =>
     cases oe2 with
     | none =>
      exfalso;dsimp only at heq;have h1:e₁∈G.qg U:=heq.symm▸e.2;rw [qi] at h1;rw [qd] at l;tauto
     | some e' =>
      dsimp only at heq;exact _cA some (_sE heq)
   .
    intro e he
    by_cases b:e∈G.qc U
    .
     rw [o,_mI,_mS] at b
     rcases b with heq1 | heq2
     .
      rw [heq1] at he ⊢
      have f:u₁∈A:=by
       rw [qd] at he l
       rcases l with ⟨h1U,h2nU⟩ | ⟨h1nU,h2U⟩
       .
        have u:(G.ends e₁).1∈A_V:=by
         rcases he with ⟨ha,_⟩ | ⟨_,hb⟩
         . exact ha
         . exact False.elim (h2nU (q hb))
        have:(⟨(G.ends e₁).1,h1U⟩:↥U)=u₁ :=
         _sE (show (G.ends e₁).1=G.ql U e₁ by unfold ql;rw [if_pos h1U])
        rw [← this];exact ((p _).mp u).2
       .
        have t:(G.ends e₁).2∈A_V:=by
         rcases he with ⟨ha,_⟩ | ⟨_,hb⟩
         . exact False.elim (h1nU (q ha))
         . exact hb
        have:(⟨(G.ends e₁).2,h2U⟩:↥U)=u₁ :=
         _sE (show (G.ends e₁).2=G.ql U e₁ by unfold ql;rw [if_neg h1nU])
        rw [← this];exact ((p _).mp t).2
      refine ⟨none,?_,rfl⟩
      rw [qd];exact Or.inl ⟨f,r⟩
     .
      exfalso;rw [heq2] at he;rw [qd] at he m
      rcases m with ⟨h1U,h2nU⟩ | ⟨h1nU,h2U⟩
      .
       rcases he with ⟨ha,_⟩ | ⟨_,hb⟩
       .
        have:(⟨(G.ends e₂).1,h1U⟩:↥U)=u₂ :=
         _sE (show (G.ends e₂).1=G.ql U e₂ by unfold ql;rw [if_pos h1U])
        exact r (this▸((p _).mp ha).2)
       . exact h2nU (q hb)
      .
       rcases he with ⟨ha,_⟩ | ⟨_,hb⟩
       . exact h1nU (q ha)
       .
        have:(⟨(G.ends e₂).2,h2U⟩:↥U)=u₂ :=
         _sE (show (G.ends e₂).2=G.ql U e₂ by unfold ql;rw [if_neg h1nU])
        exact r (this▸((p _).mp hb).2)
    .
     have i:e∈G.qg U:=by
      rw [qi];rw [qd] at he b
      rcases he with ⟨u,_⟩ | ⟨_,t⟩
      . exact ⟨q u,by by_contra hn;exact b (Or.inl ⟨q u,hn⟩)⟩
      . exact ⟨by by_contra hn;exact b (Or.inr ⟨hn,q t⟩),q t⟩
     refine ⟨some ⟨e,i⟩,?_,rfl⟩
     rw [qd] at he ⊢
     rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact Or.inl ⟨((p _).mp h1).2,fun hm=>h2 ((p _).mpr ⟨_,hm⟩)⟩
     . exact Or.inr ⟨fun hm=>h1 ((p _).mpr ⟨_,hm⟩),((p _).mp h2).2⟩
  omega
 intro A hA g
 by_cases j:u₂∈A
 .
  rw [← G_L.qp A]
  exact v Aᶜ g (by rwa [compl_compl]) (fun hm=>(_mC.mp hm) j)
 . exact v A hA g j
omit [Fintype V] in
lemma zx {G:qe V E}
  {U:Finset V} {e₁ e₂:E}
  (g:G.qc U={e₁,e₂})
  (a:e₁∈G.qc U) (b:e₂∈G.qc U)
  (f:G.ql U e₁≠G.ql U e₂)
  (color_L:Option ↥(G.qg U)->Fin 13) (color:E->Fin 13)
  (w:∀ (e:E) (he:e∈G.qg U),color e=color_L (some ⟨e,he⟩))
  (x:color e₁=color_L none)
  (y:color e₂=color_L none)
  (u:↥U) :
  (G.qa u.1).image color =
   ((G.z6 U e₁ e₂ a b f).qa u).image color_L:=by
 ext c;simp only [_mG];constructor
 .
  rintro ⟨e,he,rfl⟩
  by_cases p:e∈G.qc U
  .
   rw [g,_mI,_mS] at p
   rcases p with heq1 | heq2
   .
    rw [heq1] at he ⊢;have v:u.1=G.ql U e₁:=(qn a u.2).mp he
    refine ⟨none,?_,x.symm⟩
    rw [qb];exact Or.inl (_sE v.symm)
   .
    rw [heq2] at he ⊢;have t:u.1=G.ql U e₂:=(qn b u.2).mp he
    refine ⟨none,?_,y.symm⟩
    rw [qb];exact Or.inr (_sE t.symm)
  .
   have r:e∈G.qg U:=by
    rw [qi];rw [qd] at p;rw [qb] at he
    rcases he with ha | hb
    . exact ⟨ha.symm▸u.2,by by_contra hn;exact p (Or.inl ⟨ha.symm▸u.2,hn⟩)⟩
    . exact ⟨by by_contra hn;exact p (Or.inr ⟨hn,hb.symm▸u.2⟩),hb.symm▸u.2⟩
   refine ⟨some ⟨e,r⟩,?_,(w e r).symm⟩
   rw [qb] at he ⊢
   rcases he with ha | hb
   . exact Or.inl (_sE ha)
   . exact Or.inr (_sE hb)
 .
  rintro ⟨oe,q,rfl⟩
  cases oe with
  | none =>
   rw [qb] at q
   rcases q with h1 | h2
   .
    have v:u.1=G.ql U e₁:=(_cA Subtype.val h1).symm;exact ⟨e₁,v.symm▸qz a,x⟩
   .
    have t:u.1=G.ql U e₂:=(_cA Subtype.val h2).symm;exact ⟨e₂,t.symm▸qz b,y⟩
  | some e =>
   refine ⟨e.1,?_,w e.1 e.2⟩
   rw [qb] at q ⊢
   rcases q with h1 | h2
   . exact Or.inl (_cA Subtype.val h1)
   . exact Or.inr (_cA Subtype.val h2)
lemma qdl {S:Finset (Finset (Fin 13))} {xi a1 b1 b2 a2:Fin 13}
  (h1:({xi,a1,a2}:Finset (Fin 13))∈S) (h2:({xi,b1,b2}:Finset (Fin 13))∈S)
  (p₁ p₂:Bool) :
  ({xi,jn a1 b1 b2 a2 p₁ p₂,jn a1 b1 b2 a2 (!p₁) (!p₂)}:Finset (Fin 13))∈S:=by
 cases p₁ <;> cases p₂ <;> dsimp only [jn]
 . exact h1
 . exact h2
 . exact xk h2
 . exact xk h1
lemma qei {S:Finset (Finset (Fin 13))} {a1 b1 b2 a2 g1 g2:Fin 13}
  (h3:({g1,a1,b1}:Finset (Fin 13))∈S) (h4:({g2,a2,b2}:Finset (Fin 13))∈S)
  (p₁ p₂:Bool) :
  ({if p₁ then g2 else g1,jn a1 b1 b2 a2 p₁ p₂,jn a1 b1 b2 a2 p₁ (!p₂)}:Finset (Fin 13))∈S:=by
 cases p₁ <;> cases p₂ <;> dsimp only [jn]
 . exact h3
 . exact xk h3
 . exact xk h4
 . exact h4
lemma qeh {S:Finset (Finset (Fin 13))} {a1 b1 b2 a2 d:Fin 13}
  (h5:({d,a2,b1}:Finset (Fin 13))∈S) (h6:({d,a1,b2}:Finset (Fin 13))∈S)
  (p₁ p₂:Bool) :
  ({d,jn a1 b1 b2 a2 p₁ p₂,jn a1 b1 b2 a2 (!p₁) p₂}:Finset (Fin 13))∈S:=by
 cases p₁ <;> cases p₂ <;> dsimp only [jn]
 . exact h6
 . exact xk h5
 . exact xk h6
 . exact h5
theorem qar (S:Finset (Finset (Fin 13)))
  (ki:zc S) (c_target:Fin 13)
  {G:qe V E} (kh:G.q4) {e0:E} (D:jp G e0) :
  ∃ color:E->Fin 13,G.zp S color/\color e0=c_target:=by
 classical
 let p:=ki.c14 c_target
 have kf:G.qv D.M D.T1 ≤ G.qv D.M D.S1:=fun _ _ ⟨hne,e,he,h⟩ =>
  ⟨hne,e,D.hT1_sub he,h⟩
 have kg:G.qv D.M D.T2 ≤ G.qv D.M D.S2:=fun _ _ ⟨hne,e,he,h⟩ =>
  ⟨hne,e,D.hT2_sub he,h⟩
 obtain ⟨b₁,tVal1,hb₁⟩:=jm kh D.hM_pm
  (D.hT1_sub.trans D.hS1_M) (fun e he=>D.hS1_nl e (D.hT1_sub he))
  (D.hS1_inj.mono D.hT1_sub) (D.hS1_ac.anti kf) D.hT1_odd
 obtain ⟨b₂,tVal2,hb₂⟩:=jm kh D.hM_pm
  (D.hT2_sub.trans D.hS2_M) (fun e he=>D.hS2_nl e (D.hT2_sub he))
  (D.hS2_inj.mono D.hT2_sub) (D.hS2_ac.anti kg) D.hT2_odd
 have k1:Disjoint D.T1 D.T2:=D.hdisj12.mono_left D.hT1_sub
 let color:E->Fin 13:=fun e =>
  if e∈D.M then
   if e∈D.T1 then (if tVal1 e then p.g2 else p.g1)
   else if e∈D.T2 then p.d
   else c_target
  else
   jn p.a1 p.b1 p.b2 p.a2 (b₁ e) (b₂ e)
 refine ⟨color,?_,?_⟩
 .
  intro v;obtain ⟨m,l⟩:=_c1.mp (D.hM_pm v);have c:m∈D.M∩G.qa v:=l.symm▸_mSs m;have k:m∈D.M:=(_mN.mp c).1;have ke:m∈G.qa v:=(_mN.mp c).2
  have j:(D.Mᶜ∩G.qa v).card=2:=by
   have kb:Disjoint (D.M∩G.qa v) (D.Mᶜ∩G.qa v) :=
    disjoint_compl_right.mono _iSl _iSl
   have r:(D.M∩G.qa v)∪(D.Mᶜ∩G.qa v)=G.qa v:=by
    rw [← _uId,_uC,_uI]
   have hc:=_cA Finset.card r;rw [_cU kb,D.hM_pm v,kh v] at hc;omega
  obtain ⟨f₁,f₂,k2,w⟩:=_c2.mp j;have y:f₁∈D.Mᶜ∩G.qa v:=w.symm▸_mIs f₁ {f₂}
  have x:f₂∈D.Mᶜ∩G.qa v :=
   w.symm▸_mIm (_mSs f₂)
  have b:f₁∈D.Mᶜ:=(_mN.mp y).1;have k4:f₁∈G.qa v:=(_mN.mp y).2;have a:f₂∈D.Mᶜ:=(_mN.mp x).1;have k3:f₂∈G.qa v:=(_mN.mp x).2
  have n:G.qa v={m,f₁,f₂}:=by
   have r:(D.M∩G.qa v)∪(D.Mᶜ∩G.qa v)=G.qa v:=by
    rw [← _uId,_uC,_uI]
   rw [← r,l,w];ext e;simp only [_mUn,_mI,_mS]
  rw [n,_iI,_iI,_iS]
  have kd:color f₁=jn p.a1 p.b1 p.b2 p.a2 (b₁ f₁) (b₂ f₁):=by
   dsimp only [color];rw [if_neg (_mC.mp b)]
  have kc:color f₂=jn p.a1 p.b1 p.b2 p.a2 (b₁ f₂) (b₂ f₂):=by
   dsimp only [color];rw [if_neg (_mC.mp a)]
  rw [kd,kc];obtain ⟨g,k5⟩:=hb₁ v m k ke f₁ f₂ b a k4 k3 k2;obtain ⟨f,ka⟩:=hb₂ v m k ke f₁ f₂ b a k4 k3 k2
  by_cases q:m∈D.T1
  .
   have o:m∉D.T2:=_dL.mp k1 q;obtain ⟨k6,k7⟩:=k5 q;have t:b₂ f₂=!(b₂ f₁):=qy (f o)
   have k0:color m=if tVal1 m then p.g2 else p.g1:=by
    dsimp only [color];rw [if_pos k,if_pos q]
   rw [k0,k6,k7,t];exact qei p.h3 p.h4 (tVal1 m) (b₂ f₁)
  .
   by_cases i:m∈D.T2
   .
    obtain ⟨k8,k9⟩:=ka i;have u:b₁ f₂=!(b₁ f₁):=qy (g q)
    have k0:color m=p.d:=by
     dsimp only [color];rw [if_pos k,if_neg q,if_pos i]
    rw [k0,u,k8,k9];exact qeh p.h5 p.h6 (b₁ f₁) (tVal2 m)
   .
    have u:b₁ f₂=!(b₁ f₁):=qy (g q);have t:b₂ f₂=!(b₂ f₁):=qy (f i)
    have k0:color m=c_target:=by
     dsimp only [color];rw [if_pos k,if_neg q,if_neg i]
    rw [k0,u,t];exact qdl p.h1 p.h2 (b₁ f₁) (b₂ f₁)
 .
  dsimp only [color]
  rw [if_pos D.he0_M,if_neg (fun h=>D.he0_S1 (D.hT1_sub h)),
    if_neg (fun h=>D.he0_S2 (D.hT2_sub h))]
def qag (G:qe V E):Prop :=
 ∃ col:E->Fin 3,∀ v:V,∀ e₁∈G.qa v,∀ e₂∈G.qa v,e₁≠e₂->col e₁≠col e₂
def zd (S:Finset (Finset (Fin 13))) (G:qe V E) (e0:E) (c_h:Fin 13)
  (color:E->Fin 13) (c₁ c2:Fin 13):Prop :=
 (∀ v:V,v≠(G.ends e0).1->v≠(G.ends e0).2->(G.qa v).image color∈S) /\
 insert c₁ (((G.qa (G.ends e0).1).erase e0).image color)∈S /\
 insert c2 (((G.qa (G.ends e0).2).erase e0).image color)∈S /\
 ({c₁,c2,c_h}:Finset (Fin 13))∈S
lemma qab {G:qe V E}
  (n:G.q4) {M:Finset E} (hM_pm:G.IsPerfectMatching M)
  (o:¬ G.qag) :
  ∃ c:(G.qh Mᶜ).ConnectedComponent,Odd c.supp.ncard:=by
 classical
 by_contra i
 push Not at i
 have w:(G.qv M ∅).IsAcyclic:=by
  intro v p hp
  cases p with
  | nil=>exact hp.ne_nil rfl
  | cons hadj _=>obtain ⟨_,_,hm,_⟩:=hadj;exact _nMe _ hm
 have f:∀ c:(G.qh Mᶜ).ConnectedComponent,
   Odd ((∅:Set E)∩G.q7 M c).ncard↔Odd c.supp.ncard:=fun c=>by
  simp [i c]
 obtain ⟨b,_,hb⟩:=jm n hM_pm (Finset.empty_subset M)
  (by simp) (by simp) w (by simpa using f)
 apply o
 refine ⟨fun e=>if e∈M then 0 else if b e then 1 else 2,?_⟩
 intro v e₁ a e₂ g x;obtain ⟨m,q⟩:=_c1.mp (hM_pm v);have r:m∈M∩G.qa v:=q.symm▸_mSs m;have j:m∈M:=(_mN.mp r).1;have k:m∈G.qa v:=(_mN.mp r).2
 by_cases u:e₁∈M
 .
  have h:e₁=m:=_mS.mp (q▸_mN.mpr ⟨u,a⟩)
  by_cases t:e₂∈M
  .
   have y:e₂=m:=_mS.mp (q▸_mN.mpr ⟨t,g⟩);exact False.elim (x (h.trans y.symm))
  . simp only [if_pos u,if_neg t];split_ifs <;> decide
 .
  by_cases t:e₂∈M
  . simp only [if_neg u,if_pos t];split_ifs <;> decide
  .
   simp only [if_neg u,if_neg t]
   have l:b e₁≠b e₂ :=
    (hb v m j k e₁ e₂ (_mC.mpr u) (_mC.mpr t) a g x).1
     (_nMe m)
   cases hb1:b e₁ <;> cases hb2:b e₂ <;> simp_all
def zm (G:qe V E) (M T:Finset E) (b tVal:E->Bool):Prop :=
 ∀ v:V,∀ m∈M,m∈G.qa v ->
  ∀ f₁ f₂:E,f₁∈Mᶜ->f₂∈Mᶜ->f₁∈G.qa v->f₂∈G.qa v->f₁≠f₂ ->
   (m∉T->b f₁≠b f₂) /\
   (m∈T->b f₁=tVal m/\b f₂=tVal m)
omit [Fintype V] in
lemma qu {G:qe V E} {M:Finset E} {v:V} {f:E}
  (r:f∈Mᶜ) (t:f∈G.qa v) :
  (G.qh Mᶜ).connectedComponentMk (G.ends f).1=(G.qh Mᶜ).connectedComponentMk v /\
  (G.qh Mᶜ).connectedComponentMk (G.ends f).2=(G.qh Mᶜ).connectedComponentMk v:=by
 have p:(G.qh Mᶜ).Adj (G.ends f).1 (G.ends f).2:=⟨f,r,Or.inl ⟨rfl,rfl⟩⟩
 have q:(G.qh Mᶜ).connectedComponentMk (G.ends f).1 =
   (G.qh Mᶜ).connectedComponentMk (G.ends f).2:=ConnectedComponent.sound p.reachable
 rcases (qb G v f).mp t with h | h
 . exact ⟨_cA _ h,q.symm.trans (_cA _ h)⟩
 . exact ⟨q.trans (_cA _ h),_cA _ h⟩
omit [Fintype V] in
lemma z8 {G:qe V E} {M T:Finset E} {b tVal:E->Bool}
  (hb:G.zm M T b tVal)
  (K:(G.qh Mᶜ).ConnectedComponent->Prop) [DecidablePred K]
  (j:∀ e∈T,
   K ((G.qh Mᶜ).connectedComponentMk (G.ends e).1) ↔
   K ((G.qh Mᶜ).connectedComponentMk (G.ends e).2)) :
  G.zm M T
   (fun e=>if K ((G.qh Mᶜ).connectedComponentMk (G.ends e).1) then !(b e) else b e)
   (fun e=>if K ((G.qh Mᶜ).connectedComponentMk (G.ends e).1) then !(tVal e) else tVal e):=by
 intro v m i y f₁ f₂ r q x u f;have a:=(qu r x).1;have c:=(qu q u).1;obtain ⟨w,g⟩:=hb v m i y f₁ f₂ r q x u f;constructor
 .
  intro hmT;dsimp only;rw [a,c];split_ifs
  . exact fun h=>w hmT (Bool.not_inj h)
  . exact w hmT
 .
  intro hmT
  have t:K ((G.qh Mᶜ).connectedComponentMk (G.ends m).1) ↔
    K ((G.qh Mᶜ).connectedComponentMk v):=by
   rcases (qb G v m).mp y with h | h
   . rw [h]
   . rw [j m hmT,h]
  obtain ⟨h1,h2⟩:=g hmT;dsimp only;rw [a,c]
  by_cases p:K ((G.qh Mᶜ).connectedComponentMk v)
  .
   exact ⟨by simp only [if_pos p,if_pos (t.mpr p),h1],
      by simp only [if_pos p,if_pos (t.mpr p),h2]⟩
  .
   exact ⟨by simp only [if_neg p,if_neg (fun hm=>p (t.mp hm)),h1],
      by simp only [if_neg p,if_neg (fun hm=>p (t.mp hm)),h2]⟩
lemma qbx {G:qe V E} {M T:Finset E} {b tVal:E->Bool}
  (_hM_pm:G.IsPerfectMatching M) (_hTM:T ⊆ M)
  (ku:∀ e∈T,(G.qh Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.qh Mᶜ).connectedComponentMk (G.ends e).2)
  (kw:Set.InjOn (fun e=>s((G.qh Mᶜ).connectedComponentMk (G.ends e).1,
   (G.qh Mᶜ).connectedComponentMk (G.ends e).2)) (T:Set E))
  (kx:(G.qv M T).IsAcyclic)
  (hb:G.zm M T b tVal)
  {e_M:E} (kv:e_M∈T) {z:V} (kt:e_M∈G.qa z) :
  let q:=(G.qh Mᶜ).connectedComponentMk
  let v_k:=q z
  let c_other:=if (G.ends e_M).1=z then q (G.ends e_M).2 else q (G.ends e_M).1
  let K_away:(G.qh Mᶜ).ConnectedComponent->Prop :=
   fun c=>(G.qv M (T.erase e_M)).Reachable c_other c
  ¬ K_away v_k /\
  (∀ c,(∀ e∈T,e∉G.q7 M c)->¬ K_away c) /\
  ∃ (b' tVal':E->Bool),
   (∀ e,¬ K_away (q (G.ends e).1)->b' e=b e) /\
   tVal' e_M=!(tVal e_M) /\
   (∀ v:V,v≠z->∀ m∈M,m∈G.qa v ->
    ∀ f₁ f₂:E,f₁∈Mᶜ->f₂∈Mᶜ->f₁∈G.qa v->f₂∈G.qa v->f₁≠f₂ ->
     (m∉T->b' f₁≠b' f₂)/\(m∈T->b' f₁=tVal' m/\b' f₂=tVal' m)):=by
 classical
 let q:=(G.qh Mᶜ).connectedComponentMk;let v_k:=q z;let c_other:=if (G.ends e_M).1=z then q (G.ends e_M).2 else q (G.ends e_M).1
 let K_away:(G.qh Mᶜ).ConnectedComponent->Prop :=
  fun c=>(G.qv M (T.erase e_M)).Reachable c_other c
 have f:(q (G.ends e_M).1=v_k/\q (G.ends e_M).2=c_other) \/
   (q (G.ends e_M).1=c_other/\q (G.ends e_M).2=v_k):=by
  rcases (qb G z e_M).mp kt with h1 | h2
  . left;refine ⟨_cA q h1,?_⟩;dsimp only [c_other];rw [if_pos h1]
  .
   right;refine ⟨?_,_cA q h2⟩
   dsimp only [c_other];rw [if_neg (fun h1=>G.loopless e_M (h1.trans h2.symm))]
 have g:v_k≠c_other:=by
  have ki:=ku e_M kv
  rcases f with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact fun h=>ki (h1.trans (h.trans h2.symm))
  . exact fun h=>ki (h1.trans (h.symm.trans h2.symm))
 have i:s(q (G.ends e_M).1,q (G.ends e_M).2)=s(v_k,c_other):=by
  rw [_yI];rcases f with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact Or.inl ⟨h1,h2⟩
  . exact Or.inr ⟨h1,h2⟩
 have k5:G.qv M (T.erase e_M) ≤ (G.qv M T).deleteEdges {s(v_k,c_other)}:=by
  intro a b ⟨l,e,k7,k9⟩;obtain ⟨kh,kb⟩:=_mE.mp k7;rw [deleteEdges_adj]
  refine ⟨⟨l,e,kb,k9⟩,fun k3=>?_⟩
  rw [Set.mem_singleton_iff] at k3
  have k8:s(q (G.ends e).1,q (G.ends e).2)=s(q (G.ends e_M).1,q (G.ends e_M).2):=by
   rw [i,← k3,_yI]
   rcases k9 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact Or.inl ⟨h1,h2⟩
   . exact Or.inr ⟨h1,h2⟩
  exact kh (kw kb kv k8)
 have k4:¬ K_away v_k:=by
  intro ka
  have k:(G.qv M T).Adj v_k c_other :=
   ⟨g,e_M,kv,_yI.mp i⟩
  have kr:¬ ((G.qv M T).deleteEdges {s(v_k,c_other)}).Reachable v_k c_other :=
   NashWilliamsTutte.zb kx
    (Walk.cons k Walk.nil) (by simp [Walk.cons_isPath_iff,g]) (by simp)
  exact kr ((ka.symm).mono k5)
 have n:∀ c,(∀ e∈T,e∉G.q7 M c)->¬ K_away c:=by
  intro c hiso ⟨p⟩
  cases p with
  | nil =>
   apply hiso e_M kv;simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff]
   rcases f with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact Or.inr ⟨fun h=>g (h1.symm.trans h),h2⟩
   . exact Or.inl ⟨h1,fun h=>g (h2.symm.trans h)⟩
  | @cons x y _ hxy tail =>
   have kf:∃ a,(G.qv M (T.erase e_M)).Adj a c:=by
    cases hrev:(Walk.cons hxy tail).reverse with
    | nil =>
     have kl:=_cA Walk.length hrev;simp at kl
    | @cons _ a _ hca _=>exact ⟨a,hca.symm⟩
   obtain ⟨a,l,e,k7,k9⟩:=kf;obtain ⟨_,kb⟩:=_mE.mp k7;apply hiso e kb;simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff]
   rcases k9 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact Or.inr ⟨fun h=>l (h1.symm.trans h),h2⟩
   . exact Or.inl ⟨h1,fun h=>l (h2.symm.trans h)⟩
 let b':E->Bool:=fun e=>if K_away (q (G.ends e).1) then !(b e) else b e
 let tVal':E->Bool:=fun e =>
  if e=e_M then !(tVal e_M)
  else if K_away (q (G.ends e).1) then !(tVal e) else tVal e
 refine ⟨k4,n,b',tVal',
  fun e l=>by dsimp only [b'];exact if_neg l,
  by dsimp only [tVal'];exact if_pos rfl,?_⟩
 intro v km m kp kg f₁ f₂ k6 o ke kd kk;have k0:q (G.ends f₁).1=q v:=(qu k6 ke).1;have k1:q (G.ends f₂).1=q v:=(qu o kd).1;obtain ⟨kc,ko⟩:=hb v m kp kg f₁ f₂ k6 o ke kd kk;constructor
 .
  intro hmT;dsimp only [b']
  by_cases r:K_away (q v)
  .
   simp only [k0,k1,if_pos r];exact fun h=>kc hmT (Bool.not_inj h)
  .
   simp only [k0,k1,if_neg r];exact kc hmT
 .
  intro hmT;obtain ⟨h1,h2⟩:=ko hmT;dsimp only [b',tVal']
  by_cases k2:m=e_M
  .
   subst m
   have j:q v=c_other:=by
    rcases (qb G v e_M).mp kg with h | h
    .
     have kn:(G.ends e_M).1≠z:=fun hz=>km (h.symm.trans hz);dsimp only [c_other];rw [if_neg kn,h]
    .
     have kj:(G.ends e_M).2≠z:=fun hz=>km (h.symm.trans hz)
     have ks:(G.ends e_M).1=z:=by
      rcases (qb G z e_M).mp kt with hz1 | hz2
      . exact hz1
      . exact False.elim (kj hz2)
     dsimp only [c_other];rw [if_pos ks,h]
   have r:K_away (q v):=j▸Reachable.refl _
   exact ⟨by simp only [k0,if_pos r,↓reduceIte,h1],
      by simp only [k1,if_pos r,↓reduceIte,h2]⟩
  .
   have kq:K_away (q (G.ends m).1)↔K_away (q (G.ends m).2):=by
    have k:(G.qv M (T.erase e_M)).Adj (q (G.ends m).1) (q (G.ends m).2) :=
     ⟨ku m hmT,m,_mE.mpr ⟨k2,hmT⟩,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨fun h=>h.trans k.reachable,fun h=>h.trans k.symm.reachable⟩
   have t:K_away (q (G.ends m).1)↔K_away (q v):=by
    rcases (qb G v m).mp kg with h | h
    . rw [h]
    . rw [kq,h]
   by_cases r:K_away (q v)
   .
    exact ⟨by simp only [k0,if_neg k2,if_pos r,if_pos (t.mpr r),h1],
       by simp only [k1,if_neg k2,if_pos r,if_pos (t.mpr r),h2]⟩
   .
    exact ⟨by simp only [k0,if_neg k2,if_neg r,if_neg (fun hm=>r (t.mp hm)),h1],
       by simp only [k1,if_neg k2,if_neg r,if_neg (fun hm=>r (t.mp hm)),h2]⟩
inductive xx (G:qe V E) (M:Finset E):V->V->List E->Prop
 | nil (v:V):xx G M v v []
 | cons {u v w:V} {e:E} {es:List E} :
   e∈Mᶜ ->
   (((G.ends e).1=u/\(G.ends e).2=v)\/((G.ends e).1=v/\(G.ends e).2=u)) ->
   xx G M v w es->xx G M u w (e :: es)
omit [Fintype V] [DecidableEq V] in
lemma qcj {G:qe V E} {M:Finset E} {u w:V}
  (p:(G.qh Mᶜ).Walk u w):∃ es:List E,xx G M u w es:=by
 induction p with
 | nil=>exact ⟨[],xx.nil _⟩
 | @cons x y z hxy _ ih =>
  obtain ⟨e,r,t⟩:=hxy;obtain ⟨es,q⟩:=ih;exact ⟨e :: es,xx.cons r t q⟩
omit [Fintype V] [DecidableEq E] in
lemma qdc {G:qe V E} {u v:V} {e:E}
  (h12:((G.ends e).1=u/\(G.ends e).2=v)\/((G.ends e).1=v/\(G.ends e).2=u)) :
  e∈G.qa u/\e∈G.qa v:=by
 rw [qb,qb]
 rcases h12 with ⟨h1,h2⟩ | ⟨h1,h2⟩
 . exact ⟨Or.inl h1,Or.inr h2⟩
 . exact ⟨Or.inr h2,Or.inl h1⟩
omit [Fintype V] [DecidableEq E] in
lemma xp {G:qe V E} {u v x:V} {e:E}
  (h12:((G.ends e).1=u/\(G.ends e).2=v)\/((G.ends e).1=v/\(G.ends e).2=u))
  (hx:e∈G.qa x):x=u\/x=v:=by
 rw [qb] at hx
 rcases h12 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases hx with h | h
 . exact Or.inl (h.symm.trans h1)
 . exact Or.inr (h.symm.trans h2)
 . exact Or.inr (h.symm.trans h1)
 . exact Or.inl (h.symm.trans h2)
omit [Fintype V] in
lemma qb5 {G:qe V E} {M:Finset E}
  {c:(G.qh Mᶜ).ConnectedComponent}
  {S T:Finset V} (vm:Disjoint S T)
  (vk:S.Nonempty) (vj:T.Nonempty)
  (vl:∀ v∈S,(G.qh Mᶜ).connectedComponentMk v=c)
  (vi:∀ v∈T,(G.qh Mᶜ).connectedComponentMk v=c) :
  ∃ (a b:V) (P:Finset E),
   a∈S/\b∈T/\P ⊆ Mᶜ /\
   (∀ e∈P,(G.qh Mᶜ).connectedComponentMk (G.ends e).1=c) /\
   (P∩G.qa a).card=1 /\
   (P∩G.qa b).card=1 /\
   (∀ v:V,v≠a->v≠b ->
    (P∩G.qa v).card=0\/((P∩G.qa v).card=2/\v∉S/\v∉T)) /\
   (∀ (R:E->Prop),
    (∀ v:V,(P∩G.qa v).card=2 ->
     ∀ f₁∈P∩G.qa v,∀ f₂∈P∩G.qa v,R f₁↔R f₂) ->
    (∀ f∈P∩G.qa b,R f)->∀ e∈P,R e):=by
 classical
 have kn:∃ n:ℕ,∃ a∈S,∃ b∈T,∃ es:List E,es.length=n/\xx G M a b es:=by
  obtain ⟨a0,v3⟩:=vk;obtain ⟨b0,kz⟩:=vj
  have kl:(G.qh Mᶜ).Reachable a0 b0 :=
   ConnectedComponent.exact ((vl a0 v3).trans (vi b0 kz).symm)
  obtain ⟨p⟩:=kl;obtain ⟨es,kb⟩:=qcj p;exact ⟨es.length,a0,v3,b0,kz,es,rfl,kb⟩
 let n:=Nat.find kn;obtain ⟨a,ko,b,kj,es,kx,kb⟩:=Nat.find_spec kn
 have v0:∀ a'∈S,∀ b'∈T,∀ es':List E,xx G M a' b' es'->n ≤ es'.length :=
  fun a' ha' b' hb' es' hw=>Nat.find_min' kn ⟨a',ha',b',hb',es',rfl,hw⟩
 have k2:∀ {u w:V} {l:List E},xx G M u w l ->
   (∀ {x y:V} {l':List E},xx G M x y l' ->
    (x∈S\/x=u)->(y∈T\/y=w)->l.length ≤ l'.length) ->
   u≠w ->
   let P:=l.toFinset
   P ⊆ Mᶜ /\
   (∀ e∈P,(G.qh Mᶜ).connectedComponentMk (G.ends e).1=(G.qh Mᶜ).connectedComponentMk w) /\
   (P∩G.qa u).card=1 /\
   (P∩G.qa w).card=1 /\
   (∀ v:V,v≠u->v≠w ->
    (P∩G.qa v).card=0\/((P∩G.qa v).card=2/\v∉S/\v∉T)) /\
   (∀ (R:E->Prop),
    (∀ v:V,(P∩G.qa v).card=2 ->
     ∀ f₁∈P∩G.qa v,∀ f₂∈P∩G.qa v,R f₁↔R f₂) ->
    (∀ f∈P∩G.qa w,R f)->∀ e∈P,R e):=by
  intro u w l hw
  induction hw with
  | nil v=>intro _ hne;exact False.elim (hne rfl)
  | @cons x y z e rest heMc h12 hrest ih =>
   intro k0 v2
   have hxy:x≠y:=by
    intro h;subst h;rcases h12 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . exact G.loopless e (h1.trans h2.symm)
    . exact G.loopless e (h1.trans h2.symm)
   have i:=qdc h12
   by_cases ke:y=z
   .
    subst ke
    have k7:rest=[]:=by
     cases rest with
     | nil=>rfl
     | cons e' rest' =>
      have o:=k0 (xx.cons heMc h12 (xx.nil y)) (Or.inr rfl) (Or.inr rfl);simp at o
    subst k7
    have ky:([e]:List E).toFinset={e}:=by simp
    dsimp only;rw [ky]
    have ks:(G.qh Mᶜ).connectedComponentMk (G.ends e).1 =
      (G.qh Mᶜ).connectedComponentMk y :=
     (qu heMc i.2).1
    have k1:({e}:Finset E)∩G.qa x={e}:=by
     ext f;simp [i.1]
    have k:({e}:Finset E)∩G.qa y={e}:=by
     ext f;simp [i.2]
    refine ⟨Finset.singleton_subset_iff.mpr heMc,
     fun f hf=>(_mS.mp hf)▸ks,
     by rw [k1,_cS],
     by rw [k,_cS],
     fun v k8 k4=>Or.inl (by
      have h0:({e}:Finset E)∩G.qa v=∅:=by
       ext f;simp only [_mN,_mS,_nMe,iff_false,not_and];rintro rfl hfv
       rcases xp h12 hfv with rfl | rfl
       . exact k8 rfl
       . exact k4 rfl
      rw [h0,_cE]),
     fun R _ v8 f hf=>by
      rw [_mS] at hf;subst f
      exact v8 e (_mN.mpr ⟨_mSs e,i.2⟩)⟩
   .
    have ki:y∉S:=fun v7=>by
     have o:=k0 hrest (Or.inl v7) (Or.inr rfl);simp at o
    have kh:y∉T:=fun vh=>by
     have o:=k0 (xx.cons heMc h12 (xx.nil y)) (Or.inr rfl) (Or.inl vh)
     cases rest with
     | nil=>cases hrest;exact ke rfl
     | cons _ _=>simp at o
    have k9:∀ {x' y':V} {l':List E},xx G M x' y' l' ->
      (x'∈S\/x'=y)->(y'∈T\/y'=z)->rest.length ≤ l'.length:=by
     intro x' y' l' hw' hx' hy'
     rcases hx' with hS' | rfl
     .
      have o:=k0 hw' (Or.inl hS') hy';simp at o;omega
     .
      have o:=k0 (xx.cons heMc h12 hw') (Or.inr rfl) hy';simp at o;omega
    obtain ⟨hsub',hcomp',hdeg_y',hdeg_z',hdeg_oth',hprop'⟩:=ih k9 ke
    have j:∀ f∈rest.toFinset,f∉G.qa x:=by
     have v1:∀ {u₁ u₂:V} {l₁:List E},xx G M u₁ u₂ l₁ ->
       (∀ {l':List E},xx G M x u₂ l'->l₁.length < l'.length) ->
       ∀ f∈l₁,f∉G.qa x:=by
      intro u₁ u₂ l₁ kp kq
      induction kp with
      | nil _=>simp
      | @cons p q r g gs hgMc h12g hgs ihg =>
       intro f hf kk;simp only [List.mem_cons] at hf
       rcases hf with rfl | hfs
       .
        rcases xp h12g kk with rfl | rfl
        . have:=kq (xx.cons hgMc h12g hgs);omega
        . have:=kq hgs;simp at this
       . exact ihg (fun hw'=>by have:=kq hw';simp at this;omega) f hfs kk
     intro f hf
     exact v1 hrest (fun hw'=>by
      have o:=k0 hw' (Or.inr rfl) (Or.inr rfl)
      simp at o;omega) f (List.mem_toFinset.mp hf)
    have k3:e∉rest.toFinset:=fun hm=>j e hm i.1;have kr:(e :: rest).toFinset=insert e rest.toFinset:=List.toFinset_cons;dsimp only;rw [kr]
    have ks:(G.qh Mᶜ).connectedComponentMk (G.ends e).1 =
      (G.qh Mᶜ).connectedComponentMk z:=by
     have h1:(G.qh Mᶜ).connectedComponentMk (G.ends e).1 =
       (G.qh Mᶜ).connectedComponentMk y:=(qu heMc i.2).1
     have h2:(G.qh Mᶜ).connectedComponentMk y=(G.qh Mᶜ).connectedComponentMk z:=by
      obtain ⟨f0,v6⟩:=_cPs.mp (by omega:0 < (rest.toFinset∩G.qa y).card)
      obtain ⟨km,ku⟩:=_mN.mp v6;exact ((qu (hsub' km) ku).1.symm).trans (hcomp' f0 km)
     exact h1.trans h2
    have k1:insert e rest.toFinset∩G.qa x={e}:=by
     ext f;simp only [_mN,_mI,_mS]
     exact ⟨fun ⟨hf,kk⟩=>hf.resolve_right (fun hr=>j f hr kk),
        fun hf=>⟨Or.inl hf,hf▸i.1⟩⟩
    have k:insert e rest.toFinset∩G.qa y=insert e (rest.toFinset∩G.qa y):=by
     ext f;simp only [_mN,_mI]
     exact ⟨fun ⟨hf,hfy⟩=>hf.elim Or.inl (fun hr=>Or.inr ⟨hr,hfy⟩),
        fun hf=>hf.elim (fun h=>⟨Or.inl h,h▸i.2⟩) (fun ⟨hr,hfy⟩=>⟨Or.inr hr,hfy⟩)⟩
    have m:(insert e rest.toFinset∩G.qa y).card=2:=by
     rw [k,_cI (fun hm=>k3 (_mN.mp hm).1),hdeg_y']
    have t:∀ v:V,v≠x->v≠y ->
      insert e rest.toFinset∩G.qa v=rest.toFinset∩G.qa v:=by
     intro v k8 k4;ext f;simp only [_mN,_mI]
     exact ⟨fun ⟨hf,hfv⟩=>⟨hf.resolve_left (fun h=>by
       rcases xp h12 (h▸hfv) with rfl | rfl
       . exact k8 rfl
       . exact k4 rfl),hfv⟩,
      fun ⟨hr,hfv⟩=>⟨Or.inr hr,hfv⟩⟩
    refine ⟨Finset.insert_subset heMc hsub',
     fun f hf=>(_mI.mp hf).elim (fun h=>h▸ks) (hcomp' f),
     by rw [k1,_cS],
     by rw [t z v2.symm (Ne.symm ke),hdeg_z'],
     fun v k8 vg=>by
      by_cases k4:v=y
      . subst k4;exact Or.inr ⟨m,ki,kh⟩
      . rw [t v k8 k4];exact hdeg_oth' v k4 vg,
     fun R kw vc f hf=>by
      have k6:∀ g∈rest.toFinset,R g:=hprop' R
       (fun v v5 g₁ ve g₂ vb=>by
        have k8:v≠x:=fun h=>by
         subst h
         have h0:rest.toFinset∩G.qa v=∅:=by
          ext u;simp only [_mN,_nMe,iff_false,not_and];exact j u
         rw [h0,_cE] at v5;omega
        have k4:v≠y:=fun h=>by subst h;omega
        have kg:=t v k8 k4
        exact kw v (by rw [kg];exact v5) g₁ (by rw [kg];exact ve) g₂ (by rw [kg];exact vb))
       (fun g hg=>vc g (by rw [t z v2.symm (Ne.symm ke)];exact hg))
      rcases _mI.mp hf with hfe | hr
      .
       subst f
       obtain ⟨g0,v4⟩:=_cPs.mp (by omega:0 < (rest.toFinset∩G.qa y).card)
       have kv:g0∈insert e rest.toFinset∩G.qa y:=by
        rw [k];exact _mIm v4
       have v9:e∈insert e rest.toFinset∩G.qa y:=by
        rw [k];exact _mIs e _
       exact (kw y m e v9 g0 kv).mpr (k6 g0 (_mN.mp v4).1)
      . exact k6 f hr⟩
 have vf:a≠b:=fun h=>_dL.mp vm ko (h▸kj)
 have kf:∀ {x y:V} {l':List E},xx G M x y l' ->
   (x∈S\/x=a)->(y∈T\/y=b)->es.length ≤ l'.length:=by
  intro x y l' hw' hx hy;rw [kx];exact v0 x (hx.elim id (fun h=>h▸ko)) y (hy.elim id (fun h=>h▸kj)) l' hw'
 obtain ⟨kc,k5,va,vd,kt,ka⟩:=k2 kb kf vf
 exact ⟨a,b,es.toFinset,ko,kj,kc,
  fun e he=>(k5 e he).trans (vi b kj),va,vd,kt,ka⟩
lemma qcv {G:qe V E}
  (j:G.qj) {M:Finset E} :
  ∀ c₁ c2:(G.qh Mᶜ).ConnectedComponent,(G.qv M M).Reachable c₁ c2:=by
 classical
 intro c₁ c2
 by_contra f
 let q:=(G.qh Mᶜ).connectedComponentMk;let U:Finset V:=Finset.univ.filter (fun v=>(G.qv M M).Reachable c₁ (q v))
 have x:U.Nonempty:=⟨c₁.out,_mF.mpr ⟨_mU _,by rw [show q c₁.out=c₁ from c₁.out_eq]⟩⟩
 have w:Uᶜ.Nonempty:=⟨c2.out,_mC.mpr fun hm =>
  f (by have h:=(_mF.mp hm).2;rwa [show q c2.out=c2 from c2.out_eq] at h)⟩
 have y:=j U x w
 obtain ⟨e,r⟩:=_cPs.mp (by omega:0 < (G.qc U).card)
 rw [qd] at r
 have p:∀ u v:V,((G.ends e).1=u/\(G.ends e).2=v)\/((G.ends e).1=v/\(G.ends e).2=u) ->
   (G.qv M M).Reachable (q u) (q v):=by
  intro u v c
  by_cases t:q u=q v
  . rw [t]
  .
   by_cases a:e∈M
   .
    exact Adj.reachable ⟨t,e,a,by
     rcases c with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact Or.inl ⟨_cA q h1,_cA q h2⟩
     . exact Or.inr ⟨_cA q h1,_cA q h2⟩⟩
   .
    have b:(G.qh Mᶜ).Adj u v:=⟨e,_mC.mpr a,c⟩;exact False.elim (t (ConnectedComponent.sound b.reachable))
 rcases r with ⟨h1U,h2nU⟩ | ⟨h1nU,h2U⟩
 .
  have i:=(_mF.mp h1U).2;exact h2nU (_mF.mpr ⟨_mU _,i.trans (p _ _ (Or.inl ⟨rfl,rfl⟩))⟩)
 .
  have g:=(_mF.mp h2U).2;exact h1nU (_mF.mpr ⟨_mU _,g.trans (p _ _ (Or.inr ⟨rfl,rfl⟩))⟩)
lemma qbw {G:qe V E}
  (kg:G.qj) {M T1 T2:Finset E} {e0:E}
  (kf:∃ c:(G.qh Mᶜ).ConnectedComponent,
   ∃ e∈T1∪T2,e∈G.q7 M c) :
  let q:=(G.qh Mᶜ).connectedComponentMk
  let IsMarked:(G.qh Mᶜ).ConnectedComponent->Prop :=
   fun c=>∃ e∈T1∪T2,e∈G.q7 M c
  ∃ (v₀ v_k:(G.qh Mᶜ).ConnectedComponent) (Q:(G.qv M M).Walk v₀ v_k),
   (v₀=q (G.ends e0).1\/v₀=q (G.ends e0).2) /\
   IsMarked v_k /\
   Q.IsPath /\
   (∀ c∈Q.support.dropLast,¬ IsMarked c) /\
   (∀ c∈Q.support.tail,c≠q (G.ends e0).1/\c≠q (G.ends e0).2):=by
 classical
 let q:=(G.qh Mᶜ).connectedComponentMk
 let IsMarked:(G.qh Mᶜ).ConnectedComponent->Prop :=
  fun c=>∃ e∈T1∪T2,e∈G.q7 M c
 have k3:∃ n:ℕ,∃ (v₀ v_k:(G.qh Mᶜ).ConnectedComponent)
   (Q:(G.qv M M).Walk v₀ v_k),
   Q.length=n/\Q.IsPath/\(v₀=q (G.ends e0).1\/v₀=q (G.ends e0).2)/\IsMarked v_k:=by
  obtain ⟨cm,k4⟩:=kf;obtain ⟨Q0⟩:=qcv (M:=M) kg (q (G.ends e0).1) cm;exact ⟨Q0.bypass.length,q (G.ends e0).1,cm,Q0.bypass,rfl,Q0.bypass_isPath,Or.inl rfl,k4⟩
 let n:=Nat.find k3;obtain ⟨v₀,v_k,Q,ke,a,k9,k7⟩:=Nat.find_spec k3
 have o:∀ (u w:(G.qh Mᶜ).ConnectedComponent) (R:(G.qv M M).Walk u w),
   R.IsPath->(u=q (G.ends e0).1\/u=q (G.ends e0).2)->IsMarked w->n ≤ R.length :=
  fun u w R kb hu hw=>Nat.find_min' k3 ⟨u,w,R,rfl,kb,hu,hw⟩
 have k8:∀ c∈Q.support.dropLast,¬ IsMarked c:=by
  intro c hc k4;have p:c∈Q.support:=List.dropLast_subset _ hc
  have j:(Q.takeUntil c p).IsPath:=by
   refine Walk.IsPath.mk' ?_
   have b:=a.support_nodup;have r:=_cA Walk.support (Walk.take_spec Q p);rw [Walk.support_append] at r;rw [← r] at b;exact List.Nodup.of_append_left b
  have kc:(Q.takeUntil c p).length < Q.length:=by
   have r:=Walk.take_spec Q p;have x:=_cA Walk.length r;rw [Walk.length_append] at x
   have ka:0 < (Q.dropUntil c p).length:=by
    by_contra h0
    have i:(Q.dropUntil c p).length=0:=by omega
    have l:c=v_k:=by
     cases hd:Q.dropUntil c p with
     | nil=>rfl
     | cons _ _=>rw [hd] at i;simp at i
    subst l;have b:=a.support_nodup;have k:Q.support.getLast (Walk.support_ne_nil Q)=c:=Walk.getLast_support Q;have k0:=(List.dropLast_append_getLast (Walk.support_ne_nil Q)).symm;rw [k] at k0;rw [k0,List.nodup_append] at b
    exact b.2.2 c hc c (List.mem_singleton_self _) rfl
   omega
  have kd:=o v₀ c (Q.takeUntil c p) j k9 k4;omega
 have k5:∀ c∈Q.support.tail,c≠q (G.ends e0).1/\c≠q (G.ends e0).2:=by
  intro c hc;have p:c∈Q.support:=List.mem_of_mem_tail hc
  have y:(Q.dropUntil c p).IsPath:=by
   refine Walk.IsPath.mk' ?_
   have b:=a.support_nodup;have r:=_cA Walk.support (Walk.take_spec Q p);rw [Walk.support_append] at r
   have k:(Q.takeUntil c p).support.getLast (Walk.support_ne_nil _)=c :=
    Walk.getLast_support _
   have k6:(Q.dropUntil c p).support=c :: (Q.dropUntil c p).support.tail:=by
    cases Q.dropUntil c p <;> simp
   have k0:=List.dropLast_append_getLast (Walk.support_ne_nil (Q.takeUntil c p));rw [k] at k0
   have k1:Q.support=(Q.takeUntil c p).support.dropLast ++ (Q.dropUntil c p).support :=
    calc Q.support=(Q.takeUntil c p).support ++ (Q.dropUntil c p).support.tail:=r.symm
     _=((Q.takeUntil c p).support.dropLast ++ [c]) ++ (Q.dropUntil c p).support.tail:=by rw [k0]
     _=(Q.takeUntil c p).support.dropLast ++ (Q.dropUntil c p).support:=by
      rw [List.append_assoc,List.singleton_append,← k6]
   rw [k1] at b;exact List.Nodup.of_append_right b
  have k2:c≠v₀:=by
   cases Q with
   | nil=>simp at hc
   | cons _ t =>
    have b:=a.support_nodup;simp only [Walk.support_cons,List.nodup_cons,List.tail_cons] at b hc;exact fun h=>b.1 (h▸hc)
  have kc:(Q.dropUntil c p).length < Q.length:=by
   have r:=Walk.take_spec Q p;have x:=_cA Walk.length r;rw [Walk.length_append] at x
   have ka:0 < (Q.takeUntil c p).length:=by
    by_contra h0
    have i:(Q.takeUntil c p).length=0:=by omega
    cases ht:Q.takeUntil c p with
    | nil=>exact k2 rfl
    | cons _ _=>rw [ht] at i;simp at i
   omega
  exact ⟨fun h1=>by have:=o c v_k (Q.dropUntil c p) y (Or.inl h1) k7;omega,
     fun h2=>by have:=o c v_k (Q.dropUntil c p) y (Or.inr h2) k7;omega⟩
 exact ⟨v₀,v_k,Q,k9,k7,a,k8,k5⟩
structure qc5 (G:qe V E) (M T1 T2:Finset E) (e0:E) where
 s:V
 z:V
 e_M:E
 PC:Finset E
 PM:Finset E
 b₁:E->Bool
 tVal1:E->Bool
 b₂:E->Bool
 tVal2:E->Bool
 hs_end:s=(G.ends e0).1\/s=(G.ends e0).2
 heM_T1:e_M∈T1
 heM_inc:e_M∈G.qa z
 hPC_Mc:PC ⊆ Mᶜ
 hPM_M:PM ⊆ M
 hb₁:G.zm M T1 b₁ tVal1
 hb₂:G.zm M T2 b₂ tVal2
 htVal1_eM:tVal1 e_M=false
 hPC_b_eq:∀ e∈PC,b₁ e=b₂ e
 hPM_notT:∀ f∈PM,f∉T1/\f∉T2/\f≠e0
 hPM_same_b:∀ f∈PM,∃ b0:Bool,
  (∀ g∈PC∩G.qa (G.ends f).1,b₁ g=b0) /\
  (∀ g∈PC∩G.qa (G.ends f).2,b₁ g=b0)
 hdeg_s:(PC∩G.qa s).card=1/\(∀ f∈PM,f∉G.qa s)
 hdeg_z:(PC∩G.qa z).card=1 /\
  (∀ g∈PC∩G.qa z,b₁ g=false/\b₂ g=false) /\
  (∀ f∈PM,f∉G.qa z)
 hdeg_t:let t:=if (G.ends e0).1=s then (G.ends e0).2 else (G.ends e0).1
  (PC∩G.qa t).card=0/\(∀ f∈PM,f∉G.qa t)
 hdeg_other:∀ v:V,v≠s->v≠z ->
  ((∃ f∈PM,f∈G.qa v)->(PC∩G.qa v).card=1) /\
  ((∀ f∈PM,f∉G.qa v) ->
   (PC∩G.qa v).card=0 \/
   ((PC∩G.qa v).card=2/\∀ m∈M,m∈G.qa v->m∉T1/\m∉T2))
 hPC_safe:∀ e∈PC,
  (G.qh Mᶜ).connectedComponentMk (G.ends e).1=(G.qh Mᶜ).connectedComponentMk z \/
  (∀ te∈T1,te∉G.q7 M ((G.qh Mᶜ).connectedComponentMk (G.ends e).1))
 hPM_safe:∀ f∈PM,∀ v:V,f∈G.qa v ->
  (G.qh Mᶜ).connectedComponentMk v=(G.qh Mᶜ).connectedComponentMk z \/
  (∀ te∈T1,te∉G.q7 M ((G.qh Mᶜ).connectedComponentMk v))
 hs_safe:(G.qh Mᶜ).connectedComponentMk s=(G.qh Mᶜ).connectedComponentMk z \/
  (∀ te∈T1,te∉G.q7 M ((G.qh Mᶜ).connectedComponentMk s))
omit [Fintype V] in
lemma qap {G:qe V E} {M T:Finset E}
  (t:∀ e∈T,(G.qh Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.qh Mᶜ).connectedComponentMk (G.ends e).2)
  {c:(G.qh Mᶜ).ConnectedComponent}
  (u:∀ e∈T,e∉G.q7 M c)
  {v:V} (hv:(G.qh Mᶜ).connectedComponentMk v=c) :
  ∀ e∈T,e∉G.qa v:=by
 intro e q r;apply u e q;simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff];have p:=t e q
 rcases (qb G v e).mp r with h1 | h2
 . exact Or.inl ⟨(_cA _ h1).trans hv,fun h=>p ((_cA _ h1).trans (hv.trans h.symm))⟩
 . exact Or.inr ⟨fun h=>p (h.trans (hv.symm.trans (_cA _ h2).symm)),(_cA _ h2).trans hv⟩
omit [Fintype V] in
lemma xf {G:qe V E} {M:Finset E} {c:(G.qh Mᶜ).ConnectedComponent}
  {e:E} (heMc:e∈Mᶜ) (h1c:(G.qh Mᶜ).connectedComponentMk (G.ends e).1=c)
  {v:V} (hev:e∈G.qa v) :
  (G.qh Mᶜ).connectedComponentMk v=c :=
 (qu heMc hev).1.symm.trans h1c
lemma qcc {G:qe V E} (hcubic:G.q4)
  {M T1 T2:Finset E} (hM_pm:G.IsPerfectMatching M)
  (hT1M:T1 ⊆ M) (hT2M:T2 ⊆ M) (_hdisjT:Disjoint T1 T2)
  (hT1_nl:∀ e∈T1,(G.qh Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.qh Mᶜ).connectedComponentMk (G.ends e).2)
  (hT2_nl:∀ e∈T2,(G.qh Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.qh Mᶜ).connectedComponentMk (G.ends e).2)
  {v_a v_k:(G.qh Mᶜ).ConnectedComponent}
  (Q:(G.qv M M).Walk v_a v_k)
  (hQ_path:Q.IsPath)
  (hvk_marked:∃ e∈T1∪T2,e∈G.q7 M v_k)
  (hQ_drop:∀ c∈Q.support.dropLast,¬ ∃ e∈T1∪T2,e∈G.q7 M c)
  (S_a:Finset V) (hSa_ne:S_a.Nonempty)
  (hSa_c:∀ v∈S_a,(G.qh Mᶜ).connectedComponentMk v=v_a)
  (hSa_notT:∀ v∈S_a,∀ e∈T1∪T2,e∉G.qa v)
  (hSa_disj_tail:∀ v∈S_a,∀ m∈M,m∈G.qa v ->
   (G.qh Mᶜ).connectedComponentMk (G.ends m).1∉Q.support.tail /\
   (G.qh Mᶜ).connectedComponentMk (G.ends m).2∉Q.support.tail) :
  let q:=(G.qh Mᶜ).connectedComponentMk
  ∃ (s z:V) (e_M:E) (PC PM:Finset E),
   s∈S_a/\q z=v_k/\e_M∈T1∪T2/\e_M∈G.qa z /\
   PC ⊆ Mᶜ/\PM ⊆ M /\
   (∀ e∈PC,q (G.ends e).1∈Q.support) /\
   (∀ f∈PM,f∉T1∪T2/\q (G.ends f).1∈Q.support/\q (G.ends f).2∈Q.support /\
    q (G.ends f).1≠q (G.ends f).2) /\
   (PC∩G.qa s).card=1/\(∀ f∈PM,f∉G.qa s) /\
   (PC∩G.qa z).card=1/\(∀ f∈PM,f∉G.qa z) /\
   (∀ v∈S_a,v≠s->(PC∩G.qa v).card=0/\(∀ f∈PM,f∉G.qa v)) /\
   (∀ v:V,v≠s->v≠z ->
    ((∃ f∈PM,f∈G.qa v)->(PC∩G.qa v).card=1) /\
    ((∀ f∈PM,f∉G.qa v) ->
     (PC∩G.qa v).card=0 \/
     ((PC∩G.qa v).card=2/\∀ m∈M,m∈G.qa v->m∉T1∪T2))) /\
   (∀ (TA TB:Finset E),TA∪TB=T1∪T2->Disjoint TA TB->e_M∈TA ->
    ∀ (b₁ tVal1 b₂ tVal2:E->Bool),
     G.zm M TA b₁ tVal1->G.zm M TB b₂ tVal2 ->
     ∃ (b1' tVal1' b2' tVal2':E->Bool),
      G.zm M TA b1' tVal1'/\G.zm M TB b2' tVal2' /\
      tVal1' e_M=false /\
      (∀ e∈PC,b1' e=b2' e) /\
      (∀ g∈PC∩G.qa z,b1' g=false/\b2' g=false) /\
      (∀ f∈PM,∃ b0:Bool,
       (∀ g∈PC∩G.qa (G.ends f).1,b1' g=b0) /\
       (∀ g∈PC∩G.qa (G.ends f).2,b1' g=b0)) /\
      (∀ e∈Mᶜ,q (G.ends e).1∉Q.support ->
       (∀ te∈TA∪TB,te∉G.q7 M (q (G.ends e).1)) ->
       b1' e=b₁ e/\b2' e=b₂ e)):=by
 classical
 let q:=(G.qh Mᶜ).connectedComponentMk
 induction Q generalizing S_a with
 | @nil u =>
  let Bad:Finset V:=Finset.univ.filter (fun v=>q v=u/\∃ e∈T1∪T2,e∈G.qa v)
  have ww:Bad.Nonempty:=by
   obtain ⟨e,kg,wq⟩:=hvk_marked;simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff] at wq
   rcases wq with ⟨h1,_⟩ | ⟨_,h2⟩
   . exact ⟨(G.ends e).1,_mF.mpr ⟨_mU _,h1,e,kg,(qb _ _ _).mpr (Or.inl rfl)⟩⟩
   . exact ⟨(G.ends e).2,_mF.mpr ⟨_mU _,h2,e,kg,(qb _ _ _).mpr (Or.inr rfl)⟩⟩
  have ve:Disjoint S_a Bad:=by
   rw [_dL];intro v vw hvB;obtain ⟨_,e,kg,y4⟩:=(_mF.mp hvB).2;exact hSa_notT v vw e kg y4
  obtain ⟨s,z,P,wt,yx,ks,yc,v2,v0,k7,yg⟩ :=
   qb5 ve hSa_ne ww hSa_c (fun v hv=>(_mF.mp hv).2.1)
  obtain ⟨wp,e_M,kp,kq⟩:=(_mF.mp yx).2
  refine ⟨s,z,e_M,P,∅,wt,wp,kp,kq,ks,Finset.empty_subset M,
   fun e he=>by simp [yc e he],
   by simp,v2,by simp,v0,by simp,
   fun v vw hvs=>⟨by
    have vs:v≠z:=fun h=>_dL.mp ve vw (h▸yx)
    rcases k7 v hvs vs with h0 | ⟨_,hnotS,_⟩
    . exact h0
    . exact False.elim (hnotS vw),by simp⟩,
   fun v hvs vs=>⟨by simp,fun _=>by
    rcases k7 v hvs vs with h0 | ⟨h2,_,hnotB⟩
    . exact Or.inl h0
    .
     refine Or.inr ⟨h2,fun m _ wl w0=>hnotB ?_⟩
     obtain ⟨f0,hf0⟩:=_cPs.mp (by omega:0 < (P∩G.qa v).card)
     obtain ⟨yf,hf0v⟩:=_mN.mp hf0
     exact _mF.mpr ⟨_mU _,xf (ks yf) (yc f0 yf) hf0v,m,w0,wl⟩⟩,
   ?_⟩
  intro TA TB kc _ kh b₁ tVal1 b₂ tVal2 hb₁ hb₂;let K1:(G.qh Mᶜ).ConnectedComponent->Prop:=fun c=>(G.qv M TA).Reachable u c
  have w4:∀ e∈TA,K1 (q (G.ends e).1)↔K1 (q (G.ends e).2):=by
   intro e he
   have kv:q (G.ends e).1≠q (G.ends e).2:=by
    have w1:e∈T1∪T2:=kc▸_mL _ he;exact (_mUn.mp w1).elim (hT1_nl e) (hT2_nl e)
   have km:(G.qv M TA).Adj (q (G.ends e).1) (q (G.ends e).2):=⟨kv,e,he,Or.inl ⟨rfl,rfl⟩⟩;exact ⟨fun h=>h.trans km.reachable,fun h=>h.trans km.symm.reachable⟩
  let b1':E->Bool:=if tVal1 e_M then
   (fun e=>if K1 (q (G.ends e).1) then !(b₁ e) else b₁ e) else b₁
  let tVal1':E->Bool:=if tVal1 e_M then
   (fun e=>if K1 (q (G.ends e).1) then !(tVal1 e) else tVal1 e) else tVal1
  have hb1':G.zm M TA b1' tVal1':=by
   dsimp only [b1',tVal1'];split_ifs
   . exact z8 hb₁ K1 w4
   . exact hb₁
  have htVal1_eM:tVal1' e_M=false:=by
   have yu:K1 (q (G.ends e_M).1):=by
    rcases (qb G z e_M).mp kq with h1 | h2
    . rw [h1,wp]
    . exact (w4 e_M kh).mpr (by rw [h2,wp])
   dsimp only [tVal1']
   cases ht:tVal1 e_M
   . simp [ht]
   . simp [ht,yu]
  obtain ⟨v6,vp⟩:=_c1.mp v0;have kw:v6∈P∩G.qa z:=vp.symm▸_mSs v6;let K2:(G.qh Mᶜ).ConnectedComponent->Prop:=fun c=>(G.qv M TB).Reachable u c
  have y5:∀ e∈TB,K2 (q (G.ends e).1)↔K2 (q (G.ends e).2):=by
   intro e he
   have kv:q (G.ends e).1≠q (G.ends e).2:=by
    have w1:e∈T1∪T2:=kc▸_mR _ he;exact (_mUn.mp w1).elim (hT1_nl e) (hT2_nl e)
   have km:(G.qv M TB).Adj (q (G.ends e).1) (q (G.ends e).2):=⟨kv,e,he,Or.inl ⟨rfl,rfl⟩⟩;exact ⟨fun h=>h.trans km.reachable,fun h=>h.trans km.symm.reachable⟩
  let b2':E->Bool:=if b₂ v6 then
   (fun e=>if K2 (q (G.ends e).1) then !(b₂ e) else b₂ e) else b₂
  let tVal2':E->Bool:=if b₂ v6 then
   (fun e=>if K2 (q (G.ends e).1) then !(tVal2 e) else tVal2 e) else tVal2
  have hb2':G.zm M TB b2' tVal2':=by
   dsimp only [b2',tVal2'];split_ifs
   . exact z8 hb₂ K2 y5
   . exact hb₂
  have wb:b1' v6=false:=by
   have yh:e_M∈M:=by
    rcases _mUn.mp kp with h | h;exact hT1M h;exact hT2M h
   have wf:(Mᶜ∩G.qa z).card=2:=by
    have yl:Disjoint (M∩G.qa z) (Mᶜ∩G.qa z) :=
     disjoint_compl_right.mono _iSl _iSl
    have y9:(M∩G.qa z)∪(Mᶜ∩G.qa z)=G.qa z:=by
     rw [← _uId,_uC,_uI]
    have hc:=_cA Finset.card y9;rw [_cU yl,hM_pm z,hcubic z] at hc;omega
   obtain ⟨f₁,f₂,l,vn⟩:=_c2.mp wf;have w6:v6∈Mᶜ∩G.qa z:=_mN.mpr ⟨ks (_mN.mp kw).1,(_mN.mp kw).2⟩;rw [vn,_mI,_mS] at w6;have wu:=_mN.mp (vn.symm▸_mIs f₁ {f₂});have wz:=_mN.mp (vn.symm▸_mIm (_mSs f₂))
   have yr:=(hb1' z e_M yh kq f₁ f₂ wu.1 wz.1 wu.2 wz.2 l).2 kh
   rcases w6 with rfl | rfl
   . exact yr.1.trans htVal1_eM
   . exact yr.2.trans htVal1_eM
  have w8:b2' v6=false:=by
   have hKgz:K2 (q (G.ends v6).1):=by
    dsimp only [q];rw [yc v6 (_mN.mp kw).1]
   dsimp only [b2']
   cases hb:b₂ v6
   . simp [hb]
   . simp [hb,hKgz]
  have yp:∀ e∈P,b1' e=b2' e:=by
   refine yg (fun e=>b1' e=b2' e) ?_ ?_
   .
    intro v hv2 f₁ hf1 f₂ hf2
    by_cases l:f₁=f₂
    . rw [l]
    .
     have hvs:v≠s:=fun h=>by rw [h,v2] at hv2;omega
     have vs:v≠z:=fun h=>by rw [h,v0] at hv2;omega
     obtain ⟨m,ko⟩:=_c1.mp (hM_pm v);have j:=_mN.mp (ko.symm▸_mSs m)
     have kn:m∉T1∪T2:=by
      rcases k7 v hvs vs with h0 | ⟨_,_,hnotB⟩
      . omega
      .
       intro w0;apply hnotB
       exact _mF.mpr ⟨_mU _,
        xf (ks (_mN.mp hf1).1) (yc f₁ (_mN.mp hf1).1) (_mN.mp hf1).2,
        m,w0,j.2⟩
     have yb:m∉TA:=fun h=>kn (kc▸_mL _ h);have ya:m∉TB:=fun h=>kn (kc▸_mR _ h)
     have h1:=(hb1' v m j.1 j.2 f₁ f₂ (ks (_mN.mp hf1).1) (ks (_mN.mp hf2).1)
      (_mN.mp hf1).2 (_mN.mp hf2).2 l).1 yb
     have h2:=(hb2' v m j.1 j.2 f₁ f₂ (ks (_mN.mp hf1).1) (ks (_mN.mp hf2).1)
      (_mN.mp hf1).2 (_mN.mp hf2).2 l).1 ya
     revert h1 h2;generalize b1' f₁=x1;generalize b1' f₂=x2;generalize b2' f₁=y1;generalize b2' f₂=y2
     cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> decide
   .
    intro g hg;rw [vp,_mS] at hg;subst hg;exact wb.trans w8.symm
  have ky:∀ e∈Mᶜ,q (G.ends e).1∉(@Walk.nil _ (G.qv M M) u).support ->
    (∀ te∈TA∪TB,te∉G.q7 M (q (G.ends e).1))->b1' e=b₁ e/\b2' e=b₂ e:=by
   intro e _ kl w9
   have wx:q (G.ends e).1≠u:=by simpa using kl
   have y7:¬ K1 (q (G.ends e).1):=fun ⟨p⟩=>by
    cases p with
    | nil=>exact wx rfl
    | @cons x y _ hxy tail =>
     have w3:∃ a,(G.qv M TA).Adj a (q (G.ends e).1):=by
      cases hrev:(Walk.cons hxy tail).reverse with
      | nil=>have wy:=_cA Walk.length hrev;simp at wy
      | @cons _ a _ hca _=>exact ⟨a,hca.symm⟩
     obtain ⟨a,vu,te,yt,w1⟩:=w3;apply w9 te (_mL _ yt);simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff]
     rcases w1 with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact Or.inr ⟨fun h=>vu (h1.symm.trans h),h2⟩
     . exact Or.inl ⟨h1,fun h=>vu (h2.symm.trans h)⟩
   have yd:¬ K2 (q (G.ends e).1):=fun ⟨p⟩=>by
    cases p with
    | nil=>exact wx rfl
    | @cons x y _ hxy tail =>
     have w3:∃ a,(G.qv M TB).Adj a (q (G.ends e).1):=by
      cases hrev:(Walk.cons hxy tail).reverse with
      | nil=>have wy:=_cA Walk.length hrev;simp at wy
      | @cons _ a _ hca _=>exact ⟨a,hca.symm⟩
     obtain ⟨a,vu,te,hteB,w1⟩:=w3;apply w9 te (_mR _ hteB);simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff]
     rcases w1 with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact Or.inr ⟨fun h=>vu (h1.symm.trans h),h2⟩
     . exact Or.inl ⟨h1,fun h=>vu (h2.symm.trans h)⟩
   exact ⟨by dsimp only [b1'];split_ifs <;> simp [y7],by dsimp only [b2'];split_ifs <;> simp [yd]⟩
  exact ⟨b1',tVal1',b2',tVal2',hb1',hb2',htVal1_eM,yp,
   fun g hg=>by rw [vp,_mS] at hg;subst hg;exact ⟨wb,w8⟩,
   by simp,ky⟩
 | @cons va vb vk km tail ih =>
  have yn:=hQ_path.support_nodup;simp only [Walk.support_cons,List.nodup_cons] at yn;have r:va∉tail.support:=yn.1;have kt:tail.IsPath:=Walk.IsPath.mk' yn.2
  have k4:∀ e∈T1∪T2,e∉G.q7 M va:=by
   have y0:va∈(Walk.cons km tail).support.dropLast:=by
    rw [Walk.support_cons]
    cases hts:tail.support with
    | nil=>exact False.elim (Walk.support_ne_nil tail hts)
    | cons _ _=>simp
   exact fun e he hc=>hQ_drop va y0 ⟨e,he,hc⟩
  have vt:∀ c∈tail.support.dropLast,¬ ∃ e∈T1∪T2,e∈G.q7 M c:=by
   intro c hc;apply hQ_drop c;rw [Walk.support_cons]
   cases hts:tail.support with
   | nil=>rw [hts] at hc;simp at hc
   | cons _ _ =>
    rw [hts] at hc;simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),List.mem_cons];exact Or.inr hc
  have ⟨hvab,f,hfM,l⟩:=km;let k5:V:=if q (G.ends f).1=va then (G.ends f).1 else (G.ends f).2;let k3:V:=if q (G.ends f).1=va then (G.ends f).2 else (G.ends f).1
  have kz:q k5=va:=by
   dsimp only [k5];split_ifs with h1
   . exact h1
   .
    rcases l with ⟨h,_⟩ | ⟨_,h⟩
    . exact False.elim (h1 h)
    . exact h
  have wo:q k3=vb:=by
   dsimp only [k3];split_ifs with h1
   .
    rcases l with ⟨_,h2⟩ | ⟨h2,_⟩
    . exact h2
    . exact False.elim (hvab (h1.symm.trans h2))
   .
    rcases l with ⟨h,_⟩ | ⟨h2,_⟩
    . exact False.elim (h1 h)
    . exact h2
  have v3:f∈G.qa k5:=by
   dsimp only [k5];split_ifs <;> exact (qb _ _ _).mpr (by tauto)
  have ke:f∈G.qa k3:=by
   dsimp only [k3];split_ifs <;> exact (qb _ _ _).mpr (by tauto)
  have k1:∀ v:V,f∈G.qa v↔v=k5\/v=k3:=by
   intro v;rw [qb];dsimp only [k5,k3];split_ifs <;> tauto
  have vr:f∉T1∪T2:=by
   intro hfT;apply k4 f hfT;simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff]
   rcases l with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . exact Or.inl ⟨h1,fun h=>hvab (h.symm.trans h2)⟩
   . exact Or.inr ⟨fun h=>hvab (h.symm.trans h1),h2⟩
  have vd:∀ e∈T1∪T2,e∉G.qa k3:=by
   intro e kg hewb;have heM:e∈M:=(_mUn.mp kg).elim (fun h=>hT1M h) (fun h=>hT2M h);obtain ⟨m,ko⟩:=_c1.mp (hM_pm k3);have h1:f=m:=_mS.mp (ko▸_mN.mpr ⟨hfM,ke⟩);have h2:e=m:=_mS.mp (ko▸_mN.mpr ⟨heM,hewb⟩);exact vr ((h1.trans h2.symm)▸kg)
  have k9:k5∉S_a:=by
   intro huaS;have hdt:=hSa_disj_tail k5 huaS f hfM v3
   have v9:vb∈(Walk.cons km tail).support.tail:=by
    simp [Walk.support_cons,Walk.start_mem_support]
   rcases l with ⟨_,h2⟩ | ⟨h1,_⟩
   . exact hdt.2 (h2.symm▸v9)
   . exact hdt.1 (h1.symm▸v9)
  have vq:Disjoint S_a {k5}:=Finset.disjoint_singleton_right.mpr k9
  obtain ⟨s,u_a',Pa,wt,wi,kf,vv,wk,vf,v5,wn⟩ :=
   qb5 vq hSa_ne (Finset.singleton_nonempty k5) hSa_c
    (fun v hv=>(_mS.mp hv)▸kz)
  have y3:u_a'=k5:=_mS.mp wi;subst y3
  have v1:∀ v∈({k3}:Finset V),∀ m∈M,m∈G.qa v ->
    q (G.ends m).1∉tail.support.tail/\q (G.ends m).2∉tail.support.tail:=by
   intro v hv m hmM wl;rw [_mS] at hv;subst hv;obtain ⟨m0,w7⟩:=_c1.mp (hM_pm k3)
   have hmf:m=f :=
    (_mS.mp (w7▸_mN.mpr ⟨hmM,wl⟩)).trans
    (_mS.mp (w7▸_mN.mpr ⟨hfM,ke⟩)).symm
   subst m
   have kd:vb∉tail.support.tail:=by
    cases tail with
    | nil=>simp
    | cons _ t' =>
     have ye:=kt.support_nodup;simp only [Walk.support_cons,List.nodup_cons] at ye;exact ye.1
   have ka:va∉tail.support.tail:=fun h=>r (List.mem_of_mem_tail h)
   rcases l with ⟨h1,h2⟩ | ⟨h1,h2⟩
   .
    exact ⟨fun h=>ka (by dsimp only [q] at h;rw [h1] at h;exact h),
       fun h=>kd (by dsimp only [q] at h;rw [h2] at h;exact h)⟩
   .
    exact ⟨fun h=>kd (by dsimp only [q] at h;rw [h1] at h;exact h),
       fun h=>ka (by dsimp only [q] at h;rw [h2] at h;exact h)⟩
  obtain ⟨s',z,e_M,PC',PM',hs'Sb,hz_q,kp,kq,hPC'Mc,hPM'M,hPC'supp,hPM'props,
   hdegs',hPM'ns',hdegz',hPM'nz',_,hdegoth',halign'⟩ :=
   ih kt hvk_marked vt {k3} (Finset.singleton_nonempty k3)
    (fun v hv=>(_mS.mp hv)▸wo)
    (fun v hv=>(_mS.mp hv)▸vd)
    v1
  have y8:s'=k3:=_mS.mp hs'Sb;subst y8
  have vh:∀ v:V,q v≠va->Pa∩G.qa v=∅:=by
   intro v v8;ext e;simp only [_mN,_nMe,iff_false,not_and];intro hePa y4;exact v8 (xf (kf hePa) (vv e hePa) y4)
  have v7:∀ v:V,q v=va->PC'∩G.qa v=∅:=by
   intro v v8;ext e;simp only [_mN,_nMe,iff_false,not_and];intro hePC' y4;have h1:q (G.ends e).1=va:=(qu (hPC'Mc hePC') y4).1.trans v8;exact r (h1▸hPC'supp e hePC')
  have n:∀ v:V,q v=va->∀ f'∈PM',f'∉G.qa v:=by
   intro v v8 f' yi yz;obtain ⟨_,yj,yk,_⟩:=hPM'props f' yi
   rcases (qb G v f').mp yz with h1 | h2
   . exact r ((_cA q h1).trans v8▸yj)
   . exact r ((_cA q h2).trans v8▸yk)
  have hdisj_Pa_PC':Disjoint Pa PC':=by
   rw [_dL];intro e hePa hePC';exact r ((vv e hePa)▸hPC'supp e hePC')
  have k2:∀ v:V,q v=va->(Pa∪PC')∩G.qa v=Pa∩G.qa v:=by
   intro v v8;rw [_uId,v7 v v8,_uE]
  have b:∀ v:V,q v≠va->(Pa∪PC')∩G.qa v=PC'∩G.qa v:=by
   intro v v8;rw [_uId,vh v v8,_eU]
  have ym:q s=va:=hSa_c s wt
  have vo:q z≠va:=fun h=>by
   have h1:vk=va:=hz_q.symm.trans h;exact r (h1▸Walk.end_mem_support tail)
  have kk:q k3≠va:=wo▸hvab.symm;have wg:s≠k5:=fun h=>k9 (h▸wt);have wh:s≠k3:=fun h=>kk (h▸ym);have wd:z≠k5:=fun h=>vo (h▸kz);have wc:z≠k3:=fun h=>vd e_M kp (h▸kq)
  refine ⟨s,z,e_M,Pa∪PC',insert f PM',wt,hz_q,kp,kq,
   Finset.union_subset kf hPC'Mc,Finset.insert_subset hfM hPM'M,
   fun e he=>(_mUn.mp he).elim
    (fun h=>by change _∈va :: tail.support;rw [vv e h];exact List.mem_cons_self)
    (fun h=>by change _∈va :: tail.support;exact List.mem_cons_of_mem _ (hPC'supp e h)),
   fun g hg=>by
    rcases _mI.mp hg with rfl | hg'
    .
     refine ⟨vr,?_,?_,?_⟩
     .
      change _∈va :: tail.support
      rcases l with ⟨h1,_⟩ | ⟨h1,_⟩
      . rw [h1];exact List.mem_cons_self
      . rw [h1];exact List.mem_cons_of_mem _ (Walk.start_mem_support tail)
     .
      change _∈va :: tail.support
      rcases l with ⟨_,h2⟩ | ⟨_,h2⟩
      . rw [h2];exact List.mem_cons_of_mem _ (Walk.start_mem_support tail)
      . rw [h2];exact List.mem_cons_self
     .
      rcases l with ⟨h1,h2⟩ | ⟨h1,h2⟩
      . rw [h1,h2];exact hvab
      . rw [h1,h2];exact hvab.symm
    .
     obtain ⟨h1,h2,h3,h4⟩:=hPM'props g hg'
     exact ⟨h1,List.mem_cons_of_mem _ h2,List.mem_cons_of_mem _ h3,h4⟩,
   by rw [k2 s ym];exact wk,
   fun g hg=>(_mI.mp hg).elim
    (fun h=>h▸fun hfs=>(k1 s).mp hfs |>.elim wg wh)
    (fun hg'=>n s ym g hg'),
   by rw [b z vo];exact hdegz',
   fun g hg=>(_mI.mp hg).elim
    (fun h=>h▸fun hfz=>(k1 z).mp hfz |>.elim wd wc)
    (fun hg'=>hPM'nz' g hg'),
   fun v vw hvs=>by
    have ku:q v=va:=hSa_c v vw;have w5:v≠k5:=fun h=>k9 (h▸vw);have vc:v≠k3:=fun h=>kk (h▸ku)
    refine ⟨by
     rw [k2 v ku]
     rcases v5 v hvs w5 with h0 | ⟨_,hnotS,_⟩
     . exact h0
     . exact False.elim (hnotS vw),
     fun g hg=>(_mI.mp hg).elim
      (fun h=>h▸fun yo=>(k1 v).mp yo |>.elim w5 vc)
      (fun hg'=>n v ku g hg')⟩,
   fun v hvs vs=>by
    by_cases ku:q v=va
    .
     rw [k2 v ku];constructor
     .
      rintro ⟨g,hgPM,vi⟩
      rcases _mI.mp hgPM with rfl | hg'
      .
       rcases (k1 v).mp vi with rfl | rfl
       . exact vf
       . exact False.elim (kk ku)
      . exact False.elim (n v ku g hg' vi)
     .
      intro hnoPM;have w5:v≠k5:=fun h=>hnoPM f (_mIs f PM') (h▸v3)
      rcases v5 v hvs w5 with h0 | ⟨h2,_,_⟩
      . exact Or.inl h0
      .
       exact Or.inr ⟨h2,fun m _ wl w0 =>
        qap
         (fun e he=>(_mUn.mp he).elim (hT1_nl e) (hT2_nl e))
         k4 ku m w0 wl⟩
    .
     rw [b v ku]
     by_cases vc:v=k3
     .
      subst vc;exact ⟨fun _=>hdegs',fun hno=>False.elim (hno f (_mIs f PM') ke)⟩
     .
      have yq:f∉G.qa v:=fun yo =>
       (k1 v).mp yo |>.elim (fun h=>ku (h▸kz)) vc
      have wr:(∃ g∈insert f PM',g∈G.qa v)↔(∃ g∈PM',g∈G.qa v):=by
       constructor
       .
        rintro ⟨g,hg,vi⟩;rcases _mI.mp hg with rfl | hg'
        . exact False.elim (yq vi)
        . exact ⟨g,hg',vi⟩
       . rintro ⟨g,hg,vi⟩;exact ⟨g,_mIm hg,vi⟩
      exact ⟨fun h=>(hdegoth' v vc vs).1 (wr.mp h),
         fun h=>(hdegoth' v vc vs).2 (fun g hg vi=>h g (_mIm hg) vi)⟩,
   ?_⟩
  intro TA TB kc wv kh b₁ tVal1 b₂ tVal2 hb₁ hb₂
  obtain ⟨b1',tVal1',b2',tVal2',hb1',hb2',htVal1_eM,wm,hgz',w2,hno_touch'⟩ :=
   halign' TA TB kc wv kh b₁ tVal1 b₂ tVal2 hb₁ hb₂
  obtain ⟨k0,kj⟩:=_c1.mp vf;have we:=_mN.mp (kj.symm▸_mSs k0);obtain ⟨i,v4⟩:=_c1.mp hdegs';have wj:=_mN.mp (v4.symm▸_mSs i)
  have k8:∀ e∈TA,(q (G.ends e).1=va)↔(q (G.ends e).2=va):=by
   intro e heA;have kg:e∈T1∪T2:=kc▸_mL _ heA;have kv:q (G.ends e).1≠q (G.ends e).2:=(_mUn.mp kg).elim (hT1_nl e) (hT2_nl e)
   have h1:q (G.ends e).1≠va:=fun h=>k4 e kg (by
    simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff];exact Or.inl ⟨h,fun h2=>kv (h.trans h2.symm)⟩)
   have h2:q (G.ends e).2≠va:=fun h=>k4 e kg (by
    simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff];exact Or.inr ⟨fun h1=>kv (h1.trans h.symm),h⟩)
   exact iff_of_false h1 h2
  have kb:∀ e∈TB,(q (G.ends e).1=va)↔(q (G.ends e).2=va):=by
   intro e heB;have kg:e∈T1∪T2:=kc▸_mR _ heB;have kv:q (G.ends e).1≠q (G.ends e).2:=(_mUn.mp kg).elim (hT1_nl e) (hT2_nl e)
   have h1:q (G.ends e).1≠va:=fun h=>k4 e kg (by
    simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff];exact Or.inl ⟨h,fun h2=>kv (h.trans h2.symm)⟩)
   have h2:q (G.ends e).2≠va:=fun h=>k4 e kg (by
    simp only [q7,Set.mem_ofPred_eq,ConnectedComponent.mem_supp_iff];exact Or.inr ⟨fun h1=>kv (h1.trans h.symm),h⟩)
   exact iff_of_false h1 h2
  let vz:Bool:=b1' k0 != b2' k0;let o:E->Bool:=if vz then (fun e=>if q (G.ends e).1=va then !(b2' e) else b2' e) else b2';let k:E->Bool:=if vz then (fun e=>if q (G.ends e).1=va then !(tVal2' e) else tVal2' e) else tVal2'
  have kx:G.zm M TB o k:=by
   dsimp only [o,k];split_ifs
   . exact z8 hb2' (fun c=>c=va) kb
   . exact hb2'
  let ki:Bool:=b1' k0 != b1' i;let b1'':E->Bool:=if ki then (fun e=>if q (G.ends e).1=va then !(b1' e) else b1' e) else b1';let tVal1'':E->Bool:=if ki then (fun e=>if q (G.ends e).1=va then !(tVal1' e) else tVal1' e) else tVal1'
  let b2'':E->Bool:=if ki then (fun e=>if q (G.ends e).1=va then !(o e) else o e) else o;let tVal2'':E->Bool:=if ki then (fun e=>if q (G.ends e).1=va then !(k e) else k e) else k
  have hb1'':G.zm M TA b1'' tVal1'':=by
   dsimp only [b1'',tVal1''];split_ifs
   . exact z8 hb1' (fun c=>c=va) k8
   . exact hb1'
  have hb2'':G.zm M TB b2'' tVal2'':=by
   dsimp only [b2'',tVal2''];split_ifs
   . exact z8 kx (fun c=>c=va) kb
   . exact kx
  have w:∀ e:E,q (G.ends e).1≠va->b1'' e=b1' e/\b2'' e=b2' e:=by
   intro e kl;constructor
   . dsimp only [b1''];split_ifs <;> simp [kl]
   . dsimp only [b2'',o];split_ifs <;> simp [kl]
  have vl:tVal1'' e_M=false:=by
   have yw:q (G.ends e_M).1≠va:=fun h=>by
    have h2:=(k8 e_M kh).mp h;have kv:q (G.ends e_M).1≠q (G.ends e_M).2:=(_mUn.mp kp).elim (hT1_nl e_M) (hT2_nl e_M);exact kv (h.trans h2.symm)
   dsimp only [tVal1''];split_ifs <;> simp [yw,htVal1_eM]
  have ws:q (G.ends k0).1=va:=vv k0 we.1;have kr:q (G.ends i).1≠va:=fun h=>r (h▸hPC'supp i wj.1)
  have k6:b1'' k0=b1' i/\b2'' k0=b1' i:=by
   by_cases h1:b1' k0=true <;> by_cases h2:b2' k0=true <;> by_cases h3:b1' i=true <;>
    simp [b1'',b2'',o,ki,vz,ws,h1,h2,h3]
  have y6:∀ e∈Pa,b1'' e=b2'' e:=by
   refine wn (fun e=>b1'' e=b2'' e) ?_ ?_
   .
    intro v hv2 f₁ hf1 f₂ hf2
    by_cases l:f₁=f₂
    . rw [l]
    .
     obtain ⟨m,ko⟩:=_c1.mp (hM_pm v);have j:=_mN.mp (ko.symm▸_mSs m);have ku:q v=va:=xf (kf (_mN.mp hf1).1) (vv f₁ (_mN.mp hf1).1) (_mN.mp hf1).2
     have kn:m∉T1∪T2:=fun w0=>qap
      (fun e he=>(_mUn.mp he).elim (hT1_nl e) (hT2_nl e)) k4 ku m w0 j.2
     have h1:=(hb1'' v m j.1 j.2 f₁ f₂ (kf (_mN.mp hf1).1) (kf (_mN.mp hf2).1)
      (_mN.mp hf1).2 (_mN.mp hf2).2 l).1 (fun h=>kn (kc▸_mL _ h))
     have h2:=(hb2'' v m j.1 j.2 f₁ f₂ (kf (_mN.mp hf1).1) (kf (_mN.mp hf2).1)
      (_mN.mp hf1).2 (_mN.mp hf2).2 l).1 (fun h=>kn (kc▸_mR _ h))
     revert h1 h2;generalize b1'' f₁=x1;generalize b1'' f₂=x2;generalize b2'' f₁=y1;generalize b2'' f₂=y2
     cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> decide
   .
    intro g hg;rw [kj,_mS] at hg;subst hg;exact k6.1.trans k6.2.symm
  refine ⟨b1'',tVal1'',b2'',tVal2'',hb1'',hb2'',vl,
   fun e he=>(_mUn.mp he).elim (y6 e) (fun he'=>by
    have kl:q (G.ends e).1≠va:=fun h=>r (h▸hPC'supp e he')
    rw [(w e kl).1,(w e kl).2];exact wm e he'),
   fun g hg=>by
    rw [b z vo] at hg;have kl:q (G.ends g).1≠va:=fun h=>r (h▸hPC'supp g (_mN.mp hg).1)
    rw [(w g kl).1,(w g kl).2];exact hgz' g hg,
   fun g hg=>by
    rcases _mI.mp hg with hgf | hg'
    .
     subst g
     refine ⟨b1' i,?_,?_⟩
     .
      intro e he
      by_cases vx:q (G.ends f).1=va
      .
       have vj:(G.ends f).1=k5:=by dsimp only [k5];rw [if_pos vx]
       rw [vj,k2 k5 kz,kj,_mS] at he;subst e;exact k6.1
      .
       have vm:(G.ends f).1=k3:=by dsimp only [k3];rw [if_neg vx]
       rw [vm,b k3 kk,v4,_mS] at he;subst e;exact (w i kr).1
     .
      intro e he
      by_cases vx:q (G.ends f).1=va
      .
       have vm:(G.ends f).2=k3:=by dsimp only [k3];rw [if_pos vx]
       rw [vm,b k3 kk,v4,_mS] at he;subst e;exact (w i kr).1
      .
       have vj:(G.ends f).2=k5:=by dsimp only [k5];rw [if_neg vx]
       rw [vj,k2 k5 kz,kj,_mS] at he;subst e;exact k6.1
    .
     obtain ⟨_,yj,yk,_⟩:=hPM'props g hg';obtain ⟨b0,yy,hb02⟩:=w2 g hg';have h1ne:q (G.ends g).1≠va:=fun h=>r (h▸yj);have ys:q (G.ends g).2≠va:=fun h=>r (h▸yk)
     refine ⟨b0,fun e he=>?_,fun e he=>?_⟩
     .
      rw [b _ h1ne] at he;have kl:q (G.ends e).1≠va:=fun h=>r (h▸hPC'supp e (_mN.mp he).1);rw [(w e kl).1];exact yy e he
     .
      rw [b _ ys] at he;have kl:q (G.ends e).1≠va:=fun h=>r (h▸hPC'supp e (_mN.mp he).1)
      rw [(w e kl).1];exact hb02 e he,
   fun e yv vg w9=>by
    change q (G.ends e).1∉va :: tail.support at vg;rw [List.mem_cons,not_or] at vg;have h1:=w e vg.1;have h2:=hno_touch' e yv vg.2 w9
    exact ⟨h1.1.trans h2.1,h1.2.trans h2.2⟩⟩
lemma qce (a1 b1 b2 a2:Fin 13) (x:Bool) :
  jn a1 b1 b2 a2 (!x) (!x)=if x then a1 else a2:=by
 cases x <;> rfl
lemma qbu {α:Type} [DecidableEq α] (a b c:α) :
  ({a,b,c}:Finset α)={a,c,b}:=by
 ext x;simp only [_mI,_mS]
 exact ⟨fun h=>h.elim Or.inl (fun h2=>h2.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)),
    fun h=>h.elim Or.inl (fun h2=>h2.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩
lemma qfd {α:Type} [DecidableEq α] (a b c:α) :
  ({a,b,c}:Finset α)={b,a,c}:=by
 ext x;simp only [_mI,_mS]
 exact ⟨fun h=>h.elim (Or.inr ∘ Or.inl) (fun h2=>h2.elim Or.inl (Or.inr ∘ Or.inr)),
    fun h=>h.elim (Or.inr ∘ Or.inl) (fun h2=>h2.elim Or.inl (Or.inr ∘ Or.inr))⟩
lemma qc2 (S:Finset (Finset (Fin 13))) (ww:zc S)
  (c_target:Fin 13) {G:qe V E} (wv:G.q4)
  {M T1 T2:Finset E} {e0:E}
  (hM_pm:G.IsPerfectMatching M)
  (ws:T1 ⊆ M) (_hT2M:T2 ⊆ M) (wq:Disjoint T1 T2)
  (wt:∀ e∈T1,(G.qh Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.qh Mᶜ).connectedComponentMk (G.ends e).2)
  (wr:Set.InjOn (fun e=>s((G.qh Mᶜ).connectedComponentMk (G.ends e).1,
   (G.qh Mᶜ).connectedComponentMk (G.ends e).2)) (T1:Set E))
  (wu:(G.qv M T1).IsAcyclic)
  (he0_M:e0∈M) (wo:e0∉T1) (wp:e0∉T2)
  (A:qc5 G M T1 T2 e0) :
  ∃ (color:E->Fin 13) (c₁ c2:Fin 13),G.zd S e0 c_target color c₁ c2:=by
 classical
 let q:=(G.qh Mᶜ).connectedComponentMk;let vj:=if (G.ends A.e_M).1=A.z then q (G.ends A.e_M).2 else q (G.ends A.e_M).1
 let K_away:(G.qh Mᶜ).ConnectedComponent->Prop :=
  fun c=>(G.qv M (T1.erase A.e_M)).Reachable vj c
 obtain ⟨ke,vc,b1',tVal1',kt,kg,kj⟩ :=
  qbx hM_pm ws wt wr wu A.hb₁ A.heM_T1 A.heM_inc
 have k0:∀ c,c=q A.z\/(∀ te∈T1,te∉G.q7 M c)->¬ K_away c :=
  fun c hc=>hc.elim (fun h=>h▸ke) (vc c)
 have r:∀ v:V,¬ K_away (q v)->∀ f∈Mᶜ,f∈G.qa v->b1' f=A.b₁ f:=by
  intro v wf f wa w5
  exact kt f (by
   have h1:q (G.ends f).1=q v:=(qu wa w5).1
   exact fun h=>wf (h1▸h))
 obtain ⟨ka,ku⟩:=_c1.mp A.hdeg_s.1;have o:=_mN.mp (ku.symm▸_mSs ka);let bs:Bool:=A.b₁ ka;let j:E->Bool:=fun e=>decide (∃ g∈A.PC∩G.qa (G.ends e).1,A.b₁ g=true)
 have kv:∀ f∈A.PM,
   (∀ g∈A.PC∩G.qa (G.ends f).1,A.b₁ g=j f) /\
   (∀ g∈A.PC∩G.qa (G.ends f).2,A.b₁ g=j f):=by
  intro f hf;obtain ⟨b0,vg,wc⟩:=A.hPM_same_b f hf
  have km:(A.PC∩G.qa (G.ends f).1).card=1:=by
   have w2:(G.ends f).1≠A.s:=fun h=>A.hdeg_s.2 f hf (h▸(qb _ _ _).mpr (Or.inl rfl));have vu:(G.ends f).1≠A.z:=fun h=>A.hdeg_z.2.2 f hf (h▸(qb _ _ _).mpr (Or.inl rfl));exact (A.hdeg_other _ w2 vu).1 ⟨f,hf,(qb _ _ _).mpr (Or.inl rfl)⟩
  obtain ⟨g1,vq⟩:=_c1.mp km;have kz:g1∈A.PC∩G.qa (G.ends f).1:=vq.symm▸_mSs g1
  have vo:j f=b0:=by
   dsimp only [j]
   cases hb0:b0
   .
    rw [decide_eq_false_iff_not];rintro ⟨g,hg,wl⟩
    have:=vg g hg;rw [hb0] at this;exact Bool.false_ne_true (this.symm.trans wl)
   . rw [decide_eq_true_iff];exact ⟨g1,kz,(vg g1 kz).trans hb0⟩
  rw [vo];exact ⟨vg,wc⟩
 let p:=ww.l12 bs c_target
 have k2:∀ b0:Bool,
   ({if b0 then p.m1 else p.m0,if b0 then p.x2 else p.x1,if b0 then p.a1 else p.a2}:Finset (Fin 13))∈S:=by
  intro b0;cases b0;exact p.hm0;exact p.hm1
 let color:E->Fin 13:=fun e =>
  if e∈M then
   if e∈A.PM then (if j e then p.m1 else p.m0)
   else if e∈T1 then (if tVal1' e then p.g2 else p.g1)
   else if e∈T2 then p.d
   else p.xi
  else
   if e∈A.PC then (if A.b₁ e then p.x2 else p.x1)
   else jn p.a1 p.b1 p.b2 p.a2 (b1' e) (A.b₂ e)
 let vw:Fin 13:=if bs then p.m1 else p.m0;let w6:Fin 13:=p.xi;let c₁:Fin 13:=if (G.ends e0).1=A.s then vw else w6;let c2:Fin 13:=if (G.ends e0).1=A.s then w6 else vw
 have kd:∀ v:V,∃ (m f₁ f₂:E),
   m∈M/\m∈G.qa v/\f₁∈Mᶜ/\f₂∈Mᶜ/\f₁∈G.qa v/\f₂∈G.qa v /\
   f₁≠f₂/\G.qa v={m,f₁,f₂}:=by
  intro v;obtain ⟨m,vd⟩:=_c1.mp (hM_pm v);have v6:=_mN.mp (vd.symm▸_mSs m)
  have vb:(Mᶜ∩G.qa v).card=2:=by
   have w1:Disjoint (M∩G.qa v) (Mᶜ∩G.qa v) :=
    disjoint_compl_right.mono _iSl _iSl
   have ks:(M∩G.qa v)∪(Mᶜ∩G.qa v)=G.qa v:=by
    rw [← _uId,_uC,_uI]
   have hc:=_cA Finset.card ks;rw [_cU w1,hM_pm v,wv v] at hc;omega
  obtain ⟨f₁,f₂,a,kw⟩:=_c2.mp vb;have vi:=_mN.mp (kw.symm▸_mIs f₁ {f₂});have vk:=_mN.mp (kw.symm▸_mIm (_mSs f₂))
  refine ⟨m,f₁,f₂,v6.1,v6.2,vi.1,vk.1,vi.2,vk.2,a,?_⟩
  have ks:(M∩G.qa v)∪(Mᶜ∩G.qa v)=G.qa v:=by
   rw [← _uId,_uC,_uI]
  rw [← ks,vd,kw];ext e;simp [or_left_comm]
 have kh:insert vw (((G.qa A.s).erase e0).image color)∈S:=by
  obtain ⟨m,f₁,f₂,k,k4,w,u,i,b,a,k5⟩:=kd A.s;have v3:e0∈G.qa A.s:=(qb _ _ _).mpr (A.hs_end.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm))
  have vv:m=e0:=by
   obtain ⟨m0,hm0⟩:=_c1.mp (hM_pm A.s)
   exact (_mS.mp (hm0▸_mN.mpr ⟨k,k4⟩)).trans
    (_mS.mp (hm0▸_mN.mpr ⟨he0_M,v3⟩)).symm
  subst m;have kx:f₁≠e0:=fun h=>(_mC.mp w) (h▸he0_M);have kk:f₂≠e0:=fun h=>(_mC.mp u) (h▸he0_M)
  have ko:(G.qa A.s).erase e0={f₁,f₂}:=by
   rw [k5];ext e;simp only [_mE,_mI,_mS];constructor
   .
    rintro ⟨vz,rfl | rfl | rfl⟩
    . exact absurd rfl vz
    . exact Or.inl rfl
    . exact Or.inr rfl
   .
    rintro (rfl | rfl)
    . exact ⟨kx,Or.inr (Or.inl rfl)⟩
    . exact ⟨kk,Or.inr (Or.inr rfl)⟩
  rw [ko,_iI,_iS];have v7:¬ K_away (q A.s):=k0 _ A.hs_safe
  have vr:ka=f₁\/ka=f₂:=by
   have hm1:ka∈G.qa A.s:=o.2;rw [k5,_mI,_mI,_mS] at hm1
   rcases hm1 with rfl | h | h
   . exact False.elim ((_mC.mp (A.hPC_Mc o.1)) he0_M)
   . exact Or.inl h
   . exact Or.inr h
  have h1:=(A.hb₁ A.s e0 he0_M v3 f₁ f₂ w u i b a).1 wo;have h2:=(A.hb₂ A.s e0 he0_M v3 f₁ f₂ w u i b a).1 wp
  rcases vr with rfl | rfl
  .
   have v1:f₂∉A.PC:=fun hm=>a.symm (_mS.mp (ku▸_mN.mpr ⟨hm,b⟩))
   have x:color ka=if bs then p.x2 else p.x1:=by
    dsimp only [color,bs];rw [if_neg (_mC.mp w),if_pos o.1]
   have y:color f₂=if bs then p.a1 else p.a2:=by
    dsimp only [color,bs];rw [if_neg (_mC.mp u),if_neg v1,r A.s v7 f₂ u b];have kp:=qy h1;have kl:=qy h2;have ve:=A.hPC_b_eq ka o.1;rw [kp,kl,← ve];exact qce p.a1 p.b1 p.b2 p.a2 (A.b₁ ka)
   rw [x,y];exact k2 bs
  .
   have v4:f₁∉A.PC:=fun hm=>a (_mS.mp (ku▸_mN.mpr ⟨hm,i⟩))
   have y:color ka=if bs then p.x2 else p.x1:=by
    dsimp only [color,bs];rw [if_neg (_mC.mp u),if_pos o.1]
   have x:color f₁=if bs then p.a1 else p.a2:=by
    dsimp only [color,bs];rw [if_neg (_mC.mp w),if_neg v4,r A.s v7 f₁ w i];have kp:A.b₁ f₁=!(A.b₁ ka):=qy h1.symm;have kl:A.b₂ f₁=!(A.b₂ ka):=qy h2.symm;have ve:=A.hPC_b_eq ka o.1;rw [kp,kl,← ve];exact qce p.a1 p.b1 p.b2 p.a2 (A.b₁ ka)
   rw [qbu,x,y];exact k2 bs
 let t:V:=if (G.ends e0).1=A.s then (G.ends e0).2 else (G.ends e0).1
 have ki:insert w6 (((G.qa t).erase e0).image color)∈S:=by
  have kq:e0∈G.qa t:=by
   dsimp only [t];split_ifs <;> exact (qb _ _ _).mpr (by tauto)
  have wn:t≠A.z:=fun h=>by
   obtain ⟨m0,hm0⟩:=_c1.mp (hM_pm t);have h1:e0=m0:=_mS.mp (hm0▸_mN.mpr ⟨he0_M,kq⟩);have h2:A.e_M=m0:=_mS.mp (hm0▸_mN.mpr ⟨ws A.heM_T1,h▸A.heM_inc⟩);exact wo ((h1.trans h2.symm)▸A.heM_T1)
  obtain ⟨m,f₁,f₂,k,k4,w,u,i,b,a,k5⟩:=kd t
  have vv:m=e0:=by
   obtain ⟨m0,hm0⟩:=_c1.mp (hM_pm t)
   exact (_mS.mp (hm0▸_mN.mpr ⟨k,k4⟩)).trans
    (_mS.mp (hm0▸_mN.mpr ⟨he0_M,kq⟩)).symm
  subst m;have kx:f₁≠e0:=fun h=>(_mC.mp w) (h▸he0_M);have kk:f₂≠e0:=fun h=>(_mC.mp u) (h▸he0_M)
  have ko:(G.qa t).erase e0={f₁,f₂}:=by
   rw [k5];ext e;simp only [_mE,_mI,_mS];constructor
   .
    rintro ⟨vz,rfl | rfl | rfl⟩
    . exact absurd rfl vz
    . exact Or.inl rfl
    . exact Or.inr rfl
   .
    rintro (rfl | rfl)
    . exact ⟨kx,Or.inr (Or.inl rfl)⟩
    . exact ⟨kk,Or.inr (Or.inr rfl)⟩
  rw [ko,_iI,_iS];have ky:A.PC∩G.qa t=∅:=_c0.mp A.hdeg_t.1;have l:f₁∉A.PC:=fun hm=>_nMe f₁ (ky▸_mN.mpr ⟨hm,i⟩);have n:f₂∉A.PC:=fun hm=>_nMe f₂ (ky▸_mN.mpr ⟨hm,b⟩)
  have x:color f₁=jn p.a1 p.b1 p.b2 p.a2 (b1' f₁) (A.b₂ f₁):=by
   dsimp only [color];rw [if_neg (_mC.mp w),if_neg l]
  have y:color f₂=jn p.a1 p.b1 p.b2 p.a2 (b1' f₂) (A.b₂ f₂):=by
   dsimp only [color];rw [if_neg (_mC.mp u),if_neg n]
  have h1:=(kj t wn e0 he0_M kq f₁ f₂ w u i b a).1 wo;have h2:=(A.hb₂ t e0 he0_M kq f₁ f₂ w u i b a).1 wp;rw [x,y,qy h1,qy h2];exact qdl p.hc1 p.hc2 (b1' f₁) (A.b₂ f₁)
 have kf:∀ v:V,v≠(G.ends e0).1->v≠(G.ends e0).2->(G.qa v).image color∈S:=by
  intro v wk wj;have hvs:v≠A.s:=fun h=>A.hs_end.elim (fun h1=>wk (h.trans h1)) (fun h2=>wj (h.trans h2));obtain ⟨m,f₁,f₂,k,k4,w,u,i,b,a,k5⟩:=kd v;rw [k5,_iI,_iI,_iS]
  by_cases vp:v=A.z
  .
   subst vp
   have vx:m=A.e_M:=by
    obtain ⟨m0,hm0⟩:=_c1.mp (hM_pm A.z)
    exact (_mS.mp (hm0▸_mN.mpr ⟨k,k4⟩)).trans
     (_mS.mp (hm0▸_mN.mpr ⟨ws A.heM_T1,A.heM_inc⟩)).symm
   subst vx
   have k9:color A.e_M=p.g2:=by
    dsimp only [color];rw [if_pos k,if_neg (fun hm=>A.hdeg_z.2.2 A.e_M hm A.heM_inc),if_pos A.heM_T1,kg,A.htVal1_eM];rfl
   obtain ⟨gz,kb⟩:=_c1.mp A.hdeg_z.1;have k6:=_mN.mp (kb.symm▸_mSs gz);have kn:=A.hdeg_z.2.1 gz (kb.symm▸_mSs gz)
   have vm:gz=f₁\/gz=f₂:=by
    have hm1:gz∈G.qa A.z:=k6.2;rw [k5,_mI,_mI,_mS] at hm1
    rcases hm1 with rfl | h | h
    . exact False.elim ((_mC.mp (A.hPC_Mc k6.1)) k)
    . exact Or.inl h
    . exact Or.inr h
   have h1:=(A.hb₁ A.z A.e_M k A.heM_inc f₁ f₂ w u i b a).2 A.heM_T1;have h2:=(A.hb₂ A.z A.e_M k A.heM_inc f₁ f₂ w u i b a).1 (_dL.mp wq A.heM_T1)
   rcases vm with rfl | rfl
   .
    have n:f₂∉A.PC:=fun hm=>a.symm (_mS.mp (kb▸_mN.mpr ⟨hm,b⟩))
    have x:color gz=p.x1:=by
     dsimp only [color];rw [if_neg (_mC.mp w),if_pos k6.1,kn.1];rfl
    have y:color f₂=p.b1:=by
     dsimp only [color];rw [if_neg (_mC.mp u),if_neg n,
      r A.z ke f₂ u b,h1.2,A.htVal1_eM,qy h2,kn.2];rfl
    rw [k9,x,y];exact p.hz
   .
    have l:f₁∉A.PC:=fun hm=>a (_mS.mp (kb▸_mN.mpr ⟨hm,i⟩))
    have y:color gz=p.x1:=by
     dsimp only [color];rw [if_neg (_mC.mp u),if_pos k6.1,kn.1];rfl
    have x:color f₁=p.b1:=by
     dsimp only [color];rw [if_neg (_mC.mp w),if_neg l,
      r A.z ke f₁ w i,h1.1,A.htVal1_eM,qy h2.symm,kn.2];rfl
    rw [qbu,k9,x,y];exact p.hz
  .
   by_cases k3:m∈A.PM
   .
    have km:(A.PC∩G.qa v).card=1:=(A.hdeg_other v hvs vp).1 ⟨m,k3,k4⟩;obtain ⟨gv,k8⟩:=_c1.mp km;have k1:=_mN.mp (k8.symm▸_mSs gv)
    have k7:A.b₁ gv=j m:=by
     obtain ⟨wh,wm⟩:=kv m k3
     rcases (qb G v m).mp k4 with h1 | h2
     . exact wh gv (h1▸(k8.symm▸_mSs gv))
     . exact wm gv (h2▸(k8.symm▸_mSs gv))
    have v5:¬ K_away (q v):=k0 _ (A.hPM_safe m k3 v k4)
    have k9:color m=if j m then p.m1 else p.m0:=by
     dsimp only [color];rw [if_pos k,if_pos k3]
    have vl:gv=f₁\/gv=f₂:=by
     have hm1:gv∈G.qa v:=k1.2;rw [k5,_mI,_mI,_mS] at hm1
     rcases hm1 with rfl | h | h
     . exact False.elim ((_mC.mp (A.hPC_Mc k1.1)) k)
     . exact Or.inl h
     . exact Or.inr h
    have kr:=A.hPM_notT m k3;have h1:=(A.hb₁ v m k k4 f₁ f₂ w u i b a).1 kr.1;have h2:=(A.hb₂ v m k k4 f₁ f₂ w u i b a).1 kr.2.1
    rcases vl with rfl | rfl
    .
     have n:f₂∉A.PC:=fun hm=>a.symm (_mS.mp (k8▸_mN.mpr ⟨hm,b⟩))
     have x:color gv=if j m then p.x2 else p.x1:=by
      dsimp only [color];rw [if_neg (_mC.mp w),if_pos k1.1,k7]
     have y:color f₂=if j m then p.a1 else p.a2:=by
      dsimp only [color];rw [if_neg (_mC.mp u),if_neg n,
       r v v5 f₂ u b,qy h1,qy h2,
       ← A.hPC_b_eq gv k1.1,k7]
      cases j m <;> rfl
     rw [k9,x,y];exact k2 (j m)
    .
     have l:f₁∉A.PC:=fun hm=>a (_mS.mp (k8▸_mN.mpr ⟨hm,i⟩))
     have y:color gv=if j m then p.x2 else p.x1:=by
      dsimp only [color];rw [if_neg (_mC.mp u),if_pos k1.1,k7]
     have x:color f₁=if j m then p.a1 else p.a2:=by
      dsimp only [color];rw [if_neg (_mC.mp w),if_neg l,
       r v v5 f₁ w i,qy h1.symm,qy h2.symm,
       ← A.hPC_b_eq gv k1.1,k7]
      cases j m <;> rfl
     rw [qbu,k9,x,y];exact k2 (j m)
   .
    have w3:∀ f∈A.PM,f∉G.qa v:=by
     intro f vt w5;obtain ⟨m0,hm0⟩:=_c1.mp (hM_pm v)
     have wg:f=m :=
      (_mS.mp (hm0▸_mN.mpr ⟨A.hPM_M vt,w5⟩)).trans
      (_mS.mp (hm0▸_mN.mpr ⟨k,k4⟩)).symm
     exact k3 (wg▸vt)
    rcases (A.hdeg_other v hvs vp).2 w3 with h0 | ⟨h2card,kr⟩
    .
     have ky:A.PC∩G.qa v=∅:=_c0.mp h0;have l:f₁∉A.PC:=fun hm=>_nMe f₁ (ky▸_mN.mpr ⟨hm,i⟩);have n:f₂∉A.PC:=fun hm=>_nMe f₂ (ky▸_mN.mpr ⟨hm,b⟩)
     have x:color f₁=jn p.a1 p.b1 p.b2 p.a2 (b1' f₁) (A.b₂ f₁):=by
      dsimp only [color];rw [if_neg (_mC.mp w),if_neg l]
     have y:color f₂=jn p.a1 p.b1 p.b2 p.a2 (b1' f₂) (A.b₂ f₂):=by
      dsimp only [color];rw [if_neg (_mC.mp u),if_neg n]
     obtain ⟨va,vy⟩:=kj v vp m k k4 f₁ f₂ w u i b a;obtain ⟨v9,w4⟩:=A.hb₂ v m k k4 f₁ f₂ w u i b a;rw [x,y]
     by_cases kc:m∈T1
     .
      have w0:m∉T2:=_dL.mp wq kc;obtain ⟨w7,w9⟩:=vy kc
      have k9:color m=if tVal1' m then p.g2 else p.g1:=by
       dsimp only [color];rw [if_pos k,if_neg k3,if_pos kc]
      rw [k9,w7,w9,qy (v9 w0)];exact qei p.hc3 p.hc4 (tVal1' m) (A.b₂ f₁)
     .
      by_cases v8:m∈T2
      .
       obtain ⟨w8,we⟩:=w4 v8
       have k9:color m=p.d:=by
        dsimp only [color];rw [if_pos k,if_neg k3,if_neg kc,if_pos v8]
       rw [k9,qy (va kc),w8,we];exact qeh p.hc5 p.hc6 (b1' f₁) (A.tVal2 m)
      .
       have k9:color m=p.xi:=by
        dsimp only [color];rw [if_pos k,if_neg k3,if_neg kc,if_neg v8]
       rw [k9,qy (va kc),qy (v9 v8)];exact qdl p.hc1 p.hc2 (b1' f₁) (A.b₂ f₁)
    .
     have vf:A.PC∩G.qa v ⊆ {f₁,f₂}:=by
      intro e he;obtain ⟨wb,wd⟩:=_mN.mp he;rw [k5,_mI,_mI,_mS] at wd
      rcases wd with rfl | rfl | rfl
      . exact False.elim ((_mC.mp (A.hPC_Mc wb)) k)
      . exact _mIs _ _
      . exact _mIm (_mSs _)
     have v0:A.PC∩G.qa v={f₁,f₂} :=
      _eSC vf (by rw [_cP a,h2card])
     have vn:f₁∈A.PC:=(_mN.mp (v0.symm▸_mIs f₁ {f₂})).1;have vs:f₂∈A.PC:=(_mN.mp (v0.symm▸_mIm (_mSs f₂))).1;have vh:=kr m k k4
     have k9:color m=p.xi:=by
      dsimp only [color];rw [if_pos k,if_neg k3,if_neg vh.1,if_neg vh.2]
     have x:color f₁=if A.b₁ f₁ then p.x2 else p.x1:=by
      dsimp only [color];rw [if_neg (_mC.mp w),if_pos vn]
     have y:color f₂=if A.b₁ f₂ then p.x2 else p.x1:=by
      dsimp only [color];rw [if_neg (_mC.mp u),if_pos vs]
     have h1:=(A.hb₁ v m k k4 f₁ f₂ w u i b a).1 vh.1;rw [k9,x,y,qy h1]
     cases A.b₁ f₁
     . exact p.hpc
     . exact xk p.hpc
 refine ⟨color,c₁,c2,kf,?_,?_,?_⟩
 .
  dsimp only [c₁];split_ifs with h1s
  . rw [h1s];exact kh
  .
   have v2:t=(G.ends e0).1:=by dsimp only [t];rw [if_neg h1s]
   rw [← v2];exact ki
 .
  dsimp only [c2];split_ifs with h1s
  .
   have v2:t=(G.ends e0).2:=by dsimp only [t];rw [if_pos h1s]
   rw [← v2];exact ki
  .
   have wi:(G.ends e0).2=A.s:=A.hs_end.elim (fun h=>False.elim (h1s h.symm)) Eq.symm;rw [wi];exact kh
 .
  dsimp only [c₁,c2];split_ifs
  . exact p.hvs
  . exact qbz p.hvs
theorem qd8 (S:Finset (Finset (Fin 13))) (vb:zc S)
  {G:qe V E} (va:G.q4) (vc:G.qj) {e0:E}
  (D:jp G e0)
  (hodd:∃ c:(G.qh D.Mᶜ).ConnectedComponent,Odd c.supp.ncard)
  (c_target:Fin 13) :
  ∃ (color:E->Fin 13) (c₁ c2:Fin 13),G.zd S e0 c_target color c₁ c2:=by
 classical
 let q:=(G.qh D.Mᶜ).connectedComponentMk
 have n:∃ c:(G.qh D.Mᶜ).ConnectedComponent,∃ e∈D.T1∪D.T2,e∈G.q7 D.M c:=by
  obtain ⟨c,k8⟩:=hodd;have hT1_odd:=(D.hT1_odd c).mpr k8
  have k0:((D.T1:Set E)∩G.q7 D.M c).Nonempty:=by
   by_contra h
   rw [Set.not_nonempty_iff_eq_empty] at h;rw [h,Set.ncard_empty] at hT1_odd;exact Nat.not_odd_zero hT1_odd
  obtain ⟨e,ko,kk⟩:=k0;exact ⟨c,e,_mL _ ko,kk⟩
 obtain ⟨v₀,v5,Q,kz,g,k1,a,r⟩ :=
  qbw vc (M:=D.M) (T1:=D.T1) (T2:=D.T2) (e0:=e0) n
 let S₀:Finset V:=({(G.ends e0).1,(G.ends e0).2}:Finset V).filter (fun v=>q v=v₀)
 have ka:S₀.Nonempty:=by
  rcases kz with h1 | h2
  . exact ⟨(G.ends e0).1,_mF.mpr ⟨_mIs _ _,h1.symm⟩⟩
  . exact ⟨(G.ends e0).2,_mF.mpr ⟨_mIm (_mSs _),h2.symm⟩⟩
 have o:∀ v∈S₀,∀ e∈D.T1∪D.T2,e∉G.qa v:=by
  intro v kf e ky v9;have j:=(_mF.mp kf).1
  have l:e0∈G.qa v:=by
   rw [_mI,_mS] at j
   rw [qb];rcases j with rfl | rfl;exact Or.inl rfl;exact Or.inr rfl
  have v7:e∈D.M:=(_mUn.mp ky).elim (fun h=>D.hS1_M (D.hT1_sub h)) (fun h=>D.hS2_M (D.hT2_sub h));obtain ⟨m0,hm0⟩:=_c1.mp (D.hM_pm v)
  have ks:e=e0 :=
   (_mS.mp (hm0▸_mN.mpr ⟨v7,v9⟩)).trans
   (_mS.mp (hm0▸_mN.mpr ⟨D.he0_M,l⟩)).symm
  rcases _mUn.mp (ks▸ky) with h1 | h2
  . exact D.he0_S1 (D.hT1_sub h1)
  . exact D.he0_S2 (D.hT2_sub h2)
 have y:∀ v∈S₀,∀ m∈D.M,m∈G.qa v ->
   q (G.ends m).1∉Q.support.tail/\q (G.ends m).2∉Q.support.tail:=by
  intro v kf m k5 k6;have j:=(_mF.mp kf).1
  have l:e0∈G.qa v:=by
   rw [_mI,_mS] at j
   rw [qb];rcases j with rfl | rfl;exact Or.inl rfl;exact Or.inr rfl
  obtain ⟨m0,hm0⟩:=_c1.mp (D.hM_pm v)
  have kp:m=e0 :=
   (_mS.mp (hm0▸_mN.mpr ⟨k5,k6⟩)).trans
   (_mS.mp (hm0▸_mN.mpr ⟨D.he0_M,l⟩)).symm
  subst kp;exact ⟨fun h=>(r _ h).1 rfl,fun h=>(r _ h).2 rfl⟩
 have k9:Disjoint D.T1 D.T2:=D.hdisj12.mono_left D.hT1_sub
 obtain ⟨s,z,e_M,PC,PM,hsS0,hz_q,heM_T,heM_z,hPCMc,hPMM,hPCsupp,hPMprops,
  hdegs,hPMns,hdegz,hPMnz,hS0_oth,hdegoth,halign⟩ :=
  qcc va D.hM_pm (D.hT1_sub.trans D.hS1_M) (D.hT2_sub.trans D.hS2_M) k9
   (fun e he=>D.hS1_nl e (D.hT1_sub he)) (fun e he=>D.hS2_nl e (D.hT2_sub he))
   Q k1 g a S₀ ka (fun v hv=>(_mF.mp hv).2) o y
 have hs_end:s=(G.ends e0).1\/s=(G.ends e0).2:=by
  have:=(_mF.mp hsS0).1;rwa [_mI,_mS] at this
 have k7:let t:=if (G.ends e0).1=s then (G.ends e0).2 else (G.ends e0).1
   (PC∩G.qa t).card=0/\(∀ f∈PM,f∉G.qa t):=by
  dsimp only;let t:=if (G.ends e0).1=s then (G.ends e0).2 else (G.ends e0).1
  have v8:t≠s:=by
   dsimp only [t];split_ifs with h1
   . exact fun h=>G.loopless e0 (h1.trans h.symm)
   . exact h1
  have k3:t=(G.ends e0).1\/t=(G.ends e0).2:=by dsimp only [t];split_ifs <;> tauto
  by_cases kj:q t=v₀
  .
   have kq:t∈S₀:=_mF.mpr ⟨by rw [_mI,_mS];exact k3,kj⟩
   exact hS0_oth t kq v8
  .
   have u:q t∉Q.support:=by
    cases hQ:Q with
    | nil=>simp [kj]
    | cons _ tail' =>
     rw [Walk.support_cons,List.mem_cons,not_or]
     refine ⟨kj,fun hm=>?_⟩
     have kt:q t∈Q.support.tail:=by rw [hQ,Walk.support_cons,List.tail_cons];exact hm
     rcases k3 with h1 | h2
     . exact (r _ kt).1 (_cA q h1)
     . exact (r _ kt).2 (_cA q h2)
   refine ⟨?_,?_⟩
   .
    have h0:PC∩G.qa t=∅:=by
     ext e;simp only [_mN,_nMe,iff_false,not_and];intro kb v1;have h1:=(qu (hPCMc kb) v1).1;have h2:=hPCsupp e kb;change (G.qh D.Mᶜ).connectedComponentMk (G.ends e).1∈Q.support at h2;rw [h1] at h2;exact u h2
    rw [h0,_cE]
   .
    intro f hfPM hft;obtain ⟨_,ki,kl,_⟩:=hPMprops f hfPM
    rcases (qb G t f).mp hft with h1 | h2
    . exact u (_cA q h1▸ki)
    . exact u (_cA q h2▸kl)
 have p:∀ c∈Q.support,c=q z\/(∀ e∈D.T1∪D.T2,e∉G.q7 D.M c):=by
  intro c hc
  by_cases kr:c=q z
  . exact Or.inl kr
  .
   right
   have v4:c∈Q.support.dropLast:=by
    have ke:Q.support.getLast (Walk.support_ne_nil Q)=v5:=Walk.getLast_support Q;have kw:=(List.dropLast_append_getLast (Walk.support_ne_nil Q)).symm;rw [ke] at kw;rw [kw,List.mem_append,List.mem_singleton] at hc
    exact hc.resolve_right (fun h=>kr (h.trans hz_q.symm))
   exact fun e he hc'=>a c v4 ⟨e,he,hc'⟩
 have b:∀ (D':jp G e0),D'.M=D.M ->
   D'.T1∪D'.T2=D.T1∪D.T2->e_M∈D'.T1 ->
   ∃ (color:E->Fin 13) (c₁ c2:Fin 13),G.zd S e0 c_target color c₁ c2:=by
  intro D' x w heM_T1';have hdisj':Disjoint D'.T1 D'.T2:=D'.hdisj12.mono_left D'.hT1_sub;have kc:G.qv D'.M D'.T1 ≤ G.qv D'.M D'.S1:=fun _ _ ⟨k0,e,he,h⟩=>⟨k0,e,D'.hT1_sub he,h⟩
  have ku:G.qv D'.M D'.T2 ≤ G.qv D'.M D'.S2:=fun _ _ ⟨k0,e,he,h⟩=>⟨k0,e,D'.hT2_sub he,h⟩
  obtain ⟨b₁,tVal1,hb₁⟩:=jm va D'.hM_pm
   (D'.hT1_sub.trans D'.hS1_M) (fun e he=>D'.hS1_nl e (D'.hT1_sub he))
   (D'.hS1_inj.mono D'.hT1_sub) (D'.hS1_ac.anti kc) D'.hT1_odd
  obtain ⟨b₂,tVal2,hb₂⟩:=jm va D'.hM_pm
   (D'.hT2_sub.trans D'.hS2_M) (fun e he=>D'.hS2_nl e (D'.hT2_sub he))
   (D'.hS2_inj.mono D'.hT2_sub) (D'.hS2_ac.anti ku) D'.hT2_odd
  have hb1':G.zm D.M D'.T1 b₁ tVal1:=x▸hb₁;have hb2':G.zm D.M D'.T2 b₂ tVal2:=x▸hb₂
  obtain ⟨b1'',tVal1'',b2'',tVal2'',kn,km,kd,kg,kh,k4,_⟩ :=
   halign D'.T1 D'.T2 w hdisj' heM_T1' b₁ tVal1 b₂ tVal2 hb1' hb2'
  have k:∀ f∈PM,f≠e0:=fun f hf hfe=>by
   subst f;exact hPMns e0 hf ((qb _ _ _).mpr (hs_end.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)))
  let Adata:qc5 G D.M D'.T1 D'.T2 e0:={
   s:=s,z:=z,e_M:=e_M,PC:=PC,PM:=PM
   b₁:=b1'',tVal1:=tVal1'',b₂:=b2'',tVal2:=tVal2''
   hs_end:=hs_end,heM_T1:=heM_T1',heM_inc:=heM_z
   hPC_Mc:=hPCMc,hPM_M:=hPMM,hb₁:=kn,hb₂:=km,htVal1_eM:=kd
   hPC_b_eq:=kg
   hPM_notT:=fun f hf =>
    let kv:=(hPMprops f hf).1
    ⟨fun h=>kv (w▸_mL _ h),
    fun h=>kv (w▸_mR _ h),k f hf⟩
   hPM_same_b:=k4
   hdeg_s:=⟨hdegs,hPMns⟩
   hdeg_z:=⟨hdegz,kh,hPMnz⟩
   hdeg_t:=k7
   hdeg_other:=fun v hvs kx =>
    ⟨(hdegoth v hvs kx).1,fun v3=>((hdegoth v hvs kx).2 v3).elim Or.inl
     (fun ⟨h2,hm⟩=>Or.inr ⟨h2,fun m k5 k6 =>
      ⟨fun h=>hm m k5 k6 (w▸_mL _ h),
      fun h=>hm m k5 k6 (w▸_mR _ h)⟩⟩)⟩
   hPC_safe:=fun e he=>(p _ (hPCsupp e he)).elim Or.inl
    (fun i=>Or.inr (fun te k2=>i te (w▸_mL _ k2)))
   hPM_safe:=fun f hf v v6 =>
    let ⟨_,ki,kl,_⟩:=hPMprops f hf
    have v0:q v∈Q.support:=by
     rcases (qb G v f).mp v6 with h1 | h2
     . exact _cA q h1▸ki
     . exact _cA q h2▸kl
    (p _ v0).elim Or.inl
     (fun i=>Or.inr (fun te k2=>i te (w▸_mL _ k2)))
   hs_safe :=
    have v2:q s∈Q.support:=by
     rw [(_mF.mp hsS0).2];exact Walk.start_mem_support Q
    (p _ v2).elim Or.inl
     (fun i=>Or.inr (fun te k2=>i te (w▸_mL _ k2)))
  }
  exact qc2 S vb c_target va D.hM_pm
   (x▸D'.hT1_sub.trans D'.hS1_M) (x▸D'.hT2_sub.trans D'.hS2_M) hdisj'
   (x▸fun e he=>D'.hS1_nl e (D'.hT1_sub he))
   (x▸D'.hS1_inj.mono D'.hT1_sub)
   (x▸D'.hS1_ac.anti kc)
   D.he0_M (fun h=>D'.he0_S1 (D'.hT1_sub h)) (fun h=>D'.he0_S2 (D'.hT2_sub h)) Adata
 exact (_mUn.mp heM_T).elim
  (fun h1=>b D rfl rfl h1)
  (fun h2=>b D.swap rfl (Finset.union_comm D.T2 D.T1) h2)
def jr (G:qe V E):Prop :=
 ∀ e₁ e₂:E,s((G.ends e₁).1,(G.ends e₁).2)=s((G.ends e₂).1,(G.ends e₂).2)->e₁=e₂
def jj (G:qe V E):Prop :=
 ∀ U:Finset V,U.Nonempty->Uᶜ.Nonempty->1 ≤ (G.qc U).card
def z4 (G:qe V E) (e0:E):Prop :=
 ∀ f₁ f₂:E,f₁≠e0->f₂≠e0 ->
  s((G.ends f₁).1,(G.ends f₁).2)=s((G.ends f₂).1,(G.ends f₂).2)->f₁=f₂
def qt (n a x:ℕ):ℕ:=if a ≤ x then x - a else x + n - a
def qx {n:ℕ} (hn:0 < n) (i:Fin n):Fin n :=
 ⟨if i.1=0 then n - 1 else i.1 - 1,by split_ifs <;> omega⟩
def z9 {n:ℕ} (hn:0 < n) (i:Fin n):Fin n :=
 ⟨if i.1 + 1=n then 0 else i.1 + 1,by split_ifs <;> omega⟩
lemma qee {n a x:ℕ} (ha:a < n) (hx:x < n):qt n a x < n:=by
 unfold qt;split_ifs <;> omega
lemma qdk {n a:ℕ}:qt n a a=0:=by simp [qt]
lemma qcd {n a x:ℕ} (ha:a < n):qt n a x=0↔x=a:=by
 unfold qt;split_ifs <;> omega
lemma qb8 {n:ℕ} (hn:0 < n) {a:ℕ} (ha:a < n) (i:Fin n) (p:i.1≠a) :
  qt n a (qx hn i).1 + 1=qt n a i.1:=by
 unfold qt qx;simp only;split_ifs <;> omega
lemma qd9 {n:ℕ} (hn:0 < n) {a:ℕ} (ha:a < n) (i:Fin n) (p:i.1=a) :
  qt n a (qx hn i).1=n - 1:=by
 unfold qt qx;simp only;split_ifs <;> omega
lemma zt {n a x:ℕ} (ha:a < n) (heven:n % 2=0) :
  qt n a x % 2=(x + a) % 2:=by
 unfold qt;split_ifs <;> omega
def qw (n a:ℕ) (c0 c1:Fin 13) (i:ℕ):Fin 13 :=
 if qt n a i % 2=0 then c0 else c1
lemma q5 {S:Finset (Finset (Fin 13))} {p0:Fin 13}
  {n:ℕ} (hn:0 < n) {a:ℕ} (ha:a < n) (i:Fin n) (r:i.1≠a)
  {c0 c1:Fin 13} (hblk:({p0,c0,c1}:Finset (Fin 13))∈S) :
  ({qw n a c0 c1 (qx hn i).1,qw n a c0 c1 i.1,p0}:Finset (Fin 13))∈S:=by
 have q:=qb8 hn ha i r;unfold qw
 have p:qt n a (qx hn i).1 % 2=0↔qt n a i.1 % 2≠0:=by omega
 by_cases h:qt n a i.1 % 2=0
 .
  have h':qt n a (qx hn i).1 % 2≠0:=by omega
  rw [if_neg h',if_pos h]
  convert hblk using 1;ext x;simp;tauto
 .
  have h':qt n a (qx hn i).1 % 2=0:=by omega
  rw [if_pos h',if_neg h]
  convert hblk using 1;ext x;simp;tauto
lemma q9 {n a:ℕ} (c0 c1:Fin 13):qw n a c0 c1 a=c0:=by
 simp [qw,qdk]
lemma ji {n:ℕ} (hn:0 < n) {a:ℕ} (ha:a < n) (b:Fin n) (q:b.1≠a)
  (heven:qt n a b.1 % 2=0) (c0 c1:Fin 13) :
  qw n a c0 c1 (qx hn b).1=c1:=by
 have p:=qb8 hn ha b q
 unfold qw;rw [if_neg (by omega)]
lemma qav {n:ℕ} (hn:0 < n) {a:ℕ} (ha:a < n) (b:Fin n) (q:b.1≠a)
  (hodd:qt n a b.1 % 2=1) (c0 c1:Fin 13) :
  qw n a c0 c1 (qx hn b).1=c0:=by
 have p:=qb8 hn ha b q
 unfold qw;rw [if_pos (by omega)]
lemma jy {n:ℕ} (matchF:Fin n->Fin n)
  (ks:∀ i,matchF (matchF i)=i) (ku:∀ i,matchF i≠i)
  {L R:ℕ} (kw:L < R) (hRn:R < n)
  (kt:∀ i:Fin n,L ≤ i.1->i.1 ≤ R->L ≤ (matchF i).1/\(matchF i).1 ≤ R)
  (kv:∀ i:Fin n,L ≤ i.1->i.1 ≤ R->(matchF i).1≠i.1 + 1/\i.1≠(matchF i).1 + 1) :
  ∃ (a v1 v2 d:Fin n),
   L ≤ a.1/\a.1 < v1.1/\v1.1 + 1=v2.1/\v2.1 < d.1/\d.1 ≤ R /\
   matchF v1=d/\matchF v2=a:=by
 classical
 have t:∀ (A B:ℕ),L ≤ A->A < B->B ≤ R ->
   (∀ i:Fin n,A ≤ i.1->i.1 ≤ B->A ≤ (matchF i).1/\(matchF i).1 ≤ B) ->
   ∃ (x x2 y y2:Fin n),
    A ≤ x.1/\x.1 < x2.1/\x2.1 < y.1/\y.1 < y2.1/\y2.1 ≤ B /\
    matchF x=y/\matchF x2=y2:=by
  intro A B hLA hAB hBR k6
  have l:∃ k:ℕ,∃ (x y:Fin n),
    A ≤ x.1/\x.1 < y.1/\y.1 ≤ B/\matchF x=y/\y.1 - x.1=k:=by
   let i0:Fin n:=⟨A,by omega⟩
   have hi0:i0.1=A:=rfl
   have hm:=k6 i0 (by omega) (by omega)
   have kd:(matchF i0).1≠A:=fun h=>ku i0 (Fin.ext (by omega))
   exact ⟨(matchF i0).1 - A,i0,matchF i0,by omega,by omega,hm.2,rfl,by omega⟩
  obtain ⟨x,y,kl,hxy,kh,e,k0⟩:=Nat.find_spec l
  have j:∀ (u v:Fin n),A ≤ u.1->u.1 < v.1->v.1 ≤ B->matchF u=v ->
    y.1 - x.1 ≤ v.1 - u.1:=fun u v kg km kn kf =>
   k0.symm▸Nat.find_min' l ⟨u,v,kg,km,kn,kf,rfl⟩
  have ko:x.1 + 1 < y.1:=by
   have ki:=(kv x (by omega) (by omega)).1
   rw [e] at ki;omega
  let w:Fin n:=⟨x.1 + 1,by omega⟩
  have kk:w.1=x.1 + 1:=rfl;let z:Fin n:=matchF w
  have r:=k6 w (by omega) (by omega)
  have kc:z.1≠w.1:=fun h=>ku w (Fin.ext h)
  have kb:z.1≠x.1:=fun h=>by
   have:=_cA matchF (Fin.ext h:z=x)
   rw [ks w,e] at this;exact absurd (_cA Fin.val this) (by omega)
  have ka:z.1≠y.1:=fun h=>by
   have:=_cA matchF (Fin.ext h:z=y)
   rw [ks w,← e,ks x] at this;exact absurd (_cA Fin.val this) (by omega)
  by_cases k3:z.1 < x.1
  . exact ⟨z,x,w,y,r.1,k3,by omega,by omega,kh,ks w,e⟩
  .
   by_cases k1:y.1 < z.1
   . exact ⟨x,w,y,z,kl,by omega,by omega,k1,r.2,e,rfl⟩
   .
    exfalso
    by_cases hzw:z.1 < w.1
    . omega
    . have hle:=j w z (by omega) (by omega) (by omega) rfl;omega
 have f:∃ g:ℕ,∃ (x x2 y y2:Fin n),
   L ≤ x.1/\x.1 < x2.1/\x2.1 < y.1/\y.1 < y2.1/\y2.1 ≤ R /\
   matchF x=y/\matchF x2=y2/\y.1 - x2.1=g:=by
  obtain ⟨x,x2,y,y2,h1,h2,h3,h4,h5,h6,h7⟩:=t L R le_rfl kw le_rfl kt;exact ⟨y.1 - x2.1,x,x2,y,y2,h1,h2,h3,h4,h5,h6,h7,rfl⟩
 obtain ⟨x,x2,y,y2,k7,k8,kp,k5,o,e,m,k9⟩:=Nat.find_spec f
 have p:∀ (a b c d:Fin n),
   L ≤ a.1->a.1 < b.1->b.1 < c.1->c.1 < d.1->d.1 ≤ R ->
   matchF a=c->matchF b=d->y.1 - x2.1 ≤ c.1 - b.1:=fun a b c d h1 h2 h3 h4 h5 h6 h7 =>
  k9.symm▸Nat.find_min' f ⟨a,b,c,d,h1,h2,h3,h4,h5,h6,h7,rfl⟩
 have k2:x2.1 + 1=y.1:=by
  by_contra kd
  have hlt:x2.1 + 1 < y.1:=by omega
  by_cases q:∀ i:Fin n,x2.1 + 1 ≤ i.1->i.1 ≤ y.1 - 1 ->
    x2.1 + 1 ≤ (matchF i).1/\(matchF i).1 ≤ y.1 - 1
  .
   by_cases kr:x2.1 + 1=y.1 - 1
   .
    let w:Fin n:=⟨x2.1 + 1,by omega⟩
    have kk:w.1=x2.1 + 1:=rfl
    have hw:=q w (by omega) (by omega)
    exact ku w (Fin.ext (by omega))
   .
    obtain ⟨a,b,c,d,h1,h2,h3,h4,h5,h6,h7⟩ :=
     t (x2.1 + 1) (y.1 - 1) (by omega) (by omega) (by omega) q
    have:=p a b c d (by omega) h2 h3 h4 (by omega) h6 h7;omega
  .
   push Not at q;obtain ⟨w,hw1,hw2,k4⟩:=q;let z:=matchF w
   have r:=kt w (by omega) (by omega)
   have kq:z.1≠x2.1:=fun h=>by
    have:=_cA matchF (Fin.ext h:z=x2)
    rw [ks w,m] at this;exact absurd (_cA Fin.val this) (by omega)
   have hzy:z.1≠y.1:=fun h=>by
    have:=_cA matchF (Fin.ext h:z=y)
    rw [ks w,← e,ks x] at this;exact absurd (_cA Fin.val this) (by omega)
   by_cases kj:z.1 < x2.1
   . have:=p z x2 w y2 r.1 kj (by omega) (by omega) o (ks w) m;omega
   .
    have ke:y.1 < z.1:=by
     have:y.1 - 1 < z.1:=k4 (by omega);omega
    have:=p x w y z k7 (by omega) (by omega) ke r.2 e rfl;omega
 exact ⟨x,x2,y,y2,k7,k8,k2,k5,o,m,by rw [← e,ks x]⟩
def xe (S:Finset (Finset (Fin 13))) (c_target:Fin 13)
  {n:ℕ} (hn0:0 < n) (matchF:Fin n->Fin n):Prop :=
 ∃ (cycCol chordCol:Fin n->Fin 13) (c₁ c2:Fin 13) (used:Finset (Fin 13)),
  used.card ≤ 5 /\
  (∀ i,chordCol (matchF i)=chordCol i) /\
  ({c₁,c2,c_target}:Finset (Fin 13))∈S /\
  c₁∈used/\c2∈used /\
  ({cycCol (qx hn0 ⟨0,hn0⟩),cycCol ⟨0,hn0⟩,c₁}:Finset (Fin 13))∈S /\
  ({cycCol (qx hn0 (matchF ⟨0,hn0⟩)),cycCol (matchF ⟨0,hn0⟩),c2}:Finset (Fin 13))∈S /\
  (∀ i:Fin n,i.1≠0->i≠matchF ⟨0,hn0⟩ ->
   chordCol i∈used /\
   ({cycCol (qx hn0 i),cycCol i,chordCol i}:Finset (Fin 13))∈S)
private lemma qet (S:Finset (Finset (Fin 13))) (e:zc S) (c_target:Fin 13)
  {n:ℕ} (g:4 ≤ n) (heven:n % 2=0)
  (matchF:Fin n->Fin n) (f:∀ i,matchF i≠i)
  (c:(matchF ⟨0,by omega⟩).1 % 2=0) :
  xe S c_target (by omega:0 < n) matchF:=by
 let q:=e.l13c1 c_target
 have r:0 < n:=by omega
 let z0:Fin n:=⟨0,r⟩;let j0:Fin n:=matchF z0;have hj0_even':j0.1 % 2=0:=c;have u:j0.1≠0:=fun h=>f z0 (Fin.ext h)
 let p:Fin n->Fin 13:=fun i =>
  if i.1 < j0.1 then qw n 0 q.p1 q.p4 i.1 else qw n j0.1 q.p7 q.p2 i.1
 refine ⟨p,fun _=>q.p0,q.p5,q.p3,{q.p0,q.p5,q.p3},
  (qeg _ _ _).trans (by omega),fun _=>rfl,
  q.h5,by simp,by simp,?_,?_,?_⟩
 .
  have y:(qx r z0).1=n - 1:=by simp [qx,z0]
  have t:p (qx r z0)=q.p2:=by
   dsimp only [p];rw [y,if_neg (by omega)]
   unfold qw qt;simp only [show j0.1 ≤ n - 1 by omega,↓reduceIte];rw [if_neg (by omega)]
  have v:p z0=q.p1:=by
   dsimp only [p,z0];rw [if_pos (by omega)];exact q9 q.p1 q.p4
  rw [t,v];exact qbz q.h3
 .
  have a:(qx r j0).1=j0.1 - 1:=by unfold qx;simp [u]
  have t:p (qx r j0)=q.p4:=by
   dsimp only [p];rw [a,if_pos (by omega)]
   unfold qw qt;simp only [Nat.zero_le,↓reduceIte,Nat.sub_zero];rw [if_neg (by omega)]
  have v:p j0=q.p7:=by
   dsimp only [p];rw [if_neg (by omega)];exact q9 q.p7 q.p2
  rw [t,v];exact q.h4
 .
  intro i hi0 hij0
  refine ⟨by simp,?_⟩
  have x:i.1≠j0.1:=fun h=>hij0 (Fin.ext h)
  have b:(qx r i).1=i.1 - 1:=by unfold qx;simp [hi0]
  by_cases w:i.1 < j0.1
  .
   have h1:p (qx r i)=qw n 0 q.p1 q.p4 (qx r i).1:=by
    dsimp only [p];rw [if_pos (by omega)]
   have h2:p i=qw n 0 q.p1 q.p4 i.1:=by dsimp only [p];rw [if_pos w]
   rw [h1,h2];exact q5 r r i hi0 q.h1
  .
   have h1:p (qx r i)=qw n j0.1 q.p7 q.p2 (qx r i).1:=by
    dsimp only [p];rw [if_neg (by omega)]
   have h2:p i=qw n j0.1 q.p7 q.p2 i.1:=by dsimp only [p];rw [if_neg w]
   rw [h1,h2];exact q5 r j0.2 i x (xk q.h2)
private lemma qes (S:Finset (Finset (Fin 13))) (v2:zc S) (c_target:Fin 13)
  {n:ℕ} (hn4:4 ≤ n) (heven:n % 2=0)
  (matchF:Fin n->Fin n) (ky:∀ i,matchF (matchF i)=i) (v1:∀ i,matchF i≠i)
  (kz:(matchF ⟨0,by omega⟩).1 % 2=1)
  (u0:Fin n) (kx:u0.1≠0) (kw:u0≠matchF ⟨0,by omega⟩)
  (v0:u0.1 % 2=(matchF u0).1 % 2) :
  xe S c_target (by omega:0 < n) matchF:=by
 classical
 let r:=v2.l13c2 c_target
 have w:0 < n:=by omega
 let z0:Fin n:=⟨0,w⟩;let j0:Fin n:=matchF z0;have kv:z0.1=0:=rfl;have hj0_odd':j0.1 % 2=1:=kz
 have m:j0.1≠0:=fun h=>v1 z0 (Fin.ext (by omega))
 let v₀:=matchF u0;have kp:u0.1 % 2=v₀.1 % 2:=v0
 have b:v₀.1≠0:=fun h=>by
  have:=_cA matchF (Fin.ext (by omega):v₀=z0);rw [ky u0] at this;exact kw this
 have y:v₀≠j0:=fun h=>by
  have:=_cA matchF h;rw [ky u0,ky z0] at this;exact kx (_cA Fin.val this)
 have k4:u0≠v₀:=(v1 u0).symm;let p:Fin n:=if u0.1 % 2=0 then z0 else j0;let u:Fin n:=if qt n p.1 u0.1 < qt n p.1 v₀.1 then u0 else v₀;let v:Fin n:=if qt n p.1 u0.1 < qt n p.1 v₀.1 then v₀ else u0
 have a:matchF u=v:=by
  dsimp only [u,v];split_ifs
  . rfl
  . exact ky u0
 have e:matchF v=u:=by rw [← a,ky u]
 have c:u.1≠p.1:=by
  dsimp only [u,p];split_ifs <;>
   first | exact kx | exact b | exact fun h=>kw (Fin.ext h) | exact fun h=>y (Fin.ext h)
 have l:v.1≠p.1:=by
  dsimp only [v,p];split_ifs <;>
   first | exact kx | exact b | exact fun h=>kw (Fin.ext h) | exact fun h=>y (Fin.ext h)
 have kb:0 < qt n p.1 u.1:=by
  have h0:=(qcd p.2).not.mpr c;omega
 have ko:qt n p.1 u.1 < qt n p.1 v.1:=by
  have ku:qt n p.1 u0.1≠qt n p.1 v₀.1:=by
   intro h;apply k4;apply Fin.ext;unfold qt at h;split_ifs at h <;> omega
  dsimp only [u,v];split_ifs with h <;> omega
 have ks:qt n p.1 v.1 < n:=qee p.2 v.2
 have ki:p.1 % 2=u0.1 % 2:=by
  dsimp only [p];split_ifs <;> omega
 have kt:u.1 % 2=u0.1 % 2:=by dsimp only [u];split_ifs <;> omega
 have kr:v.1 % 2=u0.1 % 2:=by dsimp only [v];split_ifs <;> omega
 have k5:qt n p.1 u.1 % 2=0:=by
  rw [zt p.2 heven];omega
 have kn:qt n p.1 v.1 % 2=0:=by
  rw [zt p.2 heven];omega
 have k1:qt n u.1 v.1 % 2=0:=by
  rw [zt u.2 heven];omega
 let q:Fin n->Fin 13:=fun i =>
  if qt n p.1 i.1 < qt n p.1 u.1 then qw n p.1 r.p7 r.p2 i.1
  else if qt n p.1 i.1 < qt n p.1 v.1 then qw n u.1 r.p1 r.p4 i.1
  else qw n v.1 r.p8 r.p6 i.1
 let t:Fin n->Fin 13:=fun i=>if i=u\/i=v then r.p5 else r.p0;let c₁:Fin 13:=if u0.1 % 2=0 then r.p10 else r.p0;let c2:Fin 13:=if u0.1 % 2=0 then r.p0 else r.p10
 have o:∀ i,t (matchF i)=t i:=by
  intro i;dsimp only [t]
  by_cases k2:i=u
  . subst k2;rw [a];simp
  .
   by_cases k3:i=v
   . subst k3;rw [e];simp
   .
    have h1:matchF i≠u:=fun h=>k3 (by have:=_cA matchF h;rw [ky i,a] at this;exact this)
    have h2:matchF i≠v:=fun h=>k2 (by have:=_cA matchF h;rw [ky i,e] at this;exact this)
    simp [k2,k3,h1,h2]
 have k0:∀ i:Fin n,
   ({q (qx w i),q i,if i=p then r.p10 else t i}:Finset (Fin 13))∈S:=by
  intro i
  by_cases kk:i=p
  .
   subst kk;have kj:=qd9 w p.2 p rfl
   have f:q (qx w p)=r.p6:=by
    dsimp only [q];rw [if_neg (by omega),if_neg (by omega)]
    have hcv:qt n v.1 (qx w p).1 % 2=1:=by
     have h1:=qb8 w v.2 p l.symm
     have h2:qt n v.1 p.1 % 2=0:=by rw [zt v.2 heven];omega
     omega
    unfold qw;rw [if_neg (by omega)]
   have k:q p=r.p7:=by
    dsimp only [q];rw [qdk,if_pos kb];exact q9 r.p7 r.p2
   rw [if_pos rfl,f,k];exact r.h7
  .
   have ke:i.1≠p.1:=fun h=>kk (Fin.ext h);have kj:=qb8 w p.2 i ke;rw [if_neg kk]
   by_cases k2:i=u
   .
    subst k2
    have f:q (qx w u)=r.p2:=by
     dsimp only [q];rw [if_pos (by omega)]
     exact ji w p.2 u c k5 r.p7 r.p2
    have k:q u=r.p1:=by
     dsimp only [q];rw [if_neg (by omega),if_pos ko];exact q9 r.p1 r.p4
    have k8:t u=r.p5:=by simp [t]
    rw [f,k,k8];exact qbz r.h3
   .
    by_cases k3:i=v
    .
     subst k3
     have f:q (qx w v)=r.p4:=by
      dsimp only [q];rw [if_neg (by omega),if_pos (by omega)]
      exact ji w u.2 v
       (fun h=>k4 (by dsimp only [u,v] at h;split_ifs at h <;> exact Fin.ext (by omega))) k1 r.p1 r.p4
     have k:q v=r.p8:=by
      dsimp only [q];rw [if_neg (by omega),if_neg (by omega)];exact q9 r.p8 r.p6
     have k8:t v=r.p5:=by simp [t]
     rw [f,k,k8];exact r.h5
    .
     have k8:t i=r.p0:=by simp [t,k2,k3]
     have kg:i.1≠u.1:=fun h=>k2 (Fin.ext h);have k7:i.1≠v.1:=fun h=>k3 (Fin.ext h)
     have kl:qt n p.1 i.1≠qt n p.1 u.1:=by
      intro h;apply kg;unfold qt at h;split_ifs at h <;> omega
     have km:qt n p.1 i.1≠qt n p.1 v.1:=by
      intro h;apply k7;unfold qt at h;split_ifs at h <;> omega
     rw [k8]
     by_cases h1:qt n p.1 i.1 < qt n p.1 u.1
     .
      have hp:q (qx w i)=qw n p.1 r.p7 r.p2 (qx w i).1:=by
       dsimp only [q];rw [if_pos (by omega)]
      have hc:q i=qw n p.1 r.p7 r.p2 i.1:=by dsimp only [q];rw [if_pos h1]
      rw [hp,hc];exact q5 w p.2 i ke (xk r.h2)
     .
      by_cases h2:qt n p.1 i.1 < qt n p.1 v.1
      .
       have hp:q (qx w i)=qw n u.1 r.p1 r.p4 (qx w i).1:=by
        dsimp only [q];rw [if_neg (by omega),if_pos (by omega)]
       have hc:q i=qw n u.1 r.p1 r.p4 i.1:=by
        dsimp only [q];rw [if_neg h1,if_pos h2]
       rw [hp,hc];exact q5 w u.2 i kg r.h1
      .
       have hp:q (qx w i)=qw n v.1 r.p8 r.p6 (qx w i).1:=by
        dsimp only [q];rw [if_neg (by omega),if_neg (by omega)]
       have hc:q i=qw n v.1 r.p8 r.p6 i.1:=by
        dsimp only [q];rw [if_neg h1,if_neg h2]
       rw [hp,hc];exact q5 w v.2 i k7 r.h6
 have kc:t z0=r.p0:=by
  have ka:z0≠u:=by
   dsimp only [u];split_ifs <;> intro h
   . exact kx (_cA Fin.val h.symm)
   . exact b (_cA Fin.val h.symm)
  have k9:z0≠v:=by
   dsimp only [v];split_ifs <;> intro h
   . exact b (_cA Fin.val h.symm)
   . exact kx (_cA Fin.val h.symm)
  simp [t,ka,k9]
 have kd:t j0=r.p0:=by
  have k6:j0≠u:=by
   dsimp only [u];split_ifs <;> intro h
   . exact kw h.symm
   . exact y h.symm
  have kf:j0≠v:=by
   dsimp only [v];split_ifs <;> intro h
   . exact y h.symm
   . exact kw h.symm
  simp [t,k6,kf]
 refine ⟨q,t,c₁,c2,{r.p0,r.p5,r.p10},(qeg _ _ _).trans (by omega),o,
  by dsimp only [c₁,c2];split_ifs;exact qbz r.h8;exact r.h8,
  by dsimp only [c₁];split_ifs <;> simp,
  by dsimp only [c2];split_ifs <;> simp,?_,?_,?_⟩
 .
  have h:=k0 z0
  by_cases hp:u0.1 % 2=0
  .
   have x:p=z0:=if_pos hp;have g:c₁=r.p10:=if_pos hp;rw [x,if_pos rfl] at h;rw [g];exact h
  .
   have x:p=j0:=if_neg hp;have g:c₁=r.p0:=if_neg hp;have kh:z0≠j0:=fun h'=>m (_cA Fin.val h'.symm);rw [x,if_neg kh,kc] at h;rw [g];exact h
 .
  have h:=k0 j0
  by_cases hp:u0.1 % 2=0
  .
   have x:p=z0:=if_pos hp;have j:c2=r.p0:=if_pos hp;have kh:j0≠z0:=fun h'=>m (_cA Fin.val h');rw [x,if_neg kh,kd] at h;rw [j];exact h
  .
   have x:p=j0:=if_neg hp;have j:c2=r.p10:=if_neg hp;rw [x,if_pos rfl] at h;rw [j];exact h
 .
  intro i hi0 hij0
  have kq:i≠p:=by
   dsimp only [p];split_ifs
   . exact fun h=>hi0 (_cA Fin.val h)
   . exact hij0
  have h:=k0 i;rw [if_neg kq] at h
  refine ⟨by dsimp only [t];split_ifs <;> simp,h⟩
private lemma qer (S:Finset (Finset (Fin 13))) (k6:zc S) (c_target:Fin 13)
  {n:ℕ} (hn4:4 ≤ n) (heven:n % 2=0)
  (matchF:Fin n->Fin n) (k5:∀ i,matchF (matchF i)=i) (k8:∀ i,matchF i≠i)
  (k4:(matchF ⟨0,by omega⟩).1 % 2=1)
  (k7:∀ i:Fin n,i.1 % 2≠(matchF i).1 % 2)
  (u0:Fin n) (k3:0 < u0.1) (k2:u0.1 < (matchF ⟨0,by omega⟩).1)
  (k1:(matchF ⟨0,by omega⟩).1 < (matchF u0).1) :
  xe S c_target (by omega:0 < n) matchF:=by
 classical
 let q:=k6.l14c1 c_target
 have t:0 < n:=by omega
 let z0:Fin n:=⟨0,t⟩;let j0:Fin n:=matchF z0;have j:z0.1=0:=rfl;have hj0_odd':j0.1 % 2=1:=k4
 have y:j0.1≠0:=fun h=>k8 z0 (Fin.ext (by omega))
 let v₀:=matchF u0;have hu0_lt':u0.1 < j0.1:=k2;have hv0_gt':j0.1 < v₀.1:=k1;have m:u0.1 % 2≠v₀.1 % 2:=k7 u0;let r:Fin n->Fin 13:=fun i=>if i=u0\/i=v₀ then q.p10 else q.p0
 have u:∀ i,r (matchF i)=r i:=by
  intro i;dsimp only [r]
  by_cases x:i=u0
  . subst x;simp [v₀]
  .
   by_cases w:i=v₀
   . subst w;simp [v₀,k5 u0]
   .
    have h1:matchF i≠u0:=fun h=>w (by have:=_cA matchF h;rw [k5 i] at this;exact this)
    have h2:matchF i≠v₀:=fun h=>x (by have:=_cA matchF h;rw [k5 i,k5 u0] at this;exact this)
    simp [x,w,h1,h2]
 by_cases k0:u0.1 % 2=1
 .
  have l:v₀.1 % 2=0:=by omega
  let p:Fin n->Fin 13:=fun i =>
   if i.1 < u0.1 then qw n 0 q.p6 q.p8 i.1
   else if i.1 < j0.1 then qw n u0.1 q.p7 q.p2 i.1
   else if i.1 < v₀.1 then qw n j0.1 q.p12 q.p3 i.1
   else qw n v₀.1 q.p4 q.p1 i.1
  refine ⟨p,r,q.p12,q.p11,{q.p0,q.p10,q.p12,q.p11},
   (qef _ _ _ _).trans (by omega),u,q.h10,by simp,by simp,?_,?_,?_⟩
  .
   have f:(qx t z0).1=n - 1:=by simp [qx,z0]
   have hp:p (qx t z0)=q.p1:=by
    dsimp only [p];rw [f,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    unfold qw qt;simp only [show v₀.1 ≤ n - 1 by omega,↓reduceIte];rw [if_neg (by omega)]
   have hc:p z0=q.p6:=by
    dsimp only [p];rw [j,if_pos k3];exact q9 q.p6 q.p8
   rw [hp,hc];exact qcl q.h8
  .
   have g:(qx t j0).1=j0.1 - 1:=by unfold qx;simp [y]
   have hp:p (qx t j0)=q.p2:=by
    dsimp only [p];rw [g,if_neg (by omega),if_pos (by omega)]
    unfold qw qt;simp only [show u0.1 ≤ j0.1 - 1 by omega,↓reduceIte];rw [if_neg (by omega)]
   have hc:p j0=q.p12:=by
    dsimp only [p];rw [if_neg (by omega),if_neg (by omega),if_pos hv0_gt'];exact q9 q.p12 q.p3
   rw [hp,hc];exact qea q.h9
  .
   intro i hi0 hij0
   refine ⟨by dsimp only [r];split_ifs <;> simp,?_⟩
   have b:i.1≠j0.1:=fun h=>hij0 (Fin.ext h)
   have e:(qx t i).1=i.1 - 1:=by unfold qx;simp [hi0]
   by_cases x:i=u0
   .
    subst i
    have hp:p (qx t u0)=q.p6:=by
     dsimp only [p];rw [e,if_pos (by omega)]
     unfold qw qt;simp only [Nat.zero_le,↓reduceIte,Nat.sub_zero];rw [if_pos (by omega)]
    have hc:p u0=q.p7:=by
     dsimp only [p];rw [if_neg (by omega),if_pos hu0_lt'];exact q9 q.p7 q.p2
    have v:r u0=q.p10:=by dsimp only [r];rw [if_pos (Or.inl rfl)]
    rw [hp,hc,v];exact qea q.h6
   .
    by_cases w:i=v₀
    .
     subst w
     have hp:p (qx t v₀)=q.p12:=by
      dsimp only [p];rw [e,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      unfold qw qt;simp only [show j0.1 ≤ v₀.1 - 1 by omega,↓reduceIte];rw [if_pos (by omega)]
     have hc:p v₀=q.p4:=by
      dsimp only [p];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)];exact q9 q.p4 q.p1
     have v:r v₀=q.p10:=by dsimp only [r];rw [if_pos (Or.inr rfl)]
     rw [hp,hc,v];exact qcl q.h7
    .
     have v:r i=q.p0:=by simp [r,x,w]
     have c:i.1≠u0.1:=fun h=>x (Fin.ext h);have a:i.1≠v₀.1:=fun h=>w (Fin.ext h);rw [v]
     by_cases h1:i.1 < u0.1
     .
      have hp:p (qx t i)=qw n 0 q.p6 q.p8 (qx t i).1:=by dsimp only [p];rw [if_pos (by omega)]
      have hc:p i=qw n 0 q.p6 q.p8 i.1:=by dsimp only [p];rw [if_pos h1]
      rw [hp,hc];exact q5 t t i hi0 q.h1
     .
      by_cases h2:i.1 < j0.1
      .
       have hp:p (qx t i)=qw n u0.1 q.p7 q.p2 (qx t i).1:=by
        dsimp only [p];rw [if_neg (by omega),if_pos (by omega)]
       have hc:p i=qw n u0.1 q.p7 q.p2 i.1:=by dsimp only [p];rw [if_neg h1,if_pos h2]
       rw [hp,hc];exact q5 t u0.2 i c (xk q.h3)
      .
       by_cases h3:i.1 < v₀.1
       .
        have hp:p (qx t i)=qw n j0.1 q.p12 q.p3 (qx t i).1:=by
         dsimp only [p];rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
        have hc:p i=qw n j0.1 q.p12 q.p3 i.1:=by dsimp only [p];rw [if_neg h1,if_neg h2,if_pos h3]
        rw [hp,hc];exact q5 t j0.2 i b q.h4
       .
        have hp:p (qx t i)=qw n v₀.1 q.p4 q.p1 (qx t i).1:=by
         dsimp only [p];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
        have hc:p i=qw n v₀.1 q.p4 q.p1 i.1:=by dsimp only [p];rw [if_neg h1,if_neg h2,if_neg h3]
        rw [hp,hc];exact q5 t v₀.2 i a (xk q.h2)
 .
  have k:u0.1 % 2=0:=by omega
  have o:v₀.1 % 2=1:=by omega
  let p:Fin n->Fin 13:=fun i =>
   if i.1 < u0.1 then qw n 0 q.p1 q.p4 i.1
   else if i.1 < j0.1 then qw n u0.1 q.p12 q.p3 i.1
   else if i.1 < v₀.1 then qw n j0.1 q.p2 q.p7 i.1
   else qw n v₀.1 q.p6 q.p8 i.1
  refine ⟨p,r,q.p12,q.p11,{q.p0,q.p10,q.p12,q.p11},
   (qef _ _ _ _).trans (by omega),u,q.h10,by simp,by simp,?_,?_,?_⟩
  .
   have f:(qx t z0).1=n - 1:=by simp [qx,z0]
   have hp:p (qx t z0)=q.p6:=by
    dsimp only [p];rw [f,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    unfold qw qt;simp only [show v₀.1 ≤ n - 1 by omega,↓reduceIte];rw [if_pos (by omega)]
   have hc:p z0=q.p1:=by
    dsimp only [p];rw [j,if_pos k3];exact q9 q.p1 q.p4
   rw [hp,hc];exact qea q.h8
  .
   have g:(qx t j0).1=j0.1 - 1:=by unfold qx;simp [y]
   have hp:p (qx t j0)=q.p12:=by
    dsimp only [p];rw [g,if_neg (by omega),if_pos (by omega)]
    unfold qw qt;simp only [show u0.1 ≤ j0.1 - 1 by omega,↓reduceIte];rw [if_pos (by omega)]
   have hc:p j0=q.p2:=by
    dsimp only [p];rw [if_neg (by omega),if_neg (by omega),if_pos hv0_gt'];exact q9 q.p2 q.p7
   rw [hp,hc];exact qcl q.h9
  .
   intro i hi0 hij0
   refine ⟨by dsimp only [r];split_ifs <;> simp,?_⟩
   have b:i.1≠j0.1:=fun h=>hij0 (Fin.ext h)
   have e:(qx t i).1=i.1 - 1:=by unfold qx;simp [hi0]
   by_cases x:i=u0
   .
    subst i
    have hp:p (qx t u0)=q.p4:=by
     dsimp only [p];rw [e,if_pos (by omega)]
     unfold qw qt;simp only [Nat.zero_le,↓reduceIte,Nat.sub_zero];rw [if_neg (by omega)]
    have hc:p u0=q.p12:=by
     dsimp only [p];rw [if_neg (by omega),if_pos hu0_lt'];exact q9 q.p12 q.p3
    have v:r u0=q.p10:=by dsimp only [r];rw [if_pos (Or.inl rfl)]
    rw [hp,hc,v];exact qea q.h7
   .
    by_cases w:i=v₀
    .
     subst w
     have hp:p (qx t v₀)=q.p7:=by
      dsimp only [p];rw [e,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      unfold qw qt;simp only [show j0.1 ≤ v₀.1 - 1 by omega,↓reduceIte];rw [if_neg (by omega)]
     have hc:p v₀=q.p6:=by
      dsimp only [p];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)];exact q9 q.p6 q.p8
     have v:r v₀=q.p10:=by dsimp only [r];rw [if_pos (Or.inr rfl)]
     rw [hp,hc,v];exact qcl q.h6
    .
     have v:r i=q.p0:=by simp [r,x,w]
     have c:i.1≠u0.1:=fun h=>x (Fin.ext h);have a:i.1≠v₀.1:=fun h=>w (Fin.ext h);rw [v]
     by_cases h1:i.1 < u0.1
     .
      have hp:p (qx t i)=qw n 0 q.p1 q.p4 (qx t i).1:=by dsimp only [p];rw [if_pos (by omega)]
      have hc:p i=qw n 0 q.p1 q.p4 i.1:=by dsimp only [p];rw [if_pos h1]
      rw [hp,hc];exact q5 t t i hi0 q.h2
     .
      by_cases h2:i.1 < j0.1
      .
       have hp:p (qx t i)=qw n u0.1 q.p12 q.p3 (qx t i).1:=by
        dsimp only [p];rw [if_neg (by omega),if_pos (by omega)]
       have hc:p i=qw n u0.1 q.p12 q.p3 i.1:=by dsimp only [p];rw [if_neg h1,if_pos h2]
       rw [hp,hc];exact q5 t u0.2 i c q.h4
      .
       by_cases h3:i.1 < v₀.1
       .
        have hp:p (qx t i)=qw n j0.1 q.p2 q.p7 (qx t i).1:=by
         dsimp only [p];rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
        have hc:p i=qw n j0.1 q.p2 q.p7 i.1:=by dsimp only [p];rw [if_neg h1,if_neg h2,if_pos h3]
        rw [hp,hc];exact q5 t j0.2 i b q.h3
       .
        have hp:p (qx t i)=qw n v₀.1 q.p6 q.p8 (qx t i).1:=by
         dsimp only [p];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
        have hc:p i=qw n v₀.1 q.p6 q.p8 i.1:=by dsimp only [p];rw [if_neg h1,if_neg h2,if_neg h3]
        rw [hp,hc];exact q5 t v₀.2 i a q.h1
private lemma qe7 (S:Finset (Finset (Fin 13))) (c_target:Fin 13)
  {n:ℕ} (k7:0 < n) (heven:n % 2=0)
  (eL eR a v1 v2 d:Fin n)
  (cfg:qc6 S (decide (qt n eL.1 a.1 % 2=1)) c_target)
  (ke:0 < qt n eL.1 a.1)
  (kb:qt n eL.1 a.1 < qt n eL.1 v1.1)
  (kc:qt n eL.1 v1.1 + 1=qt n eL.1 v2.1)
  (kd:qt n eL.1 v2.1 < qt n eL.1 d.1)
  (ka:qt n eL.1 d.1 < qt n eL.1 eR.1)
  (kh:qt n eL.1 eR.1 < n)
  (kf:qt n eL.1 eR.1 % 2=1)
  (k8:qt n a.1 v1.1 % 2=0)
  (k9:qt n v2.1 d.1 % 2=0)
  (kg:qt n eL.1 a.1 % 2=qt n d.1 eR.1 % 2) :
  let kOdd:Bool:=decide (qt n eL.1 a.1 % 2=1)
  let cycCol:Fin n->Fin 13:=fun i =>
   if qt n eL.1 i.1 < qt n eL.1 a.1 then
    if kOdd then qw n eL.1 cfg.p12 cfg.p3 i.1 else qw n eL.1 cfg.p3 cfg.p12 i.1
   else if qt n eL.1 i.1 < qt n eL.1 v1.1 then qw n a.1 cfg.p4 cfg.p1 i.1
   else if i=v1 then cfg.p6
   else if qt n eL.1 i.1 < qt n eL.1 d.1 then qw n v2.1 cfg.p7 cfg.p2 i.1
   else if qt n eL.1 i.1 < qt n eL.1 eR.1 then qw n d.1 cfg.p11 cfg.p5 i.1
   else qw n eR.1 cfg.p1 cfg.p4 i.1
  let chordCol:Fin n->Fin 13:=fun i =>
   if i=v1\/i=d then cfg.p12 else if i=a\/i=v2 then cfg.p10 else cfg.p0
  ∀ i:Fin n,
   ({cycCol (qx k7 i),cycCol i,if i=eL then cfg.cL else if i=eR then cfg.cR else chordCol i}:Finset (Fin 13))∈S:=by
 intro kOdd cycCol chordCol i
 have p:∀ x y:Fin n,qt n eL.1 x.1=qt n eL.1 y.1->x=y:=by
  intro x y h;apply Fin.ext;unfold qt at h;split_ifs at h <;> omega
 have w:a≠v1:=fun h=>by rw [h] at kb;omega
 have g:a≠d:=fun h=>by rw [h] at kb;omega
 have t:v1≠v2:=fun h=>by rw [h] at kc;omega
 have e:v1≠d:=fun h=>by rw [h] at kc;omega
 have v:v2≠d:=fun h=>by rw [h] at kd;omega
 by_cases k2:i=eL
 .
  subst i;have u:=qd9 k7 eL.2 eL rfl
  have hp:cycCol (qx k7 eL)=cfg.p1:=by
   dsimp only [cycCol]
   rw [if_neg (by omega),if_neg (by omega),if_neg (fun h=>by rw [h] at u;omega),
     if_neg (by omega),if_neg (by omega)]
   have k:eL.1≠eR.1:=fun h=>by
    have hc0:qt n eL.1 eR.1=0:=(qcd eL.2).mpr h.symm;omega
   have j:qt n eR.1 eL.1 % 2=1:=by
    rw [zt eR.2 heven];have:=zt eL.2 (x:=eR.1) heven;omega
   exact qav k7 eR.2 eL k j cfg.p1 cfg.p4
  have hc:cycCol eL=if kOdd then cfg.p12 else cfg.p3:=by
   dsimp only [cycCol];rw [qdk,if_pos ke]
   cases kOdd <;> simp [q9]
  rw [if_pos rfl,hp,hc];exact cfg.hL
 .
  have r:i.1≠eL.1:=fun h=>k2 (Fin.ext h);have u:=qb8 k7 eL.2 i r;rw [if_neg k2]
  by_cases m:i=eR
  .
   subst i
   have hp:cycCol (qx k7 eR)=if kOdd then cfg.p11 else cfg.p5:=by
    dsimp only [cycCol]
    rw [if_neg (by omega),if_neg (by omega),if_neg (fun h=>by rw [h] at u;omega),
      if_neg (by omega),if_pos (by omega)]
    have k:eR.1≠d.1:=fun h=>by
     have:=p eR d (by rw [h]);rw [this] at ka;omega
    by_cases hk:qt n eL.1 a.1 % 2=1
    .
     have hk':kOdd=true:=decide_eq_true hk
     rw [if_pos hk'];exact qav k7 d.2 eR k (by omega) cfg.p11 cfg.p5
    .
     have hk':kOdd=false:=decide_eq_false hk
     rw [if_neg (by simp [hk'])];exact ji k7 d.2 eR k (by omega) cfg.p11 cfg.p5
   have hc:cycCol eR=cfg.p1:=by
    dsimp only [cycCol]
    rw [if_neg (by omega),if_neg (by omega),if_neg (fun h=>by rw [h] at ka;omega),
      if_neg (by omega),if_neg (by omega)]
    exact q9 cfg.p1 cfg.p4
   rw [if_pos rfl,hp,hc];exact qbz cfg.hR
  .
   rw [if_neg m]
   by_cases k3:i=a
   .
    subst i
    have hp:cycCol (qx k7 a)=cfg.p12:=by
     dsimp only [cycCol];rw [if_pos (by omega)]
     by_cases hk:qt n eL.1 a.1 % 2=1
     .
      rw [if_pos (by dsimp only [kOdd];exact decide_eq_true hk)]
      exact qav k7 eL.2 a r hk cfg.p12 cfg.p3
     .
      have hk':kOdd=false:=decide_eq_false hk
      rw [if_neg (by simp [hk'])]
      exact ji k7 eL.2 a r (by omega) cfg.p3 cfg.p12
    have hc:cycCol a=cfg.p4:=by
     dsimp only [cycCol];rw [if_neg (by omega),if_pos kb];exact q9 cfg.p4 cfg.p1
    have b:chordCol a=cfg.p10:=by
     dsimp only [chordCol];rw [if_neg (by rintro (h | h);exact w h;exact g h),if_pos (Or.inl rfl)]
    rw [hp,hc,b];exact qcl cfg.h7
   .
    by_cases c:i=v1
    .
     subst i
     have hp:cycCol (qx k7 v1)=cfg.p1:=by
      dsimp only [cycCol];rw [if_neg (by omega),if_pos (by omega)]
      exact ji k7 a.2 v1 (fun h=>w (Fin.ext h.symm)) k8 cfg.p4 cfg.p1
     have hc:cycCol v1=cfg.p6:=by
      dsimp only [cycCol];rw [if_neg (by omega),if_neg (by omega),if_pos rfl]
     have b:chordCol v1=cfg.p12:=by dsimp only [chordCol];rw [if_pos (Or.inl rfl)]
     rw [hp,hc,b];exact qcl cfg.h8
    .
     by_cases f:i=v2
     .
      subst i
      have l:qx k7 v2=v1:=p _ _ (by omega)
      have hp:cycCol (qx k7 v2)=cfg.p6:=by
       rw [l];dsimp only [cycCol];rw [if_neg (by omega),if_neg (by omega),if_pos rfl]
      have hc:cycCol v2=cfg.p7:=by
       dsimp only [cycCol]
       rw [if_neg (by omega),if_neg (by omega),if_neg t.symm,if_pos kd]
       exact q9 cfg.p7 cfg.p2
      have b:chordCol v2=cfg.p10:=by
       dsimp only [chordCol];rw [if_neg (by rintro (h | h);exact t h.symm;exact v h),if_pos (Or.inr rfl)]
      rw [hp,hc,b];exact qea cfg.h6
     .
      by_cases k1:i=d
      .
       subst i
       have hp:cycCol (qx k7 d)=cfg.p2:=by
        dsimp only [cycCol]
        rw [if_neg (by omega),if_neg (by omega),if_neg (fun h=>by rw [h] at u;omega),if_pos (by omega)]
        exact ji k7 v2.2 d (fun h=>v (Fin.ext h.symm)) k9 cfg.p7 cfg.p2
       have hc:cycCol d=cfg.p11:=by
        dsimp only [cycCol]
        rw [if_neg (by omega),if_neg (by omega),if_neg e.symm,if_neg (by omega),if_pos ka]
        exact q9 cfg.p11 cfg.p5
       have b:chordCol d=cfg.p12:=by dsimp only [chordCol];rw [if_pos (Or.inr rfl)]
       rw [hp,hc,b];exact qbz cfg.h9
      .
       have b:chordCol i=cfg.p0:=by dsimp only [chordCol];rw [if_neg (by tauto),if_neg (by tauto)]
       have k6:qt n eL.1 i.1≠qt n eL.1 a.1:=fun h=>k3 (p i a h);have k0:qt n eL.1 i.1≠qt n eL.1 v1.1:=fun h=>c (p i v1 h);have k4:qt n eL.1 i.1≠qt n eL.1 v2.1:=fun h=>f (p i v2 h);have k5:qt n eL.1 i.1≠qt n eL.1 d.1:=fun h=>k1 (p i d h)
       have o:qt n eL.1 i.1≠qt n eL.1 eR.1:=fun h=>m (p i eR h)
       have q:qx k7 i≠v1:=fun h=>f (p i v2 (by rw [h] at u;omega))
       rw [b]
       by_cases h1:qt n eL.1 i.1 < qt n eL.1 a.1
       .
        dsimp only [cycCol];rw [if_pos (by omega),if_pos h1]
        cases kOdd
        . exact q5 k7 eL.2 i r (xk cfg.h4)
        . exact q5 k7 eL.2 i r cfg.h4
       .
        by_cases h2:qt n eL.1 i.1 < qt n eL.1 v1.1
        .
         dsimp only [cycCol];rw [if_neg (by omega),if_pos (by omega),if_neg h1,if_pos h2]
         exact q5 k7 a.2 i (fun h=>k3 (Fin.ext h)) (xk cfg.h2)
        .
         by_cases h3:qt n eL.1 i.1 < qt n eL.1 d.1
         .
          dsimp only [cycCol]
          rw [if_neg (by omega),if_neg (by omega),if_neg q,if_pos (by omega),
            if_neg h1,if_neg h2,if_neg c,if_pos h3]
          exact q5 k7 v2.2 i (fun h=>f (Fin.ext h)) (xk cfg.h3)
         .
          by_cases h4:qt n eL.1 i.1 < qt n eL.1 eR.1
          .
           dsimp only [cycCol]
           rw [if_neg (by omega),if_neg (by omega),if_neg q,if_neg (by omega),if_pos (by omega),
             if_neg h1,if_neg h2,if_neg c,if_neg h3,if_pos h4]
           exact q5 k7 d.2 i (fun h=>k1 (Fin.ext h)) cfg.h5
          .
           dsimp only [cycCol]
           rw [if_neg (by omega),if_neg (by omega),if_neg q,if_neg (by omega),if_neg (by omega),
             if_neg h1,if_neg h2,if_neg c,if_neg h3,if_neg h4]
           exact q5 k7 eR.2 i (fun h=>m (Fin.ext h)) cfg.h2
private lemma qeq (S:Finset (Finset (Fin 13))) (kx:zc S) (c_target:Fin 13)
  {n:ℕ} (hn4:4 ≤ n) (heven:n % 2=0)
  (matchF:Fin n->Fin n) (kr:∀ i,matchF (matchF i)=i) (kv:∀ i,matchF i≠i)
  (kt:∀ i:Fin n,i.1≠0->i≠matchF ⟨0,by omega⟩ ->
   (matchF i).1≠(z9 (by omega) i).1/\i.1≠(z9 (by omega) (matchF i)).1)
  (ku:(matchF ⟨0,by omega⟩).1 % 2=1)
  (kw:∀ i:Fin n,i.1 % 2≠(matchF i).1 % 2)
  (ks:∀ u:Fin n,0 < u.1->u.1 < (matchF ⟨0,by omega⟩).1->(matchF u).1 ≤ (matchF ⟨0,by omega⟩).1) :
  xe S c_target (by omega:0 < n) matchF:=by
 classical
 have kg:0 < n:=by omega
 let z0:Fin n:=⟨0,kg⟩;let j0:Fin n:=matchF z0;have k7:z0.1=0:=rfl;have hj0_odd':j0.1 % 2=1:=ku
 have r:j0.1≠0:=fun h=>kv z0 (Fin.ext (by omega))
 have hcross':∀ u:Fin n,0 < u.1->u.1 < j0.1->(matchF u).1 ≤ j0.1:=ks
 have t:∀ i:Fin n,
   (0 < i.1/\i.1 < j0.1->0 < (matchF i).1/\(matchF i).1 < j0.1) /\
   (j0.1 < i.1->j0.1 < (matchF i).1):=by
  intro i;constructor
  .
   rintro ⟨h1,h2⟩;have ko:=hcross' i h1 h2
   have kl:(matchF i).1≠0:=fun h=>by
    have:=_cA matchF (Fin.ext (by omega):matchF i=z0);rw [kr i] at this
    have:=_cA Fin.val this;omega
   have km:(matchF i).1≠j0.1:=fun h=>by
    have:=_cA matchF (Fin.ext h:matchF i=j0);rw [kr i,kr z0] at this
    have:=_cA Fin.val this;omega
   omega
  .
   intro hgt
   by_contra ko
   have kl:(matchF i).1≠0:=fun h=>by
    have:=_cA matchF (Fin.ext (by omega):matchF i=z0);rw [kr i] at this
    have:=_cA Fin.val this;omega
   have km:(matchF i).1≠j0.1:=fun h=>by
    have:=_cA matchF (Fin.ext h:matchF i=j0);rw [kr i,kr z0] at this
    have:=_cA Fin.val this;omega
   have kj:=hcross' (matchF i) (by omega) (by omega)
   rw [kr i] at kj;omega
 have k0:∃ (eL eR a v1 v2 d:Fin n),
   ((eL=z0/\eR=j0)\/(eL=j0/\eR=z0)) /\
   0 < qt n eL.1 a.1 /\
   qt n eL.1 a.1 < qt n eL.1 v1.1 /\
   qt n eL.1 v1.1 + 1=qt n eL.1 v2.1 /\
   qt n eL.1 v2.1 < qt n eL.1 d.1 /\
   qt n eL.1 d.1 < qt n eL.1 eR.1 /\
   matchF v1=d/\matchF v2=a:=by
  by_cases kn:2 ≤ j0.1
  .
   have k8:∀ i:Fin n,1 ≤ i.1->i.1 ≤ j0.1 - 1->1 ≤ (matchF i).1/\(matchF i).1 ≤ j0.1 - 1:=by
    intro i h1 h2;have:=(t i).1 ⟨by omega,by omega⟩;omega
   have ki:∀ i:Fin n,1 ≤ i.1->i.1 ≤ j0.1 - 1->(matchF i).1≠i.1 + 1/\i.1≠(matchF i).1 + 1:=by
    intro i h1 h2
    have v:=kt i (by omega) (fun h=>by
     have k3:(matchF ⟨0,by omega⟩).1=j0.1:=rfl
     have:=_cA Fin.val h;omega)
    have kk:=k8 i h1 h2;unfold z9 at v;simp only at v
    rw [if_neg (by omega),if_neg (by omega)] at v;exact v
   obtain ⟨a,v1,v2,d,h1,h2,h3,h4,h5,h6,h7⟩ :=
    jy matchF kr kv (by omega:1 < j0.1 - 1) (by omega) k8 ki
   refine ⟨z0,j0,a,v1,v2,d,Or.inl ⟨rfl,rfl⟩,?_,?_,?_,?_,?_,h6,h7⟩ <;>
    (unfold qt;rw [k7];simp only [Nat.zero_le,↓reduceIte,Nat.sub_zero];omega)
  .
   have hj1:j0.1=1:=by omega
   have k6:∀ i:Fin n,j0.1 + 1 ≤ i.1->i.1 ≤ n - 1->j0.1 + 1 ≤ (matchF i).1/\(matchF i).1 ≤ n - 1:=by
    intro i h1 h2;have:=(t i).2 (by omega);omega
   have kf:∀ i:Fin n,j0.1 + 1 ≤ i.1->i.1 ≤ n - 1->(matchF i).1≠i.1 + 1/\i.1≠(matchF i).1 + 1:=by
    intro i h1 h2
    have v:=kt i (by omega) (fun h=>by
     have k3:(matchF ⟨0,by omega⟩).1=j0.1:=rfl
     have:=_cA Fin.val h;omega)
    have kk:=k6 i h1 h2;unfold z9 at v;simp only at v;constructor
    .
     intro heq;have g:i.1 + 1≠n:=by omega
     have h1':=v.1;rw [if_neg g] at h1';exact h1' heq
    .
     intro heq;have g:(matchF i).1 + 1≠n:=by omega
     have h2':=v.2;rw [if_neg g] at h2';exact h2' heq
   obtain ⟨a,v1,v2,d,h1,h2,h3,h4,h5,h6,h7⟩ :=
    jy matchF kr kv (by omega:j0.1 + 1 < n - 1) (by omega) k6 kf
   refine ⟨j0,z0,a,v1,v2,d,Or.inr ⟨rfl,rfl⟩,?_,?_,?_,?_,?_,h6,h7⟩ <;>
    (unfold qt;(try rw [k7]);split_ifs <;> omega)
 obtain ⟨eL,eR,a,v1,v2,d,e,k2,kd,kb,kc,ka,k,l⟩:=k0;have k1:qt n eL.1 eR.1 < n:=qee eL.2 eR.2
 have m:qt n eL.1 eR.1 % 2=1:=by
  rw [zt eL.2 heven];rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
 have b:qt n a.1 v1.1 % 2=0:=by
  have hb:=kw v2;rw [l] at hb;have h1:=zt eL.2 (x:=v1.1) heven;have h2:=zt eL.2 (x:=v2.1) heven;rw [zt a.2 heven];omega
 have y:qt n v2.1 d.1 % 2=0:=by
  have hb:=kw v1;rw [k] at hb;have h1:=zt eL.2 (x:=v1.1) heven;have h2:=zt eL.2 (x:=v2.1) heven;rw [zt v2.2 heven];omega
 have o:qt n eL.1 a.1 % 2=qt n d.1 eR.1 % 2:=by
  have h1:=zt eL.2 (x:=a.1) heven;have h2:=zt eL.2 (x:=v1.1) heven;have h3:=zt eL.2 (x:=v2.1) heven;have h4:=zt eL.2 (x:=d.1) heven;have h5:=zt d.2 (x:=eR.1) heven;have h6:=zt eL.2 (x:=eR.1) heven;have h7:=zt a.2 (x:=v1.1) heven
  have h8:=zt v2.2 (x:=d.1) heven;omega
 let k9:Bool:=decide (qt n eL.1 a.1 % 2=1);let p:=kx.l14c2 k9 c_target
 let k5:Fin n->Fin 13:=fun i =>
  if qt n eL.1 i.1 < qt n eL.1 a.1 then
   if k9 then qw n eL.1 p.p12 p.p3 i.1 else qw n eL.1 p.p3 p.p12 i.1
  else if qt n eL.1 i.1 < qt n eL.1 v1.1 then qw n a.1 p.p4 p.p1 i.1
  else if i=v1 then p.p6
  else if qt n eL.1 i.1 < qt n eL.1 d.1 then qw n v2.1 p.p7 p.p2 i.1
  else if qt n eL.1 i.1 < qt n eL.1 eR.1 then qw n d.1 p.p11 p.p5 i.1
  else qw n eR.1 p.p1 p.p4 i.1
 let q:Fin n->Fin 13:=fun i =>
  if i=v1\/i=d then p.p12 else if i=a\/i=v2 then p.p10 else p.p0
 have kh:matchF d=v1:=by rw [← k,kr v1]
 have ke:matchF a=v2:=by rw [← l,kr v2]
 have f:∀ i,q (matchF i)=q i:=by
  intro i;dsimp only [q]
  by_cases h1:i=v1
  . subst h1;simp [k]
  .
   by_cases h2:i=d
   . subst h2;simp [kh]
   .
    have hm1:matchF i≠v1:=fun h=>h2 (by have:=_cA matchF h;rw [kr i,k] at this;exact this)
    have hm2:matchF i≠d:=fun h=>h1 (by have:=_cA matchF h;rw [kr i,kh] at this;exact this)
    have hL:¬ (matchF i=v1\/matchF i=d):=by tauto
    have hR:¬ (i=v1\/i=d):=by tauto
    rw [if_neg hL,if_neg hR]
    by_cases h3:i=a
    . subst h3;rw [if_pos (Or.inr ke),if_pos (Or.inl rfl)]
    .
     by_cases h4:i=v2
     . subst h4;rw [if_pos (Or.inl l),if_pos (Or.inr rfl)]
     .
      have hm3:matchF i≠a:=fun h=>h4 (by have:=_cA matchF h;rw [kr i,ke] at this;exact this)
      have hm4:matchF i≠v2:=fun h=>h3 (by have:=_cA matchF h;rw [kr i,l] at this;exact this)
      rw [if_neg (by tauto),if_neg (by tauto)]
 have j:=qe7 S c_target kg heven eL eR a v1 v2 d p k2 kd kb kc ka k1 m b y o;let c₁:Fin 13:=if eL=z0 then p.cL else p.cR;let c2:Fin 13:=if eL=z0 then p.cR else p.cL;let c:Finset (Fin 13):={p.p0,p.p10,p.p12,p.cL,p.cR}
 have w:c.card ≤ 5:=qfh _ _ _ _ _
 have k4:({c₁,c2,c_target}:Finset (Fin 13))∈S:=by
  dsimp only [c₁,c2]
  by_cases he:eL=z0
  . simp only [he,↓reduceIte];exact p.hvs
  . simp only [he,↓reduceIte];exact qbz p.hvs
 refine ⟨k5,q,c₁,c2,c,w,f,k4,
  by dsimp only [c₁,c];split_ifs <;> simp,
  by dsimp only [c2,c];split_ifs <;> simp,?_,?_,?_⟩
 .
  have h:=j z0
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  . dsimp only [c₁];rw [if_pos rfl] at h ⊢;exact h
  .
   dsimp only [c₁];rw [if_neg (fun h'=>r (_cA Fin.val h'))];rw [if_neg (fun h'=>r (_cA Fin.val h'.symm)),if_pos rfl] at h;exact h
 .
  have h:=j j0
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  . dsimp only [c2];rw [if_pos rfl];rw [if_neg (fun h'=>r (_cA Fin.val h')),if_pos rfl] at h;exact h
  . dsimp only [c2];rw [if_neg (fun h'=>r (_cA Fin.val h'))];rw [if_pos rfl] at h;exact h
 .
  intro i hi0 hij0
  have kp:i≠eL:=by
   rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . exact fun h=>hi0 (_cA Fin.val h)
   . exact hij0
  have kq:i≠eR:=by
   rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   . exact hij0
   . exact fun h=>hi0 (_cA Fin.val h)
  have h:=j i;rw [if_neg kp,if_neg kq] at h
  refine ⟨by dsimp only [q,c];split_ifs <;> simp,h⟩
theorem qbt (S:Finset (Finset (Fin 13))) (f:zc S)
  (c_target:Fin 13) {n:ℕ} (j:4 ≤ n) (heven:n % 2=0)
  (matchF:Fin n->Fin n)
  (e:∀ i,matchF (matchF i)=i) (g:∀ i,matchF i≠i)
  (h:∀ i:Fin n,i.1≠0->i≠matchF ⟨0,by omega⟩ ->
   (matchF i).1≠(z9 (by omega) i).1/\i.1≠(z9 (by omega) (matchF i)).1) :
  xe S c_target (by omega:0 < n) matchF:=by
 have c:0 < n:=by omega
 let z0:Fin n:=⟨0,c⟩;let j0:Fin n:=matchF z0
 by_cases t:j0.1 % 2=0
 . exact qet S f c_target j heven matchF g t
 .
  have q:j0.1 % 2=1:=by omega
  by_cases p:∃ u:Fin n,u.1≠0/\u≠j0/\u.1 % 2=(matchF u).1 % 2
  .
   obtain ⟨u0,w,v,x⟩:=p;exact qes S f c_target j heven matchF e g q u0 w v x
  .
   push Not at p
   have a:∀ i:Fin n,i.1 % 2≠(matchF i).1 % 2:=by
    intro i
    by_cases b:i.1=0
    . have:i=z0:=Fin.ext b;subst this;exact by change 0 % 2≠j0.1 % 2;omega
    .
     by_cases y:i=j0
     . subst y;rw [e z0];exact by change j0.1 % 2≠0 % 2;omega
     . exact p i b y
   by_cases r:∃ u:Fin n,0 < u.1/\u.1 < j0.1/\j0.1 < (matchF u).1
   .
    obtain ⟨u0,h1,h2,h3⟩:=r;exact qer S f c_target j heven matchF e g q a u0 h1 h2 h3
   .
    push Not at r;exact qeq S f c_target j heven matchF e g h q a r
omit [Fintype V] [DecidableEq E] in
def jv (G:qe V E) (χ:E->Fin 3):Prop :=
 ∀ v:V,∀ e₁∈G.qa v,∀ e₂∈G.qa v,e₁≠e₂->χ e₁≠χ e₂
omit [Fintype V] in
lemma xc {G:qe V E} (a:G.q4)
  {χ:E->Fin 3} (hχ:G.jv χ) (v:V) (c:Fin 3) :
  ∃! e:E,e∈G.qa v/\χ e=c:=by
 have r:Set.InjOn χ (G.qa v:Set E):=fun e₁ h1 e₂ h2 y=>by
  by_contra x;exact hχ v e₁ h1 e₂ h2 x y
 have q:((G.qa v).image χ).card=3:=by
  rw [Finset.card_image_of_injOn r,a v]
 have p:(G.qa v).image χ=Finset.univ :=
  Finset.eq_univ_of_card _ (by simpa using q)
 have t:c∈(G.qa v).image χ:=by rw [p];exact _mU c
 obtain ⟨e,u,w⟩:=_mG.mp t;exact ⟨e,⟨u,w⟩,fun e' ⟨he'v,he'c⟩=>r he'v u (he'c.trans w.symm)⟩
omit [Fintype V] in
noncomputable def q1 {G:qe V E} (hcubic:G.q4)
  {χ:E->Fin 3} (hχ:G.jv χ) (v:V) (c:Fin 3):E :=
 (xc hcubic hχ v c).choose
omit [Fintype V] in
lemma q6 {G:qe V E} (hcubic:G.q4)
  {χ:E->Fin 3} (hχ:G.jv χ) (v:V) (c:Fin 3) :
  q1 hcubic hχ v c∈G.qa v/\χ (q1 hcubic hχ v c)=c :=
 (xc hcubic hχ v c).choose_spec.1
omit [Fintype V] in
lemma qo {G:qe V E} (hcubic:G.q4)
  {χ:E->Fin 3} (hχ:G.jv χ) {v:V} {c:Fin 3} {e:E}
  (hev:e∈G.qa v) (hec:χ e=c):q1 hcubic hχ v c=e :=
 ((xc hcubic hχ v c).choose_spec.2 e ⟨hev,hec⟩).symm
omit [Fintype V] [Fintype E] [DecidableEq E] in
def q3 (G:qe V E) (e:E) (v:V):V :=
 if (G.ends e).1=v then (G.ends e).2 else (G.ends e).1
omit [Fintype V] [DecidableEq E] in
lemma za {G:qe V E} {e:E} {v:V} (q:e∈G.qa v) :
  e∈G.qa (G.q3 e v) /\
  G.q3 e v≠v /\
  G.q3 e (G.q3 e v)=v /\
  s((G.ends e).1,(G.ends e).2)=s(v,G.q3 e v):=by
 rw [qb] at q
 rcases q with h1 | h2
 .
  have p:(G.ends e).2≠v:=fun h=>G.loopless e (h1.trans h.symm)
  refine ⟨(qb _ _ _).mpr (Or.inr (by simp [q3,h1])),
   by simp [q3,h1,p],?_,by simp [q3,h1]⟩
  unfold q3;rw [if_pos h1,if_neg (G.loopless e),h1]
 .
  have p:(G.ends e).1≠v:=fun h=>G.loopless e (h.trans h2.symm)
  refine ⟨(qb _ _ _).mpr (Or.inl (by simp [q3,p])),
   by simp [q3,p],?_,by simp [q3,p,h2,_yS]⟩
  unfold q3;rw [if_neg p,if_pos rfl,h2]
omit [Fintype V] in
noncomputable def qs {G:qe V E} (hcubic:G.q4)
  {χ:E->Fin 3} (hχ:G.jv χ) (c:Fin 3) (v:V):V :=
 G.q3 (q1 hcubic hχ v c) v
omit [Fintype V] in
lemma ja {G:qe V E} (t:G.q4)
  {χ:E->Fin 3} (hχ:G.jv χ) (c:Fin 3) (v:V) :
  qs t hχ c v≠v /\
  q1 t hχ (qs t hχ c v) c=q1 t hχ v c /\
  qs t hχ c (qs t hχ c v)=v:=by
 have q:=q6 t hχ v c;have p:=za q.1
 have r:q1 t hχ (qs t hχ c v) c=q1 t hχ v c :=
  qo t hχ p.1 q.2
 refine ⟨p.2.1,r,?_⟩
 change G.q3 (q1 t hχ (qs t hχ c v) c) (qs t hχ c v)=v;rw [r];exact p.2.2.1
def q8 {V:Type} (f₀ f₁:V->V) (u:V):ℕ->V
 | 0=>u
 | k + 1=>(if k % 2=0 then f₀ else f₁) (q8 f₀ f₁ u k)
lemma z1 {V:Type} {f₀ f₁:V->V}
  (q:∀ v,f₀ (f₀ v)=v) (p:∀ v,f₁ (f₁ v)=v) (u:V) (k:ℕ) :
  (if k % 2=0 then f₀ else f₁) (q8 f₀ f₁ u (k + 1))=q8 f₀ f₁ u k:=by
 dsimp only [q8];split_ifs
 . exact q _
 . exact p _
lemma qax {V:Type} {f₀ f₁:V->V}
  (g:∀ v,f₀ (f₀ v)=v) (f:∀ v,f₁ (f₁ v)=v)
  (c:∀ v,f₀ v≠v) (e:∀ v,f₁ v≠v) (u:V) :
  ∀ {a b:ℕ},a < b->a % 2≠b % 2->q8 f₀ f₁ u a≠q8 f₀ f₁ u b:=by
 intro a b w q p
 suffices h:∀ d a b:ℕ,b - a=d->a < b->a % 2≠b % 2->q8 f₀ f₁ u a≠q8 f₀ f₁ u b from
  h (b - a) a b rfl w q p
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
  intro a b hd w q p
  by_cases h1:b=a + 1
  .
   subst h1;dsimp only [q8] at p;split_ifs at p
   . exact c _ p.symm
   . exact e _ p.symm
  .
   have y:a + 1 < b - 1:=by omega
   have hpar':(a + 1) % 2≠(b - 1) % 2:=by omega
   have t:a % 2=(b - 1) % 2:=by omega
   have heq':q8 f₀ f₁ u (a + 1)=q8 f₀ f₁ u (b - 1):=by
    have r:=z1 g f u (b - 1)
    have x:b - 1 + 1=b:=by omega
    rw [x] at r;dsimp only [q8]
    rw [← r,← p,if_congr (by omega:a % 2=0↔(b - 1) % 2=0) rfl rfl]
   exact ih ((b - 1) - (a + 1)) (by omega) (a + 1) (b - 1) rfl y hpar' heq'
lemma qbe {V:Type} {f₀ f₁:V->V}
  (t:∀ v,f₀ (f₀ v)=v) (r:∀ v,f₁ (f₁ v)=v) (u:V) {L:ℕ} (hL:L % 2=1) :
  ∀ k ≤ L,q8 f₀ f₁ (q8 f₀ f₁ u L) k=q8 f₀ f₁ u (L - k):=by
 intro k hk
 induction k with
 | zero=>simp [q8]
 | succ k ih =>
  have p:=z1 t r u (L - (k + 1))
  have q:L - (k + 1) + 1=L - k:=by omega
  rw [q] at p;dsimp only [q8]
  rw [ih (by omega),← p,if_congr (by omega:k % 2=0↔(L - (k + 1)) % 2=0) rfl rfl]
lemma qaq {V:Type} [Fintype V] {f₀ f₁:V->V}
  (l:∀ v,f₀ (f₀ v)=v) (j:∀ v,f₁ (f₁ v)=v) (u:V) :
  ∃ m:ℕ,0 < m/\q8 f₀ f₁ u (2 * m)=u:=by
 let g:V->V:=fun v=>f₁ (f₀ v)
 have c:Function.Injective g:=fun x y h=>by
  have:=_cA f₁ h;rw [j,j] at this
  have:=_cA f₀ this;rw [l,l] at this;exact this
 have r:∀ k:ℕ,g^[k] u=q8 f₀ f₁ u (2 * k):=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih =>
   rw [Function.iterate_succ_apply',ih]
   have h1:2 * (k + 1)=(2 * k + 1) + 1:=by omega
   rw [h1];dsimp only [q8,g]
   rw [if_neg (by omega),if_pos (by omega)]
 have p:¬ Function.Injective (fun k:ℕ=>g^[k] u):=fun f=>by
  have i:=Fintype.card_le_of_injective (fun k:Fin (Fintype.card V + 1)=>g^[k.1] u)
   (fun a b h=>Fin.ext (f h))
  simp at i
 unfold Function.Injective at p;push Not at p;obtain ⟨a,b,q,t⟩:=p
 wlog hlt:a < b generalizing a b
 . exact this b a q.symm t.symm (by omega)
 have e:g^[b - a] u=u:=by
  have w:g^[a] (g^[b - a] u)=g^[a] u:=by
   rw [← Function.iterate_add_apply,Nat.add_sub_of_le (le_of_lt hlt)];exact q.symm
  exact c.iterate a w
 exact ⟨b - a,by omega,(r (b - a)).symm.trans e⟩
lemma qeu {G:qe V E} (kq:G.q4) {e0:E}
  (kr:G.z4 e0) {χ:E->Fin 3} (hχ:G.jv χ) (ks:χ e0=0) :
  let v₀:=(G.ends e0).1
  ∃ (n:ℕ) (hn4:4 ≤ n) (heven:n % 2=0) (w:Fin n->V),
   Function.Injective w /\
   w ⟨0,by omega⟩=v₀ /\
   (∀ i:Fin n,
    qs kq hχ (if i.1 % 2=0 then 1 else 2) (w i)=w (z9 (by omega) i)) /\
   (∀ v:V,(∃ i:Fin n,w i=v) ->
    (∃ j:Fin n,w j=qs kq hχ 1 v) /\
    (∃ j:Fin n,w j=qs kq hχ 2 v)):=by
 classical
 let v₀:=(G.ends e0).1;let f1:=qs kq hχ 1;let f2:=qs kq hχ 2;have t:∀ v,f1 (f1 v)=v:=fun v=>(ja kq hχ 1 v).2.2;have r:∀ v,f2 (f2 v)=v:=fun v=>(ja kq hχ 2 v).2.2;have kh:∀ v,f1 v≠v:=fun v=>(ja kq hχ 1 v).1
 have ko:∀ v,f2 v≠v:=fun v=>(ja kq hχ 2 v).1;have k4:=qaq t r v₀;set m:=Nat.find k4;obtain ⟨kf,k3⟩:=Nat.find_spec k4
 have k2:∀ m':ℕ,0 < m'->q8 f1 f2 v₀ (2 * m')=v₀->m ≤ m' :=
  fun m' h1 h2=>Nat.find_min' k4 ⟨h1,h2⟩
 let n:=2 * m
 have p:0 < n:=by omega
 let w:Fin n->V:=fun i=>q8 f1 f2 v₀ i.1
 have q:∀ i:Fin n,
   qs kq hχ (if i.1 % 2=0 then 1 else 2) (w i)=w (z9 p i):=by
  intro i;dsimp only [w,z9];split_ifs with h1 h2 h2
  . exfalso;omega
  .
   have:q8 f1 f2 v₀ (i.1 + 1)=f1 (q8 f1 f2 v₀ i.1):=by dsimp only [q8];rw [if_pos h1]
   exact this.symm
  .
   have kl:i.1 + 1=2 * m:=h2
   have:q8 f1 f2 v₀ (2 * m)=f2 (q8 f1 f2 v₀ i.1):=by
    rw [← kl];dsimp only [q8];rw [if_neg h1]
   change f2 (q8 f1 f2 v₀ i.1)=q8 f1 f2 v₀ 0;rw [← this];exact k3
  .
   have:q8 f1 f2 v₀ (i.1 + 1)=f2 (q8 f1 f2 v₀ i.1):=by dsimp only [q8];rw [if_neg h1]
   exact this.symm
 have f:∀ k x y:ℕ,q8 f1 f2 v₀ (x + k)=q8 f1 f2 v₀ (y + k) ->
   x % 2=y % 2->q8 f1 f2 v₀ x=q8 f1 f2 v₀ y:=by
  intro k;induction k with
  | zero=>intro x y h _;simpa using h
  | succ k ih =>
   intro x y h hp;apply ih x y _ hp;have k0:=z1 t r v₀ (x + k);have o:=z1 t r v₀ (y + k)
   rw [show x + (k + 1)=(x + k) + 1 by omega,show y + (k + 1)=(y + k) + 1 by omega] at h
   rw [← k0,← o,h,if_congr (by omega:(x + k) % 2=0↔(y + k) % 2=0) rfl rfl]
 have ke:Function.Injective w:=by
  intro a b u
  wlog hle:a.1 ≤ b.1 generalizing a b
  . exact (this u.symm (by omega)).symm
  by_cases kn:a.1=b.1
  . exact Fin.ext kn
  .
   exfalso
   have kj:a.1 < b.1:=by omega
   have hab':q8 f1 f2 v₀ a.1=q8 f1 f2 v₀ b.1:=u
   by_cases kb:a.1 % 2=b.1 % 2
   .
    by_cases hae:a.1 % 2=0
    .
     have h0:=f a.1 0 (b.1 - a.1) (by simpa [Nat.zero_add,Nat.sub_add_cancel hle] using hab') (by omega)
     have kp:=k2 ((b.1 - a.1) / 2) (by omega) (by rw [show 2 * ((b.1 - a.1) / 2)=b.1 - a.1 by omega];exact h0.symm)
     omega
    .
     have k0:=z1 t r v₀ (a.1 - 1);have o:=z1 t r v₀ (b.1 - 1)
     have kk:a.1 - 1 + 1=a.1:=by omega
     have ki:b.1 - 1 + 1=b.1:=by omega
     rw [kk,if_pos (by omega)] at k0
     rw [ki,if_pos (by omega)] at o
     have k1:q8 f1 f2 v₀ (a.1 - 1)=q8 f1 f2 v₀ (b.1 - 1):=by
      rw [← k0,← o,hab']
     have h0:=f (a.1 - 1) 0 (b.1 - a.1)
      (by simpa [Nat.zero_add,show b.1 - a.1 + (a.1 - 1)=b.1 - 1 by omega] using k1) (by omega)
     have kp:=k2 ((b.1 - a.1) / 2) (by omega) (by rw [show 2 * ((b.1 - a.1) / 2)=b.1 - a.1 by omega];exact h0.symm)
     omega
   . exact qax t r kh ko v₀ kj kb hab'
 have hm2:2 ≤ m:=by
  by_contra hm1
  have ka:m=1:=by omega
  set e1:=q1 kq hχ v₀ 1;set e2:=q1 kq hχ v₀ 2;have e:=q6 kq hχ v₀ 1;have g:=q6 kq hχ v₀ 2
  have k6:e1≠e0:=fun h=>by have:=_cA χ h;rw [e.2,ks] at this;exact absurd this (by decide)
  have k5:e2≠e0:=fun h=>by have:=_cA χ h;rw [g.2,ks] at this;exact absurd this (by decide)
  have k7:e1≠e2:=fun h=>by have:=_cA χ h;rw [e.2,g.2] at this;exact absurd this (by decide)
  have kg:f2 v₀=f1 v₀:=by
   have km:f2 (f1 v₀)=v₀:=by
    have h':q8 f1 f2 v₀ (2 * 1)=v₀:=ka▸k3;simp [q8] at h';exact h'
   have:=_cA f2 km;rw [r] at this;exact this.symm
  have kd:s((G.ends e1).1,(G.ends e1).2)=s((G.ends e2).1,(G.ends e2).2):=by
   rw [(za e.1).2.2.2,(za g.1).2.2.2];exact _cA (fun x=>s(v₀,x)) kg.symm
  exact k7 (kr e1 e2 k6 k5 kd)
 have c:∀ v:V,(∃ i:Fin n,w i=v) ->
   (∃ j:Fin n,w j=f1 v)/\(∃ j:Fin n,w j=f2 v):=by
  rintro v ⟨i,rfl⟩
  by_cases kc:i.1 % 2=0
  .
   have h1:=q i;rw [if_pos kc] at h1;have hp:=q (qx p i)
   have k9:(qx p i).1 % 2=1:=by unfold qx;simp only;split_ifs <;> omega
   rw [if_neg (by omega)] at hp
   have k8:z9 p (qx p i)=i:=by
    apply Fin.ext;unfold z9 qx;simp only;split_ifs <;> omega
   rw [k8] at hp
   have h2:f2 (w i)=w (qx p i):=by rw [← hp,r]
   exact ⟨⟨z9 p i,h1.symm⟩,⟨qx p i,h2.symm⟩⟩
  .
   have h2:=q i;rw [if_neg kc] at h2;have hp:=q (qx p i)
   have l:(qx p i).1 % 2=0:=by unfold qx;simp only;split_ifs <;> omega
   rw [if_pos l] at hp
   have k8:z9 p (qx p i)=i:=by
    apply Fin.ext;unfold z9 qx;simp only;split_ifs <;> omega
   rw [k8] at hp
   have h1:f1 (w i)=w (qx p i):=by rw [← hp,t]
   exact ⟨⟨qx p i,h1.symm⟩,⟨z9 p i,h2.symm⟩⟩
 exact ⟨n,by omega,by omega,w,ke,rfl,q,c⟩
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
def qa8 (G:qe V E) (χ:E->Fin 3):SimpleGraph V where
 Adj u v:=u≠v/\∃ e:E,χ e≠0/\(((G.ends e).1=u/\(G.ends e).2=v)\/((G.ends e).1=v/\(G.ends e).2=u))
 symm:=⟨fun _ _ ⟨hne,e,hc,h12⟩=>⟨hne.symm,e,hc,h12.symm⟩⟩
 loopless:=⟨fun _ ⟨hne,_⟩=>hne rfl⟩
omit [Fintype V] in
lemma qdx {G:qe V E} (k4:G.q4)
  {χ:E->Fin 3} (hχ:G.jv χ) {v₀:V} {n:ℕ} (k6:0 < n) (w:Fin n->V)
  (k7:w ⟨0,k6⟩=v₀)
  (hstep:∀ i:Fin n,qs k4 hχ (if i.1 % 2=0 then 1 else 2) (w i)=w (z9 k6 i))
  (k5:∀ v:V,(∃ i:Fin n,w i=v) ->
   (∃ j:Fin n,w j=qs k4 hχ 1 v)/\(∃ j:Fin n,w j=qs k4 hχ 2 v)) :
  ∀ v:V,(G.qa8 χ).Reachable v₀ v↔∃ i:Fin n,w i=v:=by
 intro v;constructor
 .
  rintro ⟨p⟩
  have k0:∀ {x y:V},(G.qa8 χ).Walk x y->(∃ i:Fin n,w i=x)->(∃ j:Fin n,w j=y):=by
   intro x y p'
   induction p' with
   | nil=>exact id
   | @cons a b c hab _ ih =>
    intro ha;apply ih;obtain ⟨_,e,f,u⟩:=hab;have o:e∈G.qa a:=(qb _ _ _).mpr (u.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.2))
    have r:b=G.q3 e a:=by
     unfold q3
     rcases u with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rw [if_pos h1,h2]
     . rw [if_neg (fun h=>G.loopless e (h.trans h2.symm)),h1]
    have t:χ e=1\/χ e=2:=by
     revert f;generalize χ e=c;fin_cases c <;> decide
    rcases t with hc1 | hc2
    .
     have l:=qo k4 hχ o hc1
     have:qs k4 hχ 1 a=b:=by unfold qs;rw [l,r]
     rw [← this];exact (k5 a ha).1
    .
     have l:=qo k4 hχ o hc2
     have:qs k4 hχ 2 a=b:=by unfold qs;rw [l,r]
     rw [← this];exact (k5 a ha).2
  exact k0 p ⟨⟨0,k6⟩,k7⟩
 .
  rintro ⟨i,rfl⟩
  have q:∀ k:ℕ,(hk:k < n)->(G.qa8 χ).Reachable v₀ (w ⟨k,hk⟩):=by
   intro k
   induction k with
   | zero=>intro _;rw [k7]
   | succ k ih =>
    intro hk
    refine (ih (by omega)).trans ?_
    have hs:=hstep ⟨k,by omega⟩
    have k3:z9 k6 ⟨k,by omega⟩=⟨k + 1,hk⟩:=by
     apply Fin.ext;unfold z9;simp only;rw [if_neg (by omega)]
    rw [k3] at hs;let c:Fin 3:=if k % 2=0 then 1 else 2
    let e:=q1 k4 hχ (w ⟨k,by omega⟩) c
    have k1:=q6 k4 hχ (w ⟨k,by omega⟩) c
    have m:=za k1.1
    have k2:w ⟨k,by omega⟩≠w ⟨k + 1,hk⟩:=by rw [← hs];exact m.2.1.symm
    have g:χ e≠0:=by rw [k1.2];dsimp only [c];split_ifs <;> decide
    have u:((G.ends e).1=w ⟨k,by omega⟩/\(G.ends e).2=w ⟨k + 1,hk⟩) \/
      ((G.ends e).1=w ⟨k + 1,hk⟩/\(G.ends e).2=w ⟨k,by omega⟩):=by
     have:=m.2.2.2;rw [show G.q3 e (w ⟨k,by omega⟩)=w ⟨k + 1,hk⟩ from hs] at this
     exact _yI.mp this
    exact SimpleGraph.Adj.reachable ⟨k2,e,g,u⟩
  exact q i.1 i.2
omit [Fintype V] in
private lemma qca {G:qe V E}
  (wb:G.q4) {e0:E} (wk:G.z4 e0)
  {χ:E->Fin 3} (hχ:G.jv χ) (wm:χ e0=0)
  {n:ℕ} (hn4:4 ≤ n)
  (hχ_max:∀ χ':E->Fin 3,G.jv χ'->χ' e0=0 ->
   ∀ s:Finset V,(∀ v∈s,(G.qa8 χ').Reachable (G.ends e0).1 v)->s.card ≤ n)
  (w:Fin n->V) (we:Function.Injective w)
  (wl:w ⟨0,by omega⟩=(G.ends e0).1)
  (wh:∀ i:Fin n,
   qs wb hχ (if i.1 % 2=0 then 1 else 2) (w i)=w (z9 (by omega) i))
  (wf:∀ v:V,(∃ i:Fin n,w i=v) ->
   (∃ j:Fin n,w j=qs wb hχ 1 v) /\
   (∃ j:Fin n,w j=qs wb hχ 2 v))
  (L:Fin n->ℕ) (matchF:Fin n->Fin n) (wj:∀ i,matchF (matchF i)=i)
  (wi:∀ i,w (matchF i)=q8 (qs wb hχ 0) (qs wb hχ 2) (w i) (L i))
  (wd:∀ i v,
   v∈(Finset.range (L i + 1)).image (q8 (qs wb hχ 0) (qs wb hχ 2) (w i)) ->
   v∈Finset.univ.image w->v=w i\/v=w (matchF i))
  (wc:∀ i v,
   v∈(Finset.range (L i + 1)).image (q8 (qs wb hχ 0) (qs wb hχ 2) (w i)) ->
   qs wb hχ 0 v∈(Finset.range (L i + 1)).image (q8 (qs wb hχ 0) (qs wb hχ 2) (w i)))
  (wg:∀ i v,
   v∈(Finset.range (L i + 1)).image (q8 (qs wb hχ 0) (qs wb hχ 2) (w i)) ->
   v∉Finset.univ.image w ->
   qs wb hχ 2 v∈(Finset.range (L i + 1)).image (q8 (qs wb hχ 0) (qs wb hχ 2) (w i))) :
  ∀ i:Fin n,i.1≠0->i≠matchF ⟨0,by omega⟩ ->
   (matchF i).1≠(z9 (by omega) i).1/\i.1≠(z9 (by omega) (matchF i)).1:=by
 classical
 have f:0 < n:=by omega
 let v₀:=(G.ends e0).1;let v₁:=(G.ends e0).2;let C:Finset V:=Finset.univ.image w
 have r:∀ v:V,v∈C↔∃ i:Fin n,w i=v:=fun v=>by simp [C]
 let fR:=qs wb hχ 0;let fB:=qs wb hχ 2;have w6:∀ v,fR (fR v)=v:=fun v=>(ja wb hχ 0 v).2.2;have w8:∀ v,fR v≠v:=fun v=>(ja wb hχ 0 v).1;let ku:Fin n->Finset V:=fun i=>(Finset.range (L i + 1)).image (q8 fR fB (w i))
 have v3:v₀∈C:=by
  dsimp only [v₀];rw [← wl];exact _mIm2 w (_mU (⟨0,f⟩:Fin n))
 have v4:∀ i:Fin n,i.1≠0->i≠matchF ⟨0,f⟩ ->
   (matchF i).1≠(z9 f i).1/\i.1≠(z9 f (matchF i)).1:=by
  have vm:∀ i:Fin n,i.1≠0->i≠matchF ⟨0,f⟩->matchF i≠z9 f i:=by
   intro i v8 v0 vp;let j:=z9 f i;have kn:j.1=if i.1 + 1=n then 0 else i.1 + 1:=rfl;have v5:w j=w (matchF i):=_cA w vp.symm;let K:=ku i;set gc:=q1 wb hχ (w i) (if i.1 % 2=0 then 1 else 2);have g:=q6 wb hχ (w i) (if i.1 % 2=0 then 1 else 2)
   have k7:G.q3 gc (w i)=w j:=wh i
   have l:s((G.ends gc).1,(G.ends gc).2)=s(w i,w j):=by
    have kj:=za g.1;exact kj.2.2.2.trans (_cA (fun x=>s(w i,x)) k7)
   have k6:gc≠e0:=fun h=>by
    have hc:=_cA χ h;rw [g.2,wm] at hc;split_ifs at hc <;> exact absurd hc (by decide)
   have kc:v₀∉K:=fun hm=>by
    rcases wd i v₀ hm v3 with h | h
    . exact v8 (_cA Fin.val (we (wl.trans h)).symm)
    .
     have v9:(⟨0,f⟩:Fin n)=matchF i:=we (wl.trans h);have h2:=_cA matchF v9;rw [wj i] at h2;exact v0 h2.symm
   set r1:=q1 wb hχ (w i) 0;have q:=q6 wb hχ (w i) 0;let a₁:=fR (w i)
   have ve:a₁∈K:=wc i (w i) (_mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩)
   have km:a₁∉C:=fun vy=>by
    rcases wd i a₁ ve vy with h | h
    . exact w8 (w i) h
    .
     have kz:r1≠e0:=fun v9=>by
      have vu:e0∈G.qa (w i):=v9▸q.1;have vz:v₀=w i\/v₁=w i:=(qb _ _ _).mp vu
      rcases vz with h0 | h1
      . exact v8 (_cA Fin.val (we (h0.symm.trans wl.symm)))
      .
       have vg:fR v₀=v₁:=by
        have:=qo wb hχ ((qb _ _ _).mpr (Or.inl rfl)) wm
        unfold fR qs;rw [this];simp [q3,v₀,v₁]
       have:v₀∈K:=by
        have vi:w i∈K:=_mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩
        have vq:=wc i (w i) vi;change fR (w i)∈K at vq;rw [← h1,← vg,w6] at vq;exact vq
       exact kc this
     have ks:r1≠gc:=fun v9=>by
      have hc:=_cA χ v9;rw [q.2,g.2] at hc;split_ifs at hc <;> exact absurd hc (by decide)
     have kd:s((G.ends r1).1,(G.ends r1).2)=s((G.ends gc).1,(G.ends gc).2):=by
      have h1:=(za q.1).2.2.2;have h2:G.q3 r1 (w i)=w j:=h.trans v5.symm;rw [h1,h2,l]
     exact ks (wk r1 gc kz k6 kd)
   have y:∀ (χ':E->Fin 3),
     (∀ k:Fin n,k≠i->χ' (q1 wb hχ (w k) (if k.1 % 2=0 then 1 else 2))≠0) ->
     ∀ k:Fin n,(G.qa8 χ').Reachable v₀ (w k):=by
    intro χ' k8 k
    have kx:∀ t:Fin n,t≠i->(G.qa8 χ').Adj (w t) (w (z9 f t)):=by
     intro t w9;let et:=q1 wb hχ (w t) (if t.1 % 2=0 then 1 else 2);have w1:=q6 wb hχ (w t) (if t.1 % 2=0 then 1 else 2);have kj:=za w1.1;have hs:=wh t
     refine ⟨by rw [← hs];exact kj.2.1.symm,et,k8 t w9,?_⟩
     have kd:=kj.2.2.2;rw [show G.q3 et (w t)=w (z9 f t) from hs] at kd;exact _yI.mp kd
    have m:∀ x:ℕ,x < 2 * n->x % n=if x < n then x else x - n:=fun x hx=>by
     split_ifs with h
     . exact Nat.mod_eq_of_lt h
     . rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have ki:∀ d:ℕ,d < n ->
      (G.qa8 χ').Reachable (w j) (w ⟨(j.1 + d) % n,Nat.mod_lt _ f⟩):=by
     intro d;induction d with
     | zero=>intro _;simp [Nat.mod_eq_of_lt j.2]
     | succ d ih =>
      intro hd
      refine (ih (by omega)).trans ?_
      let vj:Fin n:=⟨(j.1 + d) % n,Nat.mod_lt _ f⟩;have v1:vj.1=(j.1 + d) % n:=rfl
      have va:vj≠i:=by
       intro h;have hv:=_cA Fin.val h;rw [v1] at hv
       have hm:=m (j.1 + d) (by have:=j.2;omega)
       rw [hm] at hv;have hi2:=i.2;split_ifs at hv kn <;> omega
      have w7:z9 f vj=⟨(j.1 + (d + 1)) % n,Nat.mod_lt _ f⟩:=by
       apply Fin.ext;unfold z9;dsimp only;rw [v1]
       have hm1:=m (j.1 + d) (by have:=j.2;omega)
       have wa:=m (j.1 + (d + 1)) (by have:=j.2;omega)
       rw [hm1,wa];split_ifs <;> omega
      rw [← w7];exact SimpleGraph.Adj.reachable (kx vj va)
    have kk:∀ t:Fin n,(G.qa8 χ').Reachable (w j) (w t):=by
     intro t;have hd:=qee j.2 t.2
     have vw:(j.1 + qt n j.1 t.1) % n=t.1:=by
      have hj2:=j.2;have ht2:=t.2
      have hm:=m (j.1 + qt n j.1 t.1) (by omega)
      rw [hm];unfold qt at *;split_ifs <;> omega
     have:=ki (qt n j.1 t.1) hd
     simpa [vw] using this
    have vx:=(kk ⟨0,f⟩).symm;rw [wl] at vx;exact vx.trans (kk k)
   have p:∀ e:E,(χ e=0\/(χ e=2/\(G.ends e).1∉C)) ->
     ((G.ends e).1∈K↔(G.ends e).2∈K):=by
    intro e hc;have kg:e∈G.qa (G.ends e).1:=(qb _ _ _).mpr (Or.inl rfl);have kh:e∈G.qa (G.ends e).2:=(qb _ _ _).mpr (Or.inr rfl)
    rcases hc with hR | ⟨hB,k0⟩
    .
     have vc:=qo wb hχ kg hR;have vt:=qo wb hχ kh hR
     have kq:fR (G.ends e).1=(G.ends e).2:=by unfold fR qs;rw [vc];simp [q3]
     have kr:fR (G.ends e).2=(G.ends e).1:=by
      unfold fR qs;rw [vt];simp [q3,G.loopless e]
     exact ⟨fun h=>kq▸wc i _ h,fun h=>kr▸wc i _ h⟩
    .
     have vc:=qo wb hχ kg hB;have vt:=qo wb hχ kh hB
     have kq:fB (G.ends e).1=(G.ends e).2:=by unfold fB qs;rw [vc];simp [q3]
     have kr:fB (G.ends e).2=(G.ends e).1:=by
      unfold fB qs;rw [vt];simp [q3,G.loopless e]
     have w3:(G.ends e).2∉C:=fun w5=>k0 (by
      rw [← kr];exact (r _).mpr ((wf _ ((r _).mp w5)).2))
     exact ⟨fun h=>kq▸wg i _ h k0,fun h=>kr▸wg i _ h w3⟩
   by_cases w4:i.1 % 2=1
   .
    have vf:χ gc=2:=by rw [g.2,if_neg (by omega)]
    let kb:E->Prop:=fun e=>e=gc\/((χ e=0\/(χ e=2/\(G.ends e).1∉C))/\(G.ends e).1∈K);let χ':E->Fin 3:=fun e=>if kb e then (if χ e=0 then 2 else 0) else χ e
    have hχ'_e0:χ' e0=0:=by
     have vo:¬ kb e0:=by
      rintro (h | ⟨_,hK⟩)
      . exact k6 h.symm
      . exact kc hK
     simp [χ',vo,wm]
    have hχ'_proper:G.jv χ':=by
     intro v e₁ h1 e₂ h2 kw
     by_cases k3:v∈K
     .
      have k1:∀ e∈G.qa v,kb e↔χ e=0\/χ e=2:=by
       intro e k4;constructor
       .
        rintro (rfl | ⟨h02,_⟩)
        . exact Or.inr vf
        . exact h02.elim Or.inl (fun h=>Or.inr h.1)
       .
        intro h02
        rcases h02 with hR | hB
        .
         right;refine ⟨Or.inl hR,?_⟩
         rcases (qb _ _ _).mp k4 with h | h
         . exact h.symm▸k3
         . exact (p e (Or.inl hR)).mpr (h.symm▸k3)
        .
         by_cases k5:v∈C
         .
          left
          have ky:v=w i\/v=w j:=by
           rcases wd i v k3 k5 with h | h
           . exact Or.inl h
           . exact Or.inr (h.trans v5.symm)
          have k9:gc∈G.qa v:=by
           rcases ky with rfl | rfl
           . exact g.1
           . have:=(za g.1).1;rw [k7] at this;exact this
          exact (qo wb hχ k4 hB).symm.trans (qo wb hχ k9 vf)
         .
          right
          have k0:(G.ends e).1∉C:=by
           rcases (qb _ _ _).mp k4 with h | h
           . exact h.symm▸k5
           .
            intro v7;apply k5;have vc:=qo wb hχ ((qb _ _ _).mpr (Or.inl rfl)) hB
            have kq:fB (G.ends e).1=v:=by unfold fB qs;rw [vc];simp [q3,h]
            rw [← kq];exact (r _).mpr ((wf _ ((r _).mp v7)).2)
          refine ⟨Or.inr ⟨hB,k0⟩,?_⟩
          rcases (qb _ _ _).mp k4 with h | h
          . exact h.symm▸k3
          . exact (p e (Or.inr ⟨hB,k0⟩)).mpr (h.symm▸k3)
      have kl:=hχ v e₁ h1 e₂ h2 kw;dsimp only [χ'];rw [if_congr (k1 e₁ h1) rfl rfl,if_congr (k1 e₂ h2) rfl rfl];revert kl;generalize χ e₁=a;generalize χ e₂=b;fin_cases a <;> fin_cases b <;> decide
     .
      have k2:∀ e∈G.qa v,¬ kb e:=by
       intro e k4 hq
       rcases hq with rfl | ⟨hc,h1K⟩
       .
        have kv:=_yI.mp l
        have ky:v=w i\/v=w j:=by
         rcases (qb _ _ _).mp k4 with h | h <;> rcases kv with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
          [exact Or.inl (h.symm.trans ha);exact Or.inr (h.symm.trans ha);
          exact Or.inr (h.symm.trans hb);exact Or.inl (h.symm.trans hb)]
        rcases ky with rfl | rfl
        . exact k3 (_mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩)
        . exact k3 (by rw [v5,wi i];exact _mG.mpr ⟨L i,_mRg.mpr (by omega),rfl⟩)
       .
        rcases (qb _ _ _).mp k4 with h | h
        . exact k3 (h▸h1K)
        . exact k3 (h▸(p e hc).mp h1K)
      dsimp only [χ'];rw [if_neg (k2 e₁ h1),if_neg (k2 e₂ h2)];exact hχ v e₁ h1 e₂ h2 kw
    have k8:∀ k:Fin n,k≠i->χ' (q1 wb hχ (w k) (if k.1 % 2=0 then 1 else 2))≠0:=by
     intro k vr;set ek:=q1 wb hχ (w k) (if k.1 % 2=0 then 1 else 2);have o:=q6 wb hχ (w k) (if k.1 % 2=0 then 1 else 2)
     have k2:¬ kb ek:=by
      rintro (h | ⟨hR | ⟨_,k0⟩,_⟩)
      .
       have kd:s(w k,w (z9 f k))=s(w i,w j):=by
        have vb:s((G.ends ek).1,(G.ends ek).2)=s(w k,w (z9 f k)) :=
         (za o.1).2.2.2.trans (_cA (fun x=>s(w k,x)) (wh k))
        rw [← vb,h,l]
       rcases _yI.mp kd with ⟨h1,_⟩ | ⟨h1,h2⟩
       . exact vr (we h1)
       .
        have kt:k=j:=we h1;have kp:z9 f j=i:=we (kt▸h2);have hv:=_cA Fin.val kp;unfold z9 at hv;simp only at hv;split_ifs at hv kn <;> omega
      . rw [hR] at o;split_ifs at o <;> exact absurd o.2 (by decide)
      .
       apply k0;have v2:w k∈C:=_mIm2 w (_mU k)
       rcases (qb _ _ _).mp o.1 with h | h
       . exact h▸v2
       .
        have w0:(G.ends ek).1=qs wb hχ (if k.1 % 2=0 then 1 else 2) (w k):=by
         unfold qs;rw [show q1 wb hχ (w k) _=ek from rfl];unfold q3;rw [if_neg (fun h'=>G.loopless ek (h'.trans h.symm))]
        rw [w0,wh k];exact _mIm2 w (_mU _)
     dsimp only [χ'];rw [if_neg k2,o.2];split_ifs <;> decide
    have kf:kb r1:=by
     right;refine ⟨Or.inl q.2,?_⟩
     rcases (qb _ _ _).mp q.1 with h | h
     . exact h.symm▸(_mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩)
     . exact (p r1 (Or.inl q.2)).mpr (h.symm▸(_mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩))
    have hr1_B':χ' r1=2:=by dsimp only [χ'];rw [if_pos kf,if_pos q.2]
    have ka:(G.qa8 χ').Reachable v₀ a₁:=by
     refine (y χ' k8 i).trans (SimpleGraph.Adj.reachable ?_)
     have kj:=za q.1
     exact ⟨kj.2.1.symm,r1,by rw [hr1_B'];decide,_yI.mp kj.2.2.2⟩
    have ke:=hχ_max χ' hχ'_proper hχ'_e0 (insert a₁ C) (fun v hv=>by
     rcases _mI.mp hv with rfl | k5
     . exact ka
     . obtain ⟨k,rfl⟩:=(r v).mp k5;exact y χ' k8 k)
    rw [_cI km,_cIi _ we,_cF] at ke;omega
   .
    have vn:i.1 % 2=0:=by omega
    have v6:χ gc=1:=by rw [g.2,if_pos vn]
    have u:∀ e:E,χ e≠0->((G.ends e).1∈C↔(G.ends e).2∈C):=by
     intro e hc
     have kv:χ e=1\/χ e=2:=by revert hc;generalize χ e=c;fin_cases c <;> decide
     have kg:e∈G.qa (G.ends e).1:=(qb _ _ _).mpr (Or.inl rfl);have kh:e∈G.qa (G.ends e).2:=(qb _ _ _).mpr (Or.inr rfl)
     rcases kv with h1 | h2
     .
      have kq:qs wb hχ 1 (G.ends e).1=(G.ends e).2:=by
       unfold qs;rw [qo wb hχ kg h1];simp [q3]
      have kr:qs wb hχ 1 (G.ends e).2=(G.ends e).1:=by
       unfold qs;rw [qo wb hχ kh h1];simp [q3,G.loopless e]
      exact ⟨fun h=>kq▸(r _).mpr ((wf _ ((r _).mp h)).1),
         fun h=>kr▸(r _).mpr ((wf _ ((r _).mp h)).1)⟩
     .
      have kq:qs wb hχ 2 (G.ends e).1=(G.ends e).2:=by
       unfold qs;rw [qo wb hχ kg h2];simp [q3]
      have kr:qs wb hχ 2 (G.ends e).2=(G.ends e).1:=by
       unfold qs;rw [qo wb hχ kh h2];simp [q3,G.loopless e]
      exact ⟨fun h=>kq▸(r _).mpr ((wf _ ((r _).mp h)).2),
         fun h=>kr▸(r _).mpr ((wf _ ((r _).mp h)).2)⟩
    let χ₁:E->Fin 3:=fun e =>
     if χ e≠0/\(G.ends e).1∉C then (if χ e=1 then 2 else 1) else χ e
    have hχ₁_proper:G.jv χ₁:=by
     intro v e₁ h1 e₂ h2 kw
     have vl:∀ e∈G.qa v,(χ e≠0/\(G.ends e).1∉C)↔(χ e≠0/\v∉C):=by
      intro e k4;constructor
      .
       rintro ⟨hc,vv⟩;refine ⟨hc,?_⟩
       rcases (qb _ _ _).mp k4 with h | h
       . exact h.symm▸vv
       . exact fun k5=>vv ((u e hc).mpr (h.symm▸k5))
      .
       rintro ⟨hc,w2⟩;refine ⟨hc,?_⟩
       rcases (qb _ _ _).mp k4 with h | h
       . exact h.symm▸w2
       . exact fun v7=>w2 (h▸(u e hc).mp v7)
     have kl:=hχ v e₁ h1 e₂ h2 kw;dsimp only [χ₁];rw [if_congr (vl e₁ h1) rfl rfl,if_congr (vl e₂ h2) rfl rfl]
     by_cases k5:v∈C
     . simp [k5,kl]
     .
      simp only [k5,not_false_eq_true,and_true];revert kl;generalize χ e₁=a;generalize χ e₂=b;fin_cases a <;> fin_cases b <;> decide
    have hχ₁_e0:χ₁ e0=0:=by simp [χ₁,wm]
    let kb:E->Prop:=fun e=>e=gc\/((χ e=0\/(χ e=2/\(G.ends e).1∉C))/\(G.ends e).1∈K);let χ₂:E->Fin 3:=fun e=>if kb e then (if χ₁ e=0 then 1 else 0) else χ₁ e
    have hχ₂_e0:χ₂ e0=0:=by
     have vo:¬ kb e0:=by
      rintro (h | ⟨_,hK⟩);exact k6 h.symm;exact kc hK
     simp [χ₂,vo,hχ₁_e0]
    have hχ₂_proper:G.jv χ₂:=by
     intro v e₁ h1 e₂ h2 kw
     by_cases k3:v∈K
     .
      have k1:∀ e∈G.qa v,kb e↔χ₁ e=0\/χ₁ e=1:=by
       intro e k4;constructor
       .
        rintro (rfl | ⟨hR | ⟨hB,k0⟩,_⟩)
        .
         right;dsimp only [χ₁]
         have ko:(G.ends gc).1∈C:=by
          have kv:=_yI.mp l
          rcases kv with ⟨ha,_⟩ | ⟨ha,_⟩
          . exact ha▸_mIm2 w (_mU i)
          . exact ha▸_mIm2 w (_mU j)
         simp [ko,v6]
        . left;simp [χ₁,hR]
        . right;dsimp only [χ₁];rw [if_pos ⟨by rw [hB];decide,k0⟩,if_neg (by rw [hB];decide)]
       .
        intro h01
        rcases h01 with hR1 | hG1
        .
         have hR:χ e=0:=by
          dsimp only [χ₁] at hR1;split_ifs at hR1
          . exact absurd hR1 (by decide)
          . exact absurd hR1 (by decide)
          . exact hR1
         right;refine ⟨Or.inl hR,?_⟩
         rcases (qb _ _ _).mp k4 with h | h
         . exact h.symm▸k3
         . exact (p e (Or.inl hR)).mpr (h.symm▸k3)
        .
         by_cases k5:v∈C
         .
          have hG:χ e=1:=by
           dsimp only [χ₁] at hG1;split_ifs at hG1 with hcond
           . exact absurd hG1 (by decide)
           .
            exfalso;exact hcond.2 (by
             rcases (qb _ _ _).mp k4 with h | h
             . exact h▸k5
             . exact (u e hcond.1).mpr (h▸k5))
           . exact hG1
          left
          have ky:v=w i\/v=w j:=by
           rcases wd i v k3 k5 with h | h
           . exact Or.inl h
           . exact Or.inr (h.trans v5.symm)
          have k9:gc∈G.qa v:=by
           rcases ky with rfl | rfl
           . exact g.1
           . have:=(za g.1).1;rw [k7] at this;exact this
          exact (qo wb hχ k4 hG).symm.trans (qo wb hχ k9 v6)
         .
          have hB:χ e=2/\(G.ends e).1∉C:=by
           dsimp only [χ₁] at hG1
           by_cases h0:χ e=0
           . rw [if_neg (by simp [h0]),h0] at hG1;exact absurd hG1 (by decide)
           .
            have k0:(G.ends e).1∉C:=by
             rcases (qb _ _ _).mp k4 with h | h
             . exact h.symm▸k5
             . exact fun v7=>k5 (h▸(u e h0).mp v7)
            rw [if_pos ⟨h0,k0⟩] at hG1;split_ifs at hG1 with h1
            . exact absurd hG1 (by decide)
            . exact ⟨by revert h0 h1;generalize χ e=c;fin_cases c <;> decide,k0⟩
          right;refine ⟨Or.inr hB,?_⟩
          rcases (qb _ _ _).mp k4 with h | h
          . exact h.symm▸k3
          . exact (p e (Or.inr hB)).mpr (h.symm▸k3)
      have kl:=hχ₁_proper v e₁ h1 e₂ h2 kw;dsimp only [χ₂];rw [if_congr (k1 e₁ h1) rfl rfl,if_congr (k1 e₂ h2) rfl rfl];revert kl;generalize χ₁ e₁=a;generalize χ₁ e₂=b;fin_cases a <;> fin_cases b <;> decide
     .
      have k2:∀ e∈G.qa v,¬ kb e:=by
       intro e k4 hq
       rcases hq with rfl | ⟨hc,h1K⟩
       .
        have kv:=_yI.mp l
        have ky:v=w i\/v=w j:=by
         rcases (qb _ _ _).mp k4 with h | h <;> rcases kv with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
          [exact Or.inl (h.symm.trans ha);exact Or.inr (h.symm.trans ha);
          exact Or.inr (h.symm.trans hb);exact Or.inl (h.symm.trans hb)]
        rcases ky with rfl | rfl
        . exact k3 (_mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩)
        . exact k3 (by rw [v5,wi i];exact _mG.mpr ⟨L i,_mRg.mpr (by omega),rfl⟩)
       .
        rcases (qb _ _ _).mp k4 with h | h
        . exact k3 (h▸h1K)
        . exact k3 (h▸(p e hc).mp h1K)
      dsimp only [χ₂];rw [if_neg (k2 e₁ h1),if_neg (k2 e₂ h2)];exact hχ₁_proper v e₁ h1 e₂ h2 kw
    have k8:∀ k:Fin n,k≠i->χ₂ (q1 wb hχ (w k) (if k.1 % 2=0 then 1 else 2))≠0:=by
     intro k vr;set ek:=q1 wb hχ (w k) (if k.1 % 2=0 then 1 else 2);have o:=q6 wb hχ (w k) (if k.1 % 2=0 then 1 else 2)
     have ko:(G.ends ek).1∈C:=by
      have v2:w k∈C:=_mIm2 w (_mU k)
      rcases (qb _ _ _).mp o.1 with h | h
      . exact h▸v2
      . exact (u ek (by rw [o.2];split_ifs <;> decide)).mpr (h▸v2)
     have k2:¬ kb ek:=by
      rintro (h | ⟨hR | ⟨_,k0⟩,_⟩)
      .
       have kd:s(w k,w (z9 f k))=s(w i,w j):=by
        have vb:s((G.ends ek).1,(G.ends ek).2)=s(w k,w (z9 f k)) :=
         (za o.1).2.2.2.trans (_cA (fun x=>s(w k,x)) (wh k))
        rw [← vb,h,l]
       rcases _yI.mp kd with ⟨h1,_⟩ | ⟨h1,h2⟩
       . exact vr (we h1)
       .
        have kt:k=j:=we h1;have kp:z9 f j=i:=we (kt▸h2);have hv:=_cA Fin.val kp;unfold z9 at hv;simp only at hv;split_ifs at hv kn <;> omega
      . rw [hR] at o;split_ifs at o <;> exact absurd o.2 (by decide)
      . exact k0 ko
     have hχ1_ek:χ₁ ek=χ ek:=by dsimp only [χ₁];rw [if_neg (by simp [ko])]
     dsimp only [χ₂];rw [if_neg k2,hχ1_ek,o.2];split_ifs <;> decide
    have kf:kb r1:=by
     right;refine ⟨Or.inl q.2,?_⟩
     rcases (qb _ _ _).mp q.1 with h | h
     . exact h.symm▸(_mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩)
     . exact (p r1 (Or.inl q.2)).mpr (h.symm▸(_mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩))
    have vh:χ₂ r1=1:=by
     have vs:χ₁ r1=0:=by dsimp only [χ₁];rw [if_neg (fun h=>h.1 q.2),q.2]
     dsimp only [χ₂];rw [if_pos kf,if_pos vs]
    have ka:(G.qa8 χ₂).Reachable v₀ a₁:=by
     refine (y χ₂ k8 i).trans (SimpleGraph.Adj.reachable ?_)
     have kj:=za q.1
     exact ⟨kj.2.1.symm,r1,by rw [vh];decide,_yI.mp kj.2.2.2⟩
    have ke:=hχ_max χ₂ hχ₂_proper hχ₂_e0 (insert a₁ C) (fun v hv=>by
     rcases _mI.mp hv with rfl | k5
     . exact ka
     . obtain ⟨k,rfl⟩:=(r v).mp k5;exact y χ₂ k8 k)
    rw [_cI km,_cIi _ we,_cF] at ke;omega
  intro i v8 v0
  refine ⟨fun h=>vm i v8 v0 (Fin.ext h),fun h=>?_⟩
  have vk:(matchF i).1≠0:=fun h0=>v0 (by
   have h1:matchF i=⟨0,f⟩:=Fin.ext h0
   have h2:=_cA matchF h1;rw [wj i] at h2;exact h2)
  have vd:matchF i≠matchF ⟨0,f⟩:=fun h0=>by
   have h2:i=⟨0,f⟩:=by
    have h3:=_cA matchF h0;rw [wj i,wj ⟨0,f⟩] at h3;exact h3
   exact v8 (_cA Fin.val h2)
  exact vm (matchF i) vk vd (by rw [wj i];exact Fin.ext h)
 exact v4
theorem qbc (S:Finset (Finset (Fin 13)))
  (yh:_STS S) (yj:zc S)
  {G:qe V E} (yf:G.q4) (yi:G.qag)
  (e0:E) (yg:G.z4 e0) (c_target:Fin 13) :
  ∃ (color:E->Fin 13) (c₁ c2:Fin 13),G.zd S e0 c_target color c₁ c2:=by
 classical
 let v₀:=(G.ends e0).1;let v₁:=(G.ends e0).2;let Good:Finset (E->Fin 3):=Finset.univ.filter fun χ=>G.jv χ/\χ e0=0
 have va:Good.Nonempty:=by
  obtain ⟨vu,wj⟩:=yi;let kz:Fin 3->Fin 3:=fun c=>if c=vu e0 then 0 else if c=0 then vu e0 else c
  have vh:Function.Injective kz:=fun a b wt=>by
   dsimp only [kz] at wt;revert wt;generalize vu e0=c0
   fin_cases a <;> fin_cases b <;> fin_cases c0 <;> decide
  refine ⟨fun e=>kz (vu e),_mF.mpr ⟨_mU _,?_,by simp [kz]⟩⟩
  intro v e₁ h1 e₂ h2 ky wa;exact wj v e₁ h1 e₂ h2 ky (vh wa)
 let v0:(E->Fin 3)->ℕ:=fun χ=>(Finset.univ.filter fun v:V=>(G.qa8 χ).Reachable v₀ v).card;obtain ⟨χ,hχ_mem,hχ_max⟩:=exists_max_image Good v0 va;obtain ⟨hχ,kr⟩:=(_mF.mp hχ_mem).2;obtain ⟨n,wy,w9,w,k7,v9,kk,k4⟩:=qeu yf yg hχ kr
 have u:0 < n:=by omega
 let C:Finset V:=Finset.univ.image w
 have k1:∀ v:V,v∈C↔∃ i:Fin n,w i=v:=fun v=>by simp [C]
 have vv:∀ v:V,(G.qa8 χ).Reachable v₀ v↔v∈C:=fun v =>
  (qdx yf hχ u w v9 kk k4 v).trans (k1 v).symm
 have v2:v0 χ=n:=by
  have wa:(Finset.univ.filter fun v:V=>(G.qa8 χ).Reachable v₀ v)=C:=by
   ext v;simp [vv]
  dsimp only [v0];rw [wa,_cIi _ k7,_cF]
 let fR:=qs yf hχ 0;let fB:=qs yf hχ 2;have ku:∀ v,fR (fR v)=v:=fun v=>(ja yf hχ 0 v).2.2;have ko:∀ v,fB (fB v)=v:=fun v=>(ja yf hχ 2 v).2.2;have y9:∀ v,fR v≠v:=fun v=>(ja yf hχ 0 v).1;have y3:∀ v,fB v≠v:=fun v=>(ja yf hχ 2 v).1
 have ka:∀ i:Fin n,∃ k:ℕ,0 < k/\q8 fR fB (w i) k∈C:=fun i=>by
  obtain ⟨m,y1,w1⟩:=qaq ku ko (w i)
  exact ⟨2 * m,by omega,by rw [w1];exact _mIm2 w (_mU i)⟩
 let L:Fin n->ℕ:=fun i=>Nat.find (ka i);have kn:∀ i,0 < L i:=fun i=>(Nat.find_spec (ka i)).1;have kj:∀ i,q8 fR fB (w i) (L i)∈C:=fun i=>(Nat.find_spec (ka i)).2
 have km:∀ i k,0 < k->k < L i->q8 fR fB (w i) k∉C :=
  fun i k ww vx v8=>Nat.find_min (ka i) vx ⟨ww,v8⟩
 have kc:∀ i,L i % 2=1:=by
  intro i;by_contra hno
  have yc:2 ≤ L i:=by have:=kn i;omega
  have vc:q8 fR fB (w i) (L i - 1)∈C:=by
   have k6:=z1 ku ko (w i) (L i - 1)
   have wu:L i - 1 + 1=L i:=by omega
   rw [wu,if_neg (by omega)] at k6
   rw [← k6];exact (k1 _).mpr ((k4 _ ((k1 _).mp (kj i))).2)
  exact km i (L i - 1) (by omega) (by omega) vc
 let r:Fin n->Fin n:=fun i=>((k1 _).mp (kj i)).choose
 have k0:∀ i,w (r i)=q8 fR fB (w i) (L i) :=
  fun i=>((k1 _).mp (kj i)).choose_spec
 have wz:∀ i,r i≠i:=fun i h=>by
  have w4:q8 fR fB (w i) 0=q8 fR fB (w i) (L i):=by
   rw [← k0 i,h];rfl
  exact qax ku ko y9 y3 (w i) (kn i) (by rw [kc i];omega) w4
 have kg:∀ i,L (r i)=L i/\r (r i)=i:=by
  intro i;have vs:=qbe ku ko (w i) (kc i)
  have y7:L (r i) ≤ L i:=by
   apply Nat.find_min' (ka (r i))
   refine ⟨kn i,?_⟩
   rw [k0 i,vs (L i) le_rfl,Nat.sub_self];exact _mIm2 w (_mU i)
  have yb:L i ≤ L (r i):=by
   by_contra vx;push Not at vx
   have vb:0 < L i - L (r i):=by omega
   have vj:L i - L (r i) < L i:=by have:=kn (r i);omega
   have hm:=kj (r i);rw [k0 i,vs (L (r i)) (le_of_lt vx)] at hm;exact km i (L i - L (r i)) vb vj hm
  have w2:L (r i)=L i:=le_antisymm y7 yb
  refine ⟨w2,k7 ?_⟩
  rw [k0 (r i),w2,k0 i,vs (L i) le_rfl,Nat.sub_self];rfl
 have vf:∀ i,r (r i)=i:=fun i=>(kg i).2
 let p:Fin n->Finset V:=fun i =>
  (Finset.range (L i + 1)).image (q8 fR fB (w i))
 have kq:∀ i,p (r i)=p i:=by
  intro i;ext x;simp only [p,_mG,_mRg];constructor
  .
   rintro ⟨k,hk,rfl⟩;rw [(kg i).1] at hk
   refine ⟨L i - k,by omega,?_⟩
   rw [k0 i,qbe ku ko (w i) (kc i) k (by omega)]
  .
   rintro ⟨k,hk,rfl⟩
   refine ⟨L i - k,by rw [(kg i).1];omega,?_⟩
   rw [k0 i,qbe ku ko (w i) (kc i) (L i - k) (by omega),
     Nat.sub_sub_self (by omega)]
 have k3:∀ i v,v∈p i->v∈C->v=w i\/v=w (r i):=by
  intro i v hv kd;obtain ⟨k,hk,rfl⟩:=_mG.mp hv;rw [_mRg] at hk
  by_cases wg:k=0
  . left;subst wg;rfl
  .
   by_cases wv:k=L i
   . right;subst wv;exact (k0 i).symm
   . exact False.elim (km i k (by omega) (by omega) kd)
 have o:∀ i v,v∈p i->fR v∈p i:=by
  intro i v hv;obtain ⟨k,hk,rfl⟩:=_mG.mp hv;rw [_mRg] at hk
  by_cases wq:k % 2=0
  .
   have ye:k < L i:=by have:=kc i;omega
   have v5:fR (q8 fR fB (w i) k)=q8 fR fB (w i) (k + 1):=by
    dsimp only [q8];rw [if_pos wq]
   rw [v5];exact _mG.mpr ⟨k + 1,_mRg.mpr (by omega),rfl⟩
  .
   have y2:0 < k:=by omega
   have k6:=z1 ku ko (w i) (k - 1)
   rw [show k - 1 + 1=k by omega,if_pos (by omega)] at k6
   rw [k6];exact _mG.mpr ⟨k - 1,_mRg.mpr (by omega),rfl⟩
 have l:∀ i v,v∈p i->v∉C->fB v∈p i:=by
  intro i v hv kd;obtain ⟨k,hk,rfl⟩:=_mG.mp hv;rw [_mRg] at hk
  have wg:k≠0:=fun h=>kd (by subst h;exact _mIm2 w (_mU i))
  have wv:k≠L i:=fun h=>kd (by subst h;exact kj i)
  by_cases wq:k % 2=1
  .
   have v5:fB (q8 fR fB (w i) k)=q8 fR fB (w i) (k + 1):=by
    dsimp only [q8];rw [if_neg (by omega)]
   rw [v5];exact _mG.mpr ⟨k + 1,_mRg.mpr (by omega),rfl⟩
  .
   have k6:=z1 ku ko (w i) (k - 1)
   rw [show k - 1 + 1=k by omega,if_neg (by omega)] at k6
   rw [k6];exact _mG.mpr ⟨k - 1,_mRg.mpr (by omega),rfl⟩
 have k5:∀ i j:Fin n,∀ v,v∈p i->v∈p j->j=i\/j=r i:=by
  intro i j v v4 y4;obtain ⟨k,hk,rfl⟩:=_mG.mp v4;rw [_mRg] at hk
  have vn:∀ t:ℕ,t ≤ L i->q8 fR fB (w i) t∈p j->w i∈p j:=by
   intro t
   induction t with
   | zero=>intro _ h;exact h
   | succ t ih =>
    intro ht v8
    apply ih (by omega)
    have k6:=z1 ku ko (w i) t;rw [← k6];split_ifs with hte
    . exact o j _ v8
    .
     have w5:q8 fR fB (w i) (t + 1)∉C :=
      km i (t + 1) (by omega) (by have:=kc i;omega)
     exact l j _ v8 w5
  have w0:w i∈p j:=vn k (by omega) y4
  rcases k3 j (w i) w0 (_mIm2 w (_mU i)) with h | h
  . left;exact (k7 h).symm
  . right;exact (vf j).symm.trans (_cA r (k7 h)).symm
 have vk:∀ i:Fin n,i.1≠0->i≠r ⟨0,u⟩ ->
   (r i).1≠(z9 u i).1/\i.1≠(z9 u (r i)).1 :=
  qca yf yg hχ kr wy
   (fun χ' h1 h2 s hs=>by
    have vr:s ⊆ Finset.univ.filter fun v:V=>(G.qa8 χ').Reachable v₀ v :=
     fun v hv=>_mF.mpr ⟨_mU _,hs v hv⟩
    exact (_cL vr).trans
     (v2▸hχ_max χ' (_mF.mpr ⟨_mU _,h1,h2⟩)))
   w k7 v9 kk k4 L r vf k0
   k3 o l
 obtain ⟨cycCol,chordCol,c₁,c2,used,hused_le5,hchord_sym,hvstar,hc1_u,hc2_u,
  h0_blk,hj0_blk,hoth_blk⟩:=qbt S yj c_target wy w9 r vf wz vk
 have hξ_ex:(Finset.univ \ used).Nonempty:=by
  rw [← _cPs,_cSs (_sUn used),_cF];omega
 obtain ⟨ξ₀,hξ_mem⟩:=hξ_ex;have hξ_not_u:ξ₀∉used:=(_mSd.mp hξ_mem).2;let α₀:Fin 13:=ξ₀ + 1
 have hα_ne_ξ:α₀≠ξ₀:=by
  intro h;simp [α₀] at h
 let g:V->Fin 13:=fun v =>
  if v∈p ⟨0,u⟩ then c2
  else if h:∃ i:Fin n,v∈p i then chordCol h.choose
  else α₀
 have hredCol_ne_ξ:∀ v:V,g v≠ξ₀:=by
  intro v;dsimp only [g];split_ifs with h0 h1
  . exact fun h=>hξ_not_u (h▸hc2_u)
  .
   let hi:=h1.choose;have v6:v∈p hi:=h1.choose_spec
   have kx:hi.1≠0:=fun h=>h0 (by rwa [show hi=⟨0,u⟩ from Fin.ext h] at v6)
   have v3:hi≠r ⟨0,u⟩:=fun h=>h0 (by rw [h,kq] at v6;exact v6)
   exact fun h=>hξ_not_u (h▸(hoth_blk hi kx v3).1)
  . exact hα_ne_ξ
 have y:∀ i:Fin n,∀ v∈p i,
   g v=if i=⟨0,u⟩\/i=r ⟨0,u⟩ then c2 else chordCol i:=by
  intro i v hv;dsimp only [g]
  by_cases kx:i=⟨0,u⟩\/i=r ⟨0,u⟩
  .
   have w6:v∈p ⟨0,u⟩:=by
    rcases kx with rfl | rfl
    . exact hv
    . rwa [kq] at hv
   rw [if_pos w6,if_pos kx]
  .
   have wl:v∉p ⟨0,u⟩:=fun h=>by
    rcases k5 ⟨0,u⟩ i v h hv with rfl | rfl <;> exact kx (by tauto)
   rw [if_neg wl,if_neg kx,dif_pos ⟨i,hv⟩];have ya:=(⟨i,hv⟩:∃ j:Fin n,v∈p j).choose_spec
   rcases k5 i _ v hv ya with h | h
   . rw [h]
   . rw [h,hchord_sym]
 have ks:∀ v:V,g (fR v)=g v:=by
  intro v
  by_cases kf:∃ i:Fin n,v∈p i
  .
   obtain ⟨i,v4⟩:=kf;rw [y i (fR v) (o i v v4),y i v v4]
  .
   have hex':¬ ∃ i:Fin n,fR v∈p i:=fun ⟨i,h⟩ =>
    kf ⟨i,ku v▸o i (fR v) h⟩
   have vl:v∉p ⟨0,u⟩:=fun h=>kf ⟨⟨0,u⟩,h⟩;have vo:fR v∉p ⟨0,u⟩:=fun h=>hex' ⟨⟨0,u⟩,h⟩;simp [g,vl,vo,kf,hex']
 have kp:∀ v:V,v∉C->g (fB v)=g v:=by
  intro v kd
  have wx:fB v∉C:=fun h=>kd (by rw [← ko v];exact (k1 _).mpr ((k4 _ ((k1 _).mp h)).2))
  by_cases kf:∃ i:Fin n,v∈p i
  .
   obtain ⟨i,v4⟩:=kf;rw [y i (fB v) (l i v v4 kd),y i v v4]
  .
   have hex':¬ ∃ i:Fin n,fB v∈p i:=fun ⟨i,h⟩ =>
    kf ⟨i,ko v▸l i (fB v) h wx⟩
   have vl:v∉p ⟨0,u⟩:=fun h=>kf ⟨⟨0,u⟩,h⟩;have vo:fB v∉p ⟨0,u⟩:=fun h=>hex' ⟨⟨0,u⟩,h⟩;simp [g,vl,vo,kf,hex']
 let q:Fin n->E:=fun i=>q1 yf hχ (w i) (if i.1 % 2=0 then 1 else 2)
 have k8:∀ i:Fin n,s((G.ends (q i)).1,(G.ends (q i)).2)=s(w i,w (z9 u i)):=fun i=>by
  have ve:=q6 yf hχ (w i) (if i.1 % 2=0 then 1 else 2);have y8:=za ve.1;exact y8.2.2.2.trans (_cA (fun x=>s(w i,x)) (kk i))
 have ke:Function.Injective q:=by
  intro i j wo;have ve:=q6 yf hχ (w i) (if i.1 % 2=0 then 1 else 2);have wm:=q6 yf hχ (w j) (if j.1 % 2=0 then 1 else 2)
  have yd:i.1 % 2=j.1 % 2:=by
   have wp:χ (q i)=χ (q j):=_cA χ wo;rw [ve.2,wm.2] at wp;split_ifs at wp <;> omega
  have wr:s(w i,w (z9 u i))=s(w j,w (z9 u j)):=by
   rw [← k8 i,wo,k8 j]
  rcases _yI.mp wr with ⟨h1,_⟩ | ⟨h1,_⟩
  . exact k7 h1
  .
   exfalso;have h2:=_cA Fin.val (k7 h1);unfold z9 at h2;simp only at h2;split_ifs at h2 <;> omega
 have kt:∀ i:Fin n,
   q i∈G.qa (w i)/\q (qx u i)∈G.qa (w i) /\
   q i≠q (qx u i):=by
  intro i;have h1:=(q6 yf hχ (w i) (if i.1 % 2=0 then 1 else 2)).1;have wb:=q6 yf hχ (w (qx u i)) (if (qx u i).1 % 2=0 then 1 else 2);have h2:=(za wb.1).1
  have y5:z9 u (qx u i)=i:=by apply Fin.ext;unfold z9 qx;simp only;split_ifs <;> omega
  have vq:G.q3 (q (qx u i)) (w (qx u i))=w i :=
   (kk (qx u i)).trans (_cA w y5)
  rw [vq] at h2
  have ky:q i≠q (qx u i):=fun h=>by
   have:=_cA Fin.val (ke h);unfold qx at this;simp only at this;split_ifs at this <;> omega
  exact ⟨h1,h2,ky⟩
 have f:∀ i:Fin n,χ (q i)≠0:=fun i=>by
  rw [(q6 yf hχ (w i) _).2];split_ifs <;> decide
 let color:E->Fin 13:=fun e =>
  if h:∃ i:Fin n,q i=e then cycCol h.choose
  else if χ e=0 then g (G.ends e).1
  else if χ e=1 then ξ₀
  else opS yh (g (G.ends e).1) ξ₀
 have k2:∀ i:Fin n,color (q i)=cycCol i:=fun i=>by
  dsimp only [color];rw [dif_pos ⟨i,rfl⟩,ke (⟨i,rfl⟩:∃ j,q j=q i).choose_spec]
 have kw:∀ v:V,color (q1 yf hχ v 0)=g v:=fun v=>by
  set e:=q1 yf hχ v 0;have kl:=q6 yf hχ v 0;have vi:¬ ∃ i:Fin n,q i=e:=fun ⟨i,h⟩=>f i (h.symm▸kl.2);dsimp only [color];rw [dif_neg vi,if_pos kl.2]
  rcases (qb _ _ _).mp kl.1 with h | h
  . rw [h]
  .
   have vz:fR (G.ends e).1=v:=by
    unfold fR qs;rw [qo yf hχ ((qb _ _ _).mpr (Or.inl rfl)) kl.2];unfold q3;rw [if_pos rfl,h]
   rw [← ks (G.ends e).1,vz]
 have k9:∀ v:V,v∉C->color (q1 yf hχ v 1)=ξ₀:=fun v kd=>by
  set e:=q1 yf hχ v 1;have kl:=q6 yf hχ v 1
  have vi:¬ ∃ i:Fin n,q i=e:=fun ⟨i,h⟩=>by
   have w8:=_yI.mp (h▸k8 i)
   have we:v=w i\/v=w (z9 u i):=by
    rcases (qb _ _ _).mp kl.1 with h' | h' <;> rcases w8 with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
     [exact Or.inl (h'.symm.trans ha);exact Or.inr (h'.symm.trans ha);
     exact Or.inr (h'.symm.trans hb);exact Or.inl (h'.symm.trans hb)]
   rcases we with rfl | rfl <;> exact kd (_mIm2 w (_mU _))
  dsimp only [color];rw [dif_neg vi,if_neg (by rw [kl.2];decide),if_pos kl.2]
 have kb:∀ v:V,v∉C->color (q1 yf hχ v 2)=opS yh (g v) ξ₀:=fun v kd=>by
  set e:=q1 yf hχ v 2;have kl:=q6 yf hχ v 2
  have vi:¬ ∃ i:Fin n,q i=e:=fun ⟨i,h⟩=>by
   have w8:=_yI.mp (h▸k8 i)
   have we:v=w i\/v=w (z9 u i):=by
    rcases (qb _ _ _).mp kl.1 with h' | h' <;> rcases w8 with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
     [exact Or.inl (h'.symm.trans ha);exact Or.inr (h'.symm.trans ha);
     exact Or.inr (h'.symm.trans hb);exact Or.inl (h'.symm.trans hb)]
   rcases we with rfl | rfl <;> exact kd (_mIm2 w (_mU _))
  dsimp only [color];rw [dif_neg vi,if_neg (by rw [kl.2];decide),if_neg (by rw [kl.2];decide)]
  rcases (qb _ _ _).mp kl.1 with h | h
  . rw [h]
  .
   have vz:fB (G.ends e).1=v:=by
    unfold fB qs;rw [qo yf hχ ((qb _ _ _).mpr (Or.inl rfl)) kl.2];unfold q3;rw [if_pos rfl,h]
   have wk:(G.ends e).1∉C:=fun y6=>kd (by
    rw [← vz];exact (k1 _).mpr ((k4 _ ((k1 _).mp y6)).2))
   rw [← kp (G.ends e).1 wk,vz]
 have v7:∀ v:V,G.qa v =
   {q1 yf hχ v 0,q1 yf hχ v 1,q1 yf hχ v 2}:=by
  intro v;ext e;simp only [_mI,_mS];constructor
  .
   intro hev
   have y0:χ e=0\/χ e=1\/χ e=2:=by generalize χ e=c;fin_cases c <;> decide
   rcases y0 with h | h | h
   . exact Or.inl (qo yf hχ hev h).symm
   . exact Or.inr (Or.inl (qo yf hχ hev h).symm)
   . exact Or.inr (Or.inr (qo yf hχ hev h).symm)
  . rintro (rfl | rfl | rfl) <;> exact (q6 yf hχ v _).1
 have v1:∀ i:Fin n,G.qa (w i) =
   {q (qx u i),q i,q1 yf hχ (w i) 0}:=by
  intro i;have wc:=kt i;have vg:=q6 yf hχ (w i) 0;have wh:q (qx u i)≠q1 yf hχ (w i) 0:=fun h=>f _ (h▸vg.2);have wn:q i≠q1 yf hχ (w i) 0:=fun h=>f _ (h▸vg.2)
  have vr:({q (qx u i),q i,q1 yf hχ (w i) 0}:Finset E) ⊆ G.qa (w i):=by
   intro e he;simp only [_mI,_mS] at he
   rcases he with rfl | rfl | rfl;exact wc.2.1;exact wc.1;exact vg.1
  have w7:({q (qx u i),q i,q1 yf hχ (w i) 0}:Finset E).card=3:=by
   rw [_cI (by simp [wc.2.2.symm,wh]),
     _cI (by simp [wn]),_cS]
  exact (_eSC vr (by rw [yf (w i),w7])).symm
 have vm:G.zd S e0 c_target color c₁ c2:=by
  refine ⟨?_,?_,?_,hvstar⟩
  .
   intro v w6 hv1
   by_cases kd:v∈C
   .
    obtain ⟨i,rfl⟩:=(k1 v).mp kd
    have kx:i.1≠0:=fun h=>w6 (by rw [show i=⟨0,u⟩ from Fin.ext h,v9])
    rw [v1 i,_iI,_iI,_iS,
      k2,k2,kw,
      y i (w i) (_mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩)]
    by_cases v3:i=r ⟨0,u⟩
    . subst v3;rw [if_pos (Or.inr rfl)];exact hj0_blk
    .
     rw [if_neg (by rintro (h | h);exact kx (_cA Fin.val h);exact v3 h)]
     exact (hoth_blk i kx v3).2
   .
    rw [v7 v,_iI,_iI,_iS,
      kw v,k9 v kd,kb v kd]
    exact j1 yh (hredCol_ne_ξ v)
  .
   have ki:q1 yf hχ v₀ 0=e0 :=
    qo yf hχ ((qb _ _ _).mpr (Or.inl rfl)) kr
   have vp:=v1 ⟨0,u⟩;rw [v9,ki] at vp
   have kh:(G.qa v₀).erase e0={q (qx u ⟨0,u⟩),q ⟨0,u⟩}:=by
    rw [vp];ext e;simp only [_mE,_mI,_mS];have h1:q (qx u ⟨0,u⟩)≠e0:=fun h=>f _ (h▸kr);have h2:q ⟨0,u⟩≠e0:=fun h=>f _ (h▸kr);constructor
    . rintro ⟨ky,rfl | rfl | rfl⟩;exact Or.inl rfl;exact Or.inr rfl;exact absurd rfl ky
    . rintro (rfl | rfl);exact ⟨h1,Or.inl rfl⟩;exact ⟨h2,Or.inr (Or.inl rfl)⟩
   change insert c₁ (((G.qa v₀).erase e0).image color)∈S;rw [kh,_iI,_iS,k2,k2]
   have wd:({c₁,cycCol (qx u ⟨0,u⟩),cycCol ⟨0,u⟩}:Finset (Fin 13)) =
     {cycCol (qx u ⟨0,u⟩),cycCol ⟨0,u⟩,c₁}:=by
    ext x;simp only [_mI,_mS];tauto
   rw [wd];exact h0_blk
  .
   have ki:q1 yf hχ v₁ 0=e0 :=
    qo yf hχ ((qb _ _ _).mpr (Or.inr rfl)) kr
   have kv:v₁∈p ⟨0,u⟩:=by
    have wi:v₀∈p ⟨0,u⟩:=by
     dsimp only [v₀];rw [← v9];exact _mG.mpr ⟨0,_mRg.mpr (by omega),rfl⟩
    have hs:fR v₀=v₁:=by
     unfold fR qs;rw [qo yf hχ ((qb _ _ _).mpr (Or.inl rfl)) kr];simp [q3,v₀,v₁]
    exact hs▸o ⟨0,u⟩ v₀ wi
   change insert c2 (((G.qa v₁).erase e0).image color)∈S
   by_cases vd:v₁∈C
   .
    have vy:v₁=w (r ⟨0,u⟩):=by
     rcases k3 ⟨0,u⟩ v₁ kv vd with h | h
     . exact False.elim (G.loopless e0 (v9.symm.trans h.symm))
     . exact h
    have vt:=v1 (r ⟨0,u⟩);rw [← vy,ki] at vt
    have kh:(G.qa v₁).erase e0={q (qx u (r ⟨0,u⟩)),q (r ⟨0,u⟩)}:=by
     rw [vt];ext e;simp only [_mE,_mI,_mS];have h1:q (qx u (r ⟨0,u⟩))≠e0:=fun h=>f _ (h▸kr);have h2:q (r ⟨0,u⟩)≠e0:=fun h=>f _ (h▸kr);constructor
     . rintro ⟨ky,rfl | rfl | rfl⟩;exact Or.inl rfl;exact Or.inr rfl;exact absurd rfl ky
     . rintro (rfl | rfl);exact ⟨h1,Or.inl rfl⟩;exact ⟨h2,Or.inr (Or.inl rfl)⟩
    rw [kh,_iI,_iS,k2,k2]
    have wd:({c2,cycCol (qx u (r ⟨0,u⟩)),cycCol (r ⟨0,u⟩)}:Finset (Fin 13)) =
      {cycCol (qx u (r ⟨0,u⟩)),cycCol (r ⟨0,u⟩),c2}:=by
     ext x;simp only [_mI,_mS];tauto
    rw [wd];exact hj0_blk
   .
    have w3:=v7 v₁;rw [ki] at w3
    have ws:q1 yf hχ v₁ 1≠e0:=fun h=>by
     have:=(q6 yf hχ v₁ 1).2;rw [h,kr] at this;exact absurd this (by decide)
    have wf:q1 yf hχ v₁ 2≠e0:=fun h=>by
     have:=(q6 yf hχ v₁ 2).2;rw [h,kr] at this;exact absurd this (by decide)
    have kh:(G.qa v₁).erase e0={q1 yf hχ v₁ 1,q1 yf hχ v₁ 2}:=by
     rw [w3];ext e;simp only [_mE,_mI,_mS];constructor
     . rintro ⟨ky,rfl | rfl | rfl⟩;exact absurd rfl ky;exact Or.inl rfl;exact Or.inr rfl
     . rintro (rfl | rfl);exact ⟨ws,Or.inr (Or.inl rfl)⟩;exact ⟨wf,Or.inr (Or.inr rfl)⟩
    have vw:g v₁=c2:=by
     have:=y ⟨0,u⟩ v₁ kv;simp at this;exact this
    rw [kh,_iI,_iS,
      k9 v₁ vd,kb v₁ vd,vw]
    exact j1 yh (fun h=>hξ_not_u (h▸hc2_u))
 exact ⟨color,c₁,c2,vm⟩
omit [Fintype V] [DecidableEq E] in
def zs (G:qe V E):Prop :=
 ∀ v:V,(G.qa v).card=2\/(G.qa v).card=3
omit [DecidableEq E] in
def qr (G:qe V E):Finset V :=
 Finset.univ.filter fun v=>(G.qa v).card=2
omit [Fintype V] [DecidableEq E] in
def q0 (S:Finset (Finset (Fin 13))) (G:qe V E) (col:E->Fin 13) (hcol:V->Fin 13):Prop :=
 ∀ v:V,
  ((G.qa v).card=3->(G.qa v).image col∈S) /\
  ((G.qa v).card=2->insert (hcol v) ((G.qa v).image col)∈S)
omit [Fintype V] [DecidableEq E] in
lemma zp.toHalfEdge {S:Finset (Finset (Fin 13))} {G:qe V E} {col:E->Fin 13}
  (hcubic:G.q4) (h:G.zp S col) :
  G.q0 S col (fun _=>0):=fun v =>
 ⟨fun _=>h v,fun h2=>absurd (hcubic v) (by omega)⟩
def ju (G:qe V E) (a b:V) (p:a≠b):qe V (Option E) where
 ends e':=match e' with | none=>(a,b) | some e=>G.ends e
 loopless e':=by cases e' with | none=>exact p | some e=>exact G.loopless e
omit [Fintype V] in
lemma jd {G:qe V E} {a b:V} (q:a≠b) (v:V) :
  ((G.ju a b q).qa v).card =
   (G.qa v).card + if v=a\/v=b then 1 else 0:=by
 have p:(G.ju a b q).qa v =
   (if v=a\/v=b then {none} else ∅)∪(G.qa v).image Option.some:=by
  ext e';simp only [qb,_mUn,_mG]
  rcases e' with _ | e
  .
   dsimp only [ju];split_ifs with h
   . simp;rcases h with rfl | rfl <;> tauto
   . simp;tauto
  . dsimp only [ju];split_ifs <;> simp
 rw [p,_cU]
 . rw [_cIi _ (_oSi E)];split_ifs <;> simp [add_comm]
 .
  rw [_dL];intro e' h1 h2;obtain ⟨e,_,rfl⟩:=_mG.mp h2;split_ifs at h1 <;> simp at h1
lemma qae {G:qe V E} (t:G.qj)
  {a b:V} (r:a≠b):(G.ju a b r).qj:=by
 intro U hU q
 have p:(G.qc U).image Option.some ⊆ (G.ju a b r).qc U:=by
  intro e' he';obtain ⟨e,he,rfl⟩:=_mG.mp he';rw [qd] at he ⊢;exact he
 calc 2 ≤ (G.qc U).card:=t U hU q
  _=((G.qc U).image Option.some).card:=(_cIi _ (_oSi E)).symm
  _ ≤ ((G.ju a b r).qc U).card:=_cL p
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma qdz {G:qe V E} (q:G.jr) {a b:V} (r:a≠b)
  (p:∀ e:E,s((G.ends e).1,(G.ends e).2)≠s(a,b)) :
  (G.ju a b r).jr:=by
 intro e₁ e₂ h
 rcases e₁ with _ | e₁ <;> rcases e₂ with _ | e₂
 . rfl
 . exact False.elim (p e₂ h.symm)
 . exact False.elim (p e₁ h)
 . exact _cA some (q e₁ e₂ h)
lemma qaf {G:qe V E} (c:G.zs)
  {a b:V} (y:a≠b) (ha:a∈G.qr) (hb:b∈G.qr) :
  (G.ju a b y).zs /\
  ((G.ju a b y).qr).card + 2=(G.qr).card:=by
 have t:(G.qa a).card=2:=(_mF.mp ha).2;have u:(G.qa b).card=2:=(_mF.mp hb).2
 have q:(G.ju a b y).zs:=by
  intro v;rw [jd y v]
  by_cases hv:v=a\/v=b
  . rw [if_pos hv];right;rcases hv with rfl | rfl <;> omega
  . rw [if_neg hv];simpa using c v
 have w:(G.ju a b y).qr=(G.qr.erase a).erase b:=by
  ext v;simp only [qr,_mF,_mE,_mU,true_and];rw [jd y v]
  by_cases r:v=a
  . subst r;simp [t]
  .
   by_cases p:v=b
   . subst p;simp [u]
   . simp [r,p]
 refine ⟨q,?_⟩
 rw [w,_cEr (_mE.mpr ⟨y.symm,hb⟩),
   _cEr ha]
 have h2:2 ≤ (G.qr).card:=by
  have:({a,b}:Finset V).card ≤ (G.qr).card :=
   _cL (by intro x hx;rcases (by simpa using hx:x=a\/x=b) with rfl | rfl;exact ha;exact hb)
  rwa [_cP y] at this
 omega
omit [Fintype V] in
theorem xd {S:Finset (Finset (Fin 13))} {G:qe V E}
  {a b:V} (y:a≠b) (ha:(G.qa a).card=2) (hb:(G.qa b).card=2)
  {col':Option E->Fin 13} {hcol':V->Fin 13}
  (x:(G.ju a b y).q0 S col' hcol') :
  G.q0 S (fun e=>col' (some e))
   (fun v=>if v=a\/v=b then col' none else hcol' v):=by
 intro v
 have r:∀ w:V,w=a\/w=b ->
   ((G.ju a b y).qa w).image col' =
    insert (col' none) ((G.qa w).image (fun e=>col' (some e))):=by
  intro w hw;ext z;simp only [_mG,_mI,qb];constructor
  .
   rintro ⟨e',he',rfl⟩
   rcases e' with _ | e
   . exact Or.inl rfl
   . exact Or.inr ⟨e,he',rfl⟩
  .
   rintro (rfl | ⟨e,he,rfl⟩)
   . exact ⟨none,by dsimp only [ju];rcases hw with rfl | rfl;exact Or.inl rfl;exact Or.inr rfl,rfl⟩
   . exact ⟨some e,he,rfl⟩
 have p:∀ w:V,w≠a->w≠b ->
   ((G.ju a b y).qa w).image col'=(G.qa w).image (fun e=>col' (some e)):=by
  intro w hwa hwb;ext z;simp only [_mG,qb];constructor
  .
   rintro ⟨e',he',rfl⟩
   rcases e' with _ | e
   . dsimp only [ju] at he';rcases he' with h | h;exact False.elim (hwa h.symm);exact False.elim (hwb h.symm)
   . exact ⟨e,he',rfl⟩
  . rintro ⟨e,he,rfl⟩;exact ⟨some e,he,rfl⟩
 constructor
 .
  intro hv3
  have u:v≠a:=fun h=>by rw [h] at hv3;omega
  have t:v≠b:=fun h=>by rw [h] at hv3;omega
  rw [← p v u t]
  refine (x v).1 ?_
  rw [jd y v,if_neg (by tauto),hv3]
 .
  intro hv2;dsimp only
  by_cases q:v=a\/v=b
  .
   rw [if_pos q,← r v q]
   refine (x v).1 ?_
   rw [jd y v,if_pos q,hv2]
  .
   push Not at q
   rw [if_neg (by tauto),← p v q.1 q.2]
   refine (x v).2 ?_
   rw [jd y v,if_neg (by tauto),hv2]
def qan (G:qe V E) (r a b:V):qe (Option V) (Fin 3 ⊕ E) where
 ends e:=match e with
  | Sum.inl 0=>(none,some r)
  | Sum.inl 1=>(none,some a)
  | Sum.inl 2=>(none,some b)
  | Sum.inr f=>(some (G.ends f).1,some (G.ends f).2)
 loopless e:=match e with
  | Sum.inl 0 | Sum.inl 1 | Sum.inl 2=>by simp
  | Sum.inr f=>fun h=>G.loopless f (Option.some.inj h)
omit [Fintype V] in
lemma qa7 (G:qe V E) (r a b:V) :
  (G.qan r a b).qa none={Sum.inl 0,Sum.inl 1,Sum.inl 2}:=by
 ext e;simp only [qb,_mI,_mS]
 cases e with
 | inl i=>fin_cases i <;> simp [qan]
 | inr f=>simp [qan]
omit [Fintype V] in
lemma qbi (G:qe V E) {r a b:V} (p:r≠a) (t:r≠b) (q:a≠b) (w:V) :
  (G.qan r a b).qa (some w) =
   (if w=r then {Sum.inl 0} else if w=a then {Sum.inl 1} else if w=b then {Sum.inl 2} else ∅) ∪
   (G.qa w).image Sum.inr:=by
 ext e;simp only [qb,_mUn,_mG]
 cases e with
 | inl i =>
  fin_cases i <;> (simp only [qan,Option.some.injEq,reduceCtorEq,false_or];split_ifs <;> simp_all [Ne.symm])
 | inr f =>
  simp only [qan,Option.some.injEq,Sum.inr.injEq,exists_eq_right];split_ifs <;> simp
lemma qe9 {G:qe V E} (t:G.zs)
  {r a b:V} (u:r≠a) (y:r≠b) (x:a≠b)
  (hD:G.qr={r,a,b}) :
  (G.qan r a b).q4:=by
 intro v
 cases v with
 | none =>
  rw [qa7]
  rw [_cI (by simp),_cI (by simp),_cS]
 | some w =>
  rw [qbi G u y x w,_cU]
  .
   rw [_cIi _ Sum.inr_injective]
   have q:w∈G.qr↔w=r\/w=a\/w=b:=by rw [hD];simp
   have h2:(G.qa w).card=2↔w=r\/w=a\/w=b:=by
    simpa [qr] using q
   rcases t w with hw2 | hw3
   .
    rcases h2.mp hw2 with rfl | rfl | rfl
    . simp [hw2]
    . simp [u.symm,hw2]
    . simp [y.symm,x.symm,hw2]
   .
    have p:¬ (w=r\/w=a\/w=b):=fun h=>by have:=h2.mpr h;omega
    push Not at p;simp [p.1,p.2.1,p.2.2,hw3]
  .
   rw [_dL];intro e h1 h2;obtain ⟨f,_,rfl⟩:=_mG.mp h2;split_ifs at h1 <;> simp at h1
lemma qc4 {G:qe V E} (c:G.qj)
  (r a b:V):(G.qan r a b).qj:=by
 intro U hU y;let U':Finset V:=Finset.univ.filter fun w=>some w∈U
 by_cases p:U'=∅
 .
  have u:U={none}:=by
   ext x;simp only [_mS];constructor
   .
    intro hx;cases x with
    | none=>rfl
    | some w =>
     have:w∈U':=_mF.mpr ⟨_mU w,hx⟩
     rw [p] at this;exact False.elim (_nMe w this)
   .
    rintro rfl;obtain ⟨x,hx⟩:=hU
    cases x with
    | none=>exact hx
    | some w =>
     have:w∈U':=_mF.mpr ⟨_mU w,hx⟩
     rw [p] at this;exact False.elim (_nMe w this)
  rw [u,jf,qa7]
  rw [_cI (by simp),_cI (by simp),_cS]
  omega
 .
  by_cases q:U'ᶜ=∅
  .
   have t:Uᶜ={none}:=by
    ext x;simp only [_mC,_mS];constructor
    .
     intro hx;cases x with
     | none=>rfl
     | some w =>
      have:w∈U'ᶜ:=_mC.mpr (by simp [U',hx])
      rw [q] at this;exact False.elim (_nMe w this)
    .
     rintro rfl;obtain ⟨x,hx⟩:=y
     cases x with
     | none=>exact _mC.mp hx
     | some w =>
      have:w∈U'ᶜ:=_mC.mpr (by simp [U',_mC.mp hx])
      rw [q] at this;exact False.elim (_nMe w this)
   rw [← qp,t,jf,qa7]
   rw [_cI (by simp),_cI (by simp),_cS]
   omega
  .
   have v:(G.qc U').image Sum.inr ⊆ (G.qan r a b).qc U:=by
    intro e he;obtain ⟨f,hf,rfl⟩:=_mG.mp he;rw [qd] at hf ⊢;simp only [qan,U',_mF,_mU,true_and] at hf ⊢;exact hf
   calc 2 ≤ (G.qc U').card:=c U' (_nNe.mpr p) (_nNe.mpr q)
    _=((G.qc U').image Sum.inr).card:=(_cIi _ Sum.inr_injective).symm
    _ ≤ ((G.qan r a b).qc U).card:=_cL v
lemma qbd {G:qe V E}
  (kp:G.qj) {r:V} (hr:r∈G.qr) (kq:4 ≤ (G.qr).card) :
  ∃ a b:V,a∈G.qr/\b∈G.qr/\a≠r/\b≠r/\a≠b /\
   ∀ e:E,s((G.ends e).1,(G.ends e).2)≠s(a,b):=by
 let D':Finset V:=G.qr.erase r
 have kf:3 ≤ D'.card:=by rw [_cEr hr];omega
 by_cases hD4:4 ≤ D'.card
 .
  obtain ⟨a,haD'⟩:=_cPs.mp (by omega:0 < D'.card)
  have ⟨har,ha⟩:=_mE.mp haD';have kh:(G.qa a).card=2:=(_mF.mp ha).2;let N:Finset V:=(G.qa a).image (fun e=>G.q3 e a)
  have kg:N.card ≤ 2:=_cIl.trans (by omega)
  have k1:0 < (D' \ insert a N).card:=by
   have h1:(insert a N).card ≤ 3:=(_cIn a N).trans (by omega)
   have h2:=_cSa D' (insert a N);have h3:(D'∩insert a N).card ≤ (insert a N).card:=_cL _iSr;omega
  obtain ⟨b,km⟩:=_cPs.mp k1;obtain ⟨hbD',k⟩:=_mSd.mp km;have ⟨hbr,hb⟩:=_mE.mp hbD'
  have m:a≠b:=fun h=>k (by simp [h])
  have n:b∉N:=fun h=>k (_mIm h)
  refine ⟨a,b,ha,hb,har,hbr,m,fun e he=>n ?_⟩
  have ki:e∈G.qa a:=by
   rw [qb];rcases _yI.mp he with ⟨h1,_⟩ | ⟨_,h2⟩;exact Or.inl h1;exact Or.inr h2
  have kl:G.q3 e a=b:=by
   rcases _yI.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . simp [q3,h1,h2]
   . simp [q3,m.symm,h1]
  exact _mG.mpr ⟨e,ki,kl⟩
 .
  have kk:D'.card=3:=by omega
  by_contra o
  push Not at o;obtain ⟨a,b,c,m,kb,kc,f⟩:=card_eq_three.mp kk
  have ke:a∈D':=by rw [f];simp
  have kd:b∈D':=by rw [f];simp
  have ko:c∈D':=by rw [f];simp
  have ⟨har,ha⟩:=_mE.mp ke;have ⟨hbr,hb⟩:=_mE.mp kd;have ⟨hcr,hc⟩:=_mE.mp ko;have kh:(G.qa a).card=2:=(_mF.mp ha).2;have kj:(G.qa b).card=2:=(_mF.mp hb).2;have hc2:(G.qa c).card=2:=(_mF.mp hc).2;obtain ⟨t,p⟩:=o a b ha hb har hbr m
  obtain ⟨v,q⟩:=o a c ha hc har hcr kb;obtain ⟨u,x⟩:=o b c hb hc hbr hcr kc
  have k0:t∈G.qa a:=by
   rw [qb];rcases _yI.mp p with ⟨h1,_⟩ | ⟨_,h2⟩;exact Or.inl h1;exact Or.inr h2
  have k3:t∈G.qa b:=by
   rw [qb];rcases _yI.mp p with ⟨_,h2⟩ | ⟨h1,_⟩;exact Or.inr h2;exact Or.inl h1
  have k6:v∈G.qa a:=by
   rw [qb];rcases _yI.mp q with ⟨h1,_⟩ | ⟨_,h2⟩;exact Or.inl h1;exact Or.inr h2
  have k2:v∈G.qa c:=by
   rw [qb];rcases _yI.mp q with ⟨_,h2⟩ | ⟨h1,_⟩;exact Or.inr h2;exact Or.inl h1
  have k8:u∈G.qa b:=by
   rw [qb];rcases _yI.mp x with ⟨h1,_⟩ | ⟨_,h2⟩;exact Or.inl h1;exact Or.inr h2
  have k5:u∈G.qa c:=by
   rw [qb];rcases _yI.mp x with ⟨_,h2⟩ | ⟨h1,_⟩;exact Or.inr h2;exact Or.inl h1
  have g:t≠v:=fun h=>by
   rw [h] at p;rcases _yI.mp (p.symm.trans q) with ⟨_,h2⟩ | ⟨h1,_⟩;exact kc h2;exact kb h1
  have j:t≠u:=fun h=>by
   rw [h] at p;rcases _yI.mp (p.symm.trans x) with ⟨h1,_⟩ | ⟨h1,_⟩;exact m h1;exact kb h1
  have i:v≠u:=fun h=>by
   rw [h] at q;rcases _yI.mp (q.symm.trans x) with ⟨h1,_⟩ | ⟨_,h2⟩;exact m h1;exact kc h2.symm
  have k4:G.qa a={t,v} :=
   (_eSC (by intro e he;rcases (by simpa using he:e=t\/e=v) with rfl | rfl;exact k0;exact k6)
    (by rw [_cP g,kh])).symm
  have k7:G.qa b={t,u} :=
   (_eSC (by intro e he;rcases (by simpa using he:e=t\/e=u) with rfl | rfl;exact k3;exact k8)
    (by rw [_cP j,kj])).symm
  have k9:G.qa c={v,u} :=
   (_eSC (by intro e he;rcases (by simpa using he:e=v\/e=u) with rfl | rfl;exact k2;exact k5)
    (by rw [_cP i,hc2])).symm
  have y:G.qc ({a,b,c}:Finset V)=∅:=by
   ext e;simp only [qd,_nMe,iff_false]
   have ka:∀ w∈({a,b,c}:Finset V),e∈G.qa w ->
     (G.ends e).1∈({a,b,c}:Finset V)/\(G.ends e).2∈({a,b,c}:Finset V):=by
    intro w hw l
    rcases (by simpa using hw:w=a\/w=b\/w=c) with rfl | rfl | rfl
    .
     rw [k4] at l;rcases (by simpa using l:e=t\/e=v) with rfl | rfl
     . rcases _yI.mp p with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2]
     . rcases _yI.mp q with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2]
    .
     rw [k7] at l;rcases (by simpa using l:e=t\/e=u) with rfl | rfl
     . rcases _yI.mp p with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2]
     . rcases _yI.mp x with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2]
    .
     rw [k9] at l;rcases (by simpa using l:e=v\/e=u) with rfl | rfl
     . rcases _yI.mp q with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2]
     . rcases _yI.mp x with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2]
   rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
   . exact h2 (ka _ h1 ((qb _ _ _).mpr (Or.inl rfl))).2
   . exact h1 (ka _ h2 ((qb _ _ _).mpr (Or.inr rfl))).1
  have kn:=kp {a,b,c} ⟨a,by simp⟩ ⟨r,by simp [har.symm,hbr.symm,hcr.symm]⟩
  rw [y,_cE] at kn;omega
lemma qa5 (S:Finset (Finset (Fin 13)))
  {G:qe V E} (v1:G.zs) (ky:G.jr) (v2:G.qj)
  (kz:(G.qr).card=1) (c_target:Fin 13)
  (kx:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G0:qe W F) (e0:F) (c_h:Fin 13),
   G0.q4->G0.qj->G0.z4 e0 ->
   ∃ (col0:F->Fin 13) (c₁ c2:Fin 13),G0.zd S e0 c_h col0 c₁ c2) :
  ∃ (col:E->Fin 13) (v0:V->Fin 13),G.q0 S col v0/\∀ v,v0 v=c_target:=by
 obtain ⟨p,i⟩:=_c1.mp kz
 have kr:(G.qa p).card=2:=by
  have:p∈G.qr:=by rw [i];simp
  exact (_mF.mp this).2
 have kc:∀ w:V,w≠p->(G.qa w).card=3:=fun w hw=>by
  rcases v1 w with h2 | h3
  .
   exfalso
   have:w∈G.qr:=_mF.mpr ⟨_mU w,h2⟩
   rw [i] at this;exact hw (_mS.mp this)
  . exact h3
 obtain ⟨e₁,e₂,km,r⟩:=_c2.mp kr
 have kh:e₁∈G.qa p:=by rw [r];simp
 have kf:e₂∈G.qa p:=by rw [r];simp
 have g:=za kh;have c:=za kf;set x:=G.q3 e₁ p;set y:=G.q3 e₂ p;have k1:x≠p:=g.2.1;have k2:y≠p:=c.2.1
 have kb:x≠y:=fun h=>km (ky e₁ e₂ (by rw [g.2.2.2,c.2.2.2,h]))
 have k:∀ w:V,e₁∈G.qa w->w=p\/w=x:=fun w hw=>by
  rcases (qb _ _ _).mp hw with h | h <;> rcases _yI.mp g.2.2.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
   [exact Or.inl (h.symm.trans ha);exact Or.inr (h.symm.trans ha);
   exact Or.inr (h.symm.trans hb);exact Or.inl (h.symm.trans hb)]
 have l:∀ w:V,e₂∈G.qa w->w=p\/w=y:=fun w hw=>by
  rcases (qb _ _ _).mp hw with h | h <;> rcases _yI.mp c.2.2.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
   [exact Or.inl (h.symm.trans ha);exact Or.inr (h.symm.trans ha);
   exact Or.inr (h.symm.trans hb);exact Or.inl (h.symm.trans hb)]
 let G0:qe {w:V // w≠p} (Option {e:E // e≠e₁/\e≠e₂}) :=
  {
   ends e':=match e' with
    | none=>(⟨x,k1⟩,⟨y,k2⟩)
    | some ⟨e,h1,h2⟩ =>
     have ks:(G.ends e).1≠p:=fun h=>by
      have:e∈G.qa p:=(qb _ _ _).mpr (Or.inl h)
      rw [r] at this;simp [h1,h2] at this
     have kw:(G.ends e).2≠p:=fun h=>by
      have:e∈G.qa p:=(qb _ _ _).mpr (Or.inr h)
      rw [r] at this;simp [h1,h2] at this
     (⟨(G.ends e).1,ks⟩,⟨(G.ends e).2,kw⟩)
   loopless e':=by
    rcases e' with _ | ⟨e,h1,h2⟩
    . intro h;exact kb (_cA Subtype.val h)
    . intro h;exact G.loopless e (_cA Subtype.val h) }
 have k4:G0.q4:=by
  intro ⟨w,hwn⟩;rw [← kc w hwn]
  let f:Option {e:E // e≠e₁/\e≠e₂}->E:=fun e' =>
   match e' with | none=>if w=x then e₁ else e₂ | some e=>e.1
  refine _cB (fun e' _=>f e') ?_ ?_ ?_
  .
   intro e' he'
   rcases e' with _ | ⟨e,h1,h2⟩
   .
    rw [qb] at he';dsimp only [G0,f] at he' ⊢
    rcases he' with h | h
    .
     have o:w=x:=(_cA Subtype.val h).symm;rw [if_pos o,o];exact g.1
    .
     have n:w=y:=(_cA Subtype.val h).symm;rw [if_neg (n▸kb.symm),n];exact c.1
   .
    rw [qb] at he' ⊢;dsimp only [G0,f] at he' ⊢
    rcases he' with h | h;exact Or.inl (_cA Subtype.val h);exact Or.inr (_cA Subtype.val h)
  .
   intro a _ b _ hab
   rcases a with _ | ⟨ea,ha1,ha2⟩ <;> rcases b with _ | ⟨eb,hb1,hb2⟩
   . rfl
   . exfalso;dsimp only [f] at hab;split_ifs at hab <;> [exact hb1 hab.symm;exact hb2 hab.symm]
   . exfalso;dsimp only [f] at hab;split_ifs at hab <;> [exact ha1 hab;exact ha2 hab]
   . exact _cA some (_sE hab)
  .
   intro e he
   by_cases h1:e=e₁
   .
    subst h1;have o:w=x:=(k w he).resolve_left hwn
    exact ⟨none,(qb _ _ _).mpr (Or.inl (_sE o.symm)),by simp [f,o]⟩
   by_cases h2:e=e₂
   .
    subst h2;have n:w=y:=(l w he).resolve_left hwn
    exact ⟨none,(qb _ _ _).mpr (Or.inr (_sE n.symm)),by simp [f,n,kb.symm]⟩
   refine ⟨some ⟨e,h1,h2⟩,?_,rfl⟩
   rw [qb] at he ⊢
   rcases he with h | h;exact Or.inl (_sE h);exact Or.inr (_sE h)
 have k9:G0.qj:=by
  intro A' hA' kq;let x':{w:V // w≠p}:=⟨x,k1⟩;let y':{w:V // w≠p}:=⟨y,k2⟩;let A:Finset V:=A'.image Subtype.val;let U:Finset V:=if x'∈A' then insert p A else A
  have q:∀ w:{w:V // w≠p},w.1∈U↔w∈A':=fun w=>by
   dsimp only [U,A];split_ifs <;> simp [w.2]
  have k0:p∈U↔x'∈A':=by
   dsimp only [U,A];split_ifs with h
   . simp [h]
   . simp only [h,iff_false,_mG];rintro ⟨w,_,hw⟩;exact w.2 hw
  have ko:x∈U↔x'∈A':=q x';have ka:y∈U↔y'∈A':=q y'
  have k7:e₁∉G.qc U:=by
   rw [qd];rcases _yI.mp g.2.2.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] <;>
    simp [k0,ko]
  have u:e₂∈G.qc U↔none∈G0.qc A':=by
   rw [qd,qd]
   have kp:((G0.ends none).1∈A'/\(G0.ends none).2∉A' \/
     (G0.ends none).1∉A'/\(G0.ends none).2∈A') ↔
     (x'∈A'/\y'∉A'\/x'∉A'/\y'∈A'):=Iff.rfl
   rw [kp]
   rcases _yI.mp c.2.2.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩
   . rw [ha,hb];simp only [k0,ka]
   .
    rw [ha,hb];simp only [k0,ka]
    by_cases ku:x'∈A' <;> by_cases kv:y'∈A' <;> simp [ku,kv]
  have kn:U.Nonempty:=let ⟨w,hw⟩:=hA';⟨w.1,(q w).mpr hw⟩;have kj:Uᶜ.Nonempty:=let ⟨w,hw⟩:=kq;⟨w.1,_mC.mpr (mt (q w).mp (_mC.mp hw))⟩
  have k5:(G0.qc A').card=(G.qc U).card:=by
   let f:Option {e:E // e≠e₁/\e≠e₂}->E:=fun e'=>match e' with | none=>e₂ | some e=>e.1
   refine _cB (fun e' _=>f e') ?_ ?_ ?_
   .
    intro e' he';rcases e' with _ | ⟨e,h1,h2⟩
    . exact u.mpr he'
    .
     rw [qd] at he' ⊢;have ke:=q ((G0.ends (some ⟨e,h1,h2⟩)).1);have k8:=q ((G0.ends (some ⟨e,h1,h2⟩)).2);dsimp only [G0,f] at ke k8 ⊢;rw [ke,k8];exact he'
   .
    intro a _ b _ hab
    rcases a with _ | ⟨ea,ha1,ha2⟩ <;> rcases b with _ | ⟨eb,hb1,hb2⟩
    . rfl
    . exact False.elim (hb2 hab.symm)
    . exact False.elim (ha2 hab)
    . exact _cA some (_sE hab)
   .
    intro e he
    by_cases h1:e=e₁;· exact False.elim (k7 (h1▸he))
    by_cases h2:e=e₂;· subst h2;exact ⟨none,u.mp he,rfl⟩
    refine ⟨some ⟨e,h1,h2⟩,?_,rfl⟩
    rw [qd] at he ⊢;have ke:=q ((G0.ends (some ⟨e,h1,h2⟩)).1);have k8:=q ((G0.ends (some ⟨e,h1,h2⟩)).2);dsimp only [G0] at ke k8;rwa [← ke,← k8]
  rw [k5];exact v2 U kn kj
 have k6:G0.z4 none:=by
  intro f₁ f₂ h1 h2 kl
  rcases f₁ with _ | ⟨e1',ha1,ha2⟩;· exact False.elim (h1 rfl)
  rcases f₂ with _ | ⟨e2',hb1,hb2⟩;· exact False.elim (h2 rfl)
  apply _cA some;apply _sE;apply ky e1' e2';dsimp only [G0] at kl
  rcases _yI.mp kl with ⟨hA,hB⟩ | ⟨hA,hB⟩
  . exact _yI.mpr (Or.inl ⟨_cA Subtype.val hA,_cA Subtype.val hB⟩)
  . exact _yI.mpr (Or.inr ⟨_cA Subtype.val hA,_cA Subtype.val hB⟩)
 obtain ⟨col0,c₁,c2,kg,kk,ki,kd⟩ :=
  kx G0 none c_target k4 k9 k6
 let col:E->Fin 13:=fun e =>
  if h1:e=e₁ then c₁ else if h2:e=e₂ then c2 else col0 (some ⟨e,h1,h2⟩)
 have j:col e₁=c₁:=by simp [col]
 have m:col e₂=c2:=by simp [col,km.symm]
 have t:∀ (e:E) (h1:e≠e₁) (h2:e≠e₂),col e=col0 (some ⟨e,h1,h2⟩):=fun e h1 h2=>by
  simp [col,h1,h2]
 refine ⟨col,fun _=>c_target,fun w=>?_,fun _=>rfl⟩
 by_cases hvs:w=p
 .
  subst hvs
  refine ⟨fun h3=>absurd kr (by omega),fun _=>?_⟩
  rw [r,_iI,_iS,j,m]
  have kt:({c_target,c₁,c2}:Finset (Fin 13))={c₁,c2,c_target}:=by
   ext z;simp only [_mI,_mS];tauto
  rw [kt];exact kd
 .
  refine ⟨fun _=>?_,fun h2=>absurd (kc w hvs) (by omega)⟩
  by_cases o:w=x
  .
   subst o
   have k3:(G.qa x).image col=insert c₁ (((G0.qa ⟨x,k1⟩).erase none).image col0):=by
    ext z;simp only [_mG,_mI,_mE,qb];constructor
    .
     rintro ⟨e,he,rfl⟩
     by_cases h1:e=e₁;· subst h1;exact Or.inl j
     by_cases h2:e=e₂;· exfalso;subst h2;rcases l x ((qb _ _ _).mpr he) with h | h;exact k1 h;exact kb h
     right;refine ⟨some ⟨e,h1,h2⟩,⟨by simp,?_⟩,(t e h1 h2).symm⟩
     rcases he with h | h;exact Or.inl (_sE h);exact Or.inr (_sE h)
    .
     rintro (rfl | ⟨e',⟨hne,he'⟩,rfl⟩)
     . exact ⟨e₁,(qb _ _ _).mp g.1,j⟩
     .
      rcases e' with _ | ⟨e,h1,h2⟩;· exact False.elim (hne rfl)
      refine ⟨e,?_,t e h1 h2⟩
      rcases he' with h | h;exact Or.inl (_cA Subtype.val h);exact Or.inr (_cA Subtype.val h)
   rw [k3];exact kk
  .
   by_cases n:w=y
   .
    subst n
    have k3:(G.qa y).image col=insert c2 (((G0.qa ⟨y,k2⟩).erase none).image col0):=by
     ext z;simp only [_mG,_mI,_mE,qb];constructor
     .
      rintro ⟨e,he,rfl⟩
      by_cases h1:e=e₁;· exfalso;subst h1;rcases k y ((qb _ _ _).mpr he) with h | h;exact k2 h;exact kb h.symm
      by_cases h2:e=e₂;· subst h2;exact Or.inl m
      right;refine ⟨some ⟨e,h1,h2⟩,⟨by simp,?_⟩,(t e h1 h2).symm⟩
      rcases he with h | h;exact Or.inl (_sE h);exact Or.inr (_sE h)
     .
      rintro (rfl | ⟨e',⟨hne,he'⟩,rfl⟩)
      . exact ⟨e₂,(qb _ _ _).mp c.1,m⟩
      .
       rcases e' with _ | ⟨e,h1,h2⟩;· exact False.elim (hne rfl)
       refine ⟨e,?_,t e h1 h2⟩
       rcases he' with h | h;exact Or.inl (_cA Subtype.val h);exact Or.inr (_cA Subtype.val h)
    rw [k3];exact ki
   .
    have k3:(G.qa w).image col=(G0.qa ⟨w,hvs⟩).image col0:=by
     ext z;simp only [_mG,qb];constructor
     .
      rintro ⟨e,he,rfl⟩
      by_cases h1:e=e₁;· exfalso;subst h1;rcases k w ((qb _ _ _).mpr he) with h | h;exact hvs h;exact o h
      by_cases h2:e=e₂;· exfalso;subst h2;rcases l w ((qb _ _ _).mpr he) with h | h;exact hvs h;exact n h
      refine ⟨some ⟨e,h1,h2⟩,?_,(t e h1 h2).symm⟩
      rcases he with h | h;exact Or.inl (_sE h);exact Or.inr (_sE h)
     .
      rintro ⟨e',he',rfl⟩
      rcases e' with _ | ⟨e,h1,h2⟩
      . dsimp only [G0] at he';rcases he' with h | h;exact False.elim (o (_cA Subtype.val h).symm);exact False.elim (n (_cA Subtype.val h).symm)
      .
       refine ⟨e,?_,t e h1 h2⟩
       rcases he' with h | h;exact Or.inl (_cA Subtype.val h);exact Or.inr (_cA Subtype.val h)
    rw [k3];exact kg ⟨w,hvs⟩ (fun h=>o (_cA Subtype.val h)) (fun h=>n (_cA Subtype.val h))
theorem qbh (S:Finset (Finset (Fin 13)))
  (ke:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (H:qe W F),H.q4->H.qj->∀ (e0:F) (kg:Fin 13),
   ∃ col:F->Fin 13,H.zp S col/\col e0=kg)
  (kf:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G0:qe W F) (e0:F) (c_h:Fin 13),
   G0.q4->G0.qj->G0.z4 e0 ->
   ∃ (col0:F->Fin 13) (c₁ c2:Fin 13),G0.zd S e0 c_h col0 c₁ c2) :
  ∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G:qe W F),G.zs->G.jr->G.qj ->
   ∀ (r:W),r∈G.qr->∀ (c_target:Fin 13),
   ∃ (col:F->Fin 13) (kd:W->Fin 13),G.q0 S col kd/\kd r=c_target:=by
 suffices h:∀ k:ℕ,∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G:qe W F),(G.qr).card=k ->
   G.zs->G.jr->G.qj ->
   ∀ (r:W),r∈G.qr->∀ (c_target:Fin 13),
   ∃ (col:F->Fin 13) (kd:W->Fin 13),G.q0 S col kd/\kd r=c_target by
  intro W F _ _ _ _ G hd hs h2 r hr kg;exact h _ G rfl hd hs h2 r hr kg
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
  intro W F _ _ _ _ G hk x j q r hr c_target
  have ka:1 ≤ k:=by have:=_cPs.mpr ⟨r,hr⟩;omega
  by_cases hk1:k=1
  .
   obtain ⟨col,kd,k8,k7⟩ :=
    qa5 S x j q (by omega) c_target kf
   exact ⟨col,kd,k8,k7 r⟩
  .
   by_cases hk2:k=2
   .
    have u:(G.qr.erase r).card=1:=by rw [_cEr hr];omega
    obtain ⟨b,k2⟩:=_c1.mp u
    have l:b∈G.qr.erase r:=by rw [k2];simp
    obtain ⟨y,hb⟩:=_mE.mp l;have kc:(G.qa r).card=2:=(_mF.mp hr).2;have k3:(G.qa b).card=2:=(_mF.mp hb).2;obtain ⟨hdeg',hcard'⟩:=qaf x y.symm hr hb
    have hcubic':(G.ju r b y.symm).q4:=fun v=>by
     rcases hdeg' v with h2 | h3
     .
      exfalso;have k9:v∈(G.ju r b y.symm).qr:=_mF.mpr ⟨_mU v,h2⟩
      have:=_cPs.mpr ⟨v,k9⟩;omega
     . exact h3
    have h2ec':=qae q y.symm;obtain ⟨col',hcol',k6⟩:=ke _ hcubic' h2ec' none c_target
    refine ⟨_,_,xd y.symm kc k3 (hcol'.toHalfEdge hcubic'),?_⟩
    simp [k6]
   .
    by_cases hk3:k=3
    .
     have u:(G.qr.erase r).card=2:=by rw [_cEr hr];omega
     obtain ⟨a,b,e,i⟩:=_c2.mp u
     have k1:a∈G.qr.erase r:=by rw [i];simp
     have l:b∈G.qr.erase r:=by rw [i];simp
     obtain ⟨n,ha⟩:=_mE.mp k1;obtain ⟨y,hb⟩:=_mE.mp l
     have hD:G.qr={r,a,b}:=by
      rw [← _inE hr,i]
     have hcub':=qe9 x n.symm y.symm e hD;have h2ec':=qc4 q r a b;obtain ⟨col',hcol',h0⟩:=ke (G.qan r a b) hcub' h2ec' (Sum.inl 0) c_target;let col:F->Fin 13:=fun f=>col' (Sum.inr f)
     let kd:W->Fin 13:=fun w =>
      if w=r then col' (Sum.inl 0) else if w=a then col' (Sum.inl 1) else col' (Sum.inl 2)
     refine ⟨col,kd,fun w=>?_,by simp [kd,h0]⟩
     have c:=qbi G n.symm y.symm e w;have p:((G.qan r a b).qa (some w)).image col'∈S:=hcol' (some w)
     have t:((G.qa w).image Sum.inr).image col'=(G.qa w).image col:=by
      rw [_iM];rfl
     have g:(G.qa w).card=2↔w=r\/w=a\/w=b:=by
      have:w∈G.qr↔w=r\/w=a\/w=b:=by rw [hD];simp
      simpa [qr] using this
     constructor
     .
      intro hw3
      have m:¬ (w=r\/w=a\/w=b):=fun h=>by have:=g.mpr h;omega
      push Not at m;rw [c,if_neg m.1,if_neg m.2.1,if_neg m.2.2,_eU,t] at p;exact p
     .
      intro hw2
      rcases g.mp hw2 with rfl | rfl | rfl
      .
       rw [c,if_pos rfl,_iU,_iS,t,_sU] at p;simpa [kd] using p
      .
       rw [c,if_neg n,if_pos rfl,_iU,_iS,t,_sU] at p;simpa [kd,n] using p
      .
       rw [c,if_neg y,if_neg e.symm,if_pos rfl,_iU,_iS,t,_sU] at p;simpa [kd,y,e.symm] using p
    .
     obtain ⟨a,b,ha,hb,n,y,e,o⟩ :=
      qbd q hr (by omega)
     have kb:(G.qa a).card=2:=(_mF.mp ha).2;have k3:(G.qa b).card=2:=(_mF.mp hb).2;obtain ⟨hdeg',hcard'⟩:=qaf x e ha hb;have hsimp':=qdz j e o;have h2ec':=qae q e
     have hr':r∈(G.ju a b e).qr:=by
      simp only [qr,_mF,_mU,true_and]
      rw [jd e r,if_neg (by tauto)]
      simpa using (_mF.mp hr).2
     obtain ⟨col',hcol',hvalid',hroot'⟩:=ih (k - 2) (by omega) _ (by omega) hdeg' hsimp' h2ec' r hr' c_target
     refine ⟨_,_,xd e kb k3 hvalid',?_⟩
     simp [n.symm,y.symm,hroot']
def xm (G:qe V E) (r:V):Prop :=
 G.jr/\G.jj/\(G.qa r).card=2/\∀ v:V,v≠r->(G.qa v).card=3
def induce (G:qe V E) (S:Finset V) :
  qe {w:V // w∈S} {e:E // (G.ends e).1∈S/\(G.ends e).2∈S} where
 ends e:=(⟨(G.ends e.1).1,e.2.1⟩,⟨(G.ends e.1).2,e.2.2⟩)
 loopless e h:=G.loopless e.1 (_cA Subtype.val h)
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma qb0 {G:qe V E} (p:G.jr) (S:Finset V) :
  (G.induce S).jr:=by
 intro e₁ e₂ h;apply _sE;apply p
 rcases _yI.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
 . exact _yI.mpr (Or.inl ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
 . exact _yI.mpr (Or.inr ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
lemma qad {S:Finset V} (r:Sᶜ.Nonempty) :
  Fintype.card {w:V // w∈S} < Fintype.card V:=by
 rw [Fintype.card_subtype,← _cUn]
 have p:(Finset.univ.filter fun x:V=>x∈S)=S:=by ext x;simp
 rw [p];obtain ⟨w,hw⟩:=r;rw [_mC] at hw
 exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
  ⟨_sUn _,fun q=>hw (by rw [q];exact _mU w)⟩)
omit [Fintype V] in
lemma qcb (G:qe V E) (S:Finset V) (w:{w:V // w∈S}) :
  ((G.induce S).qa w).image Subtype.val =
   (G.qa w.1).filter fun e=>(G.ends e).1∈S/\(G.ends e).2∈S:=by
 ext e;simp only [_mG,_mF,qb];constructor
 .
  rintro ⟨⟨e',h1,h2⟩,he',rfl⟩
  refine ⟨?_,h1,h2⟩
  rcases he' with h | h
  . exact Or.inl (_cA Subtype.val h)
  . exact Or.inr (_cA Subtype.val h)
 .
  rintro ⟨he,h1,h2⟩
  refine ⟨⟨e,h1,h2⟩,?_,rfl⟩
  rcases he with h | h
  . exact Or.inl (_sE h)
  . exact Or.inr (_sE h)
omit [Fintype V] in
lemma zg (G:qe V E) (S:Finset V) (w:{w:V // w∈S}) :
  ((G.induce S).qa w).image Subtype.val=(G.qa w.1) \ (G.qc S):=by
 rw [qcb];ext e;simp only [_mF,_mSd,qb,qd];constructor
 .
  rintro ⟨he,h1,h2⟩
  exact ⟨he,fun r=>by rcases r with ⟨_,hn⟩ | ⟨hn,_⟩;exact hn h2;exact hn h1⟩
 .
  rintro ⟨he,p⟩
  refine ⟨he,?_⟩
  rcases he with h1 | h2
  .
   have hm1:(G.ends e).1∈S:=h1▸w.2
   exact ⟨hm1,by by_contra q;exact p (Or.inl ⟨hm1,q⟩)⟩
  .
   have q:(G.ends e).2∈S:=h2▸w.2
   exact ⟨by by_contra hm1;exact p (Or.inr ⟨hm1,q⟩),q⟩
omit [Fintype V] in
lemma zf (G:qe V E) (S:Finset V) (w:{w:V // w∈S}) :
  ((G.induce S).qa w).card + ((G.qa w.1)∩(G.qc S)).card =
   (G.qa w.1).card:=by
 have p:Function.Injective (Subtype.val:{e:E // (G.ends e).1∈S/\(G.ends e).2∈S}->E) :=
  Subtype.val_injective
 rw [← _cIi _ p,zg];exact _cSa (G.qa w.1) (G.qc S)
lemma z2 {G:qe V E} (kh:G.jr) (kg:G.jj)
  {S:Finset V} {b:E} (kd:G.qc S={b})
  {u:V} (hu:u∈S) (kf:b∈G.qa u)
  (ke:∀ w∈S,(G.qa w).card=3) :
  (G.induce S).xm ⟨u,hu⟩:=by
 have o:b∈G.qc S:=by rw [kd];simp
 have r:∀ w∈S,b∈G.qa w->w=u:=fun w hw k1=>by
  rcases (qd _ _ _).mp o with ⟨h1,h2⟩ | ⟨h1,h2⟩
  .
   rcases (qb _ _ _).mp kf with ha | ha
   .
    rcases (qb _ _ _).mp k1 with hb | hb
    . exact hb.symm.trans ha
    . exact False.elim (h2 (hb▸hw))
   . exact False.elim (h2 (ha▸hu))
  .
   rcases (qb _ _ _).mp kf with ha | ha
   . exact False.elim (h1 (ha▸hu))
   .
    rcases (qb _ _ _).mp k1 with hb | hb
    . exact False.elim (h1 (hb▸hw))
    . exact hb.symm.trans ha
 have k:(G.induce S).jj:=by
  intro A hA k7;let A0:Finset V:=A.image Subtype.val;let B0:Finset V:=S \ A0
  have t:A0 ⊆ S:=fun w hw=>by obtain ⟨x,_,rfl⟩:=_mG.mp hw;exact x.2
  have m:A0.Nonempty:=let ⟨x,hx⟩:=hA;⟨x.1,_mG.mpr ⟨x,hx,rfl⟩⟩
  have k0:B0.Nonempty:=by
   obtain ⟨x,hx⟩:=k7;rw [_mC] at hx
   refine ⟨x.1,_mSd.mpr ⟨x.2,fun hm=>hx ?_⟩⟩
   obtain ⟨y,hy,k5⟩:=_mG.mp hm;exact _sE k5▸hy
  have p:∀ w:{w:V // w∈S},w.1∈A0↔w∈A:=fun w=>by
   simp only [A0,_mG];constructor
   . rintro ⟨y,hy,k6⟩;exact _sE k6▸hy
   . intro hw;exact ⟨w,hw,rfl⟩
  have a:∀ T:Finset V,T ⊆ S->u∉T->G.qc T ⊆ ((G.induce S).qc A).image Subtype.val ->
    T.Nonempty->Tᶜ.Nonempty->1 ≤ ((G.induce S).qc A).card:=fun T _ _ k4 hT k9=>by
   have ka:=kg T hT k9
   calc 1 ≤ (G.qc T).card:=ka
    _ ≤ (((G.induce S).qc A).image Subtype.val).card:=_cL k4
    _ ≤ ((G.induce S).qc A).card:=_cIl
  by_cases j:u∈A0
  .
   have n:u∉B0:=fun h=>(_mSd.mp h).2 j;have k2:B0ᶜ.Nonempty:=⟨u,_mC.mpr n⟩
   refine a B0 Finset.sdiff_subset n ?_ k0 k2
   intro e he
   have g:e≠b:=by
    intro heb;rw [heb] at he
    rcases (qd _ _ _).mp he with ⟨h1,_⟩ | ⟨_,h2⟩
    .
     have k8:(G.ends b).1∈S:=(_mSd.mp h1).1;exact n (r _ k8 ((qb _ _ _).mpr (Or.inl rfl))▸h1)
    .
     have kb:(G.ends b).2∈S:=(_mSd.mp h2).1;exact n (r _ kb ((qb _ _ _).mpr (Or.inr rfl))▸h2)
   have q:e∉G.qc S:=by rw [kd,_mS];exact g
   have v:(G.ends e).1∈S/\(G.ends e).2∈S:=by
    rcases (qd _ _ _).mp he with ⟨h1,_⟩ | ⟨_,h2⟩
    .
     have hm1:(G.ends e).1∈S:=(_mSd.mp h1).1
     exact ⟨hm1,by by_contra f;exact q ((qd _ _ _).mpr (Or.inl ⟨hm1,f⟩))⟩
    .
     have f:(G.ends e).2∈S:=(_mSd.mp h2).1
     exact ⟨by by_contra hm1;exact q ((qd _ _ _).mpr (Or.inr ⟨hm1,f⟩)),f⟩
   refine _mG.mpr ⟨⟨e,v⟩,(qd _ _ _).mpr ?_,rfl⟩
   rcases (qd _ _ _).mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
   .
    right;refine ⟨fun hm=>(_mSd.mp h1).2 ((p _).mpr hm),
     (p ⟨(G.ends e).2,v.2⟩).mp ?_⟩
    by_contra l;exact h2 (_mSd.mpr ⟨v.2,l⟩)
   .
    left;refine ⟨(p ⟨(G.ends e).1,v.1⟩).mp ?_,
     fun hm=>(_mSd.mp h2).2 ((p _).mpr hm)⟩
    by_contra l;exact h1 (_mSd.mpr ⟨v.1,l⟩)
  .
   have k3:A0ᶜ.Nonempty:=⟨u,_mC.mpr j⟩
   refine a A0 t j ?_ m k3
   intro e he
   have g:e≠b:=by
    intro heb;rw [heb] at he
    rcases (qd _ _ _).mp he with ⟨h1,_⟩ | ⟨_,h2⟩
    . exact j (r _ (t h1) ((qb _ _ _).mpr (Or.inl rfl))▸h1)
    . exact j (r _ (t h2) ((qb _ _ _).mpr (Or.inr rfl))▸h2)
   have q:e∉G.qc S:=by rw [kd,_mS];exact g
   have v:(G.ends e).1∈S/\(G.ends e).2∈S:=by
    rcases (qd _ _ _).mp he with ⟨h1,_⟩ | ⟨_,h2⟩
    .
     have hm1:(G.ends e).1∈S:=t h1
     exact ⟨hm1,by by_contra f;exact q ((qd _ _ _).mpr (Or.inl ⟨hm1,f⟩))⟩
    .
     have f:(G.ends e).2∈S:=t h2
     exact ⟨by by_contra hm1;exact q ((qd _ _ _).mpr (Or.inr ⟨hm1,f⟩)),f⟩
   refine _mG.mpr ⟨⟨e,v⟩,(qd _ _ _).mpr ?_,rfl⟩
   rcases (qd _ _ _).mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
   . left;exact ⟨(p ⟨(G.ends e).1,v.1⟩).mp h1,fun hm=>h2 ((p _).mpr hm)⟩
   . right;exact ⟨fun hm=>h1 ((p _).mpr hm),(p ⟨(G.ends e).2,v.2⟩).mp h2⟩
 refine ⟨qb0 kh S,k,?_,?_⟩
 .
  have i:=zf G S ⟨u,hu⟩
  have c:G.qa u∩G.qc S={b}:=by
   rw [kd];ext e;simp [kf]
  rw [c,_cS,ke u hu] at i;omega
 .
  intro ⟨w,hw⟩ hne;have kc:w≠u:=fun h=>hne (_sE h);have i:=zf G S ⟨w,hw⟩
  have c:G.qa w∩G.qc S=∅:=by
   rw [kd];ext e;simp only [_mN,_mS,_nMe,iff_false];rintro ⟨h1,rfl⟩;exact kc (r w hw h1)
  rw [c,_cE,ke w hw] at i;omega
theorem qbs (Bsys:Finset (Finset (Fin 13))) {G:qe V E}
  {S:Finset V} {b:E} (m:G.qc S={b})
  {u v:V} (hu:u∈S) (hv:v∈Sᶜ)
  (k0:b∈G.qa u) (o:b∈G.qa v)
  (k1:∀ w:{w:V // w∈S},w.1≠u->((G.induce S).qa w).card=3)
  (n:∀ w:{w:V // w∈Sᶜ},w.1≠v->((G.induce Sᶜ).qa w).card=3)
  (hu2:((G.induce S).qa ⟨u,hu⟩).card=2)
  (k4:((G.induce Sᶜ).qa ⟨v,hv⟩).card=2)
  {colL:{e:E // (G.ends e).1∈S/\(G.ends e).2∈S}->Fin 13}
  {hcolL:{w:V // w∈S}->Fin 13}
  (hL':(G.induce S).q0 Bsys colL hcolL)
  {colR:{e:E // (G.ends e).1∈Sᶜ/\(G.ends e).2∈Sᶜ}->Fin 13}
  {hcolR:{w:V // w∈Sᶜ}->Fin 13}
  (hR':(G.induce Sᶜ).q0 Bsys colR hcolR)
  (c_target:Fin 13)
  (k3:hcolL ⟨u,hu⟩=c_target) (k2:hcolR ⟨v,hv⟩=c_target) :
  ∃ col:E->Fin 13,G.zp Bsys col/\col b=c_target:=by
 let colL':=colL;let colR':=colR
 have r:b∈G.qc S:=by rw [m];simp
 have c:∀ w∈S,b∈G.qa w->w=u:=fun w hw h=>by
  rcases (qd _ _ _).mp r with ⟨h1,h2⟩ | ⟨h1,h2⟩
  .
   rcases (qb _ _ _).mp k0 with ha | ha
   . rcases (qb _ _ _).mp h with hb | hb;exact hb.symm.trans ha;exact False.elim (h2 (hb▸hw))
   . exact False.elim (h2 (ha▸hu))
  .
   rcases (qb _ _ _).mp k0 with ha | ha
   . exact False.elim (h1 (ha▸hu))
   . rcases (qb _ _ _).mp h with hb | hb;exact False.elim (h1 (hb▸hw));exact hb.symm.trans ha
 have f:∀ w∈Sᶜ,b∈G.qa w->w=v:=fun w hw h=>by
  have hb_cut':b∈G.qc Sᶜ:=by rw [qp];exact r
  rcases (qd _ _ _).mp hb_cut' with ⟨h1,h2⟩ | ⟨h1,h2⟩
  .
   rcases (qb _ _ _).mp o with ha | ha
   . rcases (qb _ _ _).mp h with hb | hb;exact hb.symm.trans ha;exact False.elim (h2 (hb▸hw))
   . exact False.elim (h2 (ha▸hv))
  .
   rcases (qb _ _ _).mp o with ha | ha
   . exact False.elim (h1 (ha▸hv))
   . rcases (qb _ _ _).mp h with hb | hb;exact False.elim (h1 (hb▸hw));exact hb.symm.trans ha
 let col:E->Fin 13:=fun e =>
  if h1:(G.ends e).1∈S/\(G.ends e).2∈S then colL' ⟨e,h1⟩
  else if h2:(G.ends e).1∈Sᶜ/\(G.ends e).2∈Sᶜ then colR' ⟨e,h2⟩
  else c_target
 have y:col b=c_target:=by
  have i:¬((G.ends b).1∈S/\(G.ends b).2∈S):=fun ⟨h1,h2⟩=>by
   rcases (qd _ _ _).mp r with ⟨_,hn⟩ | ⟨hn,_⟩;exact hn h2;exact hn h1
  have l:¬((G.ends b).1∈Sᶜ/\(G.ends b).2∈Sᶜ):=fun ⟨h1,h2⟩=>by
   rw [_mC] at h1 h2
   rcases (qd _ _ _).mp r with ⟨ha,_⟩ | ⟨_,ha⟩;exact h1 ha;exact h2 ha
  dsimp only [col];rw [dif_neg i,dif_neg l]
 refine ⟨col,fun w=>?_,y⟩
 by_cases a:w∈S
 .
  have x:G.qa w =
    ((G.induce S).qa ⟨w,a⟩).image Subtype.val∪(G.qa w∩G.qc S):=by
   rw [zg];exact (_sUI _ _).symm
  have q:(((G.induce S).qa ⟨w,a⟩).image Subtype.val).image col =
    ((G.induce S).qa ⟨w,a⟩).image colL':=by
   ext z;simp only [_mG];constructor
   .
    rintro ⟨e,⟨⟨e',h1,h2⟩,he',rfl⟩,rfl⟩
    exact ⟨⟨e',h1,h2⟩,he',by simp [col,h1,h2]⟩
   .
    rintro ⟨⟨e',h1,h2⟩,he',rfl⟩
    exact ⟨e',⟨⟨e',h1,h2⟩,he',rfl⟩,by simp [col,h1,h2]⟩
  by_cases k:w=u
  .
   subst w
   have p:G.qa u∩G.qc S={b}:=by rw [m];ext e;simp [k0]
   rw [x,p,_iU,q,_iS,_uS,y];have g:=(hL' ⟨u,a⟩).2 hu2;simpa [colL',k3] using g
  .
   have p:G.qa w∩G.qc S=∅:=by
    rw [m];ext e;simp only [_mN,_mS,_nMe,iff_false];rintro ⟨he,rfl⟩;exact k (c w a he)
   rw [x,p,_uE,q];exact (hL' ⟨w,a⟩).1 (k1 ⟨w,a⟩ k)
 .
  have t:w∈Sᶜ:=_mC.mpr a
  have hcut':G.qc Sᶜ={b}:=by rw [qp];exact m
  have x:G.qa w =
    ((G.induce Sᶜ).qa ⟨w,t⟩).image Subtype.val∪(G.qa w∩G.qc Sᶜ):=by
   rw [zg];exact (_sUI _ _).symm
  have q:(((G.induce Sᶜ).qa ⟨w,t⟩).image Subtype.val).image col =
    ((G.induce Sᶜ).qa ⟨w,t⟩).image colR':=by
   ext z;simp only [_mG];constructor
   .
    rintro ⟨e,⟨⟨e',h1,h2⟩,he',rfl⟩,rfl⟩;have i:¬((G.ends e').1∈S/\(G.ends e').2∈S):=fun ⟨ha,_⟩=>_mC.mp h1 ha
    exact ⟨⟨e',h1,h2⟩,he',by dsimp only [col];rw [dif_neg i,dif_pos ⟨h1,h2⟩]⟩
   .
    rintro ⟨⟨e',h1,h2⟩,he',rfl⟩;have i:¬((G.ends e').1∈S/\(G.ends e').2∈S):=fun ⟨ha,_⟩=>_mC.mp h1 ha
    exact ⟨e',⟨⟨e',h1,h2⟩,he',rfl⟩,by dsimp only [col];rw [dif_neg i,dif_pos ⟨h1,h2⟩]⟩
  by_cases j:w=v
  .
   subst w
   have p:G.qa v∩G.qc Sᶜ={b}:=by rw [hcut'];ext e;simp [o]
   rw [x,p,_iU,q,_iS,_uS,y];have g:=(hR' ⟨v,t⟩).2 k4;simpa [colR',k2] using g
  .
   have p:G.qa w∩G.qc Sᶜ=∅:=by
    rw [hcut'];ext e;simp only [_mN,_mS,_nMe,iff_false];rintro ⟨he,rfl⟩;exact j (f w t he)
   rw [x,p,_uE,q];exact (hR' ⟨w,t⟩).1 (n ⟨w,t⟩ j)
omit [Fintype V] in
theorem qaa (Bsys:Finset (Finset (Fin 13)))
  {H:qe V E} {r:V}
  {e₁ e₂:E} (kc:e₁≠e₂) (k2:H.qa r={e₁,e₂})
  {C1 C2:Finset V} (l:Disjoint C1 C2)
  (hr1:r∉C1) (hr2:r∉C2)
  (ka:∀ w:V,w=r\/w∈C1\/w∈C2)
  (k1:H.qc C1={e₁}) (k0:H.qc C2={e₂})
  {x₁ x₂:V} (k7:x₁∈C1) (k9:x₂∈C2)
  (n:e₁∈H.qa x₁) (o:e₂∈H.qa x₂)
  (ke:∀ w:{w:V // w∈C1},w.1≠x₁->((H.induce C1).qa w).card=3)
  (kd:∀ w:{w:V // w∈C2},w.1≠x₂->((H.induce C2).qa w).card=3)
  (k4:((H.induce C1).qa ⟨x₁,k7⟩).card=2)
  (k6:((H.induce C2).qa ⟨x₂,k9⟩).card=2)
  (m:∀ w:V,w≠r->(H.qa w).card=3)
  (c_target c₁ c2:Fin 13) (k8:({c_target,c₁,c2}:Finset (Fin 13))∈Bsys)
  {col1:{e:E // (H.ends e).1∈C1/\(H.ends e).2∈C1}->Fin 13}
  {hcol1:{w:V // w∈C1}->Fin 13}
  (h1:(H.induce C1).q0 Bsys col1 hcol1) (k3:hcol1 ⟨x₁,k7⟩=c₁)
  {col2:{e:E // (H.ends e).1∈C2/\(H.ends e).2∈C2}->Fin 13}
  {hcol2:{w:V // w∈C2}->Fin 13}
  (h2:(H.induce C2).q0 Bsys col2 hcol2) (k5:hcol2 ⟨x₂,k9⟩=c2) :
  ∃ (col:E->Fin 13) (kb:V->Fin 13),
   H.q0 Bsys col kb/\kb r=c_target:=by
 have q:e₁∈H.qc C1:=by rw [k1];simp
 have t:e₂∈H.qc C2:=by rw [k0];simp
 have f:∀ w∈C1,e₁∈H.qa w->w=x₁:=fun w hw i=>by
  rcases (qd _ _ _).mp q with ⟨ha,hb⟩ | ⟨ha,hb⟩
  .
   rcases (qb _ _ _).mp n with h | h
   . rcases (qb _ _ _).mp i with h' | h';exact h'.symm.trans h;exact False.elim (hb (h'▸hw))
   . exact False.elim (hb (h▸k7))
  .
   rcases (qb _ _ _).mp n with h | h
   . exact False.elim (ha (h▸k7))
   . rcases (qb _ _ _).mp i with h' | h';exact False.elim (ha (h'▸hw));exact h'.symm.trans h
 have c:∀ w∈C2,e₂∈H.qa w->w=x₂:=fun w hw i=>by
  rcases (qd _ _ _).mp t with ⟨ha,hb⟩ | ⟨ha,hb⟩
  .
   rcases (qb _ _ _).mp o with h | h
   . rcases (qb _ _ _).mp i with h' | h';exact h'.symm.trans h;exact False.elim (hb (h'▸hw))
   . exact False.elim (hb (h▸k9))
  .
   rcases (qb _ _ _).mp o with h | h
   . exact False.elim (ha (h▸k9))
   . rcases (qb _ _ _).mp i with h' | h';exact False.elim (ha (h'▸hw));exact h'.symm.trans h
 let col:E->Fin 13:=fun e =>
  if hc1:(H.ends e).1∈C1/\(H.ends e).2∈C1 then col1 ⟨e,hc1⟩
  else if hc2:(H.ends e).1∈C2/\(H.ends e).2∈C2 then col2 ⟨e,hc2⟩
  else if e=e₁ then c₁
  else c2
 have v:col e₁=c₁:=by
  have b:¬((H.ends e₁).1∈C1/\(H.ends e₁).2∈C1):=fun ⟨ha,hb⟩=>by
   rcases (qd _ _ _).mp q with ⟨_,hn⟩ | ⟨hn,_⟩;exact hn hb;exact hn ha
  have k:¬((H.ends e₁).1∈C2/\(H.ends e₁).2∈C2):=fun ⟨ha,hb⟩=>by
   rcases (qd _ _ _).mp q with ⟨hc,_⟩ | ⟨_,hc⟩
   . exact _dL.mp l hc ha
   . exact _dL.mp l hc hb
  simp [col,b,k]
 have x:col e₂=c2:=by
  have b:¬((H.ends e₂).1∈C1/\(H.ends e₂).2∈C1):=fun ⟨ha,hb⟩=>by
   rcases (qd _ _ _).mp t with ⟨hc,_⟩ | ⟨_,hc⟩
   . exact _dR.mp l hc ha
   . exact _dR.mp l hc hb
  have k:¬((H.ends e₂).1∈C2/\(H.ends e₂).2∈C2):=fun ⟨ha,hb⟩=>by
   rcases (qd _ _ _).mp t with ⟨_,hn⟩ | ⟨hn,_⟩;exact hn hb;exact hn ha
  simp [col,b,k,kc.symm]
 refine ⟨col,fun _=>c_target,fun w=>?_,rfl⟩
 rcases ka w with rfl | hw1 | hw2
 .
  refine ⟨fun h3=>?_,fun _=>?_⟩
  . rw [k2,_cP kc] at h3;omega
  .
   rw [k2,_iI,_iS,v,x];exact k8
 .
  have a:w≠r:=fun h=>hr1 (h▸hw1)
  refine ⟨fun _=>?_,fun h2=>absurd (m w a) (by omega)⟩
  have u:H.qa w =
    ((H.induce C1).qa ⟨w,hw1⟩).image Subtype.val∪(H.qa w∩H.qc C1):=by
   rw [zg];exact (_sUI _ _).symm
  have y:(((H.induce C1).qa ⟨w,hw1⟩).image Subtype.val).image col =
    ((H.induce C1).qa ⟨w,hw1⟩).image col1:=by
   ext z;simp only [_mG];constructor
   . rintro ⟨e,⟨⟨e',ha,hb⟩,he',rfl⟩,rfl⟩;exact ⟨⟨e',ha,hb⟩,he',by simp [col,ha,hb]⟩
   . rintro ⟨⟨e',ha,hb⟩,he',rfl⟩;exact ⟨e',⟨⟨e',ha,hb⟩,he',rfl⟩,by simp [col,ha,hb]⟩
  by_cases j:w=x₁
  .
   subst w
   have p:H.qa x₁∩H.qc C1={e₁}:=by rw [k1];ext e;simp [n]
   rw [u,p,_iU,y,_iS,_uS,v];have g:=(h1 ⟨x₁,hw1⟩).2 k4;rwa [k3] at g
  .
   have p:H.qa w∩H.qc C1=∅:=by
    rw [k1];ext e;simp only [_mN,_mS,_nMe,iff_false];rintro ⟨he,rfl⟩;exact j (f w hw1 he)
   rw [u,p,_uE,y];exact (h1 ⟨w,hw1⟩).1 (ke ⟨w,hw1⟩ j)
 .
  have a:w≠r:=fun h=>hr2 (h▸hw2)
  refine ⟨fun _=>?_,fun h2=>absurd (m w a) (by omega)⟩
  have u:H.qa w =
    ((H.induce C2).qa ⟨w,hw2⟩).image Subtype.val∪(H.qa w∩H.qc C2):=by
   rw [zg];exact (_sUI _ _).symm
  have y:(((H.induce C2).qa ⟨w,hw2⟩).image Subtype.val).image col =
    ((H.induce C2).qa ⟨w,hw2⟩).image col2:=by
   ext z;simp only [_mG];constructor
   .
    rintro ⟨e,⟨⟨e',ha,hb⟩,he',rfl⟩,rfl⟩;have b:¬((H.ends e').1∈C1/\(H.ends e').2∈C1):=fun ⟨hc,_⟩=>_dL.mp l hc ha
    exact ⟨⟨e',ha,hb⟩,he',by simp [col,b,ha,hb]⟩
   .
    rintro ⟨⟨e',ha,hb⟩,he',rfl⟩;have b:¬((H.ends e').1∈C1/\(H.ends e').2∈C1):=fun ⟨hc,_⟩=>_dL.mp l hc ha
    exact ⟨e',⟨⟨e',ha,hb⟩,he',rfl⟩,by simp [col,b,ha,hb]⟩
  by_cases j:w=x₂
  .
   subst w
   have p:H.qa x₂∩H.qc C2={e₂}:=by rw [k0];ext e;simp [o]
   rw [u,p,_iU,y,_iS,_uS,x];have g:=(h2 ⟨x₂,hw2⟩).2 k6;rwa [k5] at g
  .
   have p:H.qa w∩H.qc C2=∅:=by
    rw [k0];ext e;simp only [_mN,_mS,_nMe,iff_false];rintro ⟨he,rfl⟩;exact j (c w hw2 he)
   rw [u,p,_uE,y];exact (h2 ⟨w,hw2⟩).1 (kd ⟨w,hw2⟩ j)
def qai (H:qe V E) (u v:V):Prop :=
 ∀ S:Finset V,(H.qc S).card ≤ 1->(u∈S↔v∈S)
omit [Fintype V] [DecidableEq E] in
lemma qeb (H:qe V E) (u:V):qai H u u:=fun _ _=>Iff.rfl
noncomputable def z5 (H:qe V E) (r:V):Finset V :=
 by classical exact Finset.univ.filter fun v=>qai H r v
omit [DecidableEq E] in
lemma j6 {H:qe V E} {r v:V} :
  v∈z5 H r↔qai H r v:=by
 classical simp [z5]
omit [DecidableEq E] in
lemma x0 (H:qe V E) (r:V):r∈z5 H r :=
 j6.mpr (qeb H r)
omit [DecidableEq E] in
lemma j2 {H:qe V E} (kq:H.jj) (r:V)
  {e:E} (he:e∈H.qc (z5 H r)) :
  ∃! S:Finset V,r∈S/\H.qc S={e}:=by
 set B:=z5 H r
 have p:∀ S:Finset V,(H.qc S).card ≤ 1->r∈S->B ⊆ S:=fun S hS hr w hw =>
  (j6.mp hw S hS).mp hr
 have kg:∃ S:Finset V,r∈S/\H.qc S={e}:=by
  have k0:∀ u v:V,(G_ends:((H.ends e).1=u/\(H.ends e).2=v)\/((H.ends e).1=v/\(H.ends e).2=u)) ->
    u∈B->v∉B->∃ S:Finset V,r∈S/\H.qc S={e}:=by
   intro u v kn kk ko;have k:¬ qai H r v:=fun h=>ko (j6.mpr h);unfold qai at k;push Not at k;obtain ⟨S0,m,k2⟩:=k
   have kb:∃ S:Finset V,(H.qc S).card ≤ 1/\r∈S/\v∉S:=by
    rcases k2 with ⟨hr,hv⟩ | ⟨hr,hv⟩
    . exact ⟨S0,m,hr,hv⟩
    . exact ⟨S0ᶜ,by rwa [qp],_mC.mpr hr,by simp [hv]⟩
   obtain ⟨S,k3,t,ka⟩:=kb;have k9:u∈S:=p S k3 t kk
   have k4:e∈H.qc S:=by
    rw [qd];rcases kn with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . left;exact ⟨h1.symm▸k9,h2.symm▸ka⟩
    . right;exact ⟨h1.symm▸ka,h2.symm▸k9⟩
   have l:(H.qc S).card=1:=by
    have kp:1 ≤ (H.qc S).card:=_cPs.mpr ⟨e,k4⟩;omega
   obtain ⟨e',ke⟩:=_c1.mp l
   have:e=e':=by rw [ke] at k4;exact _mS.mp k4
   exact ⟨S,t,this▸ke⟩
  rcases (qd _ _ _).mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact k0 (H.ends e).1 (H.ends e).2 (Or.inl ⟨rfl,rfl⟩) h1 h2
  . exact k0 (H.ends e).2 (H.ends e).1 (Or.inr ⟨rfl,rfl⟩) h2 h1
 obtain ⟨S,t,q⟩:=kg
 refine ⟨S,⟨t,q⟩,fun S' ⟨hrS',hcutS'⟩=>?_⟩
 have k1:∀ A C:Finset V,r∈A->r∈C->H.qc A={e}->H.qc C={e}->A ⊆ C:=by
  intro A C kd k5 hA hC
  by_contra k6
  obtain ⟨w,kh,km⟩:=Finset.not_subset.mp k6;have k8:(A \ C).Nonempty:=⟨w,_mSd.mpr ⟨kh,km⟩⟩;have o:(A \ C)ᶜ.Nonempty:=⟨r,_mC.mpr (fun h=>(_mSd.mp h).2 k5)⟩
  have j:(H.qc A).card ≤ 1:=by rw [hA,_cS]
  have c:(H.qc C).card ≤ 1:=by rw [hC,_cS]
  have i:e∉H.qc (A \ C):=by
   intro kj
   have a:(H.ends e).1∉A \ C/\(H.ends e).2∉A \ C:=by
    rcases (qd _ _ _).mp he with ⟨h1B,h2B⟩ | ⟨h1B,h2B⟩
    .
     have y:=p A j kd h1B;have b:=p C c k5 h1B
     have kc:(H.ends e).2∉A:=by
      have k7:e∈H.qc A:=by rw [hA];simp
      rcases (qd _ _ _).mp k7 with ⟨_,hn⟩ | ⟨hn,_⟩;exact hn;exact absurd y hn
     exact ⟨fun h=>(_mSd.mp h).2 b,fun h=>kc (_mSd.mp h).1⟩
    .
     have x:=p A j kd h2B;have g:=p C c k5 h2B
     have kf:(H.ends e).1∉A:=by
      have k7:e∈H.qc A:=by rw [hA];simp
      rcases (qd _ _ _).mp k7 with ⟨_,hn⟩ | ⟨hn,_⟩;exact absurd x hn;exact hn
     exact ⟨fun h=>kf (_mSd.mp h).1,fun h=>(_mSd.mp h).2 g⟩
   rcases (qd _ _ _).mp kj with ⟨h1,_⟩ | ⟨_,h2⟩
   . exact a.1 h1
   . exact a.2 h2
  have n:H.qc (A \ C)=∅:=by
   ext f;simp only [_nMe,iff_false];intro hf
   have ki:f∈H.qc A\/f∈H.qc C:=by
    rcases (qd _ _ _).mp hf with ⟨h1,h2⟩ | ⟨h1,h2⟩
    .
     obtain ⟨y,b⟩:=_mSd.mp h1
     by_cases x:(H.ends f).2∈A
     . right;exact (qd _ _ _).mpr (Or.inr ⟨b,by by_contra g;exact h2 (_mSd.mpr ⟨x,g⟩)⟩)
     . left;exact (qd _ _ _).mpr (Or.inl ⟨y,x⟩)
    .
     obtain ⟨x,g⟩:=_mSd.mp h2
     by_cases y:(H.ends f).1∈A
     . right;exact (qd _ _ _).mpr (Or.inl ⟨by by_contra b;exact h1 (_mSd.mpr ⟨y,b⟩),g⟩)
     . left;exact (qd _ _ _).mpr (Or.inr ⟨y,x⟩)
   rcases ki with hfA | hfC
   . rw [hA,_mS] at hfA;exact i (hfA▸hf)
   . rw [hC,_mS] at hfC;exact i (hfC▸hf)
  have kl:=kq (A \ C) k8 o;rw [n,_cE] at kl;omega
 exact Finset.Subset.antisymm (k1 S' S hrS' t hcutS' q) (k1 S S' t hrS' q hcutS')
noncomputable def qq {H:qe V E} (hconn:H.jj) (r:V)
  {e:E} (he:e∈H.qc (z5 H r)):Finset V :=
 _cCh (j2 hconn r he).exists
omit [DecidableEq E] in
lemma ze {H:qe V E} (hconn:H.jj) (r:V)
  {e:E} (he:e∈H.qc (z5 H r)) :
  r∈qq hconn r he/\H.qc (qq hconn r he)={e} :=
 _cCs (j2 hconn r he).exists
lemma qdf {H:qe V E} (hconn:H.jj) (r:V)
  {e:E} (he:e∈H.qc (z5 H r)) {S:Finset V}
  (hrS:r∈S) (hcutS:H.qc S={e}) :
  S=qq hconn r he :=
 (j2 hconn r he).unique ⟨hrS,hcutS⟩ (ze hconn r he)
lemma q2 {H:qe V E} (p:H.jj) (r:V)
  {e:E} (he:e∈H.qc (z5 H r)) :
  z5 H r ⊆ qq p r he:=by
 have ⟨hr,hc⟩:=ze p r he;intro w hw
 exact (j6.mp hw (qq p r he) (by rw [hc,_cS])).mp hr
lemma xw {H:qe V E} (k1:H.jj) (r:V)
  {e₁ e₂:E} (k3:e₁∈H.qc (z5 H r)) (k2:e₂∈H.qc (z5 H r))
  (hne:e₁≠e₂) :
  Disjoint (qq k1 r k3)ᶜ (qq k1 r k2)ᶜ:=by
 set S1:=qq k1 r k3;set S2:=qq k1 r k2;have ⟨hr1,hc1⟩:=ze k1 r k3;have ⟨hr2,hc2⟩:=ze k1 r k2;have c:=q2 k1 r k3;have w:=q2 k1 r k2;rw [Finset.disjoint_iff_inter_eq_empty]
 by_contra g
 set T:=S1ᶜ∩S2ᶜ;have e:T.Nonempty:=_nNe.mpr g;have a:Tᶜ.Nonempty:=⟨r,_mC.mpr (fun h=>_mC.mp (_mN.mp h).1 hr1)⟩
 have q:e₁∉H.qc T:=by
  intro o
  have p:(H.ends e₁).1∉T/\(H.ends e₁).2∉T:=by
   rcases (qd _ _ _).mp k3 with ⟨h1B,_⟩ | ⟨_,h2B⟩
   .
    refine ⟨fun h=>_mC.mp (_mN.mp h).1 (c h1B),fun h=>?_⟩
    have i:(H.ends e₁).2∉S2:=_mC.mp (_mN.mp h).2
    have:e₁∈H.qc S2:=(qd _ _ _).mpr (Or.inl ⟨w h1B,i⟩)
    rw [hc2,_mS] at this;exact hne this
   .
    refine ⟨fun h=>?_,fun h=>_mC.mp (_mN.mp h).1 (c h2B)⟩
    have j:(H.ends e₁).1∉S2:=_mC.mp (_mN.mp h).2
    have:e₁∈H.qc S2:=(qd _ _ _).mpr (Or.inr ⟨j,w h2B⟩)
    rw [hc2,_mS] at this;exact hne this
  rcases (qd _ _ _).mp o with ⟨ha,_⟩ | ⟨_,hb⟩;exact p.1 ha;exact p.2 hb
 have v:e₂∉H.qc T:=by
  intro k0
  have p:(H.ends e₂).1∉T/\(H.ends e₂).2∉T:=by
   rcases (qd _ _ _).mp k2 with ⟨h1B,_⟩ | ⟨_,h2B⟩
   .
    refine ⟨fun h=>_mC.mp (_mN.mp h).2 (w h1B),fun h=>?_⟩
    have k:(H.ends e₂).2∉S1:=_mC.mp (_mN.mp h).1
    have:e₂∈H.qc S1:=(qd _ _ _).mpr (Or.inl ⟨c h1B,k⟩)
    rw [hc1,_mS] at this;exact hne this.symm
   .
    refine ⟨fun h=>?_,fun h=>_mC.mp (_mN.mp h).2 (w h2B)⟩
    have l:(H.ends e₂).1∉S1:=_mC.mp (_mN.mp h).1
    have:e₂∈H.qc S1:=(qd _ _ _).mpr (Or.inr ⟨l,c h2B⟩)
    rw [hc1,_mS] at this;exact hne this.symm
  rcases (qd _ _ _).mp k0 with ⟨ha,_⟩ | ⟨_,hb⟩;exact p.1 ha;exact p.2 hb
 have x:H.qc T=∅:=by
  ext f;simp only [_nMe,iff_false];intro hf
  have m:f∈H.qc S1\/f∈H.qc S2:=by
   rcases (qd _ _ _).mp hf with ⟨h1,h2⟩ | ⟨h1,h2⟩
   .
    obtain ⟨u,b⟩:=_mN.mp h1;rw [_mC] at u b
    by_cases t:(H.ends f).2∈S1
    . left;exact (qd _ _ _).mpr (Or.inr ⟨u,t⟩)
    .
     right;refine (qd _ _ _).mpr (Or.inr ⟨b,?_⟩)
     by_contra y;exact h2 (_mN.mpr ⟨_mC.mpr t,_mC.mpr y⟩)
   .
    obtain ⟨t,y⟩:=_mN.mp h2;rw [_mC] at t y
    by_cases u:(H.ends f).1∈S1
    . left;exact (qd _ _ _).mpr (Or.inl ⟨u,t⟩)
    .
     right;refine (qd _ _ _).mpr (Or.inl ⟨?_,y⟩)
     by_contra b;exact h1 (_mN.mpr ⟨_mC.mpr u,_mC.mpr b⟩)
  rcases m with hf1 | hf2
  . rw [hc1,_mS] at hf1;exact q (hf1▸hf)
  . rw [hc2,_mS] at hf2;exact v (hf2▸hf)
 have n:=k1 T e a;rw [x,_cE] at n;omega
lemma qa6 {H:qe V E} (km:H.jj) (r:V)
  {w:V} (hw:w∉z5 H r) :
  ∃ (e:E) (he:e∈H.qc (z5 H r)),w∈(qq km r he)ᶜ:=by
 have kc:∃ S:Finset V,r∈S/\w∉S/\(H.qc S).card=1:=by
  have y:¬ qai H r w:=fun h=>hw (j6.mpr h);unfold qai at y;push Not at y;obtain ⟨S0,ki,k2⟩:=y
  rcases k2 with ⟨hr,hnw⟩ | ⟨hr,hw0⟩
  .
   have i:=km S0 ⟨r,hr⟩ ⟨w,_mC.mpr hnw⟩
   exact ⟨S0,hr,hnw,by omega⟩
  .
   have i:=km S0ᶜ ⟨r,_mC.mpr hr⟩ ⟨w,by simp [hw0]⟩
   rw [qp] at i
   exact ⟨S0ᶜ,_mC.mpr hr,by simp [hw0],by rw [qp];omega⟩
 let P:ℕ->Prop:=fun k=>∃ S:Finset V,S.card=k/\r∈S/\w∉S/\(H.qc S).card=1;have g:∃ k,P k:=let ⟨S,h1,h2,h3⟩:=kc;⟨S.card,S,rfl,h1,h2,h3⟩
 classical
 let kk:=Nat.find g;obtain ⟨Sstar,k7,l,kd,x⟩:=Nat.find_spec g;obtain ⟨p,q⟩:=_c1.mp x
 have a:p∈H.qc Sstar:=by rw [q];simp
 have n:∃ u v:V,u∈Sstar/\v∉Sstar /\
   (((H.ends p).1=u/\(H.ends p).2=v)\/((H.ends p).1=v/\(H.ends p).2=u)):=by
  rcases (qd _ _ _).mp a with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact ⟨(H.ends p).1,(H.ends p).2,h1,h2,Or.inl ⟨rfl,rfl⟩⟩
  . exact ⟨(H.ends p).2,(H.ends p).1,h2,h1,Or.inr ⟨rfl,rfl⟩⟩
 obtain ⟨u,v,j,k4,kf⟩:=n
 have ke:u∈z5 H r:=by
  by_contra ka
  have y:¬ qai H r u:=fun h=>ka (j6.mpr h);unfold qai at y;push Not at y;obtain ⟨S0,kl,k1⟩:=y
  have hexS':∃ S':Finset V,r∈S'/\u∉S'/\(H.qc S').card=1:=by
   rcases k1 with ⟨hr,hnu⟩ | ⟨hr,hu0⟩
   .
    have i:=km S0 ⟨r,hr⟩ ⟨u,_mC.mpr hnu⟩
    exact ⟨S0,hr,hnu,by omega⟩
   .
    have i:=km S0ᶜ ⟨r,_mC.mpr hr⟩ ⟨u,by simp [hu0]⟩
    rw [qp] at i
    exact ⟨S0ᶜ,_mC.mpr hr,by simp [hu0],by rw [qp];omega⟩
  obtain ⟨S',hrS',huS',hcard1'⟩:=hexS';obtain ⟨e',k0⟩:=_c1.mp hcard1';set I:=Sstar∩S';have k9:r∈I:=_mN.mpr ⟨l,hrS'⟩;have kh:w∉I:=fun h=>kd (_mN.mp h).1
  have k3:I.card < Sstar.card:=Finset.card_lt_card
   (Finset.ssubset_iff_subset_ne.mpr ⟨_iSl,fun kj=>huS' (_mN.mp (kj▸j)).2⟩)
  have c:p∉H.qc I:=by
   intro hI
   have kb:(H.ends p).1∉I/\(H.ends p).2∉I:=by
    rcases kf with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . exact ⟨fun h=>huS' (h1▸(_mN.mp h).2),fun h=>k4 (h2▸(_mN.mp h).1)⟩
    . exact ⟨fun h=>k4 (h1▸(_mN.mp h).1),fun h=>huS' (h2▸(_mN.mp h).2)⟩
   rcases (qd _ _ _).mp hI with ⟨ha,_⟩ | ⟨_,hb⟩;exact kb.1 ha;exact kb.2 hb
  have hsub_e':H.qc I ⊆ {e'}:=by
   intro f hf
   have k8:f∈H.qc Sstar\/f∈H.qc S':=by
    rcases (qd _ _ _).mp hf with ⟨h1,h2⟩ | ⟨h1,h2⟩
    .
     obtain ⟨o,k6⟩:=_mN.mp h1
     by_cases m:(H.ends f).2∈Sstar
     . right;exact (qd _ _ _).mpr (Or.inl ⟨k6,fun k5=>h2 (_mN.mpr ⟨m,k5⟩)⟩)
     . left;exact (qd _ _ _).mpr (Or.inl ⟨o,m⟩)
    .
     obtain ⟨m,k5⟩:=_mN.mp h2
     by_cases o:(H.ends f).1∈Sstar
     . right;exact (qd _ _ _).mpr (Or.inr ⟨fun k6=>h1 (_mN.mpr ⟨o,k6⟩),k5⟩)
     . left;exact (qd _ _ _).mpr (Or.inr ⟨o,m⟩)
   rcases k8 with hfs | hfs'
   . rw [q,_mS] at hfs;exact False.elim (c (hfs▸hf))
   . rwa [k0] at hfs'
  have i:=km I ⟨r,k9⟩ ⟨w,_mC.mpr kh⟩
  have ki:(H.qc I).card ≤ 1:=(_cL hsub_e').trans (by simp)
  exact Nat.find_min g (k7▸k3) ⟨I,rfl,k9,kh,by omega⟩
 have kg:v∉z5 H r:=fun hv =>
  k4 ((j6.mp hv Sstar (by rw [x])).mp l)
 have t:p∈H.qc (z5 H r):=by
  rw [qd];rcases kf with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . left;exact ⟨h1.symm▸ke,h2.symm▸kg⟩
  . right;exact ⟨h1.symm▸kg,h2.symm▸ke⟩
 have b:Sstar=qq km r t :=
  qdf km r t l q
 exact ⟨p,t,_mC.mpr (b▸kd)⟩
lemma qbr {H:qe V E} (km:H.jj) (r:V) :
  (H.induce (z5 H r)).qj:=by
 set B:=z5 H r;intro A hA ki
 suffices hmain:∀ A':Finset {w:V // w∈B},⟨r,x0 H r⟩∈A'->A'ᶜ.Nonempty ->
   2 ≤ ((H.induce B).qc A').card by
  by_cases k2:⟨r,x0 H r⟩∈A
  . exact hmain A k2 ki
  .
   rw [← qp]
   exact hmain Aᶜ (_mC.mpr k2) (by simpa using hA)
 intro A' hrA' k9;obtain ⟨⟨b,k7⟩,hbA'⟩:=k9;rw [_mC] at hbA';let A0:Finset V:=A'.image Subtype.val
 have q:∀ w:{w:V // w∈B},w.1∈A0↔w∈A':=fun w=>by
  simp only [A0,_mG];constructor
  . rintro ⟨y,hy,kh⟩;exact _sE kh▸hy
  . intro hw;exact ⟨w,hw,rfl⟩
 classical
 let U:Finset V :=
  A0∪((H.qc B).attach.filter fun e =>
   ((H.ends e.1).1∈B/\(H.ends e.1).1∈A0)\/((H.ends e.1).2∈B/\(H.ends e.1).2∈A0)).biUnion
    (fun e=>(qq km r e.2)ᶜ)
 have p:∀ w:{w:V // w∈B},w.1∈U↔w∈A':=fun w=>by
  simp only [U,_mUn,Finset.mem_biUnion,_mF,Finset.mem_attach,true_and];constructor
  .
   rintro (h | ⟨e,_,hw_out⟩)
   . exact (q w).mp h
   . exact False.elim (_mC.mp hw_out (q2 km r e.2 w.2))
  . intro hw;exact Or.inl ((q w).mpr hw)
 have ke:r∈U:=(p ⟨r,x0 H r⟩).mpr hrA';have kg:b∉U:=fun h=>hbA' ((p ⟨b,k7⟩).mp h)
 have i:∀ e∈H.qc U,(H.ends e).1∈B/\(H.ends e).2∈B:=by
  intro e m
  by_contra ka
  have u:∀ (f:E) (hf:f∈H.qc B) (w:V),w∈(qq km r hf)ᶜ ->
    (w∈U↔((H.ends f).1∈B/\(H.ends f).1∈A0)\/((H.ends f).2∈B/\(H.ends f).2∈A0)):=by
   intro f hf w hw;have kd:w∉B:=fun h=>_mC.mp hw (q2 km r hf h)
   have kc:w∉A0:=fun h=>by
    obtain ⟨x,_,rfl⟩:=_mG.mp h;exact kd x.2
   simp only [U,_mUn,kc,false_or,Finset.mem_biUnion,_mF,Finset.mem_attach,true_and];constructor
   .
    rintro ⟨g,kk,kf⟩
    by_cases k4:g.1=f
    . subst k4;exact kk
    . exfalso;exact _dL.mp (xw km r g.2 hf k4) kf hw
   . intro hfP;exact ⟨⟨f,hf⟩,hfP,hw⟩
  by_cases t:e∈H.qc B
  .
   rcases (qd _ _ _).mp t with ⟨h1B,c⟩ | ⟨h1B,c⟩
   .
    have k:(H.ends e).2∈(qq km r t)ᶜ:=by
     have ⟨_,hce⟩:=ze km r t;have kj:=q2 km r t h1B
     have n:e∈H.qc (qq km r t):=by rw [hce];simp
     rcases (qd _ _ _).mp n with ⟨_,hn⟩ | ⟨hn,_⟩
     . exact _mC.mpr hn
     . exact absurd kj hn
    have k0:(H.ends e).1∈U↔(H.ends e).1∈A0:=by
     rw [p ⟨(H.ends e).1,h1B⟩,← q ⟨(H.ends e).1,h1B⟩]
    have o:(H.ends e).2∈U↔(H.ends e).1∈A0:=by
     rw [u e t _ k];simp [h1B,c]
    rcases (qd _ _ _).mp m with ⟨ha,hb⟩ | ⟨ha,hb⟩
    . exact hb (o.mpr (k0.mp ha))
    . exact ha (k0.mpr (o.mp hb))
   .
    have v:(H.ends e).1∈(qq km r t)ᶜ:=by
     have ⟨_,hce⟩:=ze km r t;have k3:=q2 km r t c
     have n:e∈H.qc (qq km r t):=by rw [hce];simp
     rcases (qd _ _ _).mp n with ⟨_,hn⟩ | ⟨hn,_⟩
     . exact absurd k3 hn
     . exact _mC.mpr hn
    have o:(H.ends e).2∈U↔(H.ends e).2∈A0:=by
     rw [p ⟨(H.ends e).2,c⟩,← q ⟨(H.ends e).2,c⟩]
    have k0:(H.ends e).1∈U↔(H.ends e).2∈A0:=by
     rw [u e t _ v];simp [h1B,c]
    rcases (qd _ _ _).mp m with ⟨ha,hb⟩ | ⟨ha,hb⟩
    . exact hb (o.mpr (k0.mp ha))
    . exact ha (k0.mpr (o.mp hb))
  .
   have kb:(H.ends e).1∉B:=by
    intro h1B;apply ka;refine ⟨h1B,?_⟩
    by_contra c;exact t ((qd _ _ _).mpr (Or.inl ⟨h1B,c⟩))
   obtain ⟨f,j,v⟩:=qa6 km r kb;have k1:e≠f:=fun h=>t (h▸j)
   have k:(H.ends e).2∈(qq km r j)ᶜ:=by
    by_contra kl
    have k3:(H.ends e).2∈qq km r j:=by simpa using kl
    have n:e∈H.qc (qq km r j) :=
     (qd _ _ _).mpr (Or.inr ⟨_mC.mp v,k3⟩)
    rw [(ze km r j).2,_mS] at n;exact k1 n
   have l:((H.ends e).1∈U)↔((H.ends e).2∈U):=by
    rw [u f j _ v,u f j _ k]
   rcases (qd _ _ _).mp m with ⟨ha,hb⟩ | ⟨ha,hb⟩
   . exact hb (l.mp ha)
   . exact ha (l.mpr hb)
 have k8:H.qc U ⊆ ((H.induce B).qc A').image Subtype.val:=by
  intro e m;have a:=i e m
  refine _mG.mpr ⟨⟨e,a⟩,(qd _ _ _).mpr ?_,rfl⟩
  rcases (qd _ _ _).mp m with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . left;exact ⟨(p ⟨(H.ends e).1,a.1⟩).mp h1,fun hm=>h2 ((p ⟨(H.ends e).2,a.2⟩).mpr hm)⟩
  . right;exact ⟨fun hm=>h1 ((p ⟨(H.ends e).1,a.1⟩).mpr hm),(p ⟨(H.ends e).2,a.2⟩).mp h2⟩
 have k5:2 ≤ (H.qc U).card:=by
  by_contra hlt
  have k6:(H.qc U).card ≤ 1:=by omega
  exact kg ((j6.mp k7 U k6).mp ke)
 calc 2 ≤ (H.qc U).card:=k5
  _ ≤ (((H.induce B).qc A').image Subtype.val).card:=_cL k8
  _ ≤ ((H.induce B).qc A').card:=_cIl
theorem j9 (Bsys:Finset (Finset (Fin 13)))
  (wt:_STS Bsys)
  (wr:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (B:qe W F),B.jr->B.qj->B.zs ->
   ∀ (r:W),r∈B.qr->∀ (wu:Fin 13),
   ∃ (col:F->Fin 13) (ws:W->Fin 13),B.q0 Bsys col ws/\ws r=wu) :
  ∀ (n:ℕ) {V E:Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (H:qe V E) (r:V),
   Fintype.card V=n->H.xm r->∀ c_target:Fin 13,
   ∃ (col:E->Fin 13) (ws:V->Fin 13),H.q0 Bsys col ws/\ws r=c_target:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro V E _ _ _ _ H r hcard ⟨hsimp,hconn,hr2,hoth3⟩ c_target
  classical
  set B:=z5 H r;have k2:r∈B:=x0 H r
  by_cases wk:B.card=1
  .
   have kz:B={r}:=eq_singleton_iff_unique_mem.mpr
    ⟨k2,fun w hw=>by
     obtain ⟨a,ha⟩:=_c1.mp wk;have w0:r=a:=_mS.mp (ha▸k2);have w5:w=a:=_mS.mp (ha▸hw)
     exact w5.trans w0.symm⟩
   obtain ⟨e₁,e₂,vd,k⟩:=_c2.mp hr2
   have kc:H.qc B={e₁,e₂}:=by rw [kz,jf,k]
   have kb:e₁∈H.qc B:=by rw [kc];simp
   have ka:e₂∈H.qc B:=by rw [kc];simp
   set C1:=(qq hconn r kb)ᶜ;set C2:=(qq hconn r ka)ᶜ;have vq:Disjoint C1 C2:=xw hconn r kb ka vd
   have v3:r∉C1:=by simp [C1,(ze hconn r kb).1]
   have hr2':r∉C2:=by simp [C2,(ze hconn r ka).1]
   have kq:H.qc C1={e₁}:=by rw [qp];exact (ze hconn r kb).2
   have km:H.qc C2={e₂}:=by rw [qp];exact (ze hconn r ka).2
   have va:∀ w:V,w=r\/w∈C1\/w∈C2:=fun w=>by
    by_cases k4:w=r
    . exact Or.inl k4
    .
     have t:w∉B:=by rw [kz];simp [k4]
     obtain ⟨e,p,w6⟩:=qa6 hconn r t;rw [kc] at p
     rcases (by simpa using p:e=e₁\/e=e₂) with rfl | rfl
     . exact Or.inr (Or.inl w6)
     . exact Or.inr (Or.inr w6)
   have vo:e₁∈H.qa r:=by rw [k];simp
   have vg:e₂∈H.qa r:=by rw [k];simp
   set x₁:=H.q3 e₁ r;set x₂:=H.q3 e₂ r;have k9:=za vo;have ke:=za vg
   have l:x₁∈C1:=by
    have w8:e₁∈H.qc C1:=by rw [kq];simp
    dsimp only [x₁]
    rcases _yI.mp k9.2.2.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
     rcases (qd _ _ _).mp w8 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . rw [ha] at h1;exact absurd h1 v3
    . rwa [← hb]
    . rwa [← ha]
    . rw [hb] at h2;exact absurd h2 v3
   have m:x₂∈C2:=by
    have vw:e₂∈H.qc C2:=by rw [km];simp
    dsimp only [x₂]
    rcases _yI.mp ke.2.2.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
     rcases (qd _ _ _).mp vw with ⟨h1,h2⟩ | ⟨h1,h2⟩
    . rw [ha] at h1;exact absurd h1 hr2'
    . rwa [← hb]
    . rwa [← ha]
    . rw [hb] at h2;exact absurd h2 hr2'
   have ko:(H.induce C1).xm ⟨x₁,l⟩ :=
    z2 hsimp hconn kq l k9.1 (fun w hw=>hoth3 w (fun h=>v3 (h▸hw)))
   have kr:(H.induce C2).xm ⟨x₂,m⟩ :=
    z2 hsimp hconn km m ke.1 (fun w hw=>hoth3 w (fun h=>hr2' (h▸hw)))
   have w3:Fintype.card {w:V // w∈C1} < n:=hcard▸qad ⟨r,_mC.mpr v3⟩;have w1:Fintype.card {w:V // w∈C2} < n:=hcard▸qad ⟨r,_mC.mpr hr2'⟩
   have vr:c_target≠c_target + 1:=by intro h;simp at h
   let c2:=opS wt c_target (c_target + 1);obtain ⟨wo,wa,wh,vj⟩:=ih _ w3 (H.induce C1) ⟨x₁,l⟩ rfl ko (c_target + 1);obtain ⟨wp,wc,wf,vv⟩:=ih _ w1 (H.induce C2) ⟨x₂,m⟩ rfl kr c2
   exact qaa Bsys vd k vq v3 hr2' va kq km
    l m k9.1 ke.1
    (fun w kk=>ko.2.2.2 w (fun h=>kk (_cA Subtype.val h)))
    (fun w kk=>kr.2.2.2 w (fun h=>kk (_cA Subtype.val h)))
    ko.2.2.1 kr.2.2.1 hoth3 c_target (c_target + 1) c2 (j1 wt vr) wh vj wf vv
  .
   have w9:2 ≤ B.card:=by
    have wq:1 ≤ B.card:=_cPs.mpr ⟨r,k2⟩;omega
   have kt:(H.induce B).qj:=qbr hconn r;have v1:(H.induce B).jr:=qb0 hsimp B
   have q:∀ w:{w:V // w∈B},2 ≤ ((H.induce B).qa w).card:=by
    intro w
    have wm:({w}:Finset {w:V // w∈B})ᶜ.Nonempty:=by
     obtain ⟨a,wd,b,wg,wj⟩:=one_lt_card.mp (by omega:1 < B.card)
     by_cases vy:a=w.1
     . exact ⟨⟨b,wg⟩,by simp [Subtype.ext_iff,vy▸wj.symm]⟩
     . exact ⟨⟨a,wd⟩,by simp [Subtype.ext_iff,vy]⟩
    have vt:=kt {w} ⟨w,by simp⟩ wm
    rwa [jf] at vt
   have k7:(H.induce B).zs:=by
    intro w;have vt:=q w;have v5:=zf H B w
    by_cases k4:w.1=r
    . rw [k4,hr2] at v5;left;omega
    . rw [hoth3 w.1 k4] at v5;omega
   have g:((H.induce B).qa ⟨r,k2⟩).card=2:=by
    have vt:=q ⟨r,k2⟩;have v5:=zf H B ⟨r,k2⟩;dsimp only at v5;rw [hr2] at v5;omega
   have k1:H.qa r∩H.qc B=∅:=by
    have kh:=zf H B ⟨r,k2⟩;dsimp only at kh;rw [g,hr2] at kh
    exact _c0.mp (by omega)
   have kw:(⟨r,k2⟩:{w:V // w∈B})∈(H.induce B).qr :=
    _mF.mpr ⟨_mU _,g⟩
   obtain ⟨v2,kd,j,v0⟩ :=
    wr (H.induce B) v1 kt k7 ⟨r,k2⟩ kw c_target
   have k0:∀ e:{e:E // e∈H.qc B},
     ∃ (u:{w:V // w∈B}) (x:{w:V // w∈(qq hconn r e.2)ᶜ}),
      e.1∈H.qa u.1/\e.1∈H.qa x.1 /\
      (H.induce (qq hconn r e.2)ᶜ).xm x /\
      ∃ (c:{f:E // (H.ends f).1∈(qq hconn r e.2)ᶜ/\(H.ends f).2∈(qq hconn r e.2)ᶜ}->Fin 13)
       (o:{w:V // w∈(qq hconn r e.2)ᶜ}->Fin 13),
       (H.induce (qq hconn r e.2)ᶜ).q0 Bsys c o /\
       o x=kd u:=by
    intro ⟨e,p⟩;set Ce:=(qq hconn r p)ᶜ
    have vc:r∉Ce:=by simp [Ce,(ze hconn r p).1]
    have y:H.qc Ce={e}:=by rw [qp];exact (ze hconn r p).2
    have ku:e∈H.qc Ce:=by rw [y];simp
    have we:∃ (u:{w:V // w∈B}) (x:{w:V // w∈Ce}),e∈H.qa u.1/\e∈H.qa x.1:=by
     rcases (qd _ _ _).mp p with ⟨h1B,_⟩ | ⟨_,h2B⟩
     .
      have vs:(H.ends e).1∉Ce:=by simp [Ce,q2 hconn r p h1B]
      have vx:(H.ends e).2∈Ce:=by
       rcases (qd _ _ _).mp ku with ⟨ha,_⟩ | ⟨_,hb⟩;exact absurd ha vs;exact hb
      exact ⟨⟨(H.ends e).1,h1B⟩,⟨(H.ends e).2,vx⟩,
       (qb _ _ _).mpr (Or.inl rfl),(qb _ _ _).mpr (Or.inr rfl)⟩
     .
      have vu:(H.ends e).2∉Ce:=by simp [Ce,q2 hconn r p h2B]
      have w4:(H.ends e).1∈Ce:=by
       rcases (qd _ _ _).mp ku with ⟨ha,_⟩ | ⟨_,hb⟩;exact ha;exact absurd hb vu
      exact ⟨⟨(H.ends e).2,h2B⟩,⟨(H.ends e).1,w4⟩,
       (qb _ _ _).mpr (Or.inr rfl),(qb _ _ _).mpr (Or.inl rfl)⟩
    obtain ⟨u,x,wb,kf⟩:=we
    have kv:(H.induce Ce).xm x :=
     z2 hsimp hconn y x.2 kf (fun w hw=>hoth3 w (fun h=>vc (h▸hw)))
    have vn:Fintype.card {w:V // w∈Ce} < n:=hcard▸qad ⟨r,_mC.mpr vc⟩;obtain ⟨c,o,v9,vk⟩:=ih _ vn (H.induce Ce) x rfl kv (kd u);exact ⟨u,x,wb,kf,kv,c,o,v9,vk⟩
   choose uB xC heuB hexC hEndC c o v9 vk using k0
   have kj:∀ (e:{e:E // e∈H.qc B}) (w:V),w∈B->e.1∈H.qa w->w=(uB e).1:=by
    intro e w hw ky
    rcases (qd _ _ _).mp e.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    .
     rcases (qb _ _ _).mp (heuB e) with ha | ha
     . rcases (qb _ _ _).mp ky with hb | hb;exact hb.symm.trans ha;exact False.elim (h2 (hb▸hw))
     . exact False.elim (h2 (ha▸(uB e).2))
    .
     rcases (qb _ _ _).mp (heuB e) with ha | ha
     . exact False.elim (h1 (ha▸(uB e).2))
     . rcases (qb _ _ _).mp ky with hb | hb;exact False.elim (h1 (hb▸hw));exact hb.symm.trans ha
   have ki:∀ (e:{e:E // e∈H.qc B}) (w:V),
     w∈(qq hconn r e.2)ᶜ->e.1∈H.qa w->w=(xC e).1:=by
    intro e w hw ky
    have ku:e.1∈H.qc (qq hconn r e.2)ᶜ:=by
     rw [qp,(ze hconn r e.2).2];simp
    rcases (qd _ _ _).mp ku with ⟨h1,h2⟩ | ⟨h1,h2⟩
    .
     rcases (qb _ _ _).mp (hexC e) with ha | ha
     . rcases (qb _ _ _).mp ky with hb | hb;exact hb.symm.trans ha;exact False.elim (h2 (hb▸hw))
     . exact False.elim (h2 (ha▸(xC e).2))
    .
     rcases (qb _ _ _).mp (hexC e) with ha | ha
     . exact False.elim (h1 (ha▸(xC e).2))
     . rcases (qb _ _ _).mp ky with hb | hb;exact False.elim (h1 (hb▸hw));exact hb.symm.trans ha
   let col:E->Fin 13:=fun f =>
    if hB:(H.ends f).1∈B/\(H.ends f).2∈B then v2 ⟨f,hB⟩
    else if kx:f∈H.qc B then kd (uB ⟨f,kx⟩)
    else if hexC:∃ e:{e:E // e∈H.qc B},
      (H.ends f).1∈(qq hconn r e.2)ᶜ/\(H.ends f).2∈(qq hconn r e.2)ᶜ then
     let e:=_cCh hexC
     c e ⟨f,_cCs hexC⟩
    else 0
   have k6:∀ (f:E) (k3:(H.ends f).1∈B/\(H.ends f).2∈B),col f=v2 ⟨f,k3⟩ :=
    fun f k3=>by simp [col,k3]
   have kg:∀ (f:E) (kx:f∈H.qc B),col f=kd (uB ⟨f,kx⟩):=fun f kx=>by
    have vh:¬((H.ends f).1∈B/\(H.ends f).2∈B):=fun ⟨ha,hb⟩=>by
     rcases (qd _ _ _).mp kx with ⟨_,hn⟩ | ⟨hn,_⟩;exact hn hb;exact hn ha
    simp [col,vh,kx]
   have k5:∀ (e:{e:E // e∈H.qc B}) (f:E)
     (k3:(H.ends f).1∈(qq hconn r e.2)ᶜ/\(H.ends f).2∈(qq hconn r e.2)ᶜ),
     col f=c e ⟨f,k3⟩:=by
    intro e f k3
    have ve:(H.ends f).1∉B:=fun h =>
     _mC.mp k3.1 (q2 hconn r e.2 h)
    have w7:(H.ends f).2∉B:=fun h =>
     _mC.mp k3.2 (q2 hconn r e.2 h)
    have vh:¬((H.ends f).1∈B/\(H.ends f).2∈B):=fun h=>ve h.1
    have w2:f∉H.qc B:=fun h=>by
     rcases (qd _ _ _).mp h with ⟨ha,_⟩ | ⟨_,hb⟩;exact ve ha;exact w7 hb
    have kf:∃ e':{e:E // e∈H.qc B},
      (H.ends f).1∈(qq hconn r e'.2)ᶜ/\(H.ends f).2∈(qq hconn r e'.2)ᶜ:=⟨e,k3⟩
    dsimp only [col];rw [dif_neg vh,dif_neg w2,dif_pos kf]
    have wi:_cCh kf=e:=by
     by_contra kk
     have hne':(_cCh kf).1≠e.1:=fun h=>kk (_sE h)
     exact _dL.mp (xw hconn r (_cCh kf).2 e.2 hne')
      (_cCs kf).1 k3.1
    have k8:∀ (e₁ e₂:{e:E // e∈H.qc B})
      (h1:(H.ends f).1∈(qq hconn r e₁.2)ᶜ/\(H.ends f).2∈(qq hconn r e₁.2)ᶜ)
      (h2:(H.ends f).1∈(qq hconn r e₂.2)ᶜ/\(H.ends f).2∈(qq hconn r e₂.2)ᶜ),
      e₁=e₂->c e₁ ⟨f,h1⟩=c e₂ ⟨f,h2⟩:=by
     rintro e₁ _ h1 h2 rfl;rfl
    exact k8 _ _ _ _ wi
   refine ⟨col,fun _=>c_target,fun w=>?_,rfl⟩
   by_cases t:w∈B
   .
    have i:H.qa w =
      ((H.induce B).qa ⟨w,t⟩).image Subtype.val∪(H.qa w∩H.qc B):=by
     rw [zg];exact (_sUI _ _).symm
    have kn:(((H.induce B).qa ⟨w,t⟩).image Subtype.val).image col =
      ((H.induce B).qa ⟨w,t⟩).image v2:=by
     ext z;simp only [_mG];constructor
     . rintro ⟨f,⟨⟨f',h1,h2⟩,hf',rfl⟩,rfl⟩;exact ⟨⟨f',h1,h2⟩,hf',(k6 f' ⟨h1,h2⟩).symm⟩
     . rintro ⟨⟨f',h1,h2⟩,hf',rfl⟩;exact ⟨f',⟨⟨f',h1,h2⟩,hf',rfl⟩,k6 f' ⟨h1,h2⟩⟩
    by_cases k4:w=r
    .
     subst w
     refine ⟨fun h3=>absurd hr2 (by omega),fun _=>?_⟩
     rw [i,k1,_uE,kn];have v4:=(j ⟨r,t⟩).2 g;simpa [v0] using v4
    .
     refine ⟨fun _=>?_,fun h2=>absurd (hoth3 w k4) (by omega)⟩
     have kh:=zf H B ⟨w,t⟩;dsimp only at kh;rw [hoth3 w k4] at kh;have wn:=q ⟨w,t⟩
     by_cases vl:((H.induce B).qa ⟨w,t⟩).card=3
     .
      have v:H.qa w∩H.qc B=∅:=_c0.mp (by omega)
      rw [i,v,_uE,kn];exact (j ⟨w,t⟩).1 vl
     .
      have vm:((H.induce B).qa ⟨w,t⟩).card=2:=by omega
      have v8:(H.qa w∩H.qc B).card=1:=by omega
      obtain ⟨ew,ks⟩:=_c1.mp v8
      have v7:ew∈H.qa w∩H.qc B:=by rw [ks];simp
      obtain ⟨vp,kl⟩:=_mN.mp v7;have vi:uB ⟨ew,kl⟩=⟨w,t⟩:=_sE (kj ⟨ew,kl⟩ w t vp).symm
      rw [i,ks,_iU,kn,_iS,_uS,
        kg ew kl,vi]
      exact (j ⟨w,t⟩).2 vm
   .
    obtain ⟨e,p,kp⟩:=qa6 hconn r t;set Ce:=(qq hconn r p)ᶜ;have k4:w≠r:=fun h=>t (h▸k2)
    refine ⟨fun _=>?_,fun h2=>absurd (hoth3 w k4) (by omega)⟩
    have y:H.qc Ce={e}:=by rw [qp];exact (ze hconn r p).2
    have i:H.qa w =
      ((H.induce Ce).qa ⟨w,kp⟩).image Subtype.val∪(H.qa w∩H.qc Ce):=by
     rw [zg];exact (_sUI _ _).symm
    have v6:(((H.induce Ce).qa ⟨w,kp⟩).image Subtype.val).image col =
      ((H.induce Ce).qa ⟨w,kp⟩).image (c ⟨e,p⟩):=by
     ext z;simp only [_mG];constructor
     .
      rintro ⟨f,⟨⟨f',h1,h2⟩,hf',rfl⟩,rfl⟩;exact ⟨⟨f',h1,h2⟩,hf',(k5 ⟨e,p⟩ f' ⟨h1,h2⟩).symm⟩
     .
      rintro ⟨⟨f',h1,h2⟩,hf',rfl⟩;exact ⟨f',⟨⟨f',h1,h2⟩,hf',rfl⟩,k5 ⟨e,p⟩ f' ⟨h1,h2⟩⟩
    by_cases vb:w=(xC ⟨e,p⟩).1
    .
     have vf:(⟨w,kp⟩:{w:V // w∈Ce})=xC ⟨e,p⟩:=_sE vb;have vz:e∈H.qa w:=vb▸hexC ⟨e,p⟩
     have v:H.qa w∩H.qc Ce={e}:=by rw [y];ext f;simp [vz]
     rw [i,v,_iU,v6,_iS,_uS,
       kg e p,vf]
     have v4:=(v9 ⟨e,p⟩ (xC ⟨e,p⟩)).2 (hEndC ⟨e,p⟩).2.2.1;rwa [vk ⟨e,p⟩] at v4
    .
     have v:H.qa w∩H.qc Ce=∅:=by
      rw [y];ext f;simp only [_mN,_mS,_nMe,iff_false];rintro ⟨hf,wl⟩;rw [wl] at hf;exact vb (ki ⟨e,p⟩ w kp hf)
     rw [i,v,_uE,v6]
     exact (v9 ⟨e,p⟩ ⟨w,kp⟩).1
      ((hEndC ⟨e,p⟩).2.2.2 ⟨w,kp⟩ (fun h=>vb (_cA Subtype.val h)))
theorem qc8 (Bsys:Finset (Finset (Fin 13)))
  (v0:_STS Bsys)
  (ky:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G:qe W F),G.jr->G.q4->G.qj ->
   ∃ col:F->Fin 13,G.zp Bsys col)
  (kx:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (B:qe W F),B.jr->B.qj->B.zs ->
   ∀ (r:W),r∈B.qr->∀ (v1:Fin 13),
   ∃ (col:F->Fin 13) (kz:W->Fin 13),B.q0 Bsys col kz/\kz r=v1) :
  ∀ (n:ℕ) {V E:Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (G:qe V E),
   Fintype.card V=n->G.jr->G.q4 ->
   ∃ col:E->Fin 13,G.zp Bsys col:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro V E _ _ _ _ G o t p
  classical
  by_cases k:G.qj
  . exact ky G t p k
  .
   by_cases q:G.jj
   .
    unfold qj at k;push Not at k;obtain ⟨S,ke,k4,kw⟩:=k;have ku:=q S ke k4
    have k3:(G.qc S).card=1:=by omega
    obtain ⟨b,x⟩:=_c1.mp k3
    have kn:b∈G.qc S:=by rw [x];simp
    have ko:∃ (u:V) (v:V),u∈S/\v∈Sᶜ/\b∈G.qa u/\b∈G.qa v:=by
     rcases (qd _ _ _).mp kn with ⟨h1,h2⟩ | ⟨h1,h2⟩
     .
      exact ⟨(G.ends b).1,(G.ends b).2,h1,_mC.mpr h2,
       (qb _ _ _).mpr (Or.inl rfl),(qb _ _ _).mpr (Or.inr rfl)⟩
     .
      exact ⟨(G.ends b).2,(G.ends b).1,h2,_mC.mpr h1,
       (qb _ _ _).mpr (Or.inr rfl),(qb _ _ _).mpr (Or.inl rfl)⟩
    obtain ⟨u,v,k2,i,kg,kh⟩:=ko
    have k1:G.qc Sᶜ={b}:=by rw [qp];exact x
    have f:(G.induce S).xm ⟨u,k2⟩ :=
     z2 t q x k2 kg (fun w _=>p w)
    have y:(G.induce Sᶜ).xm ⟨v,i⟩ :=
     z2 t q k1 i kh (fun w _=>p w)
    obtain ⟨kt,kj,kk,kr⟩ :=
     j9 Bsys v0 kx _ (G.induce S) ⟨u,k2⟩ rfl f 0
    obtain ⟨kv,kq,kp,kl⟩ :=
     j9 Bsys v0 kx _ (G.induce Sᶜ) ⟨v,i⟩ rfl y 0
    obtain ⟨col,kz,_⟩:=qbs Bsys x k2 i kg kh
     (fun w k9=>f.2.2.2 w (fun h=>k9 (_cA Subtype.val h)))
     (fun w k9=>y.2.2.2 w (fun h=>k9 (_cA Subtype.val h)))
     f.2.2.1 y.2.2.1 kk kp 0 kr kl
    exact ⟨col,kz⟩
   .
    unfold jj at q;push Not at q;obtain ⟨U,kb,k6,ks⟩:=q
    have a:G.qc U=∅:=_c0.mp (by omega)
    have g:G.qc Uᶜ=∅:=by rw [qp];exact a
    have kd:(G.induce U).q4:=fun w=>by
     have l:=zf G U w;rw [a,_iEm,_cE,p w.1] at l;omega
    have k5:(G.induce Uᶜ).q4:=fun w=>by
     have l:=zf G Uᶜ w;rw [g,_iEm,_cE,p w.1] at l;omega
    have kf:Fintype.card {w:V // w∈U} < n:=o▸qad k6
    have ka:Fintype.card {w:V // w∈Uᶜ} < n:=o▸qad (by simpa using kb)
    obtain ⟨k7,km⟩:=ih _ kf (G.induce U) rfl (qb0 t U) kd;obtain ⟨k8,ki⟩:=ih _ ka (G.induce Uᶜ) rfl (qb0 t Uᶜ) k5
    let col:E->Fin 13:=fun e =>
     if h1:(G.ends e).1∈U/\(G.ends e).2∈U then k7 ⟨e,h1⟩
     else if h2:(G.ends e).1∈Uᶜ/\(G.ends e).2∈Uᶜ then k8 ⟨e,h2⟩
     else 0
    refine ⟨col,fun w=>?_⟩
    by_cases m:w∈U
    .
     have c:G.qa w=((G.induce U).qa ⟨w,m⟩).image Subtype.val:=by
      have:=zg G U ⟨w,m⟩
      rw [a,_sEm] at this;exact this.symm
     have k0:(G.qa w).image col=((G.induce U).qa ⟨w,m⟩).image k7:=by
      rw [c];ext z;simp only [_mG];constructor
      . rintro ⟨e,⟨⟨e',h1,h2⟩,he',rfl⟩,rfl⟩;exact ⟨⟨e',h1,h2⟩,he',by simp [col,h1,h2]⟩
      . rintro ⟨⟨e',h1,h2⟩,he',rfl⟩;exact ⟨e',⟨⟨e',h1,h2⟩,he',rfl⟩,by simp [col,h1,h2]⟩
     rw [k0];exact km ⟨w,m⟩
    .
     have j:w∈Uᶜ:=_mC.mpr m
     have c:G.qa w=((G.induce Uᶜ).qa ⟨w,j⟩).image Subtype.val:=by
      have:=zg G Uᶜ ⟨w,j⟩
      rw [g,_sEm] at this;exact this.symm
     have k0:(G.qa w).image col=((G.induce Uᶜ).qa ⟨w,j⟩).image k8:=by
      rw [c];ext z;simp only [_mG];constructor
      .
       rintro ⟨e,⟨⟨e',h1,h2⟩,he',rfl⟩,rfl⟩;have kc:¬((G.ends e').1∈U/\(G.ends e').2∈U):=fun h=>_mC.mp h1 h.1
       exact ⟨⟨e',h1,h2⟩,he',by dsimp only [col];rw [dif_neg kc,dif_pos ⟨h1,h2⟩]⟩
      .
       rintro ⟨⟨e',h1,h2⟩,he',rfl⟩;have kc:¬((G.ends e').1∈U/\(G.ends e').2∈U):=fun h=>_mC.mp h1 h.1
       exact ⟨e',⟨⟨e',h1,h2⟩,he',rfl⟩,by dsimp only [col];rw [dif_neg kc,dif_pos ⟨h1,h2⟩]⟩
     rw [k0];exact ki ⟨w,j⟩
noncomputable def zz {m:ℕ} (G:SimpleGraph (Fin m)) :
  qe (Fin m) G.edgeSet where
 ends e:=e.1.out
 loopless e:=by
  have q:G.Adj e.1.out.1 e.1.out.2:=by
   have r:s(e.1.out.1,e.1.out.2)∈G.edgeSet:=by
    have p:s(e.1.out.1,e.1.out.2)=e.1:=Quot.out_eq e.1;rw [p];exact e.2
   exact G.mem_edgeSet.mp r
  exact G.ne_of_adj q
lemma jo {m:ℕ} (G:SimpleGraph (Fin m)) (e:G.edgeSet) :
  s(((zz G).ends e).1,((zz G).ends e).2)=(e:Sym2 (Fin m)) :=
 Quot.out_eq e.1
lemma qba {m:ℕ} (G:SimpleGraph (Fin m)) :
  (zz G).jr:=by
 intro e₁ e₂ h;rw [jo,jo] at h;exact _sE h
lemma xu {m:ℕ} (G:SimpleGraph (Fin m))
  [Fintype G.edgeSet] [DecidableEq G.edgeSet] (v:Fin m) (e:G.edgeSet) :
  e∈(zz G).qa v↔(e:Sym2 (Fin m))∈G.incidenceSet v:=by
 rw [qb]
 change ((zz G).ends e).1=v\/((zz G).ends e).2=v ↔
  (e:Sym2 (Fin m))∈G.edgeSet/\v∈(e:Sym2 (Fin m))
 constructor
 .
  intro h
  refine ⟨e.2,?_⟩
  rw [← jo G e,Sym2.mem_iff];exact h.imp Eq.symm Eq.symm
 .
  rintro ⟨_,hv⟩;rw [← jo G e,Sym2.mem_iff] at hv;exact hv.imp Eq.symm Eq.symm
lemma qd2 {m:ℕ} (G:SimpleGraph (Fin m))
  [Fintype G.edgeSet] [DecidableEq G.edgeSet]
  (x:∀ v,(G.neighborSet v).ncard=3) :
  (zz G).q4:=by
 intro v
 classical
 have p:(G.neighborSet v).toFinset.card=3:=by
  rw [← Set.ncard_eq_toFinset_card'];exact x v
 rw [← p]
 refine _cB (fun e _=>(zz G).q3 e v) ?_ ?_ ?_
 .
  intro e he;rw [Set.mem_toFinset,SimpleGraph.mem_neighborSet];have u:=za he
  have q:s(v,(zz G).q3 e v)∈G.edgeSet:=by
   rw [← u.2.2.2,jo];exact e.2
  exact G.mem_edgeSet.mp q
 .
  intro e₁ he₁ e₂ he₂ heq;apply qba G;rw [(za he₁).2.2.2,(za he₂).2.2.2,heq]
 .
  intro w hw;rw [Set.mem_toFinset,SimpleGraph.mem_neighborSet] at hw;let e:G.edgeSet:=⟨s(v,w),G.mem_edgeSet.mpr hw⟩
  have r:e∈(zz G).qa v:=by
   rw [xu]
   exact ⟨e.2,by simp [e]⟩
  refine ⟨e,r,?_⟩
  have t:s(v,(zz G).q3 e v)=s(v,w):=by
   rw [← (za r).2.2.2,jo]
  rcases _yI.mp t with ⟨_,h2⟩ | ⟨h1,h2⟩
  . exact h2
  . exact False.elim (G.ne_of_adj hw h1)
theorem qcx (Bsys:Finset (Finset (Fin 13)))
  (w:_STS Bsys)
  (q:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G:qe W F),G.jr->G.q4->G.qj ->
   ∃ col:F->Fin 13,G.zp Bsys col)
  (t:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (B:qe W F),B.jr->B.qj->B.zs ->
   ∀ (r:W),r∈B.qr->∀ (x:Fin 13),
   ∃ (col:F->Fin 13) (u:W->Fin 13),B.q0 Bsys col u/\u r=x) :
  OMA.S_opg_universal_steiner_triple_systems.IsUniversal Bsys:=by
 intro m G p
 classical
 obtain ⟨col,u⟩:=qc8 Bsys w q t m
  (zz G) (Fintype.card_fin m) (qba G) (qd2 G p)
 refine ⟨col,fun v=>⟨((zz G).qa v).image col,u v,?_⟩⟩
 ext c
 simp only [Set.mem_image,Set.mem_ofPred_eq,mem_coe,_mG,
  xu]
theorem qez (S:Finset (Finset (Fin 13))) (q:zc S)
  {G:qe V E} (p:G.q4) (r:G.zw) (e0:E) (c_target:Fin 13) :
  ∃ color:E->Fin 13,G.zp S color/\color e0=c_target:=by
 obtain ⟨D⟩:=xv p r e0;exact qar S q c_target p D
theorem qds (S:Finset (Finset (Fin 13))) (km:zc S) :
  ∀ n:ℕ,∀ {V E:Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (G:qe V E),
   Fintype.card V=n->G.q4->G.qj->∀ (e0:E) (c_target:Fin 13),
   ∃ color:E->Fin 13,G.zp S color/\color e0=c_target:=by
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih =>
  intro V E _ _ _ _ G kb i k6 e0 c_target
  by_cases k9:G.zw
  . exact qez S km i k9 e0 c_target
  .
   unfold zw at k9;push Not at k9;obtain ⟨U,hU,ki,kk⟩:=k9
   have kf:Uᶜ.Nonempty:=_nNe.mpr
    (fun h=>ki (by rw [← compl_compl U,h,compl_empty]))
   have kl:2 ≤ (G.qc U).card:=k6 U hU kf
   have ke:(G.qc U).card=2:=by omega
   obtain ⟨e₁,e₂,kh,j⟩:=_c2.mp ke;have a:e₁∈G.qc U:=j▸_mIs e₁ {e₂};have b:e₂∈G.qc U:=j▸_mIm (_mSs e₂);have k2:G.qc Uᶜ={e₁,e₂}:=(G.qp U).trans j;have w:e₁∈G.qc Uᶜ:=(G.qp U).symm▸a;have x:e₂∈G.qc Uᶜ:=(G.qp U).symm▸b
   obtain ⟨_,_,g,f⟩:=j7 i k6 hU kf kh j;let G_L:=G.z6 U e₁ e₂ a b g;let G_R:=G.z6 Uᶜ e₁ e₂ w x f;have k1:Fintype.card ↥U < n:=kb▸j8 kf
   have k0:Fintype.card ↥Uᶜ < n:=kb▸j8 (by rwa [compl_compl])
   have o:G_L.q4:=je i j a b g;have k:G_R.q4:=je i k2 w x f;have m:G_L.qj:=zi k6 kf j a b g
   have l:G_R.qj :=
    zi k6 (by rwa [compl_compl]) k2 w x f
   have k3:∀ (p:Option ↥(G.qg U)->Fin 13)
     (q:Option ↥(G.qg Uᶜ)->Fin 13),
     G_L.zp S p->G_R.zp S q->p none=q none ->
     let color:E->Fin 13:=fun e =>
      if hL:e∈G.qg U then p (some ⟨e,hL⟩)
      else if hR:e∈G.qg Uᶜ then q (some ⟨e,hR⟩)
      else p none
     G.zp S color:=by
    intro p q t u c color v
    have ka:∀ e:E,e∈G.qg U->e∉G.qg Uᶜ:=by
     intro e h1 h2;rw [qi] at h1 h2;exact (_mC.mp h2.1) h1.1
    have k4:e₁∉G.qg U:=by
     intro hm;rw [qi] at hm;rw [qd] at a;tauto
    have k8:e₁∉G.qg Uᶜ:=by
     intro hm;rw [qi] at hm;rw [qd] at w;tauto
    have k7:e₂∉G.qg U:=by
     intro hm;rw [qi] at hm;rw [qd] at b;tauto
    have k5:e₂∉G.qg Uᶜ:=by
     intro hm;rw [qi] at hm;rw [qd] at x;tauto
    by_cases hv:v∈U
    .
     have kc:=zx j a b g p color
      (fun e he=>by dsimp only [color];rw [dif_pos he])
      (by dsimp only [color];rw [dif_neg k4,dif_neg k8])
      (by dsimp only [color];rw [dif_neg k7,dif_neg k5])
      ⟨v,hv⟩
     rw [kc];exact t ⟨v,hv⟩
    .
     have kj:v∈Uᶜ:=_mC.mpr hv
     have kc:=zx k2 w x f q color
      (fun e he=>by
       dsimp only [color]
       rw [dif_neg (fun hL=>ka e hL he),dif_pos he])
      (by dsimp only [color];rw [dif_neg k4,dif_neg k8,c])
      (by dsimp only [color];rw [dif_neg k7,dif_neg k5,c])
      ⟨v,kj⟩
     rw [kc];exact u ⟨v,kj⟩
   by_cases kd:e0∈G.qg U
   .
    obtain ⟨p,t,r⟩:=ih _ k1 G_L rfl o m (some ⟨e0,kd⟩) c_target;obtain ⟨q,u,y⟩:=ih _ k0 G_R rfl k l none (p none)
    refine ⟨_,k3 p q t u y.symm,?_⟩
    rw [dif_pos kd,r]
   .
    by_cases kg:e0∈G.qg Uᶜ
    .
     obtain ⟨q,u,y⟩:=ih _ k0 G_R rfl k l (some ⟨e0,kg⟩) c_target;obtain ⟨p,t,r⟩:=ih _ k1 G_L rfl o m none (q none)
     refine ⟨_,k3 p q t u r,?_⟩
     rw [dif_neg kd,dif_pos kg,y]
    .
     obtain ⟨p,t,r⟩:=ih _ k1 G_L rfl o m none c_target;obtain ⟨q,u,y⟩:=ih _ k0 G_R rfl k l none c_target;have c:p none=q none:=r.trans y.symm
     refine ⟨_,k3 p q t u c,?_⟩
     rw [dif_neg kd,dif_neg kg,r]
theorem qcs (S:Finset (Finset (Fin 13))) (hCfg:zc S)
  {G:qe V E} (hcubic:G.q4) (h2ec:G.qj) (e0:E) (c_target:Fin 13) :
  ∃ color:E->Fin 13,G.zp S color/\color e0=c_target :=
 qds S hCfg (Fintype.card V) G rfl hcubic h2ec e0 c_target
lemma j5 {G:qe V E}
  {U:Finset V} {e₁ e₂:E}
  (b:G.qc U={e₁,e₂})
  (x:e₁∈G.qc U) (y:e₂∈G.qc U)
  (a:G.ql U e₁≠G.ql U e₂)
  (colL:Option ↥(G.qg U)->Fin 13) (col:E->Fin 13)
  (w:∀ (e:E) (he:e∈G.qg U),col e=colL (some ⟨e,he⟩))
  (u:↥U) (hu1:u.1=G.ql U e₁) :
  ((G.qa u.1).erase e₁).image col =
   (((G.z6 U e₁ e₂ x y a).qa u).erase none).image colL:=by
 ext c;simp only [_mG,_mE];constructor
 .
  rintro ⟨e,⟨r,he⟩,rfl⟩
  have q:e∉G.qc U:=by
   intro hc;rw [b,_mI,_mS] at hc
   rcases hc with rfl | rfl
   . exact r rfl
   . exact a (hu1.symm.trans ((qn y u.2).mp he))
  have p:e∈G.qg U:=by
   rw [qi];rw [qd] at q;rw [qb] at he
   rcases he with ha | hb
   . exact ⟨ha.symm▸u.2,by by_contra hn;exact q (Or.inl ⟨ha.symm▸u.2,hn⟩)⟩
   . exact ⟨by by_contra hn;exact q (Or.inr ⟨hn,hb.symm▸u.2⟩),hb.symm▸u.2⟩
  refine ⟨some ⟨e,p⟩,⟨by simp,?_⟩,(w e p).symm⟩
  rw [qb] at he ⊢
  rcases he with ha | hb;exact Or.inl (_sE ha);exact Or.inr (_sE hb)
 .
  rintro ⟨oe,⟨t,v⟩,rfl⟩
  rcases oe with _ | ⟨e,p⟩
  . exact absurd rfl t
  .
   have r:e≠e₁:=by
    rintro rfl;rw [qi] at p;rw [qd] at x;tauto
   refine ⟨e,⟨r,?_⟩,w e p⟩
   rw [qb] at v ⊢
   rcases v with ha | hb;exact Or.inl (_cA Subtype.val ha);exact Or.inr (_cA Subtype.val hb)
omit [Fintype V] in
lemma jx {G:qe V E}
  {U:Finset V} {e₁ e₂:E}
  (b:G.qc U={e₁,e₂})
  (x:e₁∈G.qc U) (y:e₂∈G.qc U)
  (a:G.ql U e₁≠G.ql U e₂)
  (colL:Option ↥(G.qg U)->Fin 13) (col:E->Fin 13)
  (w:∀ (e:E) (he:e∈G.qg U),col e=colL (some ⟨e,he⟩))
  (u:↥U) (hu2:u.1=G.ql U e₂) :
  ((G.qa u.1).erase e₂).image col =
   (((G.z6 U e₁ e₂ x y a).qa u).erase none).image colL:=by
 ext c;simp only [_mG,_mE];constructor
 .
  rintro ⟨e,⟨r,he⟩,rfl⟩
  have q:e∉G.qc U:=by
   intro hc;rw [b,_mI,_mS] at hc
   rcases hc with rfl | rfl
   . exact a.symm (hu2.symm.trans ((qn x u.2).mp he))
   . exact r rfl
  have p:e∈G.qg U:=by
   rw [qi];rw [qd] at q;rw [qb] at he
   rcases he with ha | hb
   . exact ⟨ha.symm▸u.2,by by_contra hn;exact q (Or.inl ⟨ha.symm▸u.2,hn⟩)⟩
   . exact ⟨by by_contra hn;exact q (Or.inr ⟨hn,hb.symm▸u.2⟩),hb.symm▸u.2⟩
  refine ⟨some ⟨e,p⟩,⟨by simp,?_⟩,(w e p).symm⟩
  rw [qb] at he ⊢
  rcases he with ha | hb;exact Or.inl (_sE ha);exact Or.inr (_sE hb)
 .
  rintro ⟨oe,⟨t,v⟩,rfl⟩
  rcases oe with _ | ⟨e,p⟩
  . exact absurd rfl t
  .
   have r:e≠e₂:=by
    rintro rfl;rw [qi] at p;rw [qd] at y;tauto
   refine ⟨e,⟨r,?_⟩,w e p⟩
   rw [qb] at v ⊢
   rcases v with ha | hb;exact Or.inl (_cA Subtype.val ha);exact Or.inr (_cA Subtype.val hb)
omit [Fintype V] in
lemma j4 {G:qe V E}
  {U:Finset V} {e₁ e₂ e0:E}
  (l:G.qc U={e₁,e₂})
  (g:e₁∈G.qc U) (i:e₂∈G.qc U)
  (k:G.ql U e₁≠G.ql U e₂)
  (j:e0∈G.qg U)
  (colL:Option ↥(G.qg U)->Fin 13) (col:E->Fin 13)
  (a:∀ (e:E) (he:e∈G.qg U),col e=colL (some ⟨e,he⟩))
  (b:col e₁=colL none) (f:col e₂=colL none)
  (u:↥U) :
  ((G.qa u.1).erase e0).image col =
   (((G.z6 U e₁ e₂ g i k).qa u).erase (some ⟨e0,j⟩)).image colL:=by
 ext c;simp only [_mG,_mE];constructor
 .
  rintro ⟨e,⟨t,he⟩,rfl⟩
  by_cases p:e∈G.qc U
  .
   rw [l,_mI,_mS] at p
   rcases p with rfl | rfl
   .
    have y:=(qn g u.2).mp he
    exact ⟨none,⟨by simp,(qb _ _ _).mpr (Or.inl (_sE y.symm))⟩,b.symm⟩
   .
    have x:=(qn i u.2).mp he
    exact ⟨none,⟨by simp,(qb _ _ _).mpr (Or.inr (_sE x.symm))⟩,f.symm⟩
  .
   have q:e∈G.qg U:=by
    rw [qi];rw [qd] at p;rw [qb] at he
    rcases he with ha | hb
    . exact ⟨ha.symm▸u.2,by by_contra hn;exact p (Or.inl ⟨ha.symm▸u.2,hn⟩)⟩
    . exact ⟨by by_contra hn;exact p (Or.inr ⟨hn,hb.symm▸u.2⟩),hb.symm▸u.2⟩
   refine ⟨some ⟨e,q⟩,⟨fun h=>t (_cA Subtype.val (Option.some.inj h)),?_⟩,(a e q).symm⟩
   rw [qb] at he ⊢
   rcases he with ha | hb;exact Or.inl (_sE ha);exact Or.inr (_sE hb)
 .
  rintro ⟨oe,⟨t,w⟩,rfl⟩
  rcases oe with _ | ⟨e,q⟩
  .
   rw [qb] at w
   rcases w with h1 | h2
   .
    have y:u.1=G.ql U e₁:=(_cA Subtype.val h1).symm
    have r:e₁≠e0:=by rintro rfl;rw [qi] at j;rw [qd] at g;tauto
    exact ⟨e₁,⟨r,y.symm▸qz g⟩,b⟩
   .
    have x:u.1=G.ql U e₂:=(_cA Subtype.val h2).symm
    have v:e₂≠e0:=by rintro rfl;rw [qi] at j;rw [qd] at i;tauto
    exact ⟨e₂,⟨v,x.symm▸qz i⟩,f⟩
  .
   refine ⟨e,⟨fun h=>t (_cA some (_sE h)),?_⟩,a e q⟩
   rw [qb] at w ⊢
   rcases w with ha | hb;exact Or.inl (_cA Subtype.val ha);exact Or.inr (_cA Subtype.val hb)
lemma qbm {G:qe V E}
  (ky:G.q4) (v4:G.qj)
  {e0:E} (v1:G.z4 e0)
  (kx:∀ W:Finset V,W.Nonempty->Wᶜ.Nonempty->(G.qc W).card=2->e0∉G.qc W)
  {U:Finset V} {e₁ e₂:E} (v3:G.qc U={e₁,e₂})
  (kv:e₁∈G.qc U) (kw:e₂∈G.qc U)
  (kz:G.ql U e₁≠G.ql U e₂)
  (v0:e0∈G.qg U) (v5:2 < U.card)
  (v2:∀ W:Finset V,Wᶜ.Nonempty->(G.qc W).card=2->e0∈G.qg W->U.card ≤ W.card) :
  (G.z6 U e₁ e₂ kv kw kz).z4 (some ⟨e0,v0⟩):=by
 set xL:=G.ql U e₁;set yL:=G.ql U e₂;have kd:xL∈U:=zh kv;have k7:yL∈U:=zh kw;have kc:e₁∈G.qa xL:=qz kv;have kb:e₂∈G.qa yL:=qz kw
 have x:∀ f:↥(G.qg U),f.1≠e0 ->
   s((G.ends f.1).1,(G.ends f.1).2)≠s(xL,yL):=by
  intro ⟨f,hfU⟩ hfne0 v
  have kl:f∈G.qa xL:=by
   rw [qb];rcases _yI.mp v with ⟨h1,_⟩ | ⟨_,h2⟩;exact Or.inl h1;exact Or.inr h2
  have kj:f∈G.qa yL:=by
   rw [qb];rcases _yI.mp v with ⟨_,h2⟩ | ⟨h1,_⟩;exact Or.inr h2;exact Or.inl h1
  have kg:f≠e₁:=by rintro rfl;rw [qi] at hfU;rw [qd] at kv;tauto
  have kk:f≠e₂:=by rintro rfl;rw [qi] at hfU;rw [qd] at kw;tauto
  set U':Finset V:=(U.erase xL).erase yL;have k2:yL∈U.erase xL:=_mE.mpr ⟨kz.symm,k7⟩
  have ke:U'.card=U.card - 2:=by
   rw [_cEr k2,_cEr kd];omega
  have k:U'.Nonempty:=_cPs.mp (by omega)
  have t:U'ᶜ.Nonempty:=⟨xL,_mC.mpr (fun m=>Finset.notMem_erase xL U (Finset.mem_of_mem_erase m))⟩;have p:U' ⊆ U:=(Finset.erase_subset yL _).trans (Finset.erase_subset xL U)
  have q:G.qc U' ⊆
    (((G.qa xL).erase e₁).erase f)∪(((G.qa yL).erase e₂).erase f):=by
   intro e he
   have j:e≠e₁:=by
    intro h;rw [h] at he
    have r:(G.ends e₁).1∉U'/\(G.ends e₁).2∉U':=by
     rcases (qd _ _ _).mp kv with ⟨l,h2nU⟩ | ⟨h1nU,k9⟩
     .
      have k1:(G.ends e₁).1=xL:=by unfold xL ql;rw [if_pos l]
      exact ⟨k1▸fun m=>Finset.notMem_erase xL U (Finset.mem_of_mem_erase m),fun m=>h2nU (p m)⟩
     .
      have k0:(G.ends e₁).2=xL:=by unfold xL ql;rw [if_neg h1nU]
      exact ⟨fun m=>h1nU (p m),k0▸fun m=>Finset.notMem_erase xL U (Finset.mem_of_mem_erase m)⟩
    rcases (qd _ _ _).mp he with ⟨ha,_⟩ | ⟨_,hb⟩;exact r.1 ha;exact r.2 hb
   have g:e≠e₂:=by
    intro h;rw [h] at he
    have r:(G.ends e₂).1∉U'/\(G.ends e₂).2∉U':=by
     rcases (qd _ _ _).mp kw with ⟨l,h2nU⟩ | ⟨h1nU,k9⟩
     .
      have k4:(G.ends e₂).1=yL:=by unfold yL ql;rw [if_pos l]
      exact ⟨k4▸Finset.notMem_erase yL _,fun m=>h2nU (p m)⟩
     .
      have o:(G.ends e₂).2=yL:=by unfold yL ql;rw [if_neg h1nU]
      exact ⟨fun m=>h1nU (p m),o▸Finset.notMem_erase yL _⟩
    rcases (qd _ _ _).mp he with ⟨ha,_⟩ | ⟨_,hb⟩;exact r.1 ha;exact r.2 hb
   have n:e≠f:=by
    intro h;rw [h] at he
    have r:(G.ends f).1∉U'/\(G.ends f).2∉U':=by
     rcases _yI.mp v with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact ⟨h1▸fun m=>Finset.notMem_erase xL U (Finset.mem_of_mem_erase m),h2▸Finset.notMem_erase yL _⟩
     . exact ⟨h1▸Finset.notMem_erase yL _,h2▸fun m=>Finset.notMem_erase xL U (Finset.mem_of_mem_erase m)⟩
    rcases (qd _ _ _).mp he with ⟨ha,_⟩ | ⟨_,hb⟩;exact r.1 ha;exact r.2 hb
   have k3:e∈G.qa xL\/e∈G.qa yL:=by
    have c:e∉G.qc U:=by rw [v3,_mI,_mS];rintro (h | h);exact j h;exact g h
    rw [qd] at he c
    rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    .
     have k9:(G.ends e).2∈U:=by by_contra hn;exact c (Or.inl ⟨p h1,hn⟩)
     by_cases o:(G.ends e).2=yL
     . exact Or.inr ((qb _ _ _).mpr (Or.inr o))
     .
      by_cases k0:(G.ends e).2=xL
      . exact Or.inl ((qb _ _ _).mpr (Or.inr k0))
      . exact absurd (_mE.mpr ⟨o,_mE.mpr ⟨k0,k9⟩⟩) h2
    .
     have l:(G.ends e).1∈U:=by by_contra hn;exact c (Or.inr ⟨hn,p h2⟩)
     by_cases k4:(G.ends e).1=yL
     . exact Or.inr ((qb _ _ _).mpr (Or.inl k4))
     .
      by_cases k1:(G.ends e).1=xL
      . exact Or.inl ((qb _ _ _).mpr (Or.inl k1))
      . exact absurd (_mE.mpr ⟨k4,_mE.mpr ⟨k1,l⟩⟩) h1
   rw [_mUn]
   rcases k3 with hx | hy
   . left;exact _mE.mpr ⟨n,_mE.mpr ⟨j,hx⟩⟩
   . right;exact _mE.mpr ⟨n,_mE.mpr ⟨g,hy⟩⟩
  have ko:(((G.qa xL).erase e₁).erase f).card=1:=by
   rw [_cEr (_mE.mpr ⟨kg,kl⟩),_cEr kc,ky xL]
  have ki:(((G.qa yL).erase e₂).erase f).card=1:=by
   rw [_cEr (_mE.mpr ⟨kk,kj⟩),_cEr kb,ky yL]
  have ku:(G.qc U').card ≤ 2 :=
   (_cL q).trans ((Finset.card_union_le _ _).trans (by omega))
  have kr:=v4 U' k t
  have i:(G.qc U').card=2:=by omega
  have u:e0∉G.qc U':=kx U' k t i
  have h0_inU':e0∈G.qg U':=by
   rw [qi] at v0 ⊢
   have w:¬((G.ends e0).1∉U'/\(G.ends e0).2∉U'):=by
    intro ⟨h1n,h2n⟩
    have k5:(G.ends e0).1=xL\/(G.ends e0).1=yL:=by
     by_contra h;push Not at h;exact h1n (_mE.mpr ⟨h.2,_mE.mpr ⟨h.1,v0.1⟩⟩)
    have k6:(G.ends e0).2=xL\/(G.ends e0).2=yL:=by
     by_contra h;push Not at h;exact h2n (_mE.mpr ⟨h.2,_mE.mpr ⟨h.1,v0.2⟩⟩)
    have kf:e0∈G.qa xL:=by
     rw [qb];rcases k5 with h1 | h1 <;> rcases k6 with h2 | h2
     . exact Or.inl h1
     . exact Or.inl h1
     . exact Or.inr h2
     . exact absurd (h1.trans h2.symm) (G.loopless e0)
    have km:e0∈G.qa yL:=by
     rw [qb];rcases k5 with h1 | h1 <;> rcases k6 with h2 | h2
     . exact absurd (h1.trans h2.symm) (G.loopless e0)
     . exact Or.inr h2
     . exact Or.inl h1
     . exact Or.inl h1
    have kn:e0≠e₁:=by rintro rfl;rw [qd] at kv;tauto
    have kh:e0≠e₂:=by rintro rfl;rw [qd] at kw;tauto
    have ka:((G.qa xL).erase e₁).erase f={e0}:=by
     obtain ⟨a,ha⟩:=_c1.mp ko
     have y:e0∈((G.qa xL).erase e₁).erase f :=
      _mE.mpr ⟨hfne0.symm,_mE.mpr ⟨kn,kf⟩⟩
     rw [ha,_mS] at y;rw [ha,y]
    have k8:((G.qa yL).erase e₂).erase f={e0}:=by
     obtain ⟨a,ha⟩:=_c1.mp ki
     have y:e0∈((G.qa yL).erase e₂).erase f :=
      _mE.mpr ⟨hfne0.symm,_mE.mpr ⟨kh,km⟩⟩
     rw [ha,_mS] at y;rw [ha,y]
    rw [ka,k8,Finset.union_idempotent] at q
    have ks:(G.qc U').card ≤ 1:=(_cL q).trans (by simp)
    omega
   rw [qd] at u
   by_cases h1:(G.ends e0).1∈U'
   . exact ⟨h1,by by_contra h2;exact u (Or.inl ⟨h1,h2⟩)⟩
   .
    by_cases h2:(G.ends e0).2∈U'
    . exact False.elim (u (Or.inr ⟨h1,h2⟩))
    . exact False.elim (w ⟨h1,h2⟩)
  have kt:=v2 U' t i h0_inU';omega
 intro a b ha hb v
 rcases a with _ | ⟨ea,hea⟩ <;> rcases b with _ | ⟨eb,heb⟩
 . rfl
 .
  exfalso;have kp:eb≠e0:=fun h=>hb (_cA some (_sE h));apply x ⟨eb,heb⟩ kp
  rcases _yI.mp v with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact _yI.mpr (Or.inl ⟨(_cA Subtype.val h1).symm,(_cA Subtype.val h2).symm⟩)
  . exact _yI.mpr (Or.inr ⟨(_cA Subtype.val h2).symm,(_cA Subtype.val h1).symm⟩)
 .
  exfalso;have kq:ea≠e0:=fun h=>ha (_cA some (_sE h));apply x ⟨ea,hea⟩ kq
  rcases _yI.mp v with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact _yI.mpr (Or.inl ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
  . exact _yI.mpr (Or.inr ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
 .
  apply _cA some;apply _sE;apply v1 ea eb (fun h=>ha (_cA some (_sE h))) (fun h=>hb (_cA some (_sE h)))
  rcases _yI.mp v with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact _yI.mpr (Or.inl ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
  . exact _yI.mpr (Or.inr ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
lemma qa4 (Bsys:Finset (Finset (Fin 13))) (c_h:Fin 13)
  {G:qe V E} (kz:G.q4)
  {U:Finset V} {e₁ e₂ e0:E} (v3:e₁≠e₂)
  (v2:G.qc U={e₁,e₂})
  (kw:e₁∈G.qc U) (ky:e₂∈G.qc U)
  (v0:G.ql U e₁≠G.ql U e₂)
  (kv:e₁∈G.qc Uᶜ) (ku:e₂∈G.qc Uᶜ)
  (kx:G.ql Uᶜ e₁≠G.ql Uᶜ e₂)
  (v1:e0∈G.qg U) (v4:U.card=2)
  {colR:Option ↥(G.qg Uᶜ)->Fin 13} {c₁ c2:Fin 13}
  (hR:(G.z6 Uᶜ e₁ e₂ kv ku kx).zd Bsys none c_h colR c₁ c2) :
  ∃ (col:E->Fin 13) (a₁ a₂:Fin 13),G.zd Bsys e0 c_h col a₁ a₂:=by
 set xL:=G.ql U e₁;set yL:=G.ql U e₂;set xR:=G.ql Uᶜ e₁;set yR:=G.ql Uᶜ e₂;have k:G.qc Uᶜ={e₁,e₂}:=(G.qp U).trans v2
 have x:U={xL,yL}:=by
  refine (_eSC ?_ (by rw [_cP v0,v4])).symm
  intro w hw;rcases (by simpa using hw:w=xL\/w=yL) with rfl | rfl
  exact zh kw;exact zh ky
 have k2:e₁∈G.qa xL:=qz kw;have kc:e₂∈G.qa yL:=qz ky
 have u:((G.ends e0).1=xL/\(G.ends e0).2=yL)\/((G.ends e0).1=yL/\(G.ends e0).2=xL):=by
  rw [qi,x] at v1
  rcases (by simpa using v1.1:(G.ends e0).1=xL\/(G.ends e0).1=yL) with h1 | h1 <;>
  rcases (by simpa using v1.2:(G.ends e0).2=xL\/(G.ends e0).2=yL) with h2 | h2
  . exact absurd (h1.trans h2.symm) (G.loopless e0)
  . exact Or.inl ⟨h1,h2⟩
  . exact Or.inr ⟨h1,h2⟩
  . exact absurd (h1.trans h2.symm) (G.loopless e0)
 have ki:e0∈G.qa xL:=(qb _ _ _).mpr (by rcases u with ⟨h1,_⟩ | ⟨_,h2⟩;exact Or.inl h1;exact Or.inr h2)
 have kl:e0∈G.qa yL:=(qb _ _ _).mpr (by rcases u with ⟨_,h2⟩ | ⟨h1,_⟩;exact Or.inr h2;exact Or.inl h1)
 have ke:e0≠e₁:=by rintro rfl;rw [qi] at v1;rw [qd] at kw;tauto
 have kq:e0≠e₂:=by rintro rfl;rw [qi] at v1;rw [qd] at ky;tauto
 have kt:(((G.qa xL).erase e₁).erase e0).card=1:=by
  rw [_cEr (_mE.mpr ⟨ke,ki⟩),_cEr k2,kz xL]
 obtain ⟨f,k7⟩:=_c1.mp kt
 have ka:f∈((G.qa xL).erase e₁).erase e0:=by rw [k7];simp
 have ⟨hf_ne0,hf_er⟩:=_mE.mp ka;have ⟨hf_ne1,hf_xL⟩:=_mE.mp hf_er
 have o:f≠e₂:=by
  rintro rfl;exact v0 ((qn ky (zh kw)).mp hf_xL)
 have q:f∈G.qg U:=by
  have j:f∉G.qc U:=by rw [v2,_mI,_mS];tauto
  rw [qi];rw [qd] at j;rw [qb] at hf_xL
  rcases hf_xL with h1 | h2
  . exact ⟨h1.symm▸zh kw,by by_contra hn;exact j (Or.inl ⟨h1.symm▸zh kw,hn⟩)⟩
  . exact ⟨by by_contra hn;exact j (Or.inr ⟨hn,h2.symm▸zh kw⟩),h2.symm▸zh kw⟩
 have kk:f∈G.qa yL:=by
  rw [qi,x] at q;rw [qb] at hf_xL ⊢
  rcases hf_xL with h1 | h2
  .
   rcases (by simpa using q.2:(G.ends f).2=xL\/(G.ends f).2=yL) with h2 | h2
   . exact absurd (h1.trans h2.symm) (G.loopless f)
   . exact Or.inr h2
  .
   rcases (by simpa using q.1:(G.ends f).1=xL\/(G.ends f).1=yL) with h1 | h1
   . exact absurd (h1.trans h2.symm) (G.loopless f)
   . exact Or.inl h1
 have a:(G.qa xL).erase e0={e₁,f}:=by
  ext e;simp only [_mE,_mI,_mS];constructor
  .
   rintro ⟨ks,he⟩
   by_cases h1:e=e₁;· exact Or.inl h1
   right
   have:e∈((G.qa xL).erase e₁).erase e0:=_mE.mpr ⟨ks,_mE.mpr ⟨h1,he⟩⟩
   rw [k7] at this;exact _mS.mp this
  . rintro (rfl | rfl);exact ⟨ke.symm,k2⟩;exact ⟨hf_ne0,hf_xL⟩
 have g:(G.qa yL).erase e0={e₂,f}:=by
  have kh:((G.qa yL).erase e0).card=2:=by rw [_cEr kl,kz yL]
  refine (_eSC ?_ (by rw [_cP o.symm,kh])).symm
  intro e he;rcases (by simpa using he:e=e₂\/e=f) with rfl | rfl
  . exact _mE.mpr ⟨kq.symm,kc⟩
  . exact _mE.mpr ⟨hf_ne0,kk⟩
 let col:E->Fin 13:=fun e =>
  if hR':e∈G.qg Uᶜ then colR (some ⟨e,hR'⟩)
  else if e=e₁ then c₁
  else if e=e₂ then c2
  else c_h
 have kd:e₁∉G.qg Uᶜ:=by intro m;rw [qi] at m;rw [qd] at kv;tauto
 have k8:e₂∉G.qg Uᶜ:=by intro m;rw [qi] at m;rw [qd] at ku;tauto
 have kg:f∉G.qg Uᶜ:=by
  intro m;rw [qi] at m q;exact (_mC.mp m.1) q.1
 have y:col e₁=c₁:=by dsimp only [col];rw [dif_neg kd,if_pos rfl]
 have b:col e₂=c2:=by dsimp only [col];rw [dif_neg k8,if_neg v3.symm,if_pos rfl]
 have k0:col f=c_h:=by dsimp only [col];rw [dif_neg kg,if_neg hf_ne1,if_neg o]
 have p:∀ (e:E) (he:e∈G.qg Uᶜ),col e=colR (some ⟨e,he⟩):=fun e he=>by
  dsimp only [col];rw [dif_pos he]
 obtain ⟨k9,kn,ko,r⟩:=hR
 have t:∀ v∈Uᶜ,(G.qa v).image col∈Bsys:=by
  intro v hv
  by_cases k4:v=xR
  .
   have km:=j5 k kv ku kx colR col p ⟨v,hv⟩ k4
   have k5:G.qa v=insert e₁ ((G.qa v).erase e₁) :=
    (_inE (k4.symm▸qz kv)).symm
   rw [k5,_iI,y,km];have i:(⟨v,hv⟩:↥Uᶜ)=⟨xR,zh kv⟩:=_sE k4;rw [i];exact kn
  .
   by_cases k3:v=yR
   .
    have km:=jx k kv ku kx colR col p ⟨v,hv⟩ k3
    have k5:G.qa v=insert e₂ ((G.qa v).erase e₂) :=
     (_inE (k3.symm▸qz ku)).symm
    rw [k5,_iI,b,km];have i:(⟨v,hv⟩:↥Uᶜ)=⟨yR,zh ku⟩:=_sE k3;rw [i];exact ko
   .
    have kr:(G.qa v).image col =
      ((G.z6 Uᶜ e₁ e₂ kv ku kx).qa ⟨v,hv⟩).image colR:=by
     ext c;simp only [_mG];constructor
     .
      rintro ⟨e,he,rfl⟩
      have j:e∉G.qc Uᶜ:=by
       intro hc;rw [k,_mI,_mS] at hc
       rcases hc with rfl | rfl
       . exact k4 ((qn kv hv).mp he)
       . exact k3 ((qn ku hv).mp he)
      have n:e∈G.qg Uᶜ:=by
       rw [qi];rw [qd] at j;rw [qb] at he
       rcases he with ha | hb
       . exact ⟨ha.symm▸hv,by by_contra hn;exact j (Or.inl ⟨ha.symm▸hv,hn⟩)⟩
       . exact ⟨by by_contra hn;exact j (Or.inr ⟨hn,hb.symm▸hv⟩),hb.symm▸hv⟩
      refine ⟨some ⟨e,n⟩,?_,(p e n).symm⟩
      rw [qb] at he ⊢;rcases he with ha | hb;exact Or.inl (_sE ha);exact Or.inr (_sE hb)
     .
      rintro ⟨oe,kb,rfl⟩
      rcases oe with _ | ⟨e,n⟩
      .
       rw [qb] at kb
       rcases kb with h1 | h2
       . exact absurd (_cA Subtype.val h1).symm k4
       . exact absurd (_cA Subtype.val h2).symm k3
      .
       refine ⟨e,?_,p e n⟩
       rw [qb] at kb ⊢;rcases kb with ha | hb;exact Or.inl (_cA Subtype.val ha);exact Or.inr (_cA Subtype.val hb)
    rw [kr];exact k9 ⟨v,hv⟩ (fun h=>k4 (_cA Subtype.val h)) (fun h=>k3 (_cA Subtype.val h))
 have kp:({c2,c₁,c_h}:Finset (Fin 13))={c₁,c2,c_h}:=_inC c2 c₁ {c_h}
 have l:insert c2 (((G.qa xL).erase e0).image col)∈Bsys:=by
  rw [a,_iI,_iS,y,k0,kp];exact r
 have k1:insert c₁ (((G.qa yL).erase e0).image col)∈Bsys:=by
  rw [g,_iI,_iS,b,k0];exact r
 rcases u with ⟨h1,h2⟩ | ⟨h1,h2⟩
 .
  refine ⟨col,c2,c₁,fun v kj kf=>?_,by rw [h1];exact l,by rw [h2];exact k1,by rw [kp];exact r⟩
  refine t v (_mC.mpr fun k6=>?_)
  rw [x] at k6;rcases (by simpa using k6:v=xL\/v=yL) with rfl | rfl
  exact kj h1.symm;exact kf h2.symm
 .
  refine ⟨col,c₁,c2,fun v kj kf=>?_,by rw [h1];exact k1,by rw [h2];exact l,r⟩
  refine t v (_mC.mpr fun k6=>?_)
  rw [x] at k6;rcases (by simpa using k6:v=xL\/v=yL) with rfl | rfl
  exact kf h2.symm;exact kj h1.symm
theorem qbp (Bsys:Finset (Finset (Fin 13)))
  (vx:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G:qe W F) (e0:F) (c_h:Fin 13),G.q4->G.qj->G.zw ->
   G.z4 e0->∃ (col:F->Fin 13) (c₁ c2:Fin 13),G.zd Bsys e0 c_h col c₁ c2)
  (vy:∀ {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G:qe W F),G.q4->G.qj->∀ (e0:F) (vz:Fin 13),
   ∃ col:F->Fin 13,G.zp Bsys col/\col e0=vz) :
  ∀ (n:ℕ) {V E:Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (G:qe V E) (e0:E) (c_h:Fin 13),Fintype.card V=n ->
   G.q4->G.qj->G.z4 e0 ->
   ∃ (col:E->Fin 13) (c₁ c2:Fin 13),G.zd Bsys e0 c_h col c₁ c2:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro V E _ _ _ _ G e0 c_h kk f k0 kg
  classical
  by_cases kp:G.zw
  . exact vx G e0 c_h f k0 kp kg
  .
   by_cases k8:∃ U:Finset V,U.Nonempty/\Uᶜ.Nonempty/\(G.qc U).card=2/\e0∈G.qc U
   .
    obtain ⟨U,hU,km,o,kv⟩:=k8;obtain ⟨ea,eb,v3,kl⟩:=_c2.mp o
    have vn:∃ e₂:E,e0≠e₂/\G.qc U={e0,e₂}:=by
     rw [kl,_mI,_mS] at kv
     rcases kv with rfl | rfl
     . exact ⟨eb,v3,kl⟩
     . exact ⟨ea,v3.symm,by rw [kl,_pC]⟩
    obtain ⟨e₂,vh,x⟩:=vn
    have p:e0∈G.qc U:=by rw [x];simp
    have r:e₂∈G.qc U:=by rw [x];simp
    have m:G.qc Uᶜ={e0,e₂}:=(G.qp U).trans x;have q:e0∈G.qc Uᶜ:=(G.qp U).symm▸p;have t:e₂∈G.qc Uᶜ:=(G.qp U).symm▸r;obtain ⟨_,_,u,w⟩:=j7 f k0 hU km vh x;let G_L:=G.z6 U e0 e₂ p r u;let G_R:=G.z6 Uᶜ e0 e₂ q t w
    have k9:G_L.z4 none:=by
     intro a b ha hb v0
     rcases a with _ | ⟨eA,heA⟩;· exact absurd rfl ha
     rcases b with _ | ⟨eB,heB⟩;· exact absurd rfl hb
     apply _cA some;apply _sE
     have vi:eA≠e0:=by rintro rfl;rw [qi] at heA;rw [qd] at p;tauto
     have vj:eB≠e0:=by rintro rfl;rw [qi] at heB;rw [qd] at p;tauto
     apply kg eA eB vi vj
     rcases _yI.mp v0 with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact _yI.mpr (Or.inl ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
     . exact _yI.mpr (Or.inr ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
    obtain ⟨j,c₁,c2,kf,kw,kt,k7⟩ :=
     ih _ (kk▸j8 km) G_L none c_h rfl
      (je f x p r u) (zi k0 km x p r u) k9
    obtain ⟨k4,k6,l⟩ :=
     vy G_R (je f m q t w)
      (zi k0 (by rwa [compl_compl]) m q t w) none c2
    let col:E->Fin 13:=fun e =>
     if hL:e∈G.qg U then j (some ⟨e,hL⟩)
     else if hR:e∈G.qg Uᶜ then k4 (some ⟨e,hR⟩)
     else c2
    have k5:∀ e:E,e∈G.qg U->e∉G.qg Uᶜ:=fun e h1 h2 =>
     (_mC.mp ((qi _ _ _).mp h2).1) ((qi _ _ _).mp h1).1
    have y:∀ {S:Finset V} {e:E},e∈G.qc S->e∉G.qg S:=fun hc hm=>by
     rcases (qd _ _ _).mp hc with ⟨_,hn⟩ | ⟨hn,_⟩
     . exact hn ((qi _ _ _).mp hm).2
     . exact hn ((qi _ _ _).mp hm).1
    have va:e0∉G.qg U:=y p;have v9:e0∉G.qg Uᶜ:=y q;have kh:e₂∉G.qg U:=y r;have ke:e₂∉G.qg Uᶜ:=y t
    have g:col e₂=c2:=by dsimp only [col];rw [dif_neg kh,dif_neg ke]
    have kc:col e0=c2:=by dsimp only [col];rw [dif_neg va,dif_neg v9]
    have i:∀ (e:E) (he:e∈G.qg U),col e=j (some ⟨e,he⟩):=fun e he=>by
     dsimp only [col];rw [dif_pos he]
    have k2:∀ (e:E) (he:e∈G.qg Uᶜ),col e=k4 (some ⟨e,he⟩):=fun e he=>by
     dsimp only [col];rw [dif_neg (fun h=>k5 e h he),dif_pos he]
    set xL:=G.ql U e0;set yL:=G.ql U e₂;set xR:=G.ql Uᶜ e0
    have kn:insert c₁ (((G.qa xL).erase e0).image col)∈Bsys:=by
     rw [j5 x p r u j col i ⟨xL,zh p⟩ rfl];exact kw
    have ko:insert c2 (((G.qa xR).erase e0).image col)∈Bsys:=by
     have kx:G.qa xR=insert e0 ((G.qa xR).erase e0) :=
      (_inE (qz q)).symm
     have kq:=zx m q t w k4 col k2 (kc.trans l.symm)
      (g.trans l.symm) ⟨xR,zh q⟩
     rw [kx,_iI,kc] at kq;rw [kq];exact k6 ⟨xR,zh q⟩
    have ki:∀ v:V,v≠xL->v≠xR->(G.qa v).image col∈Bsys:=by
     intro v vg hvR
     by_cases k1:v∈U
     .
      by_cases ks:v=yL
      .
       have vu:=jx x p r u j col i ⟨v,k1⟩ ks
       have kx:G.qa v=insert e₂ ((G.qa v).erase e₂) :=
        (_inE (ks.symm▸qz r)).symm
       rw [kx,_iI,g,vu];have vf:(⟨v,k1⟩:↥U)=⟨yL,zh r⟩:=_sE ks;rw [vf];exact kt
      .
       have kq:(G.qa v).image col=(G_L.qa ⟨v,k1⟩).image j:=by
        ext c;simp only [_mG];constructor
        .
         rintro ⟨e,he,rfl⟩
         have ve:e∉G.qc U:=by
          intro hc;rw [x,_mI,_mS] at hc
          rcases hc with rfl | rfl
          . exact vg ((qn p k1).mp he)
          . exact ks ((qn r k1).mp he)
         have kr:e∈G.qg U:=by
          rw [qi];rw [qd] at ve;rw [qb] at he
          rcases he with ha | hb
          . exact ⟨ha.symm▸k1,by by_contra hn;exact ve (Or.inl ⟨ha.symm▸k1,hn⟩)⟩
          . exact ⟨by by_contra hn;exact ve (Or.inr ⟨hn,hb.symm▸k1⟩),hb.symm▸k1⟩
         refine ⟨some ⟨e,kr⟩,?_,(i e kr).symm⟩
         rw [qb] at he ⊢;rcases he with ha | hb;exact Or.inl (_sE ha);exact Or.inr (_sE hb)
        .
         rintro ⟨oe,v8,rfl⟩
         rcases oe with _ | ⟨e,kr⟩
         .
          rw [qb] at v8
          rcases v8 with h1 | h2
          . exact absurd (_cA Subtype.val h1).symm vg
          . exact absurd (_cA Subtype.val h2).symm ks
         .
          refine ⟨e,?_,i e kr⟩
          rw [qb] at v8 ⊢;rcases v8 with ha | hb;exact Or.inl (_cA Subtype.val ha);exact Or.inr (_cA Subtype.val hb)
       rw [kq];exact kf ⟨v,k1⟩ (fun h=>vg (_cA Subtype.val h)) (fun h=>ks (_cA Subtype.val h))
     .
      have kj:v∈Uᶜ:=_mC.mpr k1
      rw [zx m q t w k4 col k2 (kc.trans l.symm)
       (g.trans l.symm) ⟨v,kj⟩]
      exact k6 ⟨v,kj⟩
    have vr:({c2,c₁,c_h}:Finset (Fin 13))={c₁,c2,c_h}:=_inC c2 c₁ {c_h}
    by_cases kz:(G.ends e0).1∈U
    .
     have ka:(G.ends e0).1=xL:=by unfold xL ql;rw [if_pos kz]
     have vo:(G.ends e0).2∉U:=by rcases (qd _ _ _).mp p with ⟨_,hn⟩ | ⟨hn,_⟩;exact hn;exact absurd kz hn
     have kd:(G.ends e0).2=xR:=by unfold xR ql;rw [if_neg (by simp [kz])]
     exact ⟨col,c₁,c2,fun v h1 h2=>ki v (ka▸h1) (kd▸h2),
      ka.symm▸kn,kd.symm▸ko,k7⟩
    .
     have ka:(G.ends e0).1=xR:=by unfold xR ql;rw [if_pos (_mC.mpr kz)]
     have kd:(G.ends e0).2=xL:=by unfold xL ql;rw [if_neg kz]
     exact ⟨col,c2,c₁,fun v h1 h2=>ki v (kd▸h2) (ka▸h1),
      ka.symm▸ko,kd.symm▸kn,vr.symm▸k7⟩
   .
    push Not at k8
    have vb:∃ U:Finset V,Uᶜ.Nonempty/\(G.qc U).card=2/\e0∈G.qg U:=by
     unfold zw at kp;push Not at kp;obtain ⟨W,hW,vl,vw⟩:=kp
     have vk:Wᶜ.Nonempty:=_nNe.mpr
      (fun h=>vl (by rw [← compl_compl W,h,compl_empty]))
     have vv:=k0 W hW vk
     have o:(G.qc W).card=2:=by omega
     have v2:e0∉G.qc W:=k8 W hW vk o;rw [qd] at v2
     by_cases v4:(G.ends e0).1∈W
     . exact ⟨W,vk,o,(qi _ _ _).mpr ⟨v4,by by_contra h2;exact v2 (Or.inl ⟨v4,h2⟩)⟩⟩
     .
      refine ⟨Wᶜ,by rwa [compl_compl],by rwa [qp],(qi _ _ _).mpr
       ⟨_mC.mpr v4,_mC.mpr (fun h2=>v2 (Or.inr ⟨v4,h2⟩))⟩⟩
    let P:ℕ->Prop:=fun k=>∃ U:Finset V,U.card=k/\Uᶜ.Nonempty/\(G.qc U).card=2/\e0∈G.qg U;have ky:∃ k,P k:=let ⟨U,h1,h2,h3⟩:=vb;⟨U.card,U,rfl,h1,h2,h3⟩;obtain ⟨U,v6,km,o,kb⟩:=Nat.find_spec ky
    have hU:U.Nonempty:=⟨(G.ends e0).1,((qi _ _ _).mp kb).1⟩
    have vm:∀ W:Finset V,Wᶜ.Nonempty->(G.qc W).card=2->e0∈G.qg W->U.card ≤ W.card :=
     fun W h1 h2 h3=>v6▸Nat.find_min' ky ⟨W,rfl,h1,h2,h3⟩
    obtain ⟨e₁,e₂,v1,x⟩:=_c2.mp o
    have p:e₁∈G.qc U:=by rw [x];simp
    have r:e₂∈G.qc U:=by rw [x];simp
    have m:G.qc Uᶜ={e₁,e₂}:=(G.qp U).trans x;have q:e₁∈G.qc Uᶜ:=(G.qp U).symm▸p;have t:e₂∈G.qc Uᶜ:=(G.qp U).symm▸r;obtain ⟨vt,_,u,w⟩:=j7 f k0 hU km v1 x;let G_L:=G.z6 U e₁ e₂ p r u;let G_R:=G.z6 Uᶜ e₁ e₂ q t w
    by_cases vs:U.card=2
    .
     have ku:G_R.z4 none:=by
      intro a b ha hb v0
      rcases a with _ | ⟨eA,heA⟩;· exact absurd rfl ha
      rcases b with _ | ⟨eB,heB⟩;· exact absurd rfl hb
      apply _cA some;apply _sE;have vi:eA≠e0:=fun h=>(_mC.mp ((qi _ _ _).mp (h▸heA)).1) ((qi _ _ _).mp kb).1;have vj:eB≠e0:=fun h=>(_mC.mp ((qi _ _ _).mp (h▸heB)).1) ((qi _ _ _).mp kb).1;apply kg eA eB vi vj
      rcases _yI.mp v0 with ⟨h1,h2⟩ | ⟨h1,h2⟩
      . exact _yI.mpr (Or.inl ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
      . exact _yI.mpr (Or.inr ⟨_cA Subtype.val h1,_cA Subtype.val h2⟩)
     obtain ⟨k4,c₁,c2,hR⟩ :=
      ih _ (kk▸j8 (by rwa [compl_compl])) G_R none c_h rfl
       (je f m q t w)
       (zi k0 (by rwa [compl_compl]) m q t w) ku
     exact qa4 Bsys c_h f v1 x p r u q t w kb vs hR
    .
     have k9:G_L.z4 (some ⟨e0,kb⟩) :=
      qbm f k0 kg k8 x p r u kb (by omega) vm
     obtain ⟨j,c₁,c2,kf,kw,kt,k7⟩ :=
      ih _ (kk▸j8 km) G_L (some ⟨e0,kb⟩) c_h rfl
       (je f x p r u) (zi k0 km x p r u) k9
     obtain ⟨k4,k6,l⟩ :=
      vy G_R (je f m q t w)
       (zi k0 (by rwa [compl_compl]) m q t w) none (j none)
     let col:E->Fin 13:=fun e =>
      if hL:e∈G.qg U then j (some ⟨e,hL⟩)
      else if hR:e∈G.qg Uᶜ then k4 (some ⟨e,hR⟩)
      else j none
     have k5:∀ e:E,e∈G.qg U->e∉G.qg Uᶜ:=fun e h1 h2 =>
      (_mC.mp ((qi _ _ _).mp h2).1) ((qi _ _ _).mp h1).1
     have y:∀ {S:Finset V} {e:E},e∈G.qc S->e∉G.qg S:=fun hc hm=>by
      rcases (qd _ _ _).mp hc with ⟨_,hn⟩ | ⟨hn,_⟩
      . exact hn ((qi _ _ _).mp hm).2
      . exact hn ((qi _ _ _).mp hm).1
     have v7:e₁∉G.qg U:=y p;have v5:e₁∉G.qg Uᶜ:=y q;have kh:e₂∉G.qg U:=y r;have ke:e₂∉G.qg Uᶜ:=y t
     have k3:col e₁=j none:=by dsimp only [col];rw [dif_neg v7,dif_neg v5]
     have g:col e₂=j none:=by dsimp only [col];rw [dif_neg kh,dif_neg ke]
     have i:∀ (e:E) (he:e∈G.qg U),col e=j (some ⟨e,he⟩):=fun e he=>by
      dsimp only [col];rw [dif_pos he]
     have k2:∀ (e:E) (he:e∈G.qg Uᶜ),col e=k4 (some ⟨e,he⟩):=fun e he=>by
      dsimp only [col];rw [dif_neg (fun h=>k5 e h he),dif_pos he]
     have vd:(G.ends e0).1∈U:=((qi _ _ _).mp kb).1;have vc:(G.ends e0).2∈U:=((qi _ _ _).mp kb).2
     refine ⟨col,c₁,c2,fun v vq vp=>?_,?_,?_,k7⟩
     .
      by_cases k1:v∈U
      .
       rw [zx x p r u j col i k3 g ⟨v,k1⟩];exact kf ⟨v,k1⟩ (fun h=>vq (_cA Subtype.val h)) (fun h=>vp (_cA Subtype.val h))
      .
       have kj:v∈Uᶜ:=_mC.mpr k1
       rw [zx m q t w k4 col k2 (k3.trans l.symm)
        (g.trans l.symm) ⟨v,kj⟩]
       exact k6 ⟨v,kj⟩
     .
      rw [j4 x p r u kb j col i k3 g ⟨(G.ends e0).1,vd⟩];exact kw
     .
      rw [j4 x p r u kb j col i k3 g ⟨(G.ends e0).2,vc⟩];exact kt
theorem qco (S:Finset (Finset (Fin 13))) (w:zc S)
  {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (G:qe W F) (t:G.q4) (u:G.qj) :
  ∃ col:F->Fin 13,G.zp S col:=by
 by_cases p:Nonempty W
 .
  obtain ⟨v₀⟩:=p
  have r:(G.qa v₀).Nonempty:=_cPs.mp (by rw [t v₀];omega)
  obtain ⟨e0,_⟩:=r;obtain ⟨col,q,_⟩:=qcs S w t u e0 0;exact ⟨col,q⟩
 . refine ⟨fun _=>0,fun v=>False.elim (p ⟨v⟩)⟩
theorem qbn (S:Finset (Finset (Fin 13)))
  (hSTS:_STS S) (hCfg:zc S)
  {W F:Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (G0:qe W F) (e0:F) (c_h:Fin 13)
  (hcubic:G0.q4) (h2ec:G0.qj) (hsimp:G0.z4 e0) :
  ∃ (col0:F->Fin 13) (c₁ c2:Fin 13),G0.zd S e0 c_h col0 c₁ c2 :=
 qbp S
  (fun {W' F'} _ _ _ _ H e c_t hc h2ecH h3ec hse=>by
   by_cases h3c:H.qag
   . exact qbc S hSTS hCfg hc h3c e hse c_t
   .
    obtain ⟨D⟩:=xv hc h3ec e
    have hodd:=qab hc D.hM_pm h3c
    exact qd8 S hCfg hc h2ecH D hodd c_t)
  (fun {W' F'} _ _ _ _ H hc h2 e c_t=>qcs S hCfg hc h2 e c_t)
  (Fintype.card W) G0 e0 c_h rfl hcubic h2ec hsimp
theorem xr (S:Finset (Finset (Fin 13)))
  (hSTS:_STS S) (hCfg:zc S) :
  OMA.S_opg_universal_steiner_triple_systems.IsUniversal S :=
 qcx S hSTS
  (fun G _ hc h2=>qco S hCfg G hc h2)
  (fun B hs h2 hd r hr c_t=>qbh S
   (fun H hc h2' e c=>qcs S hCfg hc h2' e c)
   (fun G0 e0 c_h hc h2' hse=>qbn S hSTS hCfg G0 e0 c_h hc h2' hse)
   B hd hs h2 r hr c_t)
end qe
end OMA.H3_Exact
theorem OMA.solution:OMA.R_opg_universal_steiner_triple_systems_R1.H3 :=
 OMA.H3_Class.qdr
  (OMA.H3_Exact.qe.xr
   OMA.H3_Class.zn OMA.H3_Class.qb4 OMA.H3_Class.qd5)
  (OMA.H3_Exact.qe.xr
   OMA.H3_Class.zv OMA.H3_Class.qcf OMA.H3_Class.qda)
