import OMAReductions.R_Erdos551_erdos_551_R1
import Mathlib
import Mathlib.Tactic.Eval
/-! -/
namespace OMA_Erdos551
open scoped SimpleGraph
abbrev À := @SimpleGraph.cycleGraph
abbrev Á := @SimpleGraph
abbrev Â := @Fintype
abbrev Ä := @Nat.card_eq_fintype_card
abbrev Æ := @Set.ncard_insert_of_notMem
abbrev Ã := @List.append_assoc
abbrev Å := @SimpleGraph.Walk.length_support
abbrev Ç := @List.flatten_cons
abbrev È := @List.cons_append
abbrev Ê := @Set.ncard_le_ncard
abbrev Ë := @List.toFinset_card_of_nodup
abbrev Ì := @Finset
abbrev Í := @Decidable
abbrev Ï := @decide_eq_true_eq
abbrev Ð := @Set.ncard_coe_finset
abbrev Ñ := @List.length_append
abbrev Ò := @Set.ncard_insert_le
abbrev Ó := @List.getLast?_append_of_ne_nil
abbrev Ô := @List.length_cons
abbrev Ö := @SimpleGraph.Walk.length_cons
abbrev Ø := @List.singleton_append
abbrev Ù := @Bool.and_eq_true
abbrev Ú := @Set.ncard_pos
abbrev Ü := @List.perm_cons_erase
abbrev Þ := @Set.ncard_singleton
abbrev à := @Nat.pair
abbrev á := @List.nil_append
abbrev â := @Set.ncard_eq_toFinset_card'
abbrev ã := @List.map_cons
abbrev ä := @SimpleGraph.Walk.cons
abbrev å := @List.head?_eq_some_head
abbrev æ := @inferInstance
abbrev ç := @List.getLast?_eq_some_getLast
abbrev è := @List.countP_eq_length_filter
abbrev é := @List.mem_of_mem_erase
abbrev ê := @Nat.mod_eq_of_lt
abbrev ë := @SimpleGraph.Walk.length_reverse
abbrev í := @Set.ncard_add_ncard_compl
abbrev î := @Set.mem_singleton_iff
abbrev ï := @Set.mem_insert_iff
abbrev ð := @Set.ncard_sdiff_add_ncard_of_subset
abbrev ñ := @And.intro
abbrev ò := @Bool.or_eq_true
abbrev ó := @Nat.mul_le_mul_left
abbrev ô := @List.flatten_append
abbrev õ := @Set.singleton_nonempty
abbrev ö := @SimpleGraph.Walk.support_reverse
abbrev ø := @Set.ncard_sdiff_singleton_of_mem
abbrev ù := @Fintype.card_fin
abbrev ú := @Subtype.val_injective
abbrev û := @Set.ncard_union_eq
abbrev ü := @SimpleGraph.Walk.length_concat
abbrev ý := @SimpleGraph.Walk.length_append
abbrev þ := @Set.subset_univ
abbrev ÿ := @SimpleGraph.cycleGraph_isContained_iff
abbrev Ā := @SimpleGraph.Embedding.induce
abbrev ā := @Set.ncard_image_of_injective
abbrev Ă := @Set.sdiff_subset
abbrev ă := @Multiset.coe_add
abbrev Ą := @List.mem_reverse
abbrev ą := @Set.pairwise_singleton
abbrev Ć := @Set.ncard_union_le
abbrev ć := @Nat.sub_add_cancel
abbrev Ĉ := @List.mem_singleton
abbrev ĉ := @Function.Injective
abbrev Ċ := @False.elim
abbrev Ď := @List.mem_cons_of_mem
abbrev ē := @SimpleGraph.Walk.support_concat
abbrev Ĕ := @SimpleGraph.Walk.support_append
abbrev ĕ := @Nat.add_zero
abbrev Ė := @SimpleGraph.Walk.getVert_zero
abbrev ė := @Fintype.card_le_of_injective
abbrev Ę := @List.reverse_cons
abbrev ę := @Set.ncard_univ
abbrev Ĝ := @Nat.pow_le_pow_right
abbrev ĝ := @List.not_mem_nil
abbrev Ğ := @SimpleGraph.Walk.ofSupport
abbrev ğ := @and_assoc
abbrev ġ := @List.length_map
abbrev ģ := @Fin.sum_univ_three
abbrev Ĥ := @Option.mem_def
abbrev ĥ := @List.Perm.refl
abbrev Ħ := @List.nodup_append
abbrev ħ := @Function.comp_def
abbrev ī := @List.sum_cons
abbrev Ĭ := @Set.one_lt_ncard
abbrev ĭ := @List.getLast_mem
abbrev Į := @List.mem_append_right
abbrev İ := @List.mem_of_mem_tail
abbrev Ĳ := @List.mem_append_left
abbrev Ķ := @SimpleGraph.Walk.take_length
abbrev ĸ := @SimpleGraph.Walk.isPath_def
abbrev Ĺ := @Option.all_eq_true
abbrev ĺ := @Nat.zero_le
abbrev ŀ := @Finset.sum_le_sum
abbrev Ł := @Finset.sum_insert
abbrev ł := @Finset.sum_filter
abbrev Ń := @Finset.mem_insert
abbrev ń := @Finset.mem_filter
abbrev Ņ := @Bool.not_eq_true'
abbrev ņ := @SimpleGraph.Reachable.rfl
abbrev ŉ := @List.getElem?_eq_getElem
abbrev Ŋ := @Finset.mem_insert_of_mem
abbrev ō := @List.getElem_mem
abbrev Ŏ := @List.all_eq_true
abbrev Ő := @Set.compl_eq_univ_sdiff
abbrev ő := @ite_true
abbrev Œ := @Set.Subset.refl
abbrev œ := @Nat.testBit_lor
abbrev ř := @if_neg
abbrev Ŝ := @Nat.mul_one
abbrev ŝ := @Set.inter_subset_left
abbrev Ş := @Set.InjOn.ncard_image
abbrev Š := @List.twoStepInduction
abbrev š := @Set.ncard_pair
abbrev ţ := @Fin.castLE_injective
abbrev ť := @Nat.find_spec
abbrev Ŧ := @Nat.find_min'
abbrev ŧ := @List.head_mem
abbrev ċ := @SimpleGraph.Walk.mem_support_iff_exists_getVert
abbrev č := @SimpleGraph.Walk.support_cons
abbrev Đ := @Nat.card_coe_set_eq
abbrev đ := @List.pairwise_cons
abbrev ě := @List.countP_append
abbrev Ġ := @Set.disjoint_left
abbrev ĩ := @List.mem_toFinset
abbrev Ī := @List.mem_range'_1
abbrev į := @List.mem_flatten
abbrev ı := @List.countP_cons
abbrev ĳ := @List.range'_succ
abbrev ķ := @List.mem_filter
abbrev ļ := @List.nodup_cons
abbrev Ľ := @List.mem_range
abbrev ľ := @Finset.mem_Icc
abbrev Ŀ := @Prod.mk.injEq
abbrev Ň := @List.mem_map
abbrev ŋ := @Nat.add_comm
abbrev Ŕ := @Subtype.val
abbrev Ř := @Subtype.ext
abbrev Ũ := @Ne.symm
abbrev ũ := @Or.inr
abbrev Ŭ := @Or.inl
abbrev ň := @List
abbrev ᾋ := @Set
abbrev ᾞ := Bool
abbrev ᾟ := False
abbrev ď := @List.mem_cons
abbrev ŏ := @List.mem_append
abbrev Ὄ := @List.isChain_reverse
abbrev ὥ := @congrArg
abbrev ὦ := @of_decide_eq_true
abbrev ᾂ := @lt_of_lt_of_le
abbrev ᾎ := @Set.singleton_subset_iff
abbrev ᾚ := @Finset.mem_range
abbrev 𝒪 := @SimpleGraph.IsIndepSet
abbrev 𝒬 := @SimpleGraph.IsClique
abbrev 𝒰 := @SimpleGraph.neighborSet
abbrev 𝒸 := @SimpleGraph.Reachable
abbrev ὠ {V} (G : Á V) (s : ᾋ V) := G.induce s
abbrev 𝒮 := @Set.Nonempty
abbrev 𝓀 := @Finset.mem_erase
abbrev 𝓇 := @Finset.induction_on
abbrev 𝓈 := @Nat.exists_eq_succ_of_ne_zero
abbrev 𝓒 := @List.mem_cons_self
abbrev 𝓓 := @List.Forall₂

namespace ů
variable {V : Type*} {G : Á V}
section
variable {Q : ᾋ V}
section
open scoped Classical
def Ý (m n N:ℕ):Prop :=
 ∀ G:Á (Fin N),
   À m⊑G∨(⊤ :Á (Fin n))⊑Gᶜ
noncomputable def Ἁ (m n:ℕ):ℕ :=
 sInf {N:ℕ | Ý m n N}
def Ŵ {V:Type*} (G:Á V) (I:ᾋ V):ᾋ V :=
 I∪{v | ∃ u∈I,G.Adj u v}
lemma 𝖒 {H:Á V}
   (f:H.Connected) (o:¬ H.IsBipartite) (χ:V → Fin 2)
   (n:∃ y z,χ y≠χ z) :
   ∃ x y z,H.Adj x y∧H.Adj x z∧χ y≠χ z:=by
 by_contra h
 push Not at h
 have e:¬ (∀ ⦃v w⦄,H.Adj v w → χ v≠χ w):=by
   intro s
   exact o ⟨SimpleGraph.Coloring.mk χ (fun {v w} l => s l)⟩
 push Not at e
 obtain ⟨a,b,i,d⟩:=e
 have c:∀ {u v:V} (p:H.Walk u v),
     ∀ z,H.Adj u z → χ u=χ z → χ v=χ u:=by
   intro u v p
   induction p with
   | nil => simp
   | @cons u w v huw p ih =>
     intro z m d
     have g: χ w=χ u:=(h u z w m huw).symm.trans d.symm
     exact (ih u huw.symm g).trans g
 obtain ⟨y,z,j⟩:=n
 have r: χ y=χ a:=by
   obtain ⟨p⟩:=f.preconnected a y
   exact c p b i d
 have q: χ z=χ a:=by
   obtain ⟨p⟩:=f.preconnected a z
   exact c p b i d
 exact j (r.trans q.symm)
lemma 𝓫 [Â V]
   (G:Á V) (x:V) :
   ∃ (v:V) (p:G.Walk x v),p.IsPath ∧
     ∀ (w:V) (q:G.Walk x w),q.IsPath → q.length≤ p.length:=by
 let S:={n:ℕ | ∃ (v:V) (p:G.Walk x v),p.IsPath∧p.length=n}
 have e:S.Finite:=(Set.finite_le_nat (Fintype.card V)).subset (by
   rintro n ⟨v,p,c,rfl⟩
   exact c.length_lt.le)
 obtain ⟨n,⟨⟨v,p,c,f⟩,hmax⟩⟩ :=
   e.exists_maximal ⟨0,⟨x,.nil,by simp⟩⟩
 refine ⟨v,p,c,fun w q d => ?_⟩
 have:=hmax (show q.length∈S from ⟨w,q,d,rfl⟩)
 omega
lemma Ὠ
   {x v:V} (p:G.Walk x v) (f:p.IsPath)
   (d:∀ (w:V) (q:G.Walk x w),q.IsPath → q.length≤ p.length) :
   ∀ w,G.Adj v w → w∈p.support:=by
 intro w c
 by_contra e
 have:=d w (p.concat c) (f.concat e c)
 simp only [ü] at this
 omega
lemma 𝔮
   {x b y z:V} (χ:V → Fin 2) (i:G.Adj x y) (g:G.Adj x z)
   (f: χ y≠χ z) (p:G.Walk x b) (s:p.IsPath)
   (r:y∉p.support) (o:z∉p.support)
   {ℓ:ℕ} (hℓ: 1≤ℓ) (n: ℓ≤ p.length+1) :
   ∃ a b,χ a≠χ b ∧ ∃ q:G.Walk a b,q.IsPath∧q.length=ℓ:=by
 let q:=p.take (ℓ - 1)
 have m:q.IsPath:=s.take _
 have c:∀ v,v∈q.support → v∈p.support:=by
   intro v l
   rw [SimpleGraph.Walk.support_take] at l
   exact List.mem_of_mem_take l
 have d:q.length=ℓ - 1:=by
   simp only [q,Ķ]
   omega
 by_cases e: χ y=χ (p.getVert (ℓ - 1))
 · refine ⟨z,_,?_,.cons g.symm q,?_,?_⟩
   · exact fun j => f (e.trans j.symm)
   · exact (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨m,fun h => o (c _ h)⟩
   · simp only [Ö,d]
     omega
 · refine ⟨y,_,e,.cons i.symm q,?_,?_⟩
   · exact (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨m,fun h => r (c _ h)⟩
   · simp only [Ö,d]
     omega
lemma 𝒾 {x v:V}
   (p:G.Walk x v) (g:p.IsPath) (i:ℕ) (hi:i < p.length)
   (d:G.Adj (p.getVert i) v) :
   ∃ q:G.Walk x (p.getVert (i+1)),q.IsPath∧q.support.Perm p.support ∧
     ∀ j,j≤ i → q.getVert j=p.getVert j:=by
 let q:=(p.take i).append (.cons d (p.drop (i+1)).reverse)
 have c:q.support =
     p.support.take (i+1) ++ (p.support.drop (i+1)).reverse:=by
   simp only [q,Ĕ,č,
     List.tail_cons,SimpleGraph.Walk.support_take,ö,
     SimpleGraph.Walk.drop_support_eq_support_drop_min,Nat.min_eq_left (by omega :
       i+1≤ p.length)]
 have e:q.support.Perm p.support:=by
   rw [c]
   simpa only [List.take_append_drop] using
     (List.reverse_perm (p.support.drop (i+1))).append_left (p.support.take (i+1))
 refine ⟨q,(q.isPath_def).mpr (e.nodup_iff.mpr g.support_nodup),e,?_⟩
 intro j f
 simp only [q,SimpleGraph.Walk.getVert_append',Ķ,
   Nat.min_eq_left hi.le,if_pos f,SimpleGraph.Walk.take_getVert,
   Nat.min_eq_right f]
lemma 𝓻 {x v:V}
   (p:G.Walk x v) (f:p.IsPath) (i:ℕ) (hi:i < p.length)
   (c:G.Adj (p.getVert i) v) :
   ∃ q:G.Walk x (p.getVert (i+1)),q.IsPath∧q.support.Perm p.support:=by
 obtain ⟨q,e,d,_⟩:=𝒾 p f i hi c
 exact ⟨q,e,d⟩
def Ų {V:Type*} (G:Á V) (x:V) (W:ň V):ᾋ V :=
 {v | ∃ p:G.Walk x v,p.IsPath∧p.support.Perm W}
lemma ᾒ {x v:V} {W:ň V}
   (d:v∈Ų G x W):v∈W:=by
 obtain ⟨p,_,c⟩:=d
 exact c.mem_iff.mp p.end_mem_support
lemma 𝒶 {x:V} {W:ň V}
   (g: 1 < W.length):x∉Ų G x W:=by
 rintro ⟨p,e,d⟩
 have f:=(SimpleGraph.Walk.isPath_iff_nil.mp e).length_eq_zero
 have c:=d.length_eq
 rw [Å] at c
 omega
lemma 𝓁 {x e:V}
   {W:ň V} (p:G.Walk x e) (h:p.IsPath) (f:p.support.Perm W)
   (i:ℕ) (hi:i < p.length) (d:G.Adj (p.getVert i) e) :
   p.getVert (i+1)∈Ų G x W:=by
 obtain ⟨q,g,c⟩:=𝓻 p h i hi d
 exact ⟨q,g,c.trans f⟩
lemma 𝓆 [Â V]
   [DecidableRel G.Adj] {x e:V} {W:ň V}
   (p:G.Walk x e) (o:p.IsPath) (s:p.support.Perm W)
   (j:∀ v,G.Adj e v → v∈p.support) :
   G.degree e≤(Ų G x W).ncard:=by
 have g:∀ v:(𝒰 G) e,
     ∃ n,n < p.length∧p.getVert n=v.val:=by
   intro v
   obtain ⟨n,q,l⟩:=ċ.mp
     (j v.val v.property)
   refine ⟨n,lt_of_le_of_ne l ?_,q⟩
   intro d
   subst n
   have:e=v.val:=by simpa using q
   exact G.ne_of_adj v.property this
 choose c hi d using g
 let f:(𝒰 G) e → Ų G x W:=fun v =>
   ⟨p.getVert (c v+1),𝓁 p o s (c v) (hi v)
     (by rw [d]; exact v.property.symm)⟩
 have u:ĉ f:=by
   intro a b m
   have h:p.getVert (c a+1)=p.getVert (c b+1):=ὥ Ŕ m
   have y:=hi a
   have w:=hi b
   have r:=o.getVert_injOn (by dsimp; omega) (by dsimp; omega) h
   have:c a=c b:=by omega
   apply Ř
   rw [← d a,← d b,this]
 have i:=ė f u
 rw [← Đ,Ä,
   ← SimpleGraph.card_neighborSet_eq_degree]
 exact i
lemma ῠ {x v:V}
   (p:G.Walk x v)
   (d:∀ (w:V) (q:G.Walk x w),q.IsPath → q.length≤ p.length)
   {e:V} (i:e∈Ų G x p.support) :
   ∀ w,G.Adj e w → w∈p.support:=by
 obtain ⟨q,h,c⟩:=i
 have f:q.length=p.length:=by
   have:=c.length_eq
   simp only [Å] at this
   omega
 intro w g
 apply c.mem_iff.mp
 exact Ὠ q h (by simpa only [f] using d) w g
lemma 𝔎 [Â V]
   {x v:V} (p:G.Walk x v) (n:p.IsPath)
   (c:∀ (w:V) (q:G.Walk x w),q.IsPath → q.length≤ p.length)
   (l:∀ a∈Ų G x p.support,∀ b∈Ų G x p.support,
     a≠b → ¬ G.Adj a b → 
     p.length+2≤(Ŵ G {a,b}).ncard) :
   (𝒬 G) (Ų G x p.support):=by
 intro a j b i m
 by_contra g
 have f:Ŵ G {a,b}⊆(p.support.toFinset:ᾋ V):=by
   intro w d
   rcases d with d | ⟨u,h,e⟩
   · rcases d with rfl | d
     · simpa using ᾒ j
     · have:w=b:=by simpa using d
       subst w
       simpa using ᾒ i
   · rcases h with rfl | h
     · simpa using ῠ p c j w e
     · have:u=b:=by simpa using h
       subst u
       simpa using ῠ p c i w e
 have r:=Ê f
 have o:(p.support.toFinset:ᾋ V).ncard=p.length+1:=by
   simp only [Ð,Ë n.support_nodup,
     Å]
 have:=l a j b i m g
 omega
lemma 𝕬 {x v:V}
   {W:ň V} (p:G.Walk x v) (c:p.IsPath) (g:p.support.Perm W)
   (d:(𝒬 G) (Ų G x W))
   (i:ℕ) (hi:i < p.length) (f:p.getVert i∈Ų G x W) :
   p.getVert (i+1)∈Ų G x W:=by
 apply 𝓁 p c g i hi
 apply d f (show v∈Ų G x W from ⟨p,c,g⟩)
 intro e
 have:=(c.getVert_eq_end_iff hi.le).mp e
 omega
lemma 𝓥 {x v:V}
   {W:ň V} (p:G.Walk x v) (n:p.IsPath) (m:p.support.Perm W)
   (g:(𝒬 G) (Ų G x W)) (q: 1 < W.length) :
   ∃ k,0 < k∧k≤ p.length ∧ ∀ i,i≤ p.length → 
     (p.getVert i∈Ų G x W↔k≤ i):=by
 have c:∃ i,i≤ p.length∧p.getVert i∈Ų G x W:=by
   refine ⟨p.length,le_rfl,?_⟩
   simpa using (show v∈Ų G x W from ⟨p,n,m⟩)
 let k:=Nat.find c
 have e:=ť c
 have f: 0 < k:=by
   by_contra h
   have j:k=0:=by omega
   have o:x∈Ų G x W:=by simpa only [← show k=Nat.find c from rfl,
     j,Ė] using e.2
   exact 𝒶 q o
 refine ⟨k,f,e.1,fun i hi => ⟨?_,?_⟩⟩
 · intro l
   exact Ŧ c ⟨hi,l⟩
 · intro d
   induction i,d using Nat.le_induction with
   | base => exact e.2
   | succ i d ih =>
     exact 𝕬 p n m g i (by omega) (ih (by omega))
lemma 𝓴 {x v:V}
   (p:G.Walk x v) (l:p.IsPath)
   (m:(𝒬 G) (Ų G x p.support))
   {k:ℕ} (_:k≤ p.length)
   (e:∀ i,i≤ p.length → 
     (p.getVert i∈Ų G x p.support↔k≤ i))
   {w:V} (r:w∈Ų G x p.support) (n:w≠p.getVert k) :
   ∃ q:G.Walk x w,q.IsPath∧q.support.Perm p.support ∧
     ∀ j,j≤ k → q.getVert j=p.getVert j:=by
 obtain ⟨i,d,hi⟩:=ċ.mp
   (ᾒ r)
 have y:k < i:=by
   have:=(e i hi).mp (d ▸ r)
   by_contra z
   have:k=i:=by omega
   exact n (d.symm.trans (ὥ p.getVert this.symm))
 have f:p.getVert (i - 1)∈Ų G x p.support :=
   (e _ (by omega)).mpr (by omega)
 have h:G.Adj (p.getVert (i - 1)) v:=by
   apply m f (show v∈Ų G x p.support from ⟨p,l,.refl _⟩)
   intro o
   have:=(l.getVert_eq_end_iff (by omega)).mp o
   omega
 have c:=𝒾 p l (i - 1) (by omega) h
 rw [ć (by omega: 1≤ i),d] at c
 obtain ⟨q,u,s,g⟩:=c
 exact ⟨q,u,s,fun j A => g j (by omega)⟩
lemma 𝓶 {x v:V}
   (p:G.Walk x v)
   (l:∀ (w:V) (q:G.Walk x w),q.IsPath → q.length≤ p.length)
   {k:ℕ} (B: 0 < k) (C:k≤ p.length)
   (e:∀ i,i≤ p.length → 
     (p.getVert i∈Ų G x p.support↔k≤ i))
   {w:V} (q:G.Walk x w) (r:q.IsPath) (n:q.support.Perm p.support)
   (c:∀ j,j < k → q.getVert j=p.getVert j) :
   ∀ a,G.Adj w a → a∈Ų G x p.support∨a=p.getVert (k - 1):=by
 have y:q.length=p.length:=by
   have:=n.length_eq
   simp only [Å] at this
   omega
 intro a u
 by_cases f:a∈Ų G x p.support
 · exact Ŭ f
 right
 obtain ⟨j,d,A⟩:=ċ.mp
   (ῠ p l ⟨q,r,n⟩ a u)
 have o:j < k:=by
   by_contra z
   exact f (d ▸ (e j A).mpr (by omega))
 have h:j=k - 1:=by
   by_contra z
   have g:j+1 < k:=by omega
   have m:G.Adj (q.getVert j) w:=by rw [c j o,d]; exact u.symm
   have s:=𝓁 q r n j (by omega) m
   rw [c (j+1) g] at s
   have:=(e (j+1) (by omega)).mp s
   omega
 exact d.symm.trans (ὥ p.getVert h)
lemma 𝓉 {x v:V}
   (p:G.Walk x v) (r:p.IsPath)
   (e:∀ (w:V) (q:G.Walk x w),q.IsPath → q.length≤ p.length)
   (g:(𝒬 G) (Ų G x p.support))
   {k:ℕ} (f: 0 < k) (l:k≤ p.length)
   (c:∀ i,i≤ p.length → 
     (p.getVert i∈Ų G x p.support↔k≤ i))
   {w:V} (n:w∈Ų G x p.support) (h:w≠p.getVert k) :
   ∀ a,G.Adj w a → a∈Ų G x p.support∨a=p.getVert (k - 1):=by
 obtain ⟨q,o,m,d⟩:=𝓴 p r g l
   c n h
 exact 𝓶 p e f l c q o m
   (fun j s => d j s.le)
lemma 𝓳 {x v:V}
   (p:G.Walk x v) (A:p.IsPath)
   (f:∀ (w:V) (q:G.Walk x w),q.IsPath → q.length≤ p.length)
   (m:(𝒬 G) (Ų G x p.support))
   {k:ℕ} (g: 0 < k) (u:k≤ p.length)
   (h:∀ i,i≤ p.length → 
     (p.getVert i∈Ų G x p.support↔k≤ i))
   {w₁:V} (hw₁:w₁∈Ų G x p.support) (y:w₁≠p.getVert k)
   (n:G.Adj (p.getVert (k - 1)) w₁) :
   ∀ w∈Ų G x p.support,∀ a,G.Adj w a → 
     a∈Ų G x p.support∨a=p.getVert (k - 1):=by
 intro w C
 by_cases o:w=p.getVert k
 · subst w
   obtain ⟨q,E,z,c⟩:=𝓴 p A m u
     h hw₁ y
   have B:q.length=p.length:=by
     have:=z.length_eq
     simp only [Å] at this
     omega
   have s:G.Adj (q.getVert (k - 1)) w₁:=by
     rw [c _ (by omega)]
     exact n
   have e:=𝒾 q E (k - 1) (by omega) s
   rw [ć g,c k le_rfl] at e
   obtain ⟨r,D,d,l⟩:=e
   exact 𝓶 p f g u h r D
     (d.trans z) (fun j F => (l j (by omega)).trans (c j (by omega)))
 · exact 𝓉 p A f m g u h C o
def Ω {V:Type*} (G:Á V) (S:ᾋ V):Á V where
 Adj a b:=G.Adj a b∧a∈S∧b∈S
 symm:=⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
 loopless:=⟨fun _ h => h.1.ne rfl⟩
lemma ᾖ (G:Á V) (S:ᾋ V):Ω G S≤ G :=
 fun _ _ h => h.1
lemma ᾁ {S:ᾋ V} {x v:V}
   (p:(Ω G S).Walk x v) (d:x∈S):∀ w∈p.support,w∈S:=by
 induction p with
 | nil => simpa using d
 | @cons u v w huv p ih =>
   intro a c
   simp only [č,List.mem_cons] at c
   rcases c with rfl | c
   · exact huv.2.1
   · exact ih huv.2.2 a c
def ᾍ {V:Type*} {G:Á V} {S:ᾋ V} {x v:V}
   (p:G.Walk x v) (c:∀ w∈p.support,w∈S):(Ω G S).Walk x v :=
 match p with
 | .nil => .nil
 | .cons h p => .cons ⟨h,c _ (by simp),c _ (by simp)⟩
   (ᾍ p (fun w d => c w (by simp [d])))
@[simp] lemma ὗ {S:ᾋ V} {x v:V}
   (p:G.Walk x v) (d:∀ w∈p.support,w∈S):(ᾍ p d).support=p.support:=by
 induction p with
 | nil => rfl
 | @cons a b c h p ih =>
   change a ::(ᾍ p _).support=a ::p.support
   rw [ih]
lemma 𝔑 {H:Á V} {x y z:V}
   (h:x≠y) (g:x≠z) :
   ∃ S:ᾋ V,x∈S∧y∉S∧z∉S ∧
     (∀ a∈S,∀ b∈S,(Ω H S).Reachable a b) ∧
     (∀ a∈S,∀ b,H.Adj a b → b∈S∨b=y∨b=z):=by
 let D:=Ω H {v | v≠y∧v≠z}
 let S:={v | D.Reachable x v}
 have n:x∈S:=ņ
 have c:∀ v∈S,v≠y∧v≠z:=by
   rintro v ⟨p⟩
   exact ᾁ p ⟨h,g⟩ v p.end_mem_support
 refine ⟨S,n,fun m => (c y m).1 rfl,fun l => (c z l).2 rfl,?_,?_⟩
 · intro a d b q
   obtain ⟨p⟩:=(d:D.Reachable x a).symm.trans q
   have r:∀ w∈p.support,w∈S:=by
     intro w o
     obtain ⟨i,hi,_⟩:=ċ.mp o
     rw [← hi]
     exact (d:D.Reachable x a).trans ⟨p.take i⟩
   exact ⟨ᾍ (p.mapLe (ᾖ H _)) (by simpa using r)⟩
 · intro a d b j
   by_cases f:b=y
   · exact ũ (Ŭ f)
   by_cases e:b=z
   · exact ũ (ũ e)
   exact Ŭ ((d:D.Reachable x a).trans (SimpleGraph.Adj.reachable
     (show D.Adj a b from ⟨j,c a d,f,e⟩)))
lemma Ἥ [Â V] (G:Á V) [DecidableRel G.Adj]
   (v:V):((𝒰 G) v).ncard=G.degree v:=by
 rw [← Đ,Ä,SimpleGraph.card_neighborSet_eq_degree]
lemma Ύ [Â V] [DecidableRel G.Adj] {v:V} {S:ᾋ V}
   (e:v∈S) (g:∀ w,G.Adj v w → w∈S):G.degree v+1≤ S.ncard:=by
 have c:insert v ((𝒰 G) v)⊆S:=by
   intro w d
   rcases d with rfl | d
   · exact e
   · exact g w d
 have f:=Ê c
 simpa only [Æ G.notMem_neighborSet_self,
   Ἥ] using f
lemma Ῡ [Â V] [DecidableRel G.Adj] {v:V} {S:ᾋ V}
   (h:v∈S) (i:∀ w,G.Adj v w → w∈S)
   (e:S.ncard≤ G.degree v+1):∀ w∈S,w≠v → G.Adj v w:=by
 have d:insert v ((𝒰 G) v)⊆S:=by
   intro w c
   rcases c with rfl | c
   · exact h
   · exact i w c
 have g:insert v ((𝒰 G) v)=S:=by
   apply Set.eq_of_subset_of_ncard_le d
   simpa only [Æ G.notMem_neighborSet_self,
     Ἥ] using e
 intro w c f
 rw [← g] at c
 exact c.resolve_left f
lemma Ἤ [Â V] {H:Á V} {s:ℕ}
   (d:¬ (⊤ :Á (Fin s))⊑H) {E:ᾋ V} (g:(𝒬 H) E) :
   E.ncard < s:=by
 have f:H.CliqueFree s:=by
   by_contra c
   exact d ((SimpleGraph.not_cliqueFree_iff_top_isContained s).mp c)
 by_contra c
 have e:s≤ E.toFinset.card:=by simpa only [← â] using
   (Nat.le_of_not_gt c)
 apply f.mono e E.toFinset
 exact ⟨by simpa using g,rfl⟩
lemma 𝖄 [Â V]
   {H K:Á V} [DecidableRel H.Adj] [DecidableRel K.Adj] {v y z:V}
   (g:∀ w,H.Adj v w → K.Adj v w∨w=y∨w=z) :
   H.degree v≤ K.degree v+2:=by
 have d:(𝒰 H) v⊆insert y (insert z (K.neighborSet v)):=by
   intro w c
   rcases g w c with c | c | c
   · exact ũ (ũ c)
   · exact Ŭ c
   · exact ũ (Ŭ c)
 have e:=Ê d
 have h:=Ò y (insert z (K.neighborSet v))
 have f:=Ò z (K.neighborSet v)
 rw [Ἥ] at e f
 omega
lemma ᾓ [Finite V] {E:ᾋ V} {w₀:V}
   (g: 2≤ E.ncard):∃ w∈E,w≠w₀:=by
 by_contra e
 push Not at e
 have c:E⊆{w₀}:=fun w f => e w f
 have d:=Ê c
 simp only [Þ] at d
 omega
lemma 𝕿 [Â V]
   {H K:Á V} [DecidableRel H.Adj] [DecidableRel K.Adj]
   {s:ℕ} (À: 4≤ s) (x:¬ (⊤ :Á (Fin s))⊑H)
   (n:∀ w,s≤ H.degree w)
   {E:ᾋ V} (R:(𝒬 H) E) (S:s - 2≤ E.ncard)
   {u w₀ y z:V} (hw₀:w₀∈E) (Y:u∉E) (N:y∉E) (M:z∉E)
   (J:u≠y) (I:u≠z)
   (g:∀ w∈E,∀ a,H.Adj w a → K.Adj w a∨a=y∨a=z)
   (j:∀ w∈E,w≠w₀ → ∀ a,K.Adj w a → a∈E∨a=u)
   (B:∀ w∈E,K.degree w≤ E.ncard) :
   ∃ w∈E,w≠w₀∧K.Adj u w:=by
 have X:=Ἤ x R
 have C:E.ncard=s - 2∨E.ncard=s - 1:=by omega
 by_contra p
 push Not at p
 rcases C with z131 | z1a6
 · obtain ⟨w,c,hww₀⟩:=ᾓ (show 2≤ E.ncard by omega)
   have r:∀ a,H.Adj w a → a∈insert u (insert y (insert z E)):=by
     intro a e
     rcases g w c a e with e | rfl | rfl
     · rcases j w c hww₀ a e with e | rfl
       · exact ũ (ũ (ũ e))
       · exact Ŭ rfl
     · exact ũ (Ŭ rfl)
     · exact ũ (ũ (Ŭ rfl))
   have m:(insert u (insert y (insert z E))).ncard≤ H.degree w+1:=by
     have:=Ò u (insert y (insert z E))
     have:=Ò y (insert z E)
     have:=Ò z E
     have:=n w
     omega
   have o:H.Adj w u:=Ῡ
     (by simp [c]) r m u (by simp) (fun d => Y (d ▸ c))
   rcases g w c u o with o | h | h
   · exact p w c hww₀ o.symm
   · exact J h
   · exact I h
 · have i:∀ w∈E,w≠w₀ → H.Adj w y∧H.Adj w z:=by
     intro w c hww₀
     have r:∀ a,H.Adj w a → a∈insert y (insert z E):=by
       intro a e
       rcases g w c a e with e | rfl | rfl
       · rcases j w c hww₀ a e with haE | rfl
         · exact ũ (ũ haE)
         · exact Ċ (p w c hww₀ e.symm)
       · exact Ŭ rfl
       · exact ũ (Ŭ rfl)
     have m:(insert y (insert z E)).ncard≤ H.degree w+1:=by
       have:=Ò y (insert z E)
       have:=Ò z E
       have:=n w
       omega
     have f:=Ῡ (G:=H) (v:=w)
       (by simp [c]) r m
     exact ⟨f y (by simp) (fun d => N (d ▸ c)),
       f z (by simp) (fun d => M (d ▸ c))⟩
   have A:H.Adj w₀ y∨H.Adj w₀ z:=by
     by_contra F
     push Not at F
     have D:(𝒰 H) w₀⊆K.neighborSet w₀:=by
       intro a e
       rcases g w₀ hw₀ a e with haK | rfl | rfl
       · exact haK
       · exact Ċ (F.1 e)
       · exact Ċ (F.2 e)
     have Z:=Ê D
     rw [Ἥ,Ἥ] at Z
     have:=B w₀ hw₀
     have:=n w₀
     omega
   have l:∀ t,t∉E → H.Adj w₀ t → 
       (∀ w∈E,w≠w₀ → H.Adj w t) → ᾟ:=by
     intro t ht hw₀t f
     have L:(𝒬 H) (insert t E):=R.insert (by
       intro w c _
       by_cases d:w=w₀
       · subst w; exact hw₀t.symm
       · exact (f w c d).symm)
     have:=Ἤ x L
     rw [Æ ht] at this
     omega
   rcases A with h | h
   · exact l y N h (fun w c q => (i w c q).1)
   · exact l z M h (fun w c q => (i w c q).2)
lemma 𝖊 [Â V]
   {H K:Á V} [DecidableRel H.Adj] [DecidableRel K.Adj]
   {s:ℕ} (N: 4≤ s) (m:¬ (⊤ :Á (Fin s))⊑H)
   (n:∀ w,s≤ H.degree w)
   {E:ᾋ V} (C:(𝒬 H) E) (D:s - 2≤ E.ncard)
   {u y z:V} (L:u∉E) (J:y∉E) (I:z∉E)
   (h:∀ w∈E,∀ a,H.Adj w a → K.Adj w a∨a=y∨a=z)
   (g:∀ w∈E,∀ a,K.Adj w a → a∈E∨a=u)
   (o:K≤ H):∃ w∈E,H.Adj w y∧H.Adj w z:=by
 have F:=Ἤ m C
 have r:E.ncard=s - 2∨E.ncard=s - 1:=by omega
 rcases r with z131 | z1a6
 · obtain ⟨w,c,_⟩:=ᾓ (w₀:=u) (show 2≤ E.ncard by omega)
   have i:∀ a,H.Adj w a → a∈insert u (insert y (insert z E)):=by
     intro a d
     rcases h w c a d with d | rfl | rfl
     · rcases g w c a d with d | rfl
       · exact ũ (ũ (ũ d))
       · exact Ŭ rfl
     · exact ũ (Ŭ rfl)
     · exact ũ (ũ (Ŭ rfl))
   have x:(insert u (insert y (insert z E))).ncard≤ H.degree w+1:=by
     have:=Ò u (insert y (insert z E))
     have:=Ò y (insert z E)
     have:=Ò z E
     have:=n w
     omega
   have f:=Ῡ (G:=H) (v:=w)
     (by simp [c]) i x
   exact ⟨w,c,f y (by simp) (fun j => J (j ▸ c)),
     f z (by simp) (fun j => I (j ▸ c))⟩
 · by_contra A
   push Not at A
   have p:∀ w∈E,H.Adj w u:=by
     intro w c
     by_contra e
     have q:¬ H.Adj w y ∨ ¬ H.Adj w z:=by tauto
     have l:∀ t,(∀ a,H.Adj w a → a∈insert t E) → ᾟ:=by
       intro t i
       have M:=Ύ
         (G:=H) (v:=w) (by simp [c]) i
       have:=Ò t E
       have:=n w
       omega
     rcases q with hny | hnz
     · apply l z
       intro a d
       rcases h w c a d with haK | rfl | rfl
       · rcases g w c a haK with haE | rfl
         · exact ũ haE
         · exact Ċ (e (o haK))
       · exact Ċ (hny d)
       · exact Ŭ rfl
     · apply l y
       intro a d
       rcases h w c a d with haK | rfl | rfl
       · rcases g w c a haK with haE | rfl
         · exact ũ haE
         · exact Ċ (e (o haK))
       · exact Ŭ rfl
       · exact Ċ (hnz d)
   have B:(𝒬 H) (insert u E):=C.insert (fun w c _ => (p w c).symm)
   have:=Ἤ m B
   rw [Æ L] at this
   omega
lemma 𝔶 {K:Á V} {E:ᾋ V} {u b:V}
   (p:K.Walk u b) (s:p.IsPath) (v:b∉E)
   (j:∀ w∈E,∀ a,K.Adj w a → a∈E∨a=u) :
   ∀ w∈p.support,w∉E:=by
 intro w r l
 obtain ⟨i,hi,o⟩:=ċ.mp r
 have m:p.getVert i∈E:=hi ▸ l
 obtain ⟨d,q,h,g⟩:=(p.drop i).exists_boundary_dart E m v
 have f:d.snd=u:=(j d.fst h d.snd d.adj).resolve_left g
 have n:d∈p.darts:=by
   rw [SimpleGraph.Walk.darts_drop] at q
   exact List.mem_of_mem_drop q
 have e:u∈p.support.tail:=by
   rw [← SimpleGraph.Walk.map_snd_darts]
   exact Ň.mpr ⟨d,n,f⟩
 have c:=s.support_nodup
 rw [← p.cons_tail_support,ļ] at c
 exact c.1 e
lemma 𝖐 {H:Á V}
   {S E:ᾋ V} {u b:V} (g:u∈S \ E) (i:b∈S \ E)
   (d:(Ω H S).Reachable u b)
   (e:∀ w∈E,∀ a,(Ω H S).Adj w a → a∈E∨a=u) :
   (Ω H (S \ E)).Reachable u b:=by
 obtain ⟨p,h⟩:=d.exists_isPath
 have j:=ᾁ p g.1
 have l:=𝔶 p h i.2 e
 exact ⟨ᾍ (p.mapLe (ᾖ H S)) (by
   intro w f
   have c :w∈p.support:=by simpa using f
   exact ⟨j w c,l w c⟩)⟩
lemma 𝔯 [Â V] {H:Á V}
   [DecidableRel H.Adj] {s:ℕ} (R: 4≤ s)
   (h:¬ (⊤ :Á (Fin s))⊑H) (i:∀ w,s≤ H.degree w)
   (r:∀ a b,a≠b → ¬ H.Adj a b → 
     2*s≤(Ŵ H {a,b}).ncard)
   {S:ᾋ V} (L:(𝒮 S)) {y z:V} (E:y∉S) (N:z∉S)
   (e:∀ a∈S,∀ b,H.Adj a b → b∈S∨b=y∨b=z) :
   2*s - 2≤ S.ncard:=by
 have d:¬ (𝒬 H) S:=by
   intro j
   have J:=Ἤ h j
   obtain ⟨v,f⟩:=L
   have B:∀ w,H.Adj v w → w∈insert y (insert z S):=by
     intro w c
     rcases e v f w c with c | rfl | rfl
     · exact ũ (ũ c)
     · exact Ŭ rfl
     · exact ũ (Ŭ rfl)
   have K:=Ύ (G:=H) (v:=v)
     (by simp [f]) B
   have hc₁:=Ò y (insert z S)
   have hc₂:=Ò z S
   have I:=i v
   have M:S.ncard=s - 1:=by omega
   have q:∀ w∈S,H.Adj w y:=by
     intro w c
     have m :∀ a,H.Adj w a → a∈insert y (insert z S):=by
       intro a g
       rcases e w c a g with g | rfl | rfl
       · exact ũ (ũ g)
       · exact Ŭ rfl
       · exact ũ (Ŭ rfl)
     apply Ῡ (G:=H) (v:=w) (by simp [c]) m
     · have:=i w
       omega
     · simp
     · exact fun C => E (C ▸ c)
   have o :(𝒬 H) (insert y S):=j.insert (fun w c _ => (q w c).symm)
   have p:=Ἤ h o
   rw [Æ E] at p
   omega
 change ¬ Set.Pairwise S H.Adj at d
 simp only [Set.Pairwise] at d
 push Not at d
 obtain ⟨a,g,b,F,D,n⟩:=d
 have l:Ŵ H {a,b}⊆insert y (insert z S):=by
   intro w c
   rcases c with c | ⟨v,f,x⟩
   · have u:w∈S:=by
       rcases c with rfl | c
       · exact g
       · have:w=b:=by simpa using c
         simpa only [this] using F
     exact ũ (ũ u)
   · have A:v∈S:=by
       rcases f with rfl | f
       · exact g
       · have:v=b:=by simpa using f
         simpa only [this] using F
     rcases e v A w x with c | rfl | rfl
     · exact ũ (ũ c)
     · exact Ŭ rfl
     · exact ũ (Ŭ rfl)
 have K:=Ê l
 have hc₁:=Ò y (insert z S)
 have hc₂:=Ò z S
 have X:=r a b D n
 omega
lemma 𝖏 {H:Á V}
   {S I:ᾋ V} {y z:V} (h:I⊆S)
   (f:∀ a∈S,∀ b,H.Adj a b → b∈S∨b=y∨b=z) :
   Ŵ H I⊆insert y (insert z (Ŵ (Ω H S) I)):=by
 intro w d
 rcases d with d | ⟨a,e,c⟩
 · exact ũ (ũ (Ŭ d))
 · rcases f a (h e) w c with g | rfl | rfl
   · exact ũ (ũ (ũ ⟨a,e,c,h e,g⟩))
   · exact Ŭ rfl
   · exact ũ (Ŭ rfl)
lemma 𝔟 [Â V]
   {E:ᾋ V} (D:(𝒬 G) E) {a b:V} (C:a∈E) (B:b∈E)
   (w:a≠b):∃ p:G.Walk a b,p.IsPath ∧
     (∀ v,v∈p.support↔v∈E)∧p.length+1=E.ncard:=by
 let T:=(E.toFinset.erase a).erase b
 let L:=a ::(T.toList ++ [b])
 have e:∀ v,v∈L↔v∈E:=by
   intro v
   simp only [L,List.mem_cons,List.mem_append,Finset.mem_toList,
     ĝ,or_false,T,𝓀,Set.mem_toFinset]
   constructor
   · rintro (rfl | ⟨_,_,q⟩ | rfl)
     · exact C
     · exact q
     · exact B
   · intro q
     by_cases h:v=a
     · exact Ŭ h
     by_cases g:v=b
     · exact ũ (ũ g)
     exact ũ (Ŭ ⟨g,h,q⟩)
 have l:L.Nodup:=by
   simp only [L,ļ,List.mem_append,Finset.mem_toList,
     Ĉ,T,𝓀,Ħ]
   refine ⟨?_,Finset.nodup_toList _,by simp,?_⟩
   · simp [w]
   · intro c A d z
     have F:d=b:=by simpa using z
     subst d
     exact A.1
 have m:L.IsChain G.Adj:=by
   apply List.Pairwise.isChain
   rw [List.pairwise_iff_getElem]
   intro i j hi y s
   exact D ((e _).mp (ō hi)) ((e _).mp (ō y))
     (fun u => (Nat.ne_of_lt s) (l.getElem_inj_iff.mp u))
 let p₀:=Ğ L (by simp [L]) m
 have r:L.head (by simp [L])=a:=rfl
 have n:L.getLast (by simp [L])=b:=by
   change ((a ::T.toList) ++ [b]).getLast _=b
   exact List.getLast_concat
 let p:=p₀.copy r n
 have f:p.support=L:=by simp [p,p₀]
 have x:p.IsPath:=p.isPath_def.mpr (f ▸ l)
 refine ⟨p,x,fun v => by rw [f]; exact e v,?_⟩
 have o:(p.support.toFinset:ᾋ V)=E:=by
   ext v
   simpa [f] using e v
 rw [← o,Ð,Ë x.support_nodup,
   Å]
lemma 𝔜 {a b u v:V}
   (p:G.Walk a b) (q:G.Walk u v) (h:p.IsPath) (g:q.IsPath)
   (f:G.Adj b u) (e:∀ w∈p.support,w∉q.support) :
   (p.append (.cons f q)).IsPath:=by
 rw [ĸ,Ĕ,
   č,List.tail_cons,Ħ]
 refine ⟨h.support_nodup,g.support_nodup,?_⟩
 intro c j d i l
 subst d
 exact e c j i
lemma 𝕴 [Â V] {H:Á V}
   [DecidableRel H.Adj] {s:ℕ} (å: 4≤ s)
   (F:¬ (⊤ :Á (Fin s))⊑H) (Ï:∀ a,s≤ H.degree a)
   (C:∀ a b,a≠b → ¬ H.Adj a b → 
     2*s≤(Ŵ H {a,b}).ncard)
   {S E:ᾋ V} {u y z w:V} (È:u∈S \ E) (l:w∈E)
   (ä:y∉S) (ã:z∉S) (f:E⊆S) (Ü:(𝒬 H) E)
   (Î:∀ a∈S,∀ b∈S,(Ω H S).Reachable a b)
   (o:∀ a∈S,∀ b,H.Adj a b → b∈S∨b=y∨b=z)
   (i:∀ a∈E,∀ b,(Ω H S).Adj a b → b∈E∨b=u)
   (Y:∃ e∈E,e≠w∧(Ω H S).Adj e u) :
   ∃ v,∃ p:(Ω H S).Walk w v,p.IsPath∧2*s - 2≤ p.length+1:=by
 let K:=Ω H S
 let D:=Ω H (S \ E)
 have N:D≤ K:=fun a b h => ⟨h.1,h.2.1.1,h.2.2.1⟩
 have Þ:=𝔯 å F Ï C ⟨u,È.1⟩ ä ã o
 have à:=Ἤ F Ü
 have X: 2≤(S \ E).ncard:=by
   have:=ð f
   omega
 obtain ⟨b,B,Ø⟩:=ᾓ (w₀:=u) X
 have R:=𝖐 È B
   (Î u È.1 b B.1) i
 obtain ⟨r₀,hr₀⟩:=R.exists_isPath
 obtain ⟨v,r,É,m⟩:=𝓫 D u
 have â: 0 < r.length:=by
   have é:=m b r₀ hr₀
   have è:r₀.length≠0:=fun h => Ø (SimpleGraph.Walk.eq_of_length_eq_zero h).symm
   omega
 have I:v≠u:=by
   intro M
   subst v
   have:=(SimpleGraph.Walk.isPath_iff_nil.mp É).length_eq_zero
   omega
 have J:=ᾁ r È
 have n:v∈S \ E:=J v r.end_mem_support
 have Ä:∀ a,K.Adj v a → a∈r.support:=by
   intro a d
   have g:a∉E:=by
     intro g
     rcases i a g v d.symm with hvE | hvu'
     · exact n.2 hvE
     · exact I hvu'
   exact Ὠ r É m a ⟨d.1,n,d.2.2,g⟩
 have Ñ:v≠w:=fun M => n.2 (M ▸ l)
 have Ã:¬ H.Adj v w:=by
   intro Z
   rcases i w l v ⟨Z.symm,f l,n.1⟩ with hvE | hvu'
   · exact n.2 hvE
   · exact I hvu'
 let T:ᾋ V:=(r.support.toFinset:ᾋ V)
 have Ý:T.ncard=r.length+1:=by
   simp only [T,Ð,Ë É.support_nodup,
     Å]
 have À:Ŵ H {v,w}⊆insert y (insert z (E∪T)):=by
   intro a d
   rcases d with d | ⟨c,Ì,j⟩
   · rcases Set.mem_insert_iff.mp d with rfl | d
     · exact ũ (ũ (ũ (by simp [T])))
     · have:a=w:=Set.mem_singleton_iff.mp d
       subst a
       exact ũ (ũ (Ŭ l))
   · rcases Set.mem_insert_iff.mp Ì with Ì | Ì
     · subst c
       rcases o v n.1 a j with x | rfl | rfl
       · exact ũ (ũ (ũ (by simpa [T] using Ä a ⟨j,n.1,x⟩)))
       · exact Ŭ rfl
       · exact ũ (Ŭ rfl)
     · have:c=w:=Set.mem_singleton_iff.mp Ì
       subst c
       rcases o w (f l) a j with x | rfl | rfl
       · rcases i w l a ⟨j,f l,x⟩ with g | rfl
         · exact ũ (ũ (Ŭ g))
         · exact ũ (ũ (ũ (by simp [T])))
       · exact Ŭ rfl
       · exact ũ (Ŭ rfl)
 have á: 2*s - 2≤ E.ncard+(r.length+1):=by
   have:=C v w Ñ Ã
   have:=Ê À
   have:=Ò y (insert z (E∪T))
   have:=Ò z (E∪T)
   have:=Ć E T
   omega
 obtain ⟨e,ç,Õ,L⟩:=Y
 have Û:K.IsClique E:=fun a d b B Ú => ⟨Ü d B Ú,f d,f B⟩
 obtain ⟨q,æ,Ô,Í⟩:=𝔟 Û l ç Õ.symm
 let A:=r.mapLe N
 have Ó:A.IsPath:=É.mapLe N
 have Æ:∀ a∈q.support,a∉A.support:=by
   intro a d Ù
   have Ç :a∈r.support:=by simpa [A] using Ù
   exact (J a Ç).2 ((Ô a).mp d)
 refine ⟨v,q.append (.cons L A),𝔜 q A æ Ó L Æ,?_⟩
 simp only [ý,Ö,
   A,SimpleGraph.Walk.length_mapLe]
 omega
lemma 𝓼 [Â V] (H:Á V)
   [DecidableRel H.Adj] (s:ℕ) (å: 4≤ s) (è:H.Connected)
   (ð:¬ H.IsBipartite) (Ä:¬ (⊤ :Á (Fin s))⊑H)
   (A:∀ v,s≤ H.degree v)
   (Í:∀ a b,a≠b → ¬ H.Adj a b → 
     2*s≤(Ŵ H {a,b}).ncard)
   (χ:V → Fin 2) (ï:∃ y z,χ y≠χ z)
   (ℓ:ℕ) (hℓ: 1≤ℓ) (Ý: ℓ≤2*s - 2) :
   ∃ y z,χ y≠χ z ∧ ∃ p:H.Walk y z,p.IsPath∧p.length=ℓ:=by
 obtain ⟨x,y,z,Õ,Ô,I⟩ :=
   𝖒 è ð χ ï
 obtain ⟨S,Ö,C,B,J,Æ⟩:=𝔑 Õ.ne Ô.ne
 let K:=Ω H S
 have F:K≤ H:=ᾖ H S
 have Î:∀ a∈S,∀ b,H.Adj a b → K.Adj a b∨b=y∨b=z:=by
   intro a m b g
   rcases Æ a m b g with n | n | n
   · exact Ŭ ⟨g,m,n⟩
   · exact ũ (Ŭ n)
   · exact ũ (ũ n)
 have À:∀ a∈S,s - 2≤ K.degree a:=by
   intro a m
   have:=𝖄 (Î a m)
   have:=A a
   omega
 obtain ⟨v,p,L,d⟩:=𝓫 K x
 have É:=ᾁ p Ö
 have Ø:=É v p.end_mem_support
 have X:∀ {a b:V},H.Adj a y → H.Adj a z → 
     (q:K.Walk a b) → q.IsPath → a∈S → ℓ≤ q.length+1 → 
     ∃ y z,χ y≠χ z ∧ ∃ r:H.Walk y z,r.IsPath∧r.length=ℓ:=by
   intro a b ó ò q Ì m j
   have Ù:=ᾁ q m
   apply 𝔮 χ ó ò I (q.mapLe F) (Ì.mapLe F)
   · intro h
     exact C (Ù y (by simpa using h))
   · intro h
     exact B (Ù z (by simpa using h))
   · exact hℓ
   · simpa using j
 by_cases j: ℓ≤ p.length+1
 · exact X Õ Ô p L Ö j
 have õ: 0 < p.length:=by
   have ô:(p.support.toFinset:ᾋ V).ncard=p.length+1:=by
     simp only [Ð,Ë L.support_nodup,
       Å]
   have á:=Ὠ p L d
   have N:=Ύ (G:=K) (v:=v)
     (S:=(p.support.toFinset:ᾋ V)) (by simp)
     (fun w ã => by simpa using á w ã)
   have:=À v Ø
   omega
 let E:=Ų K x p.support
 have f:E⊆S:=fun e M => É e (ᾒ M)
 have D:K.IsClique E:=by
   apply 𝔎 p L d
   intro a m b n g â
   have Û:=f m
   have Ú:=f n
   have Ü:¬ H.Adj a b:=fun h => â ⟨h,Û,Ú⟩
   have ø:({a,b}:ᾋ V)⊆S:=by
     intro c N
     rcases Set.mem_insert_iff.mp N with N | N
     · exact N ▸ Û
     · exact (Set.mem_singleton_iff.mp N) ▸ Ú
   have à:=𝖏 ø Æ
   have N:=Ê à
   have hc₁:=Ò y (insert z (Ŵ K {a,b}))
   have hc₂:=Ò z (Ŵ K {a,b})
   have M:=Í a b g Ü
   change (Ŵ H {a,b}).ncard ≤
     (insert y (insert z (Ŵ K {a,b}))).ncard at N
   omega
 have l:(𝒬 H) E:=fun a m b n g => F (D m n g)
 have Y:∀ e∈E,K.degree e≤ E.ncard:=by
   intro e M
   obtain ⟨q,Ì,ä⟩:=M
   apply 𝓆 q Ì ä
   intro a ñ
   exact ä.mem_iff.mpr (ῠ p d ⟨q,Ì,ä⟩ a ñ)
 have ë:v∈E:=⟨p,L,.refl _⟩
 have R:s - 2≤ E.ncard:=(À v Ø).trans (Y v ë)
 obtain ⟨k,Ã,æ,o⟩:=𝓥 p L (.refl _) D
   (by simp only [Å]; omega)
 let u:=p.getVert (k - 1)
 let w₀:=p.getVert k
 have Ç:u∈S:=É u (p.getVert_mem_support _)
 have È:u∉E:=by
   intro ö
   have:=(o (k - 1) (by omega)).mp ö
   omega
 have hw₀:w₀∈E:=(o k æ).mpr le_rfl
 have huw₀:K.Adj u w₀:=by
   have:=p.adj_getVert_succ (show k - 1 < p.length by omega)
   simpa only [ć Ã] using this
 have Ó:y∉E:=fun h => C (f h)
 have Ñ:z∉E:=fun h => B (f h)
 have í:u≠y:=fun i => C (i ▸ Ç)
 have ì:u≠z:=fun i => B (i ▸ Ç)
 have Z:∀ e∈E,∀ b,H.Adj e b → K.Adj e b∨b=y∨b=z :=
   fun e M => Î e (f M)
 obtain ⟨w₁,hw₁,hw₁ne,huw₁⟩:=𝕿 å Ä A
   l R hw₀ È Ó Ñ í ì Z
   (fun e M î => 𝓉 p L d D Ã æ o M î) Y
 have Ï:=𝓳 p L d D Ã æ o
   hw₁ hw₁ne huw₁
 obtain ⟨w,ã,ê,é⟩:=𝖊 å Ä A
   l R È Ó Ñ Z Ï F
 have Þ:∃ e∈E,e≠w∧K.Adj e u:=by
   by_cases hww₀:w=w₀
   · exact ⟨w₁,hw₁,fun i => hw₁ne (i.trans hww₀),huw₁.symm⟩
   · exact ⟨w₀,hw₀,Ũ hww₀,huw₀.symm⟩
 obtain ⟨b,q,Ì,ç⟩:=𝕴 å Ä A Í
   ⟨Ç,È⟩ ã C B f l J Æ Ï Þ
 exact X ê é q Ì (f ã) (Ý.trans ç)
lemma 𝖓
   (d:¬ (⊤ :Á (Fin 3))⊑G) (v:V) :
   Gᶜ.IsClique ((𝒰 G) v):=by
 intro a h b g e
 refine ⟨e,fun c => ?_⟩
 have f:G.IsNClique 3 {v,a,b} :=
   SimpleGraph.is3Clique_triple_iff.mpr ⟨h,g,c⟩
 exact d ((SimpleGraph.not_cliqueFree_iff_top_isContained 3).mp f.not_cliqueFree)
lemma Ý.mono {m n N M:ℕ} (h:Ý m n N) (d:N≤ M) :
   Ý m n M:=by
 intro G
 let f:Fin N → Fin M:=Fin.castLE d
 let H:=G.comap f
 have i:H⊑G:=⟨⟨⟨f,fun {a b} c => c⟩,ţ d⟩⟩
 have g:Hᶜ⊑Gᶜ:=by
   refine ⟨⟨⟨f,fun {a b} c => ?_⟩,ţ d⟩⟩
   exact ⟨fun e => c.1 (ţ d e),c.2⟩
 rcases h H with ᾩ | z20
 · exact Ŭ (ᾩ.trans i)
 · exact ũ (z20.trans g)
noncomputable def É {V:Type*} (G:Á V) (S:ᾋ V):ℕ :=
 ((ὠ G) S).indepNum
lemma Ἣ [Â V]
   {I:ᾋ V} (d:(𝒪 G) I):I.ncard≤ G.indepNum:=by
 have c:=(show (𝒪 G) (I.toFinset:ᾋ V) by simpa using d).card_le_indepNum
 rwa [← â] at c
lemma ή [Â V] (G:Á V)
   (S:ᾋ V):∃ I⊆S,(𝒪 G) I∧I.ncard=É G S:=by
 obtain ⟨J,d⟩:=((ὠ G) S).exists_isNIndepSet_indepNum
 refine ⟨Ŕ '' (J:ᾋ S),?_,?_,?_⟩
 · rintro v ⟨w,_,rfl⟩
   exact w.property
 · rintro a ⟨x,f,rfl⟩ b ⟨y,e,rfl⟩ hxy hab
   exact d.isIndepSet f e (fun c => hxy (ὥ Ŕ c)) hab
 · rw [ā _ ú,Ð]
   exact d.card_eq
lemma Ἷ [Â V]
   {I S:ᾋ V} (o:(𝒪 G) I) (f:I⊆S):I.ncard≤ É G S:=by
 let J:ᾋ S:=Ŕ ⁻¹' I
 have n:((ὠ G) S).IsIndepSet J:=by
   intro a m b l e c
   exact o m l (fun h => e (Ř h)) c
 have d:Ŕ '' J=I:=by
   ext v
   constructor
   · rintro ⟨w,j,rfl⟩
     exact j
   · intro g
     exact ⟨⟨v,f g⟩,g,rfl⟩
 have i:=Ἣ n
 rw [← ā J ú,d] at i
 exact i
lemma Ί [Â V]
   {S T:ᾋ V} (d:S⊆T):É G S≤ É G T:=by
 obtain ⟨I,e,f,c⟩:=ή G S
 rw [← c]
 exact Ἷ f (e.trans d)
lemma 𝔡 [Â V] (G:Á V) (S:ᾋ V) :
   É G S≤ S.ncard:=by
 obtain ⟨I,d,_,c⟩:=ή G S
 rw [← c]
 exact Ê d
lemma φ [Â V] {S:ᾋ V}
   (e:(𝒮 S)): 0 < É G S:=by
 obtain ⟨x,c⟩:=e
 have f:(𝒪 G) {x}:=ą _ _
 have d:=Ἷ f (ᾎ.mpr c)
 simp only [Þ] at d
 omega
lemma Ἴ [Â V] (G:Á V) :
   É G Set.univ=G.indepNum:=by
 apply le_antisymm
 · obtain ⟨I,_,c,d⟩:=ή G Set.univ
   rw [← d]
   exact Ἣ c
 · obtain ⟨I,c⟩:=G.exists_isNIndepSet_indepNum
   have e:=Ἷ c.isIndepSet (þ _)
   simpa only [Ð,c.card_eq] using e
lemma 𝓊 [Â V]
   {I S:ᾋ V} (q:(𝒪 G) I) (m:I⊆S) :
   É G (S \ Ŵ G I)+I.ncard≤ É G S:=by
 obtain ⟨J,c,p,e⟩:=ή G
   (S \ Ŵ G I)
 have j:Disjoint J I:=Ġ.mpr (by
   intro v n hi
   exact (c n).2 (Ŭ hi))
 have l:(𝒪 G) (J∪I):=by
   intro a g b f i d
   rcases g with g | g <;> rcases f with f | f
   · exact p g f i d
   · exact (c g).2 (ũ ⟨b,f,d.symm⟩)
   · exact (c f).2 (ũ ⟨a,g,d⟩)
   · exact q g f i d
 have o:=Ἷ l (Set.union_subset (fun _ h => (c h).1) m)
 rwa [û j,e] at o
lemma 𝒻 [Â V] (G:Á V) (a:ℕ) :
   (¬ (⊤ :Á (Fin (a+1)))⊑Gᶜ)↔G.indepNum≤ a:=by
 constructor
 · intro h
   obtain ⟨I,c⟩:=G.exists_isNIndepSet_indepNum
   have d:=Ἤ h ((SimpleGraph.isClique_compl G).mpr c.isIndepSet)
   simp only [Ð,c.card_eq] at d
   omega
 · intro h d
   apply d.not_cliqueFree
   intro I c
   have hi:=(SimpleGraph.isNClique_compl G).mp c
   have e:=hi.isIndepSet.card_le_indepNum
   rw [hi.card_eq] at e
   omega
lemma 𝓧 {S:ᾋ V} {I:ᾋ S} :
   ((ὠ G) S).IsIndepSet I↔(𝒪 G) (Ŕ '' I):=by
 constructor
 · intro h a g b f e c
   obtain ⟨x,j,rfl⟩:=g
   obtain ⟨y,i,rfl⟩:=f
   exact h j i (fun d => e (ὥ Ŕ d)) c
 · intro h a g b f e c
   exact h ⟨a,g,rfl⟩ ⟨b,f,rfl⟩ (fun d => e (Ř d)) c
lemma 𝕰 [Â V] (G:Á V)
   (S:ᾋ V) (T:ᾋ S) :
   É ((ὠ G) S) T=É G (Ŕ '' T):=by
 apply le_antisymm
 · obtain ⟨I,c,g,f⟩:=ή ((ὠ G) S) T
   have e:=Ἷ (𝓧.mp g) (Set.image_mono c)
   rwa [ā _ ú,f] at e
 · obtain ⟨I,c,g,f⟩:=ή G (Ŕ '' T)
   let J:ᾋ S:=Ŕ ⁻¹' I
   have d:Ŕ '' J=I:=by
     ext v
     constructor
     · rintro ⟨w,n,rfl⟩
       exact n
     · intro j
       obtain ⟨w,_,rfl⟩:=c j
       exact ⟨w,j,rfl⟩
   have o:((ὠ G) S).IsIndepSet J:=𝓧.mpr (d ▸ g)
   have i:J⊆T:=by
     intro x m
     obtain ⟨y,l,h⟩:=c m
     exact ú h ▸ l
   have e:=Ἷ o i
   rw [← ā J ú,d,f] at e
   exact e
lemma 𝒽 [Â V]
   {A B S:ᾋ V} (u:A⊆S) (s:B⊆S) (j:Disjoint A B)
   (f:∀ a∈A,∀ b∈B,¬ G.Adj a b) :
   É G A+É G B≤ É G S:=by
 obtain ⟨I,e,r,n⟩:=ή G A
 obtain ⟨J,d,q,m⟩:=ή G B
 have l:Disjoint I J:=j.mono e d
 have o:(𝒪 G) (I∪J):=by
   intro a h b g i c
   rcases h with h | h <;> rcases g with g | g
   · exact r h g i c
   · exact f a (e h) b (d g) c
   · exact f b (e g) a (d h) c.symm
   · exact q h g i c
 have p:=Ἷ o (Set.union_subset (e.trans u) (d.trans s))
 rwa [û l,n,m] at p
lemma ῒ [Â V]
   {S:ᾋ V} (hα:É G S≤1):(𝒬 G) S:=by
 intro a m b l e
 by_contra i
 have n:(𝒪 G) {a,b}:=by
   intro x g y f d c
   simp only [ï,î] at g f
   rcases g with rfl | rfl <;> rcases f with rfl | rfl
   · exact d rfl
   · exact i c
   · exact i c.symm
   · exact d rfl
 have j:=Ἷ n (Set.insert_subset m (ᾎ.mpr l))
 rw [š e] at j
 omega
lemma 𝖆 [Â V]
   (g:G.IsBipartite):Fintype.card V≤2*G.indepNum:=by
 obtain ⟨χ⟩:=g
 have c:=Ἣ (χ.isIndepSet_colorClass (0:Fin 2))
 have d:=Ἣ (χ.isIndepSet_colorClass (1:Fin 2))
 have e: χ.colorClass 0∪χ.colorClass 1=Set.univ:=by
   ext v
   simp only [Set.mem_union,SimpleGraph.Coloring.colorClass,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
   have:=(χ v).isLt
   omega
 have f:Disjoint (χ.colorClass 0) (χ.colorClass 1):=by
   apply Ġ.mpr
   intro v hv₀ hv₁
   have c: χ v=0:=hv₀
   have d: χ v=1:=hv₁
   exact (by decide:(0:Fin 2)≠1) (c.symm.trans d)
 have h:=û f
 rw [e,ę,Ä] at h
 omega
lemma Ὺ [Â V]
   (G:Á V) [DecidableRel G.Adj] (v:V) :
   (Ŵ G {v}).ncard=G.degree v+1:=by
 have c:Ŵ G {v}=insert v ((𝒰 G) v):=by
   ext w
   simp [Ŵ,SimpleGraph.mem_neighborSet]
 rw [c,Æ G.notMem_neighborSet_self,Ἥ]
def Ἳ {V:Type*} (G:Á V) (s ε:ℕ):Prop :=
 (s*G.indepNum+ε≤ Nat.card V) ∧
 ∀ T:ᾋ V,(𝒮 T) → T.ncard < Nat.card V → 
   T.ncard < s*É G T+ε
lemma 𝕮 [Â V] [Nonempty V] {s ε:ℕ} (hε: ε≤1) (c:Ἳ G s ε) :
   G.Connected:=by
 simp only [Ἳ,Ä] at c
 obtain ⟨r⟩:= ‹Nonempty V›
 rw [SimpleGraph.connected_iff_exists_forall_reachable]
 refine ⟨r,fun w => ?_⟩
 by_contra m
 let A:ᾋ V:={v | (𝒸 G) r v}
 have e:r∈A:=SimpleGraph.Reachable.refl r
 have d:w∈Aᶜ:=m
 have f:=í A
 rw [Ä] at f
 have j: 0 < A.ncard:=(Ú).mpr ⟨r,e⟩
 have i: 0 < Aᶜ.ncard:=(Ú).mpr ⟨w,d⟩
 have u:=c.2 A ⟨r,e⟩ (by omega)
 have q:=c.2 Aᶜ ⟨w,d⟩ (by omega)
 have hα:=𝒽 (G:=G) (þ A) (þ Aᶜ)
   disjoint_compl_right (by
     intro a o b n g
     exact n (o.trans g.reachable))
 rw [Ἴ] at hα
 have l:=ó s hα
 have p:=c.1
 nlinarith
lemma 𝓮 [Â V]
   {s ε:ℕ} (d:Ἳ G s ε)
   {I:ᾋ V} (l:(𝒪 G) I) (g:(𝒮 I)) :
   s*I.ncard≤(Ŵ G I).ncard ∧
   ((0 < ε∨(Ŵ G I)ᶜ.Nonempty) → 
     s*I.ncard < (Ŵ G I).ncard):=by
 simp only [Ἳ,Ä] at d
 let N:=Ŵ G I
 have i: 0 < N.ncard:=(Ú).mpr (g.mono (fun _ h => Ŭ h))
 have e:=í N
 rw [Ä] at e
 have hα:=𝓊 l (þ I)
 rw [Ἴ,← Ő] at hα
 have n:=ó s hα
 have o:=d.1
 by_cases f:Nᶜ.Nonempty
 · have m:=d.2 Nᶜ f (by omega)
   have c:s*I.ncard < N.ncard:=by nlinarith
   exact ⟨c.le,fun _ => c⟩
 · have j:Nᶜ.ncard=0:=(Set.ncard_eq_zero).mpr (Set.not_nonempty_iff_eq_empty.mp f)
   refine ⟨?_,?_⟩
   · nlinarith
   · rintro (he | hn)
     · nlinarith
     · exact Ċ (f hn)
lemma 𝔧 [Â V] (G:Á V)
   (s ε:ℕ) {D:ᾋ V} (f:D.Nonempty)
   (l:s*É G D+ε≤ D.ncard) :
   ∃ S⊆D,(𝒮 S)∧Ἳ ((ὠ G) S) s ε:=by
 let A:ᾋ ℕ:={n | ∃ S⊆D,(𝒮 S) ∧
   s*É G S+ε≤ S.ncard∧S.ncard=n}
 have p:A.Nonempty:=⟨D.ncard,D,Set.Subset.rfl,f,l,rfl⟩
 obtain ⟨S,d,o,h,i⟩:=Nat.sInf_mem p
 refine ⟨S,d,o,?_,?_⟩
 · rw [Đ]; exact h
 · intro T m q
   by_contra v
   have g:Ŕ '' T⊆D:=by
     rintro x ⟨y,u,rfl⟩
     exact d y.property
   have c:(Ŕ '' T).ncard=T.ncard :=
     ā _ ú
   have j:(Ŕ '' T).ncard∈A:=by
     refine ⟨Ŕ '' T,g,m.image _,?_,rfl⟩
     rw [← 𝕰,c]
     omega
   have e:=Nat.sInf_le j
   rw [c,← i] at e
   have r:S.ncard=Nat.card S:=(Đ S).symm
   omega
lemma 𝖂 [Â V] [Nonempty V] {s ε:ℕ} (h:Ἳ G s ε)
   (c:¬ (⊤ :Á (Fin s))⊑G): 2≤ G.indepNum:=by
 have g: 0 < G.indepNum:=by
   have j := φ (G:=G) (S:=Set.univ) Set.univ_nonempty; rwa [Ἴ] at j
 by_contra l
 have f:G.indepNum=1:=by omega
 have e:(𝒬 G) Set.univ:=ῒ (by
   rw [Ἴ,f])
 have d:=Ἤ c e
 rw [ę,Ä] at d
 have i:=h.1
 rw [f,Ŝ,Ä] at i
 omega
lemma 𝕷 [Â V] [Nonempty V] {s ε:ℕ} [DecidableRel G.Adj] (u: 4≤ s) (hε: ε≤1)
   (d:Ἳ G s ε) (g:¬ (⊤ :Á (Fin s))⊑G) :
   G.Connected ∧ ¬ G.IsBipartite∧2*s+ε≤ Fintype.card V ∧
   (∀ v,s≤ G.degree v) ∧
   (∀ I,(𝒪 G) I → (𝒮 I) → 
     s*I.ncard≤(Ŵ G I).ncard ∧
     ((0 < ε∨(Ŵ G I)ᶜ.Nonempty) → 
       s*I.ncard < (Ŵ G I).ncard)):=by
 have r:Nat.card V=Fintype.card V:=Ä
 have hα:=𝖂 d g
 have f: 2*s+ε≤ Fintype.card V:=by
   have:=d.1
   nlinarith
 refine ⟨𝕮 hε d,?_,f,?_,
   fun I q i => 𝓮 d q i⟩
 · intro e
   have m:=𝖆 e
   have l:=d.1
   nlinarith
 · intro v
   have c:=𝓮 d
     (show (𝒪 G) {v} from ą _ _) (õ v)
   simp only [Þ,Ŝ,Ὺ] at c
   by_cases j:(Ŵ G {v})ᶜ.Nonempty
   · have:=c.2 (ũ j)
     omega
   · have p:Ŵ G {v}=Set.univ:=by
       apply Set.eq_univ_of_forall
       intro w
       by_contra n
       exact j ⟨w,n⟩
     have o:=Ὺ G v
     rw [p,ę,Ä] at o
     omega
lemma 𝒷 [Â V] {ι:Type*}
   (D: ι → ᾋ V) (c:Pairwise (fun i j => Disjoint (D i) (D j)))
   (F:Ì ι):(⋃ i∈F,D i).ncard = ∑ i∈F,(D i).ncard:=by
 induction F using 𝓇 with
 | empty => simp
 | @insert i F hi ih =>
   have g:(⋃ j∈insert i F,D j)=D i ∪ ⋃ j∈F,D j:=by
     simp only [Ń,Set.iUnion_iUnion_eq_or_left]
   rw [g,û,Ł hi,ih]
   apply Ġ.mpr
   intro v e f
   obtain ⟨j,h,d⟩:=Set.mem_iUnion₂.mp f
   exact Ġ.mp (c (by intro l; subst j; exact hi h)) e d
lemma 𝓃 [Â V] {ι:Type*}
   (G:Á V) (D: ι → ᾋ V)
   (e:Pairwise (fun i j => Disjoint (D i) (D j)))
   (F:Ì ι)
   (c:∀ i∈F,∀ j∈F,i≠j → 
     ∀ x∈D i,∀ y∈D j,¬ G.Adj x y) :
   ∑ i∈F,É G (D i)≤ É G (⋃ i∈F,D i):=by
 revert c
 induction F using 𝓇 with
 | empty => simp
 | @insert i F hi ih =>
   intro c
   have q:(⋃ j∈insert i F,D j)=D i ∪ ⋃ j∈F,D j:=by
     simp only [Ń,Set.iUnion_iUnion_eq_or_left]
   rw [q,Ł hi]
   have u:Disjoint (D i) (⋃ j∈F,D j):=by
     apply Ġ.mpr
     intro v h m
     obtain ⟨j,d,g⟩:=Set.mem_iUnion₂.mp m
     exact Ġ.mp (e (by intro s; subst j; exact hi d)) h g
   calc
     _≤ É G (D i)+É G (⋃ j∈F,D j):=by
       exact Nat.add_le_add_left (ih (fun j d l r n =>
         c j (Ŋ d) l (Ŋ r) n)) _
     _≤_:=𝒽 Set.subset_union_left Set.subset_union_right u (by
       intro x p y o
       obtain ⟨j,d,f⟩:=Set.mem_iUnion₂.mp o
       exact c i (Finset.mem_insert_self _ _) j (Ŋ d)
         (by intro s; subst j; exact hi d) x p y f)
def ἇ {V:Type*} (G:Á V) (r:V) (i:ℕ):ᾋ V :=
 {v | (𝒸 G) r v∧G.dist r v=i}
@[simp] lemma ἄ (G:Á V) (r:V) :
   ἇ G r 0={r}:=by
 ext v
 constructor
 · rintro ⟨c,d⟩
   exact (c.dist_eq_zero_iff.mp d).symm
 · rintro rfl
   exact ⟨.refl _,G.dist_self⟩
lemma 𝓂 (G:Á V) (r:V) :
   Pairwise (fun i j => Disjoint (ἇ G r i) (ἇ G r j)):=by
 intro i j c
 apply Ġ.mpr
 intro v hv₁ hv₂
 exact c (hv₁.2.symm.trans hv₂.2)
lemma 𝓡 {r:V}
   {i j:ℕ} (h:i≠j) (d:i % 2=j % 2)
   {x y:V} (f:x∈ἇ G r i) (e:y∈ἇ G r j) :
   ¬ G.Adj x y:=by
 intro c
 have g:=c.diff_dist_adj (u:=r)
 rw [f.2,e.2] at g
 omega
def ἕ (i:ℕ):Ì ℕ :=
 (Finset.range (i+1)).filter (fun j => j % 2=i % 2)
def Κ (α:ℕ → ℕ) (i:ℕ):ℕ:= ∑ j∈ἕ i,α j
@[simp] lemma ᾌ (α:ℕ → ℕ):Κ α 0=α 0:=by
 simp [Κ,ἕ,ł]
lemma 𝔒 (α:ℕ → ℕ) {i:ℕ} (hi: 1≤ i) :
   Κ α i+Κ α (i - 1) = ∑ j∈Finset.range (i+1),α j:=by
 unfold Κ ἕ
 rw [ł,ł]
 have e:i - 1+1=i:=by omega
 rw [e]
 have c:i % 2≠(i - 1) % 2:=by omega
 have f:(∑ j∈Finset.range i,if j % 2=(i - 1) % 2 then α j else 0) =
     ∑ j∈Finset.range (i+1),if j % 2=(i - 1) % 2 then α j else 0:=by
   rw [Finset.sum_range_succ,ř c,ĕ]
 rw [f,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro j l
 by_cases h:j % 2=i % 2
 · have d:j % 2≠(i - 1) % 2:=by omega
   simp only [if_pos h,ř d,ĕ]
 · have g :j % 2=(i - 1) % 2:=by omega
   simp only [ř h,if_pos g,Nat.zero_add]
lemma 𝕭 [Â V] (G:Á V)
   (r:V) (i:ℕ) :
   Κ (fun j => É G (ἇ G r j)) i≤ G.indepNum:=by
 apply le_trans (𝓃 G (ἇ G r)
   (𝓂 G r) (ἕ i) ?_)
 · simpa [Ἴ] using
     (Ί (G:=G) (þ (⋃ j∈ἕ i,ἇ G r j)))
 · intro j e l d c x g y f
   simp only [ἕ,ń,ᾚ] at e d
   exact 𝓡 c (e.2.trans d.2.symm) g f
@[simp] lemma ἲ [Â V] (G:Á V)
   (v:V):É G {v}=1:=by
 have d:=φ (G:=G) (õ v)
 have c:=𝔡 G {v}
 simp only [Þ] at c
 omega
lemma 𝓱 [Â V]
   {k:ℕ} (g: 1≤ k)
   (d:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard) (r:V) :
   (ἇ G r 1).Nonempty:=by
 have h:=d {r} (ą _ _) (õ r)
 simp only [Þ,Ŝ,Ὺ] at h
 have c: 0 < ((𝒰 G) r).ncard:=by
   rw [Ἥ]
   omega
 obtain ⟨v,f⟩:=(Ú).mp c
 have e:G.Adj r v:=f
 exact ⟨v,e.reachable,G.dist_eq_one_iff_adj.mpr e⟩
lemma 𝕽 {r:V}
   (d:(ἇ G r 1).Nonempty) (i:ℕ) :
   (⋃ j∈ἕ i,ἇ G r j).Nonempty:=by
 by_cases hi:i % 2=0
 · refine ⟨r,Set.mem_iUnion₂.mpr ⟨0,?_,?_⟩⟩
   · simp [ἕ,hi]
   · simp
 · obtain ⟨v,c⟩:=d
   refine ⟨v,Set.mem_iUnion₂.mpr ⟨1,?_,c⟩⟩
   simp only [ἕ,ń,ᾚ]
   omega
lemma 𝖎
   {r:V} {i:ℕ} {I:ᾋ V}
   (l:I ⊆ ⋃ j∈ἕ i,ἇ G r j) :
   Ŵ G I ⊆ ⋃ j∈Finset.range (i+2),ἇ G r j:=by
 intro v e
 rcases e with e | ⟨w,m,c⟩
 · obtain ⟨j,f,g⟩:=Set.mem_iUnion₂.mp (l e)
   have h:j < i+1:=(Finset.mem_filter.mp f).1 |> ᾚ.mp
   exact Set.mem_iUnion₂.mpr ⟨j,ᾚ.mpr (by omega),g⟩
 · obtain ⟨j,f,d⟩:=Set.mem_iUnion₂.mp (l m)
   have h:j < i+1:=(Finset.mem_filter.mp f).1 |> ᾚ.mp
   have n:=c.diff_dist_adj (u:=r)
   rw [d.2] at n
   exact Set.mem_iUnion₂.mpr ⟨G.dist r v,ᾚ.mpr (by omega),
     d.1.trans c.reachable,rfl⟩
lemma 𝔙 [Â V]
   {k:ℕ} (w: 1≤ k)
   (c:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard)
   (r:V) {i:ℕ} (hi: 1≤ i) :
   k*Κ (fun j => É G (ἇ G r j)) (i - 1) ≤
     ∑ j∈Finset.range i,(ἇ G r (j+1)).ncard:=by
 let U:= ⋃ j∈ἕ (i - 1),ἇ G r j
 have g:=𝕽 (𝓱 w c r) (i - 1)
 obtain ⟨I,n,A,e⟩:=ή G U
 have f:(𝒮 I):=(Ú).mp (by
   rw [e]
   exact φ g)
 have u:Κ (fun j => É G (ἇ G r j)) (i - 1) ≤
     É G U:=by
   apply 𝓃 G (ἇ G r) (𝓂 G r)
   intro j p l o h x s y q
   simp only [ἕ,ń,ᾚ] at p o
   exact 𝓡 h (p.2.trans o.2.symm) s q
 have z:=𝖎 n
 have d:=Ê z
 rw [𝒷 _ (𝓂 G r)] at d
 have m:i - 1+2=i+1:=by omega
 rw [m,Finset.sum_range_succ',ἄ,Þ] at d
 have B:=c I A f
 have v:=ó k u
 rw [← e] at v
 omega
lemma 𝕹 (α n:ℕ → ℕ) {s ε:ℕ}
   (J: 4≤ s) (hε: ε≤1) (hα₀: α 0=1) (hn₁: 0 < n 1)
   (p:∀ i,Κ α i≤2*s+ε)
   (e:∀ i,1≤ i → i≤ s → 
     (2*s+ε)*Κ α (i - 1) ≤ ∑ j∈Finset.range i,n (j+1)) :
   ∃ i,1≤ i∧i≤ s∧0 < n i∧s*α i+ε≤ n i:=by
 by_contra x
 push Not at x
 have d:∀ i,1≤ i → i≤ s → n i≤ s*α i:=by
   intro i hi c
   by_cases z: 0 < n i
   · have:=x i hi c z
     omega
   · omega
 have g:∀ i,1≤ i → i≤ s → 
     (∑ j∈Finset.range i,n (j+1))≤ s * ∑ j∈Finset.range i,α (j+1):=by
   intro i hi c
   rw [Finset.mul_sum]
   apply ŀ
   intro j y
   have A :=ᾚ.mp y
   exact d (j+1) (by omega) (by omega)
 have r: ε=0 → ∀ i,1≤ i → i≤ s → 
     (∑ j∈Finset.range i,n (j+1)) < s * ∑ j∈Finset.range i,α (j+1):=by
   intro l i hi c
   rw [Finset.mul_sum]
   apply Finset.sum_lt_sum
   · intro j y
     have A :=ᾚ.mp y
     exact d (j+1) (by omega) (by omega)
   · refine ⟨0,ᾚ.mpr (by omega),?_⟩
     have:=x 1 (by omega) (by omega) hn₁
     simpa [l] using this
 have o:∀ i,1≤ i → 
     (∑ j∈Finset.range i,α (j+1))+1=Κ α i+Κ α (i - 1):=by
   intro i hi
   have h:=𝔒 α hi
   rw [Finset.sum_range_succ',hα₀] at h
   exact h.symm
 have u:∀ i,1≤ i → i≤ s → 0 < Κ α (i - 1) → 
     Κ α (i - 1)+2≤ Κ α i:=by
   intro i hi c K
   have w:=e i hi c
   have I:=g i hi c
   have B:=o i hi
   by_contra v
   have q:=ó s
     (show Κ α i≤ Κ α (i - 1)+1 by omega)
   by_cases l: ε=0
   · have m:=r l i hi c
     rw [l,ĕ] at w
     nlinarith
   · have he₁: ε=1:=by omega
     rw [he₁] at w
     nlinarith
 have f:∀ i,i≤ s → 2*i+1≤ Κ α i:=by
   intro i
   induction i with
   | zero => simp [hα₀]
   | succ i ih =>
     intro c
     have hi:=ih (by omega)
     have m:=u (i+1) (by omega) c (by simpa using (show 0 < Κ α i by omega))
     simp only [Nat.add_sub_cancel] at m
     omega
 have E:=p s
 by_cases l: ε=0
 · have:=f s (by omega)
   omega
 · have he₁: ε=1:=by omega
   have D:=f (s - 1) (by omega)
   have C:s < Κ α (s - 1):=by omega
   have F:Κ α (s - 1)+3≤ Κ α s:=by
     have w:=e s (by omega) (by omega)
     rw [he₁] at w
     have I:=g s (by omega) (by omega)
     have B:=o s (by omega)
     by_contra v
     have q:=ó s
       (show Κ α s≤ Κ α (s - 1)+2 by omega)
     nlinarith
   omega
lemma 𝕾 [Â V]
   {k:ℕ} (l: 8≤ k) (hα:G.indepNum≤ k)
   (d:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard) (r:V) :
   ∃ i,1≤ i∧i≤ k / 2∧(ἇ G r i).Nonempty ∧
     (k / 2)*É G (ἇ G r i)+k % 2 ≤
       (ἇ G r i).ncard:=by
 have c: 2*(k / 2)+k % 2=k:=by omega
 obtain ⟨i,hi,e,f,g⟩:=𝕹
   (fun j => É G (ἇ G r j))
   (fun j => (ἇ G r j).ncard)
   (s:=k / 2) (ε:=k % 2) (by omega) (by omega) (by simp)
   ((Ú).mpr (𝓱 (by omega) d r))
   (by intro i; rw [c]; exact (𝕭 G r i).trans hα)
   (by intro i hi e; rw [c]; exact 𝔙 (by omega) d r hi)
 exact ⟨i,hi,e,(Ú).mp f,g⟩
lemma 𝕸 [Â V]
   {k:ℕ} (g: 8≤ k) (hα:G.indepNum≤ k)
   (d:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard) (r:V) :
   ∃ i,1≤ i∧i≤ k / 2 ∧ ∃ S⊆ἇ G r i,
     (𝒮 S)∧Ἳ ((ὠ G) S) (k / 2) (k % 2):=by
 obtain ⟨i,hi,e,m,j⟩:=𝕾 g hα d r
 obtain ⟨S,f,l,c⟩:=𝔧 G (k / 2) (k % 2) m j
 exact ⟨i,hi,e,S,f,l,c⟩
lemma 𝓲 {r v:V}
   (h:(𝒸 G) r v) (f:v≠r) :
   ∃ w,G.Adj v w∧(𝒸 G) r w∧G.dist r w+1=G.dist r v:=by
 obtain ⟨p,g⟩:=h.symm.exists_walk_length_eq_dist
 rw [G.dist_comm] at g
 cases p with
 | nil => exact Ċ (f rfl)
 | @cons v w r c p =>
   refine ⟨w,c,p.reachable.symm,?_⟩
   have i:G.dist r w≤ p.length:=by
     simpa only [G.dist_comm] using G.dist_le p
   have e:=c.reachable.dist_triangle_right r
   have d:=c.symm.reachable.dist_triangle_right r
   rw [G.dist_eq_one_iff_adj.mpr c] at e
   rw [G.dist_eq_one_iff_adj.mpr c.symm] at d
   simp only [Ö] at g
   omega
structure ì {V:Type*} (G:Á V) (r:V) where
 ᾦ:V → V
 step:∀ v,(𝒸 G) r v → v≠r → 
   G.Adj v (ᾦ v)∧(𝒸 G) r (ᾦ v) ∧
     G.dist r (ᾦ v)+1=G.dist r v
lemma 𝕱 (G:Á V) (r:V) :
   Nonempty (ì G r):=by
 let f:V → V:=fun v => if h:(𝒸 G) r v∧v≠r then
   (𝓲 h.1 h.2).choose else v
 refine ⟨⟨f,?_⟩⟩
 intro v d c
 dsimp [f]
 rw [dif_pos ⟨d,c⟩]
 exact (𝓲 d c).choose_spec
lemma ì.ῆ {r:V}
   (B:ì G r) {v:V} (f:(𝒸 G) r v)
   (n:ℕ) (i:n≤ G.dist r v) :
   (𝒸 G) r (B.ᾦ^[n] v)∧G.dist r (B.ᾦ^[n] v)+n=G.dist r v:=by
 induction n with
 | zero => simpa using f
 | succ n ih =>
   have d :n≤ G.dist r v:=by omega
   obtain ⟨g,h⟩:=ih d
   have c:B.ᾦ^[n] v≠r:=by
     intro e
     rw [e,G.dist_self] at h
     omega
   obtain ⟨j,hr',hd'⟩:=B.step _ g c
   rw [Function.iterate_succ_apply']
   exact ⟨hr',by omega⟩
lemma ì.𝕡 {r:V}
   (B:ì G r) {v:V} (l:(𝒸 G) r v)
   (n:ℕ) (q:n≤ G.dist r v) :
   ∃ p:G.Walk v (B.ᾦ^[n] v),p.IsPath∧p.length=n ∧
     ∀ w∈p.support,∃ j,j≤ n∧w=B.ᾦ^[j] v:=by
 induction n with
 | zero =>
   refine ⟨.nil,by simp,rfl,?_⟩
   intro w e
   refine ⟨0,by omega,?_⟩
   simpa using e
 | succ n ih =>
   obtain ⟨p,o,i,d⟩:=ih (by omega)
   obtain ⟨m,u⟩:=B.ῆ l n (by omega)
   obtain ⟨x,_,_⟩:=B.step _ m (by
     intro c
     rw [c,G.dist_self] at u
     omega)
   have f:G.Adj (B.ᾦ^[n] v) (B.ᾦ^[n+1] v):=by
     simpa only [Function.iterate_succ_apply'] using x
   have g:B.ᾦ^[n+1] v∉p.support:=by
     intro e
     obtain ⟨j,s,c⟩:=d _ e
     have h₁:=(B.ῆ l (n+1) q).2
     have h₂:=(B.ῆ l j (by omega)).2
     rw [c] at h₁
     omega
   refine ⟨p.concat f,o.concat g f,by rw [ü,i],?_⟩
   intro w e
   rw [ē,List.mem_append,Ĉ] at e
   rcases e with e | rfl
   · obtain ⟨j,s,c⟩:=d w e
     exact ⟨j,by omega,c⟩
   · exact ⟨n+1,by omega,rfl⟩
def ἆ {V:Type*} {G:Á V} {r:V}
   (B:ì G r) (i:ℕ) (v:V) (j:ℕ):V :=
 B.ᾦ^[i - j] v
lemma 𝔛 {r v:V}
   (B:ì G r) {i j:ℕ}
   (c:v∈ἇ G r i) (d:j≤ i) :
   (𝒸 G) r (ἆ B i v j)∧G.dist r (ἆ B i v j)=j:=by
 have h:=B.ῆ c.1 (i - j) (by rw [c.2]; omega)
 rw [c.2] at h
 exact ⟨h.1,by dsimp [ἆ]; omega⟩
@[simp] lemma Ů {r:V}
   (B:ì G r) (i:ℕ) (v:V):ἆ B i v i=v:=by
 simp [ἆ]
lemma 𝓗 {r v:V}
   (B:ì G r) {i:ℕ} (c:v∈ἇ G r i) :
   ἆ B i v 0=r:=by
 obtain ⟨d,e⟩:=𝔛 B c (ĺ i)
 exact (d.dist_eq_zero_iff.mp e).symm
lemma 𝓦 {r:V}
   (B:ì G r) {i j l:ℕ} (d:j≤ l) (c:l≤ i) (v:V) :
   B.ᾦ^[l - j] (ἆ B i v l)=ἆ B i v j:=by
 unfold ἆ
 rw [← Function.iterate_add_apply]
 congr 1
 omega
lemma 𝓞 {r v:V}
   (B:ì G r) {i j:ℕ}
   (c:v∈ἇ G r i) (m:j≤ i) :
   ∃ p:G.Walk v (ἆ B i v j),p.IsPath∧p.length=i - j ∧
     ∀ w∈p.support,j≤ G.dist r w∧G.dist r w≤ i ∧
       ἆ B i v (G.dist r w)=w:=by
 obtain ⟨p,g,d,f⟩:=B.𝕡 c.1 (i - j) (by rw [c.2]; omega)
 refine ⟨p,g,d,?_⟩
 intro w e
 obtain ⟨t,l,rfl⟩:=f w e
 have h:=(B.ῆ c.1 t (by rw [c.2]; omega)).2
 rw [c.2] at h
 refine ⟨by omega,by omega,?_⟩
 unfold ἆ
 rw [show i - G.dist r (B.ᾦ^[t] v)=t by omega]
lemma 𝔗 {r:V}
   (B:ì G r) {i:ℕ} {S:ᾋ V}
   (q:S⊆ἇ G r i) (o:∃ x∈S,∃ y∈S,x≠y) :
   ∃ d,d < i ∧ ∃ c,(∀ v∈S,ἆ B i v d=c) ∧
     ∃ x∈S,∃ y∈S,ἆ B i x (d+1)≠ἆ B i y (d+1):=by
 obtain ⟨x,p,y,s,n⟩:=o
 let P:ℕ → Prop:=fun d => ∀ v∈S,ἆ B i v d=ἆ B i x d
 have h₀:P 0:=by
   intro v l
   rw [𝓗 B (q l),𝓗 B (q p)]
 let d:=Nat.findGreatest P i
 have w:d≤ i:=Nat.findGreatest_le i
 have e:P d:=Nat.findGreatest_spec (ĺ i) h₀
 have g:d < i:=by
   by_contra m
   have u:d=i:=by omega
   have j:=e y s
   simp only [u,Ů] at j
   exact n j.symm
 refine ⟨d,g,ἆ B i x d,e,?_⟩
 by_contra m
 push Not at m
 have f:P (d+1):=by
   intro v l
   exact m v l x p
 have j:=Nat.le_findGreatest (by omega:d+1≤ i) f
 change d+1≤ d at j
 omega
lemma 𝓅 {x y:V}
   (p:G.Walk x y) (d:p.IsPath):x∉p.support.tail:=by
 have c:=d.support_nodup
 rw [← p.cons_tail_support,ļ] at c
 exact c.1
lemma 𝔘 {r y z:V}
   (B:ì G r) {i d:ℕ}
   (J:y∈ἇ G r i) (I:z∈ἇ G r i) (F:d < i)
   (o:ἆ B i y d=ἆ B i z d)
   (s:ἆ B i y (d+1)≠ἆ B i z (d+1)) :
   ∃ p:G.Walk y z,p.IsPath∧p.length=2*(i - d) ∧
     ∀ w∈p.support,G.dist r w=i → w=y∨w=z:=by
 obtain ⟨p,L,u,l⟩:=𝓞 B J F.le
 obtain ⟨q,x,C,j⟩:∃ q:G.Walk z (ἆ B i y d),
     q.IsPath∧q.length=i - d ∧ ∀ w∈q.support,
       d≤ G.dist r w∧G.dist r w≤ i∧ἆ B i z (G.dist r w)=w:=by
   obtain ⟨q,x,M,K⟩:=𝓞 B I F.le
   refine ⟨q.copy rfl o.symm,by simpa using x,by simpa using M,?_⟩
   simpa only [SimpleGraph.Walk.support_copy] using K
 have n:∀ w∈p.support,w∈q.support → w=ἆ B i y d:=by
   intro w f c
   obtain ⟨N,e,g⟩:=l w f
   obtain ⟨_,_,D⟩:=j w c
   by_cases E:G.dist r w=d
   · simpa only [E] using g.symm
   · have m:d+1≤ G.dist r w:=by omega
     have h₁:=𝓦 B m e y
     have h₂:=𝓦 B m e z
     rw [g] at h₁
     rw [D] at h₂
     exact Ċ (s (h₁.symm.trans h₂))
 refine ⟨p.append q.reverse,?_,?_,?_⟩
 · rw [ĸ,Ĕ,List.nodup_append']
   refine ⟨L.support_nodup,x.reverse.support_nodup.tail,?_⟩
   apply List.disjoint_left.mpr
   intro w f c
   have v :w∈q.support:=by
     simpa only [ö,Ą] using İ c
   have E:=n w f v
   subst w
   exact 𝓅 q.reverse x.reverse c
 · simp only [ý,ë,u,C]
   omega
 · intro w f e
   rw [Ĕ,List.mem_append] at f
   rcases f with f | f
   · have A:=(l w f).2.2
     simpa only [e,Ů] using Ŭ A.symm
   · have c:w∈q.support:=by
       simpa only [ö,Ą] using İ f
     have A:=(j w c).2.2
     simpa only [e,Ů] using ũ A.symm
lemma 𝔞 {r y z:V} {i:ℕ}
   (p:G.Walk y z) (m:p.IsPath)
   (f:∀ w∈p.support,G.dist r w=i)
   (q:G.Walk y z) (l:q.IsPath) (j: 1 < q.length)
   (e:∀ w∈q.support,G.dist r w=i → w=y∨w=z) :
   (p.append q.reverse).IsCycle:=by
 apply m.isCycle_append l.reverse
 · apply List.disjoint_left.mpr
   intro w d c
   have h :=İ d
   have g :w∈q.support:=by
     simpa only [ö,Ą] using İ c
   rcases e w g (f w h) with rfl | rfl
   · exact 𝓅 p m d
   · exact 𝓅 q.reverse l.reverse c
 · exact ũ (by simpa only [ë] using j)
lemma 𝒵 {x y:V}
   (p:G.Walk x y) (d:p.IsPath) (e: 2≤ p.length) (c:G.Adj y x) :
   (ä c p).IsCycle:=by
 apply (p.cons_isCycle_iff c).mpr
 refine ⟨d,?_⟩
 intro f
 have g:=d.length_eq_one_of_mem_edges (by simpa only [Sym2.eq_swap] using f)
 omega
lemma 𝓪
   (h:G.Connected) {x:V} (c:G.Walk x x) (l:c.IsCycle)
   (e:∃ z,z∉c.support) :
   ∃ u v,∃ p:G.Walk u v,p.IsPath∧p.length=c.length:=by
 obtain ⟨z,m⟩:=e
 obtain ⟨w⟩:=h.preconnected x z
 obtain ⟨d,_,j,i⟩:=w.exists_boundary_dart {v | v∈c.support} c.start_mem_support m
 let q:=c.rotate d.fst j
 have n:q.IsCycle:=l.rotate j
 have g:q.length=c.length:=c.length_rotate _ _
 have f:d.snd∉q.tail.reverse.support:=by
   intro o
   have hm₁:d.snd∈q.tail.support:=by
     simpa only [ö,Ą] using o
   have hm₂:d.snd∈q.support:=q.isSubwalk_rfl.tail.support_subset hm₁
   exact i ((c.mem_support_rotate_iff _ _).mp hm₂)
 let p:=ä d.adj.symm q.tail.reverse
 refine ⟨d.snd,_,p,?_,?_⟩
 · exact n.isPath_tail.reverse.cons f
 · have r:=l.three_le_length
   simp only [p,Ö,ë,
     SimpleGraph.Walk.length_tail,g]
   omega
lemma 𝓜 [Â V]
   [DecidableRel G.Adj] {d:ℕ} (Î: 2≤ d) (r:G.Connected)
   (i:∀ v,d≤ G.degree v) :
   ∃ x y,∃ p:G.Walk x y,p.IsPath∧min (Fintype.card V) (2*d+1)≤ p.length+1:=by
 let:Nonempty V:=r.nonempty
 obtain ⟨x,y,p,n,h⟩:=SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
 refine ⟨x,y,p,n,?_⟩
 by_contra Ã
 have É:p.length < 2*d:=by omega
 have Í:p.length+1 < Fintype.card V:=by omega
 let W:ᾋ V:={v | v∈p.support}
 have g:W.ncard=p.length+1:=by
   have j:W=(p.support.toFinset:ᾋ V):=by ext v; simp [W]
   rw [j,Ð,Ë n.support_nodup,
     Å]
 have B:∀ v,G.Adj y v → v∈p.support :=
   Ὠ p n (fun v q m => h x v q m)
 have D:∀ v,G.Adj x v → v∈p.support:=by
   intro v f
   have:=Ὠ p.reverse n.reverse
     (fun v q m => by simpa using h y v q m) v f
   simpa using this
 have È:d≤ p.length:=by
   have o:=Ύ (G:=G) (v:=y)
     (show y∈W from p.end_mem_support) (fun v f => B v f)
   rw [g] at o
   have:=i y
   omega
 let E:=Ų G x p.support
 have Ï:d≤ E.ncard :=
   (i y).trans (𝓆 p n (ĥ _) B)
 have Y:x∉E:=𝒶 (by rw [Å]; omega)
 have À:∃ e,e∈E∧G.Adj x e:=by
   by_contra A
   push Not at A
   have K:Disjoint E ((𝒰 G) x):=by
     exact Ġ.mpr (fun e N Ã => A e N Ã)
   have J:insert x (E∪(𝒰 G) x)⊆W:=by
     intro v f
     rcases f with rfl | f
     · exact p.start_mem_support
     · rcases f with f | f
       · exact ᾒ f
       · exact D v f
   have I:x∉E∪(𝒰 G) x:=by simp [Y]
   have o:=Ê J
   rw [Æ I,û K,
     Ἥ,g] at o
   have Ç:=i x
   omega
 obtain ⟨e,N,w⟩:=À
 obtain ⟨q,m,L⟩:=N
 have S:q.length=p.length:=by
   have:=L.length_eq
   simp only [Å] at this
   omega
 let c:=ä w.symm q
 have o:c.IsCycle:=𝒵 q m (by omega) w.symm
 have F:∃ z,z∉c.support:=by
   have Z:W≠Set.univ:=by
     intro j
     rw [j,ę,Ä] at g
     omega
   have C:∃ z,z∉W:=by
     by_contra M
     push Not at M
     exact Z (Set.eq_univ_of_forall M)
   obtain ⟨z,Á⟩:=C
   refine ⟨z,?_⟩
   intro s
   simp only [c,č,List.mem_cons] at s
   rcases s with rfl | X
   · exact Á (L.mem_iff.mp q.end_mem_support)
   · exact Á (L.mem_iff.mp X)
 obtain ⟨u,v,R,Ì,l⟩:=𝓪 r c o F
 have M:=h u v R Ì
 simp only [c,Ö,S] at l
 omega
lemma 𝔨 [Â V]
   {k:ℕ} (à: 8≤ k) {r:V} {i:ℕ} (hi:i≤ k / 2)
   {S:ᾋ V} (l:S⊆ἇ G r i) (Û:(𝒮 S))
   (Ç:Ἳ ((ὠ G) S) (k / 2) (k % 2))
   (È:¬ (⊤ :Á (Fin (k / 2)))⊑G) :
   À (k+1)⊑G:=by
 let:Nonempty S:=Û.to_subtype
 let H:=(ὠ G) S
 let f:H ↪g G:=Ā S
 have n:¬ (⊤ :Á (Fin (k / 2)))⊑H :=
   fun Ð => È (Ð.trans f.isContained)
 obtain ⟨C,Ì,Þ,D,Z⟩ :=
   𝕷 (by omega: 4≤ k / 2) (by omega:k % 2≤1) Ç n
 have Ó:k≤ Fintype.card S:=by omega
 obtain ⟨B⟩:=𝕱 G r
 have Y:∃ x∈S,∃ y∈S,x≠y :=
   (Ĭ).mp (by
     rw [← Đ,Ä]
     omega)
 obtain ⟨d,Ù,c,Ñ,x,Å,z,Õ,Ë⟩:=𝔗 B l Y
 let ℓ:=k+1 - 2*(i - d)
 have F: 1≤ℓ:=by dsimp [ℓ]; omega
 have K:∀ a b:S,a≠b → ¬ H.Adj a b → 
     2*(k / 2)≤(Ŵ H {a,b}).ncard:=by
   intro a b Í j
   have Ý:(𝒪 H) {a,b}:=by
     intro x Å y Î E u
     simp only [ï,î] at Å Î
     rcases Å with rfl | rfl <;> rcases Î with rfl | rfl
     · exact E rfl
     · exact j u
     · exact j u.symm
     · exact E rfl
   have Æ:=(Z {a,b} Ý (Set.insert_nonempty _ _)).1
   simpa only [š Í,Nat.mul_comm] using Æ
 have J:∃ y z:S,ἆ B i y.val (d+1) ≠
     ἆ B i z.val (d+1) ∧ ∃ p:H.Walk y z,p.IsPath∧p.length=ℓ:=by
   by_cases Ò:i - d=1
   · obtain ⟨y,z,p,s,Ô⟩:=𝓜
       (by omega: 2≤ k / 2) C D
     have e: ℓ≤ p.length:=by dsimp [ℓ] at *; omega
     have m:=s.take ℓ
     have I:(p.take ℓ).length=ℓ:=by rw [Ķ,inf_eq_left.mpr e]
     refine ⟨y,p.getVert ℓ,?_,p.take ℓ,m,I⟩
     have Æ:d+1=i:=by omega
     simp only [Æ,Ů]
     intro o
     have Ø:=(m.nil_iff_eq).mpr (Ř o)
     have Ð:=Ø.length_eq_zero
     omega
   · let χ:S → Fin 2:=fun v =>
       if ἆ B i v.val (d+1)=ἆ B i x (d+1) then 0 else 1
     have hχ:∃ y z,χ y≠χ z:=by
       refine ⟨⟨x,Å⟩,⟨z,Õ⟩,?_⟩
       simp [χ,Ũ Ë]
     have L: ℓ≤2*(k / 2) - 2:=by dsimp [ℓ]; omega
     obtain ⟨y,z,Ê,p,s,e⟩:=𝓼 H (k / 2) (by omega)
       C Ì n D K χ hχ ℓ F L
     refine ⟨y,z,?_,p,s,e⟩
     intro o
     apply Ê
     simp only [χ,o]
 obtain ⟨y,z,X,p,s,e⟩:=J
 have R:ἆ B i y.val d=ἆ B i z.val d :=
   (Ñ y.val y.property).trans (Ñ z.val z.property).symm
 obtain ⟨q,Ö,A,M⟩:=𝔘 B (l y.property) (l z.property)
   Ù R X
 let É:H  →g G:=⟨Ŕ,fun Ú => Ú⟩
 let P:G.Walk y.val z.val:=p.map É
 have Ü:P.IsPath:=s.map ú
 have N:∀ w∈P.support,G.dist r w=i:=by
   intro w Ï
   rw [SimpleGraph.Walk.support_map] at Ï
   obtain ⟨v,_,rfl⟩:=Ň.mp Ï
   exact (l v.property).2
 have Ã:=𝔞 P Ü N q Ö (by rw [A]; omega) M
 apply (ÿ (by omega: 2 < k+1)).mpr
 refine ⟨y.val,P.append q.reverse,Ã,?_⟩
 dsimp only [P]
 rw [ý,ë,
   SimpleGraph.Walk.length_map,e,A]
 dsimp [ℓ]
 omega
lemma 𝔢 [Â V] [Nonempty V] {k:ℕ} (j: 8≤ k) (hα:G.indepNum≤ k)
   (d:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard)
   (c:¬ À (k+1)⊑G) :
   (⊤ :Á (Fin (k / 2)))⊑G:=by
 by_contra f
 obtain ⟨r⟩:= ‹Nonempty V›
 obtain ⟨i,_,hi,S,g,l,e⟩:=𝕸 j hα d r
 exact c (𝔨 j hi g l e f)
lemma 𝔴 [Â V] (G:Á V)
   (a:ℕ) (c:¬ (⊤ :Á (Fin 3))⊑G) (hα:G.indepNum≤ a) :
   2*Fintype.card V≤ a*(a+3):=by
 induction a generalizing V with
 | zero =>
   have i:IsEmpty V:=⟨fun v => by
     have o:(𝒪 G) {v}:=ą _ _
     have n:=(Ἣ o).trans hα
     simp at n⟩
   let:=i
   simp
 | succ a ih =>
   cases isEmpty_or_nonempty V with
   | inl l => let:=l; simp
   | inr l =>
     let:=l
     obtain ⟨v⟩:=l
     have e:(𝒪 G) ((𝒰 G) v) :=
       (SimpleGraph.isClique_compl G).mp (𝖓 c v)
     have g:=(Ἣ e).trans hα
     let N:=Ŵ G {v}
     let R:=Nᶜ
     have p:N.ncard≤ a+2:=by
       dsimp [N]
       rw [Ὺ]
       rw [Ἥ] at g
       omega
     have hαR:((ὠ G) R).indepNum≤ a:=by
       have m:=𝓊
         (show (𝒪 G) {v} from ą _ _) (þ {v})
       rw [Ἴ,Þ,← Ő] at m
       change É G R+1≤ G.indepNum at m
       change É G R≤ a
       omega
     have f:¬ (⊤ :Á (Fin 3))⊑(ὠ G) R :=
       fun h => c (h.trans (Ā R).isContained)
     have d:=ih ((ὠ G) R) f hαR
     rw [← Ä,Đ] at d
     have j:=í N
     rw [Ä] at j
     change 2*R.ncard≤ a*(a+3) at d
     nlinarith
lemma 𝖍 [Â V]
   {k a:ℕ} (j: 3≤ k) (_ha: 2≤ a) (g:a≤ k)
   (d:Fintype.card V=k*a+1) (hα:G.indepNum≤ a) :
   (⊤ :Á (Fin 3))⊑G:=by
 by_contra e
 have f:=𝔴 G a e hα
 rw [d] at f
 have c:a+3≤2*k:=by omega
 have i:=ó a c
 nlinarith
lemma ᾃ [Â V]
   (G:Á V) (t:ℕ) :
   (⊤ :Á (Fin t))⊑G↔t≤ G.cliqueNum:=by
 constructor
 · intro f
   have d:=f.not_cliqueFree
   simp only [SimpleGraph.CliqueFree,not_forall,not_not] at d
   obtain ⟨Q,c⟩:=d
   have e:=c.isClique.card_le_cliqueNum
   rwa [c.card_eq] at e
 · intro f
   by_contra d
   obtain ⟨Q,c⟩:=G.exists_isNClique_cliqueNum
   have e:=Ἤ d c.isClique
   rw [Ð,c.card_eq] at e
   omega
lemma ŕ [Â V]
   {k a:ℕ} (l: 3≤ k) (m: 2≤ a) (d:a≤ k)
   (j:Fintype.card V=k*a+1) (hα:G.indepNum≤ a)
   (c:¬ À (k+1)⊑G)
   (i:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard) :
   max 3 (k / 2)≤ G.cliqueNum∧G.cliqueNum≤ k:=by
 have e:=(ᾃ G 3).mp
   (𝖍 l m d j hα)
 refine ⟨max_le e ?_,?_⟩
 · by_cases f: 8≤ k
   · let:Nonempty V:=Fintype.card_pos_iff.mp (by omega)
     exact (ᾃ G _).mp
       (𝔢 f (hα.trans d) i c)
   · omega
 · by_contra n
   have g:=(ᾃ G (k+1)).mpr (by omega)
   exact c ((SimpleGraph.IsContained.of_le (show À (k+1) ≤ ⊤
     from le_top)).trans g)
lemma ῗ [Â V]
   (hα:G.indepNum≤2) {x y z:V} (g:x≠y) (f:x≠z)
   (e:y≠z) (j:¬ G.Adj x z) (i:¬ G.Adj y z):G.Adj x y:=by
 by_contra d
 have o:(𝒪 G) {x,y,z}:=by
   intro a m b l c
   simp only [ï,î] at m l
   rcases m with rfl | rfl | rfl <;> rcases l with rfl | rfl | rfl
   · exact (c rfl).elim
   · exact d
   · exact j
   · exact fun h => d h.symm
   · exact (c rfl).elim
   · exact i
   · exact fun h => j h.symm
   · exact fun h => i h.symm
   · exact (c rfl).elim
 have n:=(Ἣ o).trans hα
 simp [g,f,e] at n
lemma Ὓ [Â V]
   {S:ᾋ V} (d:(𝒬 G) S):S.ncard≤ G.cliqueNum:=by
 have c:(𝒬 G) (S.toFinset:ᾋ V):=by simpa using d
 simpa only [â] using c.card_le_cliqueNum
lemma ᾕ [Â V]
   (hα:G.indepNum≤2) {S:ᾋ V} {z:V} (f:z∉S)
   (c:∀ x∈S,¬ G.Adj x z):(𝒬 G) S:=by
 intro x i y g e
 exact ῗ hα (z:=z) e (fun d => f (d ▸ i))
   (fun d => f (d ▸ g)) (c x i) (c y g)
lemma 𝖃 [Â V]
   {t:ℕ} (hα:G.indepNum≤2) (n:G.cliqueNum≤ t)
   (r: 2*t < Fintype.card V):G.Connected:=by
 have j:Nonempty V:=Fintype.card_pos_iff.mp (by omega)
 let:=j
 refine ⟨?_⟩
 intro x y
 by_contra i
 let S:={v | (𝒸 G) x v}
 have m:x∈S:=ņ
 have l:y∉S:=i
 have d:∀ a∈S,∀ b∈Sᶜ,¬ G.Adj a b:=by
   intro a g b f c
   exact f (g.trans c.reachable)
 have p:(𝒬 G) S:=ᾕ hα l (fun a g => d a g y l)
 have q:(𝒬 G) Sᶜ:=ᾕ hα
   (show x∉Sᶜ from fun o => o m) (fun b f c => d x m b f c.symm)
 have s:=(Ὓ p).trans n
 have u:=(Ὓ q).trans n
 have e:=í S
 rw [Ä] at e
 omega
lemma 𝖑 [Â V] {t:ℕ} (hα:G.indepNum≤2) (s:G.cliqueNum≤ t)
   (À: 2*t < Fintype.card V) (v x y:V) (I:x≠v) (E:y≠v) :
   (Ω G {w | w≠v}).Reachable x y:=by
 let D:=Ω G {w | w≠v}
 by_contra F
 let A:ᾋ V:={w | D.Reachable x w}
 let B:ᾋ V:={w | w≠v} \ A
 have l:x∈A:=ņ
 have e:∀ a∈A,a≠v:=by
   rintro a ⟨p⟩
   exact ᾁ p I a p.end_mem_support
 have j:y∈B:=⟨E,F⟩
 have f:∀ a∈A,∀ b∈B,¬ G.Adj a b:=by
   intro a c b d i
   exact d.2 (c.trans (show D.Adj a b from ⟨i,e a c,d.1⟩).reachable)
 have X:(𝒬 G) A:=ᾕ hα j.2
   (fun a c => f a c y j)
 have S:(𝒬 G) B:=ᾕ hα
   (show x∉B from fun z => z.2 l) (fun b d i => f x l b d i.symm)
 have Ã:=(Ὓ X).trans s
 have Á:=(Ὓ S).trans s
 have o:v∉A∪B:=by
   rintro (c | d)
   · exact e v c rfl
   · exact d.1 rfl
 have n:insert v (A∪B)=Set.univ:=by
   ext w
   simp only [ï,Set.mem_union,Set.mem_univ,iff_true]
   by_cases m:w=v
   · exact Ŭ m
   · by_cases R:w∈A
     · exact ũ (Ŭ R)
     · exact ũ (ũ ⟨m,R⟩)
 have r:Disjoint A B:=Ġ.mpr (fun a c d => d.2 c)
 have Y:A.ncard+B.ncard+1=Fintype.card V:=by
   have z:=ὥ Set.ncard n
   simpa only [Æ o,û r,
     ę,Ä] using z
 have N:A.ncard=t:=by omega
 have M:B.ncard=t:=by omega
 have q:(∀ a∈A,G.Adj v a)∨(∀ b∈B,G.Adj v b):=by
   by_cases c:∀ a∈A,G.Adj v a
   · exact Ŭ c
   · push Not at c
     obtain ⟨a,c,J⟩:=c
     refine ũ (fun b d => ?_)
     exact ῗ hα (Ũ d.1) (Ũ (e a c))
       (fun Z => d.2 (Z ▸ c)) J (fun h => f a c b d h.symm)
 rcases q with c | d
 · have g:(𝒬 G) (insert v A):=X.insert (fun a L _ => c a L)
   have C:=(Ὓ g).trans s
   rw [Æ (fun u => e v u rfl),N] at C
   omega
 · have g:(𝒬 G) (insert v B):=S.insert (fun b K _ => d b K)
   have C:=(Ὓ g).trans s
   rw [Æ (fun u => u.1 rfl),M] at C
   omega
lemma 𝖌 [Â V] [DecidableRel G.Adj] (m:G.Connected)
   (B: 3≤ Fintype.card V)
   (h:∀ v x y,x≠v → y≠v → (Ω G {w | w≠v}).Reachable x y)
   (x:V): 2≤ G.degree x:=by
 obtain ⟨y,_,r⟩:=ᾓ (E:=Set.univ) (w₀:=x)
   (by simpa only [ę,Ä] using (by omega: 2≤ Fintype.card V))
 obtain ⟨p⟩:=m.preconnected x y
 have f: 0 < p.length:=SimpleGraph.Walk.not_nil_iff_lt_length.mp
   (fun d => r d.eq.symm)
 let w:=p.getVert 1
 have c:G.Adj x w:=by
   simpa only [Ė,zero_add]
     using (p.adj_getVert_succ (i:= 0) f)
 have s:∃ z:V,z≠x∧z≠w:=by
   by_contra d
   push Not at d
   have g:(Set.univ:ᾋ V)⊆{x,w}:=by
     intro z _
     by_cases A:z=x
     · exact Ŭ A
     · exact ũ (d z A)
   have j:=Ê g
   rw [ę,Ä,š c.ne] at j
   omega
 obtain ⟨z,n,o⟩:=s
 obtain ⟨q⟩:=h w x z c.ne o
 have l: 0 < q.length:=SimpleGraph.Walk.not_nil_iff_lt_length.mp
   (fun d => n d.eq.symm)
 let u:=q.getVert 1
 have e:(Ω G {a | a≠w}).Adj x u:=by
   simpa only [Ė,zero_add]
     using q.adj_getVert_succ (i:= 0) l
 have j: 1 < ((𝒰 G) x).ncard:=(Ĭ).mpr
   ⟨w,c,u,e.1,Ũ e.2.2⟩
 rw [Ἥ] at j
 omega
lemma 𝔸 [Â V]
   (A:G.Connected) (Ï: 3≤ Fintype.card V) (hα:G.indepNum≤2)
   (r:∀ v x y,x≠v → y≠v → (Ω G {w | w≠v}).Reachable x y) :
   ∃ x,∃ c:G.Walk x x,c.IsCycle∧c.length=Fintype.card V:=by
 let:Nonempty V:=A.nonempty
 have X:=𝖌 A Ï r
 obtain ⟨x,y,p,o,g⟩:=SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
 obtain ⟨a,b,P,å,Ý⟩:=𝓜 (by omega: 2≤2) A X
 have É: 2≤ p.length:=by
   have f:=g a b P å
   omega
 have Þ: 1 < p.support.length:=by rw [Å]; omega
 have Y:∀ z,G.Adj y z → z∈p.support :=
   Ὠ p o (fun z q n => g x z q n)
 have Õ:∀ z,G.Adj x z → z∈p.support:=by
   intro z Ò
   have f:=Ὠ p.reverse o.reverse
     (fun z q n => by simpa using g y z q n) z Ò
   simpa using f
 have Á:∀ z,z∈p.support:=by
   intro z
   by_contra M
   have Ó:x≠y:=by
     intro f
     have N:=(o.nil_iff_eq).mpr f
     have f:=N.length_eq_zero
     omega
   have S:=ῗ hα (z:=z) Ó
     (fun f => M (by rw [← f]; exact p.start_mem_support))
     (fun f => M (by rw [← f]; exact p.end_mem_support))
     (fun f => M (Õ z f)) (fun f => M (Y z f))
   let c:=ä S.symm p
   have Í:c.IsCycle:=𝒵 p o É S.symm
   have Ð:z∉c.support:=by
     simp only [c,č,List.mem_cons]
     exact fun f => f.elim (fun f => M (by rw [f]; exact p.end_mem_support)) M
   obtain ⟨u,v,q,n,I⟩:=𝓪 A c Í ⟨z,Ð⟩
   have f:=g u v q n
   simp only [c,Ö] at I
   omega
 have Ä:p.length+1=Fintype.card V:=by
   have f:p.support.toFinset=Finset.univ:=by ext z; simp [Á]
   have Í:=ὥ Finset.card f
   simpa only [Ë o.support_nodup,
     Å,Finset.card_univ] using Í
 let E:=Ų G x p.support
 have B:x∉E:=𝒶 Þ
 have Z:y∈E:=⟨p,o,.refl _⟩
 have Ü: 2≤ E.ncard :=
   (X y).trans (𝓆 p o (.refl _) Y)
 have Ã:∃ e∈E,G.Adj x e:=by
   by_contra N
   push Not at N
   have J:(𝒬 G) E:=ᾕ hα B
     (fun e Ì Ú => N e Ì Ú.symm)
   obtain ⟨j,s,m,l⟩:=𝓥 p o (.refl _) J Þ
   have à: 2≤ j:=by
     by_contra f
     have á:j=1:=by omega
     have R:=p.adj_getVert_succ (i:= 0) (by omega)
     simp only [Ė,zero_add] at R
     exact N (p.getVert 1) ((l 1 (by omega)).mpr (by omega)) R
   let u:=p.getVert (j - 1)
   let w₀:=p.getVert j
   have Ù:u∉E:=by
     exact fun ã => by have f:=(l (j - 1) (by omega)).mp ã; omega
   have Ô:x≠w₀:=by
     intro f
     exact B (f ▸ (l j m).mpr le_rfl)
   have Ø:u≠x:=by
     intro f
     have æ :=(o.getVert_eq_start_iff (show j - 1≤ p.length by omega)).mp f
     omega
   obtain ⟨w₁,hw₁,hw₁ne⟩:=ᾓ (w₀:=w₀) Ü
   obtain ⟨q⟩:=r w₀ x w₁ Ô hw₁ne
   obtain ⟨d,ç,K,Ê⟩:=q.exists_boundary_dart Eᶜ B
     (show w₁∉Eᶜ from fun f => f hw₁)
   have D:d.snd∈E:=not_not.mp Ê
   have F:d.snd≠w₀:=d.adj.2.2
   have Æ:=𝓉 p o (fun v q n => g x v q n)
     J s m l D F d.fst d.adj.1.symm
   have Û:d.fst=u:=Æ.resolve_left K
   have È:G.Adj u d.snd:=Û ▸ d.adj.1
   have Î:=𝓳 p o (fun v q n => g x v q n)
     J s m l D F È
   have Ñ:y≠u:=fun f => Ù (f ▸ Z)
   obtain ⟨q'⟩:=r u x y Ø.symm Ñ
   obtain ⟨d',_,C,L⟩:=q'.exists_boundary_dart Eᶜ B
     (show y∉Eᶜ from fun f => f Z)
   have Ç:=Î d'.snd (not_not.mp L) d'.fst d'.adj.1.symm
   exact d'.adj.2.1 (Ç.resolve_left C)
 obtain ⟨e,Ì,À⟩:=Ã
 obtain ⟨q,n,â⟩:=Ì
 have I:q.length=p.length:=by
   have f:=â.length_eq
   simp only [Å] at f
   omega
 refine ⟨e,.cons À.symm q,𝒵 q n (by omega) À.symm,?_⟩
 simpa only [Ö,I] using Ä
lemma 𝓚 {n:ℕ} [NeZero n] (c: 2≤ n) {a b:Fin n} :
   (À n).Adj a b↔a=b+1∨b=a+1:=by
 obtain ⟨n,rfl⟩:∃ m,n=m+2:=⟨n - 2,by omega⟩
 rw [SimpleGraph.cycleGraph_adj,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
 simp only [add_comm]
lemma 𝓬
   {n:ℕ} [NeZero n] (e: 2≤ n) (f:Fin n → V) (g:ĉ f)
   (c:∀ i,G.Adj (f i) (f (i+1))):À n⊑G:=by
 refine ⟨⟨⟨f,?_⟩,g⟩⟩
 intro a b d
 rcases (𝓚 e).mp d with rfl | rfl
 · exact (c b).symm
 · exact c a
lemma 𝒴 {n:ℕ} [NeZero n] (c: 2≤ n) (i:Fin n) :
   (i+1).val=if i.val+1=n then 0 else i.val+1:=by
 simp only [Fin.val_add,Fin.val_one',ê (by omega: 1 < n)]
 split_ifs with h
 · simp [h]
 · rw [ê (by omega)]
def ἔ {n:ℕ} (c: 3≤ n) (i:Fin (n - 1)):Fin n :=
 ⟨if i.val=0 then 0 else i.val+1,by split_ifs <;> omega⟩
lemma 𝔥 {n:ℕ} (e: 3≤ n) :
   ĉ (ἔ e):=by
 intro i j c
 have d:=ὥ Fin.val c
 simp only [ἔ] at d
 apply Fin.ext
 split_ifs at d <;> omega
lemma 𝔉 {n:ℕ} [NeZero n] [NeZero (n - 1)] (d: 3≤ n)
   (i:Fin (n - 1)) :
   (ἔ d i=0∧ἔ d (i+1)=2) ∨
     ἔ d (i+1)=ἔ d i+1:=by
 have c:=𝒴 (by omega: 2≤ n - 1) i
 by_cases hi:i.val=0
 · left
   constructor <;> apply Fin.ext
   · simp [ἔ,hi]
   · have e:(i+1).val=1:=by rw [c]; split_ifs <;> omega
     simp [ἔ,e,ê (by omega: 2 < n)]
 · right
   apply Fin.ext
   rw [𝒴 (by omega) (ἔ d i)]
   simp only [ἔ]
   rw [c]
   split_ifs <;> omega
def Ἢ {n:ℕ} (c: 7≤ n) (i:Fin (n - 1)):Fin n :=
 ⟨if i.val < n - 6 then i.val+1 else
   if i.val < n - 4 then i.val+4 else i.val - 1,
   by split_ifs <;> omega⟩
lemma 𝔬 {n:ℕ} (e: 7≤ n) :
   ĉ (Ἢ e):=by
 intro i j c
 have d:=ὥ Fin.val c
 simp only [Ἢ] at d
 apply Fin.ext
 split_ifs at d <;> omega
lemma 𝔖 {n:ℕ} [NeZero n] [NeZero (n - 1)] (c: 7≤ n)
   (i:Fin (n - 1)) :
   Ἢ c (i+1)=Ἢ c i+1 ∨
     Ἢ c (i+1)=Ἢ c i+4 ∨
     Ἢ c i=Ἢ c (i+1)+4:=by
 have d:=𝒴 (by omega: 2≤ n - 1) i
 have h: 1 % n=1:=ê (by omega)
 have g: 4 % n=4:=ê (by omega)
 have f :(1:Fin n).val=1:=by rw [Fin.val_one',h]
 have e :(4:Fin n).val=4:=g
 simp only [Fin.ext_iff,Fin.val_add,f,e,Ἢ,d]
 split_ifs <;> simp_all only [ite_false,ő]
 all_goals first
   | (left; rw [ê (by omega)] <;> omega)
   | (right; left; rw [ê (by omega)])
   | (right; right; rw [ê (by omega)]; omega)
   | (right; left; rw [Nat.mod_eq_sub_mod (by omega),ê (by omega)]; omega)
lemma 𝒳 {n:ℕ} [NeZero n] (i:Fin n) (d:ℕ)
   (h: 0 < d) (c:d < n):i≠i+Fin.ofNat n d:=by
 intro g
 have f:(0:Fin n)=Fin.ofNat n d:=add_left_cancel (show i+0=i+Fin.ofNat n d by
   simpa only [add_zero] using g)
 have e:=ὥ Fin.val f
 simp only [Fin.val_zero,Fin.val_ofNat,ê c] at e
 omega
lemma 𝓺 [Â V]
   (hα:G.indepNum≤2) {n:ℕ} (q: 7≤ n)
   (w:À n⊑G):À (n - 1)⊑G:=by
 let:NeZero n:=⟨by omega⟩
 let:NeZero (n - 1):=⟨by omega⟩
 obtain ⟨f⟩:=w
 have p:(2:Fin n)+2=4:=by
   apply Fin.ext
   change (2 % n+2 % n) % n=4 % n
   simp only [ê (by omega: 2 < n)]
 have l:∀ i:Fin n,G.Adj (f i) (f (i+1)):=by
   intro i
   exact f.toHom.map_adj ((𝓚 (by omega)).mpr (ũ rfl))
 by_cases c:∃ i:Fin n,G.Adj (f i) (f (i+2))
 · obtain ⟨i,hi⟩:=c
   let g:Fin (n - 1) → V:=fun j => f (i+ἔ (by omega: 3≤ n) j)
   apply 𝓬 (by omega) g
   · intro a b r
     exact 𝔥 (by omega) (add_left_cancel (f.injective r))
   · intro j
     rcases 𝔉 (by omega: 3≤ n) j with ⟨d,hj'⟩ | d
     · simpa only [g,d,hj',add_zero] using hi
     · simpa only [g,d,← add_assoc] using l (i+ἔ (by omega) j)
 · push Not at c
   have e:∀ i:Fin n,G.Adj (f i) (f (i+4)):=by
     intro i
     have v:i≠i+2:=𝒳 i 2 (by omega) (by omega)
     have u:i≠i+4:=𝒳 i 4 (by omega) (by omega)
     have s:i+2≠i+4:=by
       have m:=𝒳 (i+2) 2 (by omega) (by omega)
       change i+2≠i+2+2 at m
       simpa only [add_assoc,p] using m
     apply ῗ hα (z:=f (i+2))
     · exact fun o => u (f.injective o)
     · exact fun o => v (f.injective o)
     · exact fun o => s (f.injective o).symm
     · exact c i
     · intro o
       apply c (i+2)
       simpa only [add_assoc,p] using o.symm
   apply 𝓬 (by omega) (fun j => f (Ἢ q j))
   · exact f.injective.comp (𝔬 q)
   · intro j
     rcases 𝔖 q j with d | d | d
     · rw [d]; exact l _
     · rw [d]; exact e _
     · rw [d]; exact (e _).symm
lemma 𝖅 [Â V]
   (hα:G.indepNum≤2) {k:ℕ} (f: 6≤ k) :
   ∀ n,k≤ n → À n⊑G → À k⊑G:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro e c
   by_cases d:k=n
   · rw [d]; exact c
   · exact ih (n - 1) (by omega) (by omega) (𝓺 hα (by omega) c)
lemma ὶ [Â V]
   {k t:ℕ} (r: 5≤ k) (_ht: 1≤ t)
   (d:¬ À (k+1)⊑G) (o:G.cliqueNum≤ t)
   (Y:ᾋ V) (u:max k (2*t) < Y.ncard): 3≤ É G Y:=by
 by_contra q
 have hα:((ὠ G) Y).indepNum≤2:=by change É G Y≤2; omega
 have e:((ὠ G) Y).cliqueNum≤ t:=by
   by_contra s
   have l:=(ᾃ ((ὠ G) Y) (t+1)).mpr (by omega)
   have p :=(ᾃ G (t+1)).mp
     (l.trans (Ā Y).isContained)
   omega
 have n:max k (2*t) < Fintype.card Y:=by
   rwa [← Ä,Đ]
 have m:=𝖃 hα e (by omega)
 have j:=𝖑 hα e (by omega)
 obtain ⟨x,c,l,i⟩:=𝔸 m (by omega) hα j
 have g:À (Fintype.card Y)⊑(ὠ G) Y :=
   (ÿ (by omega)).mpr ⟨x,c,l,i⟩
 have f:=𝖅 hα (by omega: 6≤ k+1)
   (Fintype.card Y) (by omega) g
 exact d (f.trans (Ā Y).isContained)
abbrev ΐ {V:Type*} (G:Á V) (X:ᾋ V):Á V where
 Adj u v:=G.Adj u v∧(u∉X∨v∉X)
 symm:=⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
 loopless:=⟨fun _ h => h.1.ne rfl⟩
lemma 𝔈 (G:Á V) (X:ᾋ V) :
   ΐ G X≤ G:=fun _ _ h => h.1
def Υ {V:Type*} (G:Á V) (X:ᾋ V) (x y:V) (d:ℕ):Prop :=
 x∈X∧y∈X∧x≠y ∧ ∃ p:G.Walk x y,
   p.IsPath∧p.length=d+1 ∧ ∀ v∈p.support,v∈X → v=x∨v=y
def Ļ {V:Type*} (G:Á V) (X:ᾋ V) (x:V):ℕ → ᾋ V
 | 0 => (𝒰 G) x \ X
 | r+1 => Ŵ G (Ļ G X x r) \ X
lemma Ἶ (G:Á V) (X:ᾋ V)
   (x:V) (r:ℕ):Ļ G X x r⊆Xᶜ:=by
 cases r <;> exact fun _ h => h.2
lemma ῥ (G:Á V) (X:ᾋ V)
   (x:V) (r:ℕ):Ļ G X x r⊆Ļ G X x (r+1) :=
 fun _ h => ⟨Ŭ h,Ἶ G X x r h⟩
lemma 𝖈 (G:Á V) (X:ᾋ V)
   (x:V) (r:ℕ) :
   Ŵ G (Ļ G X x r)⊆Ļ G X x (r+1)∪X:=by
 intro v d
 by_cases c:v∈X
 · exact ũ c
 · exact Ŭ ⟨d,c⟩
lemma ᾐ {X:ᾋ V} {x z:V}
   {r:ℕ} (c:z∈Ļ G X x r) :
   ∃ p:(ΐ G X).Walk x z,p.length≤ r+1 ∧
     ∀ v∈p.support,v=x∨v∉X:=by
 induction r generalizing z with
 | zero =>
   change G.Adj x z∧z∉X at c
   let p:(ΐ G X).Walk x z:= .cons ⟨c.1,ũ c.2⟩ .nil
   refine ⟨p,by change 1≤1; omega,?_⟩
   dsimp [p]
   intro v d
   simp only [List.mem_cons,ĝ,or_false] at d
   rcases d with rfl | rfl
   · exact Ŭ rfl
   · exact ũ c.2
 | succ r ih =>
   change (z∈Ļ G X x r ∨ ∃ u∈Ļ G X x r,G.Adj u z)∧z∉X at c
   rcases c.1 with hold | ⟨u,g,f⟩
   · obtain ⟨p,h,e⟩:=ih hold
     exact ⟨p,by omega,e⟩
   · obtain ⟨p,h,e⟩:=ih g
     refine ⟨p.concat ⟨f,ũ c.2⟩,?_,?_⟩
     · rw [ü]
       omega
     · intro v d
       simp only [ē,List.mem_append,Ĉ] at d
       rcases d with d | rfl
       · exact e v d
       · exact ũ c.2
lemma 𝓋 {X:ᾋ V}
   {x y:V} (i:x∈X) (h:y∈X) (e:x≠y)
   (p:(ΐ G X).Walk x y)
   (o:∀ v∈p.support,v∈X → v=x∨v=y) :
   ∃ d,1≤ d∧d+1≤ p.length∧Υ G X x y d:=by
 let q:=p.bypass
 have r:q.IsPath:=p.bypass_isPath
 have m: 0 < q.length:=SimpleGraph.Walk.not_nil_iff_lt_length.mp
   (fun c => e c.eq)
 have l: 2≤ q.length:=by
   by_contra c
   have j:=q.adj_of_length_eq_one (by omega)
   exact j.2.elim (fun c => c i) (fun c => c h)
 refine ⟨q.length - 1,by omega,?_,i,h,e,
   q.mapLe (𝔈 G X),r.mapLe _,?_,?_⟩
 · have j:=p.length_bypass_le_length; dsimp [q] at *; omega
 · simp only [SimpleGraph.Walk.length_mapLe]; omega
 · intro v n g
   have f:v∈q.support:=by simpa only [SimpleGraph.Walk.support_mapLe_eq_support] using n
   exact o v (p.support_bypass_subset_support f) g
lemma 𝓭 {X:ᾋ V}
   {x y z:V} {r s:ℕ} (u:x∈X) (o:y∈X) (l:x≠y)
   (j:z∈Ļ G X x r) (i:z∈Ļ G X y s) :
   ∃ d,1≤ d∧d≤ r+s+1∧Υ G X x y d:=by
 obtain ⟨p,B,n⟩:=ᾐ j
 obtain ⟨q,A,m⟩:=ᾐ i
 obtain ⟨d,w,g,f⟩:=𝓋 u o l (p.append q.reverse) (by
   intro v c e
   rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp c with c | c
   · exact Ŭ ((n v c).resolve_right (fun h => h e))
   · exact ũ ((m v (by simpa using c)).resolve_right (fun h => h e)))
 refine ⟨d,w,?_,f⟩
 simp only [ý,ë] at g
 omega
lemma 𝔷 {X:ᾋ V}
   {x y z w:V} {r s:ℕ} (A:x∈X) (u:y∈X) (j:x≠y)
   (n:z∈Ļ G X x r) (o:w∈Ļ G X y s) (i:G.Adj z w) :
   ∃ d,1≤ d∧d≤ r+s+2∧Υ G X x y d:=by
 obtain ⟨p,D,m⟩:=ᾐ n
 obtain ⟨q,C,l⟩:=ᾐ o
 let P:=(p.concat ⟨i,Ŭ (Ἶ G X x r n)⟩).append q.reverse
 obtain ⟨d,B,c,g⟩:=𝓋 A u j P (by
   intro v e f
   rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp e with e | e
   · simp only [ē,List.mem_append,Ĉ] at e
     rcases e with e | rfl
     · exact Ŭ ((m v e).resolve_right (fun h => h f))
     · exact (Ἶ G X y s o f).elim
   · exact ũ ((l v (by simpa using e)).resolve_right (fun h => h f)))
 refine ⟨d,B,?_,g⟩
 dsimp [P] at c
 simp only [ý,ë] at c
 rw [ü] at c
 omega
lemma ᾔ {X:ᾋ V}
   {x y:V} {r s:ℕ} (m:x∈X) (l:y∈X) (c:x≠y)
   (e:∀ d,1≤ d → d≤ r+s+2 → ¬ Υ G X x y d) :
   Disjoint (Ļ G X x r) (Ļ G X y s) ∧
     ∀ z∈Ļ G X x r,∀ w∈Ļ G X y s,¬ G.Adj z w:=by
 constructor
 · apply Ġ.mpr
   intro z i h
   obtain ⟨d,g,hd',f⟩:=𝓭 m l c i h
   exact e d g (by omega) f
 · intro z n w o j
   obtain ⟨d,g,hd',f⟩:=𝔷 m l c n o j
   exact e d g hd' f
lemma 𝔪 {X:ᾋ V}
   {x y z:V} {r:ℕ} (n:x∈X) (m:y∈X) (h:x≠y)
   (l:z∈Ļ G X x r) (g:G.Adj z y) :
   ∃ d,1≤ d∧d≤ r+1∧Υ G X x y d:=by
 obtain ⟨p,s,j⟩:=ᾐ l
 obtain ⟨d,q,e,c⟩:=𝓋 n m h
   (p.concat ⟨g,Ŭ (Ἶ G X x r l)⟩) (by
     intro v f i
     simp only [ē,List.mem_append,Ĉ] at f
     rcases f with f | rfl
     · exact Ŭ ((j v f).resolve_right (fun o => o i))
     · exact ũ rfl)
 refine ⟨d,q,?_,c⟩
 rw [ü] at e
 omega
lemma ὣ {X:ᾋ V}
   {x y:V} {r:ℕ} (i:x∈X) (h:y∈X) (e:x≠y)
   (f:∀ d,1≤ d → d≤ r+1 → ¬ Υ G X x y d) :
   ∀ z∈Ļ G X x r,¬ G.Adj z y:=by
 intro z g c
 obtain ⟨d,l,hd',j⟩:=𝔪 i h e g c
 exact f d l hd' j
noncomputable local instance (p:Prop):Í p:=Classical.propDecidable p
noncomputable local instance (p:Prop):Í p:=Classical.propDecidable p
structure ß {V:Type*} (G:Á V) (Q:ᾋ V) where
 ᾠ:ň (ň V)
 ᾢ:∀ c∈ᾠ,c ≠ []
 nodup:ᾠ.flatten.Nodup
 edges:∀ c∈ᾠ,c.IsChain G.Adj
 ᾣ:∀ c∈ᾠ,c.IsChain (fun u v => u∉Q∨v∉Q)
 ᾤ:∀ c∈ᾠ,(∀ x∈c.head?,x∈Q)∧(∀ x∈c.getLast?,x∈Q)
 ᾨ:∀ x∈Q,x∈ᾠ.flatten
lemma 𝔤
   (o:(𝒬 G) Q) (C:ň (ň V)) (g: []∉C)
   (h:C.flatten.Nodup) (e:∀ c∈C,c.IsChain G.Adj)
   (d:∀ c∈C,(∀ x∈c.head?,x∈Q)∧(∀ x∈c.getLast?,x∈Q)) :
   C.flatten.IsChain G.Adj:=by
 apply (List.isChain_flatten g).mpr
 refine ⟨e,?_⟩
 apply List.Pairwise.isChain
 apply (List.nodup_flatten.mp h).2.imp_of_mem
 intro a b n m i x l y j
 apply o ((d a n).2 x l) ((d b m).1 y j)
 intro f
 exact List.disjoint_left.mp i (List.mem_of_mem_getLast? l)
   (f ▸ List.mem_of_mem_head? j)
lemma 𝔱 (C:ň (ň V))
   (d:∀ c∈C,c ≠ [])
   (e:∀ c∈C,(∀ x∈c.head?,x∈Q)∧(∀ x∈c.getLast?,x∈Q))
   (g:C.flatten ≠ []) :
   C.flatten.head g∈Q∧C.flatten.getLast g∈Q:=by
 have f:C ≠ []:=by intro h; simp [h] at g
 constructor
 · rw [List.head_flatten_eq_head_head g (d _ (ŧ f))]
   apply (e _ (ŧ f)).1
   exact å (d _ (ŧ f))
 · rw [List.getLast_flatten_eq_getLast_getLast g (d _ (ĭ f))]
   apply (e _ (ĭ f)).2
   exact ç (d _ (ĭ f))
lemma 𝓛
   (u:(𝒬 G) Q) (C:ň (ň V))
   (j:∀ c∈C,c ≠ []) (i:C.flatten.Nodup)
   (m:∀ c∈C,c.IsChain G.Adj)
   (f:∀ c∈C,(∀ x∈c.head?,x∈Q)∧(∀ x∈c.getLast?,x∈Q))
   (g: 3≤ C.flatten.length) :
   À C.flatten.length⊑G:=by
 have d:C.flatten ≠ []:=by intro h; simp [h] at g
 have l:=𝔤 u C (fun s => j [] s rfl) i m f
 let p:=Ğ C.flatten d l
 have r:p.IsPath:=p.isPath_def.mpr (by simpa [p] using i)
 have n:p.length=C.flatten.length - 1:=SimpleGraph.Walk.length_ofSupport _ _
 obtain ⟨y,w⟩:=𝔱 C j f d
 have o:C.flatten.head d≠C.flatten.getLast d:=by
   intro q
   obtain ⟨v,z⟩:=(List.Nodup.head_eq_getLast_iff d i).mp q
   simp [z] at g
 have e:=u w y (Ũ o)
 have B:(ä e p).IsCycle:=by
   apply (p.cons_isCycle_iff e).mpr
   refine ⟨r,?_⟩
   intro A
   have s:=r.length_eq_one_of_mem_edges (by simpa only [Sym2.eq_swap] using A)
   omega
 apply (ÿ (by omega)).mpr
 refine ⟨_,ä e p,B,?_⟩
 rw [Ö,n]
 omega
lemma 𝒹 (l:ň V) :
   (l.map (fun v => [v])).flatten=l:=by
 induction l with
 | nil => rfl
 | cons x l ih => simp only [ã,Ç,ih,Ø]
noncomputable def ß.empty {V:Type*} [Â V]
   (G:Á V) (Q:ᾋ V):ß G Q:=by
 refine ⟨Q.toFinset.toList.map (fun v => [v]),?_,?_,?_,?_,?_,?_⟩
 · intro c d
   obtain ⟨v,f,rfl⟩:=Ň.mp d
   simp
 · rw [𝒹]
   exact Q.toFinset.nodup_toList
 · intro c d
   obtain ⟨v,f,rfl⟩:=Ň.mp d
   exact .singleton _
 · intro c d
   obtain ⟨v,f,rfl⟩:=Ň.mp d
   exact .singleton _
 · intro c d
   obtain ⟨v,f,rfl⟩:=Ň.mp d
   have e:v∈Q:=by simpa using f
   simpa using ñ e e
 · intro x g
   simpa using g
noncomputable def ß.ś {V:Type*} [Â V]
   {G:Á V} {Q:ᾋ V} (P:ß G Q):ℕ :=
 P.ᾠ.flatten.length - Q.ncard
noncomputable def ß.Γ {V:Type*} [Â V]
   {G:Á V} {Q:ᾋ V} (P:ß G Q):ℕ :=
 Q.ncard - P.ᾠ.length
noncomputable def ß.ž {V:Type*}
   {G:Á V} {Q:ᾋ V} (P:ß G Q):ň (ň V):=by
 exact P.ᾠ.filter (fun c => c.length=1)
noncomputable def ß.ἑ {V:Type*}
   {G:Á V} {Q:ᾋ V} (P:ß G Q):ň (ň V):=by
 exact P.ᾠ.filter (fun c => c.length≠1)
noncomputable def ß.ξ {V:Type*} [Â V]
   {G:Á V} {Q:ᾋ V} (P:ß G Q):ℕ :=
 Q.ncard - P.ž.length
lemma ß.ὔ [Â V] (P:ß G Q) :
   P.ᾠ.flatten.length=Q.ncard+P.ś:=by
 have h:Q.ncard≤ P.ᾠ.flatten.length:=by
   have c:Q⊆(P.ᾠ.flatten.toFinset:ᾋ V):=by
     intro x d
     exact ĩ.mpr (P.ᾨ x d)
   have e:=Ê c
   simpa only [Ð,Ë P.nodup] using e
 dsimp [ß.ś]
 omega
lemma ß.ῄ [Â V] (P:ß G Q) :
   P.ᾠ.flatten.countP (fun x => decide (x∈Q))=Q.ncard:=by
 let l:=P.ᾠ.flatten.filter (fun x => decide (x∈Q))
 have c:l.Nodup:=P.nodup.filter _
 have e:(l.toFinset:ᾋ V)=Q:=by
   ext x
   simp only [Finset.mem_coe,ĩ,l,ķ,Ï]
   exact ⟨And.right,fun d => ⟨P.ᾨ x d,d⟩⟩
 have f:=ὥ Set.ncard e
 simpa only [Ð,Ë c,
   l,← è] using f
lemma ß.έ [Â V] (P:ß G Q) :
   P.ᾠ.length≤ Q.ncard:=by
 have f:∀ c∈P.ᾠ,1≤ c.countP (fun x => decide (x∈Q)):=by
   intro c e
   apply Nat.succ_le_iff.mpr
   apply List.countP_pos_iff.mpr
   let x:=c.head (P.ᾢ c e)
   refine ⟨x,ŧ _,?_⟩
   apply decide_eq_true
   exact (P.ᾤ c e).1 x (å _)
 have d:=List.sum_le_sum f
 rw [← List.countP_flatten,P.ῄ] at d
 simpa using d
lemma ß.ῇ [Â V] (P:ß G Q) :
   P.ž.length≤ Q.ncard :=
 (List.length_filter_le _ _).trans P.έ
lemma ß.partition (P:ß G Q) :
   (P.ἑ ++ P.ž).Perm P.ᾠ:=by
 simpa [ß.ἑ,ß.ž] using
   List.filter_append_perm (fun c:ň V => decide (c.length≠1)) P.ᾠ
lemma 𝓣 (C:ň (ň V))
   (h:∀ c∈C,c.length=1):C.flatten.length=C.length:=by
 induction C with
 | nil => rfl
 | cons c C ih =>
   rw [Ç,Ñ,h c (by simp),
     ih (fun c d => h c (by simp [d])),Ô]
   omega
lemma ß.𝓔 (P:ß G Q) :
   P.ž.flatten.length=P.ž.length:=by
 apply 𝓣
 intro c d
 exact (ķ.mp d).2 |> ὦ
lemma ß.ῶ [Â V] (P:ß G Q)
   {k:ℕ} (r: 3≤ k) (n:(𝒬 G) Q)
   (f:¬ À (k+1)⊑G)
   (q:Q.ncard≤ k) (o:k+1 - Q.ncard≤ P.ś)
   (p:P.ś≤ k+1 - P.ξ):ᾟ:=by
 let u:=k+1 - P.ś - P.ξ
 have hi:P.ξ≤ Q.ncard:=Nat.sub_le _ _
 have s:P.ξ+P.ž.length=Q.ncard:=by
   dsimp [ß.ξ]
   have:=P.ῇ
   omega
 have l:u≤ P.ž.length:=by dsimp [u]; omega
 let C:=P.ἑ ++ P.ž.take u
 have g:C.Sublist (P.ἑ ++ P.ž) :=
   List.Sublist.append (.refl _) (List.take_sublist _ _)
 have d:∀ c∈C,c∈P.ᾠ:=fun c e => P.partition.subset (g.subset e)
 have m:C.flatten.Nodup:=g.flatten.nodup
   (P.partition.flatten.nodup_iff.mpr P.nodup)
 have i:=P.partition.flatten.length_eq
 rw [ô,Ñ,P.𝓔,
   P.ὔ] at i
 have h:(P.ž.take u).flatten.length=u:=by
   rw [𝓣 _ (by
     intro c e
     exact ὦ (ķ.mp (List.mem_of_mem_take e)).2),
     List.length_take,Nat.min_eq_left l]
 have j:C.flatten.length=k+1:=by
   dsimp [C]
   rw [ô,Ñ,h]
   dsimp [u] at *
   omega
 apply f
 rw [← j]
 apply 𝓛 n C (fun c e => P.ᾢ c (d c e)) m
   (fun c e => P.edges c (d c e)) (fun c e => P.ᾤ c (d c e))
 omega
@[simp] lemma ß.ἰ [Â V]
   (G:Á V) (Q:ᾋ V):(ß.empty G Q).ś=0:=by
 simp [ß.ś,ß.empty,𝒹,â]
noncomputable local instance (p:Prop):Í p:=Classical.propDecidable p
def ß.ᾭ {V:Type*} [Â V] {G:Á V} {Q:ᾋ V}
   (k:ℕ) (P:ß G Q):Prop :=
 P.ś < k+1 - Q.ncard ∧
 (∀ R:ß G Q,R.ś < k+1 - Q.ncard → R.ś≤ P.ś) ∧
 (∀ R:ß G Q,R.ś=P.ś → P.Γ≤ R.Γ)
lemma ß.ς [Â V]
   (G:Á V) (Q:ᾋ V) {k:ℕ} (m:Q.ncard≤ k) :
   ∃ P:ß G Q,P.ᾭ k:=by
 let T:ℕ → Prop:=fun a => ∃ P:ß G Q,P.ś=a
 let L:=Nat.findGreatest T (k - Q.ncard)
 have f:T 0:=⟨ß.empty G Q,ß.ἰ G Q⟩
 have d:T L:=Nat.findGreatest_spec (ĺ _) f
 let E:ℕ → Prop:=fun e => ∃ P:ß G Q,P.ś=L∧P.Γ=e
 have i:∃ e,E e:=by obtain ⟨P,j⟩:=d; exact ⟨P.Γ,P,j,rfl⟩
 obtain ⟨P,c,l⟩:=ť i
 refine ⟨P,?_,?_,?_⟩
 · have g:=Nat.findGreatest_le (P:=T) (k - Q.ncard)
   dsimp [L] at c
   omega
 · intro R h
   have g:=Nat.le_findGreatest (P:=T) (show R.ś≤ k - Q.ncard by omega)
     ⟨R,rfl⟩
   dsimp [L] at c
   omega
 · intro R h
   have g:=Ŧ i (show E R.Γ from ⟨R,h.trans c,rfl⟩)
   omega
lemma Ţ {R:V → V → Prop}
   (f:∀ ⦃first second⦄,R first second → R second first)
   {x y:V} {u v I:ň V} (d:(x ::u).IsChain R)
   (c:(y ::v).IsChain R) (g:(x ::I ++ [y]).IsChain R) :
   ((x ::u).reverse ++ I ++ (y ::v)).IsChain R:=by
 have e:(u.reverse ++ [x]).IsChain R:=by
   simpa using Ὄ.mpr (d.imp (fun _ _ h => f h))
 have h₁:(u.reverse ++ [x] ++ (I ++ [y])).IsChain R :=
   e.append_overlap g (by simp)
 have h₂:((u.reverse ++ [x] ++ I) ++ [y] ++ v).IsChain R:=by
   apply List.IsChain.append_overlap (l₂:= [y]) (by simpa only [Ã] using h₁)
     (by simpa using c) (by simp)
 simpa only [Ę,Ã,Ø] using h₂
lemma δ {A B C I:ň V}
   (h:(A ++ B ++ C).Nodup) (hi:I.Nodup) (c:I.Disjoint (A ++ B ++ C)) :
   (A.reverse ++ I ++ B ++ C).Nodup:=by
 have d:=c.symm
 simp only [Ħ,List.nodup_reverse,List.mem_append,Ą,
   List.disjoint_left] at *
 aesop
noncomputable def υ {V:Type*} (A:ň V):ň (ň V) :=
 if A = [] then [] else [A]
@[simp] lemma ş (A:ň V) :
   (υ A).flatten=A:=by
 by_cases h:A = [] <;> simp [υ,h]
structure Î {V:Type*} (G:Á V) (Q:ᾋ V) (c:ň V):Prop where
 ᾢ:c ≠ []
 edges:c.IsChain G.Adj
 ᾣ:c.IsChain (fun a b => a∉Q∨b∉Q)
 ᾤ:(∀ a∈c.head?,a∈Q)∧(∀ a∈c.getLast?,a∈Q)
lemma ß.Μ
   (P:ß G Q) {c:ň V} (d:c∈P.ᾠ):Î G Q c :=
 ⟨P.ᾢ c d,P.edges c d,P.ᾣ c d,P.ᾤ c d⟩
abbrev ß.ᾡ {V:Type*} {G:Á V} {Q:ᾋ V}
   (P:ß G Q):ᾋ V:={v | v∈P.ᾠ.flatten}
noncomputable local instance (p:Prop):Í p:=Classical.propDecidable p
inductive Ż {V:Type*} (Q:ᾋ V):ň V → ň ℕ → Prop
 | ᾳ (x:V) (hx:x∈Q):Ż Q [x] []
 | step (x y:V) (I B:ň V) (A:ň ℕ) (hx:x∈Q)
     (hI:I ≠ []) (hout:∀ z∈I,z∉Q)
     (tail:Ż Q (y ::B) A) :
     Ż Q (x ::(I ++ y ::B)) (I.length ::A)
lemma 𝔃 (Q:ᾋ V) (c:ň V)
   (h:∃ x∈c,x∈Q) :
   ∃ I x B,c=I ++ x ::B∧(∀ z∈I,z∉Q)∧x∈Q:=by
 induction c with
 | nil => simp at h
 | cons x c ih =>
   by_cases i:x∈Q
   · exact ⟨[],x,c,rfl,by simp,i⟩
   · have j:∃ y∈c,y∈Q:=by
       obtain ⟨y,d,e⟩:=h
       rcases ď.mp d with rfl | d
       · exact (i e).elim
       · exact ⟨y,d,e⟩
     obtain ⟨I,y,B,l,f,d⟩:=ih j
     refine ⟨x ::I,y,B,?_,?_,d⟩
     · simp only [l,È]
     · intro z g
       rcases ď.mp g with rfl | g
       · exact i
       · exact f z g
lemma Ż.Ἰ
   (c:ň V) (d:Î G Q c):∃ A,Ż Q c A:=by
 cases c with
 | nil => exact (d.ᾢ rfl).elim
 | cons x l =>
   have i:x∈Q:=d.ᾤ.1 x (by simp)
   by_cases f:l = []
   · subst l
     exact ⟨[],.ᾳ x i⟩
   · have p:∃ y∈l,y∈Q:=by
       refine ⟨l.getLast f,ĭ f,?_⟩
       apply d.ᾤ.2
       simpa only [List.getLast?_cons_of_ne_nil f,ç f] using
         (Option.mem_def.mpr rfl:l.getLast f∈some (l.getLast f))
     obtain ⟨I,y,B,j,g,m⟩:=𝔃 Q l p
     have e:x ::l=(x ::I) ++ y ::B:=by simp [j]
     have q:I ≠ []:=by
       intro hi
       subst I
       have n:=d.ᾣ
       rw [j] at n
       exact n.rel.elim (fun h => h i) (fun h => h m)
     have o:Î G Q (y ::B):={
       ᾢ:=by simp
       edges:=by rw [e] at d; exact d.edges.right_of_append
       ᾣ:=by rw [e] at d; exact d.ᾣ.right_of_append
       ᾤ:=⟨by simpa using m,by
         simpa only [e,Ó _ (by simp:y ::B ≠ [])] using d.ᾤ.2⟩ }
     obtain ⟨A,r⟩:=Ż.Ἰ (y ::B) o
     exact ⟨I.length ::A,by simpa only [j] using Ż.step x y I B A i q g r⟩
termination_by c.length
lemma Ż.head_mem {c:ň V} {A:ň ℕ}
   (h:Ż Q c A):∀ x∈c.head?,x∈Q:=by
 cases h <;> simp_all
lemma Ż.ŵ {c:ň V} {A:ň ℕ}
   (h:Ż Q c A) :
   c.countP (fun v => decide (v∈Q))=A.length+1 ∧
   c.length=A.sum+A.length+1 ∧ ∀ a∈A,1≤ a:=by
 induction h with
 | ᾳ x hx => simp [hx]
 | step x y I B A hx hI hout zc5 ih =>
   have e:I.countP (fun v => decide (v∈Q))=0:=by
     apply List.countP_eq_zero.mpr
     simpa using hout
   have hi: 1≤ I.length:=List.length_pos_iff.mpr hI
   rcases ih with ⟨i,g,f⟩
   constructor
   · simp only [ı,ě,e,hx,decide_true,
       ő,Ô] at i ⊢
     omega
   constructor
   · simp only [Ô,Ñ,ī] at g ⊢
     omega
   · intro a d
     rcases ď.mp d with rfl | d
     · exact hi
     · exact f a d
lemma Ż.𝕜 {c:ň V} {A:ň ℕ}
   (h:Ż Q c A) {a:ℕ} (l:a∈A) :
   ∃ U x I y B f m,c=U ++ x ::(I ++ y ::B)∧I.length=a ∧
     (∀ z∈I,z∉Q)∧Ż Q (U ++ [x]) f ∧
     Ż Q (y ::B) m∧A=f ++ a ::m:=by
 induction h with
 | ᾳ x hx => simp at l
 | step p q J C A s hJ d o ih =>
   rcases ď.mp l with rfl | l
   · exact ⟨[],p,J,q,C,[],A,rfl,rfl,d,.ᾳ p s,o,rfl⟩
   · obtain ⟨U,x,I,y,B,f,m,u,hi,j,i,e,w⟩:=ih l
     have r:U ++ [x] ≠ []:=by simp
     obtain ⟨q',D,n⟩:=List.exists_cons_of_ne_nil r
     have F:q' = q:=by
       have K:=ὥ List.head? u
       have E :=ὥ List.head? n
       cases U <;> simp_all
     subst q'
     have g:Ż Q ((p ::(J ++ U)) ++ [x]) (J.length ::f):=by
       have v:=Ż.step p q J D f s hJ d (n ▸ i)
       simpa only [← n,Ã,È] using v
     refine ⟨p ::(J ++ U),x,I,y,B,J.length ::f,m,?_,hi,j,
       g,e,?_⟩
     · rw [u]
       simp only [Ã,È]
     · simp only [w,È]
def θ {V:Type*} {G:Á V} {Q:ᾋ V}
   (P:ß G Q) (A:ň ℕ):Prop :=
 ∃ blocks:ň (ň ℕ),𝓓 (Ż Q) P.ᾠ blocks∧blocks.flatten.Perm A
lemma ß.𝒩
   (P:ß G Q):∃ A,θ P A:=by
 have e:∀ c∈P.ᾠ,∃ A,Ż Q c A :=
   fun c i => Ż.Ἰ c (P.Μ i)
 have g:∃ D,𝓓 (Ż Q) P.ᾠ D:=by
   generalize P.ᾠ=C at e ⊢
   revert e
   induction C with
   | nil => intro _; exact ⟨[],.nil⟩
   | cons c C ih =>
     intro e
     obtain ⟨A,j⟩:=e c (by simp)
     obtain ⟨D,f⟩:=ih (fun d h => e d (by simp [h]))
     exact ⟨A ::D,.cons j f⟩
 obtain ⟨D,f⟩:=g
 exact ⟨D.flatten,⟨D,f,ĥ _⟩⟩
lemma θ.ŵ [Â V]
   {P:ß G Q} {A:ň ℕ} (h:θ P A) :
   A.sum=P.ś∧A.length=P.Γ ∧ ∀ a∈A,1≤ a:=by
 obtain ⟨D,g,d⟩:=h
 have f:P.ᾠ.flatten.countP (fun x => decide (x∈Q))=D.flatten.length+P.ᾠ.length ∧
     P.ᾠ.flatten.length=D.flatten.sum+D.flatten.length+P.ᾠ.length ∧
     ∀ a∈D.flatten,1≤ a:=by
   clear d
   generalize P.ᾠ=C at g ⊢
   induction g with
   | nil => simp
   | @cons c B C D hc hC ih =>
     obtain ⟨j,l,i⟩:=hc.ŵ
     rcases ih with ⟨hq',hl',hp'⟩
     constructor
     · simp only [Ç,ě,Ñ,Ô]
       omega
     constructor
     · simp only [Ç,Ñ,List.sum_append,Ô]
       omega
     · intro a e
       simp only [Ç,List.mem_append] at e
       exact e.elim (i a) (hp' a)
 rw [P.ῄ,P.ὔ,d.length_eq,d.sum_eq] at f
 dsimp [ß.Γ]
 exact ⟨by omega,by omega,fun a e => f.2.2 a (d.mem_iff.mpr e)⟩
lemma θ.perm
   {P:ß G Q} {A B:ň ℕ} (h:θ P A) (d:A.Perm B) :
   θ P B:=by
 obtain ⟨D,e,c⟩:=h
 exact ⟨D,e,c.trans d⟩
lemma Ż.ᾤ {c:ň V} {A:ň ℕ}
   (h:Ż Q c A) :
   (∀ x∈c.head?,x∈Q) ∧ ∀ y∈c.getLast?,y∈Q:=by
 induction h with
 | ᾳ x hx => simpa using ñ hx hx
 | step x y I B A hx hI hout zc5 ih =>
   constructor
   · simpa using hx
   · simpa only [show x ::(I ++ y ::B)=(x ::I) ++ y ::B from by simp,
       Ó _ (by simp:y ::B ≠ [])] using ih.2
lemma 𝓝 {α β:Type*} {R: α → β → Prop}
   {C:ň α} {D:ň β} (h:𝓓 R C D) {b: β} (i:b∈D) :
   ∃ C₁ c C₂ D₁ D₂,C=C₁ ++ c ::C₂∧D=D₁ ++ b ::D₂ ∧
     𝓓 R C₁ D₁∧R c b∧𝓓 R C₂ D₂:=by
 induction h with
 | nil => simp at i
 | @cons c d C D f l ih =>
   rcases ď.mp i with rfl | i
   · exact ⟨[],c,C,[],D,rfl,rfl,.nil,f,l⟩
   · obtain ⟨C₁,c',C₂,D₁,D₂,n,m,g,j,e⟩:=ih i
     exact ⟨c ::C₁,c',C₂,d ::D₁,D₂,
       by simp [n],by simp [m],.cons f g,j,e⟩
lemma θ.𝕒 [Â V]
   {P:ß G Q} {A:ň ℕ} (h:θ P A) {a:ℕ} (Z:a∈A) :
   ∃ R:ß G Q,∃ B:ň ℕ,θ R B∧(a ::B).Perm A:=by
 obtain ⟨D,À,p⟩:=h
 obtain ⟨C,F,z⟩:=į.mp (p.mem_iff.mpr Z)
 obtain ⟨É,c,Æ,Å,Ä,r,hD',q,w,o⟩:=𝓝 À F
 obtain ⟨U,x,I,y,B,Ë,Ê,X,Ì,E,n,j,Á⟩:=w.𝕜 z
 let J:=U ++ [x]
 let K:=y ::B
 let e:=É ++ J ::K ::Æ
 let i:=Å ++ Ë ::Ê ::Ä
 have m:c=J ++ I ++ K:=by simpa only [J,K,Ã,Ø,È,á] using X
 have L:(I ++ e.flatten).Perm P.ᾠ.flatten:=by
   rw [r]
   dsimp [e]
   simp only [ô,Ç,m]
   apply Multiset.coe_eq_coe.mp
   simp only [← ă]
   ac_rfl
 have u:=List.nodup_append.mp (L.nodup_iff.mpr P.nodup)
 have d:=P.Μ (by rw [r]; simp:c∈P.ᾠ)
 have S:Î G Q J:={
   ᾢ:=by simp [J]
   edges:=by rw [m] at d; exact d.edges.left_of_append.left_of_append
   ᾣ:=by rw [m] at d; exact d.ᾣ.left_of_append.left_of_append
   ᾤ:=n.ᾤ }
 have N:Î G Q K:={
   ᾢ:=by simp [K]
   edges:=by rw [m] at d; exact d.edges.right_of_append
   ᾣ:=by rw [m] at d; exact d.ᾣ.right_of_append
   ᾤ:=j.ᾤ }
 have g:∀ l∈e,Î G Q l:=by
   intro l f
   simp only [e,List.mem_append,List.mem_cons] at f
   rcases f with f | rfl | rfl | f
   · exact P.Μ (by rw [r]; simp [f])
   · exact S
   · exact N
   · exact P.Μ (by rw [r]; simp [f])
 let R:ß G Q:={
   ᾠ:=e
   ᾢ:=fun l f => (g l f).ᾢ
   nodup:=u.2.1
   edges:=fun l f => (g l f).edges
   ᾣ:=fun l f => (g l f).ᾣ
   ᾤ:=fun l f => (g l f).ᾤ
   ᾨ:=by
     intro v M
     have s :=L.mem_iff.mpr (P.ᾨ v M)
     rcases ŏ.mp s with hvi | hvn
     · exact (E v hvi M).elim
     · exact hvn }
 have Y:𝓓 (Ż Q) R.ᾠ i :=
   List.rel_append q (.cons n (.cons j o))
 refine ⟨R,i.flatten,⟨i,Y,ĥ _⟩,?_⟩
 apply List.Perm.trans _ p
 rw [hD',Á]
 dsimp [i]
 simp only [ô,Ç]
 apply Multiset.coe_eq_coe.mp
 simp only [← ă,← Multiset.cons_coe,Multiset.cons_add,Multiset.add_cons]
 ac_rfl
lemma θ.erase [Â V]
   {P:ß G Q} {A:ň ℕ} (h:θ P A) {a:ℕ} (c:a∈A) :
   ∃ R:ß G Q,θ R (A.erase a):=by
 obtain ⟨R,B,f,d⟩:=h.𝕒 c
 have e:(a ::B).Perm (a ::A.erase a):=d.trans (Ü c)
 exact ⟨R,f.perm (List.Perm.cons_inv e)⟩
lemma Υ.ὕ {X:ᾋ V} {x y:V} {d:ℕ}
   (h:Υ G X x y d) :
   ∃ I:ň V,I.length=d∧(x ::I ++ [y]).IsChain G.Adj ∧
     I.Nodup ∧ ∀ a∈I,a∉X:=by
 obtain ⟨n,m,v,p,s,c,r⟩:=h
 cases p with
 | nil => simp at c
 | cons hadj q =>
   let I:=q.support.dropLast
   have f:q.support=I ++ [y]:=by
     simpa only [I,q.getLast_support] using (List.dropLast_concat_getLast q.support_ne_nil).symm
   have o:(x ::I ++ [y]).Nodup:=by
     simpa only [č,f,È] using s.support_nodup
   have e:=(ļ.mp o).2
   have hi:=(List.nodup_append.mp e).1
   have j:x∉I:=fun n => (ļ.mp o).1 (by simp [n])
   have i:y∉I:=fun m => (List.nodup_append.mp e).2.2 y m y (by simp) rfl
   refine ⟨I,?_,?_,hi,?_⟩
   · have u:=q.length_support
     rw [f,Ñ,List.length_singleton] at u
     simp only [Ö] at c
     omega
   · simpa only [č,f,È] using
       (ä hadj q).isChain_adj_support
   · intro a g l
     rcases r a (by simp only [č,f,List.mem_cons,
       List.mem_append]; exact ũ (Ŭ g)) l with rfl | rfl
     · exact j g
     · exact i g
lemma Ż.𝒱 {c I:ň V} {A B:ň ℕ}
   {y:V} {v:ň V} (f:Ż Q c A) (e:Ż Q (y ::v) B)
   (g:I ≠ []) (d:∀ z∈I,z∉Q) :
   Ż Q (c ++ I ++ (y ::v)) (A ++ I.length ::B):=by
 induction f with
 | ᾳ x hx => simpa using Ż.step x y I v B hx g d e
 | step x z J D C hx hJ hJo zc5 ih =>
   simpa only [È,Ã] using
     Ż.step x z J (D ++ I ++ y ::v) (C ++ I.length ::B) hx hJ hJo ih
lemma Ż.reverse {c:ň V} {A:ň ℕ}
   (e:Ż Q c A):Ż Q c.reverse A.reverse:=by
 induction e with
 | ᾳ x hx => simpa using Ż.ᾳ x hx
 | step x y I B A hx hI ho zc5 ih =>
   have d:=ih.𝒱 (Ż.ᾳ x hx)
     (List.reverse_ne_nil_iff.mpr hI) (by simpa using ho)
   simpa only [Ę,List.reverse_append,List.length_reverse,
     Ã,List.append_nil] using d
noncomputable def Λ {V:Type*} (b:ᾞ) (c:ň V):ň V :=
 if b then c.reverse else c
@[simp] lemma Ἅ (b:ᾞ) (c:ň V) :
   (Λ b c).length=c.length:=by cases b <;> simp [Λ]
lemma 𝔀 (b:ᾞ) (c:ň V) :
   (Λ b c).Perm c:=by cases b <;> simp [Λ]
lemma 𝓨 (f:ň V → ᾞ) (C:ň (ň V)) :
   (C.map (fun c => Λ (f c) c)).flatten.Perm C.flatten:=by
 induction C with
 | nil => simp
 | cons c C ih => exact (𝔀 (f c) c).append ih
noncomputable def ß.orient {V:Type*} {G:Á V} {Q:ᾋ V}
   (P:ß G Q) (f:ň V → ᾞ):ß G Q:=by
 let C:=P.ᾠ.map (fun c => Λ (f c) c)
 have j:C.flatten.Perm P.ᾠ.flatten:=𝓨 f P.ᾠ
 refine {
   ᾠ:=C
   ᾢ:= ?_
   nodup:=j.nodup_iff.mpr P.nodup
   edges:= ?_
   ᾣ:= ?_
   ᾤ:= ?_
   ᾨ:=fun v l => j.mem_iff.mpr (P.ᾨ v l) }
 · intro c i
   obtain ⟨d,g,rfl⟩:=Ň.mp i
   have m:=P.ᾢ d g
   cases hf:f d <;> simpa [Λ,hf] using m
 · intro c i
   obtain ⟨d,g,rfl⟩:=Ň.mp i
   have e:=P.edges d g
   cases hf:f d
   · simpa [Λ,hf] using e
   · simpa [Λ,hf] using Ὄ.mpr (e.imp (fun _ _ h => h.symm))
 · intro c i
   obtain ⟨d,g,rfl⟩:=Ň.mp i
   have e:=P.ᾣ d g
   cases hf:f d
   · simpa [Λ,hf] using e
   · simpa [Λ,hf] using Ὄ.mpr (e.imp (fun _ _ h => h.symm))
 · intro c i
   obtain ⟨d,g,rfl⟩:=Ň.mp i
   have e:=P.ᾤ d g
   cases hf:f d
   · simpa [Λ,hf] using e
   · simpa [Λ,hf] using ñ e.2 e.1
@[simp] lemma ß.orient_chains
   (P:ß G Q) (f:ň V → ᾞ) :
   (P.orient f).ᾠ=P.ᾠ.map (fun c => Λ (f c) c):=rfl
lemma ß.𝒥
   (P:ß G Q) (f:ň V → ᾞ) :
   (P.orient f).ᾠ.flatten.Perm P.ᾠ.flatten:=𝓨 f P.ᾠ
@[simp] lemma ß.ῐ [Â V] (P:ß G Q) (f:ň V → ᾞ) :
   (P.orient f).ś=P.ś:=by
 change (P.orient f).ᾠ.flatten.length - Q.ncard=P.ᾠ.flatten.length - Q.ncard
 rw [(P.𝒥 f).length_eq]
@[simp] lemma ß.ώ [Â V] (P:ß G Q) (f:ň V → ᾞ) :
   (P.orient f).Γ=P.Γ:=by simp [ß.Γ]
@[simp] lemma ß.Ἡ (P:ß G Q) (f:ň V → ᾞ) :
   (P.orient f).ž.length=P.ž.length:=by
 simp only [ß.ž,orient_chains,List.filter_map,ġ]
 congr 2
 funext c
 simp only [Function.comp_apply,Ἅ]
@[simp] lemma ß.ᾊ [Â V] (P:ß G Q) (f:ň V → ᾞ) :
   (P.orient f).ξ=P.ξ:=by simp [ß.ξ]
@[simp] lemma ß.Ἓ [Â V] (P:ß G Q) (f:ň V → ᾞ) {k:ℕ} :
   (P.orient f).ᾭ k↔P.ᾭ k:=by simp [ß.ᾭ]
noncomputable local instance (p:Prop):Í p:=Classical.propDecidable p
lemma 𝓩 (G:Á V) {A B:ᾋ V}
   (h:A⊆B):Ŵ G A⊆Ŵ G B:=by
 rintro v (hv | ⟨u,d,c⟩)
 · exact Ŭ (h hv)
 · exact ũ ⟨u,h d,c⟩
lemma ὧ [Â V] {X Z A:ᾋ V} {x:V} {r:ℕ}
   (j:A⊆Ļ G X x r) (i:Z⊆X)
   (f:∀ u∈A,∀ z∈Z,¬ G.Adj u z) :
   (Ŵ G A).ncard+Z.ncard ≤
     X.ncard+(Ļ G X x (r+1)).ncard:=by
 have d:Disjoint (Ŵ G A) Z:=by
   apply Ġ.mpr
   rintro z (e | ⟨u,h,g⟩) c
   · exact Ἶ G X x r (j e) (i c)
   · exact f u h z c g
 have m:Ŵ G A⊆Ļ G X x (r+1)∪(X \ Z):=by
   intro z e
   rcases 𝖈 G X x r (𝓩 G j e) with hb | l
   · exact Ŭ hb
   · exact ũ ⟨l,fun c => Ġ.mp d e c⟩
 have o:=Ê m
 have h:=Ć (Ļ G X x (r+1)) (X \ Z)
 have n:=ð i
 omega
@[simp] lemma ß.ᾉ
   (P:ß G Q) (f:ň V → ᾞ):(P.orient f).ᾡ=P.ᾡ:=by
 ext x
 exact (P.𝒥 f).mem_iff
lemma 𝓢 [Â V] {ι:Type*}
   (G:Á V) (D: ι → ᾋ V) (F:Ì ι)
   (e:∀ i∈F,∀ j∈F,i≠j → Disjoint (D i) (D j))
   (d:∀ i∈F,∀ j∈F,i≠j → 
     ∀ x∈D i,∀ y∈D j,¬ G.Adj x y) :
   ∑ i∈F,É G (D i)≤ G.indepNum:=by
 have s: ∑ i∈F,É G (D i)≤ É G (⋃ i∈F,D i):=by
   induction F using 𝓇 with
   | empty => simp
   | @insert i F hi ih =>
     have r:(⋃ j∈insert i F,D j)=D i ∪ ⋃ j∈F,D j:=by simp
     rw [r,Ł hi]
     have w:Disjoint (D i) (⋃ j∈F,D j):=by
       apply Ġ.mpr
       intro v n o
       obtain ⟨j,c,m⟩:=Set.mem_iUnion₂.mp o
       exact Ġ.mp
         (e i (by simp) j (by simp [c]) (by intro u; subst j; exact hi c)) n m
     calc
       _≤ É G (D i)+É G (⋃ j∈F,D j):=by
         exact Nat.add_le_add_left (ih
           (fun j c l g f => e j (by simp [c]) l (by simp [g]) f)
           (fun j c l g f => d j (by simp [c]) l (by simp [g]) f)) _
       _≤_:=𝒽 Set.subset_union_left Set.subset_union_right w (by
         intro x q y p
         obtain ⟨j,c,h⟩:=Set.mem_iUnion₂.mp p
         exact d i (by simp) j (by simp [c])
           (by intro u; subst j; exact hi c) x q y h)
 exact s.trans (by simpa only [Ἴ] using
   (Ί (G:=G) (þ (⋃ i∈F,D i))))
noncomputable local instance (p:Prop):Í p:=Classical.propDecidable p
lemma Υ.symm {X:ᾋ V} {x y:V} {d:ℕ}
   (h:Υ G X x y d):Υ G X y x d:=by
 obtain ⟨g,f,c,p,l,m,j⟩:=h
 refine ⟨f,g,Ũ c,p.reverse,l.reverse,by simpa using m,?_⟩
 intro v i e
 exact (j v (by simpa using i) e).symm
end
structure Ζ {V:Type*} [Â V] (G:Á V) (k t:ℕ):Prop where
 hk: 5≤ k
 ht: 3≤ t
 htk:t≤ k
 ᾩ:¬ À (k+1)⊑G
 z20:G.cliqueNum≤ t
 hα:G.indepNum≤ k
 hexp:∀ I:ᾋ V,(𝒪 G) I → (𝒮 I) → 
   k*I.ncard+1≤(Ŵ G I).ncard
namespace Ζ
variable {V:Type*} [Â V] {G:Á V} {k t:ℕ} (H:Ζ G k t)
include H
lemma degree (x:V):k+1≤(Ŵ G {x}).ncard:=by
 simpa using H.hexp {x} (by intro a e b d c; simp_all) (õ x)
lemma z187 {X Z:ᾋ V} {x:V} (i:x∈X) (m:Z⊆X)
   (f:x∉Z) (e:∀ z∈Z,¬ G.Adj x z) :
   k+1+Z.ncard≤ X.ncard+(Ļ G X x 0).ncard:=by
 have j:Ŵ G {x}⊆Ļ G X x 0∪(X \ Z):=by
   rintro v (hv | ⟨u,h,d⟩)
   · have l:v=x:=hv
     subst v
     exact ũ ⟨i,f⟩
   · have l:u=x:=h
     subst u
     by_cases c:v∈X
     · exact ũ ⟨c,fun g => e v g d⟩
     · exact Ŭ ⟨d,c⟩
 have p:=Ê j
 have h:=Ć (Ļ G X x 0) (X \ Z)
 have o:=ð m
 have n:=H.degree x
 omega
lemma z186 {X:ᾋ V} {x:V} (g:x∈X)
   (m:t≤(Ļ G X x 0).ncard) :
   2≤ É G (Ļ G X x 0):=by
 by_contra l
 have j:=ῒ (G:=G) (S:=Ļ G X x 0) (by omega)
 have f:(𝒬 G) (insert x (Ļ G X x 0)):=by
   intro u e v d c
   rcases e with rfl | e <;> rcases d with rfl | d
   · exact (c rfl).elim
   · exact d.1
   · exact e.1.symm
   · exact j e d c
 have i:=(Ὓ f).trans H.z20
 rw [Æ (show x∉Ļ G X x 0 from
   fun h => h.2 g)] at i
 omega
lemma z185 {X Z:ᾋ V} {x:V} {r u:ℕ}
   (l: 1≤ u) (f:u≤ É G (Ļ G X x r))
   (h:Z⊆X) (d:∀ v∈Ļ G X x r,∀ z∈Z,¬ G.Adj v z) :
   k*u+1+Z.ncard≤ X.ncard+(Ļ G X x (r+1)).ncard:=by
 obtain ⟨I,c,i,j⟩:=ή G (Ļ G X x r)
 have e:(𝒮 I):=(Ú).mp (by omega)
 have n:=H.hexp I i e
 have o:=ὧ c h (fun v g => d v (c g))
 have m:=ó k (show u≤ I.ncard by omega)
 omega
lemma z1be {X:ᾋ V} {x:V} {r:ℕ}
   (e:t < (Ļ G X x r).ncard) :
   2≤ É G (Ļ G X x r):=by
 by_contra c
 have d:=(Ὓ (ῒ
   (G:=G) (S:=Ļ G X x r) (by omega))).trans H.z20
 omega
lemma z1ab {X:ᾋ V} {x:V} {r:ℕ}
   (c:max k (2*t) < (Ļ G X x r).ncard) :
   3≤ É G (Ļ G X x r) :=
 ὶ H.hk (by have:=H.ht; omega) H.ᾩ H.z20 _ c
lemma z173 {X Z:ᾋ V} {x:V} {r:ℕ}
   (s:x∈X) (B:Z⊆X) (p:x∉Z)
   (I:t≤(Ļ G X x r).ncard)
   (y:X.ncard+t≤ k+1+Z.ncard)
   (o:∀ v∈Ļ G X x r,∀ z∈Z,¬ G.Adj v z) :
   2≤ É G (Ļ G X x (r+1)):=by
 by_contra C
 have w:=ῒ
   (G:=G) (S:=Ļ G X x (r+1)) (by omega)
 have F:=(Ὓ w).trans H.z20
 have c:=ῥ G X x r
 have d:∀ v∈Ļ G X x r,G.Adj x v:=by
   intro v e
   by_contra j
   have q:insert x Z⊆X:=Set.insert_subset s B
   have A:∀ u∈({v}:ᾋ V),∀ z∈insert x Z,¬ G.Adj u z:=by
     intro u f z n g
     have D:u=v:=f
     subst u
     rcases n with rfl | n
     · exact j g.symm
     · exact o v e z n g
   have m:=ὧ (ᾎ.mpr e) q A
   rw [Æ p] at m
   have E:=H.degree v
   change (Ŵ G {v}).ncard+(Z.ncard+1) ≤
     X.ncard+(Ļ G X x (r+1)).ncard at m
   omega
 have l:(𝒬 G) (insert x (Ļ G X x r)):=by
   intro u f v e h
   rcases f with rfl | f <;> rcases e with rfl | e
   · exact (h rfl).elim
   · exact d v e
   · exact (d u f).symm
   · exact w (c f) (c e) h
 have i:=(Ὓ l).trans H.z20
 rw [Æ (show x∉Ļ G X x r from
   fun m => Ἶ G X x r m s)] at i
 omega
end Ζ
def Ĵ (E:ň (ℕ × ℕ)) (a b:ℕ):Prop:=(a,b)∈E∨(b,a)∈E
instance (E:ň (ℕ × ℕ)) (a b:ℕ):Í (Ĵ E a b):=by
 unfold Ĵ
 infer_instance
def τ (n:ℕ) (q:Ì ℕ) (E:ň (ℕ × ℕ)) (C:ň (ň ℕ)):Prop :=
 C.flatten.Nodup∧(∀ i∈C.flatten,i < n) ∧
 (∀ c∈C,c ≠ []∧c.IsChain (Ĵ E) ∧
   c.IsChain (fun a b => a∉q∨b∉q) ∧
   (∀ x∈c.head?,x∈q)∧(∀ x∈c.getLast?,x∈q)) ∧
 ∀ i∈q,i∈C.flatten
structure Ψ {V:Type*} (G:Á V) (Q:ᾋ V)
   (n:ℕ) (q:Ì ℕ) (E:ň (ℕ × ℕ)) where
 f:ℕ → V
 inj:Set.InjOn f (Set.Iio n)
 qb:∀ i∈q,i < n
 qimage:Q=f '' (↑q:ᾋ ℕ)
 eb:∀ a b,(a,b)∈E → a < n∧b < n
 edges:∀ a b,Ĵ E a b → G.Adj (f a) (f b)
namespace Ψ
variable {V:Type*} {G:Á V} {Q:ᾋ V}
 {n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)} (S:Ψ G Q n q E)
def ᾡ:ᾋ V:=S.f '' Set.Iio n
lemma z12 {i:ℕ} (hi:i < n):S.f i∈S.ᾡ:=⟨i,hi,rfl⟩
lemma ze3:S.ᾡ.ncard=n:=by
 rw [ᾡ,Ş S.inj,Set.ncard_Iio_nat]
include S in
lemma Ᾰ:Q.ncard=q.card:=by
 rw [S.qimage,Ş (S.inj.mono S.qb),Ð]
lemma zfa {i:ℕ} (hi:i < n):S.f i∈Q↔i∈q:=by
 constructor
 · intro g
   have d:S.f i∈S.f '' (↑q:ᾋ ℕ):=S.qimage ▸ g
   obtain ⟨j,e,l⟩:=d
   have c:=S.inj (S.qb j e) hi l
   simpa only [c,Finset.mem_coe] using e
 · intro h
   exact Eq.mp (ὥ (fun A:ᾋ V => S.f i∈A) S.qimage.symm)
     (show S.f i∈S.f '' (↑q:ᾋ ℕ) from ⟨i,h,rfl⟩)
noncomputable def system {C:ň (ň ℕ)} (h:τ n q E C):ß G Q:=by
 classical
 refine {
   ᾠ:=C.map (List.map S.f)
   ᾢ:= ?_
   nodup:= ?_
   edges:= ?_
   ᾣ:= ?_
   ᾤ:= ?_
   ᾨ:= ?_ }
 · intro c g
   obtain ⟨a,d,rfl⟩:=Ň.mp g
   simpa using (h.2.2.1 a d).1
 · rw [← List.map_flatten]
   exact h.1.map_on (fun a d b s r => S.inj (h.2.1 a d) (h.2.1 b s) r)
 · intro c g
   obtain ⟨a,d,rfl⟩:=Ň.mp g
   apply (List.isChain_map S.f).mpr
   exact (h.2.2.1 a d).2.1.imp (fun {u v} j => S.edges u v j)
 · intro c g
   obtain ⟨a,d,rfl⟩:=Ň.mp g
   apply (List.isChain_map S.f).mpr
   apply (h.2.2.1 a d).2.2.1.imp_of_mem_imp
   intro u v p o j
   have m:=h.2.1 u (į.mpr ⟨a,d,p⟩)
   have l:=h.2.1 v (į.mpr ⟨a,d,o⟩)
   simpa only [S.zfa m,S.zfa l] using j
 · intro c g
   obtain ⟨a,d,rfl⟩:=Ň.mp g
   constructor
   · intro x e
     simp only [List.head?_map,Option.mem_map] at e
     obtain ⟨i,hi,rfl⟩:=e
     exact (S.zfa (S.qb i ((h.2.2.1 a d).2.2.2.1 i hi))).mpr
       ((h.2.2.1 a d).2.2.2.1 i hi)
   · intro x e
     simp only [List.getLast?_map,Option.mem_map] at e
     obtain ⟨i,hi,rfl⟩:=e
     exact (S.zfa (S.qb i ((h.2.2.1 a d).2.2.2.2 i hi))).mpr
       ((h.2.2.1 a d).2.2.2.2 i hi)
 · intro x e
   rw [S.qimage] at e
   obtain ⟨i,hi,rfl⟩:=e
   rw [← List.map_flatten]
   exact Ň.mpr ⟨i,h.2.2.2 i hi,rfl⟩
@[simp] lemma system_chains {C:ň (ň ℕ)} (h:τ n q E C) :
   (S.system h).ᾠ=C.map (List.map S.f):=rfl
lemma z199 [Â V] {C:ň (ň ℕ)} (h:τ n q E C) :
   (S.system h).ś=C.flatten.length - q.card:=by
 simp only [ß.ś,S.system_chains,← List.map_flatten,ġ,S.Ᾰ]
lemma z1aa [Â V] {C:ň (ň ℕ)} (h:τ n q E C) :
   (S.system h).Γ=q.card - C.length:=by
 simp only [ß.Γ,S.system_chains,ġ,S.Ᾰ]
lemma z183 [Â V] {C:ň (ň ℕ)} (h:τ n q E C) :
   (S.system h).ξ=q.card - (C.filter (fun c => c.length=1)).length:=by
 classical
 simp only [ß.ξ,ß.ž,S.system_chains,List.filter_map,
   ħ,ġ,S.Ᾰ]
end Ψ
def ĵ:ň ℕ → ň (ℕ × ℕ)
 | a ::b ::l => (a,b) ::ĵ (b ::l)
 | _ => []
def Ū (n i j d:ℕ):ň ℕ:=i ::(List.range' n d ++ [j])
def Û (n:ℕ) (E:ň (ℕ × ℕ)) (i j d:ℕ):ň (ℕ × ℕ) :=
 E ++ ĵ (Ū n i j d)
lemma Ὸ {L:ň ℕ} {a b:ℕ} (c:(a,b)∈ĵ L) :
   a∈L∧b∈L:=by
 induction L using Š with
 | nil => simp [ĵ] at c
 | singleton x => simp [ĵ] at c
 | cons_cons x y L ih₀ ih =>
   simp only [ĵ,List.mem_cons] at c
   rcases c with he | c
   · obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
     simp
   · have d:=ih y c
     exact ⟨Ď _ d.1,Ď _ d.2⟩
lemma Ώ {n i j d a:ℕ} (hi:i < n) (h:j < n)
   (c:a∈Ū n i j d):a < n+d:=by
 simp only [Ū,List.mem_cons,List.mem_append,ĝ,or_false] at c
 rcases c with rfl | c | rfl
 · omega
 · have e:=List.mem_range'.mp c
   obtain ⟨l,g,f⟩:=e
   simp only [Nat.one_mul] at f
   omega
 · omega
lemma 𝒲 (f:ℕ → V)
   {L:ň ℕ} (h:(L.map f).IsChain G.Adj) {a b:ℕ}
   (c:(a,b)∈ĵ L):G.Adj (f a) (f b):=by
 induction L using Š with
 | nil => simp [ĵ] at c
 | singleton x => simp [ĵ] at c
 | cons_cons x y L ih₀ ih =>
   simp only [ĵ,List.mem_cons] at c
   rcases c with he | c
   · have d :=Prod.mk.inj he
     obtain ⟨rfl,rfl⟩:=d
     exact List.isChain_cons_cons.mp h |>.1
   · exact ih y (List.IsChain.tail h) c
namespace Ψ
variable {V:Type*} {G:Á V} {Q:ᾋ V}
 {n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)} (S:Ψ G Q n q E)
def z26 (I:ň V) (i:ℕ):V :=
 if i < n then S.f i else I[i-n]?.getD (S.f 0)
lemma z4e (I:ň V) {i:ℕ} (hi:i < n) :
   S.z26 I i=S.f i:=by simp [z26,hi]
lemma z4d (I:ň V) {i:ℕ} (hi:i < I.length) :
   S.z26 I (n+i)=I[i]:=by
 simp only [z26,Nat.not_lt.mpr (Nat.le_add_right n i),ite_false,
   Nat.add_sub_cancel_left,ŉ hi,Option.getD_some]
lemma z13d {I:ň V} (s:I.Nodup)
   (h:∀ v∈I,v∉S.ᾡ) :
   Set.InjOn (S.z26 I) (Set.Iio (n+I.length)):=by
 intro i hi j r l
 change i < n+I.length at hi
 change j < n+I.length at r
 by_cases f:i < n <;> by_cases d:j < n
 · rw [S.z4e I f,S.z4e I d] at l
   exact S.inj f d l
 · have e:j - n < I.length:=by omega
   have m:j=n+(j - n):=by omega
   rw [S.z4e I f,m,S.z4d I e] at l
   exact (h _ (ō e) (l ▸ S.z12 f)).elim
 · have g:i - n < I.length:=by omega
   have c :i=n+(i - n):=by omega
   rw [S.z4e I d,c,S.z4d I g] at l
   exact (h _ (ō g) (l.symm ▸ S.z12 d)).elim
 · have g:i - n < I.length:=by omega
   have e:j - n < I.length:=by omega
   have c :i=n+(i - n):=by omega
   have m:j=n+(j - n):=by omega
   have p:S.z26 I i=I[i-n]:=by
     calc
       _=S.z26 I (n+(i-n)):=ὥ _ c
       _=_:=S.z4d I g
   have o:S.z26 I j=I[j-n]:=by
     calc
       _=S.z26 I (n+(j-n)):=ὥ _ m
       _=_:=S.z4d I e
   have q :I[i-n]=I[j-n]:=p.symm.trans (l.trans o)
   have u:=s.getElem_inj_iff.mp q
   omega
lemma z114 (I:ň V) :
   (List.range' n I.length).map (S.z26 I)=I:=by
 apply List.ext_getElem (by simp)
 intro i hi c
 simp only [List.getElem_map,List.getElem_range',Nat.one_mul,S.z4d I c]
lemma z168 {i j d:ℕ} (hi:i < n) (hj:j < n)
   (hp:Υ G S.ᾡ (S.f i) (S.f j) d) :
   ∃ T:Ψ G Q (n+d) q (Û n E i j d),
     ∀ a,a < n → T.f a=S.f a:=by
 obtain ⟨I,hIl,z130,hIn,hout⟩:=hp.ὕ
 let g:=S.z26 I
 have hold:∀ a,a < n → g a=S.f a:=fun a ha => S.z4e I ha
 have hmap:(Ū n i j d).map g=S.f i ::I ++ [S.f j]:=by
   simp only [Ū,ã,List.map_append,List.map_nil,hold i hi,hold j hj,
     ← hIl,g,S.z114,È]
 refine ⟨{
   f:=g
   inj:=by simpa only [← hIl] using S.z13d hIn hout
   qb:=fun a ha => by have:=S.qb a ha; omega
   qimage:= ?_
   eb:= ?_
   edges:= ?_ },hold⟩
 · calc
     Q=S.f '' (↑q:ᾋ ℕ):=S.qimage
     _=g '' (↑q:ᾋ ℕ):=by
       apply Set.image_congr
       intro a ha
       exact (hold a (S.qb a ha)).symm
 · intro a b hab
   rcases ŏ.mp hab with hab | hab
   · have hh:=S.eb a b hab
     constructor <;> omega
   · have hh:=Ὸ hab
     exact ⟨Ώ hi hj hh.1,Ώ hi hj hh.2⟩
 · intro a b hab
   rcases hab with hab | hab
   · rcases ŏ.mp hab with hab | hab
     · obtain ⟨ha,hb⟩:=S.eb a b hab
       rw [hold a ha,hold b hb]
       exact S.edges a b (Ŭ hab)
     · exact 𝒲 g (hmap ▸ z130) hab
   · rcases ŏ.mp hab with hab | hab
     · obtain ⟨hb,ha⟩:=S.eb b a hab
       rw [hold a ha,hold b hb]
       exact S.edges a b (ũ hab)
     · exact (𝒲 g (hmap ▸ z130) hab).symm
end Ψ
def Ἕ (n k:ℕ) (E:ň (ℕ × ℕ)) (L:ň ℕ):Prop :=
 L.Nodup∧L.length=k+1∧(∀ i∈L,i < n) ∧
 L.IsChain (Ĵ E) ∧ ∀ x∈L.head?,∀ y∈L.getLast?,Ĵ E y x
lemma ῖ (L:ň V)
   (j: 3≤ L.length) (i:L.Nodup) (m:L.IsChain G.Adj)
   (l:∀ x∈L.head?,∀ y∈L.getLast?,G.Adj y x) :
   À L.length⊑G:=by
 have c:L ≠ []:=by intro g; simp [g] at j
 let p:=Ğ L c m
 have h:p.IsPath:=p.isPath_def.mpr (by simpa [p] using i)
 have f:p.length=L.length - 1:=SimpleGraph.Walk.length_ofSupport _ _
 have d:=l (L.head c) (å c)
   (L.getLast c) (ç c)
 have e:(ä d p).IsCycle:=by
   apply (p.cons_isCycle_iff d).mpr
   refine ⟨h,?_⟩
   intro g
   have n :=h.length_eq_one_of_mem_edges (by simpa only [Sym2.eq_swap] using g)
   omega
 apply (ÿ (by omega)).mpr
 refine ⟨_,ä d p,e,?_⟩
 rw [Ö,f]
 omega
lemma Ψ.cycle
   {n k:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)} (S:Ψ G Q n q E)
   (m: 2≤ k) {L:ň ℕ} (h:Ἕ n k E L) :
   À (k+1)⊑G:=by
 have l:=ῖ (L.map S.f) (by simp only [ġ,h.2.1]; omega)
   (h.1.map_on (fun a g b e c => S.inj (h.2.2.1 a g) (h.2.2.1 b e) c))
   ((List.isChain_map S.f).mpr (h.2.2.2.1.imp (fun {a b} c => S.edges a b c))) (by
     intro x j y i
     simp only [List.head?_map,List.getLast?_map,Option.mem_map] at j i
     obtain ⟨a,g,rfl⟩:=j
     obtain ⟨b,e,rfl⟩:=i
     exact S.edges b a (h.2.2.2.2 a g b e))
 have d:(L.map S.f).length=k+1:=by simp only [ġ,h.2.1]
 rw [← d]
 exact l
structure Ÿ {V:Type*} [Â V] (G:Á V) (Q:ᾋ V)
   (k t L e:ℕ) where
 P:ß G Q
 optimal:P.ᾭ k
 ᾧ:(𝒬 G) Q
 card:Q.ncard=t
 ś:P.ś=L
 edges:P.Γ=e
def ū (k t L e:ℕ) (C:ň (ň ℕ)):Prop :=
 let A:=C.flatten.length - t
 let N:=t - C.length
 let v:=t - (C.filter (fun c => c.length=1)).length
 (A < k+1 - t∧(L < A∨(L=A∧N < e))) ∨
 (k+1 - t≤ A∧A≤ k+1 - v)
instance (k t L e:ℕ) (C:ň (ň ℕ)):Í (ū k t L e C):=by
 unfold ū
 infer_instance
lemma Ÿ.impossible [Â V] {k t L e n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)}
   (H:Ζ G k t) (O:Ÿ G Q k t L e)
   (S:Ψ G Q n q E) {C:ň (ň ℕ)}
   (i:τ n q E C) (o:ū k t L e C):ᾟ:=by
 let R:=S.system i
 have d:q.card=t:=S.Ᾰ.symm.trans O.card
 have f:R.ś=C.flatten.length - t:=by rw [S.z199 i,d]
 have u:R.Γ=t - C.length:=by rw [S.z1aa i,d]
 have p:R.ξ=t - (C.filter (fun c => c.length=1)).length:=by
   rw [S.z183 i,d]
 change (_∧(_∨(_∧_)))∨(_∧_) at o
 rcases o with ⟨g,h | ⟨m,j⟩⟩ | ⟨s,r⟩
 · have l:=O.optimal.2.1 R (by rw [O.card,f]; exact g)
   rw [f,O.ś] at l
   omega
 · have l:=O.optimal.2.2 R (by rw [f,O.ś]; exact m.symm)
   rw [u,O.edges] at l
   omega
 · exact R.ῶ (by have:=H.hk; omega) O.ᾧ H.ᾩ
     (by rw [O.card]; exact H.htk) (by rw [f,O.card]; exact s) (by rw [f,p]; exact r)
lemma Υ.𝕓 {X Y:ᾋ V}
   {x y:V} {d:ℕ} (h:Υ G Y x y d) (f:X⊆Y)
   (i:x∈X) (g:y∈X):Υ G X x y d:=by
 obtain ⟨_,_,e,p,m,n,l⟩:=h
 exact ⟨i,g,e,p,m,n,fun v j c => l v j (f c)⟩
lemma Ψ.𝕢
   {n m:ℕ} {q:Ì ℕ} {E F:ň (ℕ × ℕ)}
   (S:Ψ G Q n q E) (T:Ψ G Q m q F)
   (h:n≤ m) (e:∀ i,i < n → T.f i=S.f i)
   {i j d:ℕ} (hi:i < n) (o:j < n)
   (g:¬ Υ G S.ᾡ (S.f i) (S.f j) d) :
   ¬ Υ G T.ᾡ (T.f i) (T.f j) d:=by
 intro l
 have c:S.ᾡ⊆T.ᾡ:=by
   rintro v ⟨a,p,rfl⟩
   exact ⟨a,ᾂ p h,e a p⟩
 rw [e i hi,e j o] at l
 exact g (l.𝕓 c (S.z12 hi) (S.z12 o))
abbrev ż:=ň (ℕ × ℕ × ℕ)
def Ē (M:ż) (i j d:ℕ):Prop :=
 (i,j,d)∈M∨(j,i,d)∈M
structure μ {V:Type*} {G:Á V} {Q:ᾋ V}
   {n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)} (S:Ψ G Q n q E)
   (M:ż):Prop where
 bounds:∀ c∈M,c.1 < n∧c.2.1 < n
 forbidden:∀ c∈M,¬ Υ G S.ᾡ (S.f c.1) (S.f c.2.1) c.2.2
namespace μ
variable {V:Type*} {G:Á V} {Q:ᾋ V}
 {n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)} {S:Ψ G Q n q E}
 {M:ż} (hM:μ S M)
include hM
lemma z106 {i j d:ℕ} (c:Ē M i j d) :
   ¬ Υ G S.ᾡ (S.f i) (S.f j) d:=by
 rcases c with c | c
 · exact hM.forbidden _ c
 · intro e
   exact hM.forbidden _ c e.symm
lemma extend {m:ℕ} {F:ň (ℕ × ℕ)} (T:Ψ G Q m q F)
   (hnm:n≤ m) (he:∀ i,i < n → T.f i=S.f i):μ T M:=by
 constructor
 · intro c hc
   exact ⟨ᾂ (hM.bounds c hc).1 hnm,ᾂ (hM.bounds c hc).2 hnm⟩
 · intro c hc
   exact S.𝕢 T hnm he (hM.bounds c hc).1 (hM.bounds c hc).2
     (hM.forbidden c hc)
lemma insert {i j d:ℕ} (hi:i < n) (h:j < n)
   (g:¬ Υ G S.ᾡ (S.f i) (S.f j) d) :
   μ S ((i,j,d) ::M):=by
 constructor
 · intro c e
   rcases ď.mp e with rfl | e
   · exact ⟨hi,h⟩
   · exact hM.bounds c e
 · intro c e
   rcases ď.mp e with rfl | e
   · exact g
   · exact hM.forbidden c e
end μ
lemma Υ.Έ {X:ᾋ V} {x y:V}
   (e:x∈X) (d:y∈X) (c:G.Adj x y):Υ G X x y 0:=by
 refine ⟨e,d,c.ne,ä c .nil,?_,rfl,?_⟩
 · rw [ĸ]
   simpa using c.ne
 · intro v f _
   simpa only [č,SimpleGraph.Walk.support_nil,
     List.mem_cons,Ĉ,ĝ,or_false] using f
def Ť (n:ℕ) (M:ż) (i c hi:ℕ) (Z:Ì ℕ):Prop :=
 (∀ j∈Z,j < n∧j≠i) ∧
 ∀ j∈Z,∀ d∈Finset.Icc c hi,Ē M i j d
namespace Ψ
variable {V:Type*} {G:Á V} {Q:ᾋ V}
 {n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)} (S:Ψ G Q n q E)
def z88 (Z:Ì ℕ):ᾋ V:=S.f '' (↑Z:ᾋ ℕ)
lemma zb5 (Z:Ì ℕ) (c:∀ j∈Z,j < n) :
   (S.z88 Z).ncard=Z.card:=by
 rw [z88,Ş (S.inj.mono c),Ð]
lemma z99 (Z:Ì ℕ) (d:∀ j∈Z,j < n) :
   S.z88 Z⊆S.ᾡ:=by
 rintro v ⟨j,c,rfl⟩
 exact S.z12 (d j c)
lemma z11a {M:ż} {i g hi:ℕ} {Z:Ì ℕ}
   (c:i < n) (e:Ť n M i g hi Z):S.f i∉S.z88 Z:=by
 rintro ⟨j,d,h⟩
 exact (e.1 j d).2 (S.inj (e.1 j d).1 c h)
lemma z195 {M:ż} (e:μ S M)
   {i:ℕ} {Z:Ì ℕ} (hi:i < n) (d:Ť n M i 0 0 Z) :
   ∀ z∈S.z88 Z,¬ G.Adj (S.f i) z:=by
 rintro z ⟨j,c,rfl⟩ hij
 exact e.z106 (d.2 j c 0 (by simp))
   (Υ.Έ (S.z12 hi) (S.z12 (d.1 j c).1) hij)
lemma z145 {M:ż} (p:μ S M)
   {i r:ℕ} {Z:Ì ℕ} (hi:i < n) (e:Ť n M i 1 (r+1) Z) :
   ∀ v∈Ļ G S.ᾡ (S.f i) r,∀ z∈S.z88 Z,¬ G.Adj v z:=by
 intro v l z h
 obtain ⟨j,c,rfl⟩:=h
 apply ὣ (S.z12 hi) (S.z12 (e.1 j c).1)
   (fun m => (e.1 j c).2 (S.inj (e.1 j c).1 hi m.symm)) _ v l
 intro d o g
 exact p.z106 (e.2 j c d (ľ.mpr ⟨o,g⟩))
end Ψ
inductive Ἂ where
 | zero (Z:Ì ℕ) (b u:ℕ)
 | succ (previous:Ἂ) (Z:Ì ℕ) (b u:ℕ)
 deriving DecidableEq
namespace Ἂ
def 𝓕:Ἂ → ℕ
 | .zero _ _ _ => 0
 | .succ p _ _ _ => p.𝓕+1
def size:Ἂ → ℕ
 | .zero _ b _ => b
 | .succ _ _ b _ => b
def 𝓖:Ἂ → ℕ
 | .zero _ _ u => u
 | .succ _ _ _ u => u
def ᾯ (k t n:ℕ) (M:ż) (i:ℕ):Ἂ → Prop
 | .zero Z b u => Ť n M i 0 0 Z∧0 < b∧n+b≤ k+1+Z.card ∧
     1≤ u∧(u≤1∨(u≤2∧t≤ b))
 | .succ p Z b u => p.ᾯ k t n M i∧Ť n M i 1 (p.𝓕+1) Z ∧
     (b≤ p.size∨n+b≤ k*p.𝓖+1+Z.card)∧1≤ u ∧
     (u≤ p.𝓖∨(u≤2∧t < b)∨(u≤3∧max k (2*t) < b) ∨
       (u≤2∧t≤ p.size∧n+t≤ k+1+Z.card))
lemma sound [Â V]
   {k t n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)} (H:Ζ G k t)
   (S:Ψ G Q n q E) {M:ż} (z:μ S M)
   {i:ℕ} (hi:i < n) (B:Ἂ) (h:B.ᾯ k t n M i) :
   B.size≤(Ļ G S.ᾡ (S.f i) B.𝓕).ncard ∧
   1≤ B.𝓖∧B.𝓖≤ É G (Ļ G S.ᾡ (S.f i) B.𝓕):=by
 induction B with
 | zero Z b u =>
   rcases h with ⟨d,w,C,x,g⟩
   have y:=H.z187 (S.z12 hi) (S.z99 Z (fun j e => (d.1 j e).1))
     (S.z11a hi d) (S.z195 z hi d)
   rw [S.ze3,S.zb5 Z (fun j e => (d.1 j e).1)] at y
   have c:b≤(Ļ G S.ᾡ (S.f i) 0).ncard:=by omega
   refine ⟨c,x,?_⟩
   rcases g with g | ⟨g,o⟩
   · exact g.trans (φ ((Ú).mp (show 0 < (Ļ G S.ᾡ (S.f i) 0).ncard by omega)))
   · exact g.trans (H.z186 (S.z12 hi) (o.trans c))
 | succ p Z b u ih =>
   rcases h with ⟨D,d,w,x,g⟩
   obtain ⟨s,v,l⟩:=ih D
   have y:=H.z185 v l
     (S.z99 Z (fun j e => (d.1 j e).1)) (S.z145 z hi d)
   rw [S.ze3,S.zb5 Z (fun j e => (d.1 j e).1)] at y
   have m:=ῥ G S.ᾡ (S.f i) p.𝓕
   have F:=Ê m
   have c:b≤(Ļ G S.ᾡ (S.f i) (p.𝓕+1)).ncard:=by
     rcases w with w | w <;> omega
   refine ⟨c,x,?_⟩
   change u≤ É G (Ļ G S.ᾡ (S.f i) (p.𝓕+1))
   rcases g with g | ⟨r,o⟩ | ⟨A,o⟩ | ⟨r,o,C⟩
   · exact g.trans (l.trans (Ί m))
   · exact r.trans (H.z1be (o.trans_le c))
   · exact A.trans (H.z1ab (o.trans_le c))
   · apply r.trans
     apply H.z173 (S.z12 hi)
       (S.z99 Z (fun j e => (d.1 j e).1)) (S.z11a hi d)
       (o.trans s) _ (S.z145 z hi d)
     simpa only [S.ze3,S.zb5 Z (fun j e => (d.1 j e).1)] using C
end Ἂ
inductive ψ where
 | ᾳ (i:ℕ)
 | ball (i:ℕ) (B:Ἂ)
 deriving DecidableEq
namespace ψ
def base:ψ → ℕ
 | .ᾳ i | .ball i _ => i
def ᾪ:ψ → ℕ
 | .ᾳ _ => 0
 | .ball _ B => B.𝓕+1
def 𝓖:ψ → ℕ
 | .ᾳ _ => 1
 | .ball _ B => B.𝓖
def ᾯ (k t n:ℕ) (M:ż):ψ → Prop
 | .ᾳ i => i < n
 | .ball i B => i < n∧B.𝓕≤2∧B.ᾯ k t n M i
def ᾮ (M:ż) (a b:ψ):Prop :=
 a.base≠b.base ∧
 if a.ᾪ+b.ᾪ=0 then Ē M a.base b.base 0
 else ∀ d∈Finset.Icc 1 (a.ᾪ+b.ᾪ),Ē M a.base b.base d
def ᾡ {V:Type*} (G:Á V) (X:ᾋ V) (f:ℕ → V):ψ → ᾋ V
 | .ᾳ i => {f i}
 | .ball i B => Ļ G X (f i) B.𝓕
lemma ᾶ [Â V]
   {k t n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)} (H:Ζ G k t)
   (S:Ψ G Q n q E) {M:ż} (d:μ S M)
   (o:ψ) (c:o.ᾯ k t n M) :
   o.𝓖≤ É G (o.ᾡ G S.ᾡ S.f):=by
 cases o with
 | ᾳ i => exact φ (õ _)
 | ball i B => exact (B.sound H S d c.1 c.2.2).2.2
lemma ᾷ
   {k t n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)}
   (S:Ψ G Q n q E) {M:ż} (s:μ S M)
   (a b:ψ) (w:a.ᾯ k t n M) (v:b.ᾯ k t n M)
   (r:a.ᾮ M b) :
   Disjoint (a.ᾡ G S.ᾡ S.f) (b.ᾡ G S.ᾡ S.f) ∧
   ∀ x∈a.ᾡ G S.ᾡ S.f,∀ y∈b.ᾡ G S.ᾡ S.f,¬ G.Adj x y:=by
 have e :a.base < n:=by cases a with
   | ᾳ i => exact w
   | ball i B => exact w.1
 have c :b.base < n:=by cases b with
   | ᾳ i => exact v
   | ball i B => exact v.1
 have h:S.f a.base≠S.f b.base:=fun D => r.1 (S.inj e c D)
 have g:=r.2
 cases a with
 | ᾳ i =>
   cases b with
   | ᾳ j =>
     simp only [ᾪ,Nat.zero_add,base] at g
     refine ⟨Set.disjoint_singleton.mpr h,?_⟩
     rintro x rfl y rfl u
     exact s.z106 g (Υ.Έ (S.z12 e) (S.z12 c) u)
   | ball j B =>
     simp only [ᾪ,Nat.zero_add,Nat.add_eq_zero_iff,Nat.one_ne_zero,
       and_false,↓reduceIte,base] at g
     constructor
     · apply Ġ.mpr
       rintro x rfl o
       exact Ἶ G S.ᾡ (S.f j) B.𝓕 o (S.z12 e)
     · rintro x rfl y z m
       apply ὣ (S.z12 c) (S.z12 e) h.symm _ y z m.symm
       intro d p l C
       exact s.z106 (g d (ľ.mpr ⟨p,l⟩)) C.symm
 | ball i A =>
   cases b with
   | ᾳ j =>
     simp only [ᾪ,ĕ,Nat.add_eq_zero_iff,Nat.one_ne_zero,
       and_false,↓reduceIte,base] at g
     constructor
     · apply Ġ.mpr
       rintro x o rfl
       exact Ἶ G S.ᾡ (S.f i) A.𝓕 o (S.z12 c)
     · rintro x o y rfl m
       apply ὣ (S.z12 e) (S.z12 c) h _ x o m
       intro d p l
       exact s.z106 (g d (ľ.mpr ⟨p,l⟩))
   | ball j B =>
     change (if A.𝓕+1+(B.𝓕+1)=0 then _ else _) at g
     rw [ř (by omega)] at g
     apply ᾔ (S.z12 e) (S.z12 c) h
     intro d p l
     exact s.z106 (g d (ľ.mpr ⟨p,by dsimp [ᾪ]; omega⟩))
end ψ
def Ĩ (k t n:ℕ) (M:ż) (P:Ì ψ):Prop :=
 (∀ o∈P,o.ᾯ k t n M) ∧
 (∀ a∈P,∀ b∈P,a≠b → a.ᾮ M b)∧k < ∑ o∈P,o.𝓖
lemma 𝔓 [Â V]
   {k t n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)} (H:Ζ G k t)
   (S:Ψ G Q n q E) {M:ż} (i:μ S M)
   (P:Ì ψ) (c:Ĩ k t n M P):ᾟ:=by
 have l:=𝓢 G (fun o => o.ᾡ G S.ᾡ S.f) P
   (fun a g b e d => (a.ᾷ S i b (c.1 a g) (c.1 b e) (c.2.1 a g b e d)).1)
   (fun a g b e d => (a.ᾷ S i b (c.1 a g) (c.1 b e) (c.2.1 a g b e d)).2)
 have j: ∑ o∈P,o.𝓖 ≤ ∑ o∈P,É G (o.ᾡ G S.ᾡ S.f) :=
   ŀ (fun o m => o.ᾶ H S i (c.1 o m))
 exact (Nat.not_lt_of_ge (j.trans (l.trans H.hα))) c.2.2
inductive ᾴ where
 | system (C:ň (ň ℕ))
 | cycle (C:ň ℕ)
 | ᾫ (P:Ì ψ)
 | edge (i j:ℕ)
 | ᾬ (i j d:ℕ) (reason next:ᾴ)
 deriving DecidableEq
namespace ᾴ
def ᾯ (k t n:ℕ) (q:Ì ℕ) (E:ň (ℕ × ℕ)) (L e:ℕ)
   (M:ż):ᾴ → Prop
 | .system C => τ n q E C∧ū k t L e C
 | .cycle C => Ἕ n k E C
 | .ᾫ P => Ĩ k t n M P
 | .edge i j => i < n∧j < n∧Ĵ E i j∧Ē M i j 0
 | .ᾬ i j d R N => i < n∧j < n ∧
     R.ᾯ k t (n+d) q (Û n E i j d) L e M ∧
     N.ᾯ k t n q E L e ((i,j,d)::M)
lemma sound [Â V]
   {k t L e:ℕ} (H:Ζ G k t) (O:Ÿ G Q k t L e)
   (C:ᾴ) {n:ℕ} {q:Ì ℕ} {E:ň (ℕ × ℕ)}
   (S:Ψ G Q n q E) {M:ż} (c:μ S M)
   (h:C.ᾯ k t n q E L e M):ᾟ:=by
 induction C generalizing n E M with
 | system C => exact O.impossible H S h.1 h.2
 | cycle C => exact H.ᾩ (S.cycle (by have:=H.hk; omega) h)
 | ᾫ P => exact 𝔓 H S c P h
 | edge i j =>
   exact c.z106 h.2.2.2 (Υ.Έ (S.z12 h.1)
     (S.z12 h.2.1) (S.edges i j h.2.2.1))
 | ᾬ i j d R N ihR ihN =>
   obtain ⟨hi,l,p,r⟩:=h
   have g:¬ Υ G S.ᾡ (S.f i) (S.f j) d:=by
     intro m
     obtain ⟨T,o⟩:=S.z168 hi l m
     exact ihR T (c.extend T (by omega) o) p
   exact ihN S (c.insert hi l g) r
end ᾴ
def Ὂ (A:ň ℕ):ň ℕ:=min A A.reverse
lemma 𝓠 (A:ň ℕ):Ὂ A=A∨Ὂ A=A.reverse :=
 min_choice A A.reverse
lemma 𝔦 (A:ň ℕ):Ὂ A≤(Ὂ A).reverse:=by
 rcases 𝓠 A with h | h
 · rw [h]
   exact h.symm.trans_le (min_le_right A A.reverse)
 · rw [h,List.reverse_reverse]
   exact h.symm.trans_le (min_le_left A A.reverse)
def Ὶ (D:ň (ň ℕ)):ň (ň ℕ) :=
 (D.map Ὂ).mergeSort (fun a b => decide (a≤ b))
lemma 𝔲 (D:ň (ň ℕ)):(Ὶ D).Pairwise (· ≤ ·):=by
 have h:=List.pairwise_mergeSort (le:=fun a b:ň ℕ => decide (a≤ b))
   (fun a b c e d => by simpa using le_trans (ὦ e) (ὦ d))
   (fun a b => by simpa only [ò,Ï] using le_total a b)
   (D.map Ὂ)
 simpa only [Ὶ,Ï] using h
lemma 𝔳 (D:ň (ň ℕ)) :
   ∀ A∈Ὶ D,A≤ A.reverse:=by
 intro A c
 obtain ⟨B,d,rfl⟩:=Ň.mp ((List.mergeSort_perm _ _).mem_iff.mp c)
 exact 𝔦 B
lemma Î.reverse {c:ň V}
   (d:Î G Q c):Î G Q c.reverse:=by
 refine ⟨by simpa using d.ᾢ,?_,?_,?_⟩
 · exact Ὄ.mpr (d.edges.imp (fun _ _ h => h.symm))
 · exact Ὄ.mpr (d.ᾣ.imp (fun _ _ h => h.symm))
 · simpa using ñ d.ᾤ.2 d.ᾤ.1
lemma 𝔏
   {C:ň (ň V)} {D:ň (ň ℕ)} (j:𝓓 (Ż Q) C D)
   (g:∀ c∈C,Î G Q c) :
   ∃ C',C'.flatten.Perm C.flatten∧C'.length=C.length ∧
     𝓓 (Ż Q) C' (D.map Ὂ) ∧
     ∀ c∈C',Î G Q c:=by
 induction j with
 | nil => exact ⟨[],ĥ _,rfl,.nil,by simp⟩
 | @cons c A C D hc j ih =>
   obtain ⟨C',h,i,hD',hC'⟩:=ih (fun d e => g d (by simp [e]))
   rcases 𝓠 A with ha | ha
   · refine ⟨c::C',?_,by simp [i],?_,?_⟩
     · exact (ĥ c).append h
     · simpa only [ã,ha] using List.Forall₂.cons hc hD'
     · intro d e
       exact (ď.mp e).elim (fun f => f ▸ g c (by simp)) (hC' d)
   · refine ⟨c.reverse::C',?_,by simp [i],?_,?_⟩
     · exact (List.reverse_perm c).append h
     · simpa only [ã,ha] using List.Forall₂.cons hc.reverse hD'
     · intro d e
       exact (ď.mp e).elim (fun f => f ▸ (g c (by simp)).reverse) (hC' d)
lemma ß.ο [Â V] (P:ß G Q) :
   ∃ (R:ß G Q) (D:ň (ň ℕ)),
     𝓓 (Ż Q) R.ᾠ D ∧
     D.Pairwise (· ≤ ·)∧(∀ A∈D,A≤ A.reverse) ∧
     R.ś=P.ś∧R.Γ=P.Γ:=by
 obtain ⟨A,D,n,p⟩:=P.𝒩
 obtain ⟨C,e,g,j,o⟩:=𝔏 n (fun c f => P.Μ f)
 have h:=List.mergeSort_perm (D.map Ὂ) (fun a b => decide (a≤ b))
 obtain ⟨C',hDC',hCperm'⟩:=List.perm_comp_forall₂ h j.flip
 have i:C'.flatten.Perm P.ᾠ.flatten:=hCperm'.flatten.trans e
 have f:∀ c∈C',Î G Q c:=fun c f => o c (hCperm'.mem_iff.mp f)
 let R:ß G Q:={
   ᾠ:=C'
   ᾢ:=fun c d => (f c d).ᾢ
   nodup:=i.nodup_iff.mpr P.nodup
   edges:=fun c d => (f c d).edges
   ᾣ:=fun c d => (f c d).ᾣ
   ᾤ:=fun c d => (f c d).ᾤ
   ᾨ:=fun v l => i.mem_iff.mpr (P.ᾨ v l) }
 refine ⟨R,Ὶ D,hDC'.flip,𝔲 D,
   𝔳 D,?_,?_⟩
 · exact ὥ (fun z => z - Q.ncard) i.length_eq
 · have m:=hCperm'.length_eq.trans g
   exact ὥ (fun z => Q.ncard - z) m
namespace ß
lemma optimal_of_same [Â V]
   {k:ℕ} {P R:ß G Q} (c:P.ᾭ k)
   (e:R.ś=P.ś) (d:R.Γ=P.Γ):R.ᾭ k:=by
 unfold ᾭ at c ⊢
 simpa only [e,d] using c
end ß
def Ο (A:ň ℕ):ℕ:=A.sum+A.length+1
def Ὕ (b:ℕ):ň ℕ → ň ℕ
 | [] => [b]
 | a::A => b ::Ὕ (b+a+1) A
def Ἐ (b:ℕ):ň (ň ℕ) → ň (ň ℕ)
 | [] => []
 | A::D => List.range' b (Ο A) ::Ἐ (b+Ο A) D
def Č (b:ℕ):ň (ň ℕ) → ň ℕ
 | [] => []
 | A::D => Ὕ b A ++ Č (b+Ο A) D
def Õ (D:ň (ň ℕ)):ℕ:=(D.map Ο).sum
def Ě (D:ň (ň ℕ)):Ì ℕ:=(Č 0 D).toFinset
def Ś (D:ň (ň ℕ)):ň (ℕ × ℕ) :=
 (Ἐ 0 D).flatMap ĵ ++
   ((Č 0 D).product (Č 0 D)).filter (fun p => p.1 < p.2)
def Ģ (D:ň (ň ℕ)):ℕ:=D.flatten.sum
def ᾀ (D:ň (ň ℕ)):ℕ:=D.flatten.length+D.length
def Ō (D:ň (ň ℕ)):ℕ:=D.flatten.length
@[simp] lemma ὸ:Õ []=0:=rfl
@[simp] lemma Ű (A:ň ℕ) (D:ň (ň ℕ)) :
   Õ (A::D)=Ο A+Õ D:=rfl
@[simp] lemma Ἠ (b:ℕ) (D:ň (ň ℕ)) :
   (Ἐ b D).length=D.length:=by
 induction D generalizing b with
 | nil => rfl
 | cons A D ih => simp [Ἐ,ih]
lemma 𝕫 (b:ℕ) (D:ň (ň ℕ)) :
   (Ἐ b D).flatten=List.range' b (Õ D):=by
 induction D generalizing b with
 | nil => simp [Ἐ]
 | cons A D ih =>
   simp only [Ἐ,Ç,ih,Ű]
   simpa only [Nat.one_mul] using (List.range'_append (step:= 1) (s:=b) (m:=Ο A) (n:=Õ D))
lemma 𝔚 {b i:ℕ} {A:ň ℕ} (hi:i∈Ὕ b A) :
   b≤ i∧i < b+Ο A:=by
 induction A generalizing b with
 | nil => simp only [Ὕ,Ĉ] at hi; subst i; simp [Ο]
 | cons a A ih =>
   rcases ď.mp hi with rfl | hi
   · simp [Ο]
   · obtain ⟨d,c⟩:=ih hi
     simp only [Ο,ī,Ô] at *
     omega
lemma 𝔵 {b i:ℕ} {D:ň (ň ℕ)}
   (hi:i∈Č b D):b≤ i∧i < b+Õ D:=by
 induction D generalizing b with
 | nil => simp [Č] at hi
 | cons A D ih =>
   rcases ŏ.mp hi with hi | hi
   · obtain ⟨c,d⟩:=𝔚 hi
     exact ⟨c,by simp only [Ű]; omega⟩
   · obtain ⟨c,d⟩:=ih hi
     exact ⟨by omega,by simp only [Ű]; omega⟩
lemma 𝓿 (c:ň V) (v:V) :
   (List.range' 0 c.length).map (fun i => c.getD i v)=c:=by
 apply List.ext_getElem (by simp)
 intro i hi d
 simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add]
 exact c.getD_eq_getElem v d
lemma Ż.𝕕 [DecidablePred (· ∈ Q)] {c:ň V} {A:ň ℕ}
   (m:Ż Q c A) (f:ℕ → V) {b:ℕ}
   (d:(List.range' b (Ο A)).map f=c) :
   (Ὕ b A).map f=c.filter (fun v => decide (v∈Q)):=by
 induction m generalizing b with
 | ᾳ x hx =>
   simpa [Ο,Ὕ,hx] using d
 | step x y I B A hx hI hout zc5 ih =>
   have l:=ὥ List.head? d
   have e:f b=x:=by
     simpa only [Ο,ī,Ô,ĳ,
       ã,List.head?_cons,Option.some.injEq] using l
   have j:=ὥ (List.drop (I.length+1)) d
   rw [← List.map_drop,List.drop_range'] at j
   have i:Ο (I.length::A) - (I.length+1)=Ο A:=by
     simp only [Ο,ī,Ô]
     omega
   simp only [Ŝ,i,List.drop_succ_cons,List.drop_left] at j
   have g:(List.range' (b+I.length+1) (Ο A)).map f=y::B:=by
     simpa only [Nat.add_assoc] using j
   have h:I.filter (fun v => decide (v∈Q)) = []:=by
     apply List.filter_eq_nil_iff.mpr
     simpa using hout
   rw [Ὕ,ã,e,ih g]
   conv_rhs => rw [List.filter_cons]
   simp only [hx,decide_true,↓reduceIte,List.filter_append,h,á]
lemma 𝓾 {C:ň (ň V)} {D:ň (ň ℕ)}
   (h:𝓓 (Ż Q) C D):C.flatten.length=Õ D:=by
 induction h with
 | nil => rfl
 | @cons c A C D hc h ih =>
   simp only [Ç,Ñ,Ű,←ih]
   exact ὥ (· + C.flatten.length) hc.ŵ.2.1
lemma 𝓽 [DecidablePred (· ∈ Q)] {C:ň (ň V)} {D:ň (ň ℕ)}
   (h:𝓓 (Ż Q) C D) (f:ℕ → V) {b:ℕ}
   (j:(List.range' b (Õ D)).map f=C.flatten) :
   (Ἐ b D).map (List.map f)=C ∧
   (Č b D).map f=C.flatten.filter (fun v => decide (v∈Q)):=by
 induction h generalizing b with
 | nil => simp [Ἐ,Č]
 | @cons c A C D hc h ih =>
   have i:(List.range' b (Ο A)).map f ++
       (List.range' (b+Ο A) (Õ D)).map f=c ++ C.flatten:=by
     rw [←List.map_append]
     rw [show List.range' b (Ο A) ++ List.range' (b+Ο A) (Õ D) =
       List.range' b ((Ο A)+(Õ D)) by simp]
     exact j
   obtain ⟨g,e⟩:=List.append_inj i (by simpa [Ο] using hc.ŵ.2.1.symm)
   obtain ⟨d,l⟩:=ih e
   constructor
   · simp only [Ἐ,ã,g,d]
   · simp only [Č,List.map_append,hc.𝕕 f g,l,
       Ç,List.filter_append]
noncomputable def ß.ὖ {V:Type*} [Â V]
   {G:Á V} {Q:ᾋ V} (P:ß G Q) (N:(𝒬 G) Q)
   {D:ň (ň ℕ)} (M:𝓓 (Ż Q) P.ᾠ D) (v:V) :
   Ψ G Q (Õ D) (Ě D) (Ś D):=by
 classical
 let f:ℕ → V:=fun i => P.ᾠ.flatten.getD i v
 have g:=𝓾 M
 have y:(List.range' 0 (Õ D)).map f=P.ᾠ.flatten:=by
   rw [←g]
   exact 𝓿 _ _
 obtain ⟨l,q⟩:=𝓽 M f y
 have B:Q=f '' (↑(Ě D):ᾋ ℕ):=by
   ext x
   constructor
   · intro L
     have z:x∈(Č 0 D).map f:=by
       rw [q]
       exact ķ.mpr ⟨P.ᾨ x L,by simpa using L⟩
     obtain ⟨i,hi,rfl⟩:=Ň.mp z
     exact ⟨i,ĩ.mpr hi,rfl⟩
   · rintro ⟨i,hi,rfl⟩
     have z:f i∈(Č 0 D).map f :=
       Ň.mpr ⟨i,ĩ.mp hi,rfl⟩
     rw [q] at z
     simpa using (ķ.mp z).2
 have m:Set.InjOn f (Set.Iio (Õ D)):=by
   intro i hi j hj C
   have s :i < P.ᾠ.flatten.length:=g ▸ hi
   have r :j < P.ᾠ.flatten.length:=g ▸ hj
   apply (P.nodup.getElem_inj_iff (hi:=s) (hj:=r)).mp
   simpa [f,ŉ s,ŉ r] using C
 have e:∀ i∈Ě D,i < Õ D:=by
   intro i hi
   simpa using (𝔵 (ĩ.mp hi)).2
 have F:∀ a b,(a,b)∈Ś D → a < Õ D∧b < Õ D:=by
   intro a b d
   rcases ŏ.mp d with d | d
   · obtain ⟨c,A,d⟩:=List.mem_flatMap.mp d
     obtain ⟨p,o⟩:=Ὸ d
     have w:a∈(Ἐ 0 D).flatten:=į.mpr ⟨c,A,p⟩
     have u:b∈(Ἐ 0 D).flatten:=į.mpr ⟨c,A,o⟩
     rw [𝕫] at w u
     simp only [List.mem_range'] at w u
     exact ⟨by omega,by omega⟩
   · obtain ⟨d,_⟩:=ķ.mp d
     obtain ⟨p,o⟩:=List.mem_product.mp d
     exact ⟨e a (ĩ.mpr p),e b (ĩ.mpr o)⟩
 have n:∀ a b,(a,b)∈Ś D → G.Adj (f a) (f b):=by
   intro a b d
   rcases ŏ.mp d with d | d
   · obtain ⟨c,A,d⟩:=List.mem_flatMap.mp d
     have I:c.map f∈P.ᾠ:=by
       rw [←l]
       exact Ň.mpr ⟨c,A,rfl⟩
     exact 𝒲 f (P.edges _ I) d
   · obtain ⟨d,E⟩:=ķ.mp d
     obtain ⟨p,o⟩:=List.mem_product.mp d
     have K:=e a (ĩ.mpr p)
     have J:=e b (ĩ.mpr o)
     apply N
     · rw [B]; exact ⟨a,ĩ.mpr p,rfl⟩
     · rw [B]; exact ⟨b,ĩ.mpr o,rfl⟩
     · intro C
       have S:=m K J C
       have R :a < b:=ὦ E
       omega
 exact {
   f:=f
   inj:=m
   qb:=e
   qimage:=B
   eb:=F
   edges:=fun a b d => d.elim (n a b) (fun h => (n b a h).symm) }
lemma ß.Ι [Â V] (P:ß G Q)
   {D:ň (ň ℕ)} (e:𝓓 (Ż Q) P.ᾠ D) :
   ᾀ D=Q.ncard∧Ģ D=P.ś ∧
   Ō D=P.Γ ∧ ∀ a∈D.flatten,0 < a:=by
 obtain ⟨f,d,c⟩:=θ.ŵ (show θ P D.flatten from ⟨D,e,ĥ _⟩)
 have h:=e.length_eq
 have g:=P.έ
 refine ⟨?_,f,d,c⟩
 change D.flatten.length+D.length=Q.ncard
 change D.flatten.length=Q.ncard - P.ᾠ.length at d
 omega
def Ὗ:ℕ → ℕ → ň (ň ℕ)
 | 0,_ => [[]]
 | l+1,B => [] ::(List.range B).flatMap (fun a =>
     (Ὗ l (B-(a+1))).map (fun A => (a+1)::A))
lemma 𝔇 {A:ň ℕ} {l B:ℕ}
   (e:A.length≤ l) (g:A.sum≤ B) (c:∀ a∈A,0 < a) :
   A∈Ὗ l B:=by
 induction l generalizing A B with
 | zero =>
   have d:A = []:=List.length_eq_zero_iff.mp (by omega)
   simp [d,Ὗ]
 | succ l ih =>
   cases A with
   | nil => simp [Ὗ]
   | cons a A =>
     have d: 0 < a:=c a (by simp)
     have h:a+A.sum≤ B:=by simpa using g
     simp only [Ὗ,List.mem_cons,List.cons_ne_nil,false_or,
       List.mem_flatMap,Ň]
     refine ⟨a-1,Ľ.mpr (by omega),A,?_,?_⟩
     · apply ih
       · simpa using e
       · omega
       · intro b f; exact c b (by simp [f])
     · congr 1; omega
def ῼ (t B:ℕ) (c:ň ℕ):ň (ň (ň ℕ)) :=
 if _ht:t=0 then [[]] else
   (Ὗ (t-1) B).flatMap (fun A =>
     if A≤ A.reverse∧c≤ A then
       (ῼ (t-(A.length+1)) (B-A.sum) A).map (A::·)
     else [])
termination_by t
decreasing_by omega
@[simp] lemma ί (A:ň ℕ) (D:ň (ň ℕ)) :
   ᾀ (A::D)=A.length+1+ᾀ D:=by
 simp [ᾀ,Nat.add_assoc,Nat.add_left_comm,ŋ]
@[simp] lemma Ὑ (A:ň ℕ) (D:ň (ň ℕ)) :
   Ģ (A::D)=A.sum+Ģ D:=by
 simp [Ģ]
lemma ἃ {D:ň (ň ℕ)} {t B:ℕ} {c:ň ℕ}
   (h:ᾀ D=t) (o:Ģ D≤ B)
   (d:∀ a∈D.flatten,0 < a) (i:D.Pairwise (· ≤ ·))
   (j:∀ A∈D,A≤ A.reverse) (m:∀ A∈D,c≤ A) :
   D∈ῼ t B c:=by
 induction D generalizing t B c with
 | nil =>
   have e :t=0:=h.symm
   simp [e,ῼ]
 | cons A D l =>
   have e :A.length+1+ᾀ D=t:=by simpa using h
   have g:t≠0:=by omega
   have q:A.sum+Ģ D≤ B:=by simpa using o
   have p:A∈Ὗ (t-1) B:=𝔇 (by omega) (by omega)
     (fun a f => d a (by simp [f]))
   rw [ῼ,dif_neg g]
   apply List.mem_flatMap.mpr
   refine ⟨A,p,?_⟩
   rw [if_pos ⟨j A (by simp),m A (by simp)⟩]
   apply Ň.mpr
   refine ⟨D,l ?_ (by omega) (fun a f => d a (by simp [f]))
     (đ.mp i).2 (fun C n => j C (by simp [n]))
     (đ.mp i).1,rfl⟩
   omega
def Ἃ:ň (ℕ × ℕ) → ℕ
 | [] => 0
 | (a,b) ::E => 2^(à a b) ||| Ἃ E
lemma ὤ (E:ň (ℕ × ℕ)) (a b:ℕ) :
   (Ἃ E).testBit (à a b)=true↔(a,b)∈E:=by
 induction E with
 | nil => simp [Ἃ]
 | cons e E ih =>
   rcases e with ⟨i,j⟩
   simp only [Ἃ,œ,Nat.testBit_two_pow,ò,
     Ï,Nat.pair_eq_pair,ih,List.mem_cons,Ŀ]
   tauto
def Ἵ:ň ℕ → ᾞ
 | [] => true
 | a ::L => !(L.contains a) && Ἵ L
lemma ῦ (L:ň ℕ):Ἵ L=true↔L.Nodup:=by
 induction L with
 | nil => simp [Ἵ]
 | cons a L ih => simp [Ἵ,ih]
def ἐ (R:ℕ → ℕ → ᾞ):ň ℕ → ᾞ
 | [] => true
 | [_] => true
 | a ::b ::L => R a b && ἐ R (b ::L)
lemma ῧ (R:ℕ → ℕ → ᾞ) (L:ň ℕ) :
   ἐ R L=true↔L.IsChain (fun a b => R a b=true):=by
 induction L with
 | nil => simp [ἐ]
 | cons a L ih =>
   cases L with
   | nil => simp [ἐ]
   | cons b L => simp [ἐ,List.isChain_cons_cons,ih]
instance:Std.Commutative Nat.lor:=⟨Nat.lor_comm⟩
instance:Std.Associative Nat.lor:=⟨Nat.lor_assoc⟩
def Ἲ (q:Ì ℕ):ℕ:=q.fold Nat.lor 0 (fun i => 2^i)
lemma ῷ (q:Ì ℕ) (i:ℕ):(Ἲ q).testBit i=true↔i∈q:=by
 induction q using 𝓇 with
 | empty => simp [Ἲ]
 | @insert a s ha ih =>
   simp only [Ἲ,Finset.fold_insert ha]
   change ((2^a ||| Ἲ s).testBit i=true)↔_
   simp only [œ,Nat.testBit_two_pow,ò,
     Ï,ih,Ń]
   tauto
lemma Ž (E F:ň (ℕ × ℕ)) :
   Ἃ (E ++ F)=Ἃ E ||| Ἃ F:=by
 induction E with
 | nil => simp [Ἃ]
 | cons ab E ih =>
   rcases ab with ⟨a,b⟩
   simp only [È,Ἃ,ih,Nat.lor_assoc]
def Ŗ (n:ℕ) (q:Ì ℕ) (d:ℕ)
   (C:ň (ň ℕ)):ᾞ :=
 Ἵ C.flatten && C.flatten.all (fun i => decide (i < n)) &&
 C.all (fun c => !c.isEmpty &&
   ἐ (fun a b => d.testBit (à a b) ||
     d.testBit (à b a)) c &&
   ἐ (fun a b => (!(Ἲ q).testBit a) || (!(Ἲ q).testBit b)) c &&
   c.head?.all (fun a => (Ἲ q).testBit a) &&
   c.getLast?.all (fun a => (Ἲ q).testBit a)) &&
 decide (∀ i∈q,i∈C.flatten)
lemma 𝕵 (n:ℕ) (q:Ì ℕ) (E:ň (ℕ × ℕ))
   (C:ň (ň ℕ)) :
   Ŗ n q (Ἃ E) C=true↔τ n q E C :=
 by
   have c (i:ℕ):(Ἲ q).testBit i=false↔i∉q:=by
     rw [Bool.eq_false_iff]
     exact not_congr (ῷ q i)
   unfold τ
   simp only [Ŗ,Ù,ῦ,
     Ŏ,Ï,ῧ,
     ò,ὤ,ῷ,Ĺ,
     Ņ,c,List.isEmpty_eq_false_iff,Ĥ]
   simp only [ğ]
   rfl
def ŗ (n k c:ℕ) (C:ň ℕ):ᾞ :=
 Ἵ C && decide (C.length=k+1) &&
 C.all (fun i => decide (i<n)) &&
 ἐ (fun a b => c.testBit (à a b) ||
   c.testBit (à b a)) C &&
 C.head?.all (fun a => C.getLast?.all (fun b =>
   c.testBit (à a b) || c.testBit (à b a)))
lemma 𝕶 (n k:ℕ) (E:ň (ℕ × ℕ)) (C:ň ℕ) :
   ŗ n k (Ἃ E) C=true↔Ἕ n k E C:=by
 simp only [ŗ,Ἕ,Ù,
   ῦ,Ï,Ŏ,
   ῧ,ò,ὤ,
   Ĺ,Ĵ,Ĥ,ğ]
 simp only [or_comm]
 rfl
lemma Ῠ [Â V] (F:(𝒬 G) Q) {k d:ℕ} (M: 3≤ k)
   (K:Q.ncard≤ k) (f:¬ À (k+1)⊑G)
   {x y:V} (N:k+1-Q.ncard≤ d) (I :d≤ k-1) :
   ¬ Υ G Q x y d:=by
 classical
 rintro ⟨z,w,o,p,B,A,hint⟩
 let S:=(Q.toFinset.erase x).erase y
 have L:S.card=Q.ncard-2:=by
   dsimp [S]
   rw [Finset.card_erase_of_mem (by simp [w,o.symm]),
     Finset.card_erase_of_mem (by simpa using z),← â]
   omega
 obtain ⟨T,s,l⟩:=Finset.exists_subset_card_eq (show k-1-d≤ S.card by omega)
 let C:=p.support ::T.toList.map (fun v => [v])
 have j:∀ v∈T,v∈Q∧v≠x∧v≠y:=by
   intro v h
   have g:=s h
   simp only [S,𝓀,Set.mem_toFinset] at g
   exact ⟨g.2.2,g.2.1,g.1⟩
 have n:C.flatten=p.support ++ T.toList:=by simp [C,𝒹]
 have q:C.flatten.Nodup:=by
   rw [n,Ħ]
   refine ⟨B.support_nodup,Finset.nodup_toList _,?_⟩
   intro a E b D J
   subst b
   have g:=j a (Finset.mem_toList.mp D)
   exact (hint a E g.1).elim g.2.1 g.2.2
 have e:=𝓛 F C (by
   intro c e
   simp only [C,List.mem_cons,Ň] at e
   rcases e with rfl | ⟨v,h,rfl⟩
   · exact p.support_ne_nil
   · simp) q (by
   intro c e
   simp only [C,List.mem_cons,Ň] at e
   rcases e with rfl | ⟨v,h,rfl⟩
   · exact p.isChain_adj_support
   · simp) (by
   intro c e
   simp only [C,List.mem_cons,Ň] at e
   rcases e with rfl | ⟨v,h,rfl⟩
   · constructor
     · intro u m
       have:u=x:=by simpa [å p.support_ne_nil] using m.symm
       simpa [this] using z
     · intro u m
       have:u=y:=by simpa [ç p.support_ne_nil] using m.symm
       simpa [this] using w
   · have i:=(j v (Finset.mem_toList.mp h)).1
     simpa using ñ i i) (by
   rw [n,Ñ,Å,Finset.length_toList,l]
   omega)
 have r:C.flatten.length=k+1:=by
   rw [n,Ñ,Å,Finset.length_toList,l]
   omega
 exact f (r ▸ e)
lemma 𝓙
   {x y:V} {d:ℕ} (L:ň V) (r:L.Nodup) (g:L.IsChain G.Adj)
   (f:L.head? = some x) (h:L.getLast? = some y)
   (i:L.length=d+2) (o:x∈Q) (n:y∈Q)
   (hint:∀ v∈L,v∈Q → v=x∨v=y):Υ G Q x y d:=by
 have c:L ≠ []:=by intro l; simp [l] at f
 let p:=Ğ L c g
 have he₁:L.head c=x:=by simpa only [å c,Option.some.injEq] using f
 have he₂:L.getLast c=y:=by simpa only [ç c,Option.some.injEq] using h
 let e :=p.copy he₁ he₂
 have j:e.support=L:=by simp [e,p]
 have m:e.IsPath:=e.isPath_def.mpr (j ▸ r)
 have q:e.length=d+1:=by
   have:=e.length_support
   rw [j,i] at this
   omega
 refine ⟨o,n,?_,e,m,q,?_⟩
 · intro l
   have:=(m.nil_iff_eq.mpr l).length_eq_zero
   omega
 · simpa only [j] using hint
def Ὁ {V:Type*} (G:Á V) (Q:ᾋ V) (x:V):ᾋ V :=
 {u | G.Adj x u∧u∉Q}
def Β {V:Type*} (G:Á V) (Q S:ᾋ V):ᾋ V :=
 Ŵ G S \ Q
lemma 𝓘 [Â V]
   {Q A B:ᾋ V} (Á:(𝒬 G) Q) (Å: 3≤ Q.ncard) (K :Q.ncard≤4)
   (f:¬ À 5⊑G)
   (Ä:A⊆Qᶜ) (Ã:B⊆Qᶜ) (Y:Disjoint A B)
   (S:∀ u∈A,∀ v∈B,∃ x∈Q,∃ y∈Q,x≠y∧G.Adj x u∧G.Adj y v) :
   Disjoint (Β G Q A) (Β G Q B):=by
 classical
 apply Ġ.mpr
 intro z E X
 obtain ⟨u,p,e⟩:∃ u∈A,u=z∨G.Adj u z:=by
   rcases E.1 with p | ⟨u,p,e⟩
   · exact ⟨z,p,Ŭ rfl⟩
   · exact ⟨u,p,ũ e⟩
 obtain ⟨v,o,c⟩:∃ v∈B,v=z∨G.Adj v z:=by
   rcases X.1 with o | ⟨v,o,c⟩
   · exact ⟨z,o,Ŭ rfl⟩
   · exact ⟨v,o,ũ c⟩
 have s:u≠v:=fun q => Ġ.mp Y p (q ▸ o)
 obtain ⟨x,R,y,N,I,J,F⟩:=S u p v o
 have C:=Ä p
 have r:=Ã o
 have Z:=E.2
 have M:=Ῠ Á (k:=4) (by omega) K f
   (x:=x) (y:=y) (d:=2) (by omega) (by omega)
 have L:=Ῠ Á (k:=4) (by omega) K f
   (x:=x) (y:=y) (d:=3) (by omega) (by omega)
 have h:∀ w,w∉Q → w≠x∧w≠y:=by
   intro w m
   exact ⟨fun q => m (q ▸ R),fun q => m (q ▸ N)⟩
 have j:=h u C
 have i:=h v r
 have D:=h z Z
 have n:¬ G.Adj u v:=by
   intro l
   apply M
   apply 𝓙 [x,u,v,y]
   · simp [I,j.2,i.2,Ũ j.1,Ũ i.1,s]
   · simpa using ñ J (ñ l F.symm)
   · rfl
   · rfl
   · rfl
   · exact R
   · exact N
   · intro w m g
     simp only [List.mem_cons,ĝ,or_false] at m
     rcases m with rfl | rfl | rfl | rfl
     · exact Ŭ rfl
     · exact (C g).elim
     · exact (r g).elim
     · exact ũ rfl
 rcases e with rfl | e
 · rcases c with q | c
   · exact s q.symm
   · exact n c.symm
 rcases c with rfl | c
 · exact n e
 apply L
 apply 𝓙 [x,u,z,v,y]
 · simp [I,j.2,i.2,D.2,Ũ j.1,
     Ũ i.1,Ũ D.1,s,e.ne,c.ne.symm]
 · simpa using ñ J (ñ e (ñ c.symm F.symm))
 · rfl
 · rfl
 · rfl
 · exact R
 · exact N
 · intro w m g
   simp only [List.mem_cons,ĝ,or_false] at m
   rcases m with rfl | rfl | rfl | rfl | rfl
   · exact Ŭ rfl
   · exact (C g).elim
   · exact (Z g).elim
   · exact (r g).elim
   · exact ũ rfl
end
structure π {V:Type*} (G:Á V) (t:ℕ) where
 q:Fin t ↪ V
 adj:∀ i j,i≠j → G.Adj (q i) (q j)
namespace π
variable {V:Type*} {G:Á V} {t:ℕ} (T:π G t)
def Q:ᾋ V:=Set.range T.q
def U (i:Fin t):ᾋ V:=Ὁ G T.Q (T.q i)
lemma memQ (i:Fin t):T.q i∈T.Q:=⟨i,rfl⟩
lemma z80 [Â V]:T.Q.ncard=t:=by
 rw [Q,Set.ncard_range_of_injective T.q.injective]
 simp
lemma ᾧ:(𝒬 G) T.Q:=by
 rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ hxy
 exact T.adj i j (fun c => hxy (ὥ T.q c))
lemma z101 (i:Fin t):T.U i⊆T.Qᶜ:=fun _ hu => hu.2
lemma neQ {u:V} (c:u∉T.Q) (i:Fin t):u≠T.q i :=
 fun d => c (d ▸ T.memQ i)
def z15b (e:Fin t ≃ Fin t):π G t where
 q:=e.toEmbedding.trans T.q
 adj i j hij:=T.adj (e i) (e j) (fun c => hij (e.injective c))
lemma 𝓷 (e:Fin t ≃ Fin t):(T.z15b e).Q=T.Q:=by
 ext u
 constructor
 · rintro ⟨i,rfl⟩
   exact T.memQ _
 · rintro ⟨i,rfl⟩
   exact ⟨e.symm i,by simp [z15b]⟩
lemma z1cb (e:Fin t ≃ Fin t) (i:Fin t) :
   (T.z15b e).U i=T.U (e i):=by
 simp only [U,𝓷]
 rfl
def z16f {a b c:V} (f:G.Adj a b) (e:G.Adj b c) (d:G.Adj c a):π G 3 where
 q:=⟨![a,b,c],by
   intro i j g
   fin_cases i <;> fin_cases j <;> aesop⟩
 adj i j hij:=by
   change G.Adj (![a,b,c] i) (![a,b,c] j)
   fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.adj_comm]
lemma z144 {a b c:V} (f:G.Adj a b) (e:G.Adj b c) (d:G.Adj c a) :
   (z16f f e d).Q={a,b,c}:=by
 ext u
 simp only [Q,Set.mem_range,ï,î]
 constructor
 · rintro ⟨i,rfl⟩
   change ![a,b,c] i=a ∨ ![a,b,c] i=b ∨ ![a,b,c] i=c
   fin_cases i <;> simp
 · rintro (rfl | rfl | rfl)
   · exact ⟨0,rfl⟩
   · exact ⟨1,rfl⟩
   · exact ⟨2,rfl⟩
end π
section
variable {Q : ᾋ V}
lemma ΰ {ι:Type*} [Â V] [Â ι] (S: ι → ᾋ V)
   (c:Pairwise (fun i j => Disjoint (Β G Q (S i)) (Β G Q (S j)))) :
   Q.ncard + ∑ i,(Β G Q (S i)).ncard≤ Fintype.card V:=by
 classical
 have f:=𝒷 (fun i => Β G Q (S i)) c Finset.univ
 have g:=Ê (show (⋃ i∈Finset.univ,Β G Q (S i))⊆Qᶜ from by
   rintro v d
   obtain ⟨i,_,hi⟩:=Set.mem_iUnion₂.mp d
   exact hi.2)
 have e:=í Q
 rw [Ä] at e
 omega
lemma ᾑ [Â V]
   {k:ℕ} (e:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard)
   {Q S R:ᾋ V} (o:S⊆Qᶜ) (h:(𝒮 S))
   (n:∀ u∈S,∀ x∈Q,G.Adj u x → x∈R) :
   k*É G S+1≤(Β G Q S).ncard+R.ncard:=by
 obtain ⟨I,d,p,i⟩:=ή G S
 have hi:=φ (G:=G) h
 have m:=e I p ((Ú).mp (by omega))
 have l:Ŵ G I⊆Β G Q S∪R:=by
   intro x f
   by_cases c:x∈Q
   · right
     rcases f with f | ⟨u,j,g⟩
     · exact (o (d f) c).elim
     · exact n u (d j) x c g
   · left
     exact ⟨𝓩 G d f,c⟩
 have q:=(Ê l).trans (Ć _ _)
 rw [i] at m
 omega
lemma 𝓯 [Â V]
   {k:ℕ} (c:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard)
   {Q I R:ᾋ V} (g:(𝒪 G) I) (f:I⊆Qᶜ) (d:(𝒮 I))
   (e:∀ u∈I,∀ x∈Q,G.Adj u x → x∈R) :
   k*I.ncard+1≤(Β G Q I).ncard+R.ncard:=by
 have hi:=Ἷ g (Œ I)
 exact (by gcongr:k*I.ncard+1≤ k*É G I+1).trans
   (ᾑ c f d e)
lemma π.Ὴ [Â V] {k t:ℕ}
   (T:π G t) (c:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard) (i:Fin t) :
   k+1≤ t+(T.U i).ncard:=by
 have f:=c {T.q i} (ą _ _) (õ _)
 have h:Ŵ G {T.q i}⊆T.Q∪T.U i:=by
   rintro x (rfl | ⟨y,g,d⟩)
   · exact Ŭ (T.memQ i)
   · have f:y=T.q i:=g
     subst y
     by_cases e:x∈T.Q
     · exact Ŭ e
     · exact ũ ⟨d,e⟩
 have j:=(Ê h).trans (Ć _ _)
 rw [T.z80] at j
 simp only [Þ,Ŝ] at f
 omega
lemma π.𝓑 [Â V] {t u:ℕ}
   (T:π G t) (f:G.cliqueNum≤ u) (i:Fin t) (g:(𝒬 G) (T.U i)) :
   (T.U i).ncard+1≤ u:=by
 have l:(𝒬 G) (insert (T.q i) (T.U i)):=by
   intro x e y d c
   rcases e with rfl | e <;> rcases d with rfl | d
   · exact (c rfl).elim
   · exact d.1
   · exact e.1.symm
   · exact g e d c
 have j:=(Ὓ l).trans f
 rwa [Æ (fun h => h.2 (T.memQ i))] at j
lemma π.ὼ {t:ℕ}
   (T:π G t) (i:Fin t):T.U i=Ļ G T.Q (T.q i) 0:=rfl
lemma π.𝕞 {t:ℕ}
   (T:π G t) (i:Fin t):Β G T.Q (T.U i)=Ļ G T.Q (T.q i) 1:=by
 ext x
 simp only [Β,Ŵ,Set.mem_sdiff,Set.mem_union,Set.mem_ofPred_eq,
   Ļ,π.U,Ὁ]
 tauto
lemma π.𝒢 {t:ℕ}
   (T:π G t) (c:Pairwise (fun i j => Disjoint (T.U i) (T.U j)))
   (i:Fin t) {u x:V} (f:u∈T.U i) (g:x∈T.Q) (d:G.Adj u x) :
   x∈({T.q i}:ᾋ V):=by
 obtain ⟨j,rfl⟩:=g
 have h:j=i:=by
   by_contra e
   exact Ġ.mp (c e) (show u∈T.U j from ⟨d.symm,f.2⟩) f
 subst j
 rfl
lemma π.𝕏 [Â V] {k t:ℕ}
   (T:π G t) (c:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard)
   (d:Pairwise (fun i j => Disjoint (T.U i) (T.U j)))
   (i:Fin t) (e:(T.U i).Nonempty) :
   k*É G (T.U i)≤(Β G T.Q (T.U i)).ncard:=by
 have f:=ᾑ c (T.z101 i) e (R:={T.q i})
   (fun _ hu _ hx hux => T.𝒢 d i hu hx hux)
 simp only [Þ] at f
 omega
lemma π.𝕌 [Â V]
   (T:π G 3) (c:¬ À 5⊑G)
   (e:Pairwise (fun i j => Disjoint (T.U i) (T.U j))) :
   Pairwise (fun i j => Disjoint (Β G T.Q (T.U i)) (Β G T.Q (T.U j))):=by
 intro i j d
 apply 𝓘 T.ᾧ (by rw [T.z80]) (by rw [T.z80]; omega) c
   (T.z101 i) (T.z101 j) (e d)
 intro u g v f
 exact ⟨T.q i,T.memQ i,T.q j,T.memQ j,fun h => d (T.q.injective h),g.1,f.1⟩
lemma 𝔊 [Â V]
   (A:Fintype.card V≤17) (e:¬ À 5⊑G)
   (f:∀ I,(𝒪 G) I → (𝒮 I) → 4*I.ncard+1≤(Ŵ G I).ncard)
   (T:π G 4):ᾟ:=by
 have m:∀ i j:Fin 4,i≠j → ∀ d,1≤ d → d≤3 → 
     ¬ Υ G T.Q (T.q i) (T.q j) d:=by
   intro i j c d u g
   exact Ῠ T.ᾧ (by omega) (by rw [T.z80]) e
     (by rw [T.z80]; omega) (by omega)
 have p:Pairwise (fun i j => Disjoint (T.U i) (T.U j)):=by
   intro i j c
   rw [T.ὼ,T.ὼ]
   exact (ᾔ (T.memQ i) (T.memQ j)
     (fun r => c (T.q.injective r)) (fun d u g => m i j c d u (by omega))).1
 have o:Pairwise (fun i j => Disjoint (Β G T.Q (T.U i))
     (Β G T.Q (T.U j))):=by
   intro i j c
   apply Ġ.mpr
   intro z l h
   rw [T.𝕞] at l h
   obtain ⟨d,u,g,w⟩:=𝓭 (T.memQ i) (T.memQ j)
     (fun r => c (T.q.injective r)) l h
   exact m i j c d u g w
 have y:∀ i:Fin 4,4≤(Β G T.Q (T.U i)).ncard:=by
   intro i
   have B:=T.Ὴ f i
   have n:(T.U i).Nonempty:=(Ú).mp (by omega)
   have hi:=φ (G:=G) n
   have r:=T.𝕏 f p i n
   omega
 have v:=ΰ T.U o
 rw [T.z80] at v
 have x:=ŀ (s:=Finset.univ) (fun i _ => y i)
 simp only [Finset.sum_const,Finset.card_univ,ù,smul_eq_mul] at x
 omega
structure ζ {V:Type*} [Â V] (G:Á V):Prop where
 order:Fintype.card V≤17
 cycle:¬ À 5⊑G
 ᾧ:G.cliqueNum≤3
 ᾥ:∀ I,(𝒪 G) I → (𝒮 I) → 4*I.ncard+1≤(Ŵ G I).ncard
namespace ζ
variable {V:Type*} [Â V] {G:Á V} (H:ζ G)
include H
lemma z13b (T:π G 3) (i:Fin 3): 2≤(T.U i).ncard:=by
 have:=T.Ὴ H.ᾥ i
 omega
lemma z30 (T:π G 3) (i:Fin 3):(T.U i).Nonempty :=
 (Ú).mp (ᾂ (by omega: 0<2) (H.z13b T i))
lemma z15d (T:π G 3)
   (c:Pairwise (fun i j => Disjoint (T.U i) (T.U j))) :
   ∀ i,(T.U i).ncard=2∧(𝒬 G) (T.U i):=by
 have g:=T.𝕌 H.cycle c
 have h:=ΰ T.U g
 rw [T.z80,ģ] at h
 have e:=fun i => T.𝕏 H.ᾥ c i (H.z30 T i)
 have hi:=fun i => φ (G:=G) (H.z30 T i)
 have r:=e 0
 have q:=e 1
 have p:=e 2
 have o:=hi 0
 have n:=hi 1
 have m:=hi 2
 have u:=H.order
 intro i
 have f:É G (T.U i)≤1:=by
   fin_cases i <;> dsimp at * <;> omega
 have d:=ῒ f
 have s:=T.𝓑 H.ᾧ i d
 have l:=H.z13b T i
 exact ⟨by omega,d⟩
lemma z189 (T:π G 3) :
   ∃ S:π G 3,∃ i j:Fin 3,i≠j∧(S.U i∩S.U j).Nonempty:=by
 classical
 by_contra I
 have d:∀ S:π G 3,Pairwise (fun i j => Disjoint (S.U i) (S.U j)):=by
   intro S i j D
   apply Ġ.mpr
   intro u B A
   exact I ⟨S,i,j,D,u,B,A⟩
 have w:=H.z15d T (d T)
 have e:∀ i,6≤(Β G T.Q (T.U i)).ncard:=by
   intro i
   obtain ⟨u,v,z,h⟩:=Set.ncard_eq_two.mp (w i).1
   have r:u∈T.U i:=by rw [h]; simp
   have p:v∈T.U i:=by rw [h]; simp
   let W:=π.z16f r.1 ((w i).2 r p z) p.1.symm
   have K:=H.z13b W 1
   have J:=H.z13b W 2
   have n:Disjoint (W.U 1) (W.U 2):=d W (by decide)
   have m:Disjoint (T.U i) (W.U 1∪W.U 2):=by
     apply Ġ.mpr
     intro x c f
     have g:x∈W.Q:=by
       rw [π.z144]
       rw [h] at c
       simp only [ï,î] at c ⊢
       tauto
     rcases f with f | f <;> exact f.2 g
   have o:T.U i∪(W.U 1∪W.U 2)⊆Β G T.Q (T.U i):=by
     intro x c
     rcases c with c | c
     · exact ⟨Ŭ c,c.2⟩
     have F:∃ y∈T.U i,G.Adj y x∧x∉W.Q:=by
       rcases c with c | c
       · exact ⟨u,r,c.1,c.2⟩
       · exact ⟨v,p,c.1,c.2⟩
     obtain ⟨y,E,l,C⟩:=F
     refine ⟨ũ ⟨y,E,l⟩,?_⟩
     intro g
     have M:x=T.q i:=T.𝒢 (d T) i E g l
     subst x
     exact C (W.memQ 0)
   have s:=Ê o
   rw [û m,û n,(w i).1] at s
   omega
 have s:=ΰ T.U (T.𝕌 H.cycle (d T))
 rw [T.z80,ģ] at s
 have R:=e 0
 have N:=e 1
 have h2:=e 2
 have L:=H.order
 omega
lemma z3a (T:π G 3) {A B:ᾋ V} {i j:Fin 3}
   (f:i≠j) (h:A⊆T.U i) (g:B⊆T.U j) (c:Disjoint A B) :
   Disjoint (Β G T.Q A) (Β G T.Q B):=by
 apply 𝓘 T.ᾧ (by rw [T.z80]) (by rw [T.z80]; omega) H.cycle
   (fun _ e => (h e).2) (fun _ d => (g d).2) c
 intro u e v d
 exact ⟨T.q i,T.memQ i,T.q j,T.memQ j,
   fun l => f (T.q.injective l),(h e).1,(g d).1⟩
lemma z17f (T:π G 3) {u v:V} {i j:Fin 3}
   (d:i≠j) (h:u∈T.U i) (e:v∈T.U j) (c:u≠v) :
   ¬ G.Adj u v:=by
 have g:=H.z3a T d (A:={u}) (B:={v})
   (by simpa) (by simpa) (by simp [c])
 intro f
 exact Ġ.mp g (show v∈Β G T.Q {u} from
   ⟨ũ ⟨u,rfl,f⟩,e.2⟩) ⟨Ŭ rfl,e.2⟩
lemma z120 (T:π G 3) {u:V}
   (g:u∈T.U 0) (l:u∈T.U 1):u∉T.U 2:=by
 intro h2
 have h:(𝒬 G) (insert u T.Q):=by
   have f:∀ x∈T.Q,G.Adj u x:=by
     rintro x ⟨i,rfl⟩
     fin_cases i
     · exact g.1.symm
     · exact l.1.symm
     · exact h2.1.symm
   intro x e y d c
   rcases e with rfl | e <;> rcases d with rfl | d
   · exact (c rfl).elim
   · exact f y d
   · exact (f x e).symm
   · exact T.ᾧ e d c
 have j:=(Ὓ h).trans H.ᾧ
 rw [Æ g.2,T.z80] at j
 omega
lemma z146 (T:π G 3) {i j l:Fin 3}
   (n:i≠j) (m:i≠l) (e:j≠l) {u v:V}
   (g:u∈T.U i∩T.U j) (f:v∈T.U i∩T.U l) (h:u≠v):ᾟ:=by
 have d:=T.neQ g.1.2
 have c:=T.neQ f.1.2
 apply H.cycle
 apply ῖ [T.q j,u,T.q i,v,T.q l] (by simp)
 · simp [T.q.injective.eq_iff,m,e,Ũ n,d,c,
     Ũ (d j),Ũ (c j),Ũ (c i),h]
 · simpa using ñ g.2.1 (ñ g.1.1.symm
     (ñ f.1.1 f.2.1.symm))
 · simpa using T.adj l j e.symm
lemma za9 (T:π G 3) (j:(T.U 0∩T.U 1).Nonempty) :
   Disjoint (T.U 0) (T.U 2)∧Disjoint (T.U 1) (T.U 2):=by
 obtain ⟨u,e,d⟩:=j
 constructor
 · apply Ġ.mpr
   intro v i c
   have f:u≠v:=fun g => H.z120 T e d (g ▸ c)
   exact H.z146 T (by decide:(0:Fin 3)≠1) (by decide) (by decide)
     ⟨e,d⟩ ⟨i,c⟩ f
 · apply Ġ.mpr
   intro v h c
   have f:u≠v:=fun g => H.z120 T e d (g ▸ c)
   exact H.z146 T (by decide:(1:Fin 3)≠0) (by decide) (by decide)
     ⟨d,e⟩ ⟨h,c⟩ f
lemma z14d (T:π G 3):(𝒪 G) (T.U 0∩T.U 1):=by
 intro u e v d c
 exact H.z17f T (by decide:(0:Fin 3)≠1) e.1 d.2 c
def ᾏ (T:π G 3):Fin 4 → ᾋ V :=
 ![T.U 0∩T.U 1,T.U 0 \ T.U 1,T.U 1 \ T.U 0,T.U 2]
lemma z118 (T:π G 3) (f:(T.U 0∩T.U 1).Nonempty) :
   Pairwise (fun i j => Disjoint (Β G T.Q (ᾏ T i))
     (Β G T.Q (ᾏ T j))):=by
 have e:=H.za9 T f
 have p:=H.z3a T (by decide:(1:Fin 3)≠0)
   (A:=T.U 0∩T.U 1) (B:=T.U 0 \ T.U 1) Set.inter_subset_right Ă
   (Ġ.mpr (by intro u d c; exact c.2 d.2))
 have o:=H.z3a T (by decide:(0:Fin 3)≠1)
   (A:=T.U 0∩T.U 1) (B:=T.U 1 \ T.U 0) ŝ Ă
   (Ġ.mpr (by intro u d c; exact c.2 d.1))
 have n:=H.z3a T (by decide:(0:Fin 3)≠2)
   (A:=T.U 0∩T.U 1) (B:=T.U 2) ŝ (Œ _)
   (e.1.mono_left ŝ)
 have m:=H.z3a T (by decide:(0:Fin 3)≠1)
   (A:=T.U 0 \ T.U 1) (B:=T.U 1 \ T.U 0) Ă Ă
   (Ġ.mpr (by intro u d c; exact d.2 c.1))
 have l:=H.z3a T (by decide:(0:Fin 3)≠2)
   (A:=T.U 0 \ T.U 1) (B:=T.U 2) Ă (Œ _)
   (e.1.mono_left Ă)
 have h:=H.z3a T (by decide:(1:Fin 3)≠2)
   (A:=T.U 1 \ T.U 0) (B:=T.U 2) Ă (Œ _)
   (e.2.mono_left Ă)
 intro i j g
 fin_cases i <;> fin_cases j <;> simp only [ᾏ] <;>
   first | exact (g rfl).elim | assumption | exact p.symm | exact o.symm |
     exact n.symm | exact m.symm | exact l.symm | exact h.symm
lemma za4 (T:π G 3) (g:(T.U 0∩T.U 1).Nonempty) :
   T.U 0=T.U 1∧(T.U 0).ncard=2∧(𝒪 G) (T.U 0) ∧
     (T.U 2).ncard=2∧(𝒬 G) (T.U 2):=by
 have r:=H.za9 T g
 have F:=H.z14d T
 have y:∀ u∈T.U 0∩T.U 1,∀ x∈T.Q,G.Adj u x → 
     x∈({T.q 0,T.q 1}:ᾋ V):=by
   rintro u c x ⟨i,rfl⟩ d
   fin_cases i
   · simp
   · simp
   · exact (H.z120 T c.1 c.2 ⟨d.symm,c.1.2⟩).elim
 have B:∀ u∈T.U 0 \ T.U 1,∀ x∈T.Q,G.Adj u x → 
     x∈({T.q 0}:ᾋ V):=by
   rintro u c x ⟨i,rfl⟩ d
   fin_cases i
   · rfl
   · exact (c.2 ⟨d.symm,c.1.2⟩).elim
   · exact (Ġ.mp r.1 c.1 ⟨d.symm,c.1.2⟩).elim
 have A:∀ u∈T.U 1 \ T.U 0,∀ x∈T.Q,G.Adj u x → 
     x∈({T.q 1}:ᾋ V):=by
   rintro u c x ⟨i,rfl⟩ d
   fin_cases i
   · exact (c.2 ⟨d.symm,c.1.2⟩).elim
   · rfl
   · exact (Ġ.mp r.2 c.1 ⟨d.symm,c.1.2⟩).elim
 have z:∀ u∈T.U 2,∀ x∈T.Q,G.Adj u x → 
     x∈({T.q 2}:ᾋ V):=by
   rintro u c x ⟨i,rfl⟩ d
   fin_cases i
   · exact (Ġ.mp r.1 ⟨d.symm,c.2⟩ c).elim
   · exact (Ġ.mp r.2 ⟨d.symm,c.2⟩ c).elim
   · rfl
 have v:=𝓯 H.ᾥ F (fun _ c => c.1.2) g y
 have p:({T.q 0,T.q 1}:ᾋ V).ncard=2:=by
   simp [T.q.injective.eq_iff]
 rw [p] at v
 have m:(T.U 0 \ T.U 1).Nonempty → 
     4≤(Β G T.Q (T.U 0 \ T.U 1)).ncard:=by
   intro e
   have j:=ᾑ H.ᾥ (fun _ c => c.1.2) e B
   have hi:=φ (G:=G) e
   simp only [Þ] at j
   omega
 have l:(T.U 1 \ T.U 0).Nonempty → 
     4≤(Β G T.Q (T.U 1 \ T.U 0)).ncard:=by
   intro e
   have j:=ᾑ H.ᾥ (fun _ c => c.1.2) e A
   have hi:=φ (G:=G) e
   simp only [Þ] at j
   omega
 have w:=ᾑ H.ᾥ (T.z101 2) (H.z30 T 2) z
 simp only [Þ] at w
 have N:=φ (G:=G) (H.z30 T 2)
 have E:=ΰ (ᾏ T) (H.z118 T g)
 rw [T.z80,Fin.sum_univ_four] at E
 dsimp [ᾏ] at E
 have Z:=H.order
 have Y:=(Ú).mpr g
 have X:=H.z13b T 0
 have R:=H.z13b T 1
 have s:(T.U 0∩T.U 1).ncard=2:=by
   have K:(T.U 0∩T.U 1).ncard≠1:=by
     intro À
     have M:(T.U 0 \ T.U 1).Nonempty:=by
       by_contra e
       have f:T.U 0⊆T.U 0∩T.U 1:=by
         intro u c
         refine ⟨c,?_⟩
         by_contra j
         exact e ⟨u,c,j⟩
       have:=Ê f
       omega
     have L:(T.U 1 \ T.U 0).Nonempty:=by
       by_contra e
       have f:T.U 1⊆T.U 0∩T.U 1:=by
         intro u c
         refine ⟨?_,c⟩
         by_contra j
         exact e ⟨u,c,j⟩
       have:=Ê f
       omega
     have:=m M
     have:=l L
     omega
   omega
 have D:(T.U 0 \ T.U 1)=∅ :=by
   apply Set.not_nonempty_iff_eq_empty.mp
   intro e
   have:=m e
   omega
 have C:(T.U 1 \ T.U 0)=∅ :=by
   apply Set.not_nonempty_iff_eq_empty.mp
   intro e
   have:=l e
   omega
 have o:T.U 0=T.U 1:=Set.Subset.antisymm (Set.sdiff_eq_empty.mp D)
   (Set.sdiff_eq_empty.mp C)
 have n:T.U 0∩T.U 1=T.U 0:=by rw [← o,Set.inter_self]
 have h:=ῒ (G:=G) (S:=T.U 2) (by omega)
 have J:=T.𝓑 H.ᾧ 2 h
 have I:=H.z13b T 2
 exact ⟨o,by simpa only [n] using s,by simpa only [n] using F,
   by omega,h⟩
lemma zb9 (T:π G 3) (i:(T.U 0∩T.U 1).Nonempty)
   {w:V} (f:w∈T.U 0):(Ὁ G T.Q w).ncard≤2:=by
 have l:=H.za4 T i
 have g:w∈T.U 1:=l.1 ▸ f
 let S:=π.z16f (T.adj 0 1 (by decide)) g.1 f.1.symm
 have c:T.q 2∉S.Q:=by
   rw [π.z144]
   simp [T.q.injective.eq_iff,Ũ (T.neQ f.2 2)]
 have h:(S.U 0∩S.U 1).Nonempty :=
   ⟨T.q 2,⟨T.adj 0 2 (by decide),c⟩,⟨T.adj 1 2 (by decide),c⟩⟩
 have j:=(H.za4 S h).2.2.2.1
 have d:Ὁ G T.Q w⊆S.U 2:=by
   intro x e
   refine ⟨e.1,?_⟩
   rw [π.z144]
   simp only [ï,î]
   rintro (rfl | rfl | rfl)
   · exact e.2 (T.memQ 0)
   · exact e.2 (T.memQ 1)
   · exact e.1.ne rfl
 exact (Ê d).trans_eq j
lemma z136 (T:π G 3) (d:(T.U 0∩T.U 1).Nonempty):ᾟ:=by
 have f:=H.za4 T d
 obtain ⟨w,z,s,j⟩:=Set.ncard_eq_two.mp f.2.1
 have o:w∈T.U 0:=by rw [j]; simp
 have n:z∈T.U 0:=by rw [j]; simp
 have y:=H.zb9 T d o
 have v:=H.zb9 T d n
 have g:Β G T.Q (T.U 0) ⊆
     T.U 0∪(Ὁ G T.Q w∪Ὁ G T.Q z):=by
   intro x h
   rcases h.1 with hxI | ⟨u,e,c⟩
   · exact Ŭ hxI
   · rw [j] at e
     rcases e with rfl | rfl
     · exact ũ (Ŭ ⟨c,h.2⟩)
     · exact ũ (ũ ⟨c,h.2⟩)
 have r:=(Ê g).trans (Ć _ _)
 have A :=Ć (Ὁ G T.Q w) (Ὁ G T.Q z)
 have l:∀ u∈T.U 0,∀ x∈T.Q,G.Adj u x → 
     x∈({T.q 0,T.q 1}:ᾋ V):=by
   rintro u e x ⟨i,rfl⟩ c
   fin_cases i
   · simp
   · simp
   · exact (H.z120 T e (f.1 ▸ e) ⟨c.symm,e.2⟩).elim
 have p:=𝓯 H.ᾥ f.2.2.1 (T.z101 0)
   (H.z30 T 0) l
 have m:({T.q 0,T.q 1}:ᾋ V).ncard=2:=by simp [T.q.injective.eq_iff]
 rw [m,f.2.1] at p
 rw [f.2.1] at r
 omega
lemma contradiction (T:π G 3):ᾟ:=by
 obtain ⟨S,i,j,g,c⟩:=H.z189 T
 let e:Fin 3 ≃ Fin 3:=(Equiv.swap 1 ((Equiv.swap 0 i) j)).trans (Equiv.swap 0 i)
 have f:e 0=i:=by
   fin_cases i <;> fin_cases j <;> simp_all [e,Equiv.swap_apply_def]
 have d:e 1=j:=by
   fin_cases i <;> fin_cases j <;> simp_all [e,Equiv.swap_apply_def]
 apply H.z136 (S.z15b e)
 simpa only [π.z1cb,f,d] using c
end ζ
structure κ {V:Type*} [Â V] (G:Á V) (a:ℕ):Prop where
 order:Fintype.card V=3*a+1
 alpha:G.indepNum≤ a
 a_max:a≤3
 cycle:¬ À 4⊑G
 ᾧ:G.cliqueNum≤3
 ᾥ:∀ I,(𝒪 G) I → (𝒮 I) → 3*I.ncard+1≤(Ŵ G I).ncard
namespace κ
variable {V:Type*} [Â V] {G:Á V} {a:ℕ} (H:κ G a)
include H
lemma ᾷ (T:π G 3) {i j:Fin 3} (c:i≠j) :
   Disjoint (T.U i) (T.U j) ∧ ∀ u∈T.U i,∀ v∈T.U j,¬ G.Adj u v:=by
 rw [T.ὼ,T.ὼ]
 apply ᾔ (T.memQ i) (T.memQ j) (fun e => c (T.q.injective e))
 intro d g f
 apply Ῠ T.ᾧ (by omega) (by rw [T.z80]) H.cycle
 · rw [T.z80]
   omega
 · omega
lemma z30 (T:π G 3) (i:Fin 3):(T.U i).Nonempty:=by
 have c:=T.Ὴ H.ᾥ i
 exact (Ú).mp (by omega)
lemma z190 (T:π G 3): ∑ i,É G (T.U i)≤ a:=by
 classical
 have d:=𝓃 G T.U (fun _ _ hij => (H.ᾷ T hij).1)
   Finset.univ (fun _ _ _ _ hij => (H.ᾷ T hij).2)
 have c:=Ί (G:=G) (þ (⋃ i∈Finset.univ,T.U i))
 rw [Ἴ] at c
 exact d.trans (c.trans H.alpha)
lemma a_eq (T:π G 3):a=3:=by
 have c:=H.z190 T
 rw [ģ] at c
 have e:=φ (G:=G) (H.z30 T 0)
 have d:=φ (G:=G) (H.z30 T 1)
 have h2:=φ (G:=G) (H.z30 T 2)
 have:=H.a_max
 omega
lemma z1cd (T:π G 3) (i:Fin 3):(𝒬 G) (T.U i):=by
 have c:=H.z190 T
 rw [ģ] at c
 have e:=φ (G:=G) (H.z30 T 0)
 have d:=φ (G:=G) (H.z30 T 1)
 have h2:=φ (G:=G) (H.z30 T 2)
 have:=H.a_max
 apply ῒ
 fin_cases i <;> dsimp at * <;> omega
lemma z171 (T:π G 3) (i:Fin 3): 1≤(T.U i).ncard∧(T.U i).ncard≤2:=by
 have c:=(Ú).mpr (H.z30 T i)
 have d:=T.𝓑 H.ᾧ i (H.z1cd T i)
 omega
def W (T:π G 3):ᾋ V:=T.Qᶜ \ ⋃ i,T.U i
omit H in
omit H in
lemma z184 (_H:κ G a) (T:π G 3) {w:V}
   (c:w∈W T) (i:Fin 3):w∉T.U i :=
 fun d => c.2 (Set.mem_iUnion.mpr ⟨i,d⟩)
lemma z1b5 (T:π G 3) {w:V} (c:w∈W T) (i:Fin 3):¬ G.Adj w (T.q i) :=
 fun d => H.z184 T c i ⟨d.symm,c.1⟩
lemma z19e (T:π G 3) :
   (W T).ncard+((T.U 0).ncard+(T.U 1).ncard+(T.U 2).ncard)=7:=by
 classical
 have h:Pairwise (fun i j => Disjoint (T.U i) (T.U j)) :=
   fun _ _ hij => (H.ᾷ T hij).1
 have c:=𝒷 T.U h Finset.univ
 simp only [Finset.mem_univ,Set.iUnion_true] at c
 rw [ģ] at c
 have d:(⋃ i,T.U i)⊆T.Qᶜ:=by
   intro u e
   obtain ⟨i,hi⟩:=Set.mem_iUnion.mp e
   exact hi.2
 have g:=ð d
 have f:=í T.Q
 rw [T.z80,Ä,H.order,H.a_eq T] at f
 change (W T).ncard+(⋃ i,T.U i).ncard=_ at g
 omega
lemma z1b6 (T:π G 3):(W T).Nonempty:=by
 have c:=H.z19e T
 have e:=H.z171 T 0
 have d:=H.z171 T 1
 have h2:=H.z171 T 2
 exact (Ú).mp (by omega)
lemma z191 (T:π G 3) {w u v:V} (m:w∈W T) {i:Fin 3}
   (l:u∈T.U i) (j:v∈T.U i) (d:G.Adj w u) (c:G.Adj w v):u=v:=by
 by_contra e
 have f:=T.neQ m.1
 have h:=T.neQ l.2
 have g:=T.neQ j.2
 apply H.cycle
 apply ῖ [w,u,T.q i,v] (by simp)
 · simp [d.ne,c.ne,f,h,Ũ (g i),e]
 · simpa using ñ d (ñ l.1.symm j.1)
 · simpa using c.symm
lemma z16b {w u v z:V}
   (n:w≠u) (m:w≠v) (l:w≠z)
   (q:u≠v) (p:u≠z) (o:v≠z)
   (f:¬ G.Adj w u) (e:¬ G.Adj w v) (d:¬ G.Adj w z)
   (i:¬ G.Adj u v) (h:¬ G.Adj u z) (g:¬ G.Adj v z):ᾟ:=by
 have A:(𝒪 G) {w,u,v,z}:=by
   intro x s y r j c
   simp only [ï,î] at s r
   rcases s with rfl | rfl | rfl | rfl <;> rcases r with rfl | rfl | rfl | rfl <;>
     first | exact j rfl | exact f c | exact f c.symm |
       exact e c | exact e c.symm | exact d c | exact d c.symm |
       exact i c | exact i c.symm | exact h c | exact h c.symm |
       exact g c | exact g c.symm
 have B:({w,u,v,z}:ᾋ V).ncard=4:=by
   simp [n,m,l,q,p,o]
 have C:=(Ἣ A).trans H.alpha
 have:=H.a_max
 omega
lemma z172 (T:π G 3) {w u v:V} (h:w∈W T)
   {i j:Fin 3} (f:i≠j) (d:u∈T.U i) (c:v∈T.U j)
   (o:¬ G.Adj w u) (n:¬ G.Adj w v):ᾟ:=by
 obtain ⟨l,x,s⟩:∃ l:Fin 3,l≠i∧l≠j:=by
   fin_cases i <;> fin_cases j <;> decide
 have g:=(H.ᾷ T f).1
 have r:=T.neQ d.2
 have p:=T.neQ c.2
 apply H.z16b (w:=w) (u:=u) (v:=v) (z:=T.q l) (fun e => H.z184 T h i (e ▸ d))
   (fun e => H.z184 T h j (e ▸ c)) (T.neQ h.1 l)
   (fun e => Ġ.mp g d (e ▸ c)) (r l) (p l)
   o n (H.z1b5 T h l) ((H.ᾷ T f).2 u d v c)
 · intro m
   exact Ġ.mp (H.ᾷ T x).1 ⟨m.symm,d.2⟩ d
 · intro m
   exact Ġ.mp (H.ᾷ T s).1 ⟨m.symm,c.2⟩ c
lemma zd4 (T:π G 3) {w:V} (j:w∈W T) :
   ∃ h:Fin 3,∀ i,i≠h → ∀ u∈T.U i,G.Adj w u:=by
 classical
 by_cases c:∃ i:Fin 3,¬ ∀ u∈T.U i,G.Adj w u
 · obtain ⟨h,g⟩:=c
   push Not at g
   obtain ⟨v,l,d⟩:=g
   refine ⟨h,?_⟩
   intro i f u m
   by_contra e
   exact H.z172 T j f m l e d
 · push Not at c
   exact ⟨0,fun i _ => c i⟩
lemma zbd (T:π G 3) {w:V} (e:w∈W T) (i:Fin 3)
   (hi:∀ u∈T.U i,G.Adj w u):(T.U i).ncard=1:=by
 obtain ⟨u,c⟩:=H.z30 T i
 have f:T.U i={u}:=by
   apply Set.eq_singleton_iff_unique_mem.mpr
   refine ⟨c,?_⟩
   intro v d
   exact H.z191 T e d c (hi v d) (hi u c)
 simp [f]
lemma z166 (T:π G 3): 3≤(W T).ncard:=by
 obtain ⟨w,d⟩:=H.z1b6 T
 obtain ⟨h,f⟩:=H.zd4 T d
 have l:=H.z19e T
 have e:=(H.z171 T h).2
 have c:∀ i,i≠h → (T.U i).ncard=1:=by
   intro i hi
   exact H.zbd T d i (f i hi)
 fin_cases h
 · have g:=c 1 (by decide)
   have h2:=c 2 (by decide)
   dsimp at *
   omega
 · have j:=c 0 (by decide)
   have h2:=c 2 (by decide)
   dsimp at *
   omega
 · have j:=c 0 (by decide)
   have g:=c 1 (by decide)
   dsimp at *
   omega
lemma z196 {x y u v:V} (g:x≠y) (h:u≠v)
   (f:G.Adj x u) (e:G.Adj x v) (d:G.Adj y u) (c:G.Adj y v):ᾟ:=by
 apply H.cycle
 apply ῖ [x,u,y,v] (by simp)
 · simp [f.ne,e.ne,d.ne.symm,c.ne,g,h]
 · simpa using ñ f (ñ d.symm c)
 · simpa using e.symm
lemma contradiction (T:π G 3):ᾟ:=by
 classical
 let f:W T → Fin 3:=fun w => (H.zd4 T w.property).choose
 have g:∀ w:W T,∀ i,i≠f w → ∀ u∈T.U i,G.Adj w.val u :=
   fun w => (H.zd4 T w.property).choose_spec
 have d:ĉ f:=by
   intro w p q
   apply Ř
   by_contra x
   obtain ⟨i,j,z,hi,A⟩:∃ i j:Fin 3,i≠j∧i≠f w∧j≠f w:=by
     generalize f w=l
     fin_cases l <;> decide
   obtain ⟨u,s⟩:=H.z30 T i
   obtain ⟨v,r⟩:=H.z30 T j
   have y:u≠v:=fun q => Ġ.mp (H.ᾷ T z).1 s (q ▸ r)
   exact H.z196 x y (g w i hi u s) (g w j A v r)
     (g p i (q ▸ hi) u s) (g p j (q ▸ A) v r)
 have h:Fintype.card (W T)=(W T).ncard:=by
   rw [← Ä,Đ]
 have C:(W T).ncard≤3:=by
   have e:=ė f d
   simpa only [h,ù] using e
 have B:=H.z166 T
 have n:∀ i:Fin 3,∃ w:W T,f w≠i:=by
   intro i
   by_contra e
   push Not at e
   have o:Subsingleton (W T):=⟨fun w p => d ((e w).trans (e p).symm)⟩
   have m:=Fintype.card_le_one_iff_subsingleton.mpr o
   rw [h] at m
   omega
 have c:∀ i,(T.U i).ncard=1:=by
   intro i
   obtain ⟨w,D⟩:=n i
   exact H.zbd T w.property i (g w i D.symm)
 have I:=c 0
 have F:=c 1
 have h2:=c 2
 have E:=H.z19e T
 omega
end κ
lemma π.𝕍 [Â V]
   {t:ℕ} (d:t≤ G.cliqueNum):Nonempty (π G t):=by
 obtain ⟨f⟩:=(ᾃ G t).mpr d
 exact ⟨⟨f.toEmbedding,fun i j c => f.toHom.map_rel' (by simpa using c)⟩⟩
lemma Χ [Â V]
   {k a:ℕ} (n: 3≤ k) (p :k≤4) (o: 2≤ a) (f:a≤ k)
   (e:Fintype.card V=k*a+1) (hα:G.indepNum≤ a)
   (c:¬ À (k+1)⊑G)
   (d:∀ I,(𝒪 G) I → (𝒮 I) → 
     k*I.ncard+1≤(Ŵ G I).ncard):ᾟ:=by
 obtain ⟨m,l⟩:=ŕ n o f e hα c d
 have g: 3≤ G.cliqueNum:=(le_max_left _ _).trans m
 obtain ⟨T⟩:=π.𝕍 g
 interval_cases k
 · exact (show κ G a from ⟨e,hα,f,c,l,d⟩).contradiction T
 · have j:Fintype.card V≤17:=by omega
   by_cases i: 4≤ G.cliqueNum
   · obtain ⟨S⟩:=π.𝕍 i
     exact 𝔊 j c d S
   · exact (show ζ G from ⟨j,c,by omega,d⟩).contradiction T
lemma Ý.𝒞 {m n N:ℕ} (h:Ý m n N) [Â V] (g:N≤ Fintype.card V) (G:Á V) :
   À m⊑G∨(⊤ :Á (Fin n))⊑Gᶜ:=by
 classical
 obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin N) ≤
   Fintype.card V by simpa using g)
 let H:=G.comap f
 have i:H⊑G:=⟨⟨⟨f,fun {a b} c => c⟩,f.injective⟩⟩
 have e:Hᶜ⊑Gᶜ:=by
   refine ⟨⟨⟨f,fun {a b} c => ?_⟩,f.injective⟩⟩
   exact ⟨fun d => c.1 (f.injective d),c.2⟩
 rcases h H with ᾩ | z20
 · exact Ŭ (ᾩ.trans i)
 · exact ũ (z20.trans e)
def Ῑ (a k:ℕ):Á (Fin a × Fin k) where
 Adj u v:=u.1=v.1∧u.2≠v.2
 symm:=⟨fun _ _ h => ⟨h.1.symm,Ũ h.2⟩⟩
 loopless:=⟨fun _ h => h.2 rfl⟩
lemma 𝕺 {a k:ℕ} {u v:Fin a × Fin k}
   (p:(Ῑ a k).Walk u v):u.1=v.1:=by
 induction p with
 | nil => rfl
 | cons h p ih => exact h.1.trans ih
lemma 𝔹 {m a k:ℕ} (g: 0 < m) (l:k < m) :
   ¬ À m⊑Ῑ a k:=by
 rintro ⟨f⟩
 let x:Fin m:=⟨0,g⟩
 have c:∀ i:Fin m,(f x).1=(f i).1:=by
   intro i
   obtain ⟨p⟩:=SimpleGraph.cycleGraph_preconnected x i
   exact 𝕺 (p.map f.toHom)
 have d:ĉ (fun i:Fin m => (f i).2):=by
   intro i j e
   apply f.injective
   exact Prod.ext ((c i).symm.trans (c j)) e
 have h:=ė _ d
 simp only [ù] at h
 omega
lemma 𝖋 {n a k:ℕ} (m:a < n) :
   ¬ (⊤ :Á (Fin n))⊑(Ῑ a k)ᶜ:=by
 rintro ⟨f⟩
 have e:ĉ (fun i:Fin n => (f i).1):=by
   intro i j d
   by_contra c
   have g:=f.toHom.map_adj (show (⊤ :Á (Fin n)).Adj i j from c)
   apply g.2
   exact ⟨d,fun h => c (f.injective (Prod.ext d h))⟩
 have l:=ė _ e
 simp only [ù] at l
 omega
lemma 𝕼 {m n:ℕ} (e: 1≤ m) (d: 1≤ n) :
   ¬ Ý m n ((m - 1)*(n - 1)):=by
 intro h
 have c:=h.𝒞 (G:=Ῑ (n - 1) (m - 1)) (by
   simp only [Fintype.card_prod,ù]
   exact le_of_eq (Nat.mul_comm _ _))
 rcases c with hc | hk
 · exact 𝔹 (by omega) (by omega) hc
 · exact 𝖋 (by omega) hk
lemma Η {m n N:ℕ} (e: 1≤ m) (d: 1≤ n)
   (f:Ý m n N):(m - 1)*(n - 1)+1≤ N:=by
 by_contra c
 exact 𝕼 e d (f.mono (by omega))
lemma 𝔍 (k:ℕ):Ý (k+1) 1 1:=by
 intro G
 right
 refine ⟨⟨⟨id,?_⟩,Function.injective_id⟩⟩
 intro a b c
 exact Ċ (c (Subsingleton.elim a b))
lemma 𝔄 (k:ℕ):Ý (k+1) 2 (k+1):=by
 classical
 intro G
 by_cases c:(⊤ :Á (Fin 2))⊑Gᶜ
 · exact ũ c
 left
 have hi:=(𝒻 G 1).mp c
 have g:∀ a b,a≠b → G.Adj a b:=by
   intro a b d
   by_contra j
   have m:(𝒪 G) {a,b}:=by
     intro x i y h f e
     simp only [ï,î] at i h
     rcases i with rfl | rfl <;> rcases h with rfl | rfl
     · exact f rfl
     · exact j e
     · exact j e.symm
     · exact f rfl
   have l:=Ἣ m
   rw [š d] at l
   omega
 exact ⟨⟨⟨id,fun {a b} d => g a b d.ne⟩,Function.injective_id⟩⟩
lemma 𝔫 [Â V]
   {k b:ℕ} (d:Ý (k+1) (b+1) (k*b+1))
   (c:¬ À (k+1)⊑G) (hα:G.indepNum≤ b) :
   Fintype.card V≤ k*b:=by
 by_contra e
 rcases d.𝒞 (by omega) G with hc | hb
 · exact c hc
 · exact (𝒻 G b).mpr hα hb
lemma 𝔭 {k a:ℕ} (G:Á (Fin (k*a+1)))
   (c:¬ À (k+1)⊑G) (hα:G.indepNum≤ a)
   (f:∀ b < a,Ý (k+1) (b+1) (k*b+1))
   {I:ᾋ (Fin (k*a+1))} (o:(𝒪 G) I) (l:(𝒮 I)) :
   k*I.ncard+1≤(Ŵ G I).ncard:=by
 classical
 have q: 0 < I.ncard:=(Ú).mpr l
 have i:I.ncard≤ a:=(Ἣ o).trans hα
 let S:=(Ŵ G I)ᶜ
 have g:=f (a - I.ncard) (by omega)
 have e:=𝓊 o (þ I)
 rw [Ἴ] at e
 have hαS:((ὠ G) S).indepNum≤ a - I.ncard:=by
   have m:Set.univ \ Ŵ G I=S:=(Ő _).symm
   rw [m] at e
   change É G S≤ a - I.ncard
   omega
 have n:¬ À (k+1)⊑(ὠ G) S:=by
   intro j
   exact c (j.trans (Ā S).isContained)
 have j:=𝔫 g n hαS
 rw [← Ä,Đ] at j
 have d:=í (Ŵ G I)
 rw [Ä,ù] at d
 have p:k*(a - I.ncard)+k*I.ncard=k*a:=by
   rw [← Nat.mul_add,ć i]
 change S.ncard≤ k*(a - I.ncard) at j
 change (Ŵ G I).ncard+S.ncard=k*a+1 at d
 omega
lemma ź {k a₀:ℕ} (ha₀: 2≤ a₀) (ha₀k:a₀≤ k)
   (d:¬ Ý (k+1) (a₀+1) (k*a₀+1)) :
   ∃ a,2≤ a∧a≤ k ∧ ∃ G:Á (Fin (k*a+1)),
     (¬ À (k+1)⊑G)∧G.indepNum≤ a ∧
     ∀ I,(𝒪 G) I → (𝒮 I) → k*I.ncard+1≤(Ŵ G I).ncard:=by
 classical
 let A:ᾋ ℕ:={a | 2≤ a∧a≤ k ∧
   ¬ Ý (k+1) (a+1) (k*a+1)}
 have q:A.Nonempty:=⟨a₀,ha₀,ha₀k,d⟩
 let a:=sInf A
 have f:a∈A:=Nat.sInf_mem q
 obtain ⟨o,n,e⟩:=f
 have g:∀ b < a,Ý (k+1) (b+1) (k*b+1):=by
   intro b r
   rcases b with _ | b
   · simpa using 𝔍 k
   rcases b with _ | b
   · simpa using 𝔄 k
   by_contra j
   have m:b+2∈A:=⟨by omega,by omega,j⟩
   have:=Nat.sInf_le m
   change a≤ b+2 at this
   omega
 unfold Ý at e
 obtain ⟨G,j⟩:=not_forall.mp e
 obtain ⟨c,i⟩:=not_or.mp j
 have hα:=(𝒻 G a).mp i
 exact ⟨a,o,n,G,c,hα,
   fun I p l => 𝔭 G c hα g p l⟩
end
end ů
section

namespace ů
def 𝓌 (k t : ℕ) (D : ň (ň ℕ)) : Prop :=
  ∃ C : ᾴ, C.ᾯ k t (Õ D) (Ě D)
    (Ś D) (Ģ D) (Ō D) []
lemma 𝓌.impossible {V : Type*} [Â V] {G : Á V}
    {Q : ᾋ V} {k t : ℕ} {D : ň (ň ℕ)} (i : 𝓌 k t D)
    (H : Ζ G k t) (P : ß G Q) (h : P.ᾭ k)
    (d : (𝒬 G) Q) (f : Q.ncard = t)
    (c : 𝓓 (Ż Q) P.ᾠ D) : ᾟ := by
  obtain ⟨C,j⟩ := i
  obtain ⟨v,l⟩ := Set.nonempty_of_ncard_ne_zero (s := Q) (by have := H.ht; omega)
  obtain ⟨_,g,e,_⟩ := P.Ι c
  let O : Ÿ G Q k t (Ģ D) (Ō D) :=
    ⟨P,h,d,f,g.symm,e.symm⟩
  exact C.sound H O (P.ὖ d c v) (by constructor <;> simp) j
lemma Θ {V : Type*} [Â V] {G : Á V}
    {Q : ᾋ V} {k t : ℕ} (H : Ζ G k t) (r : (𝒬 G) Q)
    (f : Q.ncard = t)
    (c : ∀ D ∈ ῼ t (k-t) [], 𝓌 k t D) : ᾟ := by
  obtain ⟨P,s⟩ := ß.ς G Q (k := k) (by have := H.htk; omega)
  obtain ⟨R,D,i,l,n,q,p⟩ := P.ο
  have g := ß.optimal_of_same s q p
  obtain ⟨j,u,he',e⟩ := R.Ι i
  have d : Ģ D ≤ k-t := by
    have m := g.1
    rw [←u, f] at m
    omega
  have o := ἃ (j.trans f) d e l n (c := []) (fun A _ => le_of_not_gt (by intro h; cases h))
  exact (c D o).impossible H R g r f i
namespace ŷ
def mask (xs : ň ℕ) : ℕ := xs.foldl (fun m x => m ||| (1 <<< x)) 0
def ἳ (k t L e : ℕ) (C : ň (ň ℕ)) : ᾞ :=
  let A := C.flatten.length-t
  let N := t-C.length
  let v := t-(C.filter (fun c => c.length == 1)).length
  (A < k+1-t && (L < A || (L == A && N < e))) ||
  (k+1-t ≤ A && A ≤ k+1-v)
def Ρ {α β : Type} (f : α → Option β) : ň α → Option β
  | [] => none
  | x::xs => match f x with
    | some y => some y
    | none => Ρ f xs
def ῤ (E : ň (ℕ × ℕ)) (x : ℕ) : ň ℕ :=
  E.foldr (fun (a,b) s => if a == x then b::s else if b == x then a::s else s) []
def path (E : ň (ℕ × ℕ)) (c : ℕ) : ℕ → ℕ → ℕ → Option (ň ℕ)
  | 0, x, _ => if x == c then some [x] else none
  | fuel+1, x, used => if x == c then none else
      Ρ (fun y => if used.testBit y then none else
        (path E c fuel y (used ||| (1 <<< y))).map (x::·)) (ῤ E x)
inductive ύ where
  | ᾫ (options : ň (ℕ × ň ℕ))
  | ᾬ (i j d : ℕ) (reason next : ύ)
def ν (n z : ℕ) : ň ℕ := (List.range n).filter z.testBit
def Ᾱ (n z : ℕ) : Ì ℕ := (ν n z).toFinset
def Ŷ (k t n : ℕ) : Ἂ → ň ℕ → Ἂ
  | p, [] => p
  | p, z::zs =>
    let Z := Ᾱ n z
    let b := max p.size (k*p.𝓖+1+Z.card-n)
    let u := max p.𝓖 (1+(if t < b then 1 else 0)+(if max k (2*t) < b then 1 else 0))
    let u := if t ≤ p.size && n+t ≤ k+1+Z.card then max u 2 else u
    Ŷ k t n (.succ p Z b u) zs
def option (k t n : ℕ) (o : ℕ × ň ℕ) : ψ :=
  match o.2 with
  | [] => .ᾳ o.1
  | z::zs =>
    let Z := Ᾱ n z
    let b := k+1+Z.card-n
    .ball o.1 (Ŷ k t n (.zero Z b (if t ≤ b then 2 else 1)) zs)
abbrev ρ := ℕ × ℕ × ℕ
def key (i j d : ℕ) : ρ := (min i j,max i j,d)
def ἥ (n i : ℕ) : ℕ → ň ℕ → ň ρ
  | _, [] => []
  | r, z::zs => (ν n z).flatMap (fun j =>
      (if r == 0 then [0] else List.range' 1 r).map (fun d => key i j d)) ++
    ἥ n i (r+1) zs
def Ὰ (n : ℕ) (P : ň (ℕ × ň ℕ)) : ň ρ :=
  (P.flatMap (fun o => ἥ n o.1 0 o.2) ++ P.flatMap (fun a => P.flatMap (fun b =>
    if a.1 < b.1 then
      (if a.2.length+b.2.length == 0 then [0] else
        List.range' 1 (a.2.length+b.2.length)).map (fun d => key a.1 b.1 d)
    else [])))
end ŷ
end ů
end
section

namespace ů.Ź
structure ἀ where
  lo : ℕ
  len : ℕ 
  rev : ᾞ
  deriving DecidableEq
namespace ἀ
def hi (p : ἀ) := p.lo+p.len
def a (p : ἀ) := if p.rev then p.hi else p.lo
def b (p : ἀ) := if p.rev then p.lo else p.hi
def word (p : ἀ) := (2^p.len-1) <<< p.lo
def raw (p : ἀ) := List.range' p.lo (p.len+1)
def xs (p : ἀ) := if p.rev then p.raw.reverse else p.raw
@[simp] lemma size (p : ἀ) : p.xs.length = p.len+1 := by simp [xs,raw]; split <;> simp
@[simp] lemma mem {p : ἀ} {x : ℕ} : x ∈ p.xs ↔ p.lo ≤ x ∧ x ≤ p.hi := by
  simp only [xs]; split <;> simp [raw,hi] <;> omega
@[simp] lemma nodup (p : ἀ) : p.xs.Nodup := by unfold xs; split <;> simp [raw,List.nodup_range']
@[simp] lemma ᾤ (p : ἀ) : p.xs.head? = some p.a ∧ p.xs.getLast? = some p.b := by
  simp only [xs,a,b]; split <;> simp [raw, List.head?_range', List.getLast?_range',hi]
lemma bit {p : ἀ} {x : ℕ} (d : p.lo ≤ x) (c : x < p.hi) : p.word.testBit x := by
  simp [word,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,d,show x-p.lo<p.len by unfold hi at c; omega]
lemma chain {R : ℕ → ℕ → Prop} (d : ∀ ⦃a b⦄, R a b → R b a) (p : ἀ)
    (h : ∀ x, p.lo ≤ x → x < p.hi → R x (x+1)) : p.xs.IsChain R := by
  have f : ∀ s l, (∀ x, s ≤ x → x < s+l → R x (x+1)) → (List.range' s (l+1)).IsChain R := by
    intro s l
    induction l generalizing s with
    | zero => simp
    | succ l ih =>
      intro c
      rw [ĳ]; apply List.IsChain.cons
      · exact ih (s+1) (fun x h₁ h₂ => c x (by omega) (by omega))
      · intro y g; simp [ĳ] at g; subst y; exact c s (by omega) (by omega)
  have c := f _ _ h
  unfold xs; split
  · exact Ὄ.mpr (c.imp (fun _ _ e => d e))
  · exact c
end ἀ
def Ξ (n B : ℕ) (q : Ì ℕ) (E : ň (ℕ × ℕ)) :=
  ∀ x ∈ List.range n, B.testBit x = true → Ĵ E x (x+1) ∧ (x ∉ q ∨ x+1 ∉ q)
def ἷ (k t L e size f d : ℕ) : Prop :=
  let A := size-t
  let N := t-f
  let v := t-d
  (A < k+1-t ∧ (L < A ∨ (L=A ∧ N<e))) ∨ (k+1-t ≤ A ∧ A ≤ k+1-v)
instance {k t L e s c o} : Í (ἷ k t L e s c o) := by unfold ἷ; infer_instance
def ὄ (k t L e n B i j d : ℕ) (q : Ì ℕ) (u v : ἀ) (c : ň ἀ) :=
  let f := u::v::c
  u.a = i ∧ v.a = j ∧ (d≠0 ∨ i∉q ∨ j∉q) ∧
  (∀ p ∈ f, p.hi < n ∧ p.word &&& B = p.word ∧ p.b ∈ q) ∧
  (∀ p ∈ c, p.a ∈ q) ∧
  f.Pairwise (fun p r => p.hi < r.lo ∨ r.hi < p.lo) ∧
  (∀ x ∈ q, ∃ p ∈ f, p.lo ≤ x ∧ x ≤ p.hi) ∧
  ἷ k t L e ((f.map (fun p => p.len+1)).sum+d) (c.length+1) (c.countP (fun p => decide (p.len=0)))
lemma 𝓤 {d : ň ἀ} (h : d.Pairwise (fun p r => p.hi < r.lo ∨ r.hi < p.lo)) :
    (d.map ἀ.xs).flatten.Nodup := by
  induction d with
  | nil => simp
  | cons p d f =>
    obtain ⟨l,i⟩ := đ.mp h
    simp only [ã,Ç,Ħ,ἀ.nodup,true_and]
    refine ⟨f i, ?_⟩; intro x g y e n; subst y
    obtain ⟨c,m,e⟩ := į.mp e
    obtain ⟨r,j,rfl⟩ := Ň.mp m
    have := l r j; simp only [ἀ.mem] at g e; omega
lemma ᾜ (xs : ň ℕ) : xs.IsChain (Ĵ (ĵ xs)) := by
  induction xs using Š with
  | nil => simp
  | singleton => simp
  | cons_cons x y l _ ih =>
    rw [List.isChain_cons_cons]; constructor
    · exact Ŭ (𝓒 ..)
    · apply (ih y).imp; intro a b h; rcases h with h|h
      · exact Ŭ (Ď _ h)
      · exact ũ (Ď _ h)
lemma ᾛ (q : Ì ℕ) (i j : ℕ) (I : ň ℕ) (hi : ∀ x ∈ I, x ∉ q)
    (h : I ≠ [] ∨ i ∉ q ∨ j ∉ q) : (i :: I ++ [j]).IsChain (fun x y => x ∉ q ∨ y ∉ q) := by
  induction I generalizing i with
  | nil => simpa using h
  | cons a l c =>
    change (i :: a :: (l ++ [j])).IsChain _
    rw [List.isChain_cons_cons]
    exact ⟨ũ (hi a (by simp)), c a (fun x d => hi x (by simp [d])) (ũ (Ŭ (hi a (by simp))))⟩
lemma Ἦ {k t L e n B i j d q E u v r} (base : Ξ n B q E)
    (Ê : ∀ x ∈ q, x<n) (h : ὄ k t L e n B i j d q u v r) (M : ż) :
    ∃ C, (ᾴ.system C).ᾯ k t (n+d) q (Û n E i j d) L e M := by
  obtain ⟨hi,Ò,X,D,Ï,Z,À,Y⟩ := h
  let l := u::v::r
  let I := List.range' n d
  let F := Û n E i j d
  let pos := fun x y : ℕ => x ∉ q ∨ y ∉ q
  let J := u.xs.reverse ++ I ++ v.xs
  let g := r.map ἀ.xs
  have Å : u ∈ l := by simp [l]
  have Ä : v ∈ l := by simp [l]
  have m (p : ἀ) (s : p ∈ l) : p.xs.IsChain (Ĵ F) ∧ p.xs.IsChain pos := by
    have H (x) (N : p.lo≤x) (K : x<p.hi) := base x (Ľ.mpr (lt_trans K (D p s).1)) (by
      have := ὥ (fun w : ℕ => w.testBit x) (D p s).2.1
      simpa [Nat.testBit_and,p.bit N K] using this)
    constructor
    · apply p.chain (fun _ _ h => Or.symm h); intro x N K; rcases (H x N K).1 with h|h
      · exact Ŭ (Ĳ _ h)
      · exact ũ (Ĳ _ h)
    · exact p.chain (fun _ _ h => Or.symm h) (fun x N K => (H x N K).2)
  obtain ⟨Ö,É⟩ := List.head?_eq_some_iff.mp ((u.ᾤ.1).trans (ὥ some hi))
  obtain ⟨Õ,È⟩ := List.head?_eq_some_iff.mp ((v.ᾤ.1).trans (ὥ some Ò))
  have Â : (i :: I ++ [j]).IsChain (Ĵ F) := by
    apply (ᾜ (Ū n i j d)).imp; intro a b h; rcases h with h|h
    · exact Ŭ (Į _ h)
    · exact ũ (Į _ h)
  have Ë : (i :: I ++ [j]).IsChain pos := ᾛ _ _ _ _ (by
    intro x o Ð; have := Ê x Ð; have := (Ī.mp o).1; omega) (by
    rcases X with h|h; · left; intro Ì; have := ὥ List.length Ì; simp [I] at this; contradiction
    · exact ũ h)
  have Æ : J.IsChain (Ĵ F) ∧ J.IsChain pos := by
    obtain ⟨a,b⟩ := m u Å; obtain ⟨c,f⟩ := m v Ä
    rw [É] at a b; rw [È] at c f; unfold J; rw [É,È]
    exact ⟨Ţ (fun _ _ h => Or.symm h) a c Â,Ţ (fun _ _ h => Or.symm h) b f Ë⟩
  have Á (p : ἀ) : p.xs ≠ [] := by intro e; have := p.size; rw [e] at this; simp at this
  have Ô : 1 < J.length := by simp [J,I]; omega
  have S {x} (o : x ∈ (l.map ἀ.xs).flatten) : x<n := by
    obtain ⟨c,R,o⟩ := į.mp o; obtain ⟨p,s,rfl⟩ := Ň.mp R
    exact lt_of_le_of_lt (ἀ.mem.mp o).2 (D p s).1
  have z (x) : x ∈ (J::g).flatten ↔ x ∈ (l.map ἀ.xs).flatten ∨ x ∈ I := by
    simp only [J,g,l,ã,Ç,List.mem_append,Ą]; tauto
  refine ⟨J::g, ⟨?_,?_,?_,?_⟩,?_⟩
  · simp only [Ç,J]; apply δ
    · simpa [l,g,Ã] using 𝓤 Z
    · exact List.nodup_range'
    · intro x o Í; have := (Ī.mp o).1
      have := S (by simpa [l,g,Ã] using Í); omega
  · intro x o; rcases (z x).mp o with h|h
    · have := S h; omega
    · exact (Ī.mp h).2
  · intro c R; rcases ď.mp R with rfl|R
    · refine ⟨by intro h; rw [h] at Ô; contradiction,Æ.1,Æ.2,?_,?_⟩
      · simpa [J,Ã,List.head?_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr (Á u)),List.head?_reverse,u.ᾤ.2] using (D u Å).2.2
      · simpa [J,Ó _ (Á v),v.ᾤ.2] using (D v Ä).2.2
    · obtain ⟨p,s,rfl⟩ := Ň.mp R; have A : p ∈ l := by simp [l,s]
      exact ⟨Á p,(m p A).1,(m p A).2,by simpa [p.ᾤ.1] using Ï p s,by simpa [p.ᾤ.2] using (D p A).2.2⟩
  · intro x o; apply (z x).mpr; left; obtain ⟨p,s,o⟩ := À x o
    exact į.mpr ⟨p.xs,Ň.mpr ⟨p,s,rfl⟩,ἀ.mem.mpr o⟩
  · change ἷ k t L e _ _ _
    have Î : (J::g).flatten.length = ((l.map (fun p => p.len+1)).sum+d) := by
      simp [J,l,g,I,List.length_flatten,List.map_map,ħ]; omega
    have Ñ : ((J::g).filter (fun c => decide (c.length=1))).length = r.countP (fun p => decide (p.len=0)) := by
      rw [←è,ı]; simp [show J.length ≠ 1 by omega,g,List.countP_map,ħ]
    rw [Î,Ñ]; simpa [g,l] using Y
end ů.Ź
end
section

namespace ů.Ź.Α
def left (R x : ℕ) := (R <<< 1).testBit x
@[simp] lemma Ὢ (R) : left R 0 = false := by simp [left]
@[simp] lemma 𝓍 (R x) : left R (x+1) = R.testBit x := by simp [left]
def cnt (a l : ℕ) (f : ℕ → ᾞ) := ((List.range' a l).countP f)
lemma ἣ (a l m) (f : ℕ → ᾞ) : cnt a (l+m) f = cnt a l f + cnt (a+l) m f := by
  unfold cnt; rw [← List.range'_append,ě]; simp 
lemma ἵ {a l} {f : ℕ → ᾞ} (h : ∀ x, a ≤ x → x < a+l → f x) : cnt a l f = l := by
  have d : ∀ x ∈ List.range' a l, f x := fun x c => h x (Ī.mp c).1 (Ī.mp c).2
  simpa [cnt] using List.countP_eq_length.mpr d
lemma Ὦ {a l} {f : ℕ → ᾞ} (h : ∀ x, a ≤ x → x < a+l → f x = false) : cnt a l f = 0 := by
  apply List.countP_eq_zero.mpr; intro x c; simp [h x (Ī.mp c).1 (Ī.mp c).2]
def ι (p r : ἀ) := p.hi < r.lo ∨ r.hi < p.lo
structure ᾼ (orient : ℕ → ℕ → ᾞ) (a n R : ℕ) (A : ℕ → ᾞ) (p : ἀ) : Prop where
  low : a ≤ p.lo
  𝓟 : p.hi < n
  ᾲ : p.rev = orient p.lo p.hi
  first : left R p.lo = false
  last : R.testBit p.hi = false
  edge : ∀ x, p.lo ≤ x → x < p.hi → R.testBit x
  active : ∀ x, p.lo ≤ x → x ≤ p.hi → A x
def Ν (R : ℕ) (A : ℕ → ᾞ) (x : ℕ) := A x && !(left R x || R.testBit x)
structure ά (orient : ℕ → ℕ → ᾞ) (a n R : ℕ) (A : ℕ → ᾞ) (ps : ň ἀ) : Prop where
  ᾰ : ∀ p ∈ ps, ᾼ orient a n R A p
  𝓤 : ps.Pairwise ι
  ᾨ : ∀ x, a ≤ x → x < n → A x → ∃ p ∈ ps, p.lo ≤ x ∧ x ≤ p.hi
  ᾡ : (ps.map (fun p => p.len+1)).sum = cnt a (n-a) A
  edges : (ps.map ἀ.len).sum = cnt a (n-a) R.testBit
  ᾱ : ∀ T : ℕ → ᾞ, ps.countP (fun p => p.len == 0 && T p.lo) = cnt a (n-a) (fun x => Ν R A x && T x)
lemma partition (orient : ℕ → ℕ → ᾞ) {n R : ℕ} {A : ℕ → ᾞ} (l : ∀ x, left R x || R.testBit x → A x)
    (bound : ∀ x, R.testBit x → x+1<n) (a : ℕ) (m : left R a = false) :
    ∃ C, ά orient a n R A C := by
  classical
  by_cases N : a<n
  · have z : ∃ y, a ≤ y ∧ R.testBit y = false := ⟨n-1,by omega,by
      cases q : R.testBit (n-1) <;> simp_all; have := bound _ q; omega⟩
    let b := Nat.find z
    obtain ⟨F, v⟩ := ť z
    change a ≤ b at F; change R.testBit b = false at v
    have S:b<n := by have := Ŧ z (show a ≤ n-1 ∧ R.testBit (n-1) = false from ⟨by omega, by
                              cases q : R.testBit (n-1) <;> simp_all; have := bound _ q; omega⟩); dsimp [b]; omega
    have s (x) (i : a≤x) (o : x<b) : R.testBit x := by
      have := Nat.find_min z o; cases h : R.testBit x <;> simp_all
    obtain ⟨B,h⟩ := partition orient l bound (b+1) (by simpa using v)
    let p := ἀ.mk a (b-a) (orient a b)
    have L : p.hi=b := by simp [p,ἀ.hi]; omega
    have C : p.lo=a := rfl
    have c : p.len=b-a := rfl
    have d (f : ℕ → ᾞ) : cnt a (n-a) f = cnt a (b-a+1) f + cnt (b+1) (n-(b+1)) f := by
      rw [show n-a=b-a+1+(n-(b+1)) by omega,ἣ]; congr 2; omega
    have I : cnt a (b-a+1) R.testBit = b-a := by
      rw [ἣ,ἵ (fun x i o => s x i (by omega))]; simp [cnt,show a+(b-a)=b by omega,v]
    have extend (r) (j : r∈B) : ᾼ orient a n R A r :=
      {h.ᾰ r j with low := le_trans (by omega : a≤b+1) (h.ᾰ r j).low}
    by_cases g : A a
    · have active (x) (i : a≤x) (o : x≤b) : A x := by
        rcases eq_or_lt_of_le i with rfl|i; exact g
        apply l; cases x with
        | zero => omega
        | succ y => simp [s y (by omega) (by omega)]
      have K : ᾼ orient a n R A p := by
        constructor <;> simp only [C,L] <;> first | assumption | rfl
      refine ⟨p::B,?_,?_,?_,?_,?_,?_⟩
      · intro r j; rcases ď.mp j with rfl|j; exact K; exact extend r j
      · exact đ.mpr ⟨fun r j => Ŭ (by have := (h.ᾰ r j).low; omega),h.𝓤⟩
      · intro x i u w; by_cases o : x≤b
        · exact ⟨p,by simp,by omega,by omega⟩
        · obtain ⟨r,j,q⟩ := h.ᾨ x (by omega) u w; exact ⟨r,by simp [j],q⟩
      · rw [d,ἵ (fun x i o => active x i (by omega))]; simp [h.ᾡ,c]
      · rw [d,I]; simp [h.edges,c]
      · intro T; rw [d,ı,h.ᾱ]; by_cases D : a=b
        · cases ht : T a <;> simp [ht,←D,c,cnt,Ν,g,m,←D ▸ v,ŋ]
        · simp [c,show b-a≠0 by omega]; apply Ὦ
          intro x i o; by_cases M : x<b
          · simp [Ν,s x i M]
          · obtain ⟨y,rfl⟩ := 𝓈 (show x≠0 by omega)
            simp [Ν,s y (by omega) (by omega)]
    · have D:b=a := by by_contra q; exact g (l a (by simp [s a le_rfl (by omega)]))
      have E:b-a=0 := by omega
      refine ⟨B,extend,h.𝓤,?_,?_,?_,?_⟩
      · intro x i u w; apply h.ᾨ x _ u w; have J : x≠a := fun e => g (e ▸ w); omega
      · rw [d]; simpa [cnt,E,g] using h.ᾡ
      · rw [d,I]; simpa [E] using h.edges
      · intro T; rw [d]; simpa [cnt,E,Ν,g] using h.ᾱ T
  · refine ⟨[],by simp,by simp,?_,?_,?_,?_⟩
    · intro x i u; omega
    all_goals simp [cnt,show n-a=0 by omega]
termination_by n-a
decreasing_by omega
end ů.Ź.Α
end
section

namespace ů.Ź.Α
def P (i j : ℕ) := 2^i ||| 2^j
def U (R : ℕ) := R ||| (R <<< 1)
def two (R : ℕ) := R &&& (R <<< 1)
def active (Q R i j : ℕ) := Q ||| U R ||| P i j
def deg1 (R i j : ℕ) := (U R ^^^ two R) ^^^ P i j
def span (i j : ℕ) := (2^(j-i)-1) <<< i
def single (Q R i j : ℕ) := Q ^^^ (Q &&& (U R ||| P i j))
def pop : ℕ → ℕ → ℕ
  | 0,_ => 0
  | l+1,z => (if z.testBit 0 then 1 else 0) + pop l (z >>> 1)
lemma pop_eq (n z) : pop n z = cnt 0 n z.testBit := by
  induction n generalizing z with
  | zero => simp [pop,cnt]
  | succ n ih =>
    rw [pop,ih]; unfold cnt; rw [ĳ,ı]; simp only [Nat.zero_add]
    have c := List.map_add_range' (a:=1) 0 n 1
    simp only [ĕ] at c
    rw [←c,List.countP_map,show (z >>> 1).testBit = (fun x => z.testBit (1+x)) by funext; exact Nat.testBit_shiftRight _]; simp only [ħ]; split <;> omega
def wordOK (k t L e n B Q i j d R : ℕ) : ᾞ :=
  let V := pop n (active Q R i j) + d
  decide (i<j ∧ j<n ∧ R < 2^(n-1) ∧ R &&& B = R ∧ P i j &&& two R = 0 ∧
    span i j &&& R ≠ span i j ∧ deg1 R i j &&& Q = deg1 R i j ∧
    (d≠0 ∨ Q.testBit i = false ∨ Q.testBit j = false) ∧
    ἷ k t L e V (V-pop n R-d-1) (pop n (single Q R i j)))
lemma ᾇ {i j x} (c : i<j) : (span i j).testBit x ↔ i≤x ∧ x<j := by
  simp [span,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]; omega
lemma subset_bit {a b : ℕ} (h : a &&& b = a) {x} (c : a.testBit x):b.testBit x := by
  have := ὥ (fun z : ℕ => z.testBit x) h; simpa [Nat.testBit_and,c] using this
lemma ὺ (i j x : ℕ) : (P i j).testBit x = decide (x=i ∨ x=j) := by
  simp [P,Nat.testBit_or,Nat.testBit_two_pow,eq_comm]
lemma ᾗ (p : ἀ) (x : ℕ) : p.word.testBit x ↔ p.lo ≤ x ∧ x<p.hi := by
  simp [ἀ.word,ἀ.hi,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]; omega
end ů.Ź.Α
end
section

namespace ů.Ź.Α
set_option maxHeartbeats 800000 in
lemma sound {k t L e n B Q i j d R : ℕ} {q : Ì ℕ} {E : ň (ℕ × ℕ)}
    (base : Ξ n B q E) (å : ∀ x ∈ q, x<n) (mask : ∀ x, Q.testBit x ↔ x∈q)
    (ð : wordOK k t L e n B Q i j d R) (M : ż) :
    ∃ C, (ᾴ.system C).ᾯ k t (n+d) q (Û n E i j d) L e M := by
  classical
  obtain ⟨ò,ñ,ö,Ù,Z,Þ,Ú,pos,à⟩ := ὦ ð
  let A := (active Q R i j).testBit
  let F := fun (_ b : ℕ) => decide (b=i ∨ b=j)
  have Ë (x) : A x = (Q.testBit x || (R.testBit x || left R x) || decide (x=i ∨ x=j)) := by
    simp [A,active,U,left,Nat.testBit_or,ὺ]
  have ë (x) (h : x=i ∨ x=j) : A x := by simp [Ë,h]
  have bound (x) (X : R.testBit x) : x+1<n := by
    have := Nat.ge_two_pow_of_testBit X; by_contra S
    have : 2^(n-1) ≤ 2^x := Ĝ (by decide) (by omega); omega
  obtain ⟨Ç,S⟩ := partition F (R:=R) (A:=A) (by intro x; rw [Ë]; cases R.testBit x <;> cases left R x <;> simp) bound 0 (Ὢ R)
  have À (x) (h : x=i ∨ x=j) (l : left R x) (r : R.testBit x) : ᾟ := by
    have := ὥ (fun z : ℕ => z.testBit x) Z
    change (R <<< 1).testBit x = true at l
    simp only [Nat.testBit_and,ὺ,two,h,decide_true,r,l,Bool.and_self,Nat.zero_testBit] at this; contradiction
  have Å (p : ἀ) (f : p∈Ç) (x) (h : x=i ∨ x=j) (Ñ : p.lo ≤ x) (Ã : x ≤ p.hi) : x=p.lo ∨ x=p.hi := by
    by_contra! bad
    have Ê := (S.ᾰ p f).edge
    cases x with
    | zero => omega
    | succ y => exact À _ h (by simpa using Ê y (by omega) (by omega)) (Ê _ Ñ (by omega))
  have m (p : ἀ) (f : p∈Ç) (a : p.lo ≤ i) (b : j ≤ p.hi) : ᾟ := by
    apply Þ; apply Nat.eq_of_testBit_eq; intro x; rw [Nat.testBit_and]
    cases h : (span i j).testBit x with
    | false => simp
    | true => have := (ᾇ ò).mp h; simp [(S.ᾰ p f).edge x (by omega) (by omega)]
  obtain ⟨u,Õ,Ò,æ⟩ := S.ᾨ i (by omega) (by omega) (ë _ (Ŭ rfl))
  obtain ⟨v,è,ä,Ó⟩ := S.ᾨ j (by omega) ñ (ë _ (ũ rfl))
  have î : v≠u := fun Ø => m u Õ Ò (Ø ▸ Ó)
  let N := (Ç.erase u).erase v
  have c : Ç.Perm (u::v::N) := (Ü Õ).trans ((Ü ((List.mem_erase_of_ne î).mpr è)).cons u)
  have 𝓤 := (c.pairwise_iff (R:=ι) (fun h => Or.symm h)).mp S.𝓤
  have á (r) (Ã : r∈N) : ι u r ∧ ι v r :=
    ⟨(đ.mp 𝓤).1 _ (by simp [Ã]), (đ.mp (đ.mp 𝓤).2).1 _ Ã⟩
  have s (r) (Ã : r∈N) (x) (Ñ : r.lo ≤ x) (é : x ≤ r.hi) : ¬(x=i ∨ x=j) := by
    obtain ⟨h₁,h₂⟩ := á r Ã; unfold ι at h₁ h₂; omega
  have choose (p : ἀ) (f : p∈Ç) (x) (X : x=i ∨ x=j) (Ñ : p.lo≤x) (é : x≤p.hi) : p.a=x ∧ (p.len=0 ∨ ¬(p.b=i ∨ p.b=j)) := by
    have z := Å p f x X Ñ é
    have ù : p.lo>i ∨ p.hi<j := by by_contra! bad; exact m p f bad.1 bad.2
    have â := (S.ᾰ p f).ᾲ
    simp only [ἀ.a,ἀ.b,â,F]; unfold ἀ.hi at *; split <;> simp only [Ï] at * <;> omega
  have D := choose u Õ i (Ŭ rfl) Ò æ
  have w := choose v è j (ũ rfl) ä Ó
  have o (p : ἀ) (f : p∈Ç) (x) (X : x=p.lo ∨ x=p.hi) (H : p.len=0 ∨ ¬(x=i ∨ x=j)) : x∈q := by
    apply (mask x).mp
    obtain ⟨_,_,_,É,È,edge,ã⟩ := S.ᾰ p f
    have hi : p.hi=p.lo+p.len := rfl
    have J := ã x (by omega) (by omega)
    rw [Ë] at J
    have I := @subset_bit _ _ Ú x
    simp only [deg1,U,two,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,ὺ] at I
    change (((R.testBit x || left R x) ^^ (R.testBit x && left R x)) ^^ decide (x=i ∨ x=j)) = true → _ at I
    have Ð : (left R x = false ∨ R.testBit x = false) := by rcases X with rfl|rfl; exact Ŭ É; exact ũ È
    have Á : p.len ≠ 0 → (left R x || R.testBit x) = true := by
      intro ø; rcases X with rfl|rfl
      · simp [edge _ le_rfl (by omega)]
      · obtain ⟨y,ó⟩ := 𝓈 (show p.hi≠0 by omega)
        simp [ó,edge y (by omega) (by omega)]
    by_cases ê : p.len=0
    · have ì : x=p.lo := by omega
      have í : x=p.hi := by omega
      rw [←ì] at É; rw [←í] at È
      cases h : decide (x=i ∨ x=j) <;> simp only [É,È,h,Bool.or_false,Bool.or_true,Bool.and_false,Bool.false_xor] at J I <;> tauto
    · have Ý := H.resolve_left ê
      have ô := Á ê
      cases l : left R x <;> cases r : R.testBit x <;> simp [l,r,Ý] at Ð ô I ⊢ <;> assumption
  have ᾤ (p : ἀ) : (p.a=p.lo ∨ p.a=p.hi) ∧ (p.b=p.lo ∨ p.b=p.hi) := by cases h : p.rev <;> simp [ἀ.a,ἀ.b,h]
  have Î (r) (Ã : r∈N) : r∈Ç := c.mem_iff.mpr (by simp [Ã])
  have õ (p) (f : p ∈ u::v::N) : p.b ∈ q := by
    apply o p (c.mem_iff.mpr f) p.b (ᾤ p).2
    rcases ď.mp f with rfl|f; exact D.2
    rcases ď.mp f with rfl|Ã; exact w.2
    exact ũ (s p Ã _ (by have := (ᾤ p).2; unfold ἀ.hi at *; omega) (by have := (ᾤ p).2; unfold ἀ.hi at *; omega))
  have Ä (l : ň ἀ) : (l.map (fun p => p.len+1)).sum = (l.map ἀ.len).sum + l.length := by
    induction l with | nil => simp | cons a l ih => simp [ih]; omega
  have Í := (c.map (fun p => p.len+1)).sum_eq.symm.trans S.ᾡ
  have Y : ((u::v::N).map (fun p => p.len+1)).sum = pop n (active Q R i j) := by simpa [pop_eq,A] using Í
  have Â : ((u::v::N).map ἀ.len).sum = pop n R := by simpa [pop_eq] using (c.map ἀ.len).sum_eq.symm.trans S.edges
  let T := fun x : ℕ => !decide (x=i ∨ x=j)
  let g := fun p : ἀ => (p.len == 0 && T p.lo)
  have K (p : ἀ) (x) (X : x=i ∨ x=j) (h₁ : p.lo≤x) (h₂ : x≤p.hi) : g p = false := by
    by_cases ç : p.len=0
    · have Ø : p.lo=x := by unfold ἀ.hi at h₂; omega
      simp [g,T,ç,Ø]; tauto
    · simp [g,ç]
  have ᾱ := (c.countP_eq g).symm.trans (S.ᾱ T)
  change (u::v::N).countP g = _ at ᾱ
  simp only [ı,K u i (Ŭ rfl) Ò æ,K v j (ũ rfl) ä Ó,Bool.false_eq_true,if_false,Nat.sub_zero,ĕ] at ᾱ
  have ï : N.countP (fun p => decide (p.len=0)) = pop n (single Q R i j) := by
    rw [pop_eq]; trans N.countP g
    · apply List.countP_congr; intro p f; have h := s p f p.lo le_rfl (by unfold ἀ.hi; omega); simp [g,T]; tauto
    · rw [ᾱ]; apply List.countP_congr; intro x _
      simp only [Ν,T,single,Nat.testBit_xor,Nat.testBit_and,U,Nat.testBit_or,ὺ,Ë]
      change ((_ && !(left R x || R.testBit x)) && !decide (x=i ∨ x=j)) = true ↔ (Q.testBit x ^^ (Q.testBit x && ((R.testBit x || left R x) || decide (x=i ∨ x=j)))) = true
      cases Q.testBit x <;> cases left R x <;> cases R.testBit x <;> cases decide (x=i ∨ x=j) <;> decide
  apply Ἦ base å (u:=u) (v:=v) (r:=N) _ M
  refine ⟨D.1,w.1,?_,?_,?_,𝓤,?_,?_⟩
  · rcases pos with h|h|h; exact Ŭ h
    · exact ũ (Ŭ (fun Ö => by simpa [h] using (mask i).mpr Ö))
    · exact ũ (ũ (fun Ö => by simpa [h] using (mask j).mpr Ö))
  · intro p f; have Æ := S.ᾰ p (c.mem_iff.mpr f)
    refine ⟨Æ.𝓟,?_,õ p f⟩; apply Nat.eq_of_testBit_eq; intro x; rw [Nat.testBit_and]
    cases h : p.word.testBit x with
    | false => simp
    | true => obtain ⟨a,b⟩ := (ᾗ p x).mp h; simp [subset_bit Ù (Æ.edge x a b)]
  · intro p f; apply o p (Î p f) p.a (ᾤ p).1; right
    apply s p f <;> have := (ᾤ p).1 <;> unfold ἀ.hi at * <;> omega
  · intro x X; obtain ⟨p,f,X⟩ := S.ᾨ x (by omega) (å x X) (by simp [Ë,(mask x).mpr X]); exact ⟨p,c.mem_iff.mp f,X⟩
  · rw [Y,ï]; have Ê := Ä (u::v::N); rw [Y,Â] at Ê; simp only [Ô] at Ê
    rwa [show pop n (active Q R i j) + d - pop n R - d - 1 = N.length+1 by omega] at à
end ů.Ź.Α
end
section

namespace ů.Ź
abbrev ὰ := ℕ × ℕ × ℕ × ℕ
def 𝔻 (c : ň ὰ) (M : ż) := c.foldl (fun m (i,j,d,_) => (i,j,d)::m) M
end ů.Ź
end
section

namespace ů.Ź.Α
lemma fill {k t L e n B Q : ℕ} {q : Ì ℕ} {E : ň (ℕ × ℕ)} (base : Ξ n B q E) (m : ∀ x ∈ q, x<n)
    (mask : ∀ x, Q.testBit x ↔ x∈q) (f : ň ὰ) (M : ż)
    (h : f.all (fun (i,j,d,R) => wordOK k t L e n B Q i j d R))
    (last : ∃ C : ᾴ, C.ᾯ k t n q E L e (𝔻 f M)) :
    ∃ C : ᾴ, C.ᾯ k t n q E L e M := by
  induction f generalizing M with
  | nil => exact last
  | cons w f ih =>
    obtain ⟨i,j,d,R⟩ := w
    simp only [List.all_cons,Ù] at h
    obtain ⟨g,l⟩ := h
    change wordOK k t L e n B Q i j d R = true at g
    obtain ⟨C,p⟩ := sound base m mask g M
    obtain ⟨N,o⟩ := ih _ l last
    have c := ὦ g
    exact ⟨.ᾬ i j d (.system C) N, lt_trans c.1 c.2.1,c.2.1,p,o⟩
end ů.Ź.Α
end
section

namespace ů.Ź
def Ε (B : ℕ) (q : Ì ℕ) (E : ň (ℕ × ℕ)) (n : ℕ) :=
  Ξ n B q E ∧ B < 2^n
lemma extend {n B q E i j d} (h : Ε B q E n) : Ε B q (Û n E i j d) (n+d) := by
  constructor
  · intro x m f
    have e : x < n := by
      by_contra! hh
      have l : B < 2^x := ᾂ h.2 (Ĝ (by decide) hh)
      simp [Nat.testBit_lt_two_pow l] at f
    obtain ⟨c,g⟩ := h.1 x (Ľ.mpr e) f
    refine ⟨?_,g⟩
    rcases c with c|c
    · exact Ŭ (Ĳ _ c)
    · exact ũ (Ĳ _ c)
  · exact ᾂ h.2 (Ĝ (by decide) (Nat.le_add_right ..))
end ů.Ź
end
section

namespace ů.Ź.Δ
open ů.ŷ
abbrev ἓ := ℕ × ň ℕ
abbrev ᾈ := ℕ → ℕ → ℕ
def ἒ (A : ᾈ) (M : ż) := ∀ i d j, (A i d).testBit j → Ē M i j d
def subset (A : ᾈ) (i c hi z : ℕ) := (List.range' c (hi+1-c)).all (fun d => z &&& A i d == z)
lemma Ἀ {A : ᾈ} {i c hi z d j : ℕ} (h : subset A i c hi z) (g : c ≤ d) (f : d ≤ hi) (e : z.testBit j) : (A i d).testBit j := by
  apply Α.subset_bit _ e
  apply beq_iff_eq.mp (List.all_eq_true.mp h d _)
  apply List.mem_range'.mpr; exact ⟨d-c,by omega,by omega⟩
def 𝓎 (A : ᾈ) (i r z : ℕ) := !z.testBit i && subset A i (min 1 r) r z
lemma ἢ {A M n i r z} (f : ἒ A M) (h : 𝓎 A i r z) : Ť n M i (min 1 r) r (Ᾱ n z) := by
  simp only [𝓎,Ù,Ņ] at h
  have mem {j} (c : j ∈ Ᾱ n z) : j<n ∧ z.testBit j := by simpa [Ᾱ,ν] using c
  refine ⟨fun j c => ⟨(mem c).1,?_⟩,fun j c d e => f _ _ _ (Ἀ h.2 (ľ.mp e).1 (ľ.mp e).2 (mem c).2)⟩
  rintro rfl
  exact (by simpa [h.1] using (mem c).2 : ᾟ)
def Ὥ (A : ᾈ) (i : ℕ) : ℕ → ň ℕ → ᾞ
 | _,[] => true
 | r,z::zs => 𝓎 A i r z && Ὥ A i (r+1) zs
lemma ὑ {A M k t n i} (e : ἒ A M) (p : Ἂ) (c : ň ℕ) (d : p.ᾯ k t n M i) (h : Ὥ A i (p.𝓕+1) c) (f : 1 ≤ p.𝓖) : (Ŷ k t n p c).ᾯ k t n M i := by
  induction c generalizing p with
  | nil => exact d
  | cons z c ih =>
    simp only [Ὥ,Ù] at h
    unfold Ŷ; apply ih
    · refine ⟨d,?_,?_⟩
      · simpa using (ἢ (n:=n) e h.1)
      · split_ifs <;> simp_all <;> omega
    · exact h.2
    · simp only [Ἂ.𝓖]; split_ifs <;> omega
lemma ἴ (k t n) (p : Ἂ) (c : ň ℕ) : (Ŷ k t n p c).𝓕 = p.𝓕 + c.length := by
  induction c generalizing p with
  | nil => simp [Ŷ]
  | cons z c ih => rw [Ŷ,ih]; simp [Ἂ.𝓕]; omega
lemma fields (k t n) (o : ἓ) : (option k t n o).base = o.1 ∧ (option k t n o).ᾪ = o.2.length := by
  obtain ⟨i,_|⟨z,c⟩⟩ := o <;> simp [option,ψ.base,ψ.ᾪ,ἴ,Ἂ.𝓕]
def η (k n : ℕ) (A : ᾈ) (o : ἓ) := decide (o.1<n ∧ o.2.length ≤ 3) && Ὥ A o.1 0 o.2 && match o.2 with
 | [] => true
 | z::_ => decide (n < k+1+(Ᾱ n z).card)
lemma ὁ {A M k t n} (c : ἒ A M) (o : ἓ) (h : η k n A o) : (option k t n o).ᾯ k t n M := by
  obtain ⟨i,_|⟨z,d⟩⟩ := o
  · simpa [η,option,ψ.ᾯ,Ὥ] using h
  simp only [η,Ô,Ὥ,Ù,Ï] at h
  refine ⟨h.1.1.1,?_,ὑ c _ d ?_ h.1.2.2 ?_⟩
  · rw [ἴ]; simp only [Ἂ.𝓕]; omega
  · refine ⟨ἢ c h.1.2.1,?_⟩; split_ifs <;> omega
  · simp [Ἂ.𝓖]; split <;> omega
end ů.Ź.Δ
end
section

namespace ů.Ź.Δ
open ů.ŷ
def ῢ (r : ℕ) : ň ἓ → ℕ
 | [] => 0
 | o::os => (if o.2.length = r then 2^o.1 else 0) ||| ῢ r os
lemma Ὣ {o : ἓ} {os} (h : o ∈ os) : (ῢ o.2.length os).testBit o.1 := by
  induction os with
  | nil => simp at h
  | cons a as ih => rcases ď.mp h with rfl|h
                    · simp [ῢ]
                    · simp [ῢ,ih h]
def cross (A : ᾈ) (o : ἓ) (c : ň ἓ) := (List.range 4).all fun r =>
 let z := ῢ r c
 let m := o.2.length + r
 !z.testBit o.1 && subset A o.1 (min 1 m) m z
lemma ὂ {A M k t n} (f : ἒ A M) {o b : ἓ} {os} (h : cross A o os) (i:b ∈ os) (l:b.2.length ≤ 3) : (option k t n o).ᾮ M (option k t n b) := by
  have c := List.all_eq_true.mp h b.2.length (Ľ.mpr (by omega))
  simp only [Ù,Ņ] at c
  have bit := Ὣ i
  simp only [ψ.ᾮ,(fields k t n o).1,(fields k t n b).1,(fields k t n o).2,(fields k t n b).2]
  refine ⟨fun j => ?_,?_⟩
  · rw [j] at c; simp [bit] at c
  · split <;> rename_i e
    · exact f _ _ _ (Ἀ c.2 (by omega) (by omega) bit)
    · intro d g; have := ľ.mp g
      exact f _ _ _ (Ἀ c.2 (by omega) (by omega) bit)
lemma ὃ {M a b} (h : ψ.ᾮ M a b) : ψ.ᾮ M b a := by
  unfold ψ.ᾮ at *; rw [ŋ]; refine ⟨Ũ h.1,?_⟩
  have H := h.2; split at H <;> rename_i e <;> simp only [e,ő,ite_false]
  · exact H.symm
  · exact fun d c => (H d c).symm
def ἂ (k n : ℕ) (A : ᾈ) : ň ἓ → ᾞ
 | [] => true
 | o::os => η k n A o && cross A o os && ἂ k n A os
abbrev γ (k t n : ℕ) (os : ň ἓ) := os.map (option k t n)
def total (k t n : ℕ) (c : ň ἓ) := (c.map fun o => (option k t n o).𝓖).sum
lemma Ὅ {A M k t n} (g : ἒ A M) (d : ň ἓ) (h : ἂ k n A d) :
 (∀ b ∈ d, b.2.length ≤ 3) ∧
 (∀ b ∈ γ k t n d, b.ᾯ k t n M) ∧
 (∀ a ∈ γ k t n d, ∀ b ∈ γ k t n d, a ≠ b → a.ᾮ M b) ∧
 (∑ b ∈ (γ k t n d).toFinset, b.𝓖) = total k t n d := by
 induction d with
 | nil => simp [γ,total]
 | cons o d ih =>
   simp only [ἂ,Ù] at h
   obtain ⟨m,valid,i,q⟩ := ih h.2
   have c (b) (l:b ∈ γ k t n d) : (option k t n o).ᾮ M b := by
     obtain ⟨b,f,rfl⟩ := Ň.mp l; exact ὂ g h.1.2 f (m b f)
   have j : option k t n o ∉ (γ k t n d).toFinset := by
     intro r; exact (c _ (ĩ.mp r)).1 rfl
   have p := h.1.1; unfold η at p
   simp only [Ù,Ï] at p
   refine ⟨List.forall_mem_cons.mpr ⟨p.1.1.2,m⟩,List.forall_mem_cons.mpr ⟨ὁ g o h.1.1,valid⟩,?_,?_⟩
   · intro a g b l e; rcases ď.mp g with rfl|g <;> rcases ď.mp l with rfl|l
     · exact Ċ (e rfl)
     · exact c _ l
     · exact ὃ (c _ g)
     · exact i _ g _ l e
   · simpa only [γ,ã,List.toFinset_cons,Ł j,total,ī,add_right_inj] using ὥ ((option k t n o).𝓖 + ·) q
def check (k t n : ℕ) (A : ᾈ) (c : ň ἓ) := ἂ k n A c && decide (k < total k t n c)
lemma ᾫ {A M k t n os} (d : ἒ A M) (h : check k t n A os) : Ĩ k t n M (γ k t n os).toFinset := by
 simp only [check,Ù,Ï] at h
 obtain ⟨_,v,p,w⟩ := Ὅ (t:=t) d os h.1
 exact ⟨fun b c => v b (ĩ.mp c),fun a d b c => p a (ĩ.mp d) b (ĩ.mp c),w.symm ▸ h.2⟩
end ů.Ź.Δ
end
section

namespace ů.Ź.Δ


def off (i d : ℕ) := i*256+d*32
def avail (z : ℕ) : ᾈ := fun i d => if d<8 then (z >>> off i d) &&& (2^32-1) else 0
def add (z i j d : ℕ) := if i<32 ∧ j<32 ∧ d<8 then z ||| 2^(off i d + j) ||| 2^(off j d+i) else z
lemma ἦ {z i j d} : (avail z i d).testBit j ↔ d<8 ∧ j<32 ∧ z.testBit (off i d+j) := by
 have mask : (4294967295 : ℕ).testBit j = decide (j<32) := Nat.testBit_two_pow_sub_one 32 j
 unfold avail; split <;> simp_all [Nat.testBit_shiftRight,Nat.testBit_and,and_comm]
lemma ὴ {z M} (h : ἒ (avail z) M) (i j d) : ἒ (avail (add z i j d)) ((i,j,d)::M) := by
 intro a c b e; obtain ⟨l,m,e⟩ := ἦ.mp e
 have f (g : z.testBit (off a c + b)) : Ē ((i,j,d)::M) a b c := by
   rcases h _ _ _ (ἦ.mpr ⟨l,m,g⟩) with hh|hh
   · exact Ŭ (Ď _ hh)
   · exact ũ (Ď _ hh)
 unfold add at e; split at e
 · rename_i bounds; simp only [Nat.testBit_or,ò,Nat.testBit_two_pow,Ï] at e
   rcases e with ((hh|hh)|hh)
   · exact f hh
   · unfold off at hh; have : a=i := by omega
     have : c=d := by omega
     have:b=j := by omega
     subst_vars; exact Ŭ (𝓒 ..)
   · unfold off at hh; have : a=j := by omega
     have : c=d := by omega
     have:b=i := by omega
     subst_vars; exact ũ (𝓒 ..)
 · exact f e
def push (c : ň ὰ) (z : ℕ) := c.foldl (fun v (i,j,d,_) => add v i j d) z
lemma Ό (c : ň ὰ) (z M) (h : ἒ (avail z) M) : ἒ (avail (push c z)) (𝔻 c M) := by
 induction c generalizing z M with
 | nil => exact h
 | cons w c ih => obtain ⟨i,j,d,R⟩ := w; exact ih _ _ (ὴ h i j d)
end ů.Ź.Δ
end
section

namespace ů.Ź.Α
def Τ (b : ℕ) := (95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224 >>> (4*b)) % 16
lemma ἅ : ∀ b : Fin 256, Τ b.val = pop 8 b.val:=by decide +kernel
lemma low (z : ℕ):Τ (z%256) = pop 8 z := by
  rw [ἅ ⟨z%256,Nat.mod_lt _ (by decide)⟩]
  change pop 8 (z % 2^8) = pop 8 z
  simp only [pop,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]; norm_num
lemma ᾄ (k n z : ℕ) : pop (k+n) z = pop k z + pop n (z >>> k) := by
  induction k generalizing z with
  | zero => simp [pop]
  | succ k ih => rw [Nat.succ_add,pop,pop,ih,Nat.add_assoc]; congr 2; rw [←Nat.shiftRight_add,ŋ 1]
lemma ᾘ (r z : ℕ) (c : r < 8):Τ (z % 2^r) = pop r z := by
  rw [ἅ ⟨z % 2^r, ᾂ (Nat.mod_lt _ (Nat.two_pow_pos _)) (show 2^r ≤ 2^8 from Ĝ (by decide) (by omega))⟩]
  change pop 8 (z % 2^r) = pop r z
  interval_cases r <;> simp only [pop,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow] <;> norm_num

def Ῐ (r : ℕ) : ℕ → ℕ → ℕ
 | 0,z => Τ (z % 2^r)
 | k+1,z => Τ (z%256) + Ῐ r k (z>>>8)
lemma Ὧ (r k z : ℕ) (c : r<8) : Ῐ r k z = pop (8*k+r) z := by
  induction k generalizing z with
  | zero => simp [Ῐ,ᾘ _ _ c]
  | succ k ih => rw [show 8*(k+1)+r = 8+(8*k+r) by omega, ᾄ, Ῐ, low, ih]
def Ὤ (n z : ℕ) := Ῐ (n%8) (n/8) z
lemma ῳ (n z : ℕ) : Ὤ n z = pop n z := by
  unfold Ὤ; rw [Ὧ _ _ _ (Nat.mod_lt _ (by decide))]; congr 1; omega
end ů.Ź.Α

namespace ů.Ź.Δ
open ů.ŷ

lemma ἡ (n z : ℕ) : (Ᾱ n z).card = Α.Ὤ n z := by
 unfold Ᾱ ν
 rw [Ë ((List.nodup_range).filter _),Α.ῳ,Α.pop_eq]
 simp [Α.cnt,è,List.range_eq_range']

def ὀ (k t n size w : ℕ) : ň ℕ → ℕ
 | [] => w
 | z::zs =>
   let c := Α.Ὤ n z
   let b := max size (k*w+1+c-n)
   let u := max w (1+(if t<b then 1 else 0)+(if max k (2*t)<b then 1 else 0))
   let u := if t ≤ size && n+t ≤ k+1+c then max u 2 else u
   ὀ k t n b u zs

lemma ῲ (k t n : ℕ) (p : Ἂ) (c : ň ℕ) :
 (Ŷ k t n p c).𝓖 = ὀ k t n p.size p.𝓖 c := by
 induction c generalizing p with
 | nil => rfl
 | cons z c ih => rw [Ŷ,ih,ὀ]; simp [Ἂ.size,Ἂ.𝓖,ἡ]

def 𝓖 (k t n : ℕ) (o : ἓ) := match o.2 with
 | [] => 1
 | z::zs => let b := k+1+Α.Ὤ n z-n; ὀ k t n b (if t ≤ b then 2 else 1) zs

lemma Ὡ (k t n) (o : ἓ) : (option k t n o).𝓖 = 𝓖 k t n o := by
 obtain ⟨i,_|⟨z,c⟩⟩ := o
 · rfl
 · simp only [𝓖,option,ψ.𝓖]; rw [ῲ]; simp [Ἂ.size,Ἂ.𝓖,ἡ]

def ἠ (k n : ℕ) (A : ᾈ) (o : ἓ) := decide (o.1<n ∧ o.2.length ≤ 3) && Ὥ A o.1 0 o.2 && match o.2 with
 | [] => true
 | z::_ => decide (n < k+1+Α.Ὤ n z)
def Ἄ (k n : ℕ) (A : ᾈ) : ň ἓ → ᾞ
 | [] => true
 | o::os => ἠ k n A o && cross A o os && Ἄ k n A os

lemma ᾅ (k n A os) : ἂ k n A os = Ἄ k n A os := by
 induction os with
 | nil => rfl
 | cons o os ih => obtain ⟨i,_|⟨z,c⟩⟩ := o <;> simp [ἂ,Ἄ,η,ἠ,ἡ,ih]

def ὲ (k t n : ℕ) (A : ᾈ) (c : ň ἓ) := Ἄ k n A c && decide (k < (c.map (𝓖 k t n)).sum)
lemma ῴ {A M k t n os} (c : ἒ A M) (h : ὲ k t n A os) : Ĩ k t n M (γ k t n os).toFinset := by
 apply ᾫ c
 simpa only [ὲ,check,total,ᾅ,Ὡ] using h

end ů.Ź.Δ
end
section

namespace ů.Ź
inductive σ where
 | group (ws : ň ℕ) (next : σ)
 | split (i j d : ℕ) (reason next : σ)
 | pack (os : ň Δ.ἓ)
 | direct (c : ᾴ)
namespace RC


def ῡ (c : ℕ) : ň ὰ :=
 let i := c % 32
 let j := (c >>> 5) % 32
 let f := (c >>> 10) % 8
 let e := (c >>> 13) % 8 + 1
 let R := c >>> 16
 (List.range' f e).map (fun d => (i,j,d,R))
open Α in
def ω (k t L e n B Q i j R g f : ℕ) :=
 let v := Ὤ n (active Q R i j)
 let s := Ὤ n (single Q R i j)
 let c := v - Ὤ n R - 1
 decide (i<j ∧ j<n ∧ R < 2^(n-1) ∧ R &&& B = R ∧ P i j &&& two R = 0 ∧
    span i j &&& R ≠ span i j ∧ deg1 R i j &&& Q = deg1 R i j) &&
 (List.range' g f).all (fun d => decide ((d≠0 ∨ Q.testBit i = false ∨ Q.testBit j = false) ∧ ἷ k t L e (v+d) c s))
lemma Ἑ {k t L e n B Q i j R lo len d} (h : ω k t L e n B Q i j R lo len) (l : d ∈ List.range' lo len) : Α.wordOK k t L e n B Q i j d R := by
 simp only [ω,Α.ῳ,Ù,Ï] at h
 obtain ⟨⟨a,b,c,f,g,m,q⟩,h⟩ := h
 obtain ⟨p,v⟩ := ὦ (List.all_eq_true.mp h d l)
 apply decide_eq_true; refine ⟨a,b,c,f,g,m,q,p,?_⟩
 convert v using 1; congr 1; omega
def ό (k t L e n B Q c : ℕ) := ω k t L e n B Q (c%32) ((c>>>5)%32) (c>>>16) ((c>>>10)%8) ((c>>>13)%8+1)
lemma ὓ {k t L e n B Q} (g : ň ℕ) (h : g.all (ό k t L e n B Q)) :
 (g.flatMap ῡ).all (fun (i,j,d,R) => Α.wordOK k t L e n B Q i j d R) := by
 apply List.all_eq_true.mpr; intro w f
 obtain ⟨c,m,f⟩ := List.mem_flatMap.mp f
 obtain ⟨d,l,rfl⟩ := Ň.mp f
 exact Ἑ (List.all_eq_true.mp h c m) l
def check (k t L e B Q : ℕ) (q : Ì ℕ) : σ → ℕ → ℕ → ℕ → ᾞ
  | .group ws N, n, bits, z => ws.all (ό k t L e n B Q) && check k t L e B Q q N n bits (Δ.push (ws.flatMap ῡ) z)
  | .pack os,n,_,z => Δ.ὲ k t n (Δ.avail z) os
  | .direct C,n,bits,_ => match C with
    | .system S => Ŗ n q bits S && decide (ū k t L e S)
    | .cycle S => ŗ n k bits S
    | _ => false
  | .split i j d R N, n, bits,z => i<n && j<n &&
      check k t L e B Q q R (n+d) (bits ||| Ἃ (ĵ (Ū n i j d))) z &&
      check k t L e B Q q N n bits (Δ.add z i j d)
lemma sound {k t L e B Q q} (T : σ) {n E z M} (b : Ε B q E n) (c : ∀ x ∈ q, x<n)
    (mask : ∀ x, Q.testBit x ↔ x∈q) (f : Δ.ἒ (Δ.avail z) M) (h : check k t L e B Q q T n (Ἃ E) z) :
    ∃ C : ᾴ, C.ᾯ k t n q E L e M := by
  induction T generalizing n E z M with
  | pack os => exact ⟨.ᾫ _, Δ.ῴ f h⟩
  | direct C => cases C with
    | system S => simp only [check, Ù, Ï] at h; exact ⟨.system S, (𝕵 n q E S).mp h.1, h.2⟩
    | cycle S => exact ⟨.cycle S, (𝕶 n k E S).mp h⟩
    | _ => simp [check] at h
  | group ws N ih =>
    simp only [check,Ù] at h
    obtain ⟨o,g⟩ := h
    exact Α.fill b.1 c mask (ws.flatMap ῡ) M (ὓ ws o) (ih b c (Δ.Ό (ws.flatMap ῡ) z M f) g)
  | split i j d R N ir it =>
    simp only [check,Ù,Ï] at h
    obtain ⟨⟨⟨hi,s⟩,hr⟩,g⟩ := h
    rw [← Ž, ← Û] at hr
    obtain ⟨r,l⟩ := ir (extend b) (fun x m => by have := c x m; omega) f hr
    obtain ⟨v,p⟩ := it b c (Δ.ὴ f i j d) g
    exact ⟨.ᾬ i j d r v,hi,s,l,p⟩
end RC
end ů.Ź
end
section

namespace ů.ŷ
end ů.ŷ
end

namespace ů.Ź
open ů.ŷ
def cnt (z : ℕ) := ((((z - ((z >>> 1) &&& 1431655765)) &&& 858993459) + (((z - ((z >>> 1) &&& 1431655765)) >>> 2) &&& 858993459)))
def pc (z : ℕ) := let a := cnt z; ((((a+(a>>>4)) &&& 252645135)*16843009) >>> 24) % 256
def ῂ (n B d : ℕ) :=
  let (r,w) := (List.range n).foldl (fun (r,w) x =>
    let c := !B.testBit x || d.testBit x
    let r := if c && w != 0 then w::r else r
    let w := if c then 0 else w
    (r, if B.testBit x then w ||| (1 <<< x) else w)) (([],0) : ň ℕ × ℕ)
  if w==0 then r else w::r
def ῃ : ň ℕ → ň ℕ
  | [] => [0]
  | x::xs => let c := ῃ xs; c ++ c.map (fun s => s ||| x)
def Ὲ (B Q i j : ℕ) (d : ň ℕ) :=
  let p := (1 <<< i) ||| (1 <<< j)
  let c := (1 <<< (j-i))-1
  (ῃ d).filterMap fun s =>
    let R := B-s
    let U := R ||| (R <<< 1); let two := R &&& (R <<< 1)
    if two &&& p != 0 || ((R >>> i) &&& c) == c || ((U ^^^ two ^^^ p) &&& Q) != (U ^^^ two ^^^ p) then none else
    let V := pc (Q ||| U ||| p)
    some (R,V,V-pc R-1,pc (Q-(Q &&& (U ||| p))))
def sk (k t L e n B Q i j : ℕ) (h : ň ℕ) : ň ὰ × ň ρ :=
  let p := (1 <<< i) ||| (1 <<< j)
  let g := Ὲ B Q i j (ῂ n B (Q ||| p))
  h.foldr (fun d (rs,fs) =>
    let f := if d == 0 && Q.testBit i && Q.testBit j then none else g.find? (fun (_,V,c,o) =>
      let A := V+d-t
      (A < k+1-t && (L<A || (A==L && t-c<e))) || (k+1-t ≤ A && A ≤ k+1-(t-o)))
    match f with
    | none => (rs,(i,j,d)::fs)
    | some (r,_) => ((i,j,d,r)::rs,fs)) ([],[])
def Ή (P : ň (ℕ × ℕ × ℕ)) (x : ℕ) : ň (ℕ × ℕ) :=
  P.filterMap fun (a,b,k) => if a == x then some (b,k) else if b == x then some (a,k) else none
def ὐ : ℕ → ň (ℕ × ℕ) → ň (ℕ × ℕ × ℕ)
  | _, [] => []
  | i, (a,b)::xs => (a,b,i) :: ὐ (i+1) xs
def ῌ (A : Array (ň (ℕ × ℕ))) (node : ℕ → ᾞ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,m => m
  | f+1,cur,prev,m => if node cur then m else
    match (A[cur]?.getD []).find? (fun (_,k) => k != prev) with
    | some (z,k) => ῌ A node f z k (m ||| (1 <<< k))
    | none => m
def ῑ : ℕ → ň ℕ → ň ℕ
  | 0, _ => [0]
  | _+1, [] => []
  | r+1, x::xs => (ῑ r xs).map (· ||| x) ++ ῑ (r+1) xs
def ἤ (A : Array (ň (ℕ × ℕ))) (K : ℕ) : ℕ → ℕ → ℕ → ň ℕ
  | 0,cur,_ => [cur]
  | f+1,cur,prev => match (A[cur]?.getD []).find? (fun (_,k) => k != prev && K.testBit k) with
    | none => [cur]
    | some (z,k) => cur :: ἤ A K f z k
def Ῥ (k t L e N : ℕ) (q : ň ℕ) (F : ň (ℕ × ℕ)) : Option (ň (ň ℕ)) :=
  let f := mask q
  let P := ὐ 0 (F.filter fun (a,b) => !(f.testBit a && f.testBit b))
  let A := ((List.range N).map (Ή P)).toArray
  let node := fun x => f.testBit x || (A[x]?.getD []).length != 2
  let ῂ := ((List.range N).flatMap fun x => if node x then (A[x]?.getD []).map (fun (y,k) => ῌ A node N y k (1 <<< k)) else []).foldl (fun s m => if s.contains m then s else s ++ [m]) []
  let all := 2^P.length - 1
  let g := fun (i : ℕ) =>
    let K := all ^^^ i
    let d := fun x => ((A[x]?.getD []).filter fun (_,k) => K.testBit k).length
    if !(List.range N).all (fun x => d x ≤ 2 && (d x != 1 || f.testBit x)) then none else
    let C := (q.filter fun s => d s ≤ 1).filterMap fun s =>
      let c := ἤ A K N s (2^60)
      if s ≤ c.getLast?.getD s then some c else none
    let h := ((List.range N).filter fun x => d x != 0 || f.testBit x).length
    if C.flatten.length == h && ἳ k t L e C then some C else none
  Ρ (fun r => Ρ g (ῑ r ῂ)) [0,1,2,3]
def ᾝ (k t L e n : ℕ) (q : ň ℕ) (E : ň (ℕ × ℕ)) (i j d : ℕ) : ᾴ :=
  match Ῥ k t L e (n+d) q (Û n E i j d) with
  | some C => .system C
  | none => .cycle ((if d ≤ k && k - d ≤ 7 then path E j (k-d) i (1 <<< i) else none).getD [] ++ (List.range' n d).reverse)
def make (k t L e n₀ B Q : ℕ) (q : ň ℕ) : ύ → ℕ → ň (ℕ × ℕ) → ň ρ → σ
  | .ᾬ i j d R N,n,E,M => .split i j d (make k t L e n₀ B Q q R (n+d) (Û n E i j d) M) (make k t L e n₀ B Q q N n E (key i j d :: M))
  | .ᾫ os,n,E,M =>
    let c := ((Ὰ n os).filter (fun x => !M.contains x)).foldl (fun (s : ň (ℕ × ℕ × ň ℕ)) (i,j,d) =>
      if s.any (fun (a,b,_) => a==i && b==j) then
        s.map (fun (a,b,ds) => if a==i && b==j then (a,b,if ds.contains d then ds else d::ds) else (a,b,ds))
      else (i,j,[d])::s) []
    let (ws,fs) := c.foldr (fun (i,j,ds) (rs,fs) =>
      let ds := [0,1,2,3,4,5,6].filter ds.contains
      let (r,f) := if j < n then sk k t L e n B Q i j ds else ([],ds.map (i,j,·))
      (r++rs,f++fs)) (([],[]) : ň ὰ × ň ρ)
    let pk := ws.foldl (fun (a : ň (ℕ × ℕ × ℕ × ℕ × ℕ)) (i,j,d,R) =>
      if a.any (fun (x,y,lo,ln,r) => x==i && y==j && r==R && lo+ln==d) then
        a.map (fun (x,y,lo,ln,r) => if x==i && y==j && r==R && lo+ln==d then (x,y,lo,ln+1,r) else (x,y,lo,ln,r))
      else (i,j,d,1,R)::a) []
    .group (pk.map (fun (i,j,lo,ln,R) => i+32*j+1024*lo+8192*(ln-1)+65536*R)) (fs.foldr (fun (i,j,d) h => .split i j d (.direct (ᾝ k t L e n q E i j d)) h) (.pack os))
def 𝓰 (b : ℕ) : ň (ň ℕ) → ℕ
  | [] => 0
  | A::D => (((1 <<< (Ο A - 1)) - 1) <<< b) ||| 𝓰 (b + Ο A) D
def 𝓵 (D : ň (ň ℕ)) (Q : ℕ) := let m := 𝓰 0 D; m ^^^ (m &&& (Q &&& (Q >>> 1)))
lemma 𝓸 (s : ň ℕ) (a y : ℕ) : (s.foldl (fun m x => m ||| (1 <<< x)) a).testBit y = (a.testBit y || decide (y ∈ s)) := by
  induction s generalizing a with
  | nil => simp
  | cons x s h =>
    rw [List.foldl_cons, h, Nat.testBit_lor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases e : y = x
    · subst e; simp
    · simp [e, Ne.symm e]
lemma 𝓹 (D : ň (ň ℕ)) (y : ℕ) : (mask (Č 0 D)).testBit y ↔ y ∈ Ě D := by simp [mask, 𝓸, Ě]
lemma 𝔁 (b L x : ℕ) (p : b ≤ x) (q : x + 1 < b + L) : (x, x + 1) ∈ ĵ (List.range' b L) := by
  induction L generalizing b with
  | zero => omega
  | succ m h =>
    cases m with
    | zero => omega
    | succ m =>
      rw [List.range'_succ, List.range'_succ]; simp only [ĵ, List.mem_cons]
      by_cases e : x = b
      · left; subst e; rfl
      · right; rw [← List.range'_succ]; exact h (b + 1) (by omega) (by omega)
lemma 𝔂 (b : ℕ) (D : ň (ň ℕ)) : (∀ x, (𝓰 b D).testBit x = true → (x, x + 1) ∈ (Ἐ b D).flatMap ĵ) ∧ 𝓰 b D < 2 ^ (b + Õ D) := by
  induction D generalizing b with
  | nil => simp [𝓰]
  | cons A D h =>
    obtain ⟨p, q⟩ := h (b + Ο A)
    have c : (((1 <<< (Ο A - 1)) - 1) <<< b) < 2 ^ (b + (Ο A + Õ D)) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
      calc (2^(Ο A - 1) - 1) * 2^b < 2^(Ο A - 1) * 2^b := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.two_pow_pos _)
        _ = 2^(Ο A - 1 + b) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2^(b + (Ο A + Õ D)) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨fun x g => ?_, Nat.or_lt_two_pow c (by rwa [Nat.add_assoc] at q)⟩
    simp only [𝓰, Nat.testBit_lor, Bool.or_eq_true] at g
    simp only [Ἐ, List.flatMap_cons, List.mem_append]
    rcases g with g | g
    · left; rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at g; exact 𝔁 b (Ο A) x g.1 (by omega)
    · right; exact p x g
lemma 𝔅 (D : ň (ň ℕ)) : Ε (𝓵 D (mask (Č 0 D))) (Ě D) (Ś D) (Õ D) := by
  obtain ⟨p, q⟩ := 𝔂 0 D; rw [Nat.zero_add] at q
  refine ⟨fun x _ g => ?_, Nat.xor_lt_two_pow q (Nat.and_comm _ _ ▸ Nat.and_lt_two_pow _ q)⟩
  simp only [𝓵, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight] at g
  have m : (𝓰 0 D).testBit x = true := by cases e : (𝓰 0 D).testBit x <;> simp [e] at g ⊢
  have f : ¬((mask (Č 0 D)).testBit x = true ∧ (mask (Č 0 D)).testBit (x + 1) = true) := by rintro ⟨a, b⟩; rw [Nat.add_comm 1 x] at g; simp [m, a, b] at g
  refine ⟨Or.inl (List.mem_append_left _ (p x m)), ?_⟩
  rw [← 𝓹, ← 𝓹]
  by_cases a : (mask (Č 0 D)).testBit x = true
  · right; exact fun b => f ⟨a, b⟩
  · left; exact a
open Lean in
def ᾆ : ᾴ → Expr
  | .system c => mkApp (mkConst ``ᾴ.system) (toExpr c)
  | .cycle c => mkApp (mkConst ``ᾴ.cycle) (toExpr c)
  | _ => mkApp (mkConst ``ᾴ.cycle) (toExpr ([] : ň ℕ))
open Lean in
def ἁ : σ → Expr
  | .direct c => mkApp (mkConst ``σ.direct) (ᾆ c)
  | .pack os => mkApp (mkConst ``σ.pack) (toExpr (show ň (ℕ × ň ℕ) from os))
  | .group w n => mkApp2 (mkConst ``σ.group) (toExpr w) (ἁ n)
  | .split i j d r n => mkApp5 (mkConst ``σ.split) (toExpr i) (toExpr j) (toExpr d) (ἁ r) (ἁ n)
instance : Lean.ToExpr σ := ⟨ἁ, Lean.mkConst ``σ⟩
abbrev Φ := ň (ň ℕ) × σ
def 𝕪 (k t : ℕ) (x : Φ) :=
  let D := x.1; let Q := mask (Č 0 D); let n := Õ D; let B := 𝓵 D Q
  match x.2 with
  | .group ws (.pack os) => ws.all (RC.ό k t (Ģ D) (Ō D) n B Q) && Δ.ὲ k t n (Δ.avail (Δ.push (ws.flatMap RC.ῡ) 0)) os
  | T => RC.check k t (Ģ D) (Ō D) B Q (Ě D) T n (Ἃ (Ś D)) 0
lemma Ἇ {k t x} (H : 𝕪 k t x) : 𝓌 k t x.1 := by
  have c : RC.check k t (Ģ x.1) (Ō x.1) (𝓵 x.1 (mask (Č 0 x.1))) (mask (Č 0 x.1)) (Ě x.1) x.2 (Õ x.1) (Ἃ (Ś x.1)) 0 = true := by
    cases e : x.2 with
    | group ws N => cases N with
      | pack os => simpa only [𝕪, e, RC.check] using H
      | _ => simpa only [𝕪, e] using H
    | _ => simpa only [𝕪, e] using H
  exact RC.sound x.2 (𝔅 x.1) (fun i g => by simpa using (𝔵 (ĩ.mp g)).2) (𝓹 x.1) (by intro i d j h; simp [Δ.avail] at h) c
lemma 𝒜 {k t L e B Q q i j d R N n b z}
    (h : (decide (i<n) && decide (j<n)) = true)
    (r : RC.check k t L e B Q q R (n+d) (b ||| Ἃ (ĵ (Ū n i j d))) z)
    (m : RC.check k t L e B Q q N n b (Δ.add z i j d)) :
    RC.check k t L e B Q q (.split i j d R N) n b z := by
  simp only [RC.check, Ù] at *; exact ⟨⟨h,r⟩,m⟩
end ů.Ź
namespace ů.Ź
open ů.ŷ

def Ἔ (k t L e n B Q : ℕ) : Array ℕ :=
  let s (A : Array ℕ) (i j d : ℕ) :=
    let a := 8*i+d; let b := 8*j+d
    (A.set! a (A.getD a 0 ||| (1 <<< j))).set! b (A.getD b 0 ||| (1 <<< i))
  (List.range n).foldl (fun A i =>
    (List.range' (i+1) (n-i-1)).foldl (fun A j =>
      (sk k t L e n B Q i j [0,1,2,3,4,5,6]).1.foldl (fun A (a,b,d,_) => s A a b d) A) A) (Array.replicate (8*n) 0)
def ἧ (k t L e n : ℕ) (q : ň ℕ) (E : ň (ℕ × ℕ)) (A : Array ℕ) (ds : ň ℕ) : Array ℕ :=
  let A := if A.size < 8*n then A ++ Array.replicate (8*n - A.size) 0 else A
  ds.foldl (fun A d =>
    (List.range n).foldl (fun A i =>
      (List.range' (i+1) (n-i-1)).foldl (fun A j =>
        if (A.getD (8*i+d) 0).testBit j then A else
        if (Ῥ k t L e (n+d) q (Û n E i j d)).isSome || (d ≤ k && k - d ≤ 7 && k + 1 ≤ n + d && (path E j (k-d) i (1 <<< i)).isSome)
        then let a := 8*i+d; let b := 8*j+d
          (A.set! a (A.getD a 0 ||| (1 <<< j))).set! b (A.getD b 0 ||| (1 <<< i))
        else A) A) A) A
def Ἧ (n : ℕ) (A : Array ℕ) (i r : ℕ) : ℕ × ň ℕ :=
  let m := ((1 <<< n) - 1) ^^^ (1 <<< i)
  let a := A.getD (8*i) 0 &&& m; let b := A.getD (8*i+1) 0 &&& m; let c := b &&& A.getD (8*i+2) 0
  match r with | 0 => (i, []) | 1 => (i, [a]) | 2 => (i, [a, b]) | _ => (i, [a, b, c])
def ἱ (k t n : ℕ) (A : Array ℕ) (i : ℕ) : ň ℕ → ℕ → ň (ℕ × (ℕ × ň ℕ) × ℕ) → ň (ℕ × (ℕ × ň ℕ) × ℕ)
  | [], _, a => a
  | r::s, b, a =>
    let o := Ἧ n A i r
    if !(match o.2 with | [] => true | v::_ => decide (n < k + 1 + Α.Ὤ n v)) then ἱ k t n A i s b a else
    let w := Δ.𝓖 k t n o
    if w > b then ἱ k t n A i s w ((r, o, w)::a) else ἱ k t n A i s b a
def Ἱ (p : Array (ň (ℕ × (ℕ × ň ℕ) × ℕ))) (i : ℕ) : ň ℕ → ň ℕ
  | [] => [i]
  | x::s =>
    let a : ℕ := ((p.getD i []).head?.map (·.2.2)).getD 1
    let b : ℕ := ((p.getD x []).head?.map (·.2.2)).getD 1
    if a > b then i::x::s else x::Ἱ p i s
def ὅ (k n : ℕ) (p : Array (ň (ℕ × (ℕ × ň ℕ) × ℕ)))
    (g : Array (Array (ℕ × ℕ × ℕ × ℕ))) (q : Array ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ň (ℕ × ň ℕ))
  | 0, _, _, _, _, _, _ => none
  | f+1, x, c, a, b, d, e =>
    if c > k then some [] else if x ≥ n then none else
    let u := (List.range' x (n - x)).foldl (fun s j =>
      let v := q.getD j 0; let m := 1 <<< v
      let w : ℕ := (((p.getD v []).find? fun (r, _, _) =>
        ((if r == 0 then a else if r == 1 then b else if r == 2 then d else e) &&& m) != 0).map (·.2.2)).getD 0
      s + w) c
    if u ≤ k then none else
    let v := q.getD x 0; let m := 1 <<< v
    match Ρ (fun (r, o, w) =>
      if ((if r == 0 then a else if r == 1 then b else if r == 2 then d else e) &&& m) == 0 then none else
      let (i, j, l, h) := (g.getD v #[]).getD r (0, 0, 0, 0)
      (ὅ k n p g q f (x + 1) (c + w) (a &&& i) (b &&& j) (d &&& l) (e &&& h)).map (o :: ·)) (p.getD v []) with
    | some s => some s
    | none => ὅ k n p g q f (x + 1) c a b d e
def 𝒿 (k t n : ℕ) (A0 : Array ℕ) (o : ℕ × ň ℕ) : ℕ × ň ℕ :=
  let w := Δ.𝓖 k t n o; let i := o.1
  let ok (zs : ň ℕ) := (match zs with | [] => true | v::_ => decide (n < k + 1 + Α.Ὤ n v)) && decide (w ≤ Δ.𝓖 k t n (i, zs))
  let dr1 (b m : ℕ) (f : ℕ → ň ℕ) := (List.range n).foldl (fun c j =>
    if !c.testBit j || b.testBit j then c else let c' := c ^^^ (1 <<< j); if ok (f c') then c' else c) m
  let dr (b m : ℕ) (f : ℕ → ň ℕ) := dr1 0 (dr1 b m f) f
  match o.2 with
  | [] => o
  | [a] => (i, [dr (A0.getD (8*i) 0) a (fun x => [x])])
  | [a, b] =>
    let a' := dr (A0.getD (8*i) 0) a (fun x => [x, b])
    (i, [a', dr (A0.getD (8*i+1) 0) b (fun x => [a', x])])
  | [a, b, c] =>
    let a' := dr (A0.getD (8*i) 0) a (fun x => [x, b, c])
    let b' := dr (A0.getD (8*i+1) 0) b (fun x => [a', x, c])
    (i, [a', b', dr (A0.getD (8*i+1) 0 &&& A0.getD (8*i+2) 0) c (fun x => [a', b', x])])
  | _ => o
def Ὀ (k t n : ℕ) (A0 A : Array ℕ) : Option (ň (ℕ × ň ℕ)) :=
  let m := (1 <<< n) - 1
  let p := ((List.range n).map fun i => ἱ k t n A i [1,2,3] 0 [] ++ [(0, (i, []), 1)]).toArray
  let cm (i r s : ℕ) : ℕ :=
    (if r + s == 0 then A.getD (8*i) 0 else (List.range' 1 (r + s)).foldl (fun a d => a &&& A.getD (8*i+d) 0) m) &&& (m ^^^ (1 <<< i))
  let g := ((List.range n).map fun i => ((List.range 4).map fun r => (cm i r 0, cm i r 1, cm i r 2, cm i r 3)).toArray).toArray
  let q := ((List.range n).foldl (fun a i => Ἱ p i a) []).toArray
  (ὅ k n p g q (n + 1) 0 0 m m m m).map (·.map (𝒿 k t n A0))
def Ὼ : ň (ℕ × ℕ × ℕ) := [(53001,1,0x20),(53002,4,0x824210831),(63002,1,0x20),(63003,8,0x10831102310c02094e30),(64002,6,0x14c421043110030),(73003,5,0x309042094e30),(73004,10,0x1003019053904420c65290230),(73007,5,0x410c45090040),(74003,7,0x42104311424010030),(84003,3,0x3110030),(84004,9,0x26419053144419405090040),(84011,8,0x18c53108410c46014040),(85003,9,0x6414c52108511065014040),(94004,8,0x94451904419405090040),(94005,26,0x20e7518e8414c7294e5194052a18629d061904501d24298e62986601804190040),(94009,10,0x1905210861144709806094050),(94015,9,0x26418852184519806094050),(94023,5,0x319806014020),(95004,14,0x990641885210861144411c2601825014040),(105004,6,0x184511046014040),(105005,23,0x2539d0749ce729c67010a5110470100859906318852184519806094050),(105015,11,0x531885210861144801c26018050),(106004,11,0x2641906314c62148611466018050),(115005,10,0x948521c461944511c06094050),(115006,29,0x7414e95a1282a06801084110096208729886294852204719846194451200709806094050),(115011,13,0x6314c622047198461144801c26018050),(115015,3,0x24010030),(115020,13,0x53188522047198461144801c26018050),(115033,5,0x2701c0600c020),(115037,3,0x2300c020),(116005,18,0x248821ca6218852244811c66118451240801c26018050),(126006,21,0x6418c53248821ca6218852244811c66118451240801c26018050),(126015,14,0x94c53208521088114441240801825014040),(126037,15,0x25314c82148422045110431240801424010030),(136007,24,0x28c9320c7398c63288922087298862284912047198461280902007098060),(136013,5,0x902007018040),(136019,14,0x94c53208521088114441240801825014040),(136025,5,0x902007018030),(136044,8,0x10871104902007010030),(136052,15,0x25314c82148422045110431240801424010030),(157008,6,0x2c0a0240801c060),(157024,18,0x2c8a220872188522c4a120471184512c0a02007018050),(157070,7,0xb0280901825014040),(157074,36,0xad886ad4b5294851d4b4290941d264190b328c6314cb228862148422c4a118451106b02c0a01c2601825014040),(178098,7,0xd0300b02007018050)]
def Ὃ (k t L e n0 : ℕ) (A0 : Array ℕ) (q : ň ℕ) (E : ň (ℕ × ℕ)) : ℕ → ℕ → Array ℕ → ύ
  | 0, _, A => .ᾫ ((Ὀ k t n0 A0 A).getD [])
  | f+1, v, A =>
    let i := v % 16; let j := (v >>> 4) % 32; let d := (v >>> 9) % 2
    let n := n0 + d; let F := Û n0 E i j d
    let a := ἧ k t L e n q F A [0, 1, 2]
    let s := match Ὀ k t n A0 a with | some r => r | none => (Ὀ k t n A0 (ἧ k t L e n q F a [3, 4, 5, 6])).getD []
    let x := 8*i+d; let y := 8*j+d
    let A' := (A.set! x (A.getD x 0 ||| (1 <<< j))).set! y (A.getD y 0 ||| (1 <<< i))
    .ᾬ i j d (.ᾫ s) (Ὃ k t L e n0 A0 q E f (v >>> 10) A')
def ὡ (k t g : ℕ) (D : ň (ň ℕ)) : σ :=
  let q := Č 0 D; let Q := mask q; let n := Õ D; let E := Ś D; let B := 𝓵 D Q; let L := Ģ D; let e := Ō D
  let A0 := Ἔ k t L e n B Q
  let h := match Ὼ.find? (fun x => x.1 == k*10000+t*1000+g) with
    | some (_, l, v) => Ὃ k t L e n A0 q E l v (ἧ k t L e n q E A0 [0,1,2,3,4,5,6])
    | none => match Ὀ k t n A0 A0 with
      | some s => .ᾫ s
      | none =>
        let A1 := ἧ k t L e n q E A0 [0, 1, 2]
        match Ὀ k t n A0 A1 with
        | some s => .ᾫ s
        | none => .ᾫ ((Ὀ k t n A0 (ἧ k t L e n q E A1 [3, 4, 5, 6])).getD [])
  make k t L e n B Q q h n E []
end ů.Ź
namespace ů
open ů.ŷ ů.Ź
section
def ὢ (k t o n : ℕ) := (((ῼ t (k-t) []).drop o).take n).map fun D => (k, t, D)
def ᾙ (s : ň (ℕ × ℕ × ℕ × ℕ)) := s.flatMap fun (k, t, o, n) => ὢ k t o n
def ű (s : ň (ℕ × ℕ × ℕ × ℕ)) := s.flatMap fun (k, t, o, n) =>
  ((((ῼ t (k-t) []).drop o).take n).zip (List.range' o n)).map fun (D, i) => (k, t, D, ὡ k t i D)
def ŭ (a : ℕ × ℕ × Φ) := 𝕪 a.1 a.2.1 a.2.2
lemma 𝒟 {x : ℕ × ℕ × Φ} {xs : ň (ℕ × ℕ × Φ)} (a : ŭ x = true) (b : xs.all ŭ = true) : (x::xs).all ŭ = true := by simp [a, b]
def 𝒦 (a : ℕ × ℕ × Φ) := (a.1, a.2.1, a.2.2.1)
lemma ų (a : ň (ℕ × ℕ × Φ)) {b} (d : a.all ŭ = true) (c : b.all ŭ = true) : (a ++ b).all ŭ = true := by simp [d, c]
abbrev 𝔐 (s : ň (ℕ × ℕ × ℕ × ℕ)) (b : ň (ℕ × ℕ × Φ)) := b.all ŭ = true ∧ b.map 𝒦 = ᾙ s
def 𝔔 := [(6,3,3,1),(8,4,4,1),(8,5,3,1),(9,4,5,1),(9,4,15,1),(10,5,5,1),(10,6,4,1),(11,5,6,1),(11,5,20,1),(12,6,6,1),(12,6,37,1),(13,6,19,1),(13,6,52,1),(15,7,74,1)]
def 𝔠 := [(7,3,4,1),(8,4,11,1),(9,4,4,1),(9,4,9,1),(9,5,4,1),(10,5,15,1),(11,5,5,1),(11,5,11,1),(11,6,5,1),(12,6,15,1),(13,6,7,1),(13,6,44,1),(15,7,24,1)]
def 𝕀 := [(5,3,0,4),(5,4,0,2),(5,5,0,1),(6,3,0,3),(6,3,4,2),(6,4,0,5),(6,5,0,2),(6,6,0,1),(7,3,0,4),(7,3,5,4),(7,4,0,9),(7,5,0,5),(7,6,0,2),(7,7,0,1),(8,4,0,4),(8,4,5,6),(8,4,12,4),(8,5,0,3),(8,5,4,6),(8,6,0,5),(8,7,0,2),(8,8,0,1),(9,4,0,4),(9,4,6,3),(9,4,10,5),(9,4,16,9),(9,5,0,4),(9,5,5,15),(9,6,0,11),(9,7,0,5),(9,8,0,2),(9,9,0,1),(10,5,0,5),(10,5,6,9),(10,5,16,19),(10,6,0,4),(10,6,5,19),(10,7,0,11),(10,8,0,5),(10,9,0,2),(10,10,0,1),(11,5,0,5),(11,5,7,4),(11,5,12,8),(11,5,21,39),(11,6,0,5),(11,6,6,40),(11,7,0,25),(11,8,0,11),(11,9,0,5),(11,10,0,2),(11,11,0,1),(12,6,0,3)]
def 𝕁 := [(12,6,3,3),(12,6,7,8),(12,6,16,21),(12,6,38,49),(12,7,0,51),(12,8,0,26),(12,9,0,11),(12,10,0,5),(12,11,0,2),(12,12,0,1),(13,6,0,7),(13,6,8,11),(13,6,20,24),(13,6,45,7),(13,6,53,99),(13,7,0,33)]
def 𝕂 := [(13,7,33,71),(13,8,0,55),(13,9,0,26),(13,10,0,11),(13,11,0,5),(13,12,0,2),(13,13,0,1),(14,7,0,187)]
def 𝕃 := [(14,7,187,10),(14,8,0,118),(14,9,0,56),(14,10,0,26),(14,11,0,11),(14,12,0,5),(14,13,0,2),(14,14,0,1),(15,7,0,24),(15,7,25,49),(15,7,75,56)]
def 𝕄 := [(15,7,131,233),(15,8,0,125)]
def 𝕆 := [(15,8,125,112),(15,9,0,124),(15,10,0,57),(15,11,0,26),(15,12,0,11),(15,13,0,5),(15,14,0,2),(15,15,0,1),(16,8,0,20)]
def 𝕊 := [(16,8,20,358)]
def 𝕋 := [(16,8,378,90),(16,9,0,259),(16,10,0,9)]
def 𝕎 := [(16,10,9,119),(16,11,0,57),(16,12,0,26),(16,13,0,11),(16,14,0,5),(16,15,0,2),(16,16,0,1),(17,8,0,137)]
def 𝕐 := [(17,8,137,358)]
def 𝕔 := [(17,8,495,358)]
def 𝕖 := [(17,8,853,26),(17,9,0,332)]
def 𝕗 := [(17,9,332,205),(17,10,0,153)]
def 𝕘 := [(17,10,153,121),(17,11,0,129),(17,12,0,57),(17,13,0,26),(17,14,0,11),(17,15,0,5),(17,16,0,2),(17,17,0,1)]
def 𝓏 := [𝔔,𝔠,𝕀,𝕁,𝕂,𝕃,𝕄,𝕆,𝕊,𝕋,𝕎,𝕐,𝕔,𝕖,𝕗,𝕘].flatten
noncomputable section
def 𝔣 := eval% ű 𝔔
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma 𝔰 : 𝔣.all ŭ = true := by
  unfold 𝔣; repeat' with_reducible apply 𝒟
  all_goals first | (simp only [ŭ, 𝕪]; with_reducible apply 𝒜 <;> repeat' first | with_reducible apply 𝒜 | decide +kernel) | exact List.all_nil
set_option maxHeartbeats 0 in
lemma 𝔽 : 𝔣.map 𝒦 = ᾙ 𝔔 := by decide +kernel
def 𝔩 := eval% ű 𝔠
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma 𝔼 : 𝔩.all ŭ = true := by
  unfold 𝔩; repeat' with_reducible apply 𝒟
  all_goals first | (simp only [ŭ, 𝕪]; with_reducible apply 𝒜 <;> repeat' first | with_reducible apply 𝒜 | decide +kernel) | exact List.all_nil
set_option maxHeartbeats 0 in
lemma 𝔾 : 𝔩.map 𝒦 = ᾙ 𝔠 := by decide +kernel
def 𝕙 := eval% ű 𝕀
set_option maxHeartbeats 0 in
lemma 𝕲 : 𝔐 𝕀 𝕙 := by decide +kernel
def 𝕚 := eval% ű 𝕁
set_option maxHeartbeats 0 in
lemma 𝕳 : 𝔐 𝕁 𝕚 := by decide +kernel
def 𝕛 := eval% ű 𝕂
set_option maxHeartbeats 0 in
lemma 𝕻 : 𝔐 𝕂 𝕛 := by decide +kernel
def 𝕝 := eval% ű 𝕃
set_option maxHeartbeats 0 in
lemma 𝖀 : 𝔐 𝕃 𝕝 := by decide +kernel
def 𝕟 := eval% ű 𝕄
set_option maxHeartbeats 0 in
lemma 𝖁 : 𝔐 𝕄 𝕟 := by decide +kernel
def 𝕠 := eval% ű 𝕆
set_option maxHeartbeats 0 in
lemma 𝖇 : 𝔐 𝕆 𝕠 := by decide +kernel
def 𝕣 := eval% ű 𝕊
set_option maxHeartbeats 0 in
lemma 𝖉 : 𝔐 𝕊 𝕣 := by decide +kernel
def 𝕤 := eval% ű 𝕋
set_option maxHeartbeats 0 in
lemma 𝖔 : 𝔐 𝕋 𝕤 := by decide +kernel
def 𝕥 := eval% ű 𝕎
set_option maxHeartbeats 0 in
lemma 𝖕 : 𝔐 𝕎 𝕥 := by decide +kernel
def 𝕦 := eval% ű 𝕐
set_option maxHeartbeats 0 in
lemma 𝖖 : 𝔐 𝕐 𝕦 := by decide +kernel
def 𝕧 := eval% ű 𝕔
set_option maxHeartbeats 0 in
lemma 𝖗 : 𝔐 𝕔 𝕧 := by decide +kernel
def 𝕨 := eval% ű 𝕖
set_option maxHeartbeats 0 in
lemma 𝖘 : 𝔐 𝕖 𝕨 := by decide +kernel
def 𝕩 := eval% ű 𝕗
set_option maxHeartbeats 0 in
lemma 𝖙 : 𝔐 𝕗 𝕩 := by decide +kernel
def 𝕯 := eval% ű 𝕘
set_option maxHeartbeats 0 in
lemma 𝖚 : 𝔐 𝕘 𝕯 := by decide +kernel
lemma 𝒯 (k t : ℕ) (h : (let zs := 𝓏.filter fun (a,b,_,_) => a == k && b == t; (List.range (ῼ t (k-t) []).length).all fun i => zs.any fun (_,_,o,n) => decide (o ≤ i) && decide (i < o + n)) = true) :
    ∀ D ∈ ῼ t (k-t) [], (k, t, D) ∈ ᾙ 𝓏 := by
  intro D hD
  dsimp only at h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  have hi' := Ŏ.mp h i (List.mem_range.mpr hi)
  obtain ⟨⟨a,b,o,n⟩, hs, hm⟩ := List.any_eq_true.mp hi'
  obtain ⟨hs', hab⟩ := List.mem_filter.mp hs
  simp only [Ù, beq_iff_eq, Ï] at hab hm
  rcases hab with ⟨rfl, rfl⟩
  refine List.mem_flatMap.mpr ⟨(a, b, o, n), hs', Ň.mpr ⟨(ῼ b (a-b) [])[i], ?_, rfl⟩⟩
  rw [List.mem_iff_getElem]
  refine ⟨i - o, by simp; omega, ?_⟩
  simp [show o + (i - o) = i by omega]
lemma 𝓐 : ([𝔣,𝔩,𝕙,𝕚,𝕛,𝕝,𝕟,𝕠,𝕣,𝕤,𝕥,𝕦,𝕧,𝕨,𝕩,𝕯].flatten).all ŭ = true := by
  simp only [Ç, List.flatten_nil, List.append_nil]
  exact ų 𝔣 𝔰 (ų 𝔩 𝔼 (ų 𝕙 𝕲.1 (ų 𝕚 𝕳.1 (ų 𝕛 𝕻.1 (ų 𝕝 𝖀.1 (ų 𝕟 𝖁.1 (ų 𝕠 𝖇.1 (ų 𝕣 𝖉.1 (ų 𝕤 𝖔.1 (ų 𝕥 𝖕.1 (ų 𝕦 𝖖.1 (ų 𝕧 𝖗.1 (ų 𝕨 𝖘.1 (ų 𝕩 𝖙.1 (𝖚.1)))))))))))))))
lemma Ά : ([𝔣,𝔩,𝕙,𝕚,𝕛,𝕝,𝕟,𝕠,𝕣,𝕤,𝕥,𝕦,𝕧,𝕨,𝕩,𝕯].flatten).map 𝒦 = ᾙ 𝓏 := by
  simp only [𝓏, ᾙ, Ç, List.flatten_nil, List.append_nil, List.map_append, List.flatMap_append, 𝔽, 𝔾, 𝕲.2, 𝕳.2, 𝕻.2, 𝖀.2, 𝖁.2, 𝖇.2, 𝖉.2, 𝖔.2, 𝖕.2, 𝖖.2, 𝖗.2, 𝖘.2, 𝖙.2, 𝖚.2]
set_option maxHeartbeats 0 in
lemma Ἆ {k t : ℕ} (n : 5 ≤ k) (l : k ≤ 17) (m : 3 ≤ t) (i : t ≤ k) (e : k/2 ≤ t) :
    ∀ D ∈ ῼ t (k-t) [], 𝓌 k t D := by
  intro D h
  have hc : (let zs := 𝓏.filter fun (a,b,_,_) => a == k && b == t; (List.range (ῼ t (k-t) []).length).all fun i => zs.any fun (_,_,o,n) => decide (o ≤ i) && decide (i < o + n)) = true := by
    interval_cases k <;> interval_cases t <;> first | omega | decide +kernel
  have c : (k, t, D) ∈ ([𝔣,𝔩,𝕙,𝕚,𝕛,𝕝,𝕟,𝕠,𝕣,𝕤,𝕥,𝕦,𝕧,𝕨,𝕩,𝕯].flatten).map 𝒦 := by
    rw [Ά]; exact 𝒯 k t hc D h
  obtain ⟨⟨g,f,x⟩, hx, hxe⟩ := Ň.mp c
  simp only [𝒦, Ŀ] at hxe; rcases hxe with ⟨rfl, rfl, rfl⟩
  exact Ἇ (Ŏ.mp 𝓐 (g, f, x) hx)
lemma Ἒ (m n : ℕ) (z : 4 ≤ m) (x : m ≤ 18) (y : 3 ≤ n) (w : n ≤ m) :
    SimpleGraph.graphRamsey (À m)
      (SimpleGraph.completeGraph (Fin n)) = (m-1)*(n-1)+1 := by
  have i : Ý m n ((m-1)*(n-1)+1) := by
    suffices h : Ý ((m-1)+1) ((n-1)+1) ((m-1)*(n-1)+1) by
      simpa only [ć (show 1 ≤ m by omega),
        ć (show 1 ≤ n by omega)] using h
    by_contra e
    obtain ⟨a,j,g,G,c,hα,d⟩ :=
      ź (by omega : 2 ≤ n-1)
        (by omega : n-1 ≤ m-1) e
    by_cases r : m-1 ≤ 4
    · exact Χ (by omega) r j g (ù _) hα c d
    classical
    obtain ⟨o,i⟩ := ŕ (by omega) j g (ù _) hα c d
    obtain ⟨Q,p⟩ := G.exists_isNClique_cliqueNum
    have v : (Q : ᾋ (Fin ((m-1)*a+1))).ncard = G.cliqueNum := by
      rw [Ð,p.card_eq]
    have q : 3 ≤ G.cliqueNum := (le_max_left _ _).trans o
    have u : (m-1)/2 ≤ G.cliqueNum := (le_max_right _ _).trans o
    have H : Ζ G (m-1) G.cliqueNum := ⟨by omega,q,i,c,le_rfl,hα.trans g,d⟩
    exact Θ H p.isClique v
      (Ἆ (by omega) (by omega) q i u)
  change Ἁ m n = _
  apply le_antisymm (Nat.sInf_le i)
  exact Η (by omega) (by omega)
    (Nat.sInf_mem (s := {N | Ý m n N}) ⟨_,i⟩)
lemma finite_leaf (k n : ℕ) (e : k ≤ 18) (d : 3 ≤ n) (c : n ≤ k) (f : ¬(n=3 ∧ k=3)) :
    SimpleGraph.graphRamsey (À k) (SimpleGraph.completeGraph (Fin n)) = (k-1)*(n-1)+1 := Ἒ k n (by omega) e d c
end
end
end ů
theorem h2 : ∀ k n : ℕ, k ≤ 18 → 3 ≤ n → n ≤ k → ¬ (n = 3 ∧ k = 3) →
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph k) (SimpleGraph.completeGraph (Fin n)) = (k-1)*(n-1)+1 :=
  ů.finite_leaf
end OMA_Erdos551

theorem OMA.solution : OMA.R_Erdos551_erdos_551_R1.H2 :=
  OMA_Erdos551.h2
