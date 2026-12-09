import OMAStatements.S_mo_386452
open FirstOrder Polynomial Finset AdjoinRoot IntermediateField Encodable Classical OMA.S_mo_386452
open MvPolynomial (eval₂_eq' eval₂Hom_X' eval₂Hom_C coe_eval₂Hom mem_support_iff le_totalDegree)
open List (foldl_append foldl_cons foldl_nil range_succ mem_cons_self mem_cons_of_mem length_map length_range length_append getElem_mem)
open Option (bind_eq_some_iff getD_some isSome_iff_exists)
open Bool (and_eq_true and_eq_true_iff eq_false_iff not_eq_true')
open Nat (ble_eq beq_eq succ_le_iff lt_succ_iff zero_le)
open Set (Ici Ioi mem_Ici mem_Ioi mem_singleton_iff)
open IsScalarTower (algebraMap_apply)
open RingHom (comp_apply)
private abbrev _1{α β}[Primcodable α] [Primcodable β]:Primrec (@Prod.fst α β) := .fst
private abbrev _2{α β}[Primcodable α] [Primcodable β]:Primrec (@Prod.snd α β) := .snd
private abbrev _i{α}[Primcodable α]:Primrec (@id α) := .id
private abbrev _k{α β}[Primcodable α] [Primcodable β] (b : β):Primrec (fun _ : α => b) := .const b
private abbrev _p{α β γ}[Primcodable α] [Primcodable β] [Primcodable γ]{f : α → β}{g : α → γ} := @Primrec.pair α β γ _ _ _ f g
private abbrev _c{α β}[Primcodable α] [Primcodable β]{c : α → Bool}{f g : α → β} := @Primrec.cond α β _ _ c f g
private abbrev _A{α β γ}[Primcodable α] [Primcodable β] [Primcodable γ]:Primrec (fun x:(α × β) × γ => x.1.1):=_1.comp _1
private abbrev _B{α β γ}[Primcodable α] [Primcodable β] [Primcodable γ]:Primrec (fun x:(α × β) × γ => x.1.2):=_2.comp _1
private abbrev _C{α β γ}[Primcodable α] [Primcodable β] [Primcodable γ]:Primrec (fun x : α × β × γ => x.2.1):=_1.comp _2
private abbrev _D{α β γ}[Primcodable α] [Primcodable β] [Primcodable γ]:Primrec (fun x : α × β × γ => x.2.2):=_2.comp _2
private abbrev _E{α}[Primcodable α]:Primrec (@List.length α) := .list_length
private abbrev _G:Primrec List.range := .list_range
private abbrev _H{α}[Primcodable α]:Primrec₂ (@List.cons α) := .list_cons
private abbrev _J{α}[Primcodable α]:Primrec₂ (@List.append α) := .list_append
private abbrev _K{α}[Primcodable α]:Primrec (@List.reverse α) := .list_reverse
private abbrev _L{α}[Primcodable α]:Primrec (@Option.some α) := .option_some
private abbrev _N{α}[Primcodable α]:Primrec₂ (@Option.getD α) := .option_getD
private abbrev _P:Primrec Nat.succ := .succ
private abbrev _Q:Primrec₂ ((· + ·):ℕ→ℕ→ℕ) := .nat_add
private abbrev _R:Primrec₂ ((· - ·):ℕ→ℕ→ℕ) := .nat_sub
private abbrev _S:Primrec₂ ((· * ·):ℕ→ℕ→ℕ) := .nat_mul
private abbrev _T:Primrec Bool.not := .not
private abbrev _U{α}[Primcodable α]:Primrec (@encode α _) := .encode
private abbrev _W{α}[Primcodable α]:Primrec (@decode α _) := .decode
private abbrev _X{α β γ}[Primcodable α] [Primcodable β] [Primcodable γ]{f : α → List β}{g : α → γ}{h : α → γ × β → γ} := @Primrec.list_foldl α β γ _ _ _ f g h
private abbrev _Y{α β γ}[Primcodable α] [Primcodable β] [Primcodable γ]{f : α → List β}{g : α → β → γ} := @Primrec.list_map α β γ _ _ _ f g
private abbrev _o{α β γ}[Primcodable α] [Primcodable β] [Primcodable γ]{f : α → Option β}{g : α → β → γ} := @Primrec.option_map α β γ _ _ _ f g
private abbrev _q R K [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]:=IsFractionRing.injective R K
private abbrev _l:=List.range
private abbrev _s{α}{p : α → Prop}{a b:Subtype p} := @Subtype.ext α p a b
private abbrev _h{R S}[NonAssocSemiring R] [NonAssocSemiring S]{f g:R →+* S} := @RingHom.ext R S _ _ f g
private abbrev _z{R}[Semiring R]{p:R[X]}{n:ℕ} := @coeff_eq_zero_of_natDegree_lt R _ p n
private abbrev _d{R}[Semiring R]{p:R[X]} := @leadingCoeff_ne_zero R _ p
private abbrev _w{R}[Semiring R] [NoZeroDivisors R]{p q:R[X]} := @natDegree_le_of_dvd R _ _ p q
private abbrev _y:=Primcodable
private noncomputable abbrev _m{R S}[Semiring R] [Semiring S] := @mapRingHom R S _ _
private noncomputable abbrev _j{R}[CommSemiring R] := @evalRingHom R _
private noncomputable abbrev _n{R σ}[CommSemiring R] := @MvPolynomial.monomial R σ _
private noncomputable abbrev _g R S [CommSemiring R] [Semiring S] [Algebra R S]:=algebraMap R S
private noncomputable abbrev _v{σ R}[CommSemiring R] (x : σ → R):=MvPolynomial.eval x
private noncomputable abbrev _a{R S₁ σ}[CommSemiring R] [CommSemiring S₁] [Algebra R S₁] (f : σ → S₁):=MvPolynomial.aeval (R:=R) f
private abbrev _3{α β γ δ}[Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]:Primrec (fun x:(α × β × γ) × δ => x.1.2.1):=_1.comp _B
private abbrev _4{α β γ δ}[Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]:Primrec (fun x:(α × β × γ) × δ => x.1.2.2):=_2.comp _B
private abbrev _5{α β γ δ}[Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]:Primrec (fun x : α × β × γ × δ => x.2.2.1):=_1.comp _D
private abbrev _6{α β γ δ}[Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]:Primrec (fun x : α × β × γ × δ => x.2.2.2):=_2.comp _D
private abbrev _M:=MvPolynomial
private abbrev _O:=AlgebraicClosure
private abbrev _F:=FractionRing
private abbrev _V:=FiniteDimensional
private abbrev _Z:=Int.castRingHom
private lemma aa(P:ℝ[X]){n:WithTop ℕ∞}:ContDiff ℝ n (fun t=>P.eval t):=by
 have:(fun t=>P.eval t)=fun t => ∑ k∈range (P.natDegree+1),P.coeff k*t^k:=by
  ext t;exact Polynomial.eval_eq_sum_range (p:=P) t
 rw[this];exact ContDiff.sum fun k _=>contDiff_const.mul (contDiff_id.pow k)
private noncomputable def ab(f:ℝ→ℝ){r:ℕ}(xs:Fin (r+1)→ℝ):ℝ:= ∑ i:Fin (r+1),f (xs i) / ∏ j∈univ.erase i,(xs i-xs j)
private noncomputable def ad{r:ℕ}(xs:Fin (r+1)→ℝ):ℝ:=
 ∏ p∈univ.filter (fun p:Fin (r+1) × Fin (r+1)=>p.1 < p.2),(xs p.2-xs p.1)
private lemma ae(f:ℝ→ℝ){r:ℕ}(ns:Fin (r+1)→ℤ) (h3:StrictMono ns)(hf : ∀ i,∃ z:ℤ,f (ns i)=z) :
  ∃ Z:ℤ,ad (fun i=>(ns i:ℝ))*ab f (fun i=>(ns i:ℝ))=Z:=by
 set xs:Fin (r+1)→ℝ:=fun i=>(ns i:ℝ)
 have h8:Function.Injective xs:=fun _ _ h=>h3.injective (Int.cast_injective h)
 rw[ab,mul_sum]
 choose zs hzs using hf
 refine⟨∑ i:Fin (r+1),zs i*(-1)^(r-i.val)*∏ p∈univ.filter (fun p:Fin (r+1) × Fin (r+1)=>p.1 < p.2∧p.1≠i∧p.2≠i),(ns p.2-ns p.1),?_⟩
 push_cast;refine sum_congr rfl fun i _ => ?_
 rw[hzs i]
 set S:=univ.filter (fun p:Fin (r+1) × Fin (r+1)=>p.1 < p.2)
 set S_no:=S.filter (fun p=>p.1≠i∧p.2≠i)
 set S_has:=S.filter (fun p => ¬(p.1≠i∧p.2≠i))
 have h9:ad xs=
   (∏ p∈S_no,(xs p.2-xs p.1))*(∏ p∈S_has,(xs p.2-xs p.1)):=
  (Finset.prod_filter_mul_prod_filter_not S (fun p=>p.1≠i∧p.2≠i) _).symm
 have hc : ∏ p∈S_has,(xs p.2-xs p.1)=
   (-1:ℝ)^(r-i.val) * ∏ j∈univ.erase i,(xs i-xs j):=by
  set L:=univ.filter (fun j:Fin (r+1)=>j < i)
  set U:=univ.filter (fun j:Fin (r+1)=>i < j)
  have h6:S_has=L.image (fun j=>(j,i)) ∪ U.image (fun j=>(i,j)):=by
   ext ⟨a,b⟩
   simp only[S_has,S,L,U,mem_filter,mem_univ,true_and,Finset.mem_union,mem_image,Prod.mk.injEq]
   constructor
   · rintro⟨hm,h⟩
     by_cases ha:a=i
     · right;exact⟨b,ha▸hm,ha.symm,rfl⟩
     · left
       have hb:b=i:=not_not.mp fun hb=>h ⟨ha,hb⟩
       exact⟨a,hb▸hm,rfl,hb.symm⟩
   · rintro (⟨j,hj,rfl,rfl⟩ | ⟨j,hj,rfl,rfl⟩)
     · exact⟨hj,fun h=>h.2 rfl⟩
     · exact⟨hj,fun h=>h.1 rfl⟩
  have h7:Disjoint (L.image fun j=>(j,i)) (U.image fun j=>(i,j)):=by
   rw[Finset.disjoint_left]
   rintro _ h1 h2
   rcases mem_image.mp h1 with ⟨j,hj,rfl⟩
   rcases mem_image.mp h2 with ⟨k,_,hk⟩
   have hh:i=j:=(Prod.mk.inj hk).1
   exact (mem_filter.mp hj).2.ne hh.symm
  rw[h6,Finset.prod_union h7,Finset.prod_image (fun a _ b _ h=>(Prod.mk.inj h).1),Finset.prod_image (fun a _ b _ h=>(Prod.mk.inj h).2)]
  have hU : ∏ x∈U,(xs x-xs i)=(-1:ℝ)^U.card * ∏ x∈U,(xs i-xs x):=by
   have : ∏ x∈U,(xs x-xs i) = ∏ x∈U,((-1:ℝ)*(xs i-xs x)):=prod_congr rfl fun x _=>by ring
   rw[this,prod_mul_distrib,prod_const]
  have h4:U.card=r-i.val:=by
   have:U=Finset.Ioi i:=by ext x;simp[U]
   rw[this,Fin.card_Ioi];omega
  have hg:univ.erase i=L ∪ U:=by
   ext x
   simp only[mem_erase,mem_univ,and_true,Finset.mem_union,L,U,mem_filter,true_and]
   exact⟨fun h=>lt_or_gt_of_ne h,fun h=>h.elim ne_of_lt ne_of_gt⟩
  have h0:Disjoint L U:=by
   rw[Finset.disjoint_left];intro x hl hi;exact (lt_asymm (mem_filter.mp hl).2 (mem_filter.mp hi).2).elim
  rw[hU,h4,hg,Finset.prod_union h0];ring
 have he : ∏ j∈univ.erase i,(xs i-xs j)≠0:=
  prod_ne_zero_iff.mpr fun j hj=>sub_ne_zero.mpr fun h=>(mem_erase.mp hj).1 (h8 h).symm
 have hd:S_no=univ.filter (fun p:Fin (r+1) × Fin (r+1)=>
   p.1 < p.2∧p.1≠i∧p.2≠i):=by
  ext p;simp only[S_no,S,mem_filter,mem_univ,true_and]
 rw[h9,hc,hd]
 have h5:(-1:ℝ)^(r-i.val)*(-1:ℝ)^(r-i.val)=1:=by
  rw[← mul_pow];norm_num
 calc
  ((∏ p∈univ.filter (fun p:Fin (r+1) × Fin (r+1)=>p.1 < p.2∧p.1≠i∧p.2≠i),(xs p.2-xs p.1))*
     ((-1:ℝ)^(r-i.val) * ∏ j∈univ.erase i,(xs i-xs j)))*
     ((zs i:ℝ) / ∏ j∈univ.erase i,(xs i-xs j))
   = (zs i:ℝ)*(-1:ℝ)^(r-i.val)*
     (∏ p∈univ.filter (fun p:Fin (r+1) × Fin (r+1)=>p.1 < p.2∧p.1≠i∧p.2≠i),(xs p.2-xs p.1))*
     ((∏ j∈univ.erase i,(xs i-xs j)) /
       (∏ j∈univ.erase i,(xs i-xs j))):=by ring
  _=_:=by rw[div_self he,mul_one]
private lemma ag{r:ℕ}(xs:Fin (r+1)→ℝ)(hg:StrictMono xs) :
  |ad xs| ≤ (xs (Fin.last r)-xs 0)^(r*(r+1)/2):=by
 set S:=univ.filter (fun p:Fin (r+1) × Fin (r+1)=>p.1 < p.2)
 have h0:0 ≤ xs (Fin.last r)-xs 0:=sub_nonneg.mpr (hg.monotone (Fin.zero_le _))
 have h4 : ∀ p∈S,0 ≤ xs p.2-xs p.1:=fun p hp=>sub_nonneg.mpr (hg.monotone (mem_filter.mp hp).2.le)
 have hf : ∀ p∈S,xs p.2-xs p.1 ≤ xs (Fin.last r)-xs 0:=fun p _=>by
  have h1:=hg.monotone (Fin.zero_le p.1)
  have h2:=hg.monotone (Fin.le_last p.2)
  linarith
 have h6:0 ≤ ad xs:=prod_nonneg h4
 rw[abs_of_nonneg h6]
 have h8:ad xs ≤ ∏ _p∈S,(xs (Fin.last r)-xs 0):=Finset.prod_le_prod h4 hf
 rw[prod_const] at h8
 have h3:S.card=r*(r+1)/2:=by
  have h5:S.card=((univ:Finset (Fin (r+1))).powersetCard 2).card:=by
   refine Finset.card_bij (fun p _=>{p.1,p.2}) ?_ ?_ ?_
   · intro p hp
     exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair (mem_filter.mp hp).2.ne⟩
   · intro p1 h7 p2 he h9
     have h1:p1.1 < p1.2:=(mem_filter.mp h7).2
     have h2:p2.1 < p2.2:=(mem_filter.mp he).2
     have ha:p1.1∈({p2.1,p2.2}:Finset _):=h9▸by simp
     have hb:p1.2∈({p2.1,p2.2}:Finset _):=h9▸by simp
     have hc:p2.1∈({p1.1,p1.2}:Finset _):=h9.symm▸by simp
     have hd:p2.2∈({p1.1,p1.2}:Finset _):=h9.symm▸by simp
     simp only[mem_insert,mem_singleton] at ha hb hc hd
     ext <;> omega
   · intro T hT
     obtain⟨a,b,hh,rfl⟩:=Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
     rcases lt_or_gt_of_ne hh with h | h
     · exact⟨(a,b),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
     · exact⟨(b,a),mem_filter.mpr ⟨mem_univ _,h⟩,Finset.pair_comm b a⟩
  rw[h5,Finset.card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_two_right];simp[Nat.mul_comm]
 exact h3▸h8
private lemma ah(m:ℕ)(Q:ℝ[X]) : iteratedDeriv m (fun t=>Q.eval t)=fun t=>(derivative^[m] Q).eval t:=by
 induction m with
 | zero=>rfl
 | succ m ih=>
   ext t
   rw[iteratedDeriv_succ,ih,Function.iterate_succ_apply',← Polynomial.deriv (derivative^[m] Q)]
private lemma ai(r:ℕ)(f:ℝ→ℝ)(xs:Fin (r+1)→ℝ) (hm:StrictMono xs) (hq:ContDiffOn ℝ r f (Set.Icc (xs 0) (xs (Fin.last r)))) :
  ∃ ξ ∈ Set.Icc (xs 0) (xs (Fin.last r)), (r.factorial:ℝ)*ab f xs= iteratedDeriv r f ξ ∨ r=0:=by
 cases r with
 | zero=>exact⟨xs 0,⟨le_rfl,le_rfl⟩,Or.inr rfl⟩
 | succ r=>
   let P:ℝ[X]:=Lagrange.interpolate univ xs (f ∘ xs)
   have hc:Set.InjOn xs (univ:Finset (Fin (r+2))):=fun _ _ _ _ h=>hm.injective h
   let g:ℝ→ℝ:=fun t=>f t-P.eval t
   have h2 : ∀ i:Fin (r+2),g (xs i)=0:=fun i=>sub_eq_zero.mpr (Lagrange.eval_interpolate_at_node (f ∘ xs) hc (mem_univ i)).symm
   set I:=Set.Icc (xs 0) (xs (Fin.last (r+1)))
   have ha:ContDiffOn ℝ (r+1:ℕ) g I:=hq.sub (aa P).contDiffOn
   have hu:UniqueDiffOn ℝ I:=uniqueDiffOn_Icc (hm (Fin.last_pos (n:=r)))
   have h5 : ∀ k:ℕ,k ≤ r+1→
      ∃ ys:Fin (r+2-k)→ℝ,StrictMono ys∧
        (∀ i,k=0∧ys i∈I∨0 < k∧ys i∈Set.Ioo (xs 0) (xs (Fin.last (r+1))))∧
        ∀ i,iteratedDerivWithin k g I (ys i)=0:=by
    intro k
    induction k with
    | zero=>
        intro _
        refine⟨xs,hm,fun i=>Or.inl ⟨rfl,hm.monotone (Fin.zero_le i),hm.monotone (Fin.le_last i)⟩,
          fun i=>by simpa [iteratedDerivWithin_zero] using h2 i⟩
    | succ k ih=>
        intro hk
        obtain⟨ys,hy,hf,hh⟩:=ih (Nat.le_of_succ_le hk)
        have hysI' : ∀ i,ys i∈I:=fun i=>by
          rcases hf i with ⟨_,h⟩ | ⟨_,h⟩
          · exact h
          · exact Set.Ioo_subset_Icc_self h
        set h:=iteratedDerivWithin k g I
        have h4:ContinuousOn h I:=
          ha.continuousOn_iteratedDerivWithin
            (by exact_mod_cast (show k ≤ r+1 by omega)) hu
        have h7 : ∀ j:Fin (r+2-(k+1)),∃ z∈Set.Ioo (ys ⟨j.val,by omega⟩) (ys ⟨j.val+1,by omega⟩),derivWithin h I z=0:=by
          intro j
          set a:=ys ⟨j.val,by omega⟩
          set b:=ys ⟨j.val+1,by omega⟩
          have hs:a < b:=hy (by simp[Fin.lt_def])
          have hx:=hysI' ⟨j.val,by omega⟩
          have hn:=hysI' ⟨j.val+1,by omega⟩
          obtain⟨z,hz,hl⟩:=exists_deriv_eq_zero hs
            (h4.mono (Set.Icc_subset_Icc hx.1 hn.2))
            (by rw[hh,hh])
          have h3:I∈nhds z:=Icc_mem_nhds (lt_of_le_of_lt hx.1 hz.1) (lt_of_lt_of_le hz.2 hn.2)
          exact⟨z,hz,(derivWithin_of_mem_nhds h3).trans hl⟩
        choose zs hzs hdzs using h7
        refine⟨zs,fun i j hij => ?_,fun i=>Or.inr ⟨Nat.succ_pos k,?_⟩,fun i => ?_⟩
        · have hi:ys ⟨i.val+1,by omega⟩ ≤ ys ⟨j.val,by omega⟩:=
            hy.monotone (by simp[Fin.le_def];omega)
          linarith [(hzs i).2,(hzs j).1]
        · exact⟨lt_of_le_of_lt (hysI' ⟨i.val,by omega⟩).1 (hzs i).1,lt_of_lt_of_le (hzs i).2 (hysI' ⟨i.val+1,by omega⟩).2⟩
        · rw[iteratedDerivWithin_succ];exact hdzs i
   obtain⟨ys,_,hf,hh⟩:=h5 (r+1) le_rfl
   set ξ := ys ⟨0,by omega⟩
   have hξoo : ξ ∈ Set.Ioo (xs 0) (xs (Fin.last (r+1))):=by
    rcases hf ⟨0,by omega⟩ with ⟨h,_⟩ | ⟨_,h⟩
    · omega
    · exact h
   have hξ : ξ ∈ I:=Set.Ioo_subset_Icc_self hξoo
   have hξ_nhds:I∈nhds ξ := Icc_mem_nhds hξoo.1 hξoo.2
   have hv:iteratedDerivWithin (r+1) g I ξ = 0:=hh ⟨0,by omega⟩
   have h0:iteratedDerivWithin (r+1) g I ξ =
      iteratedDerivWithin (r+1) f I ξ -
        iteratedDerivWithin (r+1) (fun t=>P.eval t) I ξ :=
    iteratedDerivWithin_sub hξ hu (hq.contDiffWithinAt hξ)
      ((aa P).contDiffOn.contDiffWithinAt hξ)
   have h9:iteratedDerivWithin (r+1) f I ξ = iteratedDeriv (r+1) f ξ :=iteratedDerivWithin_eq_iteratedDeriv hu (hq.contDiffAt hξ_nhds) hξ
   have h6:iteratedDerivWithin (r+1) (fun t=>P.eval t) I ξ =
      ((r+1).factorial:ℝ)*P.coeff (r+1):=by
    rw[iteratedDerivWithin_eq_iteratedDeriv hu (aa P).contDiffAt hξ,ah]
    have hb:P.natDegree ≤ r+1:=by
      have hd:=Lagrange.degree_interpolate_lt (f ∘ xs) hc
      simp only[card_univ,Fintype.card_fin] at hd
      by_cases ht:P=0
      · simp[ht]
      · exact lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt ht).mpr hd)
    have hg:derivative^[r+1] P=
        C (((r+1).factorial:ℝ)*P.coeff (r+1)):=by
      ext n
      rw[Polynomial.coeff_iterate_derivative]
      cases n with
      | zero=>simp only[zero_add,coeff_C_zero,Nat.descFactorial_self,nsmul_eq_mul]
      | succ n=>
          rw[coeff_C_succ,_z (by omega),smul_zero]
    simp only[hg,eval_C]
   have h1:P.coeff (r+1)=ab f xs:=by
    rw[ab];simp only[P,Lagrange.interpolate_apply,finsetSum_coeff,Function.comp_apply];refine sum_congr rfl fun i _ => ?_
    rw[coeff_C_mul,Lagrange.basis]
    have h8:(∏ j∈univ.erase i,Lagrange.basisDivisor (xs i) (xs j)).coeff
        (r+1)=(∏ j∈univ.erase i,(xs i-xs j))⁻¹ :=by
      have ho : ∀ j∈univ.erase i,Lagrange.basisDivisor (xs i) (xs j)=
          C (xs i-xs j)⁻¹ * (X-C (xs j)):=by
        intro j hj
        have hr:xs i≠xs j:=fun h=>(mem_erase.mp hj).1 (hm.injective h).symm
        simp[Lagrange.basisDivisor]
      rw[prod_congr rfl ho,prod_mul_distrib,← map_prod,coeff_C_mul,← Finset.prod_inv_distrib]
      set Q := ∏ j∈univ.erase i,(X-C (xs j))
      have he:Q.Monic:=monic_prod_of_monic _ _ fun j _=>monic_X_sub_C _
      have hp:Q.natDegree=r+1:=by
        rw[Polynomial.natDegree_prod_of_monic _ _ fun j _=>monic_X_sub_C _]
        simp
      have hw:Q.coeff (r+1)=1:=by rw[← hp];exact he.leadingCoeff
      rw[hw,mul_one]
    rw[h8,div_eq_mul_inv]
   refine⟨ξ,hξ,Or.inl ?_⟩
   linarith [hv,h0,h9,h6,congrArg (((r+1).factorial:ℝ) * ·) h1]
private lemma aj{m:ℕ}(hm:1 ≤ m)(A:Fin (m+1)→ℝ[X]) (HU:A 0≠0)(Hz:A (Fin.last m)≠0) {T₀:ℝ}(Hv:1 ≤ T₀){g:ℝ→ℝ}(hi:ContinuousOn g (Ici T₀))
   (hU : ∀ t≥T₀,∑ j:Fin (m+1),(A j).eval t*g t^j.val=0) :
   ∃(q:ℚ) (T₁ c C:ℝ),T₀ ≤ T₁∧0 < c∧c ≤ C∧ ∀ t≥T₁,c*t^(q:ℝ) ≤ |g t| ∧ |g t| ≤ C*t^(q:ℝ):=by
 have h4 : ∀ P:ℝ[X],P≠0→
     ∃ T≥T₀,∀ t≥T,(|P.leadingCoeff| / 2)*t^P.natDegree ≤ |P.eval t| ∧
        |P.eval t| ≤ (2 * |P.leadingCoeff|)*t^P.natDegree:=by
   intro P hP
   set L := |P.leadingCoeff|
   have hL:0 < L:=abs_pos.mpr (leadingCoeff_ne_zero.mpr hP)
   cases hd:P.natDegree with
   | zero=>
       refine⟨T₀,le_rfl,fun t _ => ?_⟩
       rw[eq_C_of_natDegree_eq_zero hd];simp only[eval_C,pow_zero,mul_one]
       have:L = |P.coeff 0| :=by simp[L,leadingCoeff,hd]
       rw[← this];constructor <;> linarith
   | succ d=>
       set S := ∑ k∈range (d+1),|P.coeff k|
       refine⟨max T₀ (max 1 (2*S/L+1)),le_max_left _ _,fun t ht => ?_⟩
       have HF:1 ≤ t:=le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
       have HZ:2*S/L < t:=lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right 1 _) (le_trans (le_max_right T₀ _) ht))
       rw[Polynomial.eval_eq_sum_range,hd,sum_range_succ]
       set HA := ∑ k∈range (d+1),P.coeff k*t^k
       have Ho : |HA| ≤ S*t^d:=by
        calc
         |HA| ≤ ∑ k∈range (d+1),|P.coeff k*t^k| := abs_sum_le_sum_abs _ _
         _ = ∑ k∈range (d+1),|P.coeff k| * t^k:=by
           refine sum_congr rfl fun k _=>by
            rw[abs_mul,abs_of_nonneg (pow_nonneg (le_trans zero_le_one HF) _)]
         _ ≤ ∑ k∈range (d+1),|P.coeff k| * t^d:=
           sum_le_sum fun k hk=>mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ HF (lt_succ_iff.mp (mem_range.mp hk)))
            (abs_nonneg _)
         _=S*t^d:=by rw[sum_mul]
       have hS : |HA| ≤ (L/2)*t^(d+1):=by
        have h1:S≤(L/2)*t:=by
         have:=(div_lt_iff₀ hL).mp HZ;linarith
        calc
         |HA| ≤ S*t^d:=Ho
         _≤((L/2)*t)*t^d:=mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_trans zero_le_one HF) _)
         _=(L/2)*t^(d+1):=by rw[pow_succ];ring
       have hX : |P.coeff (d+1)*t^(d+1)| = L*t^(d+1):=by
        rw[abs_mul,abs_of_nonneg (pow_nonneg (le_trans zero_le_one HF) _)];simp[L,leadingCoeff,hd]
       have hv:0 ≤ t^(d+1):=pow_nonneg (le_trans zero_le_one HF) _
       have hZ:=abs_add_le HA (P.coeff (d+1)*t^(d+1))
       have hQ:=abs_add_le (HA+P.coeff (d+1)*t^(d+1)) (-HA)
       have Hu:HA+P.coeff (d+1)*t^(d+1) + -HA=P.coeff (d+1)*t^(d+1):=by ring
       rw[Hu,abs_neg] at hQ
       constructor <;> linarith
 have hM : ∀ j:Fin (m+1),∃ T≥T₀,A j≠0 → ∀ t≥T,(|(A j).leadingCoeff| / 2)*t^(A j).natDegree ≤ |(A j).eval t| ∧
       |(A j).eval t| ≤ (2 * |(A j).leadingCoeff|)*t^(A j).natDegree:=by
   intro j
   by_cases hj:A j=0
   · exact⟨T₀,le_rfl,fun h=>(h hj).elim⟩
   · obtain⟨T,hT,hb⟩:=h4 (A j) hj
     exact⟨T,hT,fun _=>hb⟩
 choose Ts hTs hTbounds using hM
 set Ta:ℝ:=univ.sup' Finset.univ_nonempty Ts
 have HS:T₀ ≤ Ta:=le_trans (hTs 0) (Finset.le_sup' Ts (mem_univ 0))
 have H1 : ∀ j,Ts j ≤ Ta:=fun j=>Finset.le_sup' Ts (mem_univ j)
 have H5 : ∀ t≥Ta,g t≠0:=by
   intro t ht HM
   have HJ:=hU t (le_trans HS ht)
   rw[Fin.sum_univ_succ] at HJ
   simp only[Fin.val_zero,pow_zero,mul_one,Fin.val_succ,HM,pow_succ,mul_zero,Finset.sum_const_zero,add_zero] at HJ
   have HQ:=(hTbounds 0 HU t (le_trans (H1 0) ht)).1
   have g1:0 < |(A 0).leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr HU)
   have g0:0 < t^(A 0).natDegree:=pow_pos (by linarith) _
   rw[HJ,abs_zero] at HQ;nlinarith
 set hV:=univ.filter (fun p:Fin (m+1) × Fin (m+1)=>p.1 < p.2∧A p.1≠0∧A p.2≠0)
 have h9:hV.Nonempty:=
   ⟨(0,Fin.last m),mem_filter.mpr
     ⟨mem_univ _,(show (0:Fin (m+1)) < Fin.last m by simp[Fin.lt_def];omega),HU,Hz⟩⟩
 let Hf (p:Fin (m+1) × Fin (m+1)):ℚ:=(((A p.1).natDegree:ℤ)-((A p.2).natDegree:ℤ))/((p.2.val:ℤ)-(p.1.val:ℤ))
 let hY:ℝ:=hV.inf' h9
   (fun p:Fin (m+1) × Fin (m+1)=>min |(A p.1).leadingCoeff| |(A p.2).leadingCoeff|)
 let HX:ℝ:=(4*(m+1:ℝ))*(1 + ∑ j:Fin (m+1),|(A j).leadingCoeff|)/hY
 have hg:0 < hY:=by
   rw[Finset.lt_inf'_iff]
   intro p hp
   rcases mem_filter.mp hp with ⟨_,_,h1,h2⟩
   exact lt_min (abs_pos.mpr (leadingCoeff_ne_zero.mpr h1))
     (abs_pos.mpr (leadingCoeff_ne_zero.mpr h2))
 have hc:1 < HX:=by
   have Hs:hY<
       (4*(m+1:ℝ))*(1 + ∑ j:Fin (m+1),|(A j).leadingCoeff|):=by
     have h1:hY ≤ |(A 0).leadingCoeff| :=
       le_trans (Finset.inf'_le _ (mem_filter.mpr
        ⟨mem_univ (0,Fin.last m),(show (0:Fin (m+1)) < Fin.last m by simp[Fin.lt_def];omega),HU,Hz⟩))
        (min_le_left _ _)
     have h2 : |(A 0).leadingCoeff| ≤ ∑ j:Fin (m+1),|(A j).leadingCoeff| :=
       Finset.single_le_sum (f:=fun j:Fin (m+1) => |(A j).leadingCoeff|) (fun j _=>abs_nonneg _) (mem_univ 0)
     have HV:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm
     nlinarith
   exact (one_lt_div hg).mpr Hs
 have H8 : ∀ t≥Ta,∃ p∈hV,HX⁻¹ * t^(Hf p:ℝ) ≤ |g t| ∧ |g t| ≤ HX*t^(Hf p:ℝ):=by
   intro t ht
   have hN:0 < t:=by linarith
   let Hg (j:Fin (m+1)):ℝ := |(A j).eval t| * |g t| ^ j.val
   obtain⟨i,_,hy⟩:=exists_max_image univ Hg Finset.univ_nonempty
   have hC:0 < Hg i:=by
     have h0:0 < Hg 0:=by
       simp only[Hg,Fin.val_zero,pow_zero,mul_one]
       have HQ:=(hTbounds 0 HU t (le_trans (H1 0) ht)).1
       have g1:0 < |(A 0).leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr HU)
       nlinarith [pow_pos hN (A 0).natDegree]
     exact lt_of_lt_of_le h0 (hy 0 (mem_univ 0))
   have HP:A i≠0:=by
     intro h;simp[Hg,h] at hC
   have h5:Hg i ≤ ∑ j∈univ.erase i,Hg j:=by
     have HJ:=hU t (le_trans HS ht)
     rw[← Finset.add_sum_erase _ _ (mem_univ i)] at HJ
     have h1:(A i).eval t*g t^i.val= -(∑ j∈univ.erase i,(A j).eval t*g t^j.val):=eq_neg_of_add_eq_zero_left HJ
     calc
       Hg i = |(A i).eval t*g t^i.val| :=by
         simp[Hg,abs_mul,abs_pow]
       _ = |∑ j∈univ.erase i,(A j).eval t*g t^j.val| :=by rw[h1,abs_neg]
       _ ≤ ∑ j∈univ.erase i,Hg j:=by
         refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
         simp[Hg,abs_mul,abs_pow]
   have hK:(univ.erase i).Nonempty:=by
     by_cases Hx:i=0
     · refine⟨Fin.last m,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
       rw[Hx];exact (show (0:Fin (m+1)) < Fin.last m by simp[Fin.lt_def];omega).ne'
     · exact⟨0,mem_erase.mpr ⟨Ne.symm Hx,mem_univ _⟩⟩
   obtain⟨j,hF,hB⟩:=exists_max_image _ Hg hK
   have HR:j≠i:=(mem_erase.mp hF).1
   have hD:Hg i≤(m:ℝ)*Hg j:=by
     have H7:(univ.erase i).card=m:=by simp
     calc
       Hg i ≤ ∑ k∈univ.erase i,Hg k:=h5
       _ ≤ ∑ _k∈univ.erase i,Hg j:=sum_le_sum fun k hk=>hB k hk
       _=(m:ℝ)*Hg j:=by rw[sum_const,H7,nsmul_eq_mul]
   have hA:Hg j ≤ Hg i:=hy j (mem_univ j)
   have Hy:A j≠0:=by
     intro h;simp[Hg,h] at hD;linarith [hC]
   obtain⟨a,b,hab,hAa,hAb,h1,h2⟩ :
       ∃ a b:Fin (m+1),a < b∧A a≠0∧A b≠0∧Hg a≤(m+1:ℝ)*Hg b∧Hg b≤(m+1:ℝ)*Hg a:=by
     have HD:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm
     rcases lt_or_gt_of_ne HR with h | h
     · refine⟨j,i,h,Hy,HP,by nlinarith [hC],by nlinarith [hC]⟩
     · refine⟨i,j,h,HP,Hy,by nlinarith [hC],by nlinarith [hC]⟩
   have hp:(a,b)∈hV:=mem_filter.mpr ⟨mem_univ _,hab,hAa,hAb⟩
   refine⟨(a,b),hp,?_⟩
   have h6:=hTbounds a hAa t (le_trans (H1 a) ht)
   have h7:=hTbounds b hAb t (le_trans (H1 b) ht)
   set k:ℕ:=b.val-a.val
   have hk:1 ≤ k:=by have:a.val < b.val:=hab;omega
   have HI:b.val=a.val+k:=by have:a.val < b.val:=hab;omega
   have H0:0 < |g t| := abs_pos.mpr (H5 t ht)
   have Hr:0 < |g t| ^ a.val:=pow_pos H0 _
   have h8 : |g t| ^ b.val = |g t| ^ a.val * |g t| ^ k:=by rw[HI,pow_add]
   have hJ:0 < |(A b).leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hAb)
   have hG:0 < |(A a).leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hAa)
   have Hd : |g t| ^ k ≤ HX*(t^(Hf (a,b):ℝ))^k:=by
     have Hb:(|(A b).leadingCoeff| / 2)*t^(A b).natDegree * |g t| ^ k≤
        (m+1:ℝ)*((2 * |(A a).leadingCoeff|)*t^(A a).natDegree):=by
       have:Hg b≤(m+1:ℝ)*Hg a:=h2
       simp only[Hg,h8] at this
       have hL:(|(A b).leadingCoeff| / 2)*t^(A b).natDegree * |g t| ^ a.val * |g t| ^ k≤
         |(A b).eval t| * (|g t| ^ a.val * |g t| ^ k):=by
        have:=mul_le_mul_of_nonneg_right h7.1 (mul_nonneg Hr.le (pow_pos H0 k).le)
        linarith
       have hR:(m+1:ℝ)*(|(A a).eval t| * |g t| ^ a.val)≤
         (m+1:ℝ)*((2 * |(A a).leadingCoeff|)*t^(A a).natDegree) * |g t| ^ a.val:=by
        have:=mul_le_mul_of_nonneg_right h6.2 Hr.le
        have hW:(0:ℝ) ≤ m+1:=by positivity
        nlinarith
       exact le_of_mul_le_mul_right (by linarith) Hr
     have hu:(4*(m+1:ℝ)) * |(A a).leadingCoeff| / |(A b).leadingCoeff| ≤ HX:=by
       have Hk:hY ≤ |(A b).leadingCoeff| :=le_trans (Finset.inf'_le _ hp) (min_le_right _ _)
       have Hl : |(A a).leadingCoeff| ≤ 1 + ∑ l:Fin (m+1),|(A l).leadingCoeff| :=by
        have:=Finset.single_le_sum (f:=fun l:Fin (m+1) => |(A l).leadingCoeff|) (fun l _=>abs_nonneg _) (mem_univ a)
        linarith
       exact div_le_div₀ (mul_nonneg (by positivity) (by linarith [abs_nonneg (A 0).leadingCoeff])) (by nlinarith) hg Hk
     have hf:(t^(Hf (a,b):ℝ))^k=
        t^(A a).natDegree/t^(A b).natDegree:=by
       rw[← Real.rpow_natCast (t^_),← Real.rpow_mul hN.le]
       have Hj:(Hf (a,b):ℝ)*(k:ℝ)=
         ((A a).natDegree:ℝ)-((A b).natDegree:ℝ):=by
        simp only[Hf,Rat.cast_div,Rat.cast_sub,Rat.cast_intCast];push_cast
        have Hn:((b.val:ℝ)-(a.val:ℝ))≠0:=by
         have:(a.val:ℝ) < b.val:=by exact_mod_cast hab
         linarith
        have Hm:(k:ℝ)=(b.val:ℝ)-(a.val:ℝ):=by
         have:(b.val:ℝ)=(a.val:ℝ)+(k:ℝ):=by exact_mod_cast HI
         linarith
        rw[Hm,div_mul_cancel₀ _ Hn]
       rw[Hj,Real.rpow_sub hN,Real.rpow_natCast,Real.rpow_natCast]
     rw[hf]
     have hx:0 < t^(A b).natDegree:=pow_pos hN _
     have hh:0 < t^(A a).natDegree:=pow_pos hN _
     have h1' : |g t| ^ k≤
        ((4*(m+1:ℝ)) * |(A a).leadingCoeff| / |(A b).leadingCoeff|)*(t^(A a).natDegree/t^(A b).natDegree):=by
       rw[div_mul_div_comm,le_div_iff₀ (mul_pos hJ hx)];linarith
     exact h1'.trans (mul_le_mul_of_nonneg_right hu (div_pos hh hx).le)
   have H2:HX⁻¹ * (t^(Hf (a,b):ℝ))^k ≤ |g t| ^ k:=by
     have Hb:(|(A a).leadingCoeff| / 2)*t^(A a).natDegree≤
        (m+1:ℝ)*((2 * |(A b).leadingCoeff|)*t^(A b).natDegree) * |g t| ^ k:=by
       have:Hg a≤(m+1:ℝ)*Hg b:=h1
       simp only[Hg,h8] at this
       have hL:=mul_le_mul_of_nonneg_right h6.1 Hr.le
       have hR:(m+1:ℝ)*(|(A b).eval t| * (|g t| ^ a.val * |g t| ^ k))≤
         (m+1:ℝ)*((2 * |(A b).leadingCoeff|)*t^(A b).natDegree)*
          |g t| ^ k * |g t| ^ a.val:=by
        have:=mul_le_mul_of_nonneg_right h7.2 (mul_nonneg Hr.le (pow_pos H0 k).le)
        have hW:(0:ℝ) ≤ m+1:=by positivity
        nlinarith
       exact le_of_mul_le_mul_right (by linarith) Hr
     have hu:(4*(m+1:ℝ)) * |(A b).leadingCoeff| / |(A a).leadingCoeff| ≤ HX:=by
       have Hk:hY ≤ |(A a).leadingCoeff| :=le_trans (Finset.inf'_le _ hp) (min_le_left _ _)
       have Hl : |(A b).leadingCoeff| ≤ 1 + ∑ l:Fin (m+1),|(A l).leadingCoeff| :=by
        have:=Finset.single_le_sum (f:=fun l:Fin (m+1) => |(A l).leadingCoeff|) (fun l _=>abs_nonneg _) (mem_univ b)
        linarith
       exact div_le_div₀ (mul_nonneg (by positivity) (by linarith [abs_nonneg (A 0).leadingCoeff])) (by nlinarith) hg Hk
     have hf:(t^(Hf (a,b):ℝ))^k=
        t^(A a).natDegree/t^(A b).natDegree:=by
       rw[← Real.rpow_natCast (t^_),← Real.rpow_mul hN.le]
       have Hm:(k:ℝ)=(b.val:ℝ)-(a.val:ℝ):=by
        have:(b.val:ℝ)=(a.val:ℝ)+(k:ℝ):=by exact_mod_cast HI
        linarith
       have Hn:(k:ℝ)≠0:=by positivity
       have Hj:(Hf (a,b):ℝ)*(k:ℝ)=
         ((A a).natDegree:ℝ)-((A b).natDegree:ℝ):=by
        simp only[Hf,Rat.cast_div,Rat.cast_sub,Rat.cast_intCast];push_cast;rw[← Hm,div_mul_cancel₀ _ Hn]
       rw[Hj,Real.rpow_sub hN,Real.rpow_natCast,Real.rpow_natCast]
     rw[hf]
     have hx:0 < t^(A b).natDegree:=pow_pos hN _
     have hh:0 < t^(A a).natDegree:=pow_pos hN _
     have he:0 < HX:=by linarith
     rw[inv_mul_eq_div,div_le_iff₀ he]
     have h1':t^(A a).natDegree/t^(A b).natDegree≤
        |g t| ^ k*((4*(m+1:ℝ)) * |(A b).leadingCoeff| / |(A a).leadingCoeff|):=by
       rw[← mul_div_assoc,div_le_div_iff₀ hx hG];linarith
     exact h1'.trans (mul_le_mul_of_nonneg_left hu (pow_pos H0 k).le)
   have ha:1 ≤ HX:=hc.le
   have he:0 < HX:=by linarith
   have hl:0 < t^(Hf (a,b):ℝ):=Real.rpow_pos_of_pos hN _
   constructor
   · have:(HX⁻¹ * t^(Hf (a,b):ℝ))^k ≤ |g t| ^ k:=by
       rw[mul_pow]
       have:(HX⁻¹)^k ≤ HX⁻¹ :=
        pow_le_of_le_one (inv_nonneg.mpr he.le) (inv_le_one_of_one_le₀ ha)
         (by omega)
       exact le_trans (mul_le_mul_of_nonneg_right this (pow_pos hl k).le) H2
     exact le_of_pow_le_pow_left₀ (by omega) H0.le this
   · have : |g t| ^ k≤(HX*t^(Hf (a,b):ℝ))^k:=by
       rw[mul_pow]
       have:HX ≤ HX^k:=le_self_pow₀ ha (by omega)
       exact Hd.trans (mul_le_mul_of_nonneg_right this (pow_pos hl k).le)
     exact le_of_pow_le_pow_left₀ (by omega) (mul_pos he hl).le this
 let hE:Finset ℚ:=hV.image Hf
 let ho:=(hE ×ˢ hE).filter (fun qq:ℚ×ℚ=>qq.1 < qq.2)
 have Hp : ∀ qq:ℚ×ℚ,qq.1 < qq.2→
     ∃ T≥Ta,∀ t≥T,HX*t^(qq.1:ℝ) < HX⁻¹ * t^(qq.2:ℝ):=by
   intro ⟨q1,q2⟩ HL
   have hd:(0:ℝ)<(q2:ℝ)-(q1:ℝ):=sub_pos.mpr (by exact_mod_cast HL)
   have he:0 < HX:=by linarith
   set T:=max Ta ((HX^2+1)^(((q2:ℝ)-(q1:ℝ))⁻¹))
   refine⟨T,le_max_left _ _,fun t ht => ?_⟩
   have hz:Ta ≤ t:=le_trans (le_max_left _ _) ht
   have hN:0 < t:=by linarith
   have HC:(HX^2+1)^(((q2:ℝ)-(q1:ℝ))⁻¹) ≤ t:=le_trans (le_max_right _ _) ht
   have Hi:HX^2 < t^((q2:ℝ)-(q1:ℝ)):=by
     have h1:HX^2+1 ≤ t^((q2:ℝ)-(q1:ℝ)):=by
       have:=Real.rpow_le_rpow (by positivity) HC hd.le
       rwa[← Real.rpow_mul (by positivity),inv_mul_cancel₀ hd.ne',Real.rpow_one] at this
     linarith
   rw[Real.rpow_sub hN,lt_div_iff₀ (Real.rpow_pos_of_pos hN _)] at Hi
   have:HX*(HX*t^(q1:ℝ)) < t^(q2:ℝ):=by linarith
   rw[inv_mul_eq_div,lt_div_iff₀ he];linarith
 choose Tsep hTsep hTsep_lt using fun qq:ho=>Hp qq.1 (mem_filter.mp qq.2).2
 set T₁:ℝ:=(insert Ta (univ.image Tsep)).max' (Finset.insert_nonempty _ _)
 have hO:Ta ≤ T₁ ∧ ∀ qq:ho,Tsep qq ≤ T₁:=
   ⟨Finset.le_max' _ Ta (Finset.mem_insert_self _ _),fun qq=>Finset.le_max' _ (Tsep qq)
       (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Tsep (mem_univ qq)))⟩
 obtain⟨p₀,HT,He⟩:=H8 T₁ hO.1
 set q₀:=Hf p₀
 have HW:q₀∈hE:=Finset.mem_image_of_mem Hf HT
 have he:0 < HX:=by linarith
 refine⟨q₀,T₁,HX⁻¹,HX,le_trans HS hO.1,inv_pos.mpr he,
   by nlinarith [inv_mul_cancel₀ he.ne'],fun t ht => ?_⟩
 obtain⟨pt,HY,H9⟩:=H8 t (le_trans hO.1 ht)
 by_cases HJ:Hf pt=q₀
 · rwa[HJ] at H9
 · exfalso
   have hr : ∀ s≥T₁,∀ q1∈hE,∀ q2∈hE,q1 < q2→
       HX*s^(q1:ℝ) < HX⁻¹ * s^(q2:ℝ):=by
     intro s hs q1 HH q2 HN HL
     let qq:ho:=⟨(q1,q2),mem_filter.mpr ⟨Finset.mem_product.mpr ⟨HH,HN⟩,HL⟩⟩
     exact hTsep_lt qq s (le_trans (hO.2 qq) hs)
   let Aset:Set ℝ:={s∈Set.Icc T₁ t | HX⁻¹ * s^(q₀:ℝ) ≤ |g s| ∧
     |g s| ≤ HX*s^(q₀:ℝ)}
   let Bset:Set ℝ := ⋃ q∈hE.erase q₀,{s∈Set.Icc T₁ t | HX⁻¹ * s^(q:ℝ) ≤ |g s| ∧ |g s| ≤ HX*s^(q:ℝ)}
   have Hh:Set.Icc T₁ t⊆Aset ∪ Bset:=by
     intro s hs
     obtain⟨ps,HG,H4⟩:=H8 s (le_trans hO.1 hs.1)
     by_cases HE:Hf ps=q₀
     · left;exact⟨hs,HE▸H4⟩
     · right;exact Set.mem_biUnion (mem_erase.mpr ⟨HE,Finset.mem_image_of_mem _ HG⟩)
        ⟨hs,H4⟩
   have hn:Disjoint Aset Bset:=by
     rw[Set.disjoint_left]
     intro s HB HO
     rcases Set.mem_iUnion₂.mp HO with ⟨q,hq,_,HH,HN⟩
     rcases mem_erase.mp hq with ⟨Ht,Ha⟩
     rcases lt_or_gt_of_ne Ht with HL | HM
     · linarith [hr s HB.1.1 q Ha q₀ HW HL,HB.2.1,HN]
     · linarith [hr s HB.1.1 q₀ HW q Ha HM,HB.2.2,HH]
   have hw:0 < T₁:=lt_of_lt_of_le zero_lt_one (le_trans Hv (le_trans HS hO.1))
   have h3 : ∀ q:ℚ,IsClosed
       {s∈Set.Icc T₁ t | HX⁻¹ * s^(q:ℝ) ≤ |g s| ∧ |g s| ≤ HX*s^(q:ℝ)}:=by
     intro q
     have HK:ContinuousOn (fun s => |g s|) (Set.Icc T₁ t):=hi.abs.mono fun s hs=>le_trans (le_trans HS hO.1) hs.1
     have Hw:ContinuousOn (fun s:ℝ=>s^(q:ℝ)) (Set.Icc T₁ t):=fun s hs=>
       (continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le hw hs.1).ne')).continuousWithinAt
     have h1:IsClosed (Set.Icc T₁ t ∩ {s:ℝ | 0 ≤ |g s| - HX⁻¹ * s^(q:ℝ)}):=
       (HK.sub (continuousOn_const.mul Hw)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
     have h2:IsClosed (Set.Icc T₁ t ∩ {s:ℝ | 0 ≤ HX*s^(q:ℝ) - |g s|}):=
       ((continuousOn_const.mul Hw).sub HK).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
     have Hq:{s∈Set.Icc T₁ t | HX⁻¹ * s^(q:ℝ) ≤ |g s| ∧ |g s| ≤ HX*s^(q:ℝ)}=
        (Set.Icc T₁ t ∩ {s:ℝ | 0 ≤ |g s| - HX⁻¹ * s^(q:ℝ)}) ∩
         (Set.Icc T₁ t ∩ {s:ℝ | 0 ≤ HX*s^(q:ℝ) - |g s|}):=by
       ext s
       exact⟨fun ⟨hI,a,b⟩=>⟨⟨hI,sub_nonneg.mpr a⟩,⟨hI,sub_nonneg.mpr b⟩⟩,fun ⟨⟨hI,a⟩,⟨_,b⟩⟩=>⟨hI,sub_nonneg.mp a,sub_nonneg.mp b⟩⟩
     rw[Hq];exact h1.inter h2
   have H6:IsClosed Aset:=h3 q₀
   have H3:IsClosed Bset:=(hE.erase q₀).finite_toSet.isClosed_biUnion
     fun q _=>h3 q
   have hH:T₁∈Set.Icc T₁ t ∩ Aset:=⟨⟨le_rfl,ht⟩,⟨le_rfl,ht⟩,He⟩
   have Hc:t∈Set.Icc T₁ t ∩ Bset:=
     ⟨⟨ht,le_rfl⟩,Set.mem_biUnion (mem_erase.mpr ⟨HJ,Finset.mem_image_of_mem _ HY⟩) ⟨⟨ht,le_rfl⟩,H9⟩⟩
   rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc
       Aset Bset H6 H3 Hh (by
        rw[hn.inter_eq,Set.inter_empty]) with hsubA | hsubB
   · exact Set.disjoint_left.mp hn (hsubA Hc.1) Hc.2
   · exact Set.disjoint_left.mp hn hH.2 (hsubB hH.1)
private lemma ak{T₁ c₀ C₀ c₁ C₁:ℝ}{q₀ q₁:ℚ} (hi:1 ≤ T₁)(hg:0 < c₁)(he:0 < C₀){f:ℝ→ℝ} (hf:ContDiffOn ℝ 1 f (Ici T₁))
  (hc : ∀ t≥T₁,c₀*t^(q₀:ℝ) ≤ |f t| ∧ |f t| ≤ C₀*t^(q₀:ℝ))
  (hk : ∀ t≥T₁,c₁*t^(q₁:ℝ) ≤ |deriv f t| ∧ |deriv f t| ≤ C₁*t^(q₁:ℝ)) :
  q₁+1 ≤ q₀:=by
 by_contra hl
 have hm:(q₀:ℝ)<(q₁:ℝ)+1:=by
  have:q₀ < q₁+1:=lt_of_not_ge hl
  exact_mod_cast this
 have h6 : ∀ t > T₁,c₁*min 1 ((2:ℝ)^(q₁:ℝ))*t^((q₁:ℝ)+1)≤
     C₀*(1+(2:ℝ)^(q₀:ℝ))*t^(q₀:ℝ):=by
  intro t ht
  have h4:0 < t:=by linarith
  have ha:Set.Icc t (2*t)⊆Ici T₁:=fun s hs=>le_trans ht.le hs.1
  have h5 : ∀ s∈Set.Ioo t (2*t),DifferentiableAt ℝ f s:=fun s hs=>
   (hf.contDiffAt (Ici_mem_nhds (lt_trans ht hs.1))).differentiableAt (by norm_num)
  let sl:ℝ:=(f (2*t)-f t)/t
  obtain⟨ξ,hξ,h3⟩:=exists_deriv_eq_zero (by linarith:t<2*t)
   ((hf.continuousOn.mono ha).sub (continuousOn_const.mul continuousOn_id))
   (show f t-sl*t=f (2*t)-sl*(2*t) by
     simp only[sl];field_simp [h4.ne'];ring)
  have h2:f (2*t)-f t=deriv f ξ * t:=by
   have hd:HasDerivAt (fun s=>f s-sl*s) (deriv f ξ - sl) ξ :=(h5 ξ hξ).hasDerivAt.sub (by simpa using (hasDerivAt_id ξ).const_mul sl)
   have h0:deriv f ξ = sl:=sub_eq_zero.mp (hd.deriv.symm.trans h3)
   rw[h0];simp only[sl];exact (div_mul_cancel₀ _ h4.ne').symm
  have hξ_ge:T₁ ≤ ξ := le_trans ht.le hξ.1.le
  have hξ_pos:0 < ξ :=by linarith
  have hξ_pow:min 1 ((2:ℝ)^(q₁:ℝ))*t^(q₁:ℝ) ≤ ξ ^ (q₁:ℝ):=by
   rcases le_or_gt 0 (q₁:ℝ) with hq | hq
   · calc min 1 ((2:ℝ)^(q₁:ℝ))*t^(q₁:ℝ)
       ≤ 1*t^(q₁:ℝ):=mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg h4.le _)
      _=t^(q₁:ℝ):=one_mul _
      _ ≤ ξ ^ (q₁:ℝ):=Real.rpow_le_rpow h4.le hξ.1.le hq
   · have h1:(2*t)^(q₁:ℝ) ≤ ξ ^ (q₁:ℝ):=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le hq.le
     rw[Real.mul_rpow (by norm_num) h4.le] at h1
     exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg h4.le _)) h1
  have hL:c₁*min 1 ((2:ℝ)^(q₁:ℝ))*t^((q₁:ℝ)+1) ≤ |f (2*t)-f t| :=by
   rw[h2,abs_mul,abs_of_pos h4,Real.rpow_add h4,Real.rpow_one]
   have h1:=(hk ξ hξ_ge).1
   calc
     c₁*min 1 ((2:ℝ)^(q₁:ℝ))*(t^(q₁:ℝ)*t)
      = (c₁*(min 1 ((2:ℝ)^(q₁:ℝ))*t^(q₁:ℝ)))*t:=by ring
     _≤(c₁ * ξ ^ (q₁:ℝ))*t:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_pow hg.le) h4.le
     _ ≤ |deriv f ξ| * t:=mul_le_mul_of_nonneg_right h1 h4.le
  have hR : |f (2*t)-f t| ≤ C₀*(1+(2:ℝ)^(q₀:ℝ))*t^(q₀:ℝ):=by
   have hj:=(hc (2*t) (by linarith)).2
   rw[Real.mul_rpow (by norm_num) h4.le] at hj
   have ho:=(hc t ht.le).2
   have h9 : |f (2*t)-f t| ≤ |f (2*t)| + |f t| :=by
     simpa [sub_eq_add_neg] using abs_add_le (f (2*t)) (-f t)
   linarith
  exact hL.trans hR
 set α := c₁*min 1 ((2:ℝ)^(q₁:ℝ))
 set β := C₀*(1+(2:ℝ)^(q₀:ℝ))
 have hα : 0 < α := mul_pos hg (lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _))
 have hβ : 0 < β := mul_pos he (by positivity)
 set d:=(q₁:ℝ)+1-(q₀:ℝ)
 have hd:0 < d:=sub_pos.mpr hm
 set t:=max (T₁+1) ((β / α + 1)^d⁻¹)
 have ht:T₁ < t:=lt_of_lt_of_le (by linarith) (le_max_left _ _)
 have h4:0 < t:=by linarith
 have h:=h6 t ht
 have hn : β / α + 1 ≤ t^d:=by
  have hh:(β / α + 1)^d⁻¹ ≤ t:=le_max_right (T₁+1) _
  have:=Real.rpow_le_rpow (by positivity) hh hd.le
  rwa[← Real.rpow_mul (by positivity),inv_mul_cancel₀ hd.ne',Real.rpow_one] at this
 have h8:t^((q₁:ℝ)+1)=t^d*t^(q₀:ℝ):=by
  rw[← Real.rpow_add h4];congr 1;simp[d]
 rw[h8] at h
 have hb:0 < t^(q₀:ℝ):=Real.rpow_pos_of_pos h4 _
 have h' : α * t^d ≤ β := le_of_mul_le_mul_right (by linarith) hb
 have : α * (β / α + 1) ≤ β := le_trans (mul_le_mul_of_nonneg_left hn hα.le) h'
 have h7 : α * (β / α + 1) = β + α :=by field_simp [hα.ne']
 linarith
private lemma al{S:Finset ℕ}{r N:ℕ}{L:ℝ}(hL:0 < L) (hl : ∀ x∈S,x ≤ N) (hc : ∀ ns:Fin (r+2)→ℕ,StrictMono ns→(∀ i,ns i∈S)→
    L≤(ns (Fin.last (r+1)):ℝ)-(ns 0:ℝ)) :
   (S.card:ℝ)≤(r+1:ℝ)*((N:ℝ)/L+1):=by
 set hn:=S.sort (· ≤ ·)
 have h9:hn.length=S.card:=Finset.length_sort _
 have hm:hn.Pairwise (· < ·):=
   List.pairwise_iff_getElem.mpr fun i j hi hj hij=>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) i j hi hj hij)
     fun ho=>absurd ((S.sort_nodup (· ≤ ·)).getElem_inj_iff.mp ho) hij.ne
 have he : ∀ i (hi:i < hn.length),hn[i]∈S:=fun i hi=>(Finset.mem_sort (· ≤ ·)).mp (getElem_mem hi)
 have hf : ∀ q:ℕ,(hq:q*(r+1) < hn.length)→
    (q:ℝ)*L≤(hn[q*(r+1)]'hq:ℝ)-(hn[0]'(by omega):ℝ):=by
   intro q
   induction q with
   | zero=>intro _;simp
   | succ q ih=>
     intro hq
     have hq':q*(r+1) < hn.length:=by
      have:q*(r+1)<(q+1)*(r+1):=by
       rw[Nat.succ_mul];exact Nat.lt_add_of_pos_right (Nat.succ_pos r)
      omega
     have h1:=ih hq'
     have hb : ∀ i:Fin (r+2),q*(r+1)+i.val < hn.length:=fun i=>by
      have hi:=i.isLt
      have ha:(q+1)*(r+1)=q*(r+1)+(r+1):=Nat.succ_mul q (r+1)
      omega
     let ns:Fin (r+2)→ℕ:=fun i=>hn[q*(r+1)+i.val]'(hb i)
     have hs:StrictMono ns:=fun a b hr=>by
      have hab':a.val < b.val:=hr
      exact List.pairwise_iff_getElem.mp hm _ _ (hb a) (hb b) (by omega)
     have hg:=hc ns hs (fun i=>he _ (hb i))
     have h6:ns (Fin.last (r+1))=hn[(q+1)*(r+1)]'hq:=by
      simp only[ns,Fin.val_last];congr 1
      exact (Nat.succ_mul q (r+1)).symm
     have h0:ns 0=hn[q*(r+1)]'hq':=by simp[ns]
     rw[h6,h0] at hg
     push_cast;linarith
 by_cases hh:S.card ≤ r+1
 · have h1:(S.card:ℝ)≤(r+1:ℝ):=by exact_mod_cast hh
   have h2:0≤(N:ℝ)/L:=div_nonneg (Nat.cast_nonneg N) hL.le
   nlinarith
 · set q:ℕ:=(S.card-1)/(r+1)
   have h7:q*(r+1) < hn.length:=by
    rw[h9]
    have:q*(r+1) ≤ S.card-1:=Nat.div_mul_le_self (S.card-1) (r+1)
    omega
   have ht:=hf q h7
   have hd:(hn[q*(r+1)]'h7:ℝ) ≤ N:=Nat.cast_le.mpr (hl _ (he _ h7))
   have h8:(0:ℝ)≤(hn[0]'(by omega):ℝ):=Nat.cast_nonneg _
   have hk:(q:ℝ)≤(N:ℝ)/L:=(le_div_iff₀ hL).mpr (by linarith)
   have h4:S.card≤(q+1)*(r+1):=by
    have hu:=Nat.div_add_mod (S.card-1) (r+1)
    have hv:(S.card-1) % (r+1) < r+1:=Nat.mod_lt (S.card-1) (Nat.succ_pos r)
    change (r+1)*q+(S.card-1) % (r+1)=S.card-1 at hu
    have hp:(r+1)*q=q*(r+1):=Nat.mul_comm _ _
    have h5:(q+1)*(r+1)=q*(r+1)+(r+1):=Nat.succ_mul q (r+1)
    omega
   have h3:(S.card:ℝ)≤(r+1:ℝ)*((q:ℝ)+1):=by
    have:(S.card:ℝ)≤((q+1)*(r+1):ℕ):=Nat.cast_le.mpr h4
    push_cast at this;linarith
   exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
private lemma am{r:ℕ}{T₀ C θ : ℝ} (hT:1 ≤ T₀)(hC:0 < C)(hθ : 0 < θ){f:ℝ→ℝ} (H3:ContDiffOn ℝ r f (Ici T₀))
  (hQ : ∀ t≥T₀,0 < |iteratedDeriv r f t| ∧ |iteratedDeriv r f t| ≤ C*t^(-θ)) :
  ∀ ε : ℝ,0 < ε → ∃ N₀:ℕ,∀ N≥N₀, (((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,f (τ : ℝ)=z)).card:ℝ) ≤ ε * N:=by
 cases r with
 | zero=>
   set T₁:=max T₀ ((C+1) ^ θ⁻¹)
   have hA : ∀ τ : ℕ,T₁<(τ : ℝ) → ¬∃ z:ℤ,f (τ : ℝ)=z:=by
    intro τ hτ ⟨z,hz⟩
    have hτT:T₀ ≤ τ := le_trans (le_max_left _ _) hτ.le
    have hτ_pos:(0:ℝ) < τ :=by linarith
    obtain⟨hO,hV⟩:=hQ τ hτT
    simp only[iteratedDeriv_zero] at hO hV
    have hG:C<(τ : ℝ) ^ θ :=by
      have h1:(C+1) ^ θ⁻¹ ≤ (τ : ℝ):=le_trans (le_max_right _ _) hτ.le
      have h2:=Real.rpow_le_rpow (by positivity) h1 hθ.le
      rw[← Real.rpow_mul (by positivity),inv_mul_cancel₀ hθ.ne',Real.rpow_one] at h2;linarith
    have hP : |f τ| < 1:=by
      rw[Real.rpow_neg hτ_pos.le,← div_eq_mul_inv] at hV;exact lt_of_le_of_lt hV ((div_lt_one (Real.rpow_pos_of_pos hτ_pos _)).mpr hG)
    rw[hz,← Int.cast_abs] at hO hP
    have hW:(1:ℤ) ≤ |z| :=by
      have:(0:ℤ) < |z| :=by exact_mod_cast hO
      omega
    have:(|z| : ℝ)<(1:ℤ):=by simpa using hP
    exact not_le_of_gt (by exact_mod_cast this : |z| < 1) hW
   intro ε hε
   set K:=Nat.floor T₁+1
   refine⟨Nat.ceil ((K:ℝ) / ε)+1,fun N hN => ?_⟩
   have hL:(Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,f τ = z)⊆Icc 1 K:=by
    intro τ hτ
    rcases mem_filter.mp hτ with ⟨hI,hz⟩
    refine mem_Icc.mpr ⟨(mem_Icc.mp hI).1,?_⟩
    by_contra H5
    have:T₁<(τ : ℝ):=by
      have h1:T₁<(K:ℝ):=by simp[K];exact Nat.lt_floor_add_one T₁
      have h2:(K:ℝ)≤(τ : ℝ):=by exact_mod_cast (show K ≤ τ by omega)
      linarith
    exact hA τ this hz
   have hw:(((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,f τ = z)).card:ℝ) ≤ K:=by
    have:=card_le_card hL
    rw[Nat.card_Icc] at this;exact_mod_cast (show _ ≤ K by omega)
   have hS:(K:ℝ) ≤ ε * N:=by
    have:(K:ℝ) / ε ≤ N:=le_trans (Nat.le_ceil _) (by exact_mod_cast (show _ ≤ N by omega))
    rw[div_le_iff₀ hε] at this;linarith
   exact hw.trans hS
 | succ r=>
   set E:ℕ:=(r+1)*(r+2)/2
   have hl:1 ≤ E:=by
    have:2≤(r+1)*(r+2):=by nlinarith
    omega
   set δ : ℝ:=min (1/2) (θ / (E:ℝ))
   have hδ_pos:0 < δ := lt_min (by norm_num) (div_pos hθ (by positivity))
   have hδ_half : δ ≤ 1/2:=min_le_left _ _
   set A:ℝ:=((r+1).factorial:ℝ)/C
   have hh:0 < A:=div_pos (by positivity) hC
   set η : ℝ:=min 1 (A^((E:ℝ)⁻¹))
   have hη_pos:0 < η := lt_min zero_lt_one (Real.rpow_pos_of_pos hh _)
   have hK : ∀(M:ℝ),T₀ ≤ M → ∀ ns:Fin (r+2)→ℕ,StrictMono ns→
      (∀ i,M≤(ns i:ℝ))→(∀ i,∃ z:ℤ,f (ns i)=z)→
      η * M ^ δ ≤ (ns (Fin.last (r+1)):ℝ)-(ns 0:ℝ):=by
    intro M hM ns hns hMle hfz
    have hg:0 < M:=by linarith
    let zs:Fin (r+2)→ℤ:=fun i=>(ns i:ℤ)
    have hU:StrictMono zs:=fun i j h=>Int.ofNat_lt.mpr (hns h)
    obtain⟨Z,hZ⟩:=ae f zs hU (fun i=>by simpa [zs] using hfz i)
    let xs:Fin (r+2)→ℝ:=fun i=>(ns i:ℝ)
    have H0:StrictMono xs:=fun i j h=>Nat.cast_lt.mpr (hns h)
    have hD:ContDiffOn ℝ (r+1:ℕ) f (Set.Icc (xs 0) (xs (Fin.last (r+1)))):=H3.mono fun s hs=>le_trans hM (le_trans (hMle 0) hs.1)
    obtain⟨ξ,hξ,hJ | hm⟩:=ai (r+1) f xs H0 hD
    · have hξ_ge:M ≤ ξ := le_trans (hMle 0) hξ.1
      obtain⟨hO,hV⟩:=hQ ξ (le_trans hM hξ_ge)
      have ho:ab f xs≠0:=by
       intro h0;rw[h0,mul_zero] at hJ;rw[← hJ,abs_zero] at hO;linarith
      have h9:ad xs≠0:=
       prod_ne_zero_iff.mpr fun p hp=>sub_ne_zero.mpr (H0 (mem_filter.mp hp).2).ne'
      have hE:Z≠0:=by
       intro h0
       have:ad xs*ab f xs=0:=by simpa [xs,zs,h0] using hZ
       exact mul_ne_zero h9 ho this
      have hq:(1:ℝ) ≤ |ad xs| * |ab f xs| :=by
       rw[← abs_mul]
       have:ad xs*ab f xs=(Z:ℝ):=by simpa [xs,zs] using hZ
       rw[this,← Int.cast_abs];exact_mod_cast Int.one_le_abs hE
      have ht : |ab f xs| ≤ A⁻¹ * M^(-θ):=by
       have h7:(0:ℝ)<(r+1).factorial:=by positivity
       have h1 : |ab f xs| = |iteratedDeriv (r+1) f ξ| / (r+1).factorial:=by
        rw[← hJ,abs_mul,abs_of_pos h7,mul_div_cancel_left₀ _ h7.ne']
       have h2 : ξ ^ (-θ) ≤ M^(-θ):=Real.rpow_le_rpow_of_nonpos hg hξ_ge (neg_nonpos.mpr hθ.le)
       rw[h1,div_le_iff₀ h7]
       calc
        |iteratedDeriv (r+1) f ξ| ≤ C * ξ ^ (-θ):=hV
        _ ≤ C*M^(-θ):=mul_le_mul_of_nonneg_left h2 hC.le
        _=A⁻¹ * M^(-θ)*(r+1).factorial:=by
          simp only[A,inv_div];field_simp [h7.ne']
      have ha : |ad xs| ≤ (xs (Fin.last (r+1))-xs 0)^E:=ag xs H0
      have hB:A*M ^ θ ≤ (xs (Fin.last (r+1))-xs 0)^E:=by
       have h1:(1:ℝ)≤(xs (Fin.last (r+1))-xs 0)^E*(A⁻¹ * M^(-θ)):=
        hq.trans (mul_le_mul ha ht (abs_nonneg _) (pow_nonneg (sub_nonneg.mpr (H0.monotone (Fin.zero_le _))) _))
       have hX:0 < M ^ θ := Real.rpow_pos_of_pos hg θ
       rw[Real.rpow_neg hg.le] at h1
       have h2:=mul_le_mul_of_nonneg_left h1 (mul_pos hh hX).le
       have:(A*M ^ θ)*((xs (Fin.last (r+1))-xs 0)^E*(A⁻¹ * (M ^ θ)⁻¹))=
         (xs (Fin.last (r+1))-xs 0)^E:=by
        field_simp [hh.ne',hX.ne']
       linarith
      have h8:0 ≤ xs (Fin.last (r+1))-xs 0:=sub_nonneg.mpr (H0.monotone (Fin.zero_le _))
      have hy:(E:ℝ)≠0:=by positivity
      have hu:=Real.rpow_le_rpow (by positivity) hB (by positivity:(0:ℝ)≤(E:ℝ)⁻¹)
      rw[← Real.rpow_natCast (_-_),← Real.rpow_mul h8,mul_inv_cancel₀ hy,Real.rpow_one,Real.mul_rpow hh.le (Real.rpow_nonneg hg.le _),
       ← Real.rpow_mul hg.le,← div_eq_mul_inv] at hu
      have H1:1 ≤ M:=le_trans hT hM
      calc
       η * M ^ δ ≤ A^((E:ℝ)⁻¹)*M^(θ / (E:ℝ)):=
         mul_le_mul (min_le_right _ _)
          (Real.rpow_le_rpow_of_exponent_le H1 (min_le_right _ _))
          (Real.rpow_nonneg hg.le _) (by positivity)
       _ ≤ xs (Fin.last (r+1))-xs 0:=hu
    · omega
   intro ε hε
   set ε':ℝ:=min (1/2) (ε / 3)
   have hε'_pos:0 < ε':=lt_min (by norm_num) (by linarith)
   set B:ℝ:=(r+1:ℝ)/(η * ε' ^ δ)
   have hd:0 < B:=div_pos (by positivity) (mul_pos hη_pos (Real.rpow_pos_of_pos hε'_pos _))
   set N₁:ℝ:=max (T₀ / ε'+1)
    (max ((1 / η) ^ δ⁻¹ / ε'+1) (max ((3*B / ε + 1) ^ δ⁻¹) (3*(r+1:ℝ) / ε + 1)))
   refine⟨Nat.ceil N₁+1,fun N hN => ?_⟩
   have hF:N₁≤(N:ℝ):=le_trans (Nat.le_ceil N₁) (by exact_mod_cast (show Nat.ceil N₁ ≤ N by omega))
   have h1:T₀ / ε' < N:=lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_left _ _) hF)
   have hn:max ((1 / η) ^ δ⁻¹ / ε'+1)
      (max ((3*B / ε + 1) ^ δ⁻¹) (3*(r+1:ℝ) / ε + 1)) ≤ N:=
    le_trans (le_max_right _ _) hF
   have hf:max ((3*B / ε + 1) ^ δ⁻¹) (3*(r+1:ℝ) / ε + 1) ≤ N:=le_trans (le_max_right _ _) hn
   have h3:(3*B / ε + 1) ^ δ⁻¹ ≤ N:=le_trans (le_max_left _ _) hf
   have h4:3*(r+1:ℝ) / ε < N:=lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hf)
   set M:ℝ := ε'*N
   have hv:T₀ ≤ M:=by have:=(div_lt_iff₀ hε'_pos).mp h1;linarith
   have hg:0 < M:=by linarith
   set L:ℝ := η * M ^ δ
   have hr:0 < L:=mul_pos hη_pos (Real.rpow_pos_of_pos hg _)
   set H:=(Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,f τ = z)
   set H_lo:=H.filter (fun τ : ℕ=>(τ : ℝ) < M)
   set H_hi:=H.filter (fun τ : ℕ => ¬((τ : ℝ) < M))
   have hi:H.card=H_lo.card+H_hi.card:=(Finset.card_filter_add_card_filter_not _).symm
   have h5:(H_lo.card:ℝ) ≤ M:=by
    have hL:H_lo⊆Icc 1 (Nat.floor M):=fun τ hτ => by
      rcases mem_filter.mp hτ with ⟨hH,H4⟩
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hH).1).1,Nat.le_floor H4.le⟩
    have hc:H_lo.card ≤ Nat.floor M:=by
      have:=card_le_card hL;rw[Nat.card_Icc] at this;omega
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le hg.le)
   have h6:(H_hi.card:ℝ)≤(r+1:ℝ)*((N:ℝ)/L+1):=
    al hr
      (fun x hx=>(mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2)
      (fun ns hns hnsS=>hK M hv ns hns (fun i=>not_lt.mp (mem_filter.mp (hnsS i)).2) (fun i=>(mem_filter.mp (mem_filter.mp (hnsS i)).1).2))
   have hk:(0:ℝ) < N:=pos_of_mul_pos_right hg hε'_pos.le
   have hj:M≤(ε / 3)*N:=mul_le_mul_of_nonneg_right (min_le_right _ _) hk.le
   have he:(r+1:ℝ)*((N:ℝ)/L)≤(ε / 3)*N:=by
    have H2:(r+1:ℝ)*((N:ℝ)/L)=B*(N:ℝ)^(1 - δ):=by
      simp only[L,M,B];rw[Real.mul_rpow hε'_pos.le hk.le,Real.rpow_sub hk,Real.rpow_one]
      field_simp [hη_pos.ne',(Real.rpow_pos_of_pos hε'_pos δ).ne',(Real.rpow_pos_of_pos hk δ).ne']
    rw[H2]
    have hY:3*B / ε ≤ (N:ℝ) ^ δ :=by
      have:=Real.rpow_le_rpow (by positivity) h3 hδ_pos.le
      rw[← Real.rpow_mul (by positivity),inv_mul_cancel₀ hδ_pos.ne',Real.rpow_one] at this;linarith
    have hR:B≤(ε / 3)*(N:ℝ) ^ δ :=by
      have:=(div_le_iff₀ hε).mp hY;linarith
    calc
      B*(N:ℝ)^(1 - δ)
       ≤ ((ε / 3)*(N:ℝ) ^ δ)*(N:ℝ)^(1 - δ):=mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hk.le _)
      _=(ε / 3)*((N:ℝ) ^ δ * (N:ℝ)^(1 - δ)):=by ring
      _=(ε / 3)*N:=by rw[← Real.rpow_add hk];simp
   have hb:(r+1:ℝ)≤(ε / 3)*N:=by
    have:=(div_lt_iff₀ hε).mp h4;linarith
   rw[hi,Nat.cast_add];linarith [h5,h6]
private noncomputable def an(R:ℤ[X][X])(t z:ℝ):ℝ:=(R.map (eval₂RingHom (_Z ℝ) t)).eval z
private noncomputable def ao(R:ℤ[X][X]):ℤ[X][X]:=derivative R
private noncomputable def ap(R:ℤ[X][X]):ℤ[X][X]:=R.sum fun n p=>monomial n (derivative p)
private lemma aq(R:ℤ[X][X])(t z:ℝ) : an R t z= ∑ j∈range (R.natDegree+1), ((R.coeff j).map (_Z ℝ)).eval t*z^j:=by
 unfold an;rw[eval_map,eval₂_eq_sum_range];refine sum_congr rfl fun j _ => ?_
 rw[Polynomial.coe_eval₂RingHom,eval₂_eq_eval_map]
private lemma ar(P Q:ℤ[X][X])(t z:ℝ) : an (P-Q) t z=an P t z-an Q t z:=by
 simp[an,Polynomial.map_sub,eval_sub]
private lemma au(P Q:ℤ[X][X])(t z:ℝ) : an (P*Q) t z=an P t z*an Q t z:=by
 simp[an,Polynomial.map_mul,eval_mul]
private lemma av(t z:ℝ):an X t z=z:=by
 simp[an]
private lemma aw(k:ℤ)(t z:ℝ):an (k:ℤ[X][X]) t z=(k:ℝ):=by
 simp[an]
private lemma az(R:ℤ[X][X])(t z:ℝ) : an (ao R) t z= (derivative (R.map (eval₂RingHom (_Z ℝ) t))).eval z:=by
 unfold an ao;rw[derivative_map]
private lemma aA(R:ℤ[X][X])(j:ℕ) : (ap R).coeff j=derivative (R.coeff j):=by
 unfold ap
 simp only[Polynomial.sum_def,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',Polynomial.mem_support_iff];by_cases h:R.coeff j=0 <;> simp[h]
private lemma aC(R:ℤ[X][X]) : Continuous (fun p:ℝ×ℝ=>an R p.1 p.2):=by
 have:(fun p:ℝ×ℝ=>an R p.1 p.2)=fun p=>
   ∑ j∈range (R.natDegree+1),(∑ i∈range ((R.coeff j).natDegree+1),((R.coeff j).coeff i:ℝ)*p.1^i)*p.2^j:=by
  ext ⟨t,z⟩
  rw[aq];refine sum_congr rfl fun j _ => ?_
  congr 1
  rw[eval_map,eval₂_eq_sum_range]
  simp
 rw[this]
 exact continuous_finsetSum _ fun j _=>
  (continuous_finsetSum _ fun i _=>continuous_const.mul (continuous_fst.pow i)).mul (continuous_snd.pow j)
private lemma aD(P:ℤ[X][X]){f:ℝ→ℝ}{t f':ℝ} (hf:HasDerivAt f f' t) : HasDerivAt (fun s=>an P s (f s))
    (an (ap P) t (f t)+an (ao P) t (f t)*f') t:=by
 have h5:(fun s=>an P s (f s))=fun s=>
    ∑ j∈range (P.natDegree+1),((P.coeff j).map (_Z ℝ)).eval s*f s^j:=by
  ext s;exact aq P s (f s)
 rw[h5]
 have h3:HasDerivAt
    (fun s => ∑ j∈range (P.natDegree+1),((P.coeff j).map (_Z ℝ)).eval s*f s^j)
    (∑ j∈range (P.natDegree+1),((derivative ((P.coeff j).map (_Z ℝ))).eval t*f t^j+
       ((P.coeff j).map (_Z ℝ)).eval t*((j:ℝ)*f t^(j-1)*f'))) t:=by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1:HasDerivAt (fun s=>((P.coeff j).map (_Z ℝ)).eval s)
     ((derivative ((P.coeff j).map (_Z ℝ))).eval t) t:=
    ((P.coeff j).map (_Z ℝ)).hasDerivAt t
  have h2:HasDerivAt (fun s=>f s^j) ((j:ℝ)*f t^(j-1)*f') t:=hf.pow j
  exact h1.mul h2
 convert h3 using 1
 rw[sum_add_distrib];congr 1
 ·
  rw[aq]
  have h6:(ap P).natDegree ≤ P.natDegree:=by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw[aA,_z hn,derivative_zero]
  rw[Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h6 1))]
  · refine sum_congr rfl fun j _ => ?_
    rw[aA,derivative_map]
  · intro j _ hj
    have h4:(ap P).natDegree < j:=by simp at hj;omega
    have hc:derivative (P.coeff j)=0:=by rw[← aA];exact _z h4
    simp[aA,hc]
 ·
  rw[aq,sum_mul]
  cases hd:P.natDegree with
  | zero=>rw[eq_C_of_natDegree_eq_zero hd];simp[ao]
  | succ d=>
     symm
     rw[Finset.sum_range_succ'];rw[Nat.cast_zero,zero_mul,zero_mul,mul_zero,add_zero]
     symm
     have h6:(ao P).natDegree ≤ d:=by
       have:(ao P).natDegree ≤ P.natDegree-1:=Polynomial.natDegree_derivative_le P
       omega
     rw[Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h6 1))]
     · refine sum_congr rfl fun j _ => ?_
       simp[ao,coeff_derivative];ring
     · intro j _ hj
       have h4:(ao P).natDegree < j:=by simp at hj;omega
       have hc:(ao P).coeff j=0:=_z h4
       rw[ao,coeff_derivative] at hc
       have h0:P.coeff (j+1)=0:=(mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero j)
       simp[ao,coeff_derivative,h0]
private lemma aE(R:ℤ[X][X]){T₀:ℝ}{f:ℝ→ℝ} (he:ContinuousOn f (Ici T₀)) (ha : ∀ t≥T₀,an R t (f t)=0) (h8 : ∀ t≥T₀,an (ao R) t (f t)≠0)
  {t:ℝ}(ht:T₀ < t) :
  HasDerivAt f (-an (ap R) t (f t)/an (ao R) t (f t)) t:=by
 let h3 (k:ℕ) (a b:ℝ):ℝ := ∑ l∈range k,a^l*b^(k-1-l)
 have h2 : ∀(k:ℕ) (a b:ℝ),a^k-b^k=(a-b)*h3 k a b:=by
  intro k a b;rw[mul_comm];exact (geom_sum₂_mul a b k).symm
 have h4 : ∀(k:ℕ) (a:ℝ),h3 k a a=(k:ℝ)*a^(k-1):=by
  intro k a
  cases k with
  | zero=>simp[h3]
  | succ k=>
     simp only[h3,Nat.add_sub_cancel]
     have : ∀ l∈range (k+1),a^l*a^(k-l)=a^k:=fun l hl=>by
       rw[← pow_add];congr 1;have:=mem_range.mp hl;omega
     rw[sum_congr rfl this,sum_const,card_range,nsmul_eq_mul]
 let h1 (p:ℤ[X]) (s:ℝ):ℝ:= ∑ i∈range (p.natDegree+1),(p.coeff i:ℝ)*h3 i s t
 let A (s:ℝ):ℝ:= ∑ j∈range (R.natDegree+1),h1 (R.coeff j) s*f s^j
 let B (s:ℝ):ℝ:=
  ∑ j∈range (R.natDegree+1),((R.coeff j).map (_Z ℝ)).eval t*h3 j (f s) (f t)
 have h7 : ∀ s,an R s (f s)-an R t (f t)=
    A s*(s-t)+B s*(f s-f t):=by
  intro s
  simp only[aq,A,B,sum_mul,← sum_add_distrib,← sum_sub_distrib];refine sum_congr rfl fun j _ => ?_
  have hp:((R.coeff j).map (_Z ℝ)).eval s -
     ((R.coeff j).map (_Z ℝ)).eval t=h1 (R.coeff j) s*(s-t):=by
    simp only[eval_map,eval₂_eq_sum_range,h1,sum_mul,← sum_sub_distrib];refine sum_congr rfl fun i _ => ?_
    have:=h2 i s t;ring_nf;linear_combination (R.coeff j).coeff i*this
  have hz:=h2 j (f s) (f t)
  calc
    ((R.coeff j).map (_Z ℝ)).eval s*f s^j -
       ((R.coeff j).map (_Z ℝ)).eval t*f t^j
     = (((R.coeff j).map (_Z ℝ)).eval s - ((R.coeff j).map (_Z ℝ)).eval t)*f s^j+
       ((R.coeff j).map (_Z ℝ)).eval t*(f s^j-f t^j):=by ring
    _=h1 (R.coeff j) s*f s^j*(s-t)+
       ((R.coeff j).map (_Z ℝ)).eval t*h3 j (f s) (f t)*(f s-f t):=by rw[hp,hz];ring
 have hb:ContinuousAt f t:=he.continuousAt (Ici_mem_nhds ht)
 have hu:A t=an (ap R) t (f t):=by
  simp only[A,h1,h4]
  have hm : ∀ j,∑ i∈range ((R.coeff j).natDegree+1),((R.coeff j).coeff i:ℝ)*((i:ℝ)*t^(i-1))=
     ((derivative (R.coeff j)).map (_Z ℝ)).eval t:=by
    intro j
    set p:=R.coeff j
    cases hd:p.natDegree with
    | zero=>rw[eq_C_of_natDegree_eq_zero hd];simp
    | succ d=>
       rw[Finset.sum_range_succ'];simp only[Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel];rw[eval_map,eval₂_eq_sum_range]
       have hk:(derivative p).natDegree ≤ d:=by
         have:=Polynomial.natDegree_derivative_le p;omega
       symm
       rw[Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hk 1))]
       · refine sum_congr rfl fun i _ => ?_
         simp[coeff_derivative];ring
       · intro i _ hi
         have hr:(derivative p).natDegree < i:=by simp at hi;omega
         have hc:(derivative p).coeff i=0:=_z hr
         rw[coeff_derivative] at hc
         have h0:p.coeff (i+1)=0:=(mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero i)
         simp[coeff_derivative,h0]
  simp_rw[hm];rw[aq]
  have hk:(ap R).natDegree ≤ R.natDegree:=
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>by
     rw[aA,_z hn,derivative_zero]
  symm
  rw[Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hk 1))]
  · exact sum_congr rfl fun j _=>by rw[aA]
  · intro j _ hj
    have hr:(ap R).natDegree < j:=by simp at hj;omega
    have hc:derivative (R.coeff j)=0:=by rw[← aA];exact _z hr
    simp[aA,hc]
 have hq:B t=an (ao R) t (f t):=by
  simp only[B,h4];rw[aq]
  cases hd:R.natDegree with
  | zero=>rw[eq_C_of_natDegree_eq_zero hd];simp[ao]
  | succ d=>
     rw[Finset.sum_range_succ'];simp only[Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel]
     have hk:(ao R).natDegree ≤ d:=by
       have:(ao R).natDegree ≤ R.natDegree-1:=Polynomial.natDegree_derivative_le R
       omega
     symm
     rw[Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hk 1))]
     · refine sum_congr rfl fun j _ => ?_
       simp[ao,coeff_derivative];ring
     · intro j _ hj
       have hr:(ao R).natDegree < j:=by simp at hj;omega
       have hc:(ao R).coeff j=0:=_z hr
       rw[ao,coeff_derivative] at hc
       have h0:R.coeff (j+1)=0:=(mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero j)
       simp[ao,coeff_derivative,h0]
 have h5:ContinuousAt A t:=
  tendsto_finsetSum _ fun j _=>
    (tendsto_finsetSum _ fun i _=>
     tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _=>(continuousAt_id.pow l).mul tendsto_const_nhds)).mul (hb.pow j)
 have h6:ContinuousAt B t:=
  tendsto_finsetSum _ fun j _=>
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _=>(hb.pow l).mul tendsto_const_nhds)
 have h9:B t≠0:=hq▸h8 t ht.le
 rw[hasDerivAt_iff_tendsto_slope]
 have hh:Filter.Tendsto (fun s => -A s/B s) (nhdsWithin t {t}ᶜ)
    (nhds (-an (ap R) t (f t)/an (ao R) t (f t))):=by
  rw[← hu,← hq];exact ((h5.neg.div h6 h9).tendsto).mono_left nhdsWithin_le_nhds
 refine hh.congr' ?_
 have hf : ∀ᶠ s in nhds t,B s≠0:=h6.eventually_ne h9
 have hg : ∀ᶠ s in nhds t,T₀ ≤ s:=(eventually_gt_nhds ht).mono fun s hs=>hs.le
 filter_upwards [nhdsWithin_le_nhds (hf.and hg),self_mem_nhdsWithin] with s ⟨hBs,hsT⟩ ho
 have hst':s-t≠0:=sub_ne_zero.mpr ho
 have h0:A s*(s-t)+B s*(f s-f t)=0:=by
  rw[← h7 s,ha s hsT,ha t ht.le,sub_self]
 simp only[slope_def_field];rw[eq_div_iff hst',div_mul_eq_mul_div,div_eq_iff hBs];linarith
private noncomputable def aF(R:ℤ[X][X]):ℕ→ℤ[X][X]
 | 0=>X
 | r+1=>
  let N:=aF R r
  let DZ:=ao R
  let DT:=ap R
  (ap N*DZ-ao N*DT)*DZ -
   ((2*r:ℕ):ℤ[X][X])*N*(ap DZ*DZ-ao DZ*DT)
private lemma aG(R:ℤ[X][X]){T₀:ℝ}{f:ℝ→ℝ} (h8:ContinuousOn f (Ici T₀)) (h6 : ∀ t≥T₀,an R t (f t)=0) (h2 : ∀ t≥T₀,an (ao R) t (f t)≠0) :
  ∀ r:ℕ, (∀ t > T₀,HasDerivAt (iteratedDeriv r f) (an (aF R (r+1)) t (f t) / an (ao R) t (f t)^(2*(r+1))) t)∧ (∀ t > T₀,iteratedDeriv r f t=
    an (aF R r) t (f t)/an (ao R) t (f t)^(2*r))∧
   ContDiffOn ℝ r f (Ici (T₀+1)):=by
 have hk : ∀ t > T₀,HasDerivAt f
   (-an (ap R) t (f t)/an (ao R) t (f t)) t:=
  fun t ht=>aE R h8 h6 h2 ht
 have h7 : ∀(r:ℕ) {t:ℝ},T₀ < t→
   HasDerivAt (fun s=>an (aF R r) s (f s) / an (ao R) s (f s)^(2*r))
    (an (aF R (r+1)) t (f t) /
     an (ao R) t (f t)^(2*(r+1))) t:=by
  intro r t ht
  set N:=aF R r
  set DZ:=ao R
  set DT:=ap R
  have hf:an DZ t (f t)≠0:=h2 t ht.le
  have hh:=hk t ht
  have hN:=aD N hh
  have hD:=aD DZ hh
  cases r with
  | zero=>
    simp only[Nat.mul_zero,pow_zero,div_one]
    convert hN using 1
    simp only[aF,Nat.mul_zero,Nat.cast_zero,zero_mul,sub_zero,ar,au,N,DZ,DT]
    have hb:an (ao R) t (f t)≠0:=hf
    field_simp [hb];ring
  | succ r=>
    set e:ℕ:=2*(r+1)
    have he:HasDerivAt (fun s=>an DZ s (f s)^e)
      ((e:ℝ)*an DZ t (f t)^(e-1)*(an (ap DZ) t (f t)+an (ao DZ) t (f t)*(-an DT t (f t)/an DZ t (f t)))) t:=
     hD.pow e
    have hq:=hN.div he (pow_ne_zero e hf)
    refine hq.congr_deriv ?_
    change _=an ((ap N*DZ-ao N*DT)*DZ - ((2*(r+1):ℕ):ℤ[X][X])*N*(ap DZ*DZ-ao DZ*DT)) t (f t) /
     an DZ t (f t)^(2*(r+1+1))
    simp only[ar,au]
    have hj:1 ≤ e:=by omega
    have h1:an (((2*(r+1):ℕ):ℤ[X][X])) t (f t)=(e:ℝ):=by
     change an (((e:ℕ):ℤ):ℤ[X][X]) t (f t)=(e:ℝ)
     rw[aw];exact_mod_cast rfl
    rw[h1]
    have h4:2*(r+1+1)=e+2:=by omega
    have h5:(an DZ t (f t)^e)^2=an DZ t (f t)^(2*e):=by
     rw[← pow_mul,mul_comm]
    rw[h4,h5]
    set d:=an DZ t (f t)
    have hg:d^(2*e)=d^(e-1)*d^(e+1):=by
     rw[← pow_add];exact congr_arg (d ^ ·) (by omega)
    have ha:d^e=d^(e-1)*d:=by
     rw[← pow_succ];exact congr_arg (d ^ ·) (by omega)
    have hc:d^(e+2)=d^(e+1)*d:=by rw[pow_succ]
    field_simp [hf]
    rw[hg,ha,hc];ring
 have h0 : ∀ r:ℕ,(∀ t > T₀,iteratedDeriv r f t=
    an (aF R r) t (f t)/an (ao R) t (f t)^(2*r))∧
   (∀ t > T₀,HasDerivAt (iteratedDeriv r f) (an (aF R (r+1)) t (f t) /
     an (ao R) t (f t)^(2*(r+1))) t):=by
  intro r
  induction r with
  | zero=>
    have hi : ∀ t > T₀,iteratedDeriv 0 f t=
      an (aF R 0) t (f t)/an (ao R) t (f t)^0:=fun t _=>by
     simp[iteratedDeriv_zero,aF,av]
    refine⟨hi,fun t ht=>(h7 0 ht).congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_gt_nhds ht] with s hs using hi s hs
  | succ r ih=>
    have hi : ∀ t > T₀,iteratedDeriv (r+1) f t=
      an (aF R (r+1)) t (f t) /
       an (ao R) t (f t)^(2*(r+1)):=fun t ht=>by
     rw[iteratedDeriv_succ];exact (ih.2 t ht).deriv
    refine⟨hi,fun t ht=>(h7 (r+1) ht).congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_gt_nhds ht] with s hs using hi s hs
 have h3 : ∀ m:ℕ,ContDiffOn ℝ m f (Ioi T₀):=fun m=>by
  refine contDiffOn_of_differentiableOn_deriv fun r _ => ?_
  have h9:IsOpen (Ioi T₀):=isOpen_Ioi
  intro t ht
  have hd:iteratedDerivWithin r f (Ioi T₀) =ᶠ[nhds t] iteratedDeriv r f:=by
   filter_upwards [h9.mem_nhds ht] with s hs
   exact iteratedDerivWithin_of_isOpen h9 hs
  exact (((h0 r).2 t ht).congr_of_eventuallyEq hd).differentiableAt.differentiableWithinAt
 intro r
 exact⟨(h0 r).2,(h0 r).1,((h3 r).mono fun s hs=>by change T₀ < s;linarith [show T₀+1 ≤ s from hs])⟩
private lemma aH(R:ℤ[X][X])(Ha:R.Monic) {T₀:ℝ}(he : ∀ t≥T₀,∀ z:ℝ,an R t z=0→ an (ao R) t z≠0) : ∃(k:ℕ) (fs:Fin k→ℝ→ℝ),
     (∀ i,ContinuousOn (fs i) (Ici T₀))∧
     (∀ t≥T₀,∀ z:ℝ,an R t z=0 ↔ ∃ i,fs i t=z):=by
 set m:=R.natDegree
 let B (t:ℝ):ℝ:=1 + ∑ j∈range m,|((R.coeff j).map (_Z ℝ)).eval t|
 have hc:Continuous B:=by
   refine continuous_const.add (continuous_finsetSum _ fun j _=>Continuous.abs ?_)
   have HE:(fun t:ℝ=>((R.coeff j).map (_Z ℝ)).eval t)=
       fun t=>an (C (R.coeff j)) t 0:=by
     ext t;simp only[an,map_C,eval_C,Polynomial.coe_eval₂RingHom,eval₂_eq_eval_map]
   rw[HE];exact (aC _).comp (continuous_id.prodMk continuous_const)
 have h3 : ∀ t z:ℝ,an R t z=0 → |z| ≤ B t:=by
   intro t z hz
   by_cases Hw : |z| ≤ 1
   · have:0 ≤ ∑ j∈range m,|((R.coeff j).map (_Z ℝ)).eval t| :=
       sum_nonneg fun _ _=>abs_nonneg _
     simp only[B];linarith
   have hE:1 < |z| := lt_of_not_ge Hw
   have hG:0 < |z| :=by linarith
   cases hm0:m with
   | zero=>
       have Hp:R=1:=eq_one_of_monic_natDegree_zero Ha hm0
       simp[an,Hp] at hz
   | succ d=>
       rw[aq,show R.natDegree=d+1 from hm0,sum_range_succ] at hz
       have HH:R.coeff (d+1)=1:=by rw[← hm0];exact Ha.leadingCoeff
       simp only[HH,Polynomial.map_one,eval_one,one_mul] at hz
       have H6 : |z| ^ (d+1)≤
           (∑ j∈range (d+1),|((R.coeff j).map (_Z ℝ)).eval t|)*
            |z| ^ d:=by
         have Hq:z^(d+1)=
            -(∑ j∈range (d+1),((R.coeff j).map (_Z ℝ)).eval t*z^j):=
           eq_neg_of_add_eq_zero_right hz
         calc
           |z| ^ (d+1) = |z^(d+1)| := (abs_pow z _).symm
           _ = |∑ j∈range (d+1),((R.coeff j).map (_Z ℝ)).eval t*z^j| :=by rw[Hq,abs_neg]
           _ ≤ ∑ j∈range (d+1),
              |((R.coeff j).map (_Z ℝ)).eval t| * |z| ^ j:=by
             refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
             rw[abs_mul,abs_pow]
           _ ≤ ∑ j∈range (d+1),
              |((R.coeff j).map (_Z ℝ)).eval t| * |z| ^ d:=
             sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hE.le (lt_succ_iff.mp (mem_range.mp hj)))
              (abs_nonneg _)
           _=_:=(sum_mul _ _ _).symm
       rw[pow_succ'] at H6
       have Hv:=le_of_mul_le_mul_right H6 (pow_pos hG d)
       simp only[B,hm0];linarith
 let Rt (t:ℝ):ℝ[X]:=R.map (eval₂RingHom (_Z ℝ) t)
 have hv : ∀ t,Rt t≠0:=fun t=>(Ha.map _).ne_zero
 let h5 (t:ℝ):List ℝ:=(Rt t).roots.toFinset.sort (· ≤ ·)
 have hl : ∀ t z,z∈h5 t↔an R t z=0:=fun t z=>by
   simp[h5,Multiset.mem_toFinset,mem_roots (hv t),an,Rt]
 have hy : ∀ t,(h5 t).Pairwise (· < ·):=fun t=>
   List.pairwise_iff_getElem.mpr fun i j hi hj hij=>
     lt_of_le_of_ne
       (List.pairwise_iff_getElem.mp (((Rt t).roots.toFinset).pairwise_sort (· ≤ ·)) i j hi hj hij)
       fun h=>absurd ((((Rt t).roots.toFinset).sort_nodup (· ≤ ·)).getElem_inj_iff.mp h) hij.ne
 have hH : ∀ t₁≥T₀,∀ ε : ℝ,0 < ε → ∃ δ : ℝ,0 < δ ∧
     ∀ t≥T₀,|t-t₁| ≤ δ →
       (h5 t).length=(h5 t₁).length∧
         ∀(i:ℕ) (hi:i<(h5 t₁).length) (Hs:i<(h5 t).length),
           |(h5 t)[i]'Hs-(h5 t₁)[i]'hi| < ε :=by
   intro t₁ Hh ε hε
   set zs:=h5 t₁
   set k:=zs.length
   have hC:zs.Pairwise (· < ·):=hy t₁
   let Hf:Finset ℝ:=
     ((univ:Finset (Fin k × Fin k)).filter (fun p=>p.1 < p.2)).image
       (fun p=>(zs[p.2.val]-zs[p.1.val])/3)
   set η₀:ℝ:=(insert (min ε 1) Hf).min' (Finset.insert_nonempty _ _)
   have hη₀_pos:0 < η₀:=by
     rw[Finset.lt_min'_iff]
     intro x hx
     rcases mem_insert.mp hx with rfl | hx
     · exact lt_min hε zero_lt_one
     · rcases mem_image.mp hx with ⟨p,hp,rfl⟩
       have Hr:zs[p.1.val] < zs[p.2.val]:=
         List.pairwise_iff_getElem.mp hC p.1.val p.2.val p.1.isLt p.2.isLt
           (mem_filter.mp hp).2
       linarith
   have hη₀_ε : η₀ ≤ ε := le_trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) (min_le_left _ _)
   have hη₀_gap : ∀ a b:Fin k,a < b → zs[a.val] + η₀ < zs[b.val] - η₀:=by
     intro a b Hk
     have H3:(zs[b.val]-zs[a.val])/3∈insert (min ε 1) Hf:=
       Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ (a,b),Hk⟩))
     have Hv : η₀≤(zs[b.val]-zs[a.val])/3:=Finset.min'_le _ _ H3
     linarith
   have Hd : ∀ i:Fin k,∃ η δ : ℝ,0 < η ∧ η < η₀∧0 < δ ∧
       (∀ t,|t-t₁| ≤ δ → ∃! z,z∈Set.Ioo (zs[i.val] - η) (zs[i.val] + η)∧an R t z=0):=by
     intro i
     set zi:=zs[i.val]
     have h4:an R t₁ zi=0:=(hl t₁ zi).mp (getElem_mem i.isLt)
     set d0:=an (ao R) t₁ zi
     have Ho:d0≠0:=he t₁ Hh zi h4
     have hk:ContinuousAt (fun p:ℝ×ℝ=>an (ao R) p.1 p.2) (t₁,zi):=(aC (ao R)).continuousAt
     obtain⟨r₁,Hu,h9⟩:=Metric.continuousAt_iff.mp hk (|d0| / 2)
       (half_pos (abs_pos.mpr Ho))
     set η := min (η₀/2) (r₁/2)
     have hη_pos:0 < η := lt_min (half_pos hη₀_pos) (half_pos Hu)
     have hη_lt : η < η₀:=lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₀_pos)
     have hf : ∀ t z,|t-t₁| ≤ r₁/2 → |z-zi| ≤ η →
         (0 < d0→0 < an (ao R) t z)∧(d0<0 → an (ao R) t z<0):=by
       intro t z ht hz
       have hV:dist (t,z) (t₁,zi) < r₁:=by
         rw[Prod.dist_eq,max_lt_iff]
         exact⟨lt_of_le_of_lt ht (half_lt_self Hu),lt_of_le_of_lt (hz.trans (min_le_right _ _)) (half_lt_self Hu)⟩
       have hb : |an (ao R) t z-d0| < |d0| / 2:=h9 hV
       rw[abs_lt] at hb
       constructor <;> intro hs
       · rw[abs_of_pos hs] at hb;linarith
       · rw[abs_of_neg hs] at hb;linarith
     have h7 : ∀ t,|t-t₁| ≤ r₁/2→
         (0 < d0 → StrictMonoOn (an R t) (Set.Icc (zi - η) (zi + η)))∧
         (d0<0 → StrictAntiOn (an R t) (Set.Icc (zi - η) (zi + η))):=by
       intro t ht
       have hS : ∀ z,HasDerivAt (an R t) (an (ao R) t z) z:=fun z=>by
         rw[az];exact (Rt t).hasDerivAt z
       refine⟨fun hs=>strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun z _=>(hS z).continuousAt.continuousWithinAt) fun z hz => ?_,
         fun hs=>strictAntiOn_of_deriv_neg (convex_Icc _ _)
         (fun z _=>(hS z).continuousAt.continuousWithinAt) fun z hz => ?_⟩
       · rw[interior_Icc] at hz;rw[(hS z).deriv]
         exact (hf t z ht (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)).1 hs
       · rw[interior_Icc] at hz;rw[(hS z).deriv]
         exact (hf t z ht (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)).2 hs
     have hq:ContinuousAt (fun t=>an R t (zi - η)) t₁:=((aC R).comp (continuous_id.prodMk continuous_const)).continuousAt
     have hh:ContinuousAt (fun t=>an R t (zi + η)) t₁:=((aC R).comp (continuous_id.prodMk continuous_const)).continuousAt
     have hD:zi∈Set.Icc (zi - η) (zi + η):=⟨by linarith,by linarith⟩
     have hX:zi - η ∈ Set.Icc (zi - η) (zi + η):=⟨le_rfl,by linarith⟩
     have hQ:zi + η ∈ Set.Icc (zi - η) (zi + η):=⟨by linarith,le_rfl⟩
     have hK : |(t₁:ℝ)-t₁| ≤ r₁/2:=by simp;linarith
     rcases lt_or_gt_of_ne Ho with hneg | hpos
     · have hT:=(h7 t₁ hK).2 hneg
       have Ht:0 < an R t₁ (zi - η):=by
         rw[← h4];exact hT hX hD (by linarith)
       have Hl:an R t₁ (zi + η)<0:=by
         rw[← h4];exact hT hD hQ (by linarith)
       obtain⟨δL,hδL,HA⟩:=Metric.continuousAt_iff.mp hq _ (half_pos Ht)
       obtain⟨δU,hδU,Hy⟩:=Metric.continuousAt_iff.mp hh _ (half_pos (neg_pos.mpr Hl))
       set δ := min (r₁/2) (min (δL/2) (δU/2))
       refine⟨η,δ,hη_pos,hη_lt,lt_min (half_pos Hu) (lt_min (half_pos hδL) (half_pos hδU)),fun t ht => ?_⟩
       have HC:0 < an R t (zi - η):=by
         have:dist t t₁ < δL:=lt_of_le_of_lt
           (ht.trans (le_trans (min_le_right _ _) (min_le_left _ _))) (half_lt_self hδL)
         have:=(abs_lt.mp (HA this)).1;linarith
       have HI:an R t (zi + η)<0:=by
         have:dist t t₁ < δU:=lt_of_le_of_lt
           (ht.trans (le_trans (min_le_right _ _) (min_le_right _ _))) (half_lt_self hδU)
         have:=(abs_lt.mp (Hy this)).2;linarith
       have hg:=(h7 t (ht.trans (min_le_left _ _))).2 hneg
       have hw:(0:ℝ)∈Set.Icc (an R t (zi + η)) (an R t (zi - η)):=⟨HI.le,HC.le⟩
       obtain⟨z,hz,Hx⟩:=intermediate_value_Icc' (by linarith:zi - η ≤ zi + η)
         (((aC R).comp (continuous_const.prodMk continuous_id)).continuousOn) hw
       change an R t z=0 at Hx
       have H5:z∈Set.Ioo (zi - η) (zi + η):=
         ⟨lt_of_le_of_ne hz.1 fun h=>by rw[h,Hx] at HC;linarith,lt_of_le_of_ne hz.2 fun h=>by rw[← h,Hx] at HI;linarith⟩
       refine⟨z,⟨H5,Hx⟩,fun w ⟨hwoo,hrw⟩ => ?_⟩
       by_contra Hj
       rcases lt_or_gt_of_ne Hj with h1 | h2
       · linarith [hg (Set.Ioo_subset_Icc_self hwoo) hz h1]
       · linarith [hg hz (Set.Ioo_subset_Icc_self hwoo) h2]
     · have hmon':=(h7 t₁ hK).1 hpos
       have Hz:an R t₁ (zi - η)<0:=by
         rw[← h4];exact hmon' hX hD (by linarith)
       have Hm:0 < an R t₁ (zi + η):=by
         rw[← h4];exact hmon' hD hQ (by linarith)
       obtain⟨δL,hδL,HA⟩:=Metric.continuousAt_iff.mp hq _ (half_pos (neg_pos.mpr Hz))
       obtain⟨δU,hδU,Hy⟩:=Metric.continuousAt_iff.mp hh _ (half_pos Hm)
       set δ := min (r₁/2) (min (δL/2) (δU/2))
       refine⟨η,δ,hη_pos,hη_lt,lt_min (half_pos Hu) (lt_min (half_pos hδL) (half_pos hδU)),fun t ht => ?_⟩
       have HC:an R t (zi - η)<0:=by
         have:dist t t₁ < δL:=lt_of_le_of_lt
           (ht.trans (le_trans (min_le_right _ _) (min_le_left _ _))) (half_lt_self hδL)
         have:=(abs_lt.mp (HA this)).2;linarith
       have HI:0 < an R t (zi + η):=by
         have:dist t t₁ < δU:=lt_of_le_of_lt
           (ht.trans (le_trans (min_le_right _ _) (min_le_right _ _))) (half_lt_self hδU)
         have:=(abs_lt.mp (Hy this)).1;linarith
       have hF:=(h7 t (ht.trans (min_le_left _ _))).1 hpos
       have hw:(0:ℝ)∈Set.Icc (an R t (zi - η)) (an R t (zi + η)):=⟨HC.le,HI.le⟩
       obtain⟨z,hz,Hx⟩:=intermediate_value_Icc (by linarith:zi - η ≤ zi + η)
         (((aC R).comp (continuous_const.prodMk continuous_id)).continuousOn) hw
       change an R t z=0 at Hx
       have H5:z∈Set.Ioo (zi - η) (zi + η):=
         ⟨lt_of_le_of_ne hz.1 fun h=>by rw[h,Hx] at HC;linarith,lt_of_le_of_ne hz.2 fun h=>by rw[← h,Hx] at HI;linarith⟩
       refine⟨z,⟨H5,Hx⟩,fun w ⟨hwoo,hrw⟩ => ?_⟩
       by_contra Hj
       rcases lt_or_gt_of_ne Hj with h1 | h2
       · linarith [hF (Set.Ioo_subset_Icc_self hwoo) hz h1]
       · linarith [hF hz (Set.Ioo_subset_Icc_self hwoo) h2]
   choose ηs δs hηs_pos hηs_lt hδs_pos hbox_uniq using Hd
   have He : ∃ δ_out:ℝ,0 < δ_out ∧ ∀ t z,|t-t₁| ≤ δ_out → an R t z=0→
       ∃ i:Fin k,z∈Set.Ioo (zs[i.val] - ηs i) (zs[i.val] + ηs i):=by
     by_contra Hn
     have Hg : ∀ n:ℕ,∃ t z:ℝ,|t-t₁| ≤ 1/(n+1:ℝ)∧an R t z=0∧
         ∀ i:Fin k,z∉Set.Ioo (zs[i.val] - ηs i) (zs[i.val] + ηs i):=by
       intro n
       by_contra H2
       apply Hn
       refine⟨1/(n+1:ℝ),by positivity,fun t z ht hz => ?_⟩
       by_contra HG
       exact H2 ⟨t,z,ht,hz,fun i hi=>HG ⟨i,hi⟩⟩
     choose tn zn htn hzn hzn_out using Hg
     obtain⟨hP,_,hJ⟩:=isCompact_Icc.exists_isMaxOn
       (Set.nonempty_Icc.mpr (by linarith:t₁-1 ≤ t₁+1)) hc.continuousOn
     set M:=B hP
     have hd : ∀ n,zn n∈Set.Icc (-M) M:=fun n=>by
       have h1 : |tn n-t₁| ≤ 1:=(htn n).trans (div_le_one_of_le₀ (by linarith) (by positivity))
       have H9:tn n∈Set.Icc (t₁-1) (t₁+1):=by
         rw[abs_le] at h1;exact⟨by linarith,by linarith⟩
       exact abs_le.mp ((h3 (tn n) (zn n) (hzn n)).trans (hJ H9))
     obtain⟨z₀,_,φ,hφ,hzφ⟩:=isCompact_Icc.tendsto_subseq hd
     have htφ : Filter.Tendsto (tn ∘ φ) Filter.atTop (nhds t₁):=by
       rw[Metric.tendsto_atTop]
       intro r hr
       refine⟨Nat.ceil (1/r)+1,fun n hn => ?_⟩
       have HE:n ≤ φ n:=hφ.id_le n
       have h1 : |tn (φ n)-t₁| ≤ 1/(φ n+1:ℝ):=htn (φ n)
       have h2:1/(φ n+1:ℝ) < r:=by
         rw[div_lt_iff₀ (by positivity)]
         have:1/r<(φ n+1:ℝ):=by
           have hO:1/r ≤ Nat.ceil (1/r):=Nat.le_ceil _
           have H1:(Nat.ceil (1/r)+1:ℝ)≤(φ n:ℝ):=by exact_mod_cast (by omega:Nat.ceil (1/r)+1 ≤ φ n)
           linarith
         have:=(div_lt_iff₀ hr).mp this;linarith
       exact lt_of_le_of_lt h1 h2
     have hI:an R t₁ z₀=0:=by
       have H8:=((aC R).tendsto (t₁,z₀)).comp (htφ.prodMk_nhds hzφ)
       have hY:Filter.Tendsto (fun n=>an R (tn (φ n)) (zn (φ n))) Filter.atTop (nhds 0):=by
         simp_rw[hzn];exact tendsto_const_nhds
       exact tendsto_nhds_unique H8 hY
     have hR:z₀∈zs:=(hl t₁ z₀).mpr hI
     obtain⟨HF,H0,rfl⟩:=List.getElem_of_mem hR
     let i:Fin k:=⟨HF,H0⟩
     have HD:=hzφ.eventually (Ioo_mem_nhds (by linarith [hηs_pos i]:zs[i.val] - ηs i < zs[i.val])
       (by linarith [hηs_pos i]:zs[i.val] < zs[i.val] + ηs i))
     obtain⟨n,hn⟩:=HD.exists
     exact hzn_out (φ n) i hn
   obtain⟨δ_out,hδ_out,ho⟩:=He
   set δ := (insert δ_out (univ.image δs)).min' (Finset.insert_nonempty _ _)
   have hδ_pos:0 < δ :=by
     rw[Finset.lt_min'_iff];intro x hx
     rcases mem_insert.mp hx with rfl | hx
     · exact hδ_out
     · rcases mem_image.mp hx with ⟨i,_,rfl⟩;exact hδs_pos i
   refine⟨δ,hδ_pos,fun t _ htd => ?_⟩
   have hm : |t-t₁| ≤ δ_out:=htd.trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
   have hL : ∀ i:Fin k,|t-t₁| ≤ δs i:=fun i=>
     htd.trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δs (mem_univ i))))
   choose ws hws hws_uniq using fun i:Fin k=>hbox_uniq i t (hL i)
   have h6:StrictMono ws:=fun a b Hk=>by
     have ha:=(hws a).1.2
     have hb:=(hws b).1.1
     have H7:=hη₀_gap a b Hk
     linarith [hηs_lt a,hηs_lt b]
   have hW:h5 t=List.ofFn ws:=by
     have hU:(h5 t).Perm (List.ofFn ws):=
       (List.perm_ext_iff_of_nodup (hy t).nodup (List.pairwise_ofFn.mpr h6).nodup).mpr fun z => ?_
     · exact hU.eq_of_pairwise (fun _ _ _ _ h1 h2=>(lt_asymm h1 h2).elim)
         (hy t) (List.pairwise_ofFn.mpr h6)
     rw[hl,List.mem_ofFn]
     constructor
     · intro hz
       obtain⟨i,hi⟩:=ho t z hm hz
       exact⟨i,(hws_uniq i z ⟨hi,hz⟩).symm⟩
     · rintro⟨i,rfl⟩;exact (hws i).2
   refine⟨by rw[hW,List.length_ofFn],fun i hi Hs => ?_⟩
   have Hb:(h5 t)[i]'Hs=ws ⟨i,hi⟩:=by simp[hW]
   rw[Hb,abs_lt]
   have h1:zs[i] - ηs ⟨i,hi⟩ < ws ⟨i,hi⟩∧ws ⟨i,hi⟩ < zs[i] + ηs ⟨i,hi⟩:=(hws ⟨i,hi⟩).1
   have h2 : ηs ⟨i,hi⟩ < η₀:=hηs_lt ⟨i,hi⟩
   exact⟨by linarith,by linarith⟩
 set k:=(h5 T₀).length
 have h0 : ∀ t≥T₀,(h5 t).length=k:=by
   intro t ht
   let U (n:ℕ):Set ℝ:={s∈Ici T₀ | (h5 s).length=n}
   have hZ : ∀ n,IsOpen {s:ℝ | T₀ ≤ s→(h5 s).length=n}∨True:=fun _=>Or.inr trivial
   clear hZ
   let A:Set ℝ:={s∈Set.Icc T₀ t | (h5 s).length=k}
   let B:Set ℝ:={s∈Set.Icc T₀ t | (h5 s).length≠k}
   have h8 : ∀ P:ℕ → Prop,IsClosed {s∈Set.Icc T₀ t | P (h5 s).length}:=by
     intro P
     rw[← isOpen_compl_iff,Metric.isOpen_iff]
     intro s hs
     by_cases HB:s∈Set.Icc T₀ t
     · have Hi : ¬P (h5 s).length:=fun hp=>hs ⟨HB,hp⟩
       obtain⟨δ,hδ,Hc⟩:=hH s HB.1 1 zero_lt_one
       refine⟨δ,hδ,fun u hu ⟨huI,huP⟩ => ?_⟩
       rw[(Hc u huI.1 (le_of_lt hu)).1] at huP;exact Hi huP
     · obtain⟨δ,hδ,hN⟩:=Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl s HB
       exact⟨δ,hδ,fun u hu ⟨huI,_⟩=>hN hu huI⟩
   have H4:Set.Icc T₀ t⊆A ∪ B:=fun s hs=>
     if h:(h5 s).length=k then Or.inl ⟨hs,h⟩ else Or.inr ⟨hs,h⟩
   have hM:Set.Icc T₀ t ∩ (A ∩ B) = ∅ :=by
     ext s;constructor
     · rintro⟨_,⟨_,h1⟩,⟨_,h2⟩⟩;exact h2 h1
     · intro h;exact False.elim h
   rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc
       A B (h8 (· = k)) (h8 (· ≠ k)) H4 hM with hA | hB
   · exact (hA ⟨ht,le_rfl⟩).2
   · exact ((hB ⟨le_rfl,ht⟩).2 rfl).elim
 let fs (i:Fin k) (t:ℝ):ℝ:=
   if ht:T₀ ≤ t then (h5 t)[i.val]'(by rw[h0 t ht];exact i.isLt) else 0
 refine⟨k,fs,fun i t₁ Hh => ?_,fun t ht z => ?_⟩
 · rw[Metric.continuousWithinAt_iff]
   intro ε hε
   obtain⟨δ,hδ,Hc⟩:=hH t₁ Hh ε hε
   refine⟨δ,hδ,fun t ht hV => ?_⟩
   have ht':T₀ ≤ t:=ht
   have ht₁':T₀ ≤ t₁:=Hh
   simp only[fs,dif_pos ht',dif_pos ht₁',Real.dist_eq]
   exact (Hc t ht' (le_of_lt hV)).2 i.val (by rw[h0 t₁ ht₁'];exact i.isLt)
     (by rw[h0 t ht'];exact i.isLt)
 · rw[← hl t z]
   constructor
   · intro hz
     obtain⟨HF,H0,rfl⟩:=List.getElem_of_mem hz
     refine⟨⟨HF,by rwa[← h0 t ht]⟩,?_⟩
     simp[fs,dif_pos ht]
   · rintro⟨i,rfl⟩
     simp only[fs,dif_pos ht];exact getElem_mem _
private noncomputable abbrev aI:ℚ[X] →+* _F ℚ[X]:=_g ℚ[X] (_F ℚ[X])
private noncomputable abbrev aJ:ℤ[X] →+* ℚ[X]:=_m (_Z ℚ)
private noncomputable abbrev aK:ℤ[X] →+* _F ℚ[X]:=aI.comp aJ
private lemma aL(P:ℤ[X][X])(t z:ℝ) : an P t z= ((P.map aJ).map ((_j t).comp (_m (_g ℚ ℝ)))).eval z:=by
 have h0:((_j t).comp
   (_m (_g ℚ ℝ))).comp aJ=
   eval₂RingHom (_Z ℝ) t:=by
  ext n <;> simp
 rw[Polynomial.map_map,h0];rfl
private lemma aM(R:ℤ[X][X])(τ : ℤ)(z:ℤ) : (R.map (_j τ)).eval z=0↔an R (τ : ℝ) (z:ℝ)=0:=by
 have h0:(((R.map (_j τ)).eval z:ℤ):ℝ)=
   an R (τ : ℝ) (z:ℝ):=by
  unfold an;rw[eval_map,eval_map];change _Z ℝ _=_
  rw[Polynomial.hom_eval₂];congr 1
  ext n <;> simp
 rw[← h0];exact_mod_cast Iff.rfl
private lemma aN{A:Type*}[CommRing A] [IsDomain A] (P:(_F A)[X]) : ∃(d:A),d≠0 ∧ ∃ Q:A[X], Q.map (_g A (_F A))=C (_g A (_F A) d)*P:=by
 classical
 let s:Finset (_F A):=(range (P.natDegree+1)).image P.coeff
 obtain⟨⟨d,hd⟩,hmul⟩:=IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) s
 have h1:d≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hd
 have hc : ∀ i∈range (P.natDegree+1),∃ a:A,_g A (_F A) a=
     _g A (_F A) d*P.coeff i:=by
   intro i hi
   obtain⟨a,ha⟩:=hmul (P.coeff i) (Finset.mem_image_of_mem _ hi)
   exact⟨a,by simpa [Algebra.smul_def] using ha⟩
 let f:ℕ → A:=fun i=>
   if hi:i∈range (P.natDegree+1) then (hc i hi).choose else 0
 refine⟨d,h1,∑ i∈range (P.natDegree+1),monomial i (f i),?_⟩
 ext i
 rw[coeff_map,finsetSum_coeff,coeff_C_mul];simp only[coeff_monomial]
 by_cases hi:i∈range (P.natDegree+1)
 · rw[sum_eq_single i (fun j _ hji=>if_neg hji) (fun h=>(h hi).elim),if_pos rfl]
   simp only[f,dif_pos hi];exact (hc i hi).choose_spec
 · rw[sum_eq_zero fun j hj=>if_neg (fun h:j=i=>hi (h▸hj))]
   have h0:P.natDegree < i:=by simp only[mem_range,not_lt] at hi;omega
   rw[_z h0,mul_zero,map_zero]
private lemma aO(w:ℚ[X])(hw:w≠0)(T₀:ℝ) : ∃ T≥T₀,∀ t≥T,(w.map (_g ℚ ℝ)).eval t≠0:=by
 classical
 set wR:=w.map (_g ℚ ℝ)
 have h4:wR≠0:=Polynomial.map_ne_zero hw
 refine⟨max T₀ (1 + ∑ x∈wR.roots.toFinset,|x|),le_max_left _ _,fun t ht h0 => ?_⟩
 have h2:t∈wR.roots.toFinset:=Multiset.mem_toFinset.mpr ((mem_roots h4).mpr h0)
 have h3 : |t| ≤ ∑ x∈wR.roots.toFinset,|x| :=Finset.single_le_sum (fun x _=>abs_nonneg x) h2
 have h1:1 + ∑ x∈wR.roots.toFinset,|x| ≤ t:=le_trans (le_max_right _ _) ht
 linarith [le_abs_self t]
private lemma aP : ∀(r:ℕ) {T:ℝ} {f:ℝ→ℝ}, ContDiffOn ℝ r f (Ici T)→ (∀ t > T,iteratedDeriv r f t=0)→
   ∃ P:ℝ[X],(∀ n≥r,P.coeff n=0) ∧ ∀ t≥T+(r:ℝ)+1,f t=P.eval t
 | 0,T,f,_,h0=> ⟨0,fun _ _=>coeff_zero _,fun t ht=>by
     simp only[Nat.cast_zero,add_zero] at ht
     simpa [iteratedDeriv_zero] using h0 t (by linarith)⟩
 | r+1,T,f,ha,h0=>by
   have hcd':ContDiffOn ℝ r (deriv f) (Ici (T+1)):=by
     have h1:ContDiffOn ℝ (r+1) f (Ici (T+1)):=ha.mono fun x hx=>mem_Ici.mpr (by linarith [mem_Ici.mp hx])
     exact (h1.derivWithin (uniqueDiffOn_Ici _) le_rfl).congr fun x hx=>by
       have hx':T < x:=by linarith [mem_Ici.mp hx]
       have h8:DifferentiableAt ℝ f x:=(ha.differentiableOn (by simp)).differentiableAt (Ici_mem_nhds hx')
       exact (h8.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ x hx)).symm
   have h0' : ∀ t > T+1,iteratedDeriv r (deriv f) t=0:=fun t ht=>by
     rw[← iteratedDeriv_succ'];exact h0 t (by linarith)
   obtain⟨Q,he,h7⟩:=aP r hcd' h0'
   let R₀:ℝ[X] := ∑ i∈range r,monomial (i+1) (Q.coeff i/(i+1:ℝ))
   have h2:derivative R₀=Q:=by
     ext i
     rw[Polynomial.derivative_sum,finsetSum_coeff]
     by_cases hi:i < r
     · rw[sum_eq_single i]
       · simp only[Polynomial.derivative_monomial,coeff_monomial,Nat.add_sub_cancel]
         have hd:(i+1:ℝ)≠0:=by positivity
         push_cast;field_simp
       · intro j _ hb;simp[coeff_monomial,hb]
       · intro h;exact (h (mem_range.mpr hi)).elim
     · rw[he i (by omega)]
       refine sum_eq_zero fun j hj => ?_
       have hb:j≠i:=by have:=mem_range.mp hj;omega
       simp[coeff_monomial,hb]
   set T₂:ℝ:=T+((r+1:ℕ):ℝ)+1
   let P:ℝ[X]:=R₀+C (f T₂-R₀.eval T₂)
   have hg : ∀ n≥r+1,P.coeff n=0:=fun n hn=>by
     simp only[P,R₀,coeff_add,finsetSum_coeff,coeff_monomial,coeff_C]
     rw[sum_eq_zero fun j hj=>if_neg (by have:=mem_range.mp hj;omega),if_neg (by omega),add_zero]
   refine⟨P,hg,fun t ht => ?_⟩
   have h3:T+1+(r:ℝ)+1=T₂:=by simp only[T₂];push_cast;ring
   have h5 : ∀ s≥T₂,HasDerivAt (fun u=>f u-P.eval u) 0 s:=fun s hs=>by
     have h8:DifferentiableAt ℝ f s:=(ha.differentiableOn (by simp)).differentiableAt (Ici_mem_nhds (by linarith))
     have hP':HasDerivAt (fun u=>P.eval u) (Q.eval s) s:=by
       have h1:=P.hasDerivAt s
       rwa[show derivative P=Q by simp[P,h2] ] at h1
     have hf':HasDerivAt f (Q.eval s) s:=by
       rw[← h7 s (by linarith)];exact h8.hasDerivAt
     have h6:=hf'.sub hP';rw[sub_self] at h6;exact h6
   rcases eq_or_lt_of_le ht with rfl | hgt
   · simp[P]
   · have h4:ContinuousOn (fun u=>f u-P.eval u) (Set.Icc T₂ t):=
       (ha.continuousOn.mono fun x hx=>mem_Ici.mpr (by linarith [hx.1])).sub
         P.continuous.continuousOn
     obtain⟨c,hc,h9⟩:=exists_deriv_eq_slope (fun u=>f u-P.eval u) hgt h4
       (fun x hx=>(h5 x hx.1.le).differentiableAt.differentiableWithinAt)
     rw[(h5 c hc.1.le).deriv,eq_div_iff (by linarith)] at h9
     have hf:f T₂-P.eval T₂=0:=by simp[P]
     linarith
private lemma aQ
 (R:ℤ[X][X])(Hn:R.Monic)(Hi:2 ≤ R.natDegree) (Hx:Irreducible (R.map aK)) : ∀ ε : ℝ,0 < ε → ∃ N₀:ℕ,∀ N≥N₀,
    (((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ, (R.map (_j (τ : ℤ))).eval z=0)).card:ℝ) ≤ ε * N:=by
 classical
 set RQ:ℚ[X][X]:=R.map aJ
 set RK:(_F ℚ[X])[X]:=R.map aK
 have H1:RK=RQ.map aI:=by simp[RK,RQ,Polynomial.map_map,aK]
 have hq:RK.Monic:=Hn.map _
 have hB:RK.natDegree=R.natDegree:=Hn.natDegree_map _
 have Hv:IsCoprime RK (derivative RK):=Hx.separable
 obtain⟨u,v,HB⟩:=Hv
 obtain⟨du,HN,U,hU⟩:=aN u
 obtain⟨dv,HG,V,hV⟩:=aN v
 set w:ℚ[X]:=du*dv
 have hw:w≠0:=mul_ne_zero HN HG
 have Hy:C dv*U*RQ+C du*V*derivative RQ=
    C w:=by
  apply Polynomial.map_injective aI (_q ℚ[X] (_F ℚ[X]))
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,← derivative_map,← H1,hU,hV,w,map_mul]
  calc
    C (aI dv)*(C (aI du)*u)*RK+
      C (aI du)*(C (aI dv)*v)*derivative RK
     = C (aI du)*C (aI dv)*(u*RK+v*derivative RK):=by ring
    _=C (aI du)*C (aI dv):=by rw[HB,mul_one]
 obtain⟨T₀,HC,He⟩:=aO w hw 1
 have hp : ∀ t≥T₀,∀ z:ℝ,an R t z=0 → an (ao R) t z≠0:=by
  intro t ht z hz g1
  let φ : ℚ[X] →+* ℝ:=(_j t).comp (_m (_g ℚ ℝ))
  have gL:=congr_arg (fun P:ℚ[X][X]=>(P.map φ).eval z) Hy
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,eval_C] at gL
  have h1:(RQ.map φ).eval z=0:=by rw[← aL];exact hz
  have h2:((derivative RQ).map φ).eval z=0:=by
    have:derivative RQ=(ao R).map aJ:=by
     simp[RQ,ao,derivative_map]
    rw[this,← aL];exact g1
  rw[h1,h2,mul_zero,mul_zero,add_zero] at gL;exact He t ht gL.symm
 obtain⟨k,fs,h9,h6⟩:=aH R Hn hp
 have:Fact (Irreducible RK):=⟨Hx⟩
 let HY:ℤ[X][X] →+* AdjoinRoot RK:=(AdjoinRoot.mk RK).comp (_m aK)
 have hP:HY (ao R)≠0:=by
  intro h0
  simp only[HY,comp_apply,Polynomial.coe_mapRingHom] at h0
  have Hq:RK∣(ao R).map aK:=mk_eq_zero.mp h0
  have hk:(ao R).map aK=derivative RK:=by
    simp[RK,ao,derivative_map]
  rw[hk] at Hq
  have hh:derivative RK≠0:=fun h=>by
    have hc:=congr_arg (fun P=>P.coeff (RK.natDegree-1)) h
    rw[coeff_zero,coeff_derivative,show RK.natDegree-1+1=RK.natDegree by omega,
     show RK.coeff RK.natDegree=1 from hq.leadingCoeff,one_mul] at hc
    have Ht:(RK.natDegree:_F ℚ[X])≠0:=Nat.cast_ne_zero.mpr (by omega)
    have hc':((RK.natDegree-1+1:ℕ):_F ℚ[X])=0:=by push_cast;exact hc
    rw[show RK.natDegree-1+1=RK.natDegree by omega] at hc';exact Ht hc'
  have g0:=_w Hq hh
  have HU:(derivative RK).natDegree ≤ RK.natDegree-1:=Polynomial.natDegree_derivative_le RK
  omega
 let α : ℕ → AdjoinRoot RK:=fun r=>HY (aF R r)*(HY (ao R))⁻¹ ^ (2*r)
 have hm : ∀ Q:ℚ[X][X],AdjoinRoot.mk RK (Q.map aI)=0→
    ∃ T≥T₀+1,∀(i:Fin k),∀ t≥T,(Q.map ((_j t).comp
      (_m (_g ℚ ℝ)))).eval (fs i t)=0:=by
  intro Q hQ
  obtain⟨U₀,gV⟩:=mk_eq_zero.mp hQ
  obtain⟨d,hd,U₁,HL⟩:=aN U₀
  have HT:C d*Q=RQ*U₁:=by
    apply Polynomial.map_injective aI (_q ℚ[X] (_F ℚ[X]))
    simp only[Polynomial.map_mul,map_C,HL,← H1,gV];ring
  obtain⟨T,hT,H7⟩:=aO d hd (T₀+1)
  refine⟨T,hT,fun i t ht => ?_⟩
  let φ : ℚ[X] →+* ℝ:=(_j t).comp (_m (_g ℚ ℝ))
  have gL:=congr_arg (fun P:ℚ[X][X]=>(P.map φ).eval (fs i t)) HT
  simp only[Polynomial.map_mul,map_C,eval_mul,eval_C] at gL
  have HP:(RQ.map φ).eval (fs i t)=0:=by
    rw[← aL];exact (h6 t (by linarith) (fs i t)).mpr ⟨i,rfl⟩
  rw[HP,zero_mul] at gL;exact (mul_eq_zero.mp gL).resolve_left (H7 t ht)
 have hY : ∀(i:Fin k) (ε':ℝ),0 < ε' → ∃ N₀:ℕ,∀ N≥N₀,(((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,fs i (τ : ℝ)=z)).card:ℝ) ≤ ε'*N:=by
  intro i
  set f:=fs i
  have hE : ∀ t≥T₀,an R t (f t)=0:=fun t ht=>(h6 t ht (f t)).mpr ⟨i,rfl⟩
  have hu : ∀ t≥T₀,an (ao R) t (f t)≠0:=fun t ht=>hp t ht (f t) (hE t ht)
  have H4:=aG R (h9 i) hE hu
  by_cases Hf : ∃ r:ℕ,α r=0
  ·
    obtain⟨r,HE⟩:=Hf
    have g6:AdjoinRoot.mk RK (((aF R r).map aJ).map aI)=0:=by
     have h1:HY (aF R r)=0:=(mul_eq_zero.mp HE).resolve_right (pow_ne_zero _ (inv_ne_zero hP))
     simpa [HY,Polynomial.map_map,aK] using h1
    obtain⟨T₁,gU,hv⟩:=hm _ g6
    have Hb : ∀ t > T₁,iteratedDeriv r f t=0:=by
     intro t ht
     rw[(H4 r).2.1 t (by linarith),aL,hv i t ht.le,zero_div]
    have HJ:ContDiffOn ℝ r f (Ici T₁):=(H4 r).2.2.mono fun x hx=>mem_Ici.mpr (by linarith [mem_Ici.mp hx])
    obtain⟨P,HR,Hh⟩:=aP r HJ Hb
    set T₂:ℝ:=T₁+(r:ℝ)+1
    have h4 : ∀ S:Finset ℕ,(∀ τ ∈ S,T₂≤(τ : ℝ) ∧ ∃ z:ℤ,f (τ : ℝ)=z) → S.card < r:=by
     intro S hS
     by_contra HZ
     have g0:r ≤ S.card:=Nat.le_of_not_lt HZ
     obtain⟨F,gK,hF⟩:=Finset.exists_subset_card_eq g0
     have HA : ∀ τ : ℕ,∃ z:ℤ,τ ∈ F → P.eval (τ : ℝ)=(z:ℝ):=by
      intro τ
      by_cases hτ : τ ∈ F
      · obtain⟨ht,z,hz⟩:=hS τ (gK hτ)
        exact⟨z,fun _=>by rw[← Hh τ ht,hz]⟩
      · exact⟨0,fun h=>(hτ h).elim⟩
     choose zf hzf using HA
     let Q:ℚ[X]:=Lagrange.interpolate F (fun τ : ℕ=>(τ : ℚ)) (fun τ => (zf τ : ℚ))
     have Hc:Set.InjOn (fun τ : ℕ=>(τ : ℚ)) (F:Set ℕ):=fun a _ b _ h=>Nat.cast_injective h
     have hf : ∀ τ ∈ F,(Q.map (_g ℚ ℝ)).eval (τ : ℝ)=P.eval (τ : ℝ):=by
      intro τ hτ
      have h1:Q.eval (τ : ℚ)=(zf τ : ℚ):=Lagrange.eval_interpolate_at_node (fun n:ℕ=>(zf n:ℚ)) Hc hτ
      have h2:(Q.map (_g ℚ ℝ)).eval (_g ℚ ℝ (τ : ℚ))=
          _g ℚ ℝ (zf τ : ℚ):=by
        rw[← h1,eval_map];exact (Polynomial.hom_eval₂ Q (RingHom.id ℚ) (_g ℚ ℝ) (τ : ℚ)).symm
      simpa [hzf τ hτ] using h2
     have h5:P-Q.map (_g ℚ ℝ)=0:=by
      by_contra HK
      have he:(P-Q.map (_g ℚ ℝ)).natDegree < r:=by
        have g8:Q.degree<(F.card:WithBot ℕ):=Lagrange.degree_interpolate_lt _ Hc
        rcases eq_or_ne r 0 with rfl | hr_pos
        · have gW:P=0:=Polynomial.ext fun n=>HR n (zero_le n)
          have g3:Q=0:=by
            rw[hF,Nat.cast_zero] at g8;exact Polynomial.ext fun n=>(coeff_eq_zero_of_degree_lt (lt_of_lt_of_le g8 (WithBot.coe_le_coe.mpr (zero_le n))))
          exact (HK (by simp[gW,g3])).elim
        · refine Nat.lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
          · have Hs:P.natDegree ≤ r-1:=
              natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>HR n (by omega)
            omega
          · by_cases g3:Q=0
            · simp[g3];exact Nat.pos_of_ne_zero hr_pos
            · refine Nat.lt_of_le_of_lt natDegree_map_le ?_
              rw[hF] at g8;exact (Polynomial.natDegree_lt_iff_degree_lt g3).mpr g8
      have hK:F.image (fun τ : ℕ=>(τ : ℝ))⊆
          (P-Q.map (_g ℚ ℝ)).roots.toFinset:=by
        intro x hx
        obtain⟨τ,hτ,rfl⟩:=mem_image.mp hx
        rw[Multiset.mem_toFinset,mem_roots HK,IsRoot,eval_sub,hf τ hτ,sub_self]
      have hH:r≤(P-Q.map (_g ℚ ℝ)).roots.toFinset.card:=by
        calc
          r=F.card:=hF.symm
          _=(F.image (fun τ : ℕ=>(τ : ℝ))).card:=(Finset.card_image_of_injective F (fun a b (h:(a:ℝ)=(b:ℝ))=>Nat.cast_injective h)).symm
          _≤_:=card_le_card hK
      have hM:(P-Q.map (_g ℚ ℝ)).roots.toFinset.card≤
          (P-Q.map (_g ℚ ℝ)).natDegree:=
        le_trans (Multiset.toFinset_card_le _) (card_roots' _)
      omega
     have HQ:P=Q.map (_g ℚ ℝ):=sub_eq_zero.mp h5
     let W:ℚ[X]:=eval Q RQ
     have HM:W=0:=by
      by_contra Hr
      obtain⟨Tw,HX,Hp⟩:=aO W Hr T₂
      apply Hp Tw le_rfl
      have gL:(W.map (_g ℚ ℝ)).eval Tw=an R Tw (P.eval Tw):=by
        rw[aL,HQ]
        let φ : ℚ[X] →+* ℝ:=(_j Tw).comp (_m (_g ℚ ℝ))
        have hWφ : (W.map (_g ℚ ℝ)).eval Tw = φ W:=by simp[φ]
        have hQφ : (Q.map (_g ℚ ℝ)).eval Tw = φ Q:=by simp[φ]
        rw[hWφ,hQφ,show W=eval₂ (RingHom.id ℚ[X]) Q RQ from rfl,Polynomial.hom_eval₂,RingHom.comp_id,← eval_map]
      rw[gL,← Hh Tw (by linarith)]
      have hr0':(0:ℝ) ≤ r:=Nat.cast_nonneg r;exact hE Tw (by linarith)
     have hJ:RK.IsRoot (aI Q):=by
      rw[IsRoot,H1,eval_map]
      have:eval₂ aI (aI Q) RQ=aI W:=by
        change _=aI (eval₂ (RingHom.id ℚ[X]) Q RQ)
        rw[Polynomial.hom_eval₂,RingHom.comp_id]
      rw[this,HM,map_zero]
     obtain⟨G,hG⟩:=dvd_iff_isRoot.mpr hJ
     have H8 : ¬IsUnit (X-C (aI Q)):=not_isUnit_of_natDegree_pos _ (by simp)
     have Ho:IsUnit G:=(Hx.isUnit_or_isUnit hG).resolve_left H8
     have hZ:G.natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit Ho
     have Ha:G≠0:=Ho.ne_zero
     have hl:RK.natDegree=1+G.natDegree:=by
      rw[hG,natDegree_mul (X_sub_C_ne_zero _) Ha,natDegree_X_sub_C]
     omega
    intro ε' hε'
    set B:ℕ:=Nat.ceil T₂+r+1
    refine⟨Nat.ceil ((B:ℝ) / ε')+1,fun N hN => ?_⟩
    have ha:((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,f (τ : ℝ)=z)).card ≤ B:=by
     let S:=(Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,f (τ : ℝ)=z)
     let S₁:Finset ℕ:=S.filter (fun τ : ℕ=>(τ : ℝ) < T₂)
     let S₂:Finset ℕ:=S.filter (fun τ : ℕ => ¬(τ : ℝ) < T₂)
     have hO:S.card=S₁.card+S₂.card:=(Finset.card_filter_add_card_filter_not (fun τ : ℕ=>(τ : ℝ) < T₂)).symm
     have Hd:S₁⊆range (Nat.ceil T₂+1):=fun τ hτ => by
      have HU:(τ : ℝ) < T₂:=(mem_filter.mp hτ).2
      have g0:(τ : ℝ)≤(Nat.ceil T₂:ℝ):=HU.le.trans (Nat.le_ceil T₂)
      exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast g0))
     have h1:S₁.card ≤ Nat.ceil T₂+1:=by simpa using card_le_card Hd
     have h2:S₂.card < r+1:=Nat.lt_succ_of_le (le_of_lt (h4 S₂ fun τ hτ => by
      obtain⟨hτS,HZ⟩:=mem_filter.mp hτ
      exact⟨le_of_not_gt HZ,(mem_filter.mp hτS).2⟩))
     change S.card ≤ Nat.ceil T₂+r+1;omega
    calc
     (((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,f (τ : ℝ)=z)).card:ℝ)
      ≤ (B:ℝ):=by exact_mod_cast ha
     _ = ε'*((B:ℝ) / ε'):=by field_simp
     _ ≤ ε'*(N:ℝ):=by
        apply mul_le_mul_of_nonneg_left _ hε'.le
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega:Nat.ceil ((B:ℝ) / ε') ≤ N))
  ·
    have HI : ∀ r:ℕ,α r≠0:=fun r hr=>Hf ⟨r,hr⟩
    have h8 : ∀ r:ℕ,∃(q:ℚ) (T c C:ℝ),T₀+1 ≤ T∧0 < c∧c ≤ C∧
        ∀ t≥T,c*t^(q:ℝ) ≤ |iteratedDeriv r f t| ∧
          |iteratedDeriv r f t| ≤ C*t^(q:ℝ):=by
     intro r
     have:Module.Finite (_F ℚ[X]) (AdjoinRoot RK):=(powerBasis hq.ne_zero).finite
     have Hj:IsIntegral (_F ℚ[X]) (α r):=Algebra.IsIntegral.isIntegral (α r)
     set M:=minpoly (_F ℚ[X]) (α r)
     have hR:Irreducible M:=minpoly.irreducible Hj
     have hL:M.Monic:=minpoly.monic Hj
     set s:=M.natDegree
     have hs:1 ≤ s:=minpoly.natDegree_pos Hj
     have HW:M.coeff 0≠0:=by
      intro HF
      have Hq:X∣M:=Polynomial.X_dvd_iff.mpr HF
      rcases hR.isUnit_or_isUnit (Exists.choose_spec Hq) with h1 | h2
      · exact Polynomial.not_isUnit_X h1
      · set Q:=Hq.choose
        have g5:M=X*Q:=Hq.choose_spec
        have g9:Q.natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit h2
        obtain⟨c,gS⟩:=natDegree_eq_zero.mp g9
        have HD:c=1:=by
          have:=hL.leadingCoeff
          rw[g5,← gS,leadingCoeff_mul,leadingCoeff_X,one_mul,leadingCoeff_C] at this;exact this
        have Hw:aeval (α r) M=0:=minpoly.aeval (_F ℚ[X]) (α r)
        rw[g5,← gS,HD,C_1,mul_one,aeval_X] at Hw;exact HI r Hw
     obtain⟨d,hd,MQ,g5⟩:=aN M
     let A:Fin (s+1)→ℝ[X]:=fun j=>(MQ.coeff j.val).map (_g ℚ ℝ)
     have hX : ∀ j:ℕ,aI (MQ.coeff j)=aI d*M.coeff j:=by
      intro j
      have:=congr_arg (fun P=>P.coeff j) g5
      simpa [coeff_map,coeff_C_mul] using this
     have gp:A 0≠0:=by
      simp only[A,Fin.val_zero,ne_eq,Polynomial.map_eq_zero]
      intro h0
      have:=hX 0
      rw[h0,map_zero] at this;exact mul_ne_zero ((map_ne_zero_iff aI (_q _ _)).mpr hd) HW this.symm
     have g4:A (Fin.last s)≠0:=by
      simp only[A,Fin.val_last,ne_eq,Polynomial.map_eq_zero]
      intro h0
      have:=hX s
      rw[h0,map_zero,show M.coeff s=1 from hL.leadingCoeff,mul_one] at this;exact ((map_ne_zero_iff aI (_q _ _)).mpr hd) this.symm
     let NQ:ℚ[X][X]:=(aF R r).map aJ
     let DZQ:ℚ[X][X]:=(ao R).map aJ
     let G:ℚ[X][X] := ∑ j:Fin (s+1),C (MQ.coeff j.val)*NQ^j.val*DZQ^(2*r*(s-j.val))
     have hj:AdjoinRoot.mk RK (G.map aI)=0:=by
      simp only[G,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_sum,map_mul,map_pow]
      have H3:AdjoinRoot.mk RK (NQ.map aI)=HY (aF R r):=by
        simp[NQ,HY,Polynomial.map_map,aK]
      have H9:AdjoinRoot.mk RK (DZQ.map aI)=HY (ao R):=by
        simp[DZQ,HY,Polynomial.map_map,aK]
      rw[H3,H9]
      have Hw : ∑ j∈range (s+1),_g (_F ℚ[X]) (AdjoinRoot RK) (M.coeff j)*(α r)^j=0:=by
        have h1:=minpoly.aeval (_F ℚ[X]) (α r)
        rw[aeval_eq_sum_range] at h1
        simpa [Algebra.smul_def] using h1
      have hy : ∑ j:Fin (s+1),AdjoinRoot.mk RK (C (aI (MQ.coeff j.val)))*
            HY (aF R r)^j.val*HY (ao R)^(2*r*(s-j.val))=
          _g (_F ℚ[X]) (AdjoinRoot RK) (aI d)*
            HY (ao R)^(2*r*s)*
            (∑ j∈range (s+1),_g (_F ℚ[X]) (AdjoinRoot RK) (M.coeff j)*(α r)^j):=by
        rw[← Fin.sum_univ_eq_sum_range,mul_sum];refine sum_congr rfl fun j _ => ?_
        have gX:AdjoinRoot.mk RK (C (aI (MQ.coeff j.val)))=
            _g (_F ℚ[X]) (AdjoinRoot RK) (aI d)*_g (_F ℚ[X]) (AdjoinRoot RK) (M.coeff j.val):=by
          rw[hX j.val,← map_mul];rfl
        rw[gX];simp only[α,mul_pow,← pow_mul]
        have Hm:HY (ao R)^(2*r*s)*(HY (ao R))⁻¹ ^ (2*r*j.val)=
            HY (ao R)^(2*r*(s-j.val)):=by
          have hO:2*r*s=2*r*(s-j.val)+2*r*j.val:=by
            have:=j.isLt;rw[← mul_add];congr 1;omega
          rw[hO,pow_add,mul_assoc,← mul_pow,mul_inv_cancel₀ hP,one_pow,mul_one]
        calc
          _=_g (_F ℚ[X]) (AdjoinRoot RK) (aI d)*
            _g (_F ℚ[X]) (AdjoinRoot RK) (M.coeff j.val)*
            HY (aF R r)^j.val*
            (HY (ao R)^(2*r*s)*(HY (ao R))⁻¹ ^ (2*r*j.val)):=by
              rw[Hm]
          _=_:=by ring
      rw[hy,Hw,mul_zero]
     obtain⟨TG,HV,HS⟩:=hm G hj
     have ho:ContinuousOn (iteratedDeriv r f) (Ici TG):=fun t ht=>((H4 r).1 t (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
     have H5 : ∀ t≥TG,∑ j:Fin (s+1),(A j).eval t*iteratedDeriv r f t^j.val=0:=by
      intro t ht
      have h0:=HS i t ht
      let φ : ℚ[X] →+* ℝ:=(_j t).comp (_m (_g ℚ ℝ))
      simp only[G,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,Polynomial.eval_finsetSum,eval_mul,eval_C,eval_pow] at h0
      have hN:(NQ.map φ).eval (f t)=an (aF R r) t (f t):=(aL _ _ _).symm
      have hD:(DZQ.map φ).eval (f t)=an (ao R) t (f t):=(aL _ _ _).symm
      have g1:an (ao R) t (f t)≠0:=hu t (by linarith)
      have Hl:an (ao R) t (f t)^(2*r*s)*
          (∑ j:Fin (s+1),(A j).eval t*iteratedDeriv r f t^j.val)=0:=by
        rw[← h0,mul_sum];refine sum_congr rfl fun j _ => ?_
        rw[(H4 r).2.1 t (by linarith),hN,hD,div_pow,← pow_mul]
        have hφA : φ (MQ.coeff j.val)=(A j).eval t:=rfl
        rw[hφA]
        have Hm:an (ao R) t (f t)^(2*r*s) /
            an (ao R) t (f t)^(2*r*j.val)=
            an (ao R) t (f t)^(2*r*(s-j.val)):=by
          have hO:2*r*s=2*r*(s-j.val)+2*r*j.val:=by
            have:=j.isLt;rw[← mul_add];congr 1;omega
          rw[hO,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ g1)]
        calc
          an (ao R) t (f t)^(2*r*s)*
              ((A j).eval t*(an (aF R r) t (f t)^j.val / an (ao R) t (f t)^(2*r*j.val)))
            = (A j).eval t*an (aF R r) t (f t)^j.val*
               (an (ao R) t (f t)^(2*r*s) /
                an (ao R) t (f t)^(2*r*j.val)):=by ring
          _=_:=by rw[Hm]
      exact (mul_eq_zero.mp Hl).resolve_left (pow_ne_zero _ g1)
     obtain⟨q,T₁,c,C,gU,hc,g7,hb⟩:=aj hs A gp g4 (by linarith:1 ≤ TG) ho H5
     exact⟨q,T₁,c,C,by linarith,hc,g7,hb⟩
    choose qs Ts cs Cs hTs hcs hcsCs hbs using h8
    have hA : ∀ r:ℕ,qs (r+1)+1 ≤ qs r:=by
     intro r
     set Tm:=max (Ts r) (Ts (r+1))
     have Hk:1 ≤ Tm:=by linarith [hTs r,le_max_left (Ts r) (Ts (r+1))]
     have Hz:ContDiffOn ℝ 1 (iteratedDeriv r f) (Ici Tm):=by
      have Hg:ContDiffOn ℝ (1:ℕ) (iteratedDeriv r f) (Ioi T₀):=
        (contDiffOn_succ_iff_deriv_of_isOpen (n:=(0:ℕ)) isOpen_Ioi).mpr
          ⟨fun t ht=>((H4 r).1 t ht).differentiableAt.differentiableWithinAt,
            by simp,by
            rw[Nat.cast_zero,contDiffOn_zero]
            refine (ContinuousOn.congr (f:=iteratedDeriv (r+1) f) (fun t ht=>((H4 (r+1)).1 t ht).continuousAt.continuousWithinAt) ?_)
            intro t _;rw[iteratedDeriv_succ]⟩
      exact Hg.mono fun t ht=>by
        have h1:Tm ≤ t:=mem_Ici.mp ht
        have h2:Ts r ≤ Tm:=le_max_left _ _
        exact mem_Ioi.mpr (by linarith [hTs r])
     have hk : ∀ t≥Tm,deriv (iteratedDeriv r f) t=iteratedDeriv (r+1) f t:=by
      intro t _;rw[iteratedDeriv_succ]
     refine ak (C₁:=Cs (r+1)) Hk (hcs (r+1)) (lt_of_lt_of_le (hcs r) (hcsCs r)) Hz
      (fun t ht=>hbs r t (le_trans (le_max_left _ _) ht))
      (fun t ht => ?_)
     rw[hk t ht];exact hbs (r+1) t (le_trans (le_max_right _ _) ht)
    have hI : ∀ r:ℕ,qs r+(r:ℚ) ≤ qs 0:=by
     intro r
     induction r with
     | zero=>simp
     | succ r ih=>push_cast;linarith [hA r]
    set r:ℕ:=(Int.ceil (qs 0)).toNat+1
    have hg:qs r<0:=by
     have h1:qs 0≤(Int.ceil (qs 0):ℚ):=Int.le_ceil (qs 0)
     have h2:(Int.ceil (qs 0):ℚ)≤((Int.ceil (qs 0)).toNat:ℚ):=by
      exact_mod_cast Int.self_le_toNat (Int.ceil (qs 0))
     have h3:qs 0<(r:ℚ):=by simp only[r];push_cast;linarith
     linarith [hI r]
    set θ : ℝ := -(qs r:ℝ)
    have hθ : 0 < θ :=by
     simp only[θ,neg_pos];exact_mod_cast hg
    have H6:ContDiffOn ℝ r f (Ici (Ts r)):=(H4 r).2.2.mono fun x hx=>mem_Ici.mpr (by linarith [hTs r,mem_Ici.mp hx])
    refine am (by linarith [hTs r]) (lt_of_lt_of_le (hcs r) (hcsCs r)) hθ H6 ?_
    intro t ht
    obtain⟨g2,HO⟩:=hbs r t ht
    have H2:0 < t:=by linarith [hTs r]
    refine⟨lt_of_lt_of_le (mul_pos (hcs r) (Real.rpow_pos_of_pos H2 _)) g2,?_⟩
    simpa [θ] using HO
 intro ε hε
 set ε':ℝ := ε / (2*(k+1:ℝ))
 have hε':0 < ε':=by positivity
 choose Ns hNs using fun i=>hY i ε' hε'
 set B₀:ℕ:=Nat.ceil T₀+1
 set N₀:ℕ:=max (Nat.ceil (2*(B₀:ℝ) / ε)+1) (univ.sup Ns)
 refine⟨N₀,fun N hN => ?_⟩
 let S:=(Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,(R.map (_j (τ : ℤ))).eval z=0)
 have Hu:S⊆range B₀ ∪
    univ.biUnion (fun i:Fin k=>(Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,fs i (τ : ℝ)=z)):=by
  intro τ hτ
  obtain⟨hτI,z,hz⟩:=mem_filter.mp hτ
  by_cases HU:(τ : ℝ) < T₀
  · refine Finset.mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le ?_))
    have:(τ : ℝ)≤(Nat.ceil T₀:ℝ):=HU.le.trans (Nat.le_ceil T₀)
    exact_mod_cast this
  · refine Finset.mem_union_right _ (mem_biUnion.mpr ?_)
    have HH:an R (τ : ℝ) (z:ℝ)=0:=(aM R τ z).mp hz
    obtain⟨i,hi⟩:=(h6 τ (le_of_not_gt HU) z).mp HH
    exact⟨i,mem_univ i,mem_filter.mpr ⟨hτI,z,hi⟩⟩
 have h7:S.card ≤ B₀+
    ∑ i:Fin k,((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,fs i (τ : ℝ)=z)).card:=by
  calc
    S.card≤_:=card_le_card Hu
    _≤(range B₀).card+_:=card_union_le _ _
    _ ≤ B₀+_:=by rw[card_range];exact Nat.add_le_add_left card_biUnion_le _
 have H0:(B₀:ℝ)≤(ε / 2)*N:=by
  have h1:2*(B₀:ℝ) / ε ≤ (N:ℝ):=by
    have:Nat.ceil (2*(B₀:ℝ) / ε) ≤ N:=le_trans (by omega) (le_trans (le_max_left _ _) hN)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  calc
    (B₀:ℝ)=(ε / 2)*(2*(B₀:ℝ) / ε):=by field_simp
    _≤(ε / 2)*N:=mul_le_mul_of_nonneg_left h1 (by positivity)
 have hC:(∑ i:Fin k,(((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,fs i (τ : ℝ)=z)).card:ℝ))≤
    (ε / 2)*N:=by
  calc
    _ ≤ ∑ _i:Fin k,ε'*(N:ℝ):=sum_le_sum fun i _=>hNs i N (le_trans (Finset.le_sup (mem_univ i)) (le_trans (le_max_right _ _) hN))
    _=(k:ℝ) * ε'*N:=by simp[mul_assoc]
    _≤(ε / 2)*N:=by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
      simp only[ε'];rw[mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)];linarith
 calc
  (S.card:ℝ)
    ≤ (B₀:ℝ) + ∑ i:Fin k,(((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,fs i (τ : ℝ)=z)).card:ℝ):=by
     exact_mod_cast h7
  _≤(ε / 2)*N+(ε / 2)*N:=add_le_add H0 hC
  _ = ε * N:=by ring
private lemma aR{F:Type*}[Field F]{P Q:F[X]}(u:F)(hu:u≠0) (D:ℕ)(h7:P.natDegree=D)(h8:Q.natDegree=D) (h4 : ∀ j,Q.coeff j=u^(D-j)*P.coeff j) :
  Irreducible P↔Irreducible Q:=by
 have h5 : ∀(A B:F[X]) (v:F),v≠0 → A.natDegree=D → B.natDegree=D→
    (∀ j,B.coeff j=v^(D-j)*A.coeff j)→
    B=C (v^D)*A.comp (C v⁻¹ * X):=by
  intro A B v hv hAD _ hc
  ext j
  rw[hc j,coeff_C_mul,Polynomial.comp_eq_sum_left];rw[Polynomial.sum_def,finsetSum_coeff];simp_rw[mul_pow,← C_pow,← mul_assoc,← C_mul]
  simp only[coeff_C_mul,coeff_X_pow]
  by_cases h9:j∈A.support
  · have hj:j ≤ D:=hAD▸Polynomial.le_natDegree_of_mem_supp j h9
    rw[sum_eq_single j (fun k _ hkj=>by rw[if_neg hkj.symm,mul_zero])
     (fun h=>(h h9).elim),if_pos rfl,mul_one]
    have h3:D=(D-j)+j:=by omega
    conv_rhs=>rw[h3,pow_add]
    calc
     v^(D-j)*A.coeff j
      = v^(D-j)*(v*v⁻¹)^j*A.coeff j:=by rw[mul_inv_cancel₀ hv,one_pow,mul_one]
     _=v^(D-j)*v^j*(A.coeff j*v⁻¹ ^ j):=by rw[mul_pow];ring
  · have h6:A.coeff j=0:=Polynomial.notMem_support_iff.mp h9
    rw[h6,mul_zero,sum_eq_zero fun k hk=>by
     rw[if_neg (fun h:j=k=>h9 (h▸hk)),mul_zero],mul_zero]
 let e:F[X] ≃+* F[X]:=
  { toFun:=fun A=>A.comp (C u⁻¹ * X)
    invFun:=fun B=>B.comp (C u*X)
    left_inv:=fun A=>by
     have h1:(C u⁻¹ * X).comp (C u*X)=X:=by
      rw[Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,← mul_assoc,← C_mul,inv_mul_cancel₀ hu,C_1,one_mul]
     dsimp only;rw[Polynomial.comp_assoc,h1,Polynomial.comp_X]
    right_inv:=fun B=>by
     have h1:(C u*X).comp (C u⁻¹ * X)=X:=by
      rw[Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,← mul_assoc,← C_mul,mul_inv_cancel₀ hu,C_1,one_mul]
     dsimp only;rw[Polynomial.comp_assoc,h1,Polynomial.comp_X]
    map_mul':=fun A B=>by simp[Polynomial.mul_comp]
    map_add':=fun A B=>by simp[Polynomial.add_comp] }
 have hQ:Q=C (u^D)*e P:=h5 P Q u hu h7 h8 h4
 have h0:IsUnit (C (u^D)):=isUnit_C.mpr (IsUnit.pow D (Ne.isUnit hu))
 have h2:Associated (e P) Q:=⟨h0.unit,by simp[hQ,mul_comm]⟩
 exact (MulEquiv.irreducible_iff e.toMulEquiv).symm.trans h2.irreducible_iff
private lemma aS{A:Type*}[CommRing A] [IsDomain A] (Q:(_F A)[X])(h4:Q.Monic) : ∃(L:A),L≠0 ∧ ∃ P:A[X],P.Monic∧P.natDegree=Q.natDegree∧
    (∀ j,_g A (_F A) (P.coeff j)= _g A (_F A) L^(Q.natDegree-j)*Q.coeff j)∧
    (Irreducible Q↔Irreducible (P.map (_g A (_F A)))):=by
 classical
 set D:=Q.natDegree
 obtain⟨L,hL,Q₀,h5⟩:=aN Q
 have h3 : ∀ j,_g A (_F A) (Q₀.coeff j)=
    _g A (_F A) L*Q.coeff j:=fun j=>by
  simpa [coeff_map,coeff_C_mul] using congr_arg (·.coeff j) h5
 let P:A[X]:=X^D+ ∑ j∈range D,monomial j (L^(D-1-j)*Q₀.coeff j)
 have h0:(∑ j∈range D,monomial j (L^(D-1-j)*Q₀.coeff j)).degree<(D:WithBot ℕ):=by
  rw[Polynomial.degree_lt_iff_coeff_zero]
  intro m hm;rw[finsetSum_coeff]
  exact sum_eq_zero fun j hj=>by
    rw[coeff_monomial,if_neg (by have:j < D:=mem_range.mp hj;have:D ≤ m:=hm;omega)]
 have h1:P.Monic:=Polynomial.monic_X_pow_add h0
 have h2:P.natDegree=D:=
  (Polynomial.natDegree_add_eq_left_of_degree_lt
    (by rwa[degree_X_pow])).trans (natDegree_X_pow D)
 have h7 : ∀ j,_g A (_F A) (P.coeff j)=
    _g A (_F A) L^(D-j)*Q.coeff j:=by
  intro j
  simp only[P,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_monomial]
  rcases lt_trichotomy j D with hlt | rfl | hgt
  · rw[if_neg hlt.ne,zero_add,sum_eq_single j (fun k _ hkj=>if_neg hkj) (fun h=>(h (mem_range.mpr hlt)).elim),
     if_pos rfl,map_mul,map_pow,h3 j,← mul_assoc,← pow_succ]
    exact congr_arg (· * Q.coeff j) (congr_arg _ (by omega))
  · rw[if_pos rfl,sum_eq_zero fun k hk=>if_neg (mem_range.mp hk).ne,
     add_zero,map_one,Nat.sub_self,pow_zero,one_mul,show Q.coeff D=1 from h4.leadingCoeff]
  · rw[if_neg hgt.ne',zero_add,sum_eq_zero fun k hk=>if_neg (by have:=mem_range.mp hk;omega),map_zero,_z hgt,mul_zero]
 have h6:_g A (_F A) L≠0:=(map_ne_zero_iff _ (_q A (_F A))).mpr hL
 refine⟨L,hL,P,h1,h2,h7,?_⟩
 refine aR (_g A (_F A) L) h6 D rfl
  ((h1.natDegree_map _).trans h2) fun j => ?_
 rw[coeff_map,h7 j]
private noncomputable def aT{A:Type*}[CommRing A] [IsDomain A] [Algebra ℚ A] (ev:A →ₐ[ℚ] ℚ):Subring (_F A) where
 carrier:={x | ∃ a b:A,ev b≠0∧ x*_g A (_F A) b=_g A (_F A) a}
 mul_mem':=by
  rintro x y ⟨ax,bx,hbx,hx⟩ ⟨ay,by_,hby,hy⟩
  refine⟨ax*ay,bx*by_,by rw[map_mul];exact mul_ne_zero hbx hby,?_⟩
  rw[map_mul,map_mul]
  calc
   x*y*(_g A (_F A) bx*_g A (_F A) by_)
    = (x*_g A (_F A) bx)*(y*_g A (_F A) by_):=by ring
   _=_:=by rw[hx,hy]
 add_mem':=by
  rintro x y ⟨ax,bx,hbx,hx⟩ ⟨ay,by_,hby,hy⟩
  refine⟨ax*by_+ay*bx,bx*by_,by rw[map_mul];exact mul_ne_zero hbx hby,?_⟩
  rw[map_add,map_mul,map_mul,map_mul]
  calc
   (x+y)*(_g A (_F A) bx*_g A (_F A) by_)
    = (x*_g A (_F A) bx)*_g A (_F A) by_+(y*_g A (_F A) by_)*_g A (_F A) bx:=by ring
   _=_:=by rw[hx,hy]
 one_mem':=⟨1,1,by simp,by simp⟩
 zero_mem':=⟨0,1,by simp,by simp⟩
 neg_mem':=by rintro x ⟨a,b,hb,hx⟩;exact⟨-a,b,hb,by rw[map_neg,← hx];ring⟩
private noncomputable def aU{A:Type*}[CommRing A] [IsDomain A] [Algebra ℚ A] (ev:A →ₐ[ℚ] ℚ):aT ev →+* ℚ:=by
  have hspec : ∀(x:aT ev) (a b:A),ev b≠0→
     x.1*_g A (_F A) b=_g A (_F A) a→
     ev x.2.choose/ev x.2.choose_spec.choose=ev a/ev b:=by
   intro x a b hb h
   set a₀:=x.2.choose
   set b₀:=x.2.choose_spec.choose
   have hb₀:ev b₀≠0:=x.2.choose_spec.choose_spec.1
   have h₀:x.1*_g A (_F A) b₀=_g A (_F A) a₀:=x.2.choose_spec.choose_spec.2
   rw[div_eq_div_iff hb₀ hb,← map_mul,← map_mul];congr 1
   apply _q A (_F A)
   rw[map_mul,map_mul,← h₀,← h];ring
  refine
   { toFun:=fun x=>ev x.2.choose/ev x.2.choose_spec.choose
     map_one':=by
      rw[hspec 1 1 1 (by simp) (by simp)];simp
     map_zero':=by
      rw[hspec 0 0 1 (by simp) (by simp)];simp
     map_mul':=fun x y=>by
      obtain⟨ax,bx,hbx,hx⟩:=x.2
      obtain⟨ay,by_,hby,hy⟩:=y.2
      rw[hspec x ax bx hbx hx,hspec y ay by_ hby hy,hspec (x*y) (ax*ay) (bx*by_) (by rw[map_mul];exact mul_ne_zero hbx hby)
        (by change x.1*y.1*_=_;rw[map_mul,map_mul];linear_combination y.1*_g A (_F A) by_*hx+_g A (_F A) ax*hy)]
      simp[map_mul,div_mul_div_comm]
     map_add':=fun x y=>by
      obtain⟨ax,bx,hbx,hx⟩:=x.2
      obtain⟨ay,by_,hby,hy⟩:=y.2
      rw[hspec x ax bx hbx hx,hspec y ay by_ hby hy,hspec (x+y) (ax*by_+ay*bx) (bx*by_)
        (by rw[map_mul];exact mul_ne_zero hbx hby)
        (by change (x.1+y.1)*_=_;rw[map_add,map_mul,map_mul,map_mul];linear_combination _g A (_F A) by_*hx+_g A (_F A) bx*hy)]
      rw[div_add_div _ _ hbx hby];simp[map_add,map_mul];ring
 }
private lemma aV{A:Type*}[CommRing A] [IsDomain A] [Algebra ℚ A] (ev:A →ₐ[ℚ] ℚ)(x:aT ev)(a b:A)(hb:ev b≠0)
  (h:x.1*_g A (_F A) b=_g A (_F A) a) :
  aU ev x=ev a/ev b:=by
 set a₀:=x.2.choose
 set b₀:=x.2.choose_spec.choose
 have h0:ev b₀≠0:=x.2.choose_spec.choose_spec.1
 have h₀:x.1*_g A (_F A) b₀=_g A (_F A) a₀:=x.2.choose_spec.choose_spec.2
 change ev a₀/ev b₀=ev a/ev b
 rw[div_eq_div_iff h0 hb,← map_mul,← map_mul];congr 1
 apply _q A (_F A)
 rw[map_mul,map_mul,← h₀,← h];ring
private lemma aW{L:Type*}[Field L] (f:ℚ →+* L) (h1 : ∀ z:L,∃ p:ℚ[X],p≠0∧eval₂ f z p=0) : ∃ ι : L →+* _O ℚ,∀ q:ℚ,ι (f q)=_g ℚ (_O ℚ) q:=by
 have:CharZero L:=⟨fun a b h=>Nat.cast_injective (R:=ℚ) (f.injective (by simpa only[map_natCast] using h))⟩
 have hf : ∀ q:ℚ,f q=_g ℚ L q:=fun q=>by simp
 have h0:f=_g ℚ L:=_h hf
 have:Algebra.IsAlgebraic ℚ L:=⟨fun z=>by
  obtain⟨p,hp,hz⟩:=h1 z
  exact⟨p,hp,by change eval₂ (_g ℚ L) z p=0;rwa[← h0]⟩⟩
 let ι : L →ₐ[ℚ] _O ℚ:=IsAlgClosed.lift
 exact⟨ι.toRingHom,fun q=>by rw[hf];exact ι.commutes q⟩
private lemma aX{K Ω : Type*}[Field K] [Field Ω] [Algebra K Ω] (iZK:ℤ[X] →+* K)(h0 : @IsFractionRing ℤ[X] _ K _ iZK.toAlgebra)
  {c : Ω}(hc : ∃ P:ℤ[X][X],P.Monic∧eval₂ ((_g K Ω).comp iZK) c P=0)
  (h5 : ¬∃ x:K,_g K Ω x=c) :
  ∃ R:ℤ[X][X],R.Monic∧2 ≤ R.natDegree∧Irreducible (R.map iZK)∧ eval₂ ((_g K Ω).comp iZK) c R=0:=by
 have hh : ∀(αZK:Algebra ℤ[X] K) (αZΩ : Algebra ℤ[X] Ω),αZK=iZK.toAlgebra → αZΩ = ((_g K Ω).comp iZK).toAlgebra→
   @IsFractionRing ℤ[X] _ K _ αZK→
   @IsIntegral ℤ[X] Ω _ _ αZΩ c→
   ∃ R:ℤ[X][X],R.Monic∧minpoly K c=R.map (@algebraMap ℤ[X] K _ _ αZK)∧eval₂ (@algebraMap ℤ[X] Ω _ _ αZΩ) c R=0:=by
  intro αZK αZΩ h1 h2 hfr hci
  let _:Algebra ℤ[X] K := αZK
  let _:Algebra ℤ[X] Ω := αZΩ
  have _:IsFractionRing ℤ[X] K:=hfr
  have _:IsScalarTower ℤ[X] K Ω :=IsScalarTower.of_algebraMap_eq' (by subst h1 h2;rfl)
  exact⟨minpoly ℤ[X] c,minpoly.monic hci,minpoly.isIntegrallyClosed_eq_field_fractions' K hci,minpoly.aeval ℤ[X] c⟩
 obtain⟨R,hk,h8,hf⟩:=hh iZK.toAlgebra ((_g K Ω).comp iZK).toAlgebra rfl rfl h0 hc
 have h6:IsIntegral K c:=by
  obtain⟨P,hb,h9⟩:=hc
  exact⟨P.map iZK,hb.map iZK,by rwa[eval₂_map]⟩
 have h3:Irreducible (R.map iZK):=h8▸minpoly.irreducible h6
 have h4:2 ≤ R.natDegree:=by
  have hd:(minpoly K c).natDegree=R.natDegree:=by rw[h8,hk.natDegree_map]
  have h7:1≤(minpoly K c).natDegree:=minpoly.natDegree_pos h6
  by_contra hg
  have hi:(minpoly K c).natDegree=1:=by omega
  have hj:(minpoly K c).Monic:=minpoly.monic h6
  have he:minpoly K c=X+C ((minpoly K c).coeff 0):=by
   ext n;rcases n with _ | _ | n
   · simp
   · simp[show (minpoly K c).coeff 1=1 by rw[← hi];exact hj.leadingCoeff]
   · rw[_z (by omega)];simp[coeff_X]
  have ha:=minpoly.aeval K c
  rw[he,map_add,aeval_X,aeval_C] at ha;exact h5 ⟨-(minpoly K c).coeff 0,by rw[map_neg];exact (eq_neg_of_add_eq_zero_left ha).symm⟩
 exact⟨R,hk,h4,h3,hf⟩
private lemma aY{A:Type*}[CommRing A] [IsDomain A] [Algebra ℚ A] (ev:A →ₐ[ℚ] ℚ)(S:Finset (_O (_F A)))
  (h5 : ∀ α ∈ S,∃ P:Polynomial (aT ev),P.Monic∧ eval₂ ((_g (_F A) (_O (_F A))).comp (aT ev).subtype) α P=0) :
  ∃(B:Subring (_O (_F A))) (ψ : B →+* _O ℚ), (∀ x:aT ev, ∃ hx:_g (_F A) (_O (_F A)) x.1∈B, ψ ⟨_,hx⟩=_g ℚ (_O ℚ) (aU ev x))∧
    (∀ α ∈ S,α ∈ B):=by
 let ιR:aT ev →+* _O (_F A):=(_g (_F A) (_O (_F A))).comp (aT ev).subtype
 let _:Algebra (aT ev) (_O (_F A)) := ιR.toAlgebra
 let B₁:Subalgebra (aT ev) (_O (_F A)):=Algebra.adjoin (aT ev) (S:Set (_O (_F A)))
 have h3:Algebra.IsIntegral (aT ev) B₁:=Algebra.IsIntegral.adjoin fun α hα => h5 α hα
 let 𝔪 : Ideal (aT ev):=RingHom.ker (aU ev)
 let h7:ℚ →+* aT ev:=
  { toFun:=fun q=>⟨_g A (_F A) (_g ℚ A q),_g ℚ A q,1,by simp,by simp⟩
    map_one':=_s (by simp)
    map_zero':=_s (by simp)
    map_mul':=fun a b=>_s (by simp)
    map_add':=fun a b=>_s (by simp) }
 have h9 : ∀ q:ℚ,aU ev (h7 q)=q:=fun q=>by
  rw[aV ev (h7 q) (_g ℚ A q) 1 (by simp)
    (by change _g A (_F A) _*_=_;simp)]
  simp
 have h2:Function.Surjective (aU ev):=fun q=>⟨h7 q,h9 q⟩
 have : 𝔪.IsMaximal:=
  Ideal.Quotient.maximal_of_isField 𝔪
    ((RingHom.quotientKerEquivOfSurjective h2).toMulEquiv.isField (Field.toIsField ℚ))
 have h0:Function.Injective (_g (aT ev) B₁):=fun x y h=>
  _s ((_g (_F A) (_O (_F A))).injective (congr_arg Subtype.val h))
 have h6:Ideal.comap (_g (aT ev) B₁) (⊥ : Ideal B₁) ≤ 𝔪 := fun x hx=>by
  rw[Ideal.mem_comap,Ideal.mem_bot] at hx
  have hb:x=0:=h0 (by rwa[map_zero]);rw[hb];exact 𝔪.zero_mem
 obtain⟨𝔐,h𝔐_max,h𝔐_over⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral 𝔪 h6
 let fQ:ℚ →+* B₁ ⧸ 𝔐 := (Ideal.Quotient.mk 𝔐).comp ((_g (aT ev) B₁).comp h7)
 have h4 : ∀ c:aT ev,(Ideal.Quotient.mk 𝔐) (_g (aT ev) B₁ c)=fQ (aU ev c):=fun c=>by
  have h8:c-h7 (aU ev c) ∈ 𝔪 :=by
    change (aU ev) (c-h7 (aU ev c))=0;rw[map_sub,h9,sub_self]
  exact Ideal.Quotient.eq.mpr (by change _g _ B₁ c-_g _ B₁ (h7 (aU ev c)) ∈ 𝔐;rw[← map_sub,← Ideal.mem_comap,h𝔐_over];exact h8)
 obtain⟨ιQ,hιQ⟩ := @aW (B₁ ⧸ 𝔐) (Ideal.Quotient.field 𝔐) fQ fun z=>by
  obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
  obtain⟨p,h1,ha⟩:=Algebra.IsIntegral.isIntegral (R:=aT ev) x
  refine⟨p.map (aU ev),(h1.map _).ne_zero,?_⟩
  rw[eval₂_map,show fQ.comp (aU ev)=(Ideal.Quotient.mk 𝔐).comp (_g (aT ev) B₁) from _h fun c=>(h4 c).symm,
    ← Polynomial.hom_eval₂,ha,map_zero]
 refine⟨B₁.toSubring,ιQ.comp (Ideal.Quotient.mk 𝔐),fun x=>⟨B₁.algebraMap_mem x,?_⟩,fun α hα => Algebra.subset_adjoin hα⟩
 change ιQ ((Ideal.Quotient.mk 𝔐) (_g (aT ev) B₁ x))=_
 rw[h4 x,hιQ]
private lemma a0{Ω : Type*}[Field Ω] [IsAlgClosed Ω] : ∀(D:ℕ) (P:Polynomial Ω),P.Monic → P.natDegree=D→
   ∃ y:Fin D → Ω,P = ∏ i:Fin D,(X-C (y i))
 | 0,P,hmon,hdeg=> ⟨Fin.elim0,by rw[eq_one_of_monic_natDegree_zero hmon hdeg];simp⟩
 | D+1,P,hmon,hdeg=>by
   obtain⟨r,hr⟩:=IsAlgClosed.exists_root P (by rw[degree_eq_natDegree hmon.ne_zero,hdeg];exact_mod_cast Nat.succ_ne_zero D)
   obtain⟨Q,hQ⟩:=dvd_iff_isRoot.mpr hr
   have h2:(X-C r).Monic:=monic_X_sub_C r
   have h0:Q.Monic:=h2.of_mul_monic_left (hQ▸hmon)
   have h1:Q.natDegree=D:=by
    have:=congr_arg natDegree hQ
    rw[hdeg,h2.natDegree_mul h0,natDegree_X_sub_C] at this;omega
   obtain⟨y',hy'⟩:=a0 D Q h0 h1
   refine⟨Fin.cons r y',?_⟩
   rw[Fin.prod_univ_succ,Fin.cons_zero,hQ,hy'];rfl
private lemma a1{L:Type*}[Field L] : ∀(D:ℕ) (y:Fin D → L) (g:L[X]),g.Monic→ g ∣ ∏ i:Fin D,(X-C (y i))→
   ∃ S:Finset (Fin D),S.card=g.natDegree∧ g = ∏ i∈S,(X-C (y i))
 | 0,_,g,hg,hdvd=>by
   simp only[Finset.univ_eq_empty,Finset.prod_empty] at hdvd
   have h8:g.natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
   exact⟨∅,by simp[h8],by
     rw[eq_one_of_monic_natDegree_zero hg h8,Finset.prod_empty]⟩
 | D+1,y,g,hg,hdvd=>by
   rw[Fin.prod_univ_succ] at hdvd
   set h7:=X-C (y 0)
   have h1:h7.Monic:=monic_X_sub_C _
   by_cases h0:h7∣g
   · obtain⟨g₁,rfl⟩:=h0
     have h2:g₁.Monic:=h1.of_mul_monic_left hg
     have h4:g₁ ∣ ∏ i:Fin D,(X-C (y i.succ)):= (mul_dvd_mul_iff_left h1.ne_zero).mp hdvd
     obtain⟨S',h9,ha⟩:=a1 D (fun i=>y i.succ) g₁ h2 h4
     let S:Finset (Fin (D+1)):= insert 0 (S'.map ⟨Fin.succ,Fin.succ_injective D⟩)
     have h6:(0:Fin (D+1))∉S'.map ⟨Fin.succ,Fin.succ_injective D⟩:=by
       simp
     refine⟨S,?_,?_⟩
     · rw[Finset.card_insert_of_notMem h6,Finset.card_map,h9,h1.natDegree_mul h2,natDegree_X_sub_C,add_comm]
     · rw[prod_insert h6,Finset.prod_map,ha];rfl
   · have h3:Prime h7:=Polynomial.prime_X_sub_C (y 0)
     have h5:IsCoprime g h7:=(h3.irreducible.coprime_iff_not_dvd.mpr h0).symm
     have h4:g ∣ ∏ i:Fin D,(X-C (y i.succ)):=h5.dvd_of_dvd_mul_left hdvd
     obtain⟨S',h9,ha⟩:=a1 D (fun i=>y i.succ) g hg h4
     exact⟨S'.map ⟨Fin.succ,Fin.succ_injective D⟩,by simp[h9],by
       rw[Finset.prod_map];exact ha⟩
private lemma a2
 (Ps:List ℚ[X][X]) (HA : ∀ P∈Ps,P.Monic∧Irreducible (P.map aI)) (δ : ℚ[X])(hδ : δ ≠ 0) : ∃ τ : ℤ,δ.eval (τ : ℚ)≠0∧
     ∀ P∈Ps,Irreducible (P.map (_j (τ : ℚ))):=by
 classical
 have H7 : ∀ P:ℚ[X][X],P.Monic∧Irreducible (P.map aI)→
     ∃ Rs:List ℤ[X][X],(∀ R∈Rs,R.Monic∧2 ≤ R.natDegree∧Irreducible (R.map aK))∧
       (∀ τ : ℤ,(∀ R∈Rs,∀ z:ℤ,(R.map (_j τ)).eval z≠0)→Irreducible (P.map (_j (τ : ℚ)))):=by
   rintro P ⟨hPmon,hPirr⟩
   set D:=P.natDegree
   by_cases HL:D<2
   ·
     have HY:D=1:=by
       rcases (by omega:D=0∨D=1) with h0 | h1
       · exfalso;rw[eq_one_of_monic_natDegree_zero hPmon h0,Polynomial.map_one] at hPirr
         exact not_irreducible_one hPirr
       · exact h1
     exact⟨[],by simp,fun τ _=>
       irreducible_of_degree_eq_one (by
         rw[degree_eq_natDegree (hPmon.map _).ne_zero,hPmon.natDegree_map,show P.natDegree=1 from HY];rfl)⟩
   have hD:2 ≤ D:=by omega
   let m:ℕ := ∏ j∈range D,∏ i∈range ((P.coeff j).natDegree+1),((P.coeff j).coeff i).den
   have H3:0 < m:=prod_pos fun j _=>prod_pos fun i _=>Rat.den_pos _
   have hW : ∀ j < D,∃ p:ℤ[X],p.map (_Z ℚ)=(m:ℚ) • P.coeff j:=by
     intro j hj
     have Hr : ∀ i,((P.coeff j).coeff i).den∣m:=fun i=>by
       by_cases hi:i<(P.coeff j).natDegree+1
       · exact dvd_trans (Finset.dvd_prod_of_mem (fun i=>((P.coeff j).coeff i).den) (mem_range.mpr hi))
           (Finset.dvd_prod_of_mem (fun j => ∏ i∈range ((P.coeff j).natDegree+1),((P.coeff j).coeff i).den) (mem_range.mpr hj))
       · rw[_z (by omega),Rat.den_zero];exact one_dvd _
     refine⟨∑ i∈range ((P.coeff j).natDegree+1),monomial i (((P.coeff j).coeff i).num*((m:ℤ)/((P.coeff j).coeff i).den)),?_⟩
     ext i
     rw[coeff_map,finsetSum_coeff,coeff_smul,smul_eq_mul];simp only[coeff_monomial]
     by_cases hi:i∈range ((P.coeff j).natDegree+1)
     · rw[sum_eq_single i (fun k _ hki=>if_neg hki) (fun h=>(h hi).elim),if_pos rfl]
       set q:=(P.coeff j).coeff i
       obtain⟨k,hV⟩:=Hr i
       have hk:(m:ℤ)=(q.den:ℤ)*(k:ℤ):=by exact_mod_cast hV
       have hv:(q.den:ℤ)≠0:=Nat.cast_ne_zero.mpr q.den_nz
       have h1:q.num*((m:ℤ)/(q.den:ℤ))=q.num*(k:ℤ):=by rw[hk,Int.mul_ediv_cancel_left _ hv]
       rw[h1]
       have HT:(m:ℚ)=(q.den:ℚ)*(k:ℚ):=by exact_mod_cast hk
       have Ha:(q.den:ℚ)≠0:=Nat.cast_ne_zero.mpr q.den_nz
       change ((q.num*(k:ℤ):ℤ):ℚ)=(m:ℚ)*q
       have g3:(q.num:ℚ)*(k:ℚ)=(m:ℚ)*q:=by
         rw[HT];have g8:=mul_div_cancel₀ (q.num:ℚ) Ha;rw[Rat.num_div_den] at g8;linear_combination (k:ℚ)*g8.symm
       change (((q.num*(k:ℤ):ℤ):ℚ))=(m:ℚ)*q
       push_cast;exact g3
     · rw[sum_eq_zero fun k hk=>if_neg (fun h:k=i=>hi (h▸hk)),map_zero]
       have HQ:(P.coeff j).natDegree < i:=by simp only[mem_range,not_lt] at hi;omega
       rw[_z HQ,mul_zero]
   let pZ:ℕ→ℤ[X]:=fun j=>if hj:j < D then (hW j hj).choose else 0
   let PZ:ℤ[X][X]:=X^D+ ∑ j∈range D,monomial j ((m:ℤ[X])^(D-1-j)*pZ j)
   have hT:(∑ j∈range D,monomial j ((m:ℤ[X])^(D-1-j)*pZ j)).degree<(D:WithBot ℕ):=by
     rw[Polynomial.degree_lt_iff_coeff_zero];intro k hk;rw[finsetSum_coeff]
     exact sum_eq_zero fun j hj=>by
       rw[coeff_monomial,if_neg (by have:=mem_range.mp hj;have:D ≤ k:=hk;omega)]
   have hF:PZ.Monic:=Polynomial.monic_X_pow_add hT
   have hx:PZ.natDegree=D:=
     (Polynomial.natDegree_add_eq_left_of_degree_lt
       (by rwa[degree_X_pow])).trans (natDegree_X_pow D)
   have h6 : ∀ j,aJ (PZ.coeff j)=(m:ℚ[X])^(D-j)*P.coeff j:=by
     intro j
     simp only[PZ,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_monomial]
     rcases lt_trichotomy j D with HQ | rfl | hgt
     · rw[if_neg HQ.ne,zero_add,sum_eq_single j (fun k _ hkj=>if_neg hkj) (fun h=>(h (mem_range.mpr HQ)).elim),if_pos rfl,map_mul,map_pow]
       simp only[pZ,dif_pos HQ]
       have HU:aJ (hW j HQ).choose=(m:ℚ[X])*P.coeff j:=by
         change ((hW j HQ).choose).map (_Z ℚ)=_
         rw[(hW j HQ).choose_spec];ext i;simp
       rw[HU,show aJ (m:ℤ[X])=(m:ℚ[X]) from map_natCast _ m,← mul_assoc,← pow_succ];exact congr_arg (· * P.coeff j) (congr_arg _ (by omega))
     · rw[if_pos rfl,sum_eq_zero fun k hk=>if_neg (mem_range.mp hk).ne,add_zero,map_one,Nat.sub_self,pow_zero,one_mul,
         show P.coeff D=1 from hPmon.leadingCoeff]
     · rw[if_neg hgt.ne',zero_add,sum_eq_zero fun k hk=>if_neg (by have:=mem_range.mp hk;omega),map_zero,_z hgt,mul_zero]
   have gK:(m:ℚ)≠0:=Nat.cast_ne_zero.mpr H3.ne'
   have:CharZero (_F ℚ[X]):=charZero_of_injective_algebraMap (fun a b h=>Polynomial.C_injective (_q ℚ[X] (_F ℚ[X]) (by rw[algebraMap_apply ℚ ℚ[X] (_F ℚ[X]),algebraMap_apply ℚ ℚ[X] (_F ℚ[X])] at h;exact h)))
   have g7:(m:_F ℚ[X])≠0:=Nat.cast_ne_zero.mpr H3.ne'
   have hg:Irreducible (PZ.map aK):=
     (aR (m:_F ℚ[X]) g7 D
       (hPmon.natDegree_map _) ((hF.natDegree_map _).trans hx) fun j=>by
         rw[coeff_map,coeff_map,comp_apply,h6 j,map_mul,map_pow,map_natCast]).mp hPirr
   set K:=_F ℚ[X]
   set Ω := _O K
   let _:Algebra ℤ[X] K:=aK.toAlgebra
   let _:Algebra ℤ[X] Ω := ((algebraMap K Ω).comp aK).toAlgebra
   have:IsScalarTower ℤ[X] K Ω := IsScalarTower.of_algebraMap_smul fun _ _=>rfl
   have hI:Function.Injective (algebraMap ℤ[X] K):=
     (_q ℚ[X] K).comp
       (Polynomial.map_injective _ Int.cast_injective)
   have hM:IsFractionRing ℤ[X] K:=by
     refine⟨fun ⟨p,hp⟩=>Ne.isUnit fun h=>mem_nonZeroDivisors_iff_ne_zero.mp hp (hI (by rw[h,map_zero])),fun x => ?_,fun {p q} h=>⟨1,by simp[hI h]⟩⟩
     have hO:=IsLocalization.surj (nonZeroDivisors ℚ[X]) x
     set a:ℚ[X]:=hO.choose.1
     set b:ℚ[X]:=hO.choose.2.1
     have hb:b∈nonZeroDivisors ℚ[X]:=hO.choose.2.2
     have Hs:x*algebraMap ℚ[X] K b=algebraMap ℚ[X] K a:=hO.choose_spec
     let n:ℕ:=(∏ i∈range (a.natDegree+1),(a.coeff i).den)*(∏ i∈range (b.natDegree+1),(b.coeff i).den)
     have hn:0 < n:=mul_pos (prod_pos fun _ _=>Rat.den_pos _)
       (prod_pos fun _ _=>Rat.den_pos _)
     have Hb : ∀(q:ℚ[X]),(∀ i,(q.coeff i).den∣n)→
         ∃ p:ℤ[X],aJ p=(n:ℚ[X])*q:=by
       intro q HB
       refine⟨∑ i∈range (q.natDegree+1),monomial i ((q.coeff i).num*((n:ℤ)/(q.coeff i).den)),?_⟩
       ext i
       simp only[aJ,Polynomial.coe_mapRingHom,coeff_map,finsetSum_coeff,coeff_monomial,Polynomial.coeff_natCast_mul]
       by_cases hi:i∈range (q.natDegree+1)
       · rw[sum_eq_single i (fun k _ hki=>if_neg hki) (fun h=>(h hi).elim),if_pos rfl]
         obtain⟨k,hV⟩:=HB i
         have hk:(n:ℤ)=((q.coeff i).den:ℤ)*(k:ℤ):=by exact_mod_cast hV
         have h1:(q.coeff i).num*((n:ℤ)/(q.coeff i).den)=(q.coeff i).num*(k:ℤ):=by
           rw[hk,Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr (q.coeff i).den_nz)]
         rw[h1]
         have g2:(n:ℚ)=((q.coeff i).den:ℚ)*(k:ℚ):=by exact_mod_cast hk
         have g9:((q.coeff i).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (q.coeff i).den_nz
         change (((q.coeff i).num*(k:ℤ):ℤ):ℚ)=(n:ℚ)*q.coeff i
         have g3:((q.coeff i).num:ℚ)*(k:ℚ)=(n:ℚ)*q.coeff i:=by rw[g2];have g8:=mul_div_cancel₀ ((q.coeff i).num:ℚ) g9;rw[Rat.num_div_den] at g8;linear_combination (k:ℚ)*g8.symm
         simpa using g3
       · rw[sum_eq_zero fun k hk=>if_neg (fun h:k=i=>hi (h▸hk)),map_zero]
         have HQ:q.natDegree < i:=by simp only[mem_range,not_lt] at hi;omega
         rw[_z HQ,mul_zero]
     obtain⟨aZ,HV⟩:=Hb a fun i=>by
       by_cases hi:i < a.natDegree+1
       · exact (Finset.dvd_prod_of_mem _ (mem_range.mpr hi)).trans
           (dvd_mul_right _ _)
       · rw[_z (by omega),Rat.den_zero];exact one_dvd _
     obtain⟨bZ,HE⟩:=Hb b fun i=>by
       by_cases hi:i < b.natDegree+1
       · exact dvd_trans (Finset.dvd_prod_of_mem (fun i=>(b.coeff i).den) (mem_range.mpr hi))
           (Nat.dvd_mul_left _ _)
       · rw[_z (by omega),Rat.den_zero];exact one_dvd _
     have Hy:b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hb
     have Hx:bZ≠0:=fun h=>by
       rw[h,map_zero] at HE;exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') Hy HE.symm
     refine⟨(aZ,⟨bZ,mem_nonZeroDivisors_iff_ne_zero.mpr Hx⟩),?_⟩
     change x*aI (aJ bZ)=aI (aJ aZ)
     rw[HV,HE,map_mul,map_mul]
     have hx':x*aI b=aI a:=Hs
     linear_combination aI (n:ℚ[X])*hx'
   obtain⟨y,hy⟩:=a0 D (PZ.map (algebraMap ℤ[X] Ω))
     (hF.map _) ((hF.natDegree_map _).trans hx)
   have hH : ∀ i:Fin D,IsIntegral ℤ[X] (y i):=fun i=>by
     refine⟨PZ,hF,?_⟩
     rw[eval₂_eq_eval_map,hy,eval_prod];exact Finset.prod_eq_zero (mem_univ i) (by simp)
   let hE:Finset (Finset (Fin D)):=univ.filter fun S:Finset (Fin D)=>1 ≤ S.card∧S.card < D
   have Hv : ∀ S∈hE,∃(j:ℕ) (R:ℤ[X][X]),R.Monic∧2 ≤ R.natDegree∧Irreducible (R.map aK)∧
       eval₂ (algebraMap ℤ[X] Ω)
         ((∏ i∈S,(X-C (y i))).coeff j) R=0:=by
     intro S hS
     obtain⟨HR,g6⟩:=(mem_filter.mp hS).2
     set gS:Polynomial Ω := ∏ i∈S,(X-C (y i))
     have Hi : ∃ j:ℕ,gS.coeff j∉Set.range (algebraMap K Ω):=by
       by_contra Hm
       have Hn : ∀ j,∃ c:K,algebraMap K Ω c=gS.coeff j:=fun j=>by
         by_contra HF;exact Hm ⟨j,fun ⟨c,hc⟩=>HF ⟨c,hc⟩⟩
       choose cf hcf using Hn
       let GK:K[X] := ∑ j∈range (gS.natDegree+1),monomial j (cf j)
       have hA:GK.map (algebraMap K Ω)=gS:=by
         ext j
         rw[coeff_map,finsetSum_coeff];simp only[coeff_monomial]
         by_cases hj:j∈range (gS.natDegree+1)
         · rw[sum_eq_single j (fun k _ hkj=>if_neg hkj) (fun h=>(h hj).elim),if_pos rfl,hcf j]
         · rw[sum_eq_zero fun k hk=>if_neg (fun h:k=j=>hj (h▸hk)),map_zero]
           have HQ:gS.natDegree < j:=by simp only[mem_range,not_lt] at hj;omega
           rw[_z HQ]
       have he:gS.natDegree=S.card:=(Polynomial.natDegree_prod_of_monic S _
         (fun i _=>monic_X_sub_C _)).trans (by simp)
       have h9:GK.natDegree=S.card:=by
         rw[← natDegree_map (algebraMap K Ω),hA,he]
       have hdvdΩ : GK.map (algebraMap K Ω)∣(PZ.map aK).map (algebraMap K Ω):=by
         rw[hA,Polynomial.map_map];change gS∣PZ.map (algebraMap ℤ[X] Ω)
         rw[hy];exact Finset.prod_dvd_prod_of_subset S univ _ (Finset.subset_univ S)
       obtain⟨HK,g5⟩:=(Polynomial.map_dvd_map' (algebraMap K Ω)).mp hdvdΩ
       have H2 : ¬IsUnit GK:=not_isUnit_of_natDegree_pos _ (by omega)
       have hZ : ¬IsUnit HK:=by
         have Hl:HK≠0:=fun h=>by simp[h] at g5;exact (hF.map _).ne_zero g5
         have hd:=congr_arg natDegree g5
         rw[natDegree_mul (fun h=>by simp[h] at h9;omega) Hl,(hF.natDegree_map _).trans hx,h9] at hd
         exact not_isUnit_of_natDegree_pos _ (by omega)
       exact (hg.isUnit_or_isUnit g5).elim H2 hZ
     obtain⟨j,ho⟩:=Hi
     set cS:=gS.coeff j
     have hs:IsIntegral ℤ[X] cS:=by
       have h5 : ∀(T:Finset (Fin D)) (k:ℕ),IsIntegral ℤ[X] ((∏ i∈T,(X-C (y i))).coeff k):=by
         intro T
         refine Finset.induction_on T (fun k => ?_) (fun a T ha ih k => ?_)
         · simp only[Finset.prod_empty,coeff_one]
           split_ifs
           · exact isIntegral_one
           · exact isIntegral_zero
         · rw[prod_insert ha,sub_mul,Polynomial.X_mul,coeff_sub,coeff_C_mul]
           refine IsIntegral.sub ?_ ((hH a).mul (ih k))
           cases k with
           | zero=>simp[isIntegral_zero]
           | succ k=>simpa using ih k
       exact h5 S j
     obtain⟨R,hG,hQ,H0,hh⟩:=aX aK hM hs ho
     exact⟨j,R,hG,hQ,H0,hh⟩
   let Rf:{S // S∈hE}→ℤ[X][X]:=fun S=>(Hv S.1 S.2).choose_spec.choose
   let Rs:List ℤ[X][X]:=hE.attach.toList.map Rf
   refine⟨Rs,?_,?_⟩
   · intro R hR
     obtain⟨⟨S,hS⟩,_,rfl⟩:=List.mem_map.mp hR
     obtain⟨h1,h2,h3,_⟩:=(Hv S hS).choose_spec.choose_spec
     exact⟨h1,h2,h3⟩
   · intro τ hτ_no
     set PτZ:ℤ[X]:=PZ.map (_j τ)
     have hPτZ_mon:PτZ.Monic:=hF.map _
     have hPτZ_deg:PτZ.natDegree=D:=(hF.natDegree_map _).trans hx
     have hPτ_irr:Irreducible (PτZ.map (_Z ℚ)):=by
       rw[← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hPτZ_mon.isPrimitive]
       refine⟨not_isUnit_of_natDegree_pos PτZ (by omega),?_⟩
       intro g₀ h₀ HI
       by_contra H6
       have H8 : ¬IsUnit g₀:=fun h=>H6 (Or.inl h)
       have Hc : ¬IsUnit h₀:=fun h=>H6 (Or.inr h)
       have gL:g₀.leadingCoeff*h₀.leadingCoeff=1:=by
         rw[← leadingCoeff_mul,← HI];exact hPτZ_mon.leadingCoeff
       have hK:IsUnit g₀.leadingCoeff:=IsUnit.of_mul_eq_one _ gL
       set g:ℤ[X]:=C g₀.leadingCoeff*g₀
       have hJ:g.Monic:=by
         rw[Monic,leadingCoeff_mul,leadingCoeff_C]
         rcases Int.isUnit_iff.mp hK with h1 | h1 <;> simp[h1]
       have hY:g∣PτZ:=by
         refine⟨C g₀.leadingCoeff*h₀,?_⟩
         have HJ:g₀.leadingCoeff*g₀.leadingCoeff=1:=by
           rcases Int.isUnit_iff.mp hK with h1 | h1 <;> simp[h1]
         calc
           PτZ=C (g₀.leadingCoeff*g₀.leadingCoeff)*(g₀*h₀):=by
              rw[HJ,C_1,one_mul,HI]
           _=g*(C g₀.leadingCoeff*h₀):=by simp only[g,C_mul];ring
       have ht:1 ≤ g.natDegree:=by
         by_contra h0
         have HN:g.natDegree=0:=by omega
         have HP:g=1:=eq_one_of_monic_natDegree_zero hJ HN
         exact H8 (IsUnit.of_mul_eq_one (C g₀.leadingCoeff)
           (by rw[mul_comm];exact HP))
       have hB:g.natDegree < D:=by
         have hX:g₀≠0:=fun h=>by simp[h] at HI;exact hPτZ_mon.ne_zero HI
         have H1:h₀≠0:=fun h=>by simp[h] at HI;exact hPτZ_mon.ne_zero HI
         have hl:1 ≤ h₀.natDegree:=by
           by_contra g0
           have Hu:h₀.natDegree=0:=by omega
           obtain⟨c,rfl⟩:=natDegree_eq_zero.mp Hu
           have HX:IsUnit c:=IsUnit.of_mul_eq_one g₀.leadingCoeff
             (by rw[mul_comm,← leadingCoeff_C c];exact gL)
           exact Hc (isUnit_C.mpr HX)
         have HD:g.natDegree=g₀.natDegree:=by
           rcases Int.isUnit_iff.mp hK with h1 | h1 <;> simp[g,h1]
         have Hq:=congr_arg natDegree HI
         rw[hPτZ_deg,natDegree_mul hX H1] at Hq;omega
       let ev:ℚ[X] →ₐ[ℚ] ℚ:=aeval (τ : ℚ)
       let Hj:ℤ[X] →+* aT ev:=
         { toFun:=fun p=>⟨aK p,aJ p,1,by simp,by simp[aK]⟩
           map_one':=_s (map_one _)
           map_zero':=_s (map_zero _)
           map_mul':=fun a b=>_s (map_mul _ a b)
           map_add':=fun a b=>_s (map_add _ a b) }
       have hm : ∀ p:ℤ[X],aU ev (Hj p)=((p.eval τ : ℤ):ℚ):=fun p=>by
         rw[aV ev (Hj p) (aJ p) 1 (by simp) (by simp[Hj,aK]),map_one,div_one];simp[ev,aJ,aeval_def,eval₂_map]
       let F:Finset Ω := univ.image y
       obtain⟨B,ψ,hψ_loc,hψ_F⟩:=aY (A:=ℚ[X]) ev F fun α hα => by
         obtain⟨i,_,rfl⟩:=mem_image.mp hα
         refine⟨PZ.map Hj,hF.map _,?_⟩
         rw[eval₂_map]
         have Hh:((algebraMap K Ω).comp (aT ev).subtype).comp Hj=algebraMap ℤ[X] Ω := _h fun _=>rfl
         rw[Hh,eval₂_eq_eval_map,hy,eval_prod];exact Finset.prod_eq_zero (mem_univ i) (by simp)
       let yB:Fin D → B:=fun i=>⟨y i,hψ_F (y i) (Finset.mem_image_of_mem y (mem_univ i))⟩
       let g1:ℤ[X] →+* B:=
         { toFun:=fun p=>⟨algebraMap ℤ[X] Ω p,(hψ_loc (Hj p)).choose⟩
           map_one':=_s (map_one _)
           map_zero':=_s (map_zero _)
           map_mul':=fun a b=>_s (map_mul _ a b)
           map_add':=fun a b=>_s (map_add _ a b) }
       have hψ_Z : ∀ p:ℤ[X],ψ (g1 p)=algebraMap ℤ (_O ℚ) (p.eval τ):=fun p=>by
         change ψ ⟨_,(hψ_loc (Hj p)).choose⟩=_;rw[(hψ_loc (Hj p)).choose_spec,hm p];simp
       have Hw:PZ.map g1 = ∏ i:Fin D,(X-C (yB i)):=by
         apply Polynomial.map_injective B.subtype Subtype.val_injective
         rw[Polynomial.map_map,Polynomial.map_prod]
         have Hh:B.subtype.comp g1=algebraMap ℤ[X] Ω := rfl
         rw[Hh,hy];refine prod_congr rfl fun i _ => ?_
         simp[yB]
       have hPτ_split:PτZ.map (algebraMap ℤ (_O ℚ))=
           ∏ i:Fin D,(X-C (ψ (yB i))):=by
         have h1:=congr_arg (Polynomial.map ψ) Hw
         rw[Polynomial.map_map,Polynomial.map_prod] at h1
         have Hh : ψ.comp g1=
             (algebraMap ℤ (_O ℚ)).comp (_j τ):=by
           exact _h hψ_Z
         rw[Hh,← Polynomial.map_map] at h1
         simpa [PτZ] using h1
       have h4:g.map (algebraMap ℤ (_O ℚ))∣
           ∏ i:Fin D,(X-C (ψ (yB i))):=by
         rw[← hPτ_split];exact map_dvd (algebraMap ℤ (_O ℚ)) hY
       obtain⟨S,HO,HS⟩:=a1 D (fun i => ψ (yB i)) (g.map (algebraMap ℤ (_O ℚ)))
         (hJ.map (algebraMap ℤ (_O ℚ))) h4
       rw[hJ.natDegree_map (algebraMap ℤ (_O ℚ))] at HO
       have H9:S∈hE:=mem_filter.mpr ⟨mem_univ S,by omega,by omega⟩
       set jS:=(Hv S H9).choose
       set RS:=Rf ⟨S,H9⟩
       have hf:RS∈Rs:=List.mem_map.mpr ⟨⟨S,H9⟩,Finset.mem_toList.mpr (Finset.mem_attach _ _),rfl⟩
       have h8:eval₂ (algebraMap ℤ[X] Ω)
           ((∏ i∈S,(X-C (y i))).coeff jS) RS=0:=
         (Hv S H9).choose_spec.choose_spec.2.2.2
       set Hz:B[X] := ∏ i∈S,(X-C (yB i))
       set gp:B:=Hz.coeff jS
       have h7:gp.1=(∏ i∈S,(X-C (y i))).coeff jS:=by
         have:(Hz.map B.subtype).coeff jS=gp.1:=coeff_map _ _
         rw[← this];congr 1;simp only[Hz,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,yB];rfl
       have hψ_cSB : ψ gp=algebraMap ℤ (_O ℚ) (g.coeff jS):=by
         have h1:=congr_arg (fun q=>q.coeff jS) HS
         rw[coeff_map] at h1;rw[h1]
         have:(Hz.map ψ).coeff jS = ψ gp:=coeff_map _ _
         rw[← this];congr 1;simp only[Hz,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
       have H4:eval₂ g1 gp RS=0:=by
         apply _s
         change B.subtype (eval₂ g1 gp RS)=0
         rw[Polynomial.hom_eval₂];change eval₂ (algebraMap ℤ[X] Ω) gp.1 RS=0;rw[h7];exact h8
       have hψ0:=congr_arg ψ H4
       rw[map_zero,Polynomial.hom_eval₂,hψ_cSB] at hψ0
       have Hh : ψ.comp g1=
           (algebraMap ℤ (_O ℚ)).comp (_j τ):=by
         exact _h hψ_Z
       rw[Hh] at hψ0
       have He:eval₂ ((algebraMap ℤ (_O ℚ)).comp (_j τ)) (algebraMap ℤ (_O ℚ) (g.coeff jS)) RS=algebraMap ℤ (_O ℚ) ((RS.map (_j τ)).eval (g.coeff jS)):=by rw[eval_map,Polynomial.hom_eval₂]
       rw[He] at hψ0
       have H5:(RS.map (_j τ)).eval (g.coeff jS)=0:=Int.cast_injective (α := _O ℚ) (by simpa only[eq_intCast,Int.cast_zero] using hψ0)
       exact hτ_no RS hf (g.coeff jS) H5
     exact (aR (m:ℚ) gK D
       (hPmon.natDegree_map _) ((hPτZ_mon.natDegree_map _).trans hPτZ_deg) fun j=>by
         rw[coeff_map,coeff_map,coeff_map]
         have h1:=congr_arg (_j (τ : ℚ)) (h6 j)
         simp only[map_mul,map_pow,map_natCast] at h1;rw[← h1];simp[aJ,eval_map]).mpr hPτ_irr
 let Hk:{P // P∈Ps} → List ℤ[X][X]:=fun P=>(H7 P.1 (HA P.1 P.2)).choose
 let Hg:List ℤ[X][X]:=Ps.attach.flatMap Hk
 have hU : ∀ R∈Hg,R.Monic∧2 ≤ R.natDegree∧Irreducible (R.map aK):=by
   intro R hR
   obtain⟨⟨P,hP⟩,_,hRP⟩:=List.mem_flatMap.mp hR
   exact (H7 P (HA P hP)).choose_spec.1 R hRP
 set M:ℕ:=Hg.length
 set ε : ℝ:=1/(2*(M+1:ℝ))
 have hε : 0 < ε :=by positivity
 have hC : ∀ L:List ℤ[X][X],(∀ R∈L,R.Monic∧2 ≤ R.natDegree∧Irreducible (R.map aK))→
     ∃ N₀:ℕ,∀ N≥N₀,∀ R∈L,(((Icc 1 N).filter (fun τ : ℕ => ∃ z:ℤ,(R.map (_j (τ : ℤ))).eval z=0)).card:ℝ) ≤ ε * N:=by
   intro L hL
   induction L with
   | nil=>exact⟨0,fun _ _ _ h=>nomatch h⟩
   | cons R L ih=>
       obtain⟨h1,h2,h3⟩:=hL R (mem_cons_self ..)
       obtain⟨N₁,HG⟩:=aQ R h1 h2 h3 ε hε
       obtain⟨N₂,HH⟩:=ih (fun R' hR'=>hL R' (mem_cons_of_mem _ hR'))
       refine⟨max N₁ N₂,fun N hN R' hR' => ?_⟩
       rcases List.mem_cons.mp hR' with rfl | Hn
       · exact HG N (le_trans (le_max_left _ _) hN)
       · exact HH N (le_trans (le_max_right _ _) hN) R' Hn
 obtain⟨N₀,g4⟩:=hC Hg hU
 set N:ℕ:=max N₀ (2 * δ.natDegree+4)
 let HZ:Finset ℕ:=
   ((Icc 1 N).filter fun τ : ℕ => δ.eval (τ : ℚ)=0) ∪
   Hg.toFinset.biUnion (fun R=>(Icc 1 N).filter fun τ : ℕ => ∃ z:ℤ,(R.map (_j (τ : ℤ))).eval z=0)
 have hw:HZ.card<(Icc 1 N).card:=by
   have Ho:(Icc 1 N).card=N:=by simp
   rw[Ho]
   have hδ_card:((Icc 1 N).filter fun τ : ℕ => δ.eval (τ : ℚ)=0).card≤
       δ.natDegree:=by
     have Ht:(((Icc 1 N).filter fun τ : ℕ => δ.eval (τ : ℚ)=0).image
         (fun τ : ℕ=>(τ : ℚ))) ⊆ δ.roots.toFinset:=by
       intro q hq
       obtain⟨τ,hτ,rfl⟩:=mem_image.mp hq
       exact Multiset.mem_toFinset.mpr ((mem_roots hδ).mpr (mem_filter.mp hτ).2)
     let Sδ : Finset ℕ:=(Icc 1 N).filter fun τ : ℕ => δ.eval (τ : ℚ)=0
     have Hf:Function.Injective (fun τ : ℕ=>(τ : ℚ)):=Nat.cast_injective
     calc
       Sδ.card=(Sδ.image fun τ : ℕ=>(τ : ℚ)).card:=(Finset.card_image_of_injective Sδ Hf).symm
       _ ≤ δ.roots.toFinset.card:=card_le_card Ht
       _ ≤ δ.natDegree:=(Multiset.toFinset_card_le _).trans (card_roots' δ)
   have hr:((Hg.toFinset.biUnion fun R=>
       (Icc 1 N).filter fun τ : ℕ => ∃ z:ℤ,(R.map (_j (τ : ℤ))).eval z=0).card:ℝ)≤(N:ℝ)/2:=by
     calc
       _ ≤ ∑ R∈Hg.toFinset,(((Icc 1 N).filter fun τ : ℕ => ∃ z:ℤ,(R.map (_j (τ : ℤ))).eval z=0).card:ℝ):=by
           exact_mod_cast card_biUnion_le
       _ ≤ ∑ _R∈Hg.toFinset,ε * (N:ℝ):=sum_le_sum fun R hR=>g4 N (le_max_left _ _) R (List.mem_toFinset.mp hR)
       _=(Hg.toFinset.card:ℝ) * ε * N:=by simp[mul_assoc]
       _≤(M:ℝ) * ε * N:=by
           apply mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_right
              (by exact_mod_cast List.toFinset_card_le Hg) hε.le)
             (Nat.cast_nonneg N)
       _≤(N:ℝ)/2:=by
           simp only[ε]
           have HC:(0:ℝ)<2*(M+1:ℝ):=by positivity
           have:(M:ℝ)*(1/(2*(M+1:ℝ)))≤1/2:=by
             rw[mul_one_div,div_le_div_iff₀ HC (by positivity)];linarith
           calc
             (M:ℝ)*(1/(2*(M+1:ℝ)))*N≤(1/2)*N:=mul_le_mul_of_nonneg_right this (Nat.cast_nonneg N)
             _=N/2:=by ring
   have Hp:(HZ.card:ℝ)<(N:ℝ):=by
     have hu:(HZ.card:ℝ)≤(δ.natDegree:ℝ)+(N:ℝ)/2:=by
       have h1:HZ.card≤((Icc 1 N).filter fun τ : ℕ => δ.eval (τ : ℚ)=0).card+
           (Hg.toFinset.biUnion fun R=>(Icc 1 N).filter fun τ : ℕ => ∃ z:ℤ,(R.map (_j (τ : ℤ))).eval z=0).card:=
         card_union_le _ _
       have HM:(HZ.card:ℝ)≤(((Icc 1 N).filter fun τ : ℕ => δ.eval (τ : ℚ)=0).card:ℝ)+
           ((Hg.toFinset.biUnion fun R=>
             (Icc 1 N).filter fun τ : ℕ => ∃ z:ℤ,(R.map (_j (τ : ℤ))).eval z=0).card:ℝ):=by
         exact_mod_cast h1
       have hδR:(((Icc 1 N).filter fun τ : ℕ => δ.eval (τ : ℚ)=0).card:ℝ)≤(δ.natDegree:ℝ):=Nat.cast_le.mpr hδ_card
       linarith
     have HW:((2 * δ.natDegree+4:ℕ):ℝ)≤(N:ℝ):=Nat.cast_le.mpr (le_max_right N₀ (2 * δ.natDegree+4))
     push_cast at HW;linarith
   exact Nat.cast_lt.mp Hp
 obtain⟨τ,hτI,hτ_nbad⟩:=Finset.exists_mem_notMem_of_card_lt_card hw
 refine⟨(τ : ℤ),?_,?_⟩
 · intro h0
   apply hτ_nbad
   exact Finset.mem_union_left _ (mem_filter.mpr ⟨hτI,by simpa using h0⟩)
 · intro P hP
   refine (H7 P (HA P hP)).choose_spec.2 (τ : ℤ) fun R hR z hz=>hτ_nbad ?_
   have Hd:R∈Hg:=List.mem_flatMap.mpr ⟨⟨P,hP⟩,List.mem_attach _ _,hR⟩
   exact Finset.mem_union_right _ (mem_biUnion.mpr ⟨R,List.mem_toFinset.mpr Hd,mem_filter.mpr ⟨hτI,z,hz⟩⟩)
private noncomputable def a3{R:Type*}[CommRing R] (B:ℕ)(p:R[X]):R[X]:= ∑ n∈range (B+1),monomial n (p.coeff n)
private lemma a4{R:Type*}[CommRing R] (B:ℕ)(p:R[X])(n:ℕ) : (a3 B p).coeff n=if n ≤ B then p.coeff n else 0:=by
 simp only[a3,finsetSum_coeff,coeff_monomial]
 by_cases hn:n ≤ B
 · rw[if_pos hn,sum_eq_single n (fun k _ hkn=>if_neg hkn)
    (fun h=>(h (mem_range.mpr (by omega))).elim),if_pos rfl]
 · rw[if_neg hn,sum_eq_zero fun k hk=>if_neg (by have:=mem_range.mp hk;omega)]
private lemma a5{R S:Type*}[CommRing R] [CommRing S] (φ : R →+* S) (B:ℕ)(p:R[X]):(a3 B p).map φ = a3 B (p.map φ):=by
 ext n;simp only[coeff_map,a4];split_ifs <;> simp
private lemma a6{R:Type*}[CommRing R]{B:ℕ}{p:R[X]} (h:p.natDegree ≤ B):a3 B p=p:=by
 ext n
 rw[a4]
 split_ifs with hn
 · rfl
 · exact (_z (by omega)).symm
private def a7{R:Type*}[CommRing R] (k:ℕ)(p q:R[X]):Prop:= ∀ n < k,p.coeff n=q.coeff n
private lemma a8{R:Type*}[CommRing R]{B:ℕ}{p q:R[X]} (hm:a7 (B+1) p q):a3 B p=a3 B q:=by
 ext n;simp only[a4]
 split_ifs with hn
 · exact hm n (by omega)
 · rfl
private noncomputable def a9{R:Type*}[CommRing R]
  (P:R[X][X])(η v₀:R):ℕ → R[X]
 | 0=>C η
 | k+1=>
   let y:=a9 P η v₀ k
   let r:=(P.eval y).coeff (k+1)
   y+monomial (k+1) (-(v₀*r))
private lemma a_{R S:Type*}[CommRing R] [CommRing S] (φ : R →+* S)
  (P:R[X][X])(η v₀:R) :
  ∀ k:ℕ,(a9 P η v₀ k).map φ =a9 (P.map (_m φ)) (φ η) (φ v₀) k
 | 0=>by simp[a9]
 | k+1=>by
   change (a9 P η v₀ k+monomial (k+1) _).map φ =a9 _ (φ η) (φ v₀) k+monomial (k+1) _
   rw[Polynomial.map_add,map_monomial,map_neg,map_mul,← a_ φ P η v₀ k];congr 3
   rw[← coeff_map];congr 1
   simp only[eval,← Polynomial.coe_mapRingHom φ,Polynomial.hom_eval₂,eval₂_map,RingHom.comp_id,RingHom.id_comp]
private lemma a'{R:Type*}[CommRing R] (P:R[X][X])(η v₀:R) (h4:(P.map (_j 0)).eval η = 0) (h6:v₀*((derivative P).map (_j 0)).eval η = 1) :
  ∀ k:ℕ,(a9 P η v₀ k).coeff 0 = η ∧ a7 (k+1) (P.eval (a9 P η v₀ k)) 0
 | 0=>by
   refine⟨by simp[a9],fun n hn => ?_⟩
   have hm:n=0:=by omega
   subst hm;simp only[a9,coeff_zero];rw[Polynomial.coeff_zero_eq_eval_zero];change (_j (0:R)) (eval₂ (RingHom.id R[X]) (C η) P)=0
   rw[Polynomial.hom_eval₂,RingHom.comp_id,← eval_map]
   simpa using h4
 | k+1=>by
   obtain⟨hf,h7⟩:=a' P η v₀ h4 h6 k
   set y:=a9 P η v₀ k
   set m:=k+1
   have hg:1 ≤ m:=by omega
   set a := -(v₀*(P.eval y).coeff m)
   have hc0':(y+monomial m a).coeff 0 = η :=by
     rw[coeff_add,hf,coeff_monomial,if_neg (by omega),add_zero]
   have ha : ∀ j:ℕ,a7 (m+1) ((y+monomial m a)^j)
      (y^j+(j:R[X])*y^(j-1)*monomial m a):=by
     intro j
     induction j with
     | zero=>intro n _;simp
     | succ j ih=>
       intro n hn
       have h3:(y+monomial m a)^(j+1)=
          (y+monomial m a)^j*y+
          (y+monomial m a)^j*monomial m a:=by
        rw[pow_succ,mul_add]
       rw[h3,coeff_add]
       have h1:((y+monomial m a)^j*y).coeff n=
          ((y^j+(j:R[X])*y^(j-1)*monomial m a)*y).coeff n:=by
        simp only[coeff_mul]
        exact sum_congr rfl fun uv huv=>by
          have:uv.1 < m+1:=by simp at huv;omega
          rw[ih uv.1 this]
       have h2:((y+monomial m a)^j*monomial m a).coeff n=
          (y^j*monomial m a).coeff n:=by
        have hl : ∀ q:R[X],(q*monomial m a).coeff n=(if m ≤ n then q.coeff (n-m) else 0)*a:=fun q=>by
          rw[← C_mul_X_pow_eq_monomial,← mul_assoc,mul_right_comm,Polynomial.coeff_mul_C,Polynomial.coeff_mul_X_pow']
        rw[hl,hl]
        split_ifs with he
        · have hb:n-m=0:=by omega
          rw[hb,ih 0 (by omega)]
          rw[coeff_add,← C_mul_X_pow_eq_monomial,← mul_assoc,mul_right_comm,Polynomial.coeff_mul_C,Polynomial.coeff_mul_X_pow',if_neg (by omega),zero_mul,add_zero]
        · rfl
       rw[h1,h2,← coeff_add];congr 1
       cases j with
       | zero=>simp
       | succ j=>simp only[Nat.add_sub_cancel,pow_succ,Nat.cast_succ];ring
   have h0:a7 (m+1)
      (P.eval (y+monomial m a))
      (P.eval y+
       (derivative P).eval y*monomial m a):=by
     intro n hn
     have h8 : ∀ z:R[X],P.eval z=
       ∑ j∈range (P.natDegree+1),P.coeff j*z^j:=fun z=>by
      rw[Polynomial.eval_eq_sum_range]
     have h9:(derivative P).eval y=
       ∑ j∈range (P.natDegree+1),P.coeff j*((j:R[X])*y^(j-1)):=by
      cases hd:P.natDegree with
      | zero=>rw[eq_C_of_natDegree_eq_zero hd];simp
      | succ d=>
        rw[Finset.sum_range_succ'];simp only[Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel];rw[Polynomial.eval_eq_sum_range]
        have he:(derivative P).natDegree ≤ d:=by
          have:=Polynomial.natDegree_derivative_le P;omega
        symm
        rw[Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right he 1))]
        · refine sum_congr rfl fun j _ => ?_
          rw[coeff_derivative];simp[mul_assoc,mul_comm]
        · intro j _ hj
          have hh:(derivative P).natDegree < j:=by
           simp only[mem_range,not_lt] at hj;omega
          have hc:(derivative P).coeff j=0:=_z hh
          rw[hc,zero_mul]
     rw[h8,coeff_add,h8,h9,sum_mul,finsetSum_coeff,finsetSum_coeff,finsetSum_coeff,← sum_add_distrib];refine sum_congr rfl fun j _ => ?_
     have h5:P.coeff j*y^j+P.coeff j*(↑j*y^(j-1))*monomial m a=P.coeff j*(y^j + ↑j*y^(j-1)*monomial m a):=by ring
     rw[← coeff_add,h5,coeff_mul,coeff_mul]
     exact sum_congr rfl fun uv huv=>by
      have:uv.2 < m+1:=by simp at huv;omega
      rw[ha j uv.2 this]
   refine⟨hc0',fun n hn => ?_⟩
   change (P.eval (y+monomial m a)).coeff n=0
   have hl:((derivative P).eval y*monomial m a).coeff n=
      (if m ≤ n then ((derivative P).eval y).coeff (n-m) else 0)*a:=by
     rw[← C_mul_X_pow_eq_monomial,← mul_assoc,mul_right_comm,Polynomial.coeff_mul_C,Polynomial.coeff_mul_X_pow']
   rw[h0 n hn,coeff_add,hl]
   by_cases hb:n < m
   · rw[h7 n hb,coeff_zero,if_neg (by omega),zero_mul,add_zero]
   · have hi:n=m:=by omega
     subst hi;rw[if_pos le_rfl,Nat.sub_self]
     have hk:((derivative P).eval y).coeff 0=
       ((derivative P).map (_j 0)).eval η :=by
      rw[Polynomial.coeff_zero_eq_eval_zero]
      change (_j (0:R))
       (eval₂ (RingHom.id R[X]) y (derivative P))=_
      rw[Polynomial.hom_eval₂,RingHom.comp_id,← eval_map];congr 1
      change y.eval 0 = η
      rw[← Polynomial.coeff_zero_eq_eval_zero,hf]
     rw[hk];simp only[a]
     calc
      (P.eval y).coeff m+((derivative P).map (_j 0)).eval η * -(v₀*(P.eval y).coeff m)
      = (P.eval y).coeff m*(1-v₀*((derivative P).map (_j 0)).eval η):=by ring
     _=0:=by rw[h6,sub_self,mul_zero]
private lemma ba{L:Type*}[Field L]{P g h:L[X][X]} {B:ℕ}(hP:P=g*h)(h7:g≠0)(ha:h≠0) (hB : ∀ j,(P.coeff j).natDegree ≤ B) :
  (∀ j,(g.coeff j).natDegree ≤ B)∧(∀ j,(h.coeff j).natDegree ≤ B):=by
 let swap:L[X][X] →+* L[X][X]:=eval₂RingHom (_m C) (C X)
 have h1 : ∀(Q:L[X][X]) (n j:ℕ),((swap Q).coeff n).coeff j=(Q.coeff j).coeff n:=by
  intro Q n j
  simp only[swap,Polynomial.coe_eval₂RingHom];rw[eval₂_eq_sum_range,finsetSum_coeff,finsetSum_coeff]
  have h3 : ∀ k:ℕ,((((Q.coeff k).map C*C X^k).coeff n).coeff j)=
      if k=j then (Q.coeff k).coeff n else 0:=fun k=>by
    rw[← C_pow,Polynomial.coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow]
    by_cases h5:k=j
    · subst h5;rw[if_pos rfl,if_pos rfl,mul_one]
    · rw[if_neg (Ne.symm h5),if_neg h5,mul_zero]
  refine (sum_congr rfl fun k _=>h3 k).trans ?_
  by_cases hj:j∈range (Q.natDegree+1)
  · rw[sum_eq_single j (fun k _ h5=>by simp[h5]) (fun hc=>(hc hj).elim)]
    exact if_pos rfl
  · rw[sum_eq_zero fun k hk=>by
      exact if_neg fun hc:k=j=>hj (hc▸hk)]
    have h9:Q.natDegree < j:=by simp only[mem_range,not_lt] at hj;omega
    rw[_z h9,coeff_zero]
 have h2 : ∀ Q:L[X][X],Q≠0 → swap Q≠0:=fun Q hQ h0=>hQ <| by
  ext j n;simp only[← h1,h0,coeff_zero]
 have h8:(swap P).natDegree ≤ B:=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>by
    ext j;rw[h1,coeff_zero,_z (lt_of_le_of_lt (hB j) hn)]
 have h4:(swap P).natDegree=(swap g).natDegree+(swap h).natDegree:=by
  rw[hP,map_mul,natDegree_mul (h2 g h7) (h2 h ha)]
 have h6 : ∀ Q:L[X][X],(swap Q).natDegree ≤ B → ∀ j,(Q.coeff j).natDegree ≤ B:=
  fun Q hQ j=>natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>by
    rw[← h1,_z (lt_of_le_of_lt hQ hn),coeff_zero]
 exact⟨h6 g (by omega),h6 h (by omega)⟩
private lemma bb{L:Type*}[Field L]{k:ℕ}{p q:L[X]} (h3:q.coeff 0≠0)(h:a7 k (p*q) 0):a7 k p 0:=by
 intro n hn
 induction n using Nat.strong_induction_on with
 | h n ih=>
   have h0:=h n hn
   rw[coeff_zero,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ] at h0;simp only[Nat.sub_self] at h0
   have h1 : ∑ i∈range n,p.coeff i*q.coeff (n-i)=0:=
    sum_eq_zero fun i hi=>by
     have h2:i < n:=mem_range.mp hi
     rw[ih i h2 (by omega),coeff_zero,zero_mul]
   rw[h1,zero_add] at h0
   simpa using (mul_eq_zero.mp h0).resolve_right h3
private lemma bc{L:Type*}[Field L] (k:ℕ) : ∀{α : Type*} [DecidableEq α] (S:Finset α) (y : α → L[X])
    (_hdist : ∀ a∈S,∀ b∈S,a≠b→(y a).coeff 0≠(y b).coeff 0)
    (r:L[X][X]) (_hdeg : ∀ j≥S.card,r.coeff j=0)
    (_hroots : ∀ a∈S,a7 k (r.eval (y a)) 0),
    ∀ j,a7 k (r.coeff j) 0:=by
 intro α _ S
 refine Finset.induction_on S (fun _ _ r hdeg _ j => ?_) (fun a S ha ih y hdist r hdeg hroots => ?_)
 · rw[hdeg j (zero_le j)];exact fun _ _=>rfl
 ·
   set hg:L[X][X]:=X-C (y a)
   have h8:hg.Monic:=monic_X_sub_C _
   set q:=r /ₘ hg
   have h9:r %ₘ hg=C (r.eval (y a)):=by
    have h4:(r %ₘ hg).degree<1:=(degree_modByMonic_lt r h8).trans_eq (degree_X_sub_C _)
    have h0:(r %ₘ hg).natDegree=0:=by
      by_cases ho:r %ₘ hg=0
      · simp[ho]
      · rw[degree_eq_natDegree ho] at h4
        have:(r %ₘ hg).natDegree<1:=by exact_mod_cast h4
        omega
    have he:=congr_arg (eval (y a)) (modByMonic_add_div r hg)
    rw[eval_add,eval_mul,show hg.eval (y a)=0 by simp[hg],zero_mul,add_zero,eq_C_of_natDegree_eq_zero h0,eval_C] at he
    rw[eq_C_of_natDegree_eq_zero h0,he]
   have hd:r=C (r.eval (y a))+hg*q:=by
    have:=(modByMonic_add_div r hg).symm
    rwa[h9] at this
   have h5 : ∀ j≥S.card,q.coeff j=0:=by
    intro j hj
    have h1:=hdeg (j+1) (by rw[Finset.card_insert_of_notMem ha];omega)
    rw[hd,coeff_add,coeff_C,if_neg (Nat.succ_ne_zero j),zero_add] at h1
    by_cases hk:q.natDegree < j
    · exact _z hk
    · have hf:q.natDegree≥S.card:=by omega
      have hl:=hdeg (q.natDegree+1) (by rw[Finset.card_insert_of_notMem ha];omega)
      rw[hd,coeff_add,coeff_C,if_neg (Nat.succ_ne_zero _),zero_add] at hl
      rw[show hg*q=X*q-C (y a)*q by simp[hg,sub_mul],coeff_sub,Polynomial.coeff_X_mul,coeff_C_mul,_z (Nat.lt_succ_self q.natDegree),
        mul_zero,sub_zero] at hl
      have hm:q=0:=leadingCoeff_eq_zero.mp hl
      rw[hm,coeff_zero]
   have h3 : ∀ b∈S,a7 k (q.eval (y b)) 0:=by
    intro b hb
    have hp:b≠a:=fun h=>ha (h▸hb)
    have he:r.eval (y b)=r.eval (y a)+q.eval (y b)*(y b-y a):=by
      conv_lhs=>rw[hd]
      simp[hg,mul_comm]
    have h6:a7 k (q.eval (y b)*(y b-y a)) 0:=by
      intro n hn
      have h1:=hroots b (Finset.mem_insert_of_mem hb) n hn
      have h2:=hroots a (Finset.mem_insert_self a S) n hn
      rw[he,coeff_add,h2,coeff_zero,zero_add] at h1;exact h1
    refine bb ?_ h6
    rw[coeff_sub];exact sub_ne_zero.mpr (hdist b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self a S) hp)
   have hm:=ih y (fun b hb c hc=>hdist b (Finset.mem_insert_of_mem hb) c
    (Finset.mem_insert_of_mem hc)) q h5 h3
   have hh:=hroots a (Finset.mem_insert_self a S)
   intro j n hn
   rw[hd,coeff_add,coeff_C];simp only[hg,sub_mul,coeff_sub,coeff_C_mul,coeff_zero];rw[coeff_add,coeff_sub]
   have hi:(X*q).coeff j=if j=0 then 0 else q.coeff (j-1):=by
    cases j <;> simp
   have h7:((y a)*q.coeff j).coeff n=0:=by
    rw[coeff_mul]
    exact sum_eq_zero fun uv huv=>by
      have:uv.2 < k:=by simp at huv;omega
      rw[hm j uv.2 this,coeff_zero,mul_zero]
   rw[hi,h7,sub_zero]
   cases j with
   | zero=>simp[hh n hn]
   | succ j=>simpa using hm j n hn
private lemma bd{L:Type*}[Field L]{D B:ℕ} (P g:L[X][X])(h:L[X][X])(hP:P=g*h)(h4:g.Monic)(h5:h.Monic) (hB : ∀ j,(P.coeff j).natDegree ≤ B)
  (η : Fin D → L)(h7:Function.Injective η)
  (y:Fin D → L[X])(hg : ∀ i,(y i).coeff 0 = η i)
  (hk : ∀ i,a7 (B+1) (P.eval (y i)) 0)
  (S:Finset (Fin D))
  (hd:g.map (_j 0) = ∏ i∈S,(X-C (η i)))
  (hh:h.map (_j 0) = ∏ i∈Sᶜ,(X-C (η i))) :
  (∀ j,g.coeff j=a3 B ((∏ i∈S,(X-C (y i))).coeff j)):=by
 have h8:=(ba hP h4.ne_zero h5.ne_zero hB).1
 have hc:g.natDegree=S.card:=by
  have h1:=congr_arg natDegree hd
  rw[h4.natDegree_map,Polynomial.natDegree_prod_of_monic S _ (fun _ _=>monic_X_sub_C _)] at h1
  simpa using h1
 set GS:L[X][X] := ∏ i∈S,(X-C (y i))
 have h2:GS.Monic:=monic_prod_of_monic S _
  (fun _ _=>monic_X_sub_C _)
 have h3:GS.natDegree=S.card:=(Polynomial.natDegree_prod_of_monic S _ (fun _ _=>monic_X_sub_C _)).trans (by simp)
 set r:L[X][X]:=g-GS
 have h6 : ∀ j≥S.card,r.coeff j=0:=by
  intro j hj
  rw[coeff_sub]
  rcases eq_or_lt_of_le hj with rfl | hgt
  · rw[show g.coeff S.card=1 by rw[← hc];exact h4.leadingCoeff,show GS.coeff S.card=1 by rw[← h3];exact h2.leadingCoeff,sub_self]
  · rw[_z (by omega),_z (by omega),sub_self]
 have h0 : ∀ i∈S,a7 (B+1) (r.eval (y i)) 0:=by
  intro i hi
  have ha:GS.eval (y i)=0:=by
    simp only[GS,eval_prod];exact Finset.prod_eq_zero hi (by simp)
  rw[eval_sub,ha,sub_zero]
  have h9:a7 (B+1) (g.eval (y i)*h.eval (y i)) 0:=by
    rw[← eval_mul,← hP];exact hk i
  refine bb ?_ h9
  have hb:(h.eval (y i)).coeff 0=(h.map (_j 0)).eval (η i):=by
    rw[Polynomial.coeff_zero_eq_eval_zero];change (_j (0:L)) (eval₂ (RingHom.id L[X]) (y i) h)=_
    rw[Polynomial.hom_eval₂,RingHom.comp_id,← eval_map];congr 1;change (y i).eval 0 = η i;rw[← Polynomial.coeff_zero_eq_eval_zero,hg i]
  rw[hb,hh,eval_prod];refine prod_ne_zero_iff.mpr fun l hl => ?_
  simp only[eval_sub,eval_X,eval_C];exact sub_ne_zero.mpr fun hf=>(Finset.mem_compl.mp hl) (h7 hf▸hi)
 have he:=bc (B+1) S y
  (fun a _ b _ hab=>by rw[hg a,hg b];exact fun h=>hab (h7 h))
  r h6 h0
 intro j
 rw[← a6 (h8 j)]
 exact a8 fun n hn=>sub_eq_zero.mp (by
  rw[← coeff_sub];exact he j n hn)
private noncomputable def be{A:Type*}[CommRing A] (t:ℤ):A[X] ≃+* A[X] where
 toFun p:=p.comp (X+C (t:A))
 invFun p:=p.comp (X-C (t:A))
 left_inv p:=by
  have h1:(X+C (t:A)).comp (X-C (t:A))=X:=by
   rw[Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp,sub_add_cancel]
  dsimp only;rw[Polynomial.comp_assoc,h1,Polynomial.comp_X]
 right_inv p:=by
  have h1:(X-C (t:A)).comp (X+C (t:A))=X:=by
   rw[Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,add_sub_cancel_right]
  dsimp only;rw[Polynomial.comp_assoc,h1,Polynomial.comp_X]
 map_mul' _ _:=by simp[Polynomial.mul_comp]
 map_add' _ _:=by simp[Polynomial.add_comp]
private lemma bf{A:Type}[CommRing A] [IsDomain A] [Algebra ℚ A]
  {Ω : Type}[Field Ω] [Algebra ℚ Ω] [Algebra (_F A) Ω] [Algebra.IsIntegral (_F A) Ω]
  (β : Ω)(hβF : β ∉ Set.range (_g (_F A) Ω)) :
  ∃(L:A) (M:A[X]),L≠0∧M.Monic∧ Irreducible (M.map (_g A (_F A)))∧ ∀(ev:A →ₐ[ℚ] ℚ) (B:Subring Ω) (ψ : B →+* _O ℚ),
     (∀ x:aT ev,∃ hx:_g (_F A) Ω x.1∈B, ψ ⟨_,hx⟩=_g ℚ (_O ℚ) (aU ev x))→
     ev L≠0 → Irreducible (M.map ev.toRingHom)→
     ∀ hβ : β ∈ B,ψ ⟨β,hβ⟩∉Set.range (_g ℚ (_O ℚ)):=by
 set F:=_F A
 let aToΩ : A →+* Ω := (_g F Ω).comp (_g A F)
 have hh:IsIntegral F β := Algebra.IsIntegral.isIntegral β
 set M₀:=minpoly F β
 have h3:M₀.Monic:=minpoly.monic hh
 have h2:Irreducible M₀:=minpoly.irreducible hh
 set s:=M₀.natDegree
 have hp:2 ≤ s:=by
  have hl:1 ≤ s:=minpoly.natDegree_pos hh
  by_contra hn
  have hg:s=1:=by omega
  have h4:M₀=X+C (M₀.coeff 0):=by
   ext n;rcases n with _ | _ | n
   · simp
   · simp[show M₀.coeff 1=1 by rw[← hg];exact h3.leadingCoeff]
   · rw[_z (by omega)];simp[coeff_X]
  have ha:aeval β M₀=0:=minpoly.aeval F β
  rw[h4,map_add,aeval_X,aeval_C] at ha;exact hβF ⟨-M₀.coeff 0,by rw[map_neg];exact (eq_neg_of_add_eq_zero_left ha).symm⟩
 obtain⟨L,hL,M,hb,h9,ho,h0⟩:=aS M₀ h3
 have h7:Irreducible (M.map (_g A F)):=h0.mp h2
 have h1 : ∑ i∈range (s+1),aToΩ (M.coeff i)*(aToΩ L * β)^i=0:=by
  have he : ∑ i∈range (s+1),aToΩ (M.coeff i)*(aToΩ L * β)^i=
     aToΩ L^s*(∑ i∈range (s+1),_g F Ω (M₀.coeff i) * β ^ i):=by
   rw[mul_sum];refine sum_congr rfl fun i hi => ?_
   have hj:i ≤ s:=by have:=mem_range.mp hi;omega
   simp only[aToΩ,comp_apply,mul_pow];rw[ho i,← h9,map_mul,map_pow]
   have hf:(_g F Ω (_g A F L))^(s-i)*
      (_g F Ω (_g A F L))^i=
      (_g F Ω (_g A F L))^s:=by
     rw[← pow_add];congr 1;omega
   rw[h9]
   calc
     _=_g F Ω (M₀.coeff i) * β ^ i*
       (_g F Ω (_g A F L)^(s-i)*_g F Ω (_g A F L)^i):=by ring
     _=_:=by rw[hf];ring
  have ha : ∑ i∈range (s+1),_g F Ω (M₀.coeff i) * β ^ i=0:=by
   have:=minpoly.aeval F β
   rwa[aeval_def,eval₂_eq_sum_range] at this
  rw[he,ha,mul_zero]
 refine⟨L,M,hL,hb,h7,fun ev B ψ hψ hLev hMev hβ ⟨q,hq⟩ => ?_⟩
 let hc:A → aT ev:=fun a=>⟨_g A F a,a,1,by simp,by rw[map_one,mul_one]⟩
 let aB:A → B:=fun a=>⟨aToΩ a,(hψ (hc a)).choose⟩
 have hψ_aB : ∀ a:A,ψ (aB a)=_g ℚ (_O ℚ) (ev a):=fun a=>by
  change ψ ⟨_,(hψ (hc a)).choose⟩=_;rw[(hψ (hc a)).choose_spec,aV ev (hc a) a 1 (by simp) (by rw[map_one,mul_one]),map_one,div_one]
 have h6 : ∑ i∈range (s+1),aB (M.coeff i)*(aB L*⟨β,hβ⟩)^i=0:=by
  apply _s;push_cast [aB];exact h1
 have hψs:=congr_arg ψ h6
 have hψs':_g ℚ (_O ℚ)
   (∑ i∈range (s+1),ev (M.coeff i)*(ev L*q)^i)=0:=by
  rw[map_sum,← map_zero ψ,← hψs,map_sum];refine sum_congr rfl fun i _ => ?_
  simp only[map_mul,map_pow,hψ_aB,← hq]
 have hψs0:=(map_eq_zero_iff _ (_g ℚ (_O ℚ)).injective).mp hψs'
 have h8:(M.map ev.toRingHom).IsRoot (ev L*q):=by
  rw[IsRoot,Polynomial.eval_eq_sum_range,hb.natDegree_map,h9]
  simpa [coeff_map] using hψs0
 obtain⟨G,hG⟩:=dvd_iff_isRoot.mpr h8
 have h5 : ¬IsUnit (X-C (ev L*q)):=not_isUnit_of_natDegree_pos _ (by rw[natDegree_X_sub_C];omega)
 have hk:IsUnit G:=(hMev.isUnit_or_isUnit hG).resolve_left h5
 have hm:G.natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit hk
 have hd:=congr_arg natDegree hG
 rw[hb.natDegree_map,h9,natDegree_mul (X_sub_C_ne_zero _) hk.ne_zero,natDegree_X_sub_C,hm] at hd;omega
private lemma bg{A:Type}[CommRing A] [IsDomain A] [Algebra ℚ A] (P:A[X][X])(h9:P.Monic) (hb:Irreducible (P.map (_g A[X] (_F A[X]))))(t₀:ℤ) :
   let P₁:A[X][X]:=P.map (be t₀).toRingHom
   Irreducible (P₁.map (_m (_g A (_F A)))):=by
 intro P₁
 set F:=_F A
 have h7:P₁.Monic:=h9.map _
 have h6:P₁.natDegree=P.natDegree:=h9.natDegree_map _
 have h3:Irreducible (P₁.map (_g A[X] (_F A[X]))):=by
   set ho:=be (A:=A) t₀
   have hd:(nonZeroDivisors A[X]).map ho.toMonoidHom=nonZeroDivisors A[X]:=by
     ext q;simp only[Submonoid.mem_map,mem_nonZeroDivisors_iff_ne_zero]
     refine⟨fun ⟨p,hp,hpq⟩ hq=>hp (ho.injective (by rw[map_zero,← hq];exact hpq)),
      fun hq=>⟨ho.symm q,fun hp=>hq (by rw[← ho.apply_symm_apply q,hp,map_zero]),ho.apply_symm_apply q⟩⟩
   let hk:_F A[X] ≃+* _F A[X]:=IsLocalization.ringEquivOfRingEquiv _ _ ho hd
   let hf:(_F A[X])[X] ≃+* (_F A[X])[X]:=Polynomial.mapEquiv hk
   have hn:P₁.map (_g A[X] (_F A[X]))=
      hf (P.map (_g A[X] (_F A[X]))):=by
     change _=(P.map _).map hk.toRingHom
     simp only[P₁,Polynomial.map_map]
     ext j;simp only[coeff_map]
     exact (IsLocalization.ringEquivOfRingEquiv_eq hd (P.coeff j)).symm
   rw[hn];exact (MulEquiv.irreducible_iff hf.toMulEquiv).mpr hb
 let hc:F →+* _F A[X]:=
   IsLocalization.lift (M:=nonZeroDivisors A) (g:=(_g A[X] (_F A[X])).comp
     C) fun ⟨a,ha⟩=>IsUnit.mk0 _ (by
      simp only[comp_apply,ne_eq]
      intro h
      have hm:(C a:A[X])=0:=_q A[X] (_F A[X]) (by rwa[map_zero])
      exact mem_nonZeroDivisors_iff_ne_zero.mp ha (by simpa using hm))
 let h8:F[X] →+* _F A[X]:=eval₂RingHom hc (_g A[X] (_F A[X]) X)
 have h5:h8.comp (_m (_g A F))=
     _g A[X] (_F A[X]):=by
   ext a
   · simp[h8,hc,IsLocalization.lift_eq]
   · simp[h8]
 set P₁F:=P₁.map (_m (_g A F))
 have h4:P₁F.Monic:=h7.map _
 have hi:1 ≤ P.natDegree:=by rw[← h9.natDegree_map (_g A[X] (_F A[X]))];exact hb.natDegree_pos
 refine⟨not_isUnit_of_natDegree_pos P₁F (by rw[h7.natDegree_map,h6];omega),?_⟩
 intro g h ht
 have he:P₁.map (_g A[X] (_F A[X]))=
     g.map h8*h.map h8:=by
   rw[← Polynomial.map_mul,← ht];simp only[P₁F,Polynomial.map_map,h5]
 have hs:g.leadingCoeff*h.leadingCoeff=1:=by
   rw[← leadingCoeff_mul,← ht];exact h4.leadingCoeff
 have hr:IsUnit g.leadingCoeff:=IsUnit.of_mul_eq_one _ hs
 have hh:IsUnit h.leadingCoeff:=IsUnit.of_mul_eq_one _ ((mul_comm h.leadingCoeff g.leadingCoeff).trans hs)
 have hl:(g.map h8).natDegree=g.natDegree:=
   Polynomial.natDegree_map_of_leadingCoeff_ne_zero h8 (fun h0=>not_isUnit_zero (h0▸hr.map h8))
 have hg:(h.map h8).natDegree=h.natDegree:=
   Polynomial.natDegree_map_of_leadingCoeff_ne_zero h8 (fun h0=>not_isUnit_zero (h0▸hh.map h8))
 rcases h3.isUnit_or_isUnit he with h1 | h2
 · left
   have hj:g.natDegree=0:=by rw[← hl];exact Polynomial.natDegree_eq_zero_of_isUnit h1
   rw[eq_C_of_natDegree_eq_zero hj];exact isUnit_C.mpr (by simpa [leadingCoeff,hj] using hr)
 · right
   have hj:h.natDegree=0:=by rw[← hg];exact Polynomial.natDegree_eq_zero_of_isUnit h2
   rw[eq_C_of_natDegree_eq_zero hj];exact isUnit_C.mpr (by simpa [leadingCoeff,hj] using hh)
private lemma bh{A:Type}[CommRing A] [IsDomain A] [Algebra ℚ A] {Ω : Type}[Field Ω] [Algebra (_F A) Ω] [Algebra.IsIntegral (_F A) Ω]
  (α : Ω)(hα0 : α ≠ 0) :
  ∃ d:A,d≠0∧ ∀(ev:A →ₐ[ℚ] ℚ) (B:Subring Ω) (ψ : B →+* _O ℚ), (∀ x:aT ev,∃ hx:_g (_F A) Ω x.1∈B, ψ ⟨_,hx⟩=_g ℚ (_O ℚ) (aU ev x))→
     ev d≠0 → ∀ hα : α ∈ B,ψ ⟨α,hα⟩≠0:=by
 set F:=_F A
 let aToΩ : A →+* Ω := (_g F Ω).comp (_g A F)
 have h8:IsIntegral F α := Algebra.IsIntegral.isIntegral α
 set M:=minpoly F α
 have hg:M.coeff 0≠0:=fun he=>by
  obtain⟨Q,hQ⟩:=Polynomial.X_dvd_iff.mpr he
  rcases (minpoly.irreducible h8).isUnit_or_isUnit hQ with h1 | h2
  · exact Polynomial.not_isUnit_X h1
  · obtain⟨c,h9⟩:=natDegree_eq_zero.mp (Polynomial.natDegree_eq_zero_of_isUnit h2)
    have hh:c=1:=by
     have:=(minpoly.monic h8).leadingCoeff
     change M.leadingCoeff=1 at this
     rwa[hQ,← h9,leadingCoeff_mul,leadingCoeff_X,one_mul,leadingCoeff_C] at this
    have ha:aeval α M=0:=minpoly.aeval F α
    rw[hQ,← h9,hh,C_1,mul_one,aeval_X] at ha;exact hα0 ha
 obtain⟨d₁,hb,Q₁,hf⟩:=aN M
 have h6:Q₁.coeff 0≠0:=fun h0=>by
  have hc:=congr_arg (fun p=>p.coeff 0) hf
  simp only[coeff_map,coeff_C_mul,h0,map_zero] at hc;exact mul_ne_zero ((map_ne_zero_iff _ (_q A F)).mpr hb) hg hc.symm
 refine⟨d₁*Q₁.coeff 0,mul_ne_zero hb h6,fun ev B ψ hψ hd hα hψ0 => ?_⟩
 have h4:ev d₁≠0:=left_ne_zero_of_mul (by rwa[map_mul] at hd)
 have h3:ev (Q₁.coeff 0)≠0:=right_ne_zero_of_mul (by rwa[map_mul] at hd)
 have hQ₁_α : ∑ i∈range (Q₁.natDegree+1),aToΩ (Q₁.coeff i) * α ^ i=0:=by
  have ha:aeval α M=0:=minpoly.aeval F α
  have h1:eval₂ (_g F Ω) α (Q₁.map (_g A F))=0:=by
    rw[hf,eval₂_mul,eval₂_C,← aeval_def,ha,mul_zero]
  rw[eval₂_map,eval₂_eq_sum_range] at h1;exact h1
 let h7:A → aT ev:=fun a=>⟨_g A F a,a,1,by simp,by rw[map_one,mul_one]⟩
 let aB:A → B:=fun a=>⟨aToΩ a,(hψ (h7 a)).choose⟩
 have hψ_aB : ∀ a:A,ψ (aB a)=_g ℚ (_O ℚ) (ev a):=fun a=>by
  change ψ ⟨_,(hψ (h7 a)).choose⟩=_;rw[(hψ (h7 a)).choose_spec,aV ev (h7 a) a 1 (by simp) (by rw[map_one,mul_one]),map_one,div_one]
 have h5 : ∑ i∈range (Q₁.natDegree+1),aB (Q₁.coeff i)*⟨α,hα⟩^i=0:=by
  apply _s;push_cast [aB];exact hQ₁_α
 have hψs:=congr_arg ψ h5
 simp only[map_sum,map_mul,map_pow,map_zero,hψ_aB,hψ0] at hψs
 rw[Finset.sum_range_succ',sum_eq_zero (fun k _=>by simp),zero_add,pow_zero,mul_one] at hψs
 exact h3 ((map_eq_zero_iff _ (_g ℚ (_O ℚ)).injective).mp hψs)
private lemma bi{A:Type}[CommRing A] [IsDomain A] [Algebra ℚ A] (P:A[X][X])(_hPmon:P.Monic) (h0:Irreducible (P.map (_g A[X] (_F A[X])))) :
  ∃(t₀:ℤ) (w₀:A) (U₀ V₀:A[X]),w₀≠0∧
   let P₁:A[X][X]:=P.map (be t₀).toRingHom
   U₀*P₁.map (_j 0)+ V₀*(derivative P₁).map (_j 0)=C w₀:=by
 have _:CharZero (_F A[X]):=by
  refine⟨fun a b hab => ?_⟩
  have h1:(a:A[X])=(b:A[X]):=_q A[X] _ (by simpa using hab)
  have h2:(a:A)=(b:A):=by simpa using congr_arg (fun q=>q.coeff 0) h1
  have h3:(a:ℚ)=(b:ℚ):=(RingHom.injective (_g ℚ A:ℚ →+* A)) (by simpa using h2)
  exact Nat.cast_injective h3
 have h7:IsCoprime (P.map (_g A[X] (_F A[X])))
   (derivative (P.map (_g A[X] (_F A[X])))):=
  (Irreducible.separable h0)
 obtain⟨u,v,hb⟩:=h7
 obtain⟨du,hd,U,hU⟩:=aN u
 obtain⟨dv,hg,V,hV⟩:=aN v
 have hw:du*dv≠0:=mul_ne_zero hd hg
 have h9:C dv*U*P+C du*V*derivative P=
   C (du*dv):=by
  apply Polynomial.map_injective (_g A[X] (_F A[X]))
   (_q A[X] (_F A[X]))
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,hU,hV,← derivative_map]
  set ι := _g A[X] (_F A[X])
  have hr:C (ι dv)*(C (ι du)*u)*P.map ι +
    C (ι du)*(C (ι dv)*v)*derivative (P.map ι)=
    C (ι du)*C (ι dv)*(u*P.map ι + v*derivative (P.map ι)):=by ring
  rw[hr,hb,mul_one,← C_mul,← map_mul,mul_comm]
 have h4 : ∃ t₀:ℤ,(du*dv).eval (t₀:A)≠0:=by
  by_contra h6
  have h8:((range ((du*dv).natDegree+1)).image
    (fun m:ℕ=>((m:ℤ):A))).card=(du*dv).natDegree+1:=by
   rw[Finset.card_image_of_injective _ fun a b hab=>by
    have hq:(a:ℚ)=(b:ℚ):=(RingHom.injective (_g ℚ A:ℚ →+* A)) (by simpa using hab)
    exact Nat.cast_injective hq,card_range]
  have h5:(range ((du*dv).natDegree+1)).image (fun m:ℕ=>((m:ℤ):A))⊆
    (du*dv).roots.toFinset:=fun x hx=>by
   obtain⟨m,_,rfl⟩:=mem_image.mp hx
   rw[Multiset.mem_toFinset,mem_roots hw,IsRoot]
   by_contra hf;exact h6 ⟨m,hf⟩
  have h1:=card_le_card h5
  have h2:=(Multiset.toFinset_card_le (du*dv).roots).trans (card_roots' (du*dv))
  omega
 obtain⟨t₀,he⟩:=h4
 let P₁:A[X][X]:=P.map (be t₀).toRingHom
 have ha:(_j (0:A)).comp (be t₀).toRingHom=
   _j (t₀:A):=by
  apply Polynomial.ringHom_ext <;> simp[be]
 refine⟨t₀,(du*dv).eval (t₀:A),C (dv.eval (t₀:A))*U.map (_j (t₀:A)),C (du.eval (t₀:A))*V.map (_j (t₀:A)),he,?_⟩
 have h1:=congr_arg (Polynomial.map (_j (t₀:A))) h9
 simp only[Polynomial.map_add,Polynomial.map_mul,map_C] at h1
 have hc:P₁.map (_j 0)=P.map (_j (t₀:A)):=by
  dsimp only[P₁];rw[Polynomial.map_map,ha]
 have hp0':(derivative P₁).map (_j 0)=
   (derivative P).map (_j (t₀:A)):=by
  dsimp only[P₁];rw[derivative_map,Polynomial.map_map,ha]
 rw[← hc,← hp0'] at h1;exact h1
private lemma bj{A:Type}[CommRing A] [IsDomain A] [Algebra ℚ A] (P:A[X][X])(Hw:P.Monic) (Hf:Irreducible (P.map (_g A[X] (_F A[X])))) :
   ∃(Ms:List A[X]) (δ : A), δ ≠ 0∧ (∀ M∈Ms,M.Monic∧Irreducible (M.map (_g A (_F A))))∧ (∀ ev:A →ₐ[ℚ] ℚ,ev δ ≠ 0→
       (∀ M∈Ms,Irreducible (M.map ev.toRingHom))→
       Irreducible ((P.map (_m ev.toRingHom)).map (_g ℚ[X] (_F ℚ[X])))):=by
 set D:=P.natDegree
 by_cases HW:D<2
 · have g6:D=1:=by
     rcases (by omega:D=0∨D=1) with h0 | h1
     · exfalso
       rw[eq_one_of_monic_natDegree_zero Hw h0,Polynomial.map_one] at Hf;exact not_irreducible_one Hf
     · exact h1
   refine⟨[],1,one_ne_zero,by simp,fun ev _ _=>irreducible_of_degree_eq_one ?_⟩
   have hm:((P.map (_m ev.toRingHom)).map
       (_g ℚ[X] (_F ℚ[X]))).Monic:=(Hw.map _).map _
   rw[degree_eq_natDegree hm.ne_zero,(Hw.map _).natDegree_map,Hw.natDegree_map,show P.natDegree=1 from g6];rfl
 have hD:2 ≤ D:=by omega
 have:CharZero A:=charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℚ A)
 have:CharZero (_F A[X]):=charZero_of_injective_algebraMap (_q A[X] (_F A[X]))
 obtain⟨t₀,w₀,U₀,V₀,G2,Hl⟩:=bi P Hw Hf
 set P₁:A[X][X]:=P.map (be t₀).toRingHom
 have hV:P₁.Monic:=Hw.map _
 have hN:P₁.natDegree=D:=Hw.natDegree_map _
 set F:=_F A
 have h6:Irreducible (P₁.map (_m (_g A F))):=bg P Hw Hf t₀
 set Ω := _O F
 let aToΩ : A →+* Ω := (_g F Ω).comp (_g A F)
 let Bdeg:ℕ:=(range (D+1)).sup fun j=>(P₁.coeff j).natDegree
 have Hj : ∀ j,(P₁.coeff j).natDegree ≤ Bdeg:=fun j=>by
   by_cases hj:j < D+1
   · exact Finset.le_sup (f:=fun k=>(P₁.coeff k).natDegree) (mem_range.mpr hj)
   · rw[_z (by omega),natDegree_zero]
     exact zero_le _
 set P₁Ω : Polynomial (Polynomial Ω):=P₁.map (_m aToΩ)
 set P₁0Ω : Polynomial Ω := (P₁.map (_j 0)).map aToΩ
 have hP₁0Ω_eq:P₁Ω.map (_j 0)=P₁0Ω :=by
   simp only[P₁Ω,P₁0Ω,Polynomial.map_map];congr 1;apply _h;intro p;simp[eval_map,eval₂_at_zero,Polynomial.coeff_zero_eq_eval_zero]
 obtain⟨η,hη⟩:=a0 D P₁0Ω ((hV.map _).map _)
   (((hV.map _).natDegree_map _).trans ((hV.natDegree_map _).trans hN))
 have hw₀Ω : aToΩ w₀≠0:=by
   simp only[aToΩ,comp_apply]
   exact (map_ne_zero_iff _ (_g F Ω).injective).mpr
     ((map_ne_zero_iff _ (_q A F)).mpr G2)
 let v₀:Fin D → Ω := fun i=>(V₀.map aToΩ).eval (η i)*(aToΩ w₀)⁻¹
 have hη_root : ∀ i:Fin D,(P₁Ω.map (_j 0)).eval (η i)=0:=fun i=>by
   rw[hP₁0Ω_eq,hη,eval_prod];exact Finset.prod_eq_zero (mem_univ i) (by simp)
 have hP : ∀ i:Fin D,v₀ i*((derivative P₁Ω).map (_j 0)).eval (η i)=1:=by
   intro i
   have h1:=congr_arg (fun q:A[X]=>(q.map aToΩ).eval (η i)) Hl
   simp only[Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,eval_C] at h1
   have hr:((P₁.map (_j 0)).map aToΩ).eval (η i)=0:=by
     have h0:=hη_root i;rwa[hP₁0Ω_eq] at h0
   have hd:((derivative P₁Ω).map (_j 0))=
       ((derivative P₁).map (_j 0)).map aToΩ :=by
     simp only[P₁Ω,derivative_map,Polynomial.map_map];congr 1;apply _h;intro p;simp[eval_map,eval₂_at_zero,Polynomial.coeff_zero_eq_eval_zero]
   rw[hr,mul_zero,zero_add] at h1;simp only[v₀,hd];rw[mul_right_comm,h1,mul_inv_cancel₀ hw₀Ω]
 let yΩ : Fin D → Polynomial Ω := fun i=>a9 P₁Ω (η i) (v₀ i) Bdeg
 let h7:Polynomial (Polynomial Ω) → Polynomial (Polynomial Ω):=fun Q=> ∑ j∈range (Q.natDegree+1),monomial j (a3 Bdeg (Q.coeff j))
 let GS:Finset (Fin D) → Polynomial (Polynomial Ω):=fun S=>h7 (∏ i∈S,(X-C (yΩ i)))
 let HS:Finset (Fin D) → Polynomial (Polynomial Ω):=fun S=>h7 (∏ i∈Sᶜ,(X-C (yΩ i)))
 let hW:Finset (Finset (Fin D)):=univ.filter fun S:Finset (Fin D)=>1 ≤ S.card∧S.card < D
 have Hh : ∀ S∈hW,(∃ j n:ℕ,((GS S*HS S-P₁Ω).coeff j).coeff n≠0)∨
     (∃ j n:ℕ,((GS S).coeff j).coeff n∉Set.range (_g F Ω)):=by
   intro S hS
   obtain⟨g3,gZ⟩:=(mem_filter.mp hS).2
   by_cases HQ:GS S*HS S≠P₁Ω
   · left
     by_contra HB
     apply HQ;ext j n
     have h0:((GS S*HS S-P₁Ω).coeff j).coeff n=0:=by
       by_contra h;exact HB ⟨j,n,h⟩
     rwa[coeff_sub,coeff_sub,sub_eq_zero] at h0
   · right
     have g0:GS S*HS S=P₁Ω := not_ne_iff.mp HQ
     by_contra HB
     have HC : ∀ j n,∃ c:F,_g F Ω c=((GS S).coeff j).coeff n:=fun j n=>by
       by_contra h;exact HB ⟨j,n,fun ⟨c,hc⟩=>h ⟨c,hc⟩⟩
     choose cf hcf using HC
     let gp:ℕ → F[X]:=fun j=> ∑ n∈range (((GS S).coeff j).natDegree+1),monomial n (cf j n)
     have G0 : ∀ j,(gp j).map (_g F Ω)=(GS S).coeff j:=fun j=>by
       ext n
       simp only[gp,coeff_map,finsetSum_coeff,coeff_monomial]
       by_cases hn:n∈range (((GS S).coeff j).natDegree+1)
       · rw[sum_eq_single n (fun k _ hkn=>if_neg hkn) (fun h=>(h hn).elim),if_pos rfl,hcf j n]
       · rw[sum_eq_zero fun k hk=>if_neg (fun h:k=n=>hn (h▸hk)),map_zero]
         exact (_z
           (by simp only[mem_range,not_lt] at hn;omega)).symm
     let GF:F[X][X]:= ∑ j∈range ((GS S).natDegree+1),monomial j (gp j)
     have g7:GF.map (_m (_g F Ω))=GS S:=by
       ext j n
       rw[coeff_map,finsetSum_coeff];simp only[coeff_monomial,Polynomial.coe_mapRingHom]
       by_cases hj:j∈range ((GS S).natDegree+1)
       · rw[sum_eq_single j (fun k _ hkj=>if_neg hkj) (fun h=>(h hj).elim),if_pos rfl,G0 j]
       · rw[sum_eq_zero fun k hk=>if_neg (fun h:k=j=>hj (h▸hk)),Polynomial.map_zero,coeff_zero]
         have g1:(GS S).natDegree < j:=by simp only[mem_range,not_lt] at hj;omega
         rw[_z g1,coeff_zero]
     have h5:(GS S).Monic∧(GS S).natDegree=S.card:=by
       set Q := ∏ i∈S,(X-C (yΩ i))
       have gV:Q.Monic:=monic_prod_of_monic S _
         (fun _ _=>monic_X_sub_C _)
       have gU:Q.natDegree=S.card:=
         (Polynomial.natDegree_prod_of_monic S _
           (fun _ _=>monic_X_sub_C _)).trans (by simp)
       have hR:a3 Bdeg (1:Polynomial Ω)=1:=by
         ext n
         simp only[a3,finsetSum_coeff,coeff_monomial,coeff_one]
         by_cases hn:n=0
         · subst hn
           rw[sum_eq_single 0 (fun k _ hk=>if_neg hk) (by simp),if_pos rfl]
         · rw[if_neg hn]
           refine sum_eq_zero fun k _ => ?_
           split_ifs with h1 h2
           · exact (hn (h1▸h2)).elim
           · rfl
           · rfl
       have HI : ∀ j,(GS S).coeff j=if j ≤ S.card then a3 Bdeg (Q.coeff j) else 0:=by
         intro j
         simp only[GS,h7,finsetSum_coeff,coeff_monomial];rw[gU]
         by_cases hj:j ≤ S.card
         · rw[if_pos hj,sum_eq_single j (fun k _ hkj=>if_neg hkj)
             (fun h=>(h (mem_range.mpr (by omega))).elim),if_pos rfl]
         · rw[if_neg hj,sum_eq_zero fun k hk=>if_neg (by have:=mem_range.mp hk;omega)]
       have Ha:(GS S).coeff S.card=1:=by
         rw[HI S.card,if_pos le_rfl,show Q.coeff S.card=1 by rw[← gU];exact gV.leadingCoeff,hR]
       have Hc:(GS S).natDegree ≤ S.card:=
         natDegree_le_iff_coeff_eq_zero.mpr fun j hj=>by
           rw[HI j,if_neg (by omega)]
       have Hs:(GS S).natDegree=S.card:=le_antisymm Hc (Polynomial.le_natDegree_of_ne_zero (by rw[Ha];exact one_ne_zero))
       exact⟨by rw[Monic,leadingCoeff,Hs,Ha],Hs⟩
     have hJ:GF.Monic:=by
       have HL:Function.Injective (_m (_g F Ω)):=Polynomial.map_injective _ (_g F Ω).injective
       have HP:GF.natDegree=(GS S).natDegree:=(natDegree_map_eq_of_injective HL GF).symm.trans (by rw[g7])
       apply HL
       have h1:(GS S).coeff (GS S).natDegree=1:=h5.1.leadingCoeff
       rw[← HP,← g7,coeff_map] at h1;rw[leadingCoeff,h1,map_one]
     set P₁F:=P₁.map (_m (_g A F))
     have Hm:P₁F %ₘ GF=0:=by
       have HL:Function.Injective (_m (_g F Ω)):=Polynomial.map_injective _ (_g F Ω).injective
       apply Polynomial.map_injective _ HL
       rw[Polynomial.map_zero,Polynomial.map_modByMonic _ hJ,g7]
       have H3:P₁F.map (_m (_g F Ω))=P₁Ω :=by
         simp[P₁F,P₁Ω,Polynomial.map_map,aToΩ]
       rw[H3,← g0,(modByMonic_eq_zero_iff_dvd h5.1).mpr (dvd_mul_right _ _)]
     have Ht:GF∣P₁F:=by
       refine⟨P₁F /ₘ GF,?_⟩
       have:=(modByMonic_add_div P₁F GF).symm
       rwa[Hm,zero_add] at this
     obtain⟨HF,G3⟩:=Ht
     have hO:GF.natDegree=S.card:=by
       have HL:Function.Injective (_m (_g F Ω)):=Polynomial.map_injective _ (_g F Ω).injective
       rw[← natDegree_map_eq_of_injective HL GF,g7,h5.2]
     have hF:HF.Monic:=hJ.of_mul_monic_left (G3▸hV.map _)
     have hE:HF.natDegree=D-S.card:=by
       have hd:=congr_arg natDegree G3
       rw[(hV.natDegree_map _).trans hN,hJ.natDegree_mul hF,hO] at hd;omega
     exact (h6.isUnit_or_isUnit G3).elim
       (not_isUnit_of_natDegree_pos GF (by omega)) (not_isUnit_of_natDegree_pos HF (by omega))
 have hX:=fun(α : Ω) (hα0 : α ≠ 0)=>bh (A:=A) α hα0
 have H9:=fun(β : Ω) (hβF : β ∉ Set.range (_g F Ω))=>bf β hβF
 have hperS' : ∀ S∈hW,∃(d:A) (Ms:List A[X]),d≠0∧(∀ M∈Ms,M.Monic∧Irreducible (M.map (_g A F)))∧
     ∀(ev:A →ₐ[ℚ] ℚ) (B:Subring Ω) (ψ : B →+* _O ℚ),(∀ x:aT ev,∃ hx:_g F Ω x.1∈B,ψ ⟨_,hx⟩=_g ℚ (_O ℚ) (aU ev x))→
       ev d≠0→(∀ M∈Ms,Irreducible (M.map ev.toRingHom))→
       ¬((∀ j n,∀ h:((GS S*HS S-P₁Ω).coeff j).coeff n∈B,ψ ⟨_,h⟩=0)∧(∃ j n,((GS S*HS S-P₁Ω).coeff j).coeff n∉B → False)∧
         (∀ j n,∃ h:((GS S).coeff j).coeff n∈B,ψ ⟨_,h⟩∈Set.range (_g ℚ (_O ℚ)))∧
         (∀ j n,((GS S*HS S-P₁Ω).coeff j).coeff n∈B)):=by
   intro S hS
   rcases Hh S hS with ⟨j,n,HQ⟩ | ⟨j,n,hnotF⟩
   · obtain⟨d,hd,H8⟩:=hX _ HQ
     refine⟨d,[],hd,by simp,fun ev B ψ hψ hdev _ ⟨h0,_,_,HC⟩ => ?_⟩
     exact H8 ev B ψ hψ hdev (HC j n) (h0 j n (HC j n))
   · obtain⟨L,M,hL,gX,HT,H6⟩:=H9 _ hnotF
     refine⟨L,[M],hL,fun M' hM'=>(List.mem_singleton.mp hM')▸⟨gX,HT⟩,fun ev B ψ hψ hLev hMev ⟨_,_,hrat,_⟩ => ?_⟩
     obtain⟨hβ,hq⟩:=hrat j n
     exact H6 ev B ψ hψ hLev (hMev M (by simp)) hβ hq
 let dS:{S // S∈hW} → A:=fun S=>(hperS' S.1 S.2).choose
 let mS:{S // S∈hW} → List A[X]:=fun S=>(hperS' S.1 S.2).choose_spec.choose
 let δ : A:=w₀ * ∏ S:{S // S∈hW},dS S
 let Ms:List A[X]:=hW.attach.toList.flatMap mS
 have hδ : δ ≠ 0:=mul_ne_zero G2 (prod_ne_zero_iff.mpr fun S _=>(hperS' S.1 S.2).choose_spec.choose_spec.1)
 have G6 : ∀ M∈Ms,M.Monic∧Irreducible (M.map (_g A F)):=by
   intro M hM
   obtain⟨S,_,g5⟩:=List.mem_flatMap.mp hM
   exact (hperS' S.1 S.2).choose_spec.choose_spec.2.1 M g5
 refine⟨Ms,δ,hδ,G6,fun ev hδev hMsev => ?_⟩
 have hZ:ev w₀≠0:=by
   rw[map_mul] at hδev;exact left_ne_zero_of_mul hδev
 have hY : ∀ S:{S // S∈hW},ev (dS S)≠0:=fun S=>by
   rw[map_mul,map_prod] at hδev;exact fun h0=>right_ne_zero_of_mul hδev (Finset.prod_eq_zero (mem_univ S) h0)
 set P₁Q:ℚ[X][X]:=P₁.map (_m ev.toRingHom)
 have hg:P₁Q.Monic:=hV.map _
 have hb:P₁Q.natDegree=D:=(hV.natDegree_map _).trans hN
 suffices hP₁Q_irr:Irreducible (P₁Q.map (_g ℚ[X] (_F ℚ[X]))) by
   set HN:=be (A:=ℚ) t₀
   have Hy:(nonZeroDivisors ℚ[X]).map HN.toMonoidHom=nonZeroDivisors ℚ[X]:=by
     ext q;simp only[Submonoid.mem_map,mem_nonZeroDivisors_iff_ne_zero]
     refine⟨fun ⟨p,hp,hpq⟩ hq=>hp (HN.injective (by rw[map_zero,← hq];exact hpq)),
       fun hq=>⟨HN.symm q,fun hp=>hq (by rw[← HN.apply_symm_apply q,hp,map_zero]),HN.apply_symm_apply q⟩⟩
   let HY:_F ℚ[X] ≃+* _F ℚ[X]:=IsLocalization.ringEquivOfRingEquiv _ _ HN Hy
   let HG:(_F ℚ[X])[X] ≃+* (_F ℚ[X])[X]:=Polynomial.mapEquiv HY
   have g0:P₁Q.map (_g ℚ[X] (_F ℚ[X]))=
       HG ((P.map (_m ev.toRingHom)).map
         (_g ℚ[X] (_F ℚ[X]))):=by
     change _=((P.map _).map _).map HY.toRingHom
     simp only[P₁Q,P₁,Polynomial.map_map]
     ext j;simp only[coeff_map,comp_apply,Polynomial.coe_mapRingHom]
     have Hb:(_g ℚ[X] (_F ℚ[X])) (HN ((P.coeff j).map ev.toRingHom))=
         HY ((_g ℚ[X] (_F ℚ[X])) ((P.coeff j).map ev.toRingHom)):=
       (IsLocalization.ringEquivOfRingEquiv_eq Hy ((P.coeff j).map ev.toRingHom)).symm
     refine (congr_arg (_g ℚ[X] (_F ℚ[X])) ?_).trans Hb
     change (be t₀ (P.coeff j)).map ev.toRingHom=be t₀ ((P.coeff j).map ev.toRingHom)
     simp only[be,RingEquiv.coe_mk,Equiv.coe_fn_mk,map_comp,Polynomial.map_add,map_X];rw[map_C,map_intCast]
   rw[g0] at hP₁Q_irr;exact (MulEquiv.irreducible_iff HG.toMulEquiv).mp hP₁Q_irr
 refine⟨not_isUnit_of_natDegree_pos _ (by rw[hg.natDegree_map,hb];omega),?_⟩
 intro gK hK Hx
 by_contra He
 have H5 : ¬IsUnit gK:=fun h=>He (Or.inl h)
 have Hd : ¬IsUnit hK:=fun h=>He (Or.inr h)
 have HK:gK≠0:=fun h=>by simp[h] at Hx;exact (hg.map _).ne_zero Hx
 have HA:hK≠0:=fun h=>by simp[h] at Hx;exact (hg.map _).ne_zero Hx
 set HM:=C gK.leadingCoeff⁻¹ * gK
 set g4:=C gK.leadingCoeff*hK
 have hA:HM.Monic:=by
   rw[Monic,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr HK)]
 have hU:P₁Q.map (_g ℚ[X] (_F ℚ[X]))=HM*g4:=by
   simp only[HM,g4]
   calc
     _=C (gK.leadingCoeff⁻¹ * gK.leadingCoeff)*(gK*hK):=by
         rw[inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr HK),C_1,one_mul,Hx]
     _=_:=by simp only[C_mul];ring
 have hh:g4.Monic:=hA.of_mul_monic_left (hU▸hg.map _)
 have hH:1 ≤ HM.natDegree:=by
   have:HM.natDegree=gK.natDegree:=by
     rw[natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr HK))]
   rw[this]
   by_contra h0
   have HX:gK.natDegree=0:=by omega
   rw[eq_C_of_natDegree_eq_zero HX] at H5 HK;exact H5 (isUnit_C.mpr (Ne.isUnit (by simpa using HK)))
 have hI:HM.natDegree < D:=by
   have gW:1 ≤ g4.natDegree:=by
     have:g4.natDegree=hK.natDegree:=by
       rw[natDegree_C_mul (leadingCoeff_ne_zero.mpr HK)]
     rw[this]
     by_contra h0
     have HX:hK.natDegree=0:=by omega
     rw[eq_C_of_natDegree_eq_zero HX] at Hd HA;exact Hd (isUnit_C.mpr (Ne.isUnit (by simpa using HA)))
   have hd:=congr_arg natDegree hU
   rw[hg.natDegree_map,hb,hA.natDegree_mul hh] at hd;omega
 obtain⟨gQ',hgQ'_mon,hgQ'_eq⟩ : ∃ gQ':ℚ[X][X],gQ'.Monic∧
     gQ'.map (_g ℚ[X] (_F ℚ[X]))=HM:=by
   let Ω1:=_O (_F ℚ[X])
   obtain⟨r,hr⟩:=a0 HM.natDegree (HM.map (_g _ Ω1))
     (hA.map _) (hA.natDegree_map _)
   have H7 : ∀ i,IsIntegral ℚ[X] (r i):=fun i=>by
     refine⟨P₁Q,hg,?_⟩
     rw[IsScalarTower.algebraMap_eq ℚ[X] (_F ℚ[X]) Ω1,← eval₂_map,hU,eval₂_mul,eval₂_eq_eval_map,hr,eval_prod,
       Finset.prod_eq_zero (mem_univ i) (by simp),zero_mul]
   have H0 : ∀ j,∃ p:ℚ[X],_g ℚ[X] (_F ℚ[X]) p=HM.coeff j:=by
     intro j
     have hintΩ : IsIntegral ℚ[X] (_g (_F ℚ[X]) Ω1 (HM.coeff j)):=by
       rw[← coeff_map,hr]
       have hp : ∀(T:Finset (Fin HM.natDegree)) (k:ℕ),IsIntegral ℚ[X] ((∏ i∈T,(X-C (r i))).coeff k):=by
         intro T;refine Finset.induction_on T (fun k => ?_) (fun a T ha ih k => ?_)
         · simp only[Finset.prod_empty,coeff_one]
           split_ifs <;> [exact isIntegral_one;exact isIntegral_zero]
         · rw[prod_insert ha,sub_mul,Polynomial.X_mul,coeff_sub,coeff_C_mul]
           refine IsIntegral.sub ?_ ((H7 a).mul (ih k))
           cases k with
           | zero=>simp[isIntegral_zero]
           | succ k=>simpa using ih k
       exact hp univ j
     have Hq:IsIntegral ℚ[X] (HM.coeff j):=by
       obtain⟨M,gX,g2⟩:=hintΩ
       refine⟨M,gX,(_g (_F ℚ[X]) Ω1).injective ?_⟩
       rw[map_zero,Polynomial.hom_eval₂]
       have:(_g (_F ℚ[X]) Ω1).comp (_g ℚ[X] (_F ℚ[X]))=_g ℚ[X] Ω1:=(IsScalarTower.algebraMap_eq _ _ _).symm
       rwa[this]
     exact IsIntegrallyClosed.isIntegral_iff.mp Hq
   choose pf hpf using H0
   let gQ':ℚ[X][X]:=X^HM.natDegree+ ∑ j∈range HM.natDegree,monomial j (pf j)
   have g8:gQ'.Monic:=Polynomial.monic_X_pow_add
     ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>by
       rw[finsetSum_coeff]
       exact sum_eq_zero fun j hj=>by
         rw[coeff_monomial,if_neg (by have:=mem_range.mp hj;have:HM.natDegree ≤ m:=hm;omega)])
   refine⟨gQ',g8,?_⟩
   ext j
   simp only[gQ',coeff_map,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_monomial]
   rcases lt_trichotomy j HM.natDegree with hlt | rfl | g1
   · rw[if_neg hlt.ne,zero_add,sum_eq_single j (fun k _ hkj=>if_neg hkj) (fun h=>(h (mem_range.mpr hlt)).elim),if_pos rfl,hpf j]
   · rw[if_pos rfl,sum_eq_zero fun k hk=>if_neg (mem_range.mp hk).ne,add_zero,map_one];exact hA.leadingCoeff.symm
   · rw[if_neg g1.ne',zero_add,sum_eq_zero fun k hk=>
       if_neg (by have:=mem_range.mp hk;omega),map_zero,
       _z g1]
 let hQ':ℚ[X][X]:=P₁Q /ₘ gQ'
 have hs:P₁Q=gQ'*hQ':=by
   have HJ:P₁Q %ₘ gQ'=0:=by
     apply Polynomial.map_injective _ (_q ℚ[X] (_F ℚ[X]))
     rw[Polynomial.map_zero,Polynomial.map_modByMonic _ hgQ'_mon,hgQ'_eq,hU,(modByMonic_eq_zero_iff_dvd hA).mpr (dvd_mul_right _ _)]
   have:=(modByMonic_add_div P₁Q gQ').symm
   rwa[HJ,zero_add] at this
 have hy:hQ'.Monic:=hgQ'_mon.of_mul_monic_left (hs▸hg)
 have hv:gQ'.natDegree=HM.natDegree:=by
   rw[← hgQ'_eq,hgQ'_mon.natDegree_map]
 let Hz:A →+* aT ev:=
   { toFun:=fun a=>⟨_g A F a,a,1,by simp,by rw[map_one,mul_one]⟩
     map_one':=_s (map_one _)
     map_zero':=_s (map_zero _)
     map_mul':=fun a b=>_s (map_mul _ a b)
     map_add':=fun a b=>_s (map_add _ a b) }
 obtain⟨B,ψ,hψ_loc,hψ_F⟩:=aY (A:=A) ev (univ.image η) fun α hα => by
   obtain⟨i,_,rfl⟩:=mem_image.mp hα
   refine⟨(P₁.map (_j 0)).map Hz,(hV.map _).map _,?_⟩
   rw[eval₂_map]
   have Hr:((_g F Ω).comp (aT ev).subtype).comp Hz=aToΩ := rfl
   rw[Hr,eval₂_eq_eval_map];have h0:=hη_root i;rwa[hP₁0Ω_eq] at h0
 let aB:A →+* B:=
   { toFun:=fun a=>⟨aToΩ a,(hψ_loc (Hz a)).choose⟩
     map_one':=_s (map_one _)
     map_zero':=_s (map_zero _)
     map_mul':=fun a b=>_s (map_mul _ a b)
     map_add':=fun a b=>_s (map_add _ a b) }
 have hψ_aB : ∀ a:A,ψ (aB a)=_g ℚ (_O ℚ) (ev a):=fun a=>by
   change ψ ⟨_,(hψ_loc (Hz a)).choose⟩=_
   rw[(hψ_loc (Hz a)).choose_spec,
     aV ev (Hz a) a 1 (by rw[map_one];exact one_ne_zero) (by change _g A F a*_g A F 1=_g A F a;rw[map_one,mul_one]),
     map_one,div_one]
 let hl:aT ev:=
   ⟨(_g A F w₀)⁻¹,1,w₀,hZ,(inv_mul_cancel₀ ((map_ne_zero_iff _ (_q A F)).mpr G2)).trans (map_one _).symm⟩
 let H2:B:=⟨(aToΩ w₀)⁻¹,by
   rw[show (aToΩ w₀)⁻¹ = _g F Ω hl.1 by simp[aToΩ,hl] ];exact (hψ_loc hl).choose⟩
 let ηB:Fin D → B:=fun i=>⟨η i,hψ_F (η i) (Finset.mem_image_of_mem η (mem_univ i))⟩
 let HV:Fin D → B:=fun i=>((V₀.map aB).eval (ηB i))*H2
 have hz : ∀ i,(HV i).1=v₀ i:=fun i=>by
   simp only[HV,v₀,Subring.coe_mul,H2];congr 1
   rw[eval_map,eval_map];exact Polynomial.hom_eval₂ V₀ aB B.subtype (ηB i)
 let P₁B:Polynomial (Polynomial B):=P₁.map (_m aB)
 have ho:P₁B.map (_m B.subtype)=P₁Ω :=by
   simp only[P₁B,P₁Ω,Polynomial.map_map];congr 1;apply Polynomial.ringHom_ext
   · intro a;simp;rfl
   · simp
 let yB:Fin D → Polynomial B:=fun i=>a9 P₁B (ηB i) (HV i) Bdeg
 have hG : ∀ i,(yB i).map B.subtype=yΩ i:=fun i=>by
   simp only[yB,yΩ];rw[a_ B.subtype P₁B (ηB i) (HV i) Bdeg,ho];congr 1;exact hz i
 set L:=_O ℚ
 let ιQ:ℚ →+* L:=_g ℚ L
 let P₁L:L[X][X]:=P₁Q.map (_m ιQ)
 have hP₁B_ψ : P₁B.map (_m ψ)=P₁L:=by
   simp only[P₁B,P₁L,P₁Q,Polynomial.map_map];congr 1;ext a
   · simp[hψ_aB]
   · simp
 let ηL:Fin D → L:=fun i => ψ (ηB i)
 let yL:Fin D → L[X]:=fun i=>(yB i).map ψ
 have Hp:P₁L.map (_j 0)=
     ∏ i:Fin D,(X-C (ηL i)):=by
   have gY:(P₁.map (_j 0)).map aB=
       ∏ i:Fin D,(X-C (ηB i)):=by
     apply Polynomial.map_injective B.subtype Subtype.val_injective
     rw[Polynomial.map_map,Polynomial.map_prod]
     have HR:B.subtype.comp aB=aToΩ := rfl
     change P₁0Ω = _;rw[hη]
     refine prod_congr rfl fun i _=>by simp[ηB]
   have h1:=congr_arg (Polynomial.map ψ) gY
   rw[Polynomial.map_map,Polynomial.map_prod] at h1
   have g9:P₁L.map (_j 0)=
       (P₁.map (_j 0)).map (ψ.comp aB):=by
     simp only[P₁L,P₁Q,Polynomial.map_map];congr 1;apply _h;intro p;simp[eval_map,eval₂_at_zero,Polynomial.coeff_zero_eq_eval_zero,hψ_aB,ιQ]
   rw[g9,h1];simp[ηL]
 have h9 : ∀{R₁ R₂:Type} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
     (Q:R₁[X][X]) (r:R₁),
     ((Q.map (_m φ)).map (_j 0)).eval (φ r)= φ ((Q.map (_j 0)).eval r):=fun φ Q r=>by
   rw[Polynomial.map_map,eval_map,eval_map,Polynomial.hom_eval₂];congr 1;apply _h;intro p
   simp[eval_map,eval₂_at_zero,Polynomial.coeff_zero_eq_eval_zero]
 have H4 : ∀ i:Fin D,((P₁B.map (_j 0)).eval (ηB i))=0:=
   fun i=>_s (by
     have h1:=hη_root i
     rw[← ho] at h1;exact (h9 B.subtype P₁B (ηB i)).symm.trans h1)
 have Hv : ∀ i:Fin D,HV i*((derivative P₁B).map (_j 0)).eval (ηB i)=1:=
   fun i=>_s (by
     have h1:=hP i
     rw[← ho,← hz i,derivative_map] at h1
     have hc:=h9 B.subtype (derivative P₁B) (ηB i)
     exact (congr_arg ((HV i).1 * ·) hc.symm).trans h1)
 have he : ∀ i:Fin D,(yL i).coeff 0 = ηL i∧
     a7 (Bdeg+1) (P₁L.eval (yL i)) 0:=fun i=>by
   have G5:=a' P₁B (ηB i) (HV i) (H4 i) (Hv i) Bdeg
   refine⟨by rw[coeff_map,G5.1],fun n hn => ?_⟩
   have h2:=congr_arg ψ (G5.2 n hn)
   simp only[coeff_zero,map_zero,← coeff_map] at h2;rw[coeff_zero,← h2,← hP₁B_ψ];congr 1
   simp only[yL,eval,← Polynomial.coe_mapRingHom ψ,Polynomial.hom_eval₂,eval₂_map,RingHom.comp_id,RingHom.id_comp];rfl
 have hηL_inj:Function.Injective ηL:=by
   intro i j HO
   by_contra HQ
   have Hg:(X-C (ηL i))^2∣P₁L.map (_j 0):=by
     rw[Hp,sq];refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset ({i,j}:Finset (Fin D)) univ (fun r=>X-C (ηL r)) (Finset.subset_univ _))
     rw[Finset.prod_pair HQ,HO]
   obtain⟨Q,hQ⟩:=Hg
   have Ho:((derivative P₁L).map (_j 0)).eval (ηL i)=0:=by
     have G4:(derivative P₁L).map (_j 0)=
         derivative (P₁L.map (_j 0)):=
       (derivative_map P₁L (_j (0:L))).symm
     have gS:P₁L.map (_j 0)=
         (X-C (ηL i))*((X-C (ηL i))*Q):=by
       rw[hQ,sq,mul_assoc]
     rw[G4,gS,derivative_mul,derivative_mul];simp
   have Hu:=congr_arg ψ (Hv i)
   rw[map_mul,map_one] at Hu
   have hc:=(h9 ψ (derivative P₁B) (ηB i)).symm
   have G1:(derivative P₁B).map (_m ψ)=derivative P₁L:=by rw[← derivative_map,hP₁B_ψ]
   rw[G1,Ho] at hc;rw[hc,mul_zero] at Hu;exact zero_ne_one Hu
 set gL:L[X][X]:=gQ'.map (_m ιQ)
 set hL:L[X][X]:=hQ'.map (_m ιQ)
 have ht:P₁L=gL*hL:=by simp only[P₁L,gL,hL,hs,Polynomial.map_mul]
 have hC:gL.Monic:=hgQ'_mon.map _
 have hB:hL.Monic:=hy.map _
 have hT:gL.map (_j 0)∣
     ∏ i:Fin D,(X-C (ηL i)):=by
   rw[← Hp,ht,Polynomial.map_mul];exact dvd_mul_right _ _
 obtain⟨S,HZ,HE⟩:=a1 D ηL _ (hC.map _) hT
 rw[hC.natDegree_map,hgQ'_mon.natDegree_map,hv] at HZ
 have Hk:S∈hW:=mem_filter.mpr ⟨mem_univ S,by omega,by omega⟩
 have HD:hL.map (_j 0)=
     ∏ i∈Sᶜ,(X-C (ηL i)):=by
   have HH:gL.map (_j 0)*hL.map (_j 0)=
       gL.map (_j 0) * ∏ i∈Sᶜ,(X-C (ηL i)):=by
     rw[← Polynomial.map_mul,← ht,Hp,HE,Finset.prod_mul_prod_compl]
   exact mul_left_cancel₀ (hC.map _).ne_zero HH
 have H1 : ∀ j,(P₁L.coeff j).natDegree ≤ Bdeg:=fun j=>by
   simp only[P₁L,P₁Q,coeff_map,Polynomial.coe_mapRingHom];exact natDegree_map_le.trans (natDegree_map_le.trans (Hj j))
 have hi:=bd P₁L gL hL ht hC hB H1 ηL hηL_inj yL
   (fun i=>(he i).1) (fun i=>(he i).2) S HE HD
 have hw:=bd P₁L hL gL (by rw[ht,mul_comm]) hB hC H1
   ηL hηL_inj yL (fun i=>(he i).1) (fun i=>(he i).2) Sᶜ HD
   (by rwa[compl_compl])
 let h4:Polynomial (Polynomial B) → Polynomial (Polynomial B):=fun Q=> ∑ j∈range (Q.natDegree+1),monomial j (a3 Bdeg (Q.coeff j))
 let GSB:Polynomial (Polynomial B):=h4 (∏ i∈S,(X-C (yB i)))
 let HSB:Polynomial (Polynomial B):=h4 (∏ i∈Sᶜ,(X-C (yB i)))
 have h3 : ∀(T:Finset (Fin D)) (j:ℕ),(h4 (∏ i∈T,(X-C (yB i)))).coeff j=
       a3 Bdeg ((∏ i∈T,(X-C (yB i))).coeff j):=by
   intro T j
   set Q := ∏ i∈T,(X-C (yB i))
   simp only[h4,finsetSum_coeff,coeff_monomial]
   by_cases hj:j∈range (Q.natDegree+1)
   · rw[sum_eq_single j (fun k _ hkj=>if_neg hkj) (fun h=>(h hj).elim),if_pos rfl]
   · rw[sum_eq_zero fun k hk=>if_neg (fun h:k=j=>hj (h▸hk))]
     rw[_z
       (by simp only[mem_range,not_lt] at hj;omega)]
     simp[a3]
 have htruncΩ_coeff : ∀(T:Finset (Fin D)) (j:ℕ),(h7 (∏ i∈T,(X-C (yΩ i)))).coeff j=
       a3 Bdeg ((∏ i∈T,(X-C (yΩ i))).coeff j):=by
   intro T j
   set Q := ∏ i∈T,(X-C (yΩ i))
   simp only[h7,finsetSum_coeff,coeff_monomial]
   by_cases hj:j∈range (Q.natDegree+1)
   · rw[sum_eq_single j (fun k _ hkj=>if_neg hkj) (fun h=>(h hj).elim),if_pos rfl]
   · rw[sum_eq_zero fun k hk=>if_neg (fun h:k=j=>hj (h▸hk))]
     rw[_z
       (by simp only[mem_range,not_lt] at hj;omega)]
     simp[a3]
 have hf:GSB.map (_m B.subtype)=GS S:=by
   ext j n
   simp only[GSB,GS,coeff_map,Polynomial.coe_mapRingHom,h3,htruncΩ_coeff,a5];congr 1
   have HU:(∏ i∈S,(X-C (yB i))).map (_m B.subtype)=
       ∏ i∈S,(X-C (yΩ i)):=by
     rw[Polynomial.map_prod];exact prod_congr rfl fun i _=>by simp[hG]
   rw[← HU,coeff_map,Polynomial.coe_mapRingHom]
 have hu:HSB.map (_m B.subtype)=HS S:=by
   ext j n
   simp only[HSB,HS,coeff_map,Polynomial.coe_mapRingHom,h3,htruncΩ_coeff,a5];congr 1
   have HU:(∏ i∈Sᶜ,(X-C (yB i))).map (_m B.subtype)=
       ∏ i∈Sᶜ,(X-C (yΩ i)):=by
     rw[Polynomial.map_prod];exact prod_congr rfl fun i _=>by simp[hG]
   rw[← HU,coeff_map,Polynomial.coe_mapRingHom]
 have hGSB_ψ : GSB.map (_m ψ)=gL:=by
   ext j n
   rw[hi j,coeff_map,Polynomial.coe_mapRingHom];simp only[GSB,h3,a5];congr 1
   have HU:(∏ i∈S,(X-C (yB i))).map (_m ψ)=
       ∏ i∈S,(X-C (yL i)):=by
     rw[Polynomial.map_prod];exact prod_congr rfl fun i _=>by simp[yL]
   rw[← HU,coeff_map,Polynomial.coe_mapRingHom]
 have hHSB_ψ : HSB.map (_m ψ)=hL:=by
   ext j n
   rw[hw j,coeff_map,Polynomial.coe_mapRingHom];simp only[HSB,h3,a5];congr 1
   have HU:(∏ i∈Sᶜ,(X-C (yB i))).map (_m ψ)=
       ∏ i∈Sᶜ,(X-C (yL i)):=by
     rw[Polynomial.map_prod];exact prod_congr rfl fun i _=>by simp[yL]
   rw[← HU,coeff_map,Polynomial.coe_mapRingHom]
 set Hi:Polynomial (Polynomial B):=GSB*HSB-P₁B
 have h8:Hi.map (_m B.subtype)=GS S*HS S-P₁Ω :=by
   simp[Hi,hf,hu,ho]
 have hdiff_ψ : Hi.map (_m ψ)=0:=by
   simp[Hi,hGSB_ψ,hHSB_ψ,hP₁B_ψ,ht]
 apply (hperS' S Hk).choose_spec.choose_spec.2.2 ev B ψ hψ_loc
   (hY ⟨S,Hk⟩)
   (fun M hM=>hMsev M (List.mem_flatMap.mpr ⟨⟨S,Hk⟩,Finset.mem_toList.mpr (Finset.mem_attach _ _),hM⟩))
 refine⟨?_,?_,?_,?_⟩
 · intro j n HC
   have g0:(⟨_,HC⟩:B)=(Hi.coeff j).coeff n:=_s (by
     change (((GS S*HS S-P₁Ω).coeff j).coeff n)=_
     rw[← h8];simp)
   rw[g0]
   have h0:=congr_arg (fun Q:L[X][X]=>(Q.coeff j).coeff n) hdiff_ψ
   simpa using h0
 · exact⟨0,0,fun h=>h (by rw[← h8];simp only[coeff_map,Polynomial.coe_mapRingHom];exact ((Hi.coeff 0).coeff 0).2)⟩
 · intro j n
   have HC:((GS S).coeff j).coeff n∈B:=by
     rw[← hf];simp only[coeff_map,Polynomial.coe_mapRingHom];exact ((GSB.coeff j).coeff n).2
   refine⟨HC,((gQ'.coeff j).coeff n),?_⟩
   have g0:(⟨_,HC⟩:B)=(GSB.coeff j).coeff n:=_s (by
     change ((GS S).coeff j).coeff n=_
     rw[← hf];simp)
   rw[g0]
   have h1:=congr_arg (fun Q:L[X][X]=>(Q.coeff j).coeff n) hGSB_ψ
   simpa [gL,ιQ] using h1.symm
 · intro j n
   rw[← h8];simp only[coeff_map,Polynomial.coe_mapRingHom];exact ((Hi.coeff j).coeff n).2
private lemma bk : ∀(d:ℕ) (Ps:List (_M (Fin d) ℚ)[X]), (∀ P∈Ps,P.Monic∧Irreducible (P.map (_g (_M (Fin d) ℚ) (_F (_M (Fin d) ℚ)))))→
   ∀(Δ : _M (Fin d) ℚ),Δ ≠ 0→ ∃ c:Fin d→ℤ, _v (fun i=>(c i:ℚ)) Δ ≠ 0∧ ∀ P∈Ps,Irreducible (P.map (_v (fun i=>(c i:ℚ))))
 | 0,Ps,hPs,Δ,hΔ => by
   let ev:_M (Fin 0) ℚ →ₐ[ℚ] ℚ:=_a Fin.elim0
   let e0:_M (Fin 0) ℚ ≃+* ℚ:=(MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toRingEquiv
   let f:_F (_M (Fin 0) ℚ) →+* ℚ:= IsLocalization.lift (M:=nonZeroDivisors (_M (Fin 0) ℚ)) (g:=e0.toRingHom) fun ⟨a,ha⟩=>
      Ne.isUnit ((map_ne_zero_iff e0 e0.injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
   have h8:Function.Bijective f:= ⟨f.injective,fun q=>⟨_g _ _ (e0.symm q),by
      simp[f,IsLocalization.lift_eq]⟩⟩
   let fk:(_F (_M (Fin 0) ℚ))[X] ≃+* ℚ[X]:= Polynomial.mapEquiv (RingEquiv.ofBijective f h8)
   refine⟨Fin.elim0,fun h0=>hΔ (e0.injective (by rw[map_zero,← h0];apply MvPolynomial.induction_on Δ (fun q=>by rw[MvPolynomial.eval_C];exact (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).commutes q) (fun _ _ h1 h2=>by simp[h1,h2]) (fun _ i _=>i.elim0))),fun P hP => ?_⟩
   have hn:P.map (_v (fun i:Fin 0=>((Fin.elim0 i:ℤ):ℚ)))= fk (P.map (_g _ _)):=by
    change _=(P.map (_g _ _)).map f
    rw[Polynomial.map_map];congr 1;apply MvPolynomial.ringHom_ext
    · intro a;have h1:f (_g (_M (Fin 0) ℚ) _ (MvPolynomial.C a))=e0 (MvPolynomial.C a):=IsLocalization.lift_eq _ _
      have h2:e0 (MvPolynomial.C a)=a:=(MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).commutes a;rw[h2] at h1;exact (MvPolynomial.eval_C a).trans h1.symm
    · intro a;exact Fin.elim0 a
   rw[hn];exact (MulEquiv.irreducible_iff fk.toMulEquiv).mpr (hPs P hP).2
 | d+1,Ps,hPs,Δ,hΔ => by
   set Ad:=_M (Fin d) ℚ
   let e:_M (Fin (d+1)) ℚ ≃ₐ[ℚ] Ad[X]:=MvPolynomial.finSuccEquiv ℚ d
   have hl:(nonZeroDivisors (_M (Fin (d+1)) ℚ)).map e.toRingEquiv.toMonoidHom=
      nonZeroDivisors Ad[X]:=by
    ext q;simp only[Submonoid.mem_map,mem_nonZeroDivisors_iff_ne_zero]
    refine⟨fun ⟨p,hp,hpq⟩ hq=>hp (e.injective (by rw[map_zero,← hq];exact hpq)),
      fun hq=>⟨e.symm q,fun hp=>hq (by rw[← e.apply_symm_apply q,hp,map_zero]),e.apply_symm_apply q⟩⟩
   let eK:_F (_M (Fin (d+1)) ℚ) ≃+* _F Ad[X]:=IsLocalization.ringEquivOfRingEquiv _ _ e.toRingEquiv hl
   let hm:(_F (_M (Fin (d+1)) ℚ))[X] ≃+* (_F Ad[X])[X]:=Polynomial.mapEquiv eK
   let Ps1:List Ad[X][X]:=Ps.map (Polynomial.map e.toRingHom)
   have hd : ∀ P₁∈Ps1,P₁.Monic∧
      Irreducible (P₁.map (_g Ad[X] (_F Ad[X]))):=by
    intro P₁ hr
    obtain⟨P,hP,rfl⟩:=List.mem_map.mp hr
    refine⟨(hPs P hP).1.map _,?_⟩
    have hn:(P.map e.toRingHom).map (_g Ad[X] (_F Ad[X]))=
       hm (P.map (_g _ _)):=by
      change _=(P.map (_g _ _)).map eK.toRingHom
      rw[Polynomial.map_map]
      ext j;simp only[coeff_map];exact (IsLocalization.ringEquivOfRingEquiv_eq hl (P.coeff j)).symm
    rw[hn];exact (MulEquiv.irreducible_iff hm.toMulEquiv).mpr (hPs P hP).2
   have h3 : ∀ L:List Ad[X][X],(∀ P₁∈L,P₁.Monic∧Irreducible (P₁.map (_g Ad[X] (_F Ad[X]))))→
      ∃(Ms:List Ad[X]) (δ : Ad),δ ≠ 0∧
       (∀ M∈Ms,M.Monic∧Irreducible (M.map (_g Ad (_F Ad))))∧
       (∀ ev:Ad →ₐ[ℚ] ℚ,ev δ ≠ 0→(∀ M∈Ms,Irreducible (M.map ev.toRingHom))→∀ P₁∈L,Irreducible ((P₁.map (_m ev.toRingHom)).map
          (_g ℚ[X] (_F ℚ[X])))):=by
    intro L hL
    induction L with
    | nil=>exact⟨[],1,one_ne_zero,by simp,by simp⟩
    | cons P₁ L ih=>
       obtain⟨h1,h2⟩:=hL P₁ (mem_cons_self ..)
       obtain⟨Ms₁,δ₁,hδ₁,hg,hi⟩:=bj P₁ h1 h2
       obtain⟨Ms₂,δ₂,hδ₂,hh,hf⟩:=ih (fun Q hQ=>hL Q (mem_cons_of_mem _ hQ))
       refine⟨Ms₁++Ms₂,δ₁ * δ₂,mul_ne_zero hδ₁ hδ₂,fun M hM=>(List.mem_append.mp hM).elim (hg M) (hh M),fun ev hδ hs Q hQ => ?_⟩
       rw[map_mul] at hδ
       rcases List.mem_cons.mp hQ with rfl | hmem
       · exact hi ev (left_ne_zero_of_mul hδ)
          (fun M hM=>hs M (List.mem_append_left _ hM))
       · exact hf ev (right_ne_zero_of_mul hδ)
          (fun M hM=>hs M (List.mem_append_right _ hM)) Q hmem
   obtain⟨Ms,δ₀,hδ₀,hs,ho⟩:=h3 Ps1 hd
   set Δ₁:Ad[X]:=e Δ
   have hΔ₁ : Δ₁≠0:=(map_ne_zero_iff e e.injective).mpr hΔ
   have hΔ₁_lc : Δ₁.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr hΔ₁
   obtain⟨c',hδc',hMsc'⟩:=bk d Ms hs (δ₀ * Δ₁.leadingCoeff) (mul_ne_zero hδ₀ hΔ₁_lc)
   let ev':Ad →ₐ[ℚ] ℚ:=_a (fun i=>(c' i:ℚ))
   have h5:ev'.toRingHom=(_v (fun i=>(c' i:ℚ))):=by
    apply MvPolynomial.ringHom_ext;(intro q;exact (MvPolynomial.aeval_C _ q).trans (MvPolynomial.eval_C q).symm);(intro i;exact (MvPolynomial.aeval_X _ i).trans (MvPolynomial.eval_X (f:=fun i=>(c' i:ℚ)) i).symm)
   have hδ₀_ev:ev' δ₀≠0:=by
    change (_v (fun i=>(c' i:ℚ))) δ₀≠0
    rw[map_mul] at hδc';exact left_ne_zero_of_mul hδc'
   have hΔ_ev : Δ₁.map ev'.toRingHom≠0:=fun h0=>by
    have hc:=congr_arg (fun p=>p.coeff Δ₁.natDegree) h0
    rw[coeff_map,coeff_zero] at hc;rw[map_mul] at hδc';rw[← leadingCoeff,h5] at hc;exact right_ne_zero_of_mul hδc' hc
   let PsQ:List ℚ[X][X]:=Ps1.map (Polynomial.map (_m ev'.toRingHom))
   have hj : ∀ Q∈PsQ,Q.Monic∧
      Irreducible (Q.map (_g ℚ[X] (_F ℚ[X]))):=by
    intro Q hQ
    obtain⟨P₁,hr,rfl⟩:=List.mem_map.mp hQ
    exact⟨(hd P₁ hr).1.map _,ho ev' hδ₀_ev (fun M hM=>by rw[h5];exact hMsc' M hM) P₁ hr⟩
   obtain⟨c₀,hΔc₀,h7⟩:=a2 PsQ hj (Δ₁.map ev'.toRingHom) hΔ_ev
   let c:Fin (d+1)→ℤ:=Fin.cons c₀ c'
   have h4 : ∀ f:_M (Fin (d+1)) ℚ,_v (fun i=>(c i:ℚ)) f=((e f).map ev'.toRingHom).eval (c₀:ℚ):=by
    intro f
    have hb:(fun i:Fin (d+1)=>(c i:ℚ))=
       Fin.cons (c₀:ℚ) (fun i=>(c' i:ℚ)):=by
      ext i;refine Fin.cases rfl (fun _=>rfl) i
    rw[hb,h5];exact MvPolynomial.eval_eq_eval_mv_eval' (fun i=>(c' i:ℚ)) (c₀:ℚ) f
   refine⟨c,by rw[h4];exact hΔc₀,fun P hP => ?_⟩
   have h9:(P.map e.toRingHom).map (_m ev'.toRingHom)∈PsQ:=List.mem_map.mpr ⟨P.map e.toRingHom,List.mem_map.mpr ⟨P,hP,rfl⟩,rfl⟩
   have he:=h7 _ h9
   have h6:P.map (_v (fun i=>(c i:ℚ)))=
      ((P.map e.toRingHom).map (_m ev'.toRingHom)).map
       (_j (c₀:ℚ)):=by
    simp only[Polynomial.map_map];congr 1;exact _h h4
   rwa[h6]
private lemma bl{E:Type}[Field E] [CharZero E]{p:ℕ}(hp:p.Prime)(a:E) : Irreducible (X^p-C a) ↔ ¬∃ x:E,x^p=a:=by
 have hu:2 ≤ p:=hp.two_le
 have he:(X^p-C a).Monic:=Polynomial.monic_X_pow_sub_C a hp.ne_zero
 have h8:(X^p-C a).natDegree=p:=Polynomial.natDegree_X_pow_sub_C
 constructor
 · rintro hirr ⟨x,hx⟩
   have hr:(X^p-C a).IsRoot x:=by simp[IsRoot,hx]
   obtain⟨Q,hQ⟩:=dvd_iff_isRoot.mpr hr
   have hb : ¬IsUnit (X-C x):=not_isUnit_of_natDegree_pos _ (by simp)
   have ht:IsUnit Q:=(hirr.isUnit_or_isUnit hQ).resolve_left hb
   have hy:Q.natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit ht
   have hd:=congr_arg natDegree hQ
   rw[h8,natDegree_mul (X_sub_C_ne_zero x) ht.ne_zero,natDegree_X_sub_C,hy] at hd;omega
 · intro hj
   have hh:a≠0:=fun h=>hj ⟨0,by rw[h,zero_pow hp.ne_zero]⟩
   refine⟨not_isUnit_of_natDegree_pos _ (by omega),fun g₀ h₀ hgh => ?_⟩
   by_contra h7
   have hw:g₀≠0:=fun h=>by simp[h] at hgh;exact he.ne_zero hgh
   have hq:h₀≠0:=fun h=>by simp[h] at hgh;exact he.ne_zero hgh
   set g:E[X]:=C g₀.leadingCoeff⁻¹ * g₀
   have h5:g.Monic:=by
    rw[Monic,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hw)]
   have h6:g∣X^p-C a:=
    ⟨C g₀.leadingCoeff*h₀,by
     rw[hgh];simp only[g]
     calc
      _=C (g₀.leadingCoeff⁻¹ * g₀.leadingCoeff)*(g₀*h₀):=by
       rw[inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hw),C_1,one_mul]
      _=_:=by simp only[C_mul];ring⟩
   set k:=g.natDegree
   have hm:1 ≤ k:=by
    have hn:k=g₀.natDegree:=by dsimp only[k,g];rw[natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hw))) hw,natDegree_C,zero_add]
    by_contra h0
    have hl:g₀.natDegree=0:=by omega
    rw[eq_C_of_natDegree_eq_zero hl] at hw h7;exact h7 (Or.inl (isUnit_C.mpr (Ne.isUnit (by simpa using hw))))
   have hk:k < p:=by
    have hn:k=g₀.natDegree:=by dsimp only[k,g];rw[natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hw))) hw,natDegree_C,zero_add]
    have hf:1 ≤ h₀.natDegree:=by
     by_contra h0
     have hl:h₀.natDegree=0:=by omega
     rw[eq_C_of_natDegree_eq_zero hl] at hq h7;exact h7 (Or.inr (isUnit_C.mpr (Ne.isUnit (by simpa using hq))))
    have hd:=congr_arg natDegree hgh
    rw[h8,natDegree_mul hw hq] at hd;omega
   set Ω := _O E
   let ι : E →+* Ω := _g E Ω
   obtain⟨r,hr⟩:=a0 p ((X^p-C a).map ι)
    (he.map ι) ((he.natDegree_map ι).trans h8)
   have h4 : ∀ i:Fin p,r i^p = ι a:=fun i=>by
    have hi:=congr_arg (eval (r i)) hr
    rw[eval_prod,Finset.prod_eq_zero (mem_univ i) (by simp)] at hi
    simp only[Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,eval_sub,eval_pow,eval_X,eval_C] at hi;exact sub_eq_zero.mp hi
   obtain⟨S,ho,hv⟩:=a1 p r (g.map ι) (h5.map ι)
    (hr▸map_dvd ι h6)
   rw[h5.natDegree_map] at ho
   set b:E:=(-1)^k*g.coeff 0
   have h3 : ι b = ∏ i∈S,r i:=by
    have h0:=congr_arg (eval 0) hv
    rw[eval_map,eval₂_at_zero,eval_prod] at h0;simp only[eval_sub,eval_X,eval_C,zero_sub] at h0
    have h9 : ∏ i∈S,-r i=(-1 : Ω)^k * ∏ i∈S,r i:=by
     rw[Finset.prod_neg,ho]
    have hb0' : ι b=(-1 : Ω)^k * ι (g.coeff 0):=by simp[b]
    have h1:(-1 : Ω)^k*((-1 : Ω)^k * ∏ i∈S,r i) = ∏ i∈S,r i:=by
     rw[← mul_assoc,← mul_pow,show (-1 : Ω)*(-1 : Ω)=1 by ring,one_pow,one_mul]
    rw[hb0',h0,h9,h1]
   have hs:b^p=a^k:=by
    apply ι.injective
    rw[map_pow,h3,← Finset.prod_pow,prod_congr rfl (fun i _=>h4 i),prod_const,ho,map_pow]
   have hg:b≠0:=fun h=>by
    rw[h,zero_pow hp.ne_zero] at hs;exact pow_ne_zero k hh hs.symm
   have hc:Nat.gcd k p=1:=(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hk)).symm
   have ha:(k:ℤ)*Nat.gcdA k p+(p:ℤ)*Nat.gcdB k p=1:=by
    have:=Nat.gcd_eq_gcd_ab k p
    rw[hc,Nat.cast_one] at this;linarith
   refine hj ⟨b^Nat.gcdA k p*a^Nat.gcdB k p,?_⟩
   have h1:(b^Nat.gcdA k p)^p=a^((k:ℤ)*Nat.gcdA k p):=by
    rw[← zpow_natCast (b^_),← zpow_mul,mul_comm (Nat.gcdA k p),zpow_mul,zpow_natCast,hs,← zpow_natCast a,← zpow_mul]
   have h2:(a^Nat.gcdB k p)^p=a^((p:ℤ)*Nat.gcdB k p):=by
    rw[← zpow_natCast (a^_),← zpow_mul,mul_comm (Nat.gcdB k p)]
   rw[mul_pow,h1,h2,← zpow_add₀ hh,ha,zpow_one]
private lemma bm{K L:Type}[Field K] [CharZero K] [Field L] [Algebra K L] (x y:L)(hx:IsIntegral K x)(hy:IsIntegral K y) :
  ∃ a:ℕ,x∈adjoin K ({x+(a:L)*y}:Set L)∧ y∈adjoin K ({x+(a:L)*y}:Set L):=by
 have:CharZero L:=charZero_of_injective_algebraMap (_g K L).injective
 set P:=minpoly K x
 set Q:=minpoly K y
 have hG:P.Monic:=minpoly.monic hx
 have hT:Q.Monic:=minpoly.monic hy
 have hg:Q.Separable:=(minpoly.irreducible hy).separable
 set Ω := _O L
 let ιL:L →+* Ω := _g L Ω
 let ιK:K →+* Ω := ιL.comp (_g K L)
 have:CharZero Ω := charZero_of_injective_algebraMap ιL.injective
 obtain⟨rx,hM⟩:=a0 P.natDegree (P.map ιK) (hG.map _) (hG.natDegree_map _)
 obtain⟨ry,hN⟩:=a0 Q.natDegree (Q.map ιK) (hT.map _) (hT.natDegree_map _)
 have h8 : ∃ a:ℕ,∀(i:Fin P.natDegree) (j:Fin Q.natDegree),ry j ≠ ιL y → rx i+(a : Ω)*ry j ≠ ιL x+(a : Ω) * ιL y:=by
  let hi:Finset (Fin P.natDegree × Fin Q.natDegree):=univ.filter fun ij=>ry ij.2 ≠ ιL y
  let h9:Fin P.natDegree × Fin Q.natDegree→ℕ:=fun ij=>
   if h : ∃ n:ℕ,(n : Ω)=(rx ij.1 - ιL x)/(ιL y-ry ij.2) then h.choose else 0
  refine⟨hi.sup h9+1,fun i j hL heq => ?_⟩
  set a:=hi.sup h9+1
  have hq : ιL y-ry j≠0:=sub_ne_zero.mpr hL.symm
  have he:(a : Ω)=(rx i - ιL x)/(ιL y-ry j):=by
   rw[eq_div_iff hq];linear_combination -heq
  have hD : ∃ n:ℕ,(n : Ω)=(rx i - ιL x)/(ιL y-ry j):=⟨a,he⟩
  have hA:h9 (i,j)=a:=by
   simp only[h9,dif_pos hD];exact Nat.cast_injective (hD.choose_spec.trans he.symm)
  have hz:h9 (i,j) ≤ hi.sup h9:=Finset.le_sup (f:=h9) (mem_filter.mpr ⟨mem_univ _,hL⟩)
  omega
 obtain⟨a,ha⟩:=h8
 set z:L:=x+(a:L)*y
 set E:=adjoin K ({z}:Set L)
 have hP:z∈E:=IntermediateField.mem_adjoin_simple_self K z
 suffices hyE:y∈E by
  refine⟨a,?_,hyE⟩
  have hH:(a:L)∈E:=by rw[← map_natCast (_g K L)];exact E.algebraMap_mem _
  have hr:z-(a:L)*y∈E:=E.sub_mem hP (E.mul_mem hH hyE)
  have hx:z-(a:L)*y=x:=by simp[z]
  rwa[hx] at hr
 let zE:E:=⟨z,hP⟩
 let R:E[X]:=(P.map (_g K E)).comp (C zE-C (a:E)*X)
 let S:E[X]:=Q.map (_g K E)
 set G:E[X]:=EuclideanDomain.gcd R S
 let ιE:E →+* Ω := ιL.comp E.val.toRingHom
 have h6 : ιE.comp (_g K E) = ιK:=by ext c;rfl
 have hh:S≠0:=(hT.map _).ne_zero
 have hc:G≠0:=fun h0=>hh ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
 set Gm:E[X]:=C G.leadingCoeff⁻¹ * G
 have h5:Gm.Monic:=by
  rw[Monic,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hc)]
 have h1:Gm∣S:=
  ⟨C G.leadingCoeff*(EuclideanDomain.gcd_dvd_right R S).choose,by
   have hd:=(EuclideanDomain.gcd_dvd_right R S).choose_spec
   conv_lhs=>rw[hd]
   set U:=(EuclideanDomain.gcd_dvd_right R S).choose
   calc
    G*U=C (G.leadingCoeff⁻¹ * G.leadingCoeff)*(G*U):=by
     rw[inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hc),C_1,one_mul]
    _=Gm*(C G.leadingCoeff*U):=by rw[C_mul];simp only[Gm];ring⟩
 have h2:Gm∣R:=
  ⟨C G.leadingCoeff*(EuclideanDomain.gcd_dvd_left R S).choose,by
   have hd:=(EuclideanDomain.gcd_dvd_left R S).choose_spec
   conv_lhs=>rw[hd]
   simp only[Gm]
   calc
    G*_=C (G.leadingCoeff⁻¹ * G.leadingCoeff)*(G*_):=by
     rw[inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hc),C_1,one_mul]
    _=_:=by simp only[C_mul];ring⟩
 have hu:(R.map ιE).IsRoot (ιL y):=by
  simp only[R,IsRoot,map_comp,Polynomial.map_map,h6,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,eval_comp,eval_sub,eval_mul,eval_C,
   eval_X]
  have hq : ιE zE - ιE (a:E) * ιL y = ιL x:=by
   change ιL z - ιL (a:L) * ιL y = ιL x
   simp[z]
  rw[hq,eval_map,show ιK = ιL.comp (_g K L) from rfl,← Polynomial.hom_eval₂,← aeval_def,minpoly.aeval K x,map_zero]
 have ht:(S.map ιE).IsRoot (ιL y):=by
  simp only[S,IsRoot,Polynomial.map_map,h6,eval_map]
  rw[show ιK = ιL.comp (_g K L) from rfl,← Polynomial.hom_eval₂,← aeval_def,minpoly.aeval K y,map_zero]
 have h3:X-C (ιL y)∣Gm.map ιE:=by
  have ho:G=R*EuclideanDomain.gcdA R S+S*EuclideanDomain.gcdB R S:=EuclideanDomain.gcd_eq_gcd_ab R S
  have hv:(G.map ιE).IsRoot (ιL y):=by
   rw[ho];simp[IsRoot,show (R.map ιE).eval (ιL y)=0 from hu,show (S.map ιE).eval (ιL y)=0 from ht]
  exact dvd_iff_isRoot.mpr (by
   simp[Gm,IsRoot,show (G.map ιE).eval (ιL y)=0 from hv])
 have h4:S.map ιE = ∏ j:Fin Q.natDegree,(X-C (ry j)):=by
  simp only[S,Polynomial.map_map,h6,hN]
 obtain⟨T,hJ,hK⟩:=a1 Q.natDegree ry (Gm.map ιE) (h5.map ιE)
  (h4▸map_dvd ιE h1)
 have hf : ∀ j∈T,ry j = ιL y:=by
  intro j hj
  by_contra hL
  have hQ:(Gm.map ιE).eval (ry j)=0:=by
   rw[hK,eval_prod];exact Finset.prod_eq_zero hj (by simp)
  have hS:(R.map ιE).eval (ry j)=0:=by
   obtain⟨U,hU⟩:=map_dvd ιE h2
   rw[hU,eval_mul,hQ,zero_mul]
  simp only[R,map_comp,Polynomial.map_map,h6,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,eval_comp,eval_sub,eval_mul,eval_C,eval_X,
   hM,eval_prod] at hS
  obtain⟨i,_,hC⟩:=Finset.prod_eq_zero_iff.mp hS
  rw[sub_eq_zero] at hC
  have hw : ιE zE = ιL x+(a : Ω) * ιL y:=by change ιL z=_;simp[z]
  have hR : ιE (a:E)=(a : Ω):=by simp[ιE]
  rw[hw,hR] at hC;exact ha i j hL (by linear_combination -hC)
 have h7:T.card≤1:=by
  by_contra hO
  have hs:1 < T.card:=by omega
  obtain⟨j₁,hB,j₂,hF,hL⟩:=Finset.one_lt_card.mp hs
  have hl:(X-C (ιL y))^2∣Q.map ιK:=by
   rw[hN,sq];refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset ({j₁,j₂}:Finset _) _ _ (Finset.subset_univ _))
   rw[Finset.prod_pair hL,hf j₁ hB,hf j₂ hF]
  have hn:=((Polynomial.separable_map ιK).mpr hg).squarefree
  exact Polynomial.not_isUnit_X_sub_C (ιL y) (hn _ (by rwa[← sq]))
 rw[h5.natDegree_map] at hJ
 have hT_ge1':1 ≤ T.card:=by
  have:=_w h3 (h5.map ιE).ne_zero
  rw[natDegree_X_sub_C,h5.natDegree_map,← hJ] at this;exact this
 have hI:T.card=1:=by omega
 obtain⟨j₀,hm⟩:=Finset.card_eq_one.mp hI
 have hp:j₀∈T:=hm▸Finset.mem_singleton_self j₀
 rw[hm,Finset.prod_singleton,hf j₀ hp] at hK
 have hE:=congr_arg (fun p=>p.coeff 0) hK
 simp only[coeff_map,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub] at hE
 have hk:y=(-Gm.coeff 0:E).1 := ιL.injective (by
  change ιL y = ιE (-Gm.coeff 0);rw[map_neg,hE,neg_neg])
 rw[hk];exact (-Gm.coeff 0:E).2
private lemma bn(F:Type)[Field F] [CharZero F] [_V ℚ F] [NumberField F]{θ : F}{n:ℕ}(pb:PowerBasis ℚ F)(h0:pb.gen = θ) (h2:pb.dim=n) :
   ∃ M:ℕ,0 < M ∧ ∀ x:F,IsIntegral ℤ x→ ∃ P:ℤ[X],(∀ j≥n,P.coeff j=0)∧aeval θ P=(M:F)*x:=by
 let ι := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)
 let bZ:Module.Basis ι ℤ (NumberField.RingOfIntegers F):=NumberField.RingOfIntegers.basis F
 let M:ℕ := ∏ g : ι,∏ i:Fin pb.dim,(pb.basis.repr (bZ g).1 i).den
 have h3:0 < M:=prod_pos fun _ _=>prod_pos fun _ _=>Rat.den_pos _
 have h6 : ∀ g : ι,∃ P:ℤ[X],(∀ j≥n,P.coeff j=0)∧
     aeval θ P=(M:F)*(bZ g).1:=fun g=>by
   let cZ:Fin pb.dim→ℤ:=fun i=>(pb.basis.repr (bZ g).1 i).num*((M:ℤ)/(pb.basis.repr (bZ g).1 i).den)
   refine⟨∑ i:Fin pb.dim,monomial i.val (cZ i),fun j hj => ?_,?_⟩
   · rw[finsetSum_coeff]
     exact sum_eq_zero fun i _=>Polynomial.coeff_monomial_of_ne _ (by have:=i.isLt;omega)
   · rw[map_sum,← pb.basis.sum_repr (bZ g).1,mul_sum]
     refine sum_congr rfl fun i _ => ?_
     rw[Polynomial.aeval_monomial,pb.basis_eq_pow,h0,Algebra.smul_def,← mul_assoc];congr 1
     have h5:(pb.basis.repr (bZ g).1 i).den∣M:=
      dvd_trans (Finset.dvd_prod_of_mem (fun j=>(pb.basis.repr (bZ g).1 j).den) (mem_univ i))
       (Finset.dvd_prod_of_mem (fun g' => ∏ j:Fin pb.dim,(pb.basis.repr (bZ g').1 j).den) (mem_univ g))
     obtain⟨r,hr⟩:=h5
     have h9:((pb.basis.repr (bZ g).1 i).den:ℤ)≠0:=Nat.cast_ne_zero.mpr (pb.basis.repr (bZ g).1 i).den_nz
     have hb:(M:ℤ)=((pb.basis.repr (bZ g).1 i).den:ℤ)*(r:ℤ):=by exact_mod_cast hr
     have ha:cZ i=(pb.basis.repr (bZ g).1 i).num*(r:ℤ):=by
      dsimp only[cZ];rw[hb,Int.mul_ediv_cancel_left _ h9]
     have h7:((pb.basis.repr (bZ g).1 i).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (pb.basis.repr (bZ g).1 i).den_nz
     have h8:=mul_div_cancel₀ ((pb.basis.repr (bZ g).1 i).num:ℚ) h7
     rw[Rat.num_div_den] at h8
     have hQ:((cZ i:ℤ):ℚ)=(M:ℚ)*pb.basis.repr (bZ g).1 i:=by
      rw[ha,show (M:ℚ)=((pb.basis.repr (bZ g).1 i).den:ℚ)*(r:ℚ) by exact_mod_cast hr]
      push_cast;linear_combination (r:ℚ)*h8.symm
     have hF:=congr_arg (_g ℚ F) hQ
     simp only[map_intCast,map_mul,map_natCast] at hF;exact hF
 refine⟨M,h3,fun x hx => ?_⟩
 let y:NumberField.RingOfIntegers F:=⟨x,hx⟩
 refine⟨∑ g : ι,C (bZ.repr y g)*(h6 g).choose,fun j hj => ?_,?_⟩
 · rw[finsetSum_coeff]
   exact sum_eq_zero fun g _=>by
     rw[coeff_C_mul,(h6 g).choose_spec.1 j hj,mul_zero]
 · have h4:x = ∑ g : ι,(bZ.repr y g:F)*(bZ g).1:=by
     have h1:=congr_arg (_g (NumberField.RingOfIntegers F) F) (bZ.sum_repr y)
     rw[map_sum] at h1;refine h1.symm.trans (sum_congr rfl fun g _ => ?_)
     change (bZ.repr y g • (bZ g).1:F)=_;rw[zsmul_eq_mul]
   rw[map_sum,h4,mul_sum];refine sum_congr rfl fun g _ => ?_
   rw[map_mul,aeval_C,(h6 g).choose_spec.2,eq_intCast];ring
private lemma bo(H:ℤ[X])(u v:ℚ[X]) (h7:u*H.map (_Z ℚ)+ v*derivative (H.map (_Z ℚ))=1) : ∃(ha:ℕ) (U V:ℤ[X]),0 < ha∧
    U*H+V*derivative H=C (ha:ℤ):=by
 let ha:ℕ:=(∏ j∈range (u.natDegree+1),(u.coeff j).den)*(∏ j∈range (v.natDegree+1),(v.coeff j).den)
 have h0:0 < ha:=mul_pos (prod_pos fun _ _=>Rat.den_pos _)
  (prod_pos fun _ _=>Rat.den_pos _)
 have h3 : ∀ w:ℚ[X],(∀ j,(w.coeff j).den∣ha)→
    ∃ W:ℤ[X],W.map (_Z ℚ)=C (ha:ℚ)*w:=fun w hdv=>by
  refine⟨∑ j∈range (w.natDegree+1),monomial j ((w.coeff j).num*((ha:ℤ)/(w.coeff j).den)),?_⟩
  ext j
  simp only[coeff_map,finsetSum_coeff,coeff_monomial,coeff_C_mul]
  by_cases hj:j∈range (w.natDegree+1)
  · rw[sum_eq_single j (fun i _ hij=>if_neg hij) (fun h=>(h hj).elim),if_pos rfl]
    obtain⟨r,h2⟩:=hdv j
    have hr:(ha:ℤ)=((w.coeff j).den:ℤ)*(r:ℤ):=by exact_mod_cast h2
    have h1:(w.coeff j).num*((ha:ℤ)/(w.coeff j).den)=(w.coeff j).num*(r:ℤ):=by
     rw[hr,Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr (w.coeff j).den_nz)]
    rw[h1]
    have h5:(ha:ℚ)=((w.coeff j).den:ℚ)*(r:ℚ):=by exact_mod_cast hr
    have h8:((w.coeff j).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (w.coeff j).den_nz
    have h9:((w.coeff j).num:ℚ)*(r:ℚ)=(ha:ℚ)*w.coeff j:=by rw[h5];have h6:=mul_div_cancel₀ ((w.coeff j).num:ℚ) h8;rw[Rat.num_div_den] at h6;linear_combination (r:ℚ)*h6.symm
    change (((w.coeff j).num*(r:ℤ):ℤ):ℚ)=_;push_cast;exact h9
  · rw[sum_eq_zero fun i hi=>if_neg (fun h:i=j=>hj (h▸hi)),map_zero,_z
      (by simp only[mem_range,not_lt] at hj;omega),mul_zero]
 obtain⟨U,hU⟩:=h3 u fun j=>by
  by_cases hj:j < u.natDegree+1
  · exact (Finset.dvd_prod_of_mem _ (mem_range.mpr hj)).trans (dvd_mul_right _ _)
  · rw[_z (by omega),Rat.den_zero];exact one_dvd _
 obtain⟨V,hV⟩:=h3 v fun j=>by
  by_cases hj:j < v.natDegree+1
  · exact dvd_trans (Finset.dvd_prod_of_mem (fun j=>(v.coeff j).den) (mem_range.mpr hj)) (Nat.dvd_mul_left _ _)
  · rw[_z (by omega),Rat.den_zero];exact one_dvd _
 have h4:U*H+V*derivative H=C (ha:ℤ):=by
  apply Polynomial.map_injective (_Z ℚ) Int.cast_injective
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,← derivative_map,hU,hV]
  calc
    _=C (ha:ℚ)*(u*H.map (_Z ℚ)+v*derivative (H.map (_Z ℚ))):=by ring
    _=C (ha:ℚ):=by rw[h7,mul_one]
 exact⟨ha,U,V,h0,h4⟩
private lemma bp{q p:ℕ}[Fact q.Prime] (Hq Pq Uq Vq:(ZMod q)[X])(h2:Uq*Hq+Vq*derivative Hq=1) (hb:Hq≠0)(h1:Hq∣Pq^p):Hq∣Pq:=by
 set g:=EuclideanDomain.gcd Hq Pq
 obtain⟨K₀,h5⟩:=EuclideanDomain.gcd_dvd_left Hq Pq
 suffices hKu:IsUnit K₀ by
  obtain⟨u,rfl⟩:=hKu
  have ha:Hq∣g:=⟨↑u⁻¹,by rw[h5,mul_assoc,Units.mul_inv,mul_one]⟩
  exact dvd_trans ha (EuclideanDomain.gcd_dvd_right Hq Pq)
 by_contra h3
 have h7:K₀≠0:=fun h=>by simp[h] at h5;exact hb h5
 have h0:0 < K₀.degree:=natDegree_pos_iff_degree_pos.mp
  (Nat.pos_of_ne_zero fun h8=>h3 (by
   have hC:=eq_C_of_natDegree_eq_zero h8
   rw[hC];exact isUnit_C.mpr (Ne.isUnit fun hc=>h7 (by rw[hC,hc,C_0]))))
 obtain⟨π,hπ_irr,hπ_K⟩:=exists_irreducible_of_degree_pos h0
 have hπ_H : π ∣ Hq:=dvd_trans hπ_K ⟨g,by rw[h5,mul_comm]⟩
 have hπ_P : π ∣ Pq:=hπ_irr.prime.dvd_of_dvd_pow (dvd_trans hπ_H h1)
 have hπ_g : π ∣ g:=EuclideanDomain.dvd_gcd hπ_H hπ_P
 obtain⟨A₁,h9⟩:=hπ_g
 obtain⟨A₂,h6⟩:=hπ_K
 have h4:Hq = π * π * (A₁*A₂):=by
  calc
   Hq=g*K₀:=h5
   _=(π * A₁)*(π * A₂):=by rw[h9,h6]
   _ = π * π * (A₁*A₂):=by ring
 have hπ_dH : π ∣ derivative Hq:=by
  rw[h4,derivative_mul,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left π _) (dvd_mul_right π _)) _)
   (dvd_mul_of_dvd_left (dvd_mul_right π π) _)
 have hπ_1 : π ∣ (1:(ZMod q)[X]):=by
  rw[← h2]
  exact dvd_add (dvd_mul_of_dvd_right (hπ_H) Uq)
   (dvd_mul_of_dvd_right hπ_dH Vq)
 exact hπ_irr.not_isUnit (isUnit_of_dvd_one hπ_1)
private lemma bq(F:Type)[Field F] [CharZero F] [_V ℚ F] {p:ℕ}(hp:p.Prime) : ∃ q:ℕ,q.Prime ∧ ¬∃ x:F,x^p=(q:F):=by
 have:NumberField F:=⟨⟩
 obtain⟨θ₀,hθ₀⟩:=Field.exists_primitive_element ℚ F
 have hθ₀_int:IsIntegral ℚ θ₀:=Algebra.IsIntegral.isIntegral θ₀
 set H₀:=minpoly ℚ θ₀
 set d:=H₀.natDegree
 have hR:1 ≤ d:=minpoly.natDegree_pos hθ₀_int
 let k:ℕ := ∏ j∈range d,(H₀.coeff j).den
 have h9:0 < k:=prod_pos fun _ _=>Rat.den_pos _
 have hI:(k:ℚ)≠0:=Nat.cast_ne_zero.mpr h9.ne'
 set θ : F:=(k:F) * θ₀
 have hθ_gen:adjoin ℚ ({θ}:Set F) = ⊤ :=by
  rw[eq_top_iff,← hθ₀,adjoin_le_iff]
  intro x hx;rw[mem_singleton_iff.mp hx]
  have : θ₀=_g ℚ F (k:ℚ)⁻¹ * θ :=by
    simp[θ,← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h9.ne':(k:F)≠0)]
  rw[this]
  exact (adjoin ℚ ({θ}:Set F)).mul_mem (IntermediateField.algebraMap_mem _ _)
    (IntermediateField.mem_adjoin_simple_self ℚ θ)
 have hθ_intZ:IsIntegral ℤ θ :=by
  let H:ℤ[X]:=X^d + ∑ j∈range d,monomial j ((k:ℤ)^(d-1-j)*((H₀.coeff j).num*((k:ℤ)/(H₀.coeff j).den)))
  have hu:(∑ j∈range d,monomial j ((k:ℤ)^(d-1-j)*
      ((H₀.coeff j).num*((k:ℤ)/(H₀.coeff j).den)))).degree<(d:WithBot ℕ):=by
    rw[Polynomial.degree_lt_iff_coeff_zero];intro m hm;rw[finsetSum_coeff]
    exact sum_eq_zero fun j hj=>by
     rw[coeff_monomial,if_neg (by have:=mem_range.mp hj;have:d ≤ m:=hm;omega)]
  have hV:H.Monic:=Polynomial.monic_X_pow_add hu
  have hk:H.natDegree=d:=
    (Polynomial.natDegree_add_eq_left_of_degree_lt
     (by rwa[degree_X_pow])).trans (natDegree_X_pow d)
  refine⟨H,hV,?_⟩
  have hE : ∀ j < d,((H.coeff j:ℤ):ℚ)=(k:ℚ)^(d-j)*H₀.coeff j:=fun j hj=>by
    simp only[H,coeff_add,coeff_X_pow,if_neg hj.ne,finsetSum_coeff,coeff_monomial,sum_eq_single j (fun i _ hij=>if_neg hij)
      (fun h=>(h (mem_range.mpr hj)).elim)]
    obtain⟨r_nat,hr_nat⟩:(H₀.coeff j).den∣k:=Finset.dvd_prod_of_mem (fun j=>(H₀.coeff j).den) (mem_range.mpr hj)
    let r:ℤ:=r_nat
    have hr:(k:ℤ)=((H₀.coeff j).den:ℤ)*r:=by simp[r,hr_nat]
    have hO:((H₀.coeff j).den:ℤ)≠0:=Nat.cast_ne_zero.mpr (H₀.coeff j).den_nz
    have h1:(H₀.coeff j).num*((k:ℤ)/(H₀.coeff j).den)=(H₀.coeff j).num*r:=by
     rw[hr,Int.mul_ediv_cancel_left _ hO]
    rw[h1]
    have H3:(k:ℚ)=((H₀.coeff j).den:ℚ)*(r:ℚ):=by simp[r,hr_nat]
    have hB:((H₀.coeff j).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (H₀.coeff j).den_nz
    have hw:((H₀.coeff j).num:ℚ)*(r:ℚ)=(k:ℚ)*H₀.coeff j:=by
     rw[H3];have hZ:=mul_div_cancel₀ ((H₀.coeff j).num:ℚ) hB;rw[Rat.num_div_den] at hZ;linear_combination (r:ℚ)*hZ.symm
    push_cast;rw[zero_add,hw,← mul_assoc,← pow_succ];exact congr_arg (· * H₀.coeff j) (congr_arg ((k:ℚ) ^ ·) (by omega))
  rw[eval₂_eq_sum_range,hk,sum_range_succ]
  have hC:(k:F)^d * θ₀^d+
     ∑ j∈range d,((H.coeff j:ℤ):F) * θ ^ j=
     (k:F)^d*(aeval θ₀ H₀):=by
    rw[aeval_eq_sum_range,sum_range_succ,show H₀.coeff d=1 from (minpoly.monic hθ₀_int).leadingCoeff,one_smul,
     mul_add,add_comm ((k:F)^d*_),mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have H2:j < d:=mem_range.mp hj
    have H4:((H.coeff j:ℤ):F)=(k:F)^(d-j)*_g ℚ F (H₀.coeff j):=by
     have:=congr_arg (_g ℚ F) (hE j H2)
     simpa using this
    rw[H4,Algebra.smul_def];simp only[θ,mul_pow]
    have hN:(k:F)^(d-j)*(k:F)^j=(k:F)^d:=by
     rw[← pow_add];congr 1;omega
    calc
     _=((k:F)^(d-j)*(k:F)^j)*(_g ℚ F (H₀.coeff j) * θ₀^j):=by ring
     _=_:=by rw[hN]
  rw[show H.coeff d=1 by rw[← hk];exact hV.leadingCoeff];simp only[eq_intCast,Int.cast_one,one_mul]
  rw[show θ ^ d=(k:F)^d * θ₀^d by simp[θ,mul_pow],add_comm,hC,minpoly.aeval ℚ θ₀,mul_zero]
 set H:ℤ[X]:=minpoly ℤ θ
 have hY:minpoly ℚ θ = H.map (_Z ℚ):=minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ_intZ
 have hV:H.Monic:=minpoly.monic hθ_intZ
 have hh:Irreducible (H.map (_Z ℚ)):=by
  rw[← hY];exact minpoly.irreducible (Algebra.IsIntegral.isIntegral θ)
 set n:=H.natDegree
 have hQ:1 ≤ n:=by
  have:=minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=ℚ) θ)
  rw[hY,hV.natDegree_map] at this;exact this
 have hc : ∃ pb:PowerBasis ℚ F,pb.gen = θ ∧ pb.dim=n:=by
  let hT:=adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=ℚ) θ)
  let e0:=(IntermediateField.equivOfEq hθ_gen).trans IntermediateField.topEquiv
  refine⟨hT.map e0,by simp[hT,e0],?_⟩
  rw[PowerBasis.map_dim,adjoin.powerBasis_dim,hY,hV.natDegree_map]
 obtain⟨pb,h5,h7⟩:=hc
 have hA:Module.Finite ℤ (NumberField.RingOfIntegers F):=inferInstance
 obtain⟨M,h8,hM_in_Zθ⟩:=bn F pb h5 h7
 obtain⟨u,v,hG⟩:=hh.separable
 obtain⟨H5,U,V,h4,ho⟩:=bo H u v hG
 obtain⟨q,hn,hq⟩:=Nat.exists_infinite_primes (max M H5+1)
 refine⟨q,hq,fun ⟨x,hxp⟩ => ?_⟩
 have:Fact q.Prime:=⟨hq⟩
 have hM:(M:ZMod q)≠0:=fun h0=>by
  have hy:q∣M:=(ZMod.natCast_eq_zero_iff M q).mp h0
  have:=Nat.le_of_dvd h8 hy
  have:M ≤ max M H5:=le_max_left _ _;omega
 have hU:(H5:ZMod q)≠0:=fun h0=>by
  have hy:q∣H5:=(ZMod.natCast_eq_zero_iff H5 q).mp h0
  have:=Nat.le_of_dvd h4 hy
  have:H5 ≤ max M H5:=le_max_right _ _;omega
 have ha:IsIntegral ℤ x:=
  ⟨X^p-C (q:ℤ),Polynomial.monic_X_pow_sub_C _ hp.ne_zero,by
    simp[hxp]⟩
 obtain⟨P,he,hPθ⟩:=hM_in_Zθ x ha
 have hPpθ : aeval θ (P^p-C ((M:ℤ)^p*(q:ℤ)))=0:=by
  simp[map_pow,hPθ,mul_pow,hxp]
 have hl : ∀ W:ℤ[X],aeval θ W=0 → H∣W:=fun W hW=>by
  have hs:H.map (_Z ℚ)∣W.map (_Z ℚ):=by
    rw[← hY];apply minpoly.dvd ℚ θ;rw[aeval_def,eval₂_map]
    have hL:(_g ℚ F).comp (_Z ℚ)=_g ℤ F:=_h fun z=>by simp
    rw[hL];exact hW
  have hD:W %ₘ H=0:=by
    apply Polynomial.map_injective (_Z ℚ) Int.cast_injective
    rw[Polynomial.map_zero,Polynomial.map_modByMonic _ hV];exact (modByMonic_eq_zero_iff_dvd (hV.map _)).mpr hs
  exact⟨W /ₘ H,by have:=(modByMonic_add_div W H).symm;rwa[hD,zero_add] at this⟩
 have hd:H∣P^p-C ((M:ℤ)^p*(q:ℤ)):=hl _ hPpθ
 let ht:ℤ →+* ZMod q:=_Z (ZMod q)
 set Hq:(ZMod q)[X]:=H.map ht
 set Pq:(ZMod q)[X]:=P.map ht
 have h6:Hq.Separable:=by
  refine⟨C (H5:ZMod q)⁻¹ * U.map ht,C (H5:ZMod q)⁻¹ * V.map ht,?_⟩
  have hb:=congr_arg (Polynomial.map ht) ho
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,← derivative_map] at hb
  calc
    _=C (H5:ZMod q)⁻¹ * (U.map ht*Hq+V.map ht*derivative Hq):=by ring
    _=C ((H5:ZMod q)⁻¹ * (H5:ZMod q)):=by
      rw[hb,← C_mul];simp[ht]
    _=1:=by rw[inv_mul_cancel₀ hU,C_1]
 have h2:Hq∣Pq^p:=by
  have h1:=map_dvd ht hd
  have h0:(C ((M:ℤ)^p*(q:ℤ))).map ht=0:=by simp[ht]
  rwa[Polynomial.map_sub,Polynomial.map_pow,h0,sub_zero] at h1
 have h3:Hq∣Pq:=by
  obtain⟨Uq,Vq,hg⟩:=h6
  exact bp Hq Pq Uq Vq hg (hV.map ht).ne_zero h2
 have hv:Pq=0:=by
  by_contra hz
  have hH:=_w h3 hz
  rw[hV.natDegree_map] at hH
  have H0:Pq.natDegree < n:=by
    have:Pq.natDegree ≤ n-1:=natDegree_le_iff_coeff_eq_zero.mpr fun j hj=>by
     rw[coeff_map,he j (by omega),map_zero]
    omega
  omega
 let S:ℤ[X] := ∑ j∈range n,monomial j (P.coeff j/(q:ℤ))
 have hJ:P=C (q:ℤ)*S:=by
  ext j
  rw[coeff_C_mul,finsetSum_coeff];simp only[coeff_monomial]
  by_cases hj:j < n
  · rw[sum_eq_single j (fun i _ hij=>if_neg hij) (fun h=>(h (mem_range.mpr hj)).elim),if_pos rfl]
    have h0:(P.coeff j:ZMod q)=0:=by
     simpa [Pq,ht] using congr_arg (fun w=>w.coeff j) hv
    have hS:(q:ℤ)∣P.coeff j:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    exact (Int.mul_ediv_cancel' hS).symm
  · rw[he j (by omega),sum_eq_zero fun i hi=>if_neg (by have:=mem_range.mp hi;omega),mul_zero]
 have hSpθ : aeval θ
    (C ((q:ℤ)^(p-1))*S^p-C ((M:ℤ)^p))=0:=by
  have hX:(q:F)≠0:=Nat.cast_ne_zero.mpr hq.ne_zero
  apply mul_left_cancel₀ hX
  rw[mul_zero,map_sub,map_mul,aeval_C,aeval_C,mul_sub];simp only[eq_intCast,Int.cast_pow,Int.cast_natCast]
  have H1:(q:F)*((q:F)^(p-1)*(aeval θ S)^p)=
     (aeval θ P)^p:=by
    rw[hJ,map_mul,aeval_C,mul_pow];simp only[eq_intCast,Int.cast_natCast];rw[← mul_assoc,← pow_succ',show p-1+1=p by have:=hp.two_le;omega]
  rw[map_pow,H1,hPθ,mul_pow,hxp,mul_comm (q:F),sub_self]
 have hf:=map_dvd ht (hl _ hSpθ)
 have hF:(C ((q:ℤ)^(p-1))).map ht=0:=by
  rw[map_C,map_pow,show ht (q:ℤ)=0 by simp[ht],zero_pow (by have:=hp.two_le;omega),C_0]
 rw[Polynomial.map_sub,Polynomial.map_mul,hF,zero_mul,zero_sub,dvd_neg,map_C] at hf
 have hK:IsUnit (C (ht ((M:ℤ)^p))):=
  isUnit_C.mpr (Ne.isUnit (by
    simp only[ht,map_pow];exact pow_ne_zero p (by simpa using hM)))
 exact not_isUnit_of_natDegree_pos _ (by rw[hV.natDegree_map];omega) (isUnit_of_dvd_unit hf hK)
private inductive br(F:Type)[Field F] (S:List (ℕ×ℕ))(k:ℕ) :
  List (_M (Fin k) F) → Prop
 | one_mem {fs}:(1:_M (Fin k) F)∈Ideal.span {f | f∈fs} → br F S k fs
 | split {fs} (g h:_M (Fin k) F) (m:ℕ) :
   (g*h)^(m+1)∈Ideal.span {f | f∈fs}→
   br F S k (g::fs) → br F S k (h::fs) → br F S k fs
 | root {fs} (p q:ℕ) (u v:_M (Fin k) F) (m:ℕ) :
   (p,q)∈S→
   (u^p-MvPolynomial.C (q:F)*v^p)^(m+1)∈Ideal.span {f | f∈fs}→
   br F S k (v::fs) → br F S k fs
private lemma bt{F:Type}[Field F]{S:List (ℕ×ℕ)}{k:ℕ} {fs:List (_M (Fin k) F)}(h4:br F S k fs) {E:Type}[Field E] [Algebra F E]
  (h5 : ∀ pq∈S,¬∃ x:E,x^pq.1=(pq.2:E))
  (α : Fin k → E)(h2 : ∀ f∈fs,_a α f=0):False:=by
 induction h4 with
 | @one_mem fs h1=>
   have h3:Ideal.span {f | f∈fs} ≤ RingHom.ker (_a α).toRingHom:=Ideal.span_le.mpr fun f hf=>h2 f hf
   have:(1:E)=0:=by simpa using h3 h1
   exact one_ne_zero this
 | @split fs g h m hmem _ _ ihg ihh=>
   have h3:Ideal.span {f | f∈fs} ≤ RingHom.ker (_a α).toRingHom:=Ideal.span_le.mpr fun f hf=>h2 f hf
   have h0:(_a α g*_a α h)^(m+1)=0:=by
     simpa [map_pow,map_mul] using h3 hmem
   rcases mul_eq_zero.mp (eq_zero_of_pow_eq_zero h0) with hg0 | hh0
   · exact ihg fun f hf=>(List.mem_cons.mp hf).elim (fun e=>e▸hg0) (h2 f)
   · exact ihh fun f hf=>(List.mem_cons.mp hf).elim (fun e=>e▸hh0) (h2 f)
 | @root fs p q u v m hS hmem _ ihv=>
   have h3:Ideal.span {f | f∈fs} ≤ RingHom.ker (_a α).toRingHom:=Ideal.span_le.mpr fun f hf=>h2 f hf
   have h0:(_a α u^p-(q:E)*_a α v^p)^(m+1)=0:=by
     simpa [map_pow,map_sub,map_mul] using h3 hmem
   have h6:_a α u^p=(q:E)*_a α v^p:=sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
   by_cases h7:_a α v=0
   · exact ihv fun f hf=>(List.mem_cons.mp hf).elim (fun e=>e▸h7) (h2 f)
   · exact h5 (p,q) hS ⟨_a α u/_a α v,by
      rw[div_pow,h6,mul_div_cancel_right₀ _ (pow_ne_zero p h7)]⟩
private lemma bu{F:Type}[Field F]{S:List (ℕ×ℕ)}{k:ℕ} {fs:List (_M (Fin k) F)}(hv : ¬br F S k fs) :
  ∃(𝔭 : Ideal (_M (Fin k) F)) (_ : 𝔭.IsPrime), (∀ f∈fs,f ∈ 𝔭)∧ (∀ pq∈S,¬∃ y:_F (_M (Fin k) F ⧸ 𝔭), y^pq.1=(pq.2:_F (_M (Fin k) F ⧸ 𝔭))):=by
 have hz:WellFounded (fun I J:Ideal (_M (Fin k) F)=>J < I):=wellFounded_gt
 suffices hmain : ∀(J:Ideal (_M (Fin k) F)) (gs:List (_M (Fin k) F)),J=(Ideal.span {f | f∈gs}).radical → ¬br F S k gs→
    ∃(𝔭 : Ideal (_M (Fin k) F)) (_ : 𝔭.IsPrime),(∀ f∈gs,f ∈ 𝔭)∧
     (∀ pq∈S,¬∃ y:_F (_M (Fin k) F ⧸ 𝔭),y^pq.1=(pq.2:_F (_M (Fin k) F ⧸ 𝔭))) from
  hmain _ fs rfl hv
 intro J
 refine hz.induction J (C:=fun J => ∀ gs:List (_M (Fin k) F),J=(Ideal.span {f | f∈gs}).radical → ¬br F S k gs → ∃(𝔭 : Ideal (_M (Fin k) F)) (_ : 𝔭.IsPrime),(∀ f∈gs,f ∈ 𝔭)∧(∀ pq∈S,¬∃ y:_F (_M (Fin k) F ⧸ 𝔭),y^pq.1=(pq.2:_F (_M (Fin k) F ⧸ 𝔭)))) fun J ih gs hJ hng => ?_
 have h2:J ≠ ⊤ := fun h8=>hng <| by
  have h1:(1:_M (Fin k) F)∈(Ideal.span {f | f∈gs}).radical:=by
    rw[← hJ,h8];trivial
  obtain⟨m,hm⟩:=h1
  rw[one_pow] at hm;exact br.one_mem hm
 have h0 : ∀ a:_M (Fin k) F,a∉J→
    J<(Ideal.span {f | f∈a::gs}).radical:=fun a ha=>by
  have hi:J≤(Ideal.span {f | f∈a::gs}).radical:=by
    rw[hJ];exact Ideal.radical_mono (Ideal.span_mono fun f hf=>mem_cons_of_mem a hf)
  refine lt_of_le_of_ne hi fun hw=>ha ?_
  rw[hw];exact Ideal.le_radical (Ideal.subset_span (mem_cons_self ..))
 by_cases hk:J.IsPrime
 ·
  by_cases hb : ∃ pq∈S,∃ y:_F (_M (Fin k) F⧸J),y^pq.1=(pq.2:_F (_M (Fin k) F⧸J))
  · obtain⟨⟨p,q⟩,hS,y,hy⟩:=hb
    obtain⟨uQ,vQ,hj,rfl⟩:=IsFractionRing.div_surjective (A:=_M (Fin k) F⧸J) y
    obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective uQ
    obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective vQ
    have ho:Ideal.Quotient.mk J v≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hj
    have hx:v∉J:=fun h=>ho (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hu:_g (_M (Fin k) F⧸J)
      (_F (_M (Fin k) F⧸J)) (Ideal.Quotient.mk J v)≠0:=
     (map_ne_zero_iff _ (_q _ _)).mpr ho
    have h7:(_g _ (_F (_M (Fin k) F⧸J))
      (Ideal.Quotient.mk J u))^p=(q:_)*
      (_g _ (_F (_M (Fin k) F⧸J))
       (Ideal.Quotient.mk J v))^p:=by
     rw[div_pow,div_eq_iff (pow_ne_zero p hu)] at hy;exact hy
    have hc:Ideal.Quotient.mk J (u^p-MvPolynomial.C (q:F)*v^p)=0:=by
     apply _q (_M (Fin k) F⧸J)
      (_F (_M (Fin k) F⧸J))
     simp only[map_zero,map_sub,map_pow,map_mul]
     have ht:_g _ (_F (_M (Fin k) F⧸J))
       (Ideal.Quotient.mk J (MvPolynomial.C (q:F)))=(q:_):=by
      simp
     rw[ht,h7,sub_self]
    have h4:u^p-MvPolynomial.C (q:F)*v^p∈J:=Ideal.Quotient.eq_zero_iff_mem.mp hc
    rw[hJ] at h4
    obtain⟨m,hm⟩:=h4
    have h6:(u^p-MvPolynomial.C (q:F)*v^p)^(m+1)∈Ideal.span {f | f∈gs}:=by
     rw[pow_succ];exact Ideal.mul_mem_right _ _ hm
    have h3 : ¬br F S k (v::gs):=fun hr=>hng (br.root p q u v m hS h6 hr)
    obtain⟨𝔭,h𝔭,hm',hq⟩:=ih _ (h0 v hx) (v::gs) rfl h3
    exact⟨𝔭,h𝔭,fun f hf=>hm' f (mem_cons_of_mem _ hf),hq⟩
  · exact⟨J,hk,fun f hf=>by rw[hJ];exact Ideal.le_radical (Ideal.subset_span hf),fun pq hS hp=>hb ⟨pq,hS,hp⟩⟩
 ·
  have hp : ∃ g h:_M (Fin k) F,g*h∈J∧g∉J∧h∉J:=by
    by_contra h9
    exact hk ⟨h2,fun {g h} hA=>by
     by_contra hs
     exact h9 ⟨g,h,hA,fun hg=>hs (Or.inl hg),fun hh=>hs (Or.inr hh)⟩⟩
  obtain⟨g,h,hA,hg,hh⟩:=hp
  rw[hJ] at hA
  obtain⟨m,hm⟩:=hA
  have h6:(g*h)^(m+1)∈Ideal.span {f | f∈gs}:=by
    rw[pow_succ];exact Ideal.mul_mem_right _ _ hm
  have hd : ¬br F S k (g::gs) ∨ ¬br F S k (h::gs):=by
    by_contra h5
    have hl:br F S k (g::gs):=not_not.mp fun hn=>h5 (Or.inl hn)
    have he:br F S k (h::gs):=not_not.mp fun hn=>h5 (Or.inr hn)
    exact hng (br.split g h m h6 hl he)
  rcases hd with hng' | hnh'
  · obtain⟨𝔭,h𝔭,hm',hq⟩:=ih _ (h0 g hg) (g::gs) rfl hng'
    exact⟨𝔭,h𝔭,fun f hf=>hm' f (mem_cons_of_mem _ hf),hq⟩
  · obtain⟨𝔭,h𝔭,hm',hq⟩:=ih _ (h0 h hh) (h::gs) rfl hnh'
    exact⟨𝔭,h𝔭,fun f hf=>hm' f (mem_cons_of_mem _ hf),hq⟩
private lemma bv{F:Type}[Field F] [Algebra ℚ F]{d n:ℕ} (b:Module.Basis (Fin n) ℚ F) (he:_M (Fin d) ℚ →+* _M (Fin d) F)
  (hf:he=MvPolynomial.map (_g ℚ F))
  (decomp:_M (Fin d) F → Fin n→_M (Fin d) ℚ)
  (h2 : ∀ g,g = ∑ l:Fin n,MvPolynomial.C (b l)*he (decomp g l))
  (kqToKF:_F (_M (Fin d) ℚ) →+* _F (_M (Fin d) F))
  (h5:kqToKF.comp (_g (_M (Fin d) ℚ) (_F (_M (Fin d) ℚ)))= (_g (_M (Fin d) F) (_F (_M (Fin d) F))).comp he) :
  let hh:F →+* _F (_M (Fin d) F):= (_g (_M (Fin d) F) (_F (_M (Fin d) F))).comp MvPolynomial.C
  ∃ bKF : @Module.Basis (Fin n) (_F (_M (Fin d) ℚ)) (_F (_M (Fin d) F)) _ _ kqToKF.toAlgebra.toModule, ∀ l,bKF l=hh (b l):=by
 subst hf
 set AQ:=_M (Fin d) ℚ
 set AF:=_M (Fin d) F
 let he:AQ →+* AF:=MvPolynomial.map (_g ℚ F)
 set KQ:=_F AQ
 set KF:=_F AF
 let _:Algebra KQ KF:=kqToKF.toAlgebra
 let hh:F →+* KF:=(_g AF KF).comp MvPolynomial.C
 have hw:LinearIndependent KQ (fun l:Fin n=>hh (b l)):=by
  rw[Fintype.linearIndependent_iff]
  intro x hx
  obtain⟨⟨d₀,hd₀⟩,hmul⟩:=
   IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors AQ)
     (univ.image x)
  have h8:_g AQ KQ d₀≠0:=
   (map_ne_zero_iff _ (_q AQ KQ)).mpr
     (mem_nonZeroDivisors_iff_ne_zero.mp hd₀)
  have ha : ∀ l:Fin n,∃ a:AQ,_g AQ KQ a=_g AQ KQ d₀*x l:=fun l=>by
   obtain⟨a,ha⟩:=hmul (x l) (Finset.mem_image_of_mem x (mem_univ l))
   exact⟨a,by simpa [Algebra.smul_def] using ha⟩
  choose af haf using ha
  have ht : ∑ l:Fin n,MvPolynomial.C (b l)*he (af l)=0:=by
   apply _q AF KF
   rw[map_zero,map_sum]
   have h1:_g KQ KF (_g AQ KQ d₀)*(∑ l:Fin n,x l • hh (b l))=0:=by
     rw[hx,mul_zero]
   rw[← h1,mul_sum];refine sum_congr rfl fun l _ => ?_
   change _g AF KF (MvPolynomial.C (b l)*he (af l))=kqToKF (_g AQ KQ d₀)*(kqToKF (x l)*hh (b l))
   rw[← mul_assoc,← map_mul kqToKF,← haf l,← comp_apply kqToKF,h5,comp_apply,map_mul,mul_comm];rfl
  intro l
  have hp:af l=0:=by
   ext s
   have hc:=congr_arg (MvPolynomial.coeff s) ht
   rw[MvPolynomial.coeff_zero,MvPolynomial.coeff_sum] at hc
   have hn : ∑ i:Fin n,(af i).coeff s • b i=0:=by
     rw[← hc];refine sum_congr rfl fun i _ => ?_;rw[MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,Algebra.smul_def,mul_comm]
   exact (Fintype.linearIndependent_iff.mp b.linearIndependent _ hn) l
  have h0:=haf l
  rw[hp,map_zero] at h0;exact (mul_eq_zero.mp h0.symm).resolve_left h8
 have hj:Submodule.span KQ (Set.range fun l:Fin n=>hh (b l)) = ⊤ :=by
  let A₁:Subalgebra KQ KF:=Algebra.adjoin KQ (Set.range hh)
  have hb : ∀ z∈A₁,z∈Submodule.span KQ (Set.range fun l:Fin n=>hh (b l)):=by
   intro z hz
   refine Algebra.adjoin_induction
     (fun z ⟨y,hy⟩=>by
      rw[← hy,← b.sum_repr y,map_sum];refine Submodule.sum_mem _ fun l _ => ?_
      rw[Algebra.smul_def,map_mul]
      have hq:hh (_g ℚ F (b.repr y l))=
        _g KQ KF (_g AQ KQ (MvPolynomial.C (b.repr y l))):=by
       change (_g AF KF) (MvPolynomial.C (_g ℚ F _))=kqToKF (_g AQ KQ (MvPolynomial.C _))
       rw[← comp_apply kqToKF,h5,comp_apply];exact congr_arg (_g AF KF) (MvPolynomial.map_C (_g ℚ F) _).symm
      rw[hq,← Algebra.smul_def];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,rfl⟩))
     (fun c=>by
      have h1:(1:F) = ∑ l:Fin n,b.repr 1 l • b l:=(b.sum_repr 1).symm
      have hs:_g KQ KF c=c • hh 1:=by
       rw[map_one,Algebra.smul_def,mul_one]
      rw[hs,h1,map_sum,Finset.smul_sum];refine Submodule.sum_mem _ fun l _ => ?_
      rw[Algebra.smul_def (b.repr 1 l),map_mul]
      have hq:hh (_g ℚ F (b.repr 1 l))=
        _g KQ KF (_g AQ KQ (MvPolynomial.C (b.repr 1 l))):=by
       change (_g AF KF) (MvPolynomial.C (_g ℚ F _))=kqToKF (_g AQ KQ (MvPolynomial.C _))
       rw[← comp_apply kqToKF,h5,comp_apply];exact congr_arg (_g AF KF) (MvPolynomial.map_C (_g ℚ F) _).symm
      rw[hq,← Algebra.smul_def,smul_smul];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,rfl⟩))
     (fun _ _ _ _=>Submodule.add_mem _)
     (fun u v _ _ hu hv=>by
      refine Submodule.span_induction
       (fun _ ⟨l₁,hl₁⟩=>by
        rw[← hl₁]
        refine Submodule.span_induction
         (fun _ ⟨l₂,hl₂⟩=>by
          rw[← hl₂,← map_mul,← b.sum_repr (b l₁*b l₂),map_sum];refine Submodule.sum_mem _ fun l _ => ?_
          rw[Algebra.smul_def ((b.repr _) l),map_mul]
          set c₀:ℚ:=b.repr (b l₁*b l₂) l
          have hq:hh (_g ℚ F c₀)=
            _g KQ KF (_g AQ KQ (MvPolynomial.C c₀)):=by
           change (_g AF KF) (MvPolynomial.C (_g ℚ F c₀))=kqToKF (_g AQ KQ (MvPolynomial.C c₀))
           rw[← comp_apply kqToKF,h5,comp_apply];exact congr_arg (_g AF KF) (MvPolynomial.map_C (_g ℚ F) c₀).symm
          rw[hq,← Algebra.smul_def];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,rfl⟩))
         (by simp)
         (fun x y _ _ hx hy=>by rw[mul_add];exact Submodule.add_mem _ hx hy)
         (fun c x _ hx=>by rw[mul_smul_comm];exact Submodule.smul_mem _ c hx) hv)
       (by simp)
       (fun x y _ _ hx hy=>by rw[add_mul];exact Submodule.add_mem _ hx hy)
       (fun c x _ hx=>by rw[smul_mul_assoc];exact Submodule.smul_mem _ c hx) hu)
     hz
  have hd : ∀ g:AF,_g AF KF g∈A₁:=fun g=>by
   rw[h2 g,map_sum];refine A₁.sum_mem fun l _ => ?_
   rw[map_mul]
   have hk:hh (b l)∈A₁:=Algebra.subset_adjoin ⟨b l,rfl⟩
   refine A₁.mul_mem hk ?_
   have h1 : ∀ u:AQ,_g AF KF (MvPolynomial.map (_g ℚ F) u)=
      _g KQ KF (_g AQ KQ u):=fun u=>
     (congr_arg (fun φ : AQ →+* KF => φ u) h5).symm
   rw[h1];exact A₁.algebraMap_mem _
  have h7:_V KQ A₁:=by
   have hm:Subalgebra.toSubmodule A₁≤
      Submodule.span KQ (Set.range fun l:Fin n=>hh (b l)):=hb
   have:_V KQ (Submodule.span KQ (Set.range fun l:Fin n=>hh (b l))):=FiniteDimensional.span_of_finite KQ (Set.finite_range _)
   exact Submodule.finiteDimensional_of_le hm
  rw[eq_top_iff]
  intro z _
  obtain⟨u,v,hv,rfl⟩:=IsFractionRing.div_surjective (A:=AF) z
  have hi:(⟨_g AF KF v,hd v⟩:A₁)≠0:=fun h=>
   mem_nonZeroDivisors_iff_ne_zero.mp hv
     (_q AF KF (by simpa using congr_arg Subtype.val h))
  let hl:A₁ →ₗ[KQ] A₁:=
   { toFun:=fun w=>⟨_g AF KF v,hd v⟩*w
     map_add':=fun x y=>mul_add _ x y
     map_smul':=fun c x=>mul_smul_comm c _ x }
  have h3:Function.Injective hl:=fun x y h=>mul_left_cancel₀ hi h
  obtain⟨ho,hg⟩:=(LinearMap.injective_iff_surjective.mp h3) 1
  have h4:ho.1=(_g AF KF v)⁻¹ :=by
   have h1:_g AF KF v*ho.1=1:=congr_arg Subtype.val hg
   have hr:_g AF KF v≠0:=fun h=>hi (_s h)
   exact mul_left_cancel₀ hr (h1.trans (mul_inv_cancel₀ hr).symm)
  rw[div_eq_mul_inv,← h4];exact hb _ (A₁.mul_mem (hd u) ho.2)
 obtain⟨bKF,hbKF_eq⟩ : ∃ bKF:Module.Basis (Fin n) KQ KF,∀ l,bKF l=hh (b l):=⟨Module.Basis.mk hw hj.ge,fun l=>by simp⟩
 have h6:_V KQ KF:=Module.Finite.of_basis bKF
 have h9:Module.finrank KQ KF=n:=by rw[Module.finrank_eq_card_basis bKF,Fintype.card_fin]
 exact⟨bKF,hbKF_eq⟩
private lemma bw{K₀ K₁ E:Type*}[Field K₀] [Field K₁] [Field E] [Algebra K₀ K₁] [Algebra K₁ E]{n D:ℕ}
  (b₁:Module.Basis (Fin n) K₀ K₁)(b₂:Module.Basis (Fin D) K₁ E) :
  let _:Algebra K₀ E:=((_g K₁ E).comp (_g K₀ K₁)).toAlgebra
  _V K₀ E∧ @Module.finrank K₀ E _ _ ((_g K₁ E).comp (_g K₀ K₁)).toAlgebra.toModule= n*D:=by
 let _:Algebra K₀ E:=((_g K₁ E).comp (_g K₀ K₁)).toAlgebra
 let v:Fin n × Fin D → E:=fun p=>_g K₁ E (b₁ p.1)*b₂ p.2
 have h0 : ∀(c:K₀) (x:K₁) (y:E),c • (_g K₁ E x*y)=_g K₁ E (c • x)*y:=fun c x y=>by
  have h1:c • (_g K₁ E x*y)=_g K₁ E (_g K₀ K₁ c)*(_g K₁ E x*y):=rfl
  rw[h1,Algebra.smul_def,map_mul,mul_assoc]
 have h3:LinearIndependent K₀ v:=by
  rw[Fintype.linearIndependent_iff];intro g hg;rw[Fintype.sum_prod_type] at hg
  have hg' : ∑ j:Fin D,(∑ l:Fin n,g (l,j) • b₁ l) • b₂ j=0:=by
   rw[← hg,Finset.sum_comm];refine sum_congr rfl fun j _ => ?_
   rw[Algebra.smul_def,map_sum,sum_mul];exact sum_congr rfl fun l _=>(h0 (g (l,j)) (b₁ l) (b₂ j)).symm
  have hj:=Fintype.linearIndependent_iff.mp b₂.linearIndependent _ hg'
  exact fun ⟨l,j⟩=>Fintype.linearIndependent_iff.mp b₁.linearIndependent _ (hj j) l
 have h2 : ⊤ ≤ Submodule.span K₀ (Set.range v):=fun z _=>by
  rw[← b₂.sum_repr z];refine Submodule.sum_mem _ fun j _ => ?_
  rw[← b₁.sum_repr (b₂.repr z j),Algebra.smul_def,map_sum,sum_mul];refine Submodule.sum_mem _ fun l _ => ?_
  rw[← h0];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l,j),rfl⟩)
 let bE:=Module.Basis.mk h3 h2
 refine⟨Module.Finite.of_basis bE,?_⟩
 rw[Module.finrank_eq_card_basis bE,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
private lemma bz{F:Type}[Field F] [Algebra ℚ F] [_V ℚ F] [CharZero F]
   {Ω : Type}[Field Ω] [Algebra ℚ Ω] [Algebra F Ω] [IsScalarTower ℚ F Ω] [IsAlgClosed Ω]
   {D:ℕ}(ho:1 ≤ D)
   {Pc:F[X]}(h4:Pc.Monic)(h2:Pc.natDegree=D)
   {Qc:ℚ[X]}(h3:Qc.Monic)(h5:Qc.natDegree=Module.finrank ℚ F*D)
   (h6:Irreducible Qc)(Lc:ℚ)(a:ℕ)(θ : F)
   (hb : ∀(β : Ω),(Pc.map (_g F Ω)).eval β = 0→ aeval (_g ℚ Ω Lc* (β + (a : Ω)*_g F Ω θ)) Qc=0) :
   Irreducible Pc:=by
 set n:=Module.finrank ℚ F
 have hn:1 ≤ n:=Module.finrank_pos
 obtain⟨g,h8,ha⟩:=exists_irreducible_of_degree_pos
   (by rw[degree_eq_natDegree h4.ne_zero,h2];exact_mod_cast ho)
 obtain⟨β,hβ⟩:=IsAlgClosed.exists_root (g.map (_g F Ω))
   (by rw[Polynomial.degree_map];exact ne_of_gt h8.degree_pos)
 have hPc_β : (Pc.map (_g F Ω)).eval β = 0:=by
   obtain⟨H,hH⟩:=ha
   rw[hH,Polynomial.map_mul,eval_mul,hβ,zero_mul]
 set γ₀ : Ω := _g ℚ Ω Lc*(β + (a : Ω)*_g F Ω θ)
 have hQc_γ : aeval γ₀ Qc=0:=hb β hPc_β
 have hγ_int:IsIntegral ℚ γ₀:=⟨Qc,h3,hQc_γ⟩
 have hmin_γ : minpoly ℚ γ₀=Qc:=(minpoly.eq_of_irreducible_of_monic h6 hQc_γ h3).symm
 have hβ_int:IsIntegral F β := ⟨Pc,h4,by rwa[← eval_map]⟩
 have hmin_β_deg:(minpoly F β).natDegree=g.natDegree:=by
   have ht:aeval β g=0:=by rw[aeval_def,← eval_map];exact hβ
   obtain⟨u,hu⟩:=minpoly.dvd F β ht
   have hs:IsUnit u:=(h8.isUnit_or_isUnit hu).resolve_left (minpoly.irreducible hβ_int).not_isUnit
   rw[hu,natDegree_mul (minpoly.ne_zero hβ_int) hs.ne_zero,Polynomial.natDegree_eq_zero_of_isUnit hs,add_zero]
 set Fβ := adjoin F ({β}:Set Ω)
 have _:_V F Fβ := adjoin.finiteDimensional hβ_int
 have _:_V ℚ Fβ := Module.Finite.trans F Fβ
 have hrk_Fβ : Module.finrank ℚ Fβ = n*g.natDegree:=by
   rw[← Module.finrank_mul_finrank ℚ F Fβ,adjoin.finrank hβ_int,hmin_β_deg]
 have hγ_in : γ₀∈Fβ := Fβ.mul_mem
   (by rw[algebraMap_apply ℚ F Ω];exact Fβ.algebraMap_mem _)
   (Fβ.add_mem (IntermediateField.mem_adjoin_simple_self F β) (Fβ.mul_mem (Fβ.natCast_mem a) (Fβ.algebraMap_mem θ)))
 have _:Fact (Irreducible Qc):=⟨h6⟩
 let emb:AdjoinRoot Qc →+* Fβ :=
   lift (_g ℚ Fβ) ⟨γ₀,hγ_in⟩ (_s (by
     have h1:eval₂ (_g ℚ Ω) γ₀ Qc=0:=hQc_γ
     have hh:=Polynomial.hom_eval₂ Qc (_g ℚ Fβ) Fβ.val.toRingHom ⟨γ₀,hγ_in⟩
     change Fβ.val.toRingHom _=(0 : Ω);rw[hh,← h1]
     exact congr_arg₂ (fun f x=>eval₂ f x Qc)
      (_h fun q=>(eq_ratCast _ q).trans (eq_ratCast _ q).symm) rfl))
 let hi:AdjoinRoot Qc →ₗ[ℚ] Fβ :=
   { toFun:=emb
     map_add':=emb.map_add
     map_smul':=fun q z=>by
      rw[Algebra.smul_def,RingHom.id_apply,map_mul];refine (congr_arg (· * emb z) (AdjoinRoot.lift_of _)).trans (_s ?_)
      change (_g ℚ Fβ q).1*(emb z).1=q • (emb z).1
      rw[Algebra.smul_def];congr 1;exact (eq_ratCast (Fβ.val.toRingHom.comp (_g ℚ Fβ)) q).trans (eq_ratCast _ q).symm }
 have hj:n*D ≤ n*g.natDegree:=by
   have h1:=LinearMap.finrank_le_finrank_of_injective (f:=hi) emb.injective
   let hm:=powerBasis h6.ne_zero
   have hv:hm.dim=Qc.natDegree:=powerBasis_dim h6.ne_zero
   rw[hm.finrank,hv,h5,hrk_Fβ] at h1;exact h1
 obtain⟨H,hH⟩:=ha
 have hk:H≠0:=right_ne_zero_of_mul (hH▸h4.ne_zero)
 have h7:D=g.natDegree+H.natDegree:=by
   rw[← h2,hH,natDegree_mul h8.ne_zero hk]
 have h9:D ≤ g.natDegree:=Nat.le_of_mul_le_mul_left hj hn
 have hf:H.natDegree=0:=by omega
 refine⟨not_isUnit_of_natDegree_pos Pc (by omega),fun u v huv => ?_⟩
 have hr:u≠0:=left_ne_zero_of_mul (huv▸h4.ne_zero)
 have hl:v≠0:=right_ne_zero_of_mul (huv▸h4.ne_zero)
 have hg:D=u.natDegree+v.natDegree:=by
   rw[← h2,huv,natDegree_mul hr hl]
 have hp:g∣u*v:=huv▸⟨H,hH⟩
 have h0 : ∀{q:F[X]},q≠0 → q.natDegree=0 → IsUnit q:=fun {q} hq hqd=>by
   rw[eq_C_of_natDegree_eq_zero hqd];exact isUnit_C.mpr (IsUnit.mk0 _ fun hc=>hq ((eq_C_of_natDegree_eq_zero hqd).trans (by rw[hc,C_0])))
 rcases h8.prime.dvd_or_dvd hp with hgu | hgv
 · have he:g.natDegree ≤ u.natDegree:=_w hgu hr
   exact Or.inr (h0 hl (by omega))
 · have hd:g.natDegree ≤ v.natDegree:=_w hgv hl
   exact Or.inl (h0 hr (by omega))
private lemma bA(F:Type)[Field F] [CharZero F] [_V ℚ F] (d:ℕ)(Ps:List (_M (Fin d) F)[X])
  (Hh : ∀ P∈Ps,P.Monic∧Irreducible (P.map (_g (_M (Fin d) F) (_F (_M (Fin d) F)))))
  (Δ : _M (Fin d) F)(hΔ : Δ ≠ 0) :
  ∃ c:Fin d→ℤ, _v (fun i=>_g ℚ F (c i:ℚ)) Δ ≠ 0∧ ∀ P∈Ps, Irreducible (P.map (_v (fun i=>_g ℚ F (c i:ℚ)))):=by
 have:CharZero F:=charZero_of_injective_algebraMap (_g ℚ F).injective
 set n:=Module.finrank ℚ F
 have hn:1 ≤ n:=Module.finrank_pos
 let b:Module.Basis (Fin n) ℚ F:=Module.finBasis ℚ F
 set AQ:=_M (Fin d) ℚ
 set KQ:=_F AQ
 set AF:=_M (Fin d) F
 set KF:=_F AF
 let hG:AQ →+* AF:=MvPolynomial.map (_g ℚ F)
 have hr:Function.Injective hG:=MvPolynomial.map_injective _ (_g ℚ F).injective
 let hB:KQ →+* KF:=
  IsLocalization.lift (M:=nonZeroDivisors AQ)
    (g:=(_g AF KF).comp hG) fun ⟨a,ha⟩=>
     Ne.isUnit ((map_ne_zero_iff _ (_q AF KF)).mpr ((map_ne_zero_iff _ hr).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha)))
 have h7:hB.comp (_g AQ KQ)=(_g AF KF).comp hG:=by
  exact _h fun a=>IsLocalization.lift_eq (M:=nonZeroDivisors AQ) _ a
 let hv:AF → Fin n → AQ:=fun g l=> ∑ s∈g.support,_n s (b.repr (g.coeff s) l)
 have h2 : ∀ g:AF,g = ∑ l:Fin n,MvPolynomial.C (b l)*hG (hv g l):=fun g=>by
  ext s
  rw[MvPolynomial.coeff_sum]
  have hS : ∀ l:Fin n,MvPolynomial.coeff s (MvPolynomial.C (b l)*hG (hv g l))=
     b l*_g ℚ F (∑ t∈g.support,if t=s then b.repr (g.coeff t) l else 0):=fun l=>by
    rw[MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,MvPolynomial.coeff_sum];simp_rw[MvPolynomial.coeff_monomial]
  simp_rw[hS]
  by_cases hs:s∈g.support
  · have h1 : ∀ l:Fin n,(∑ t∈g.support,if t=s then b.repr (g.coeff t) l else 0)=b.repr (g.coeff s) l:=
     fun l=>(sum_eq_single s (fun t _ hts=>if_neg hts) (fun h=>(h hs).elim)).trans (if_pos rfl)
    simp_rw[h1,mul_comm (b _),← Algebra.smul_def];exact (b.sum_repr (g.coeff s)).symm
  · have h0:g.coeff s=0:=MvPolynomial.notMem_support_iff.mp hs
    rw[h0,sum_eq_zero fun l _=>by
     rw[sum_eq_zero fun t ht=>if_neg (fun h:t=s=>hs (h▸ht)),map_zero,mul_zero] ]
 have h3 : ∀ g:AF,g≠0 → ∃ d₀:AQ,d₀≠0∧
    ∀ c:Fin d→ℤ,_v (fun i=>(c i:ℚ)) d₀≠0→_v (fun i=>_g ℚ F (c i:ℚ)) g≠0:=fun g hg=>by
  have Hc : ∃ l:Fin n,hv g l≠0:=by
    by_contra hZ
    apply hg;rw[h2 g]
    exact sum_eq_zero fun l _=>by
     have h0:hv g l=0:=not_ne_iff.mp fun h=>hZ ⟨l,h⟩
     rw[h0,map_zero,mul_zero]
  obtain⟨l₀,Hm⟩:=Hc
  refine⟨hv g l₀,Hm,fun c hc h0=>hc ?_⟩
  have He:=congr_arg (_v (fun i=>_g ℚ F (c i:ℚ))) (h2 g)
  rw[h0,map_sum] at He
  have H1 : ∑ l:Fin n,_v (fun i=>(c i:ℚ)) (hv g l) • b l=0:=by
    rw[He];refine sum_congr rfl fun l _ => ?_;rw[map_mul,MvPolynomial.eval_C,Algebra.smul_def,mul_comm];congr 1
    let φ₁:AQ →+* F:=(_g ℚ F).comp (_v fun i=>(c i:ℚ))
    let φ₂:AQ →+* F:=(_v fun i=>_g ℚ F (c i:ℚ)).comp hG
    have hφ : φ₁ = φ₂:=MvPolynomial.ringHom_ext (fun q=>by simp[φ₁,φ₂,hG]) (fun i=>by simp[φ₁,φ₂,hG])
    exact RingHom.congr_fun hφ (hv g l)
  exact (Fintype.linearIndependent_iff.mp b.linearIndependent _ H1) l₀
 let _:Algebra KQ KF:=hB.toAlgebra
 have:CharZero KQ:=charZero_of_injective_algebraMap (_q AQ KQ)
 let hJ:F →+* KF:=(_g AF KF).comp MvPolynomial.C
 obtain⟨H9,hl⟩:=bv b hG rfl hv h2 hB h7
 have h9:_V KQ KF:=Module.Finite.of_basis H9
 have hC:Module.finrank KQ KF=n:=by rw[Module.finrank_eq_card_basis H9,Fintype.card_fin]
 obtain⟨θ,hθ⟩:=Field.exists_primitive_element ℚ F
 have hθ_KF : ∀ z:KF,z∈adjoin KQ ({hJ θ}:Set KF):=by
  set Eθ := adjoin KQ ({hJ θ}:Set KF)
  have hM : ∀ x:F,hJ x∈Eθ := fun x=>by
    have hx:x∈adjoin ℚ ({θ}:Set F):=by rw[hθ];trivial
    let Lθ : IntermediateField ℚ F:=
       { carrier:={w:F | hJ w∈Eθ}
         mul_mem':=fun ha hb=>by change hJ _∈Eθ;rw[map_mul];exact Eθ.mul_mem ha hb
         add_mem':=fun ha hb=>by change hJ _∈Eθ;rw[map_add];exact Eθ.add_mem ha hb
         zero_mem':=by change hJ 0∈Eθ;rw[map_zero];exact Eθ.zero_mem
         one_mem':=by change hJ 1∈Eθ;rw[map_one];exact Eθ.one_mem
         inv_mem':=fun {w} hw=>by change hJ w⁻¹ ∈ Eθ;rw[map_inv₀];exact Eθ.inv_mem hw
         algebraMap_mem':=fun q=>by
          change hJ (_g ℚ F q)∈Eθ
          have:hJ (_g ℚ F q)=
            _g KQ KF (_g AQ KQ (MvPolynomial.C q)):=by
           change (_g AF KF) (MvPolynomial.C (_g ℚ F _))=hB (_g AQ KQ (MvPolynomial.C _));rw[← comp_apply hB,h7,comp_apply];exact congr_arg (_g AF KF) (MvPolynomial.map_C (_g ℚ F) _).symm
          rw[this];exact Eθ.algebraMap_mem _ }
    have H3:adjoin ℚ ({θ}:Set F) ≤ Lθ := adjoin_le_iff.mpr fun w hw=>by
       rw[mem_singleton_iff.mp hw];exact IntermediateField.mem_adjoin_simple_self KQ (hJ θ)
    exact H3 hx
  intro z
  rw[← H9.sum_repr z];refine Eθ.sum_mem fun l _ => ?_
  rw[Algebra.smul_def];exact Eθ.mul_mem (Eθ.algebraMap_mem _) (by rw[hl l];exact hM (b l))
 have hV : ∀ P:AF[X],P.Monic∧Irreducible (P.map (_g AF KF))→
    ∃(Q:AQ[X]) (dP:AQ),dP≠0∧Q.Monic∧Irreducible (Q.map (_g AQ KQ))∧
     ∀ c:Fin d→ℤ,_v (fun i=>(c i:ℚ)) dP≠0→
       Irreducible (Q.map (_v (fun i=>(c i:ℚ))))→
       Irreducible (P.map (_v (fun i=>_g ℚ F (c i:ℚ)))):=by
  rintro P ⟨hPmon,hPirr⟩
  set PK:=P.map (_g AF KF)
  set D:=P.natDegree
  have hh:PK.Monic:=hPmon.map _
  have hf:PK.natDegree=D:=hPmon.natDegree_map _
  have Hg:1 ≤ D:=by
    by_contra h0
    have Hk:PK.natDegree=0:=by omega
    rw[eq_one_of_monic_natDegree_zero hh Hk] at hPirr;exact not_irreducible_one hPirr
  have:Fact (Irreducible PK):=⟨hPirr⟩
  set E:=AdjoinRoot PK
  let H4:PowerBasis KF E:=powerBasis hh.ne_zero
  have hI:H4.dim=D:=(powerBasis_dim hh.ne_zero).trans hf
  let _:Algebra KQ E:=((_g KF E).comp hB).toAlgebra
  have hF : ∃ b₂:Module.Basis (Fin D) KF E,True:=⟨H4.basis.reindex (finCongr hI),trivial⟩
  obtain⟨b₂,_⟩:=hF
  obtain⟨h5,hO⟩:=bw H9 b₂
  set y:E:=root PK
  set θE:E:=_g KF E (hJ θ)
  obtain⟨a,hy,hθ_mem⟩:=bm (K:=KQ) (L:=E) y θE
    (Algebra.IsIntegral.isIntegral y) (Algebra.IsIntegral.isIntegral θE)
  set γ : E:=y+(a:E) * θE
  have hγ_top:adjoin KQ ({γ}:Set E) = ⊤ :=by
    rw[eq_top_iff]
    intro z _
    set Eγ := adjoin KQ ({γ}:Set E)
    have hH : ∀ w:KF,_g KF E w∈Eγ := fun w=>by
     have hw:=hθ_KF w
     let hR:KF →ₐ[KQ] E:={ _g KF E with commutes':=fun _=>rfl }
     have H6:adjoin KQ ({hJ θ}:Set KF) ≤ Eγ.comap hR:=
       adjoin_le_iff.mpr fun u hu=>by
         rw[mem_singleton_iff.mp hu];exact hθ_mem
     exact H6 hw
    obtain⟨q,rfl⟩:=AdjoinRoot.mk_surjective z
    rw[q.as_sum_range,map_sum];refine Eγ.sum_mem fun j _ => ?_
    rw[← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,mk_C];exact Eγ.mul_mem (hH _) (pow_mem hy j)
  set Q₀:KQ[X]:=minpoly KQ γ
  have hi:Q₀.Monic:=minpoly.monic (Algebra.IsIntegral.isIntegral γ)
  have ho:Irreducible Q₀:=minpoly.irreducible (Algebra.IsIntegral.isIntegral γ)
  have hm:Q₀.natDegree=n*D:=by
    have hY:Module.finrank KQ (adjoin KQ ({γ}:Set E))=
       Module.finrank KQ E:=
     ((IntermediateField.equivOfEq hγ_top).trans IntermediateField.topEquiv).toLinearEquiv.finrank_eq
    rw[← adjoin.finrank (Algebra.IsIntegral.isIntegral γ),hY,hO]
  obtain⟨L,hL,Q,hT,hN,Ha,h4⟩:=aS Q₀ hi
  have hQ:Irreducible (Q.map (_g AQ KQ)):=h4.mp ho
  rw[hm] at hN
  let R_AF:AF[X]:=(Q.map hG).comp
    (C (hG L)*(X+C ((a:AF)*MvPolynomial.C θ)))
  have hz:PK∣R_AF.map (_g AF KF):=by
    rw[← mk_eq_zero]
    have hE:AdjoinRoot.mk PK (R_AF.map (_g AF KF))=
       eval₂ ((_g KF E).comp ((_g AF KF).comp hG))
         (_g KF E (_g AF KF (hG L))*(y+(a:E) * θE)) Q:=by
     simp only[R_AF,map_comp,Polynomial.map_map];rw[← aeval_eq,Polynomial.aeval_comp,aeval_def,eval₂_map];congr 1
     simp only[Polynomial.map_mul,Polynomial.map_add,map_C,map_X,Polynomial.map_natCast,map_mul,map_add,map_natCast,aeval_C,aeval_X];rfl
    rw[hE];rw[← h7,eval₂_eq_sum_range,hN]
    have hW : ∑ j∈range (n*D+1),((_g KF E).comp (hB.comp (_g AQ KQ))) (Q.coeff j)*
         (_g KF E (hB (_g AQ KQ L)) * γ)^j=
       (_g KQ E (_g AQ KQ L))^(n*D)*(aeval γ Q₀):=by
     rw[aeval_def,eval₂_eq_sum_range,hm,mul_sum];refine sum_congr rfl fun j hj => ?_
     have H5:j ≤ n*D:=by have:=mem_range.mp hj;omega
     change _g KQ E (_g AQ KQ (Q.coeff j))*(_g KQ E (_g AQ KQ L) * γ)^j=_
     rw[Ha j,hm,map_mul,map_pow,mul_pow]
     have hp:_g KQ E (_g AQ KQ L)^(n*D-j)*
         _g KQ E (_g AQ KQ L)^j=
         _g KQ E (_g AQ KQ L)^(n*D):=by
       rw[← pow_add];exact congr_arg _ (by omega)
     calc
       _=(_g KQ E (_g AQ KQ L)^(n*D-j)*_g KQ E (_g AQ KQ L)^j)*
          (_g KQ E (Q₀.coeff j) * γ ^ j):=by ring
       _=_:=by rw[hp]
    have hK:_g AF KF (hG L)=hB (_g AQ KQ L):=(congr_arg (fun φ : AQ →+* KF => φ L) h7).symm
    rw[hK];exact hW.trans (by rw[minpoly.aeval KQ γ,mul_zero])
  obtain⟨U,hU⟩:=hz
  obtain⟨w,hw,U₀,Hl⟩:=aN U
  have hA:C w*R_AF=P*U₀:=by
    apply Polynomial.map_injective _ (_q AF KF)
    rw[Polynomial.map_mul,Polynomial.map_mul,map_C,hU,Hl];dsimp only[PK];ring
  obtain⟨dw,Hd,h8⟩:=h3 w hw
  refine⟨Q,L*dw,mul_ne_zero hL Hd,hT,hQ,fun c hcd hQc_irr => ?_⟩
  rw[map_mul] at hcd
  have Hn:_v (fun i=>(c i:ℚ)) L≠0:=left_ne_zero_of_mul hcd
  have Hs:_v (fun i=>_g ℚ F (c i:ℚ)) w≠0:=h8 c (right_ne_zero_of_mul hcd)
  let Hi:AQ →+* ℚ:=(_v (fun i=>(c i:ℚ)))
  let H8:AF →+* F:=(_v (fun i=>_g ℚ F (c i:ℚ)))
  have h6 : ∀ u:AQ,H8 (hG u)=_g ℚ F (Hi u):=fun u=>by
    change (H8.comp hG) u=((_g ℚ F).comp Hi) u
    have H0:H8.comp hG=(_g ℚ F).comp Hi:=
     MvPolynomial.ringHom_ext
       (fun q=>by dsimp only[comp_apply,H8,Hi,hG];rw[MvPolynomial.map_C,MvPolynomial.eval_C,MvPolynomial.eval_C])
       (fun i=>by dsimp only[comp_apply,H8,Hi,hG];rw[MvPolynomial.map_X,MvPolynomial.eval_X,MvPolynomial.eval_X])
    exact congr_arg (fun φ : AQ →+* F => φ u) H0
  set Pc:F[X]:=P.map H8
  set Qc:ℚ[X]:=Q.map Hi
  have hk:Pc.Monic:=hPmon.map _
  have he:Pc.natDegree=D:=hPmon.natDegree_map _
  refine bz (Ω := _O F) Hg hk he (hT.map Hi)
    (by rw[hT.natDegree_map,hN]) hQc_irr (Hi L) a θ fun β hPc_β => ?_
  have h1:=congr_arg (fun W:AF[X]=>((W.map H8).map (_g F (_O F))).eval β) hA
  simp only[Polynomial.map_mul,map_C,eval_mul,eval_C] at h1;rw[show P.map H8=Pc from rfl,hPc_β,zero_mul] at h1
  have hwΩ : _g F (_O F) (H8 w)≠0:=(map_ne_zero_iff _ (_g F (_O F)).injective).mpr Hs
  have Hj:=(mul_eq_zero.mp h1).resolve_left hwΩ
  dsimp only[R_AF] at Hj;rw[map_comp,map_comp,eval_comp,Polynomial.map_map,Polynomial.map_map] at Hj
  have hq:Q.map (((_g F (_O F)).comp H8).comp hG)=
     (Q.map Hi).map (_g ℚ (_O F)):=by
    rw[Polynomial.map_map];congr 1;apply _h;intro u;simp[h6 u,algebraMap_apply ℚ F (_O F)]
  have hmap_eq':(Q.map hG).map ((_g F (_O F)).comp H8)=
     Qc.map (_g ℚ (_O F)):=by
    rw[Polynomial.map_map];exact hq
  rw[hmap_eq'] at Hj;rw[aeval_def,← eval_map];rw[← Hj];apply congr_arg (fun t=>(Qc.map (_g ℚ (_O F))).eval t)
  have hθ : H8 (MvPolynomial.C θ) = θ := MvPolynomial.eval_C θ
  have hL':H8 (hG L)=_g ℚ F (Hi L):=h6 L
  rw[Polynomial.map_mul,map_C,Polynomial.map_add,map_X,map_C,eval_mul,eval_C,eval_add,eval_X,eval_C,comp_apply,comp_apply,hL',
    map_mul,map_natCast,hθ,map_mul,map_natCast,
    ← algebraMap_apply ℚ F (_O F),eq_ratCast]
 have hP : ∀ L:List AF[X],(∀ P∈L,P.Monic∧Irreducible (P.map (_g AF KF)))→
    ∃(Qs:List AQ[X]) (D₀:AQ),D₀≠0∧
     (∀ Q∈Qs,Q.Monic∧Irreducible (Q.map (_g AQ KQ)))∧
     (∀ c:Fin d→ℤ,_v (fun i=>(c i:ℚ)) D₀≠0→(∀ Q∈Qs,Irreducible (Q.map (_v (fun i=>(c i:ℚ)))))→∀ P∈L,Irreducible
         (P.map (_v (fun i=>_g ℚ F (c i:ℚ))))):=by
  intro L hL
  induction L with
  | nil=>exact⟨[],1,one_ne_zero,by simp,by simp⟩
  | cons P L ih=>
     obtain⟨Q,dP,Ht,Hb,Hr,Hp⟩:=hV P (hL P (mem_cons_self ..))
     obtain⟨Qs,D₁,Hq,Ho,H2⟩:=ih (fun P' hP'=>hL P' (mem_cons_of_mem _ hP'))
     refine⟨Q::Qs,dP*D₁,mul_ne_zero Ht Hq,fun Q' hQ'=>(List.mem_cons.mp hQ').elim (fun e=>e▸⟨Hb,Hr⟩) (Ho Q'),fun c hD Ha P' hP' => ?_⟩
     rw[map_mul] at hD
     rcases List.mem_cons.mp hP' with rfl | hmem
     · exact Hp c (left_ne_zero_of_mul hD) (Ha Q (mem_cons_self ..))
     · exact H2 c (right_ne_zero_of_mul hD)
         (fun Q' hQ'=>Ha Q' (mem_cons_of_mem _ hQ')) P' hmem
 obtain⟨dΔ,hdΔ,hdΔ_spec⟩:=h3 _ hΔ
 obtain⟨Qs,D₀,H7,Ho,Hp⟩:=hP Ps Hh
 obtain⟨c,Hf,hX⟩:=bk d Qs Ho (dΔ * D₀) (mul_ne_zero hdΔ H7)
 rw[map_mul] at Hf;exact⟨c,hdΔ_spec c (left_ne_zero_of_mul Hf),Hp c (right_ne_zero_of_mul Hf) hX⟩
private lemma bB{F E₀:Type}[Field F] [Field E₀] [Algebra F E₀] {k:ℕ}(ξ : Fin k → E₀)(I:Finset (Fin k))
  (h4 : ∀ J:Finset (Fin k),AlgebraicIndependent F (fun i:J => ξ i.1) → J.card ≤ I.card)
  {d:ℕ}(eI:Fin d ≃ I)
  (h5:_M (Fin d) F →ₐ[F] E₀)
  (h3:h5=_a (fun r => ξ (eI r).1))
  (kToE:_F (_M (Fin d) F) →+* E₀)
  (h2 : ∀ a,kToE (_g _ _ a)=h5 a) :
  ∀ j:Fin k,@IsIntegral (_F (_M (Fin d) F)) E₀ _ _ kToE.toAlgebra (ξ j):=by
 subst h3
 let emb:Fin d → Fin k:=fun r=>(eI r).1
 set AF:=_M (Fin d) F
 set K:=_F AF
 let _:Algebra K E₀:=kToE.toAlgebra
 let hd:F →+* E₀:=(_g F E₀)
 let h5:AF →ₐ[F] E₀:=_a (ξ ∘ emb)
 have hξ_int : ∀ j:Fin k,IsIntegral K (ξ j):=fun j=>by
  by_cases hj:j∈I
  · obtain⟨r,hr⟩:=eI.surjective ⟨j,hj⟩
    have hh : ξ j=_g K E₀ (_g AF K (MvPolynomial.X r)):=by
     change ξ j=kToE (_g AF K (MvPolynomial.X r))
     rw[h2];rw[MvPolynomial.aeval_X,hr]
    rw[hh];exact isIntegral_algebraMap
  · have h9 : ¬AlgebraicIndependent F (fun i:(insert j I:Finset (Fin k)) => ξ i.1):=by
     intro h7
     have he:=h4 (insert j I) h7
     rw[Finset.card_insert_of_notMem hj] at he;omega
    let hc:Option (Fin d) ≃ (insert j I:Finset (Fin k)):=
     { toFun:=fun o=>match o with
         | none=>⟨j,Finset.mem_insert_self j I⟩
         | some r=>⟨emb r,Finset.mem_insert_of_mem (eI r).2⟩
       invFun:=fun x=>if hx:x.1=j then none else
         some (eI.symm ⟨x.1,(mem_insert.mp x.2).resolve_left hx⟩)
       left_inv:=fun o=>by
         cases o with
         | none=>simp
         | some r=>
            have hl:emb r≠j:=fun h=>hj (h▸(eI r).2)
            simp[hl,emb]
       right_inv:=fun x=>by
         by_cases hx:x.1=j
         · simp[hx];exact _s hx.symm
         · simp[hx,emb] }
    have hnot' : ¬AlgebraicIndependent F (fun o:Option (Fin d) => ξ (hc o).1):=
     fun h=>h9 (by convert h.comp hc.symm hc.symm.injective using 1;ext x;simp)
    rw[algebraicIndependent_iff] at hnot'
    have hf : ∃ g:_M (Option (Fin d)) F,g≠0∧
       _a (fun o:Option (Fin d) => ξ (hc o).1) g=0:=by
     by_contra hb;exact hnot' fun g hg=>not_ne_iff.mp fun h=>hb ⟨g,h,hg⟩
    obtain⟨g,hm,h6⟩:=hf
    let h8:_M (Option (Fin d)) F ≃ₐ[F] AF[X]:=MvPolynomial.optionEquivLeft F (Fin d)
    set Q:AF[X]:=h8 g
    have hk:Q≠0:=(map_ne_zero_iff h8 h8.injective).mpr hm
    set QK:K[X]:=Q.map (_g AF K)
    have ha:QK≠0:=(Polynomial.map_ne_zero_iff (_q AF K)).mpr hk
    have h0:aeval (ξ j) QK=0:=by
     rw[aeval_def,eval₂_map]
     have hi:kToE.comp (_g AF K)=h5.toRingHom:=_h h2
     change eval₂ (kToE.comp (_g AF K)) (ξ j) (h8 g)=0
     rw[hi,← h6]
     let φ₁:_M (Option (Fin d)) F →+* E₀:=(eval₂RingHom h5.toRingHom (ξ j)).comp h8.toRingHom
     have hφ : φ₁=(_a (fun o:Option (Fin d) => ξ (hc o).1)).toRingHom:=by
       apply MvPolynomial.ringHom_ext
       · intro c
         have h1 : φ₁ (MvPolynomial.C c)=hd c:=by
           change eval₂ h5.toRingHom (ξ j) (h8 (_g F _ c))=_
           rw[h8.commutes,Polynomial.algebraMap_apply,eval₂_C];exact MvPolynomial.aeval_C (ξ ∘ emb) c
         exact h1.trans (MvPolynomial.aeval_C _ c).symm
       · intro o;cases o with
         | none=>
            have h1 : φ₁ (MvPolynomial.X none) = ξ j:=by
             change eval₂ h5.toRingHom (ξ j)
              ((MvPolynomial.optionEquivLeft F (Fin d)) (MvPolynomial.X none))=_
             rw[MvPolynomial.optionEquivLeft_X_none,eval₂_X]
            exact h1.trans (MvPolynomial.aeval_X (fun o:Option (Fin d) => ξ (hc o).1) none).symm
         | some r=>
            change eval₂ h5.toRingHom (ξ j) (h8 (MvPolynomial.X (some r)))=_
            change eval₂ h5.toRingHom (ξ j) ((MvPolynomial.optionEquivLeft F (Fin d)) (MvPolynomial.X (some r)))=_;rw[MvPolynomial.optionEquivLeft_X_some,eval₂_C];exact (MvPolynomial.aeval_X (ξ ∘ emb) r).trans (MvPolynomial.aeval_X (fun o:Option (Fin d) => ξ (hc o).1) (some r)).symm
     exact congr_arg (fun ψ : _M (Option (Fin d)) F →+* E₀ => ψ g) hφ
    exact isAlgebraic_iff_isIntegral.mp ⟨QK,ha,h0⟩
 exact hξ_int
private lemma bC{R K E:Type}[CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field E]
  (afToE:R →+* E)(kToE:K →+* E)(hk : ∀ r:R,kToE (_g R K r)=afToE r)
  {P:R[X]}(h2:P.Monic)(h3:Irreducible (P.map (_g R K)))
  {y:E}(h6:eval₂ afToE y P=0)
  {G:R[X]}(h4:eval₂ afToE y G=0):P∣G:=by
 let _:Algebra K E:=kToE.toAlgebra
 have h5 : ∀ Q:R[X],aeval y (Q.map (_g R K))=
   eval₂ afToE y Q:=fun Q=>by
  rw[aeval_def,eval₂_map]
  have hc:(_g K E).comp (_g R K)=afToE:=_h hk
  rw[hc]
 have h0:P.map (_g R K)∣G.map (_g R K):=by
  have hm:minpoly K y=P.map (_g R K):=(minpoly.eq_of_irreducible_of_monic h3 (by rw[h5,h6]) (h2.map _)).symm
  rw[← hm];exact minpoly.dvd K y (by rw[h5,h4])
 have h1:G %ₘ P=0:=by
  apply Polynomial.map_injective _ (_q R K)
  rw[Polynomial.map_zero,Polynomial.map_modByMonic _ h2,(modByMonic_eq_zero_iff_dvd (h2.map _)).mpr h0]
 exact⟨G /ₘ P,by have h:=(modByMonic_add_div G P).symm;rwa[h1,zero_add] at h⟩
private lemma bD{F E₀:Type}[Field F] [CharZero F] [Field E₀] [CharZero E₀] {d D:ℕ}(hJ:1 ≤ D) (afToE:_M (Fin d) F →+* E₀)
  (kToE:_F (_M (Fin d) F) →+* E₀)
  (hl : ∀ a,kToE (_g _ _ a)=afToE a)
  (P:(_M (Fin d) F)[X])(hw:P.Monic)(hs:P.natDegree=D)
  (y:E₀)(hS:eval₂ afToE y P=0)
  (hA:Irreducible (P.map (_g _ (_F (_M (Fin d) F)))))
  (pbY : @PowerBasis (_F (_M (Fin d) F)) E₀ _ _ kToE.toAlgebra)
  (h6 : @PowerBasis.dim _ _ _ _ kToE.toAlgebra pbY=D)
  (h8 : @PowerBasis.gen _ _ _ _ kToE.toAlgebra pbY=y)
  (pq:ℕ×ℕ)(hp:pq.1.Prime)(hm : ¬∃ z:E₀,z^pq.1=(pq.2:E₀)) :
  ∃(M:(_M (Fin d) F)[X]) (dM:_M (Fin d) F), dM≠0∧M.Monic∧M.natDegree=D*pq.1∧ Irreducible (M.map (_g _ (_F (_M (Fin d) F))))∧ ∀(c:Fin d→ℤ),
      let hI:_M (Fin d) F →+* F:= _v (fun i=>_g ℚ F (c i:ℚ))
      hI dM≠0 → Irreducible (M.map hI)→
      ∀(F':Type) [Field F'] [Algebra F F'] [_V F F'], Module.finrank F F' ≤ D→ ∀ β : F',aeval β (P.map hI)=0→ ¬∃ x:F',x^pq.1=(pq.2:F'):=by
 set AF:=_M (Fin d) F
 set K:=_F AF
 let _:Algebra K E₀:=kToE.toAlgebra
 have:CharZero K:=⟨fun a b h=>Nat.cast_injective (R:=E₀)
  (by have h':=congr_arg kToE h;rwa[map_natCast,map_natCast] at h')⟩
 have h9:P.natDegree=D:=hs
 rcases pq with ⟨p,q⟩
 simp only at hp hm ⊢
 set Qp:E₀[X]:=X^p-C (q:E₀)
 have hd:Irreducible Qp:=(bl hp (q:E₀)).mpr hm
 have hh:Qp.Monic:=Polynomial.monic_X_pow_sub_C _ hp.ne_zero
 have he:Qp.natDegree=p:=Polynomial.natDegree_X_pow_sub_C
 have:Fact (Irreducible Qp):=⟨hd⟩
 set L:=AdjoinRoot Qp
 let hN:PowerBasis E₀ L:=powerBasis hh.ne_zero
 have hx:hN.dim=p:=(powerBasis_dim hh.ne_zero).trans he
 obtain⟨b₁,_⟩ : ∃ b₁:Module.Basis (Fin D) K E₀,True:=⟨pbY.basis.reindex (finCongr h6),trivial⟩
 obtain⟨b₂,_⟩ : ∃ b₂:Module.Basis (Fin p) E₀ L,True:=⟨hN.basis.reindex (finCongr hx),trivial⟩
 let _:Algebra K L:=((_g E₀ L).comp (_g K E₀)).toAlgebra
 obtain⟨h4,hv⟩:=bw b₁ b₂
 set yL:L:=_g E₀ L y
 set γ : L:=root Qp
 obtain⟨a,hq,hγ_in⟩:=bm (K:=K) (L:=L) yL γ
  (Algebra.IsIntegral.isIntegral yL) (Algebra.IsIntegral.isIntegral γ)
 set η : L:=yL+(a:L) * γ
 have hη_top:adjoin K ({η}:Set L) = ⊤ :=by
  set Eη := adjoin K ({η}:Set L)
  have ho : ∀ w:E₀,_g E₀ L w∈Eη := fun w=>by
    rw[← pbY.basis.sum_repr w,map_sum];refine Eη.sum_mem fun i _ => ?_
    rw[Algebra.smul_def,map_mul,pbY.basis_eq_pow,h8,map_pow]
    have hT:_g E₀ L (_g K E₀ ((pbY.basis.repr w) i))∈Eη :=Eη.algebraMap_mem ((pbY.basis.repr w) i)
    exact Eη.mul_mem hT (by simpa using pow_mem hq (i:ℕ))
  rw[eq_top_iff];intro z _
  obtain⟨r,rfl⟩:=AdjoinRoot.mk_surjective z
  rw[r.as_sum_range,map_sum];refine Eη.sum_mem fun j _ => ?_
  rw[← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,mk_C];exact Eη.mul_mem (ho _) (pow_mem hγ_in j)
 set M₀:K[X]:=minpoly K η
 have hg:M₀.Monic:=minpoly.monic (Algebra.IsIntegral.isIntegral η)
 have hc:Irreducible M₀:=minpoly.irreducible (Algebra.IsIntegral.isIntegral η)
 have hk:M₀.natDegree=D*p:=by
  have hE:Module.finrank K (adjoin K ({η}:Set L))=
      Module.finrank K L:=
    ((IntermediateField.equivOfEq hη_top).trans IntermediateField.topEquiv).toLinearEquiv.finrank_eq
  rw[← adjoin.finrank (Algebra.IsIntegral.isIntegral η),hE,hv]
 obtain⟨LM,hQ,M,hB,hz,hR,h3⟩:=aS M₀ hg
 rw[hk] at hz
 have hu:Irreducible (M.map (_g AF K)):=h3.mp hc
 let hn:AF →+* AF[X][X]:=C.comp C
 let hy:AF[X][X]:=hn LM*(C X+(a:AF[X][X])*X)
 let WYZ:AF[X][X]:=eval₂ hn hy M
 let ha:AF[X] →+* E₀:=eval₂RingHom afToE y
 have hf:Qp∣WYZ.map ha:=by
  rw[← mk_eq_zero]
  have hD:AdjoinRoot.mk Qp (WYZ.map ha)=
      eval₂ ((_g E₀ L).comp afToE)
       (_g E₀ L (afToE LM) * η) M:=by
    dsimp only[WYZ];rw[← Polynomial.coe_mapRingHom ha,Polynomial.hom_eval₂,Polynomial.hom_eval₂];congr 1
    · apply _h;intro g;simp[hn,ha];rfl
    · simp only[hy,hn,comp_apply,ha,Polynomial.coe_mapRingHom,map_mul,map_add,map_natCast,map_C,map_X,
       Polynomial.coe_eval₂RingHom,eval₂_C,eval₂_X]
      change _g E₀ L (afToE LM)*(yL+(a:L) * γ)=_
      rfl
  rw[hD];rw[eval₂_eq_sum_range,hz]
  have hC : ∑ j∈range (D*p+1),_g E₀ L (afToE (M.coeff j))*(_g E₀ L (afToE LM) * η)^j=
      _g K L (_g AF K LM)^(D*p)*aeval η M₀:=by
    rw[aeval_def,eval₂_eq_sum_range,hk,mul_sum];refine sum_congr rfl fun j hj => ?_
    have hV:j ≤ D*p:=by have:=mem_range.mp hj;omega
    have h1:_g E₀ L (afToE (M.coeff j))=
       _g K L (_g AF K (M.coeff j)):=by
      exact congr_arg (_g E₀ L) (hl _).symm
    have h2:_g E₀ L (afToE LM)=_g K L (_g AF K LM):=by
      exact congr_arg (_g E₀ L) (hl _).symm
    rw[h1,h2,hR j,hk,map_mul,map_pow,mul_pow]
    have hK:_g K L (_g AF K LM)^(D*p-j)*
       _g K L (_g AF K LM)^j=
       _g K L (_g AF K LM)^(D*p):=by
      rw[← pow_add];exact congr_arg _ (by omega)
    calc
      _=(_g K L (_g AF K LM)^(D*p-j)*_g K L (_g AF K LM)^j)*
        (_g K L (M₀.coeff j) * η ^ j):=by ring
      _=_:=by rw[hK]
  exact hC.trans (by rw[minpoly.aeval K η,mul_zero])
 set QpAF:AF[X][X]:=X^p-C (q:AF[X])
 have h0:QpAF.Monic:=Polynomial.monic_X_pow_sub_C _ hp.ne_zero
 set RYZ:AF[X][X]:=WYZ %ₘ QpAF
 have h5:RYZ.map ha=0:=by
  rw[Polynomial.map_modByMonic _ h0]
  have ht:QpAF.map ha=Qp:=by simp[QpAF,Qp]
  rw[ht];exact (modByMonic_eq_zero_iff_dvd hh).mpr hf
 have h7 : ∀ l:ℕ,P∣RYZ.coeff l:=fun l=>by
  have hL:eval₂ afToE y (RYZ.coeff l)=0:=by
    simpa [ha] using congr_arg (fun w=>w.coeff l) h5
  exact bC afToE kToE hl hw hA hS hL
 refine⟨M,LM,hQ,hB,hz,hu,fun c hLMc hMc_irr F' _ _ _ hrkF' β hβ ⟨x,hxp⟩ => ?_⟩
 let hI:AF →+* F:=(_v (fun i=>_g ℚ F (c i:ℚ)))
 let hF:AF[X] →+* F':=(_j β).comp
  (_m ((_g F F').comp hI))
 have hi:hF P=0:=by
  simp only[hF,comp_apply,Polynomial.coe_evalRingHom,Polynomial.coe_mapRingHom,← Polynomial.map_map,eval_map];exact hβ
 have hb:RYZ.map hF=0:=by
  ext l;rw[coeff_map,coeff_zero]
  obtain⟨U,hU⟩:=h7 l
  rw[hU,map_mul,hi,zero_mul]
 have hr:WYZ=RYZ+QpAF*(WYZ /ₘ QpAF):=(modByMonic_add_div WYZ QpAF).symm
 have hW:(WYZ.map hF).eval x=0:=by
  rw[hr,Polynomial.map_add,Polynomial.map_mul,hb,zero_add,eval_mul]
  have hG:(QpAF.map hF).eval x=0:=by simp[QpAF,hxp]
  rw[hG,zero_mul]
 set ζ : F':=_g F F' (hI LM)*(β + (a:F')*x)
 have hMζ : aeval ζ (M.map hI)=0:=by
  dsimp only[WYZ] at hW;rw[← Polynomial.coe_mapRingHom hF,Polynomial.hom_eval₂,← Polynomial.coe_evalRingHom x,Polynomial.hom_eval₂] at hW
  rw[aeval_def,eval₂_map]
  convert hW using 2
  · apply _h;intro g;simp[hF,hn]
  · simp[ζ,hy,hF,hn]
 have hζ_int:IsIntegral F ζ := ⟨M.map hI,hB.map _,hMζ⟩
 have hmin_ζ : minpoly F ζ = M.map hI:=(minpoly.eq_of_irreducible_of_monic hMc_irr hMζ (hB.map _)).symm
 have hrk_ζ : Module.finrank F (adjoin F ({ζ}:Set F'))=D*p:=by
  rw[adjoin.finrank hζ_int,hmin_ζ,hB.natDegree_map,hz]
 have hH:Module.finrank F (adjoin F ({ζ}:Set F'))≤
    Module.finrank F F':=
  Submodule.finrank_le (adjoin F ({ζ}:Set F')).toSubmodule
 have hO:2 ≤ p:=hp.two_le
 have hP:D < D*p:=lt_mul_of_one_lt_right (by omega) (by omega)
 omega
private lemma bF{F F':Type}[Field F] [Field F'] [Algebra F F']{d k:ℕ} (c:Fin d → F)(δ₀:_M (Fin d) F)(hδ : _v c δ₀≠0)
  (G:Fin k→(_M (Fin d) F)[X])(β : F')(f:_M (Fin k) F) :
  _g F F' (_v c δ₀)^f.totalDegree* _a (fun j=>_g F F' (_v c δ₀)⁻¹ * aeval β ((G j).map (_v c))) f=
  aeval β ((∑ s∈f.support, C (MvPolynomial.C (f.coeff s)* δ₀^(f.totalDegree-s.sum fun _ e=>e))* ∏ j:Fin k,G j^s j).map (_v c)):=by
 set h4:=_v c
 set N:=f.totalDegree
 rw[MvPolynomial.aeval_def,eval₂_eq',mul_sum,Polynomial.map_sum,map_sum];refine sum_congr rfl fun s hs => ?_
 rw[Polynomial.map_mul,map_C,Polynomial.map_prod,map_mul,aeval_C,map_prod,map_mul,MvPolynomial.eval_C,map_pow,map_mul,map_pow]
 have h3 : ∏ x:Fin k,aeval β (((G x)^s x).map h4)=
   ∏ x:Fin k,aeval β ((G x).map h4)^s x:=
  prod_congr rfl fun x _=>by rw[Polynomial.map_pow,map_pow]
 have h0 : ∏ j:Fin k,(_g F F' (h4 δ₀)⁻¹ * aeval β ((G j).map h4))^s j=
   _g F F' (h4 δ₀)⁻¹ ^ (s.sum fun _ e=>e)* ∏ j:Fin k,aeval β ((G j).map h4)^s j:=by
  simp only[mul_pow,prod_mul_distrib];congr 1;rw[Finsupp.sum_fintype _ _ (fun _=>rfl),prod_pow_eq_pow_sum]
 have h2:(s.sum fun _ e=>e) ≤ N:=le_totalDegree hs
 have h1:_g F F' (h4 δ₀)^N*
   _g F F' (h4 δ₀)⁻¹ ^ (s.sum fun _ e=>e)=
   _g F F' (h4 δ₀)^(N-s.sum fun _ e=>e):=by
  have h5:N=(N-s.sum fun _ e=>e)+s.sum fun _ e=>e:=by omega
  conv_lhs=>rw[h5,pow_add]
  rw[mul_assoc,← mul_pow,← map_mul,mul_inv_cancel₀ hδ,map_one,one_pow,mul_one]
 rw[h3,h0]
 calc
  _=(_g F F' (h4 δ₀)^N*_g F F' (h4 δ₀)⁻¹ ^ (s.sum fun _ e=>e))*
    _g F F' (f.coeff s)*
    ∏ j:Fin k,aeval β ((G j).map h4)^s j:=by ring
  _=_:=by rw[h1];ring
private lemma bG(F:Type)[Field F] [CharZero F] [_V ℚ F] (S:List (ℕ×ℕ))(Hz : ∀ pq∈S,pq.1.Prime)
  (k:ℕ)(𝔭 : Ideal (_M (Fin k) F))(Hw : 𝔭.IsPrime)
  (Hn : ∀ pq∈S,¬∃ y:_F (_M (Fin k) F ⧸ 𝔭), y^pq.1=(pq.2:_F (_M (Fin k) F ⧸ 𝔭))) :
  ∃(F':Type) (_fF':Field F') (aF':Algebra F F'), @FiniteDimensional F F' _ _ aF'.toModule∧
    (∃ α : Fin k → F',∀ f ∈ 𝔭,MvPolynomial.eval₂ aF'.algebraMap α f=0)∧
    (∀ pq∈S,¬∃ x:F',x^pq.1=(pq.2:F')):=by
 have:CharZero F:=charZero_of_injective_algebraMap (_g ℚ F).injective
 set E₀:=_F (_M (Fin k) F ⧸ 𝔭)
 let Hc:(_M (Fin k) F ⧸ 𝔭) →+* E₀:=_g _ E₀
 let hW:_M (Fin k) F →+* E₀:=Hc.comp (Ideal.Quotient.mk 𝔭)
 let Hb:F →+* E₀:=hW.comp MvPolynomial.C
 have:CharZero E₀:=charZero_of_injective_algebraMap Hb.injective
 let _:Algebra F E₀:=Hb.toAlgebra
 let ξ : Fin k → E₀:=fun i=>hW (MvPolynomial.X i)
 let h6:Finset (Finset (Fin k)):=univ.filter fun I:Finset (Fin k)=>AlgebraicIndependent F (fun i:I => ξ i.1)
 have h7:h6.Nonempty:=
  ⟨∅,mem_filter.mpr ⟨mem_univ _,by rw[algebraicIndependent_iff];intro p hp;have he : ∀ q:_M (∅ : Finset (Fin k)) F,_a (fun i:(∅ : Finset (Fin k)) => ξ i.1) q=_g F E₀ (MvPolynomial.isEmptyAlgEquiv F (∅ : Finset (Fin k)) q):=fun q=>MvPolynomial.induction_on (motive:=fun q=>_a (fun i:(∅ : Finset (Fin k)) => ξ i.1) q=_g F E₀ (MvPolynomial.isEmptyAlgEquiv F (∅ : Finset (Fin k)) q)) q (fun a=>by rw[MvPolynomial.aeval_C];exact congr_arg (_g F E₀) ((MvPolynomial.isEmptyAlgEquiv F _).commutes a).symm) (fun u v h1 h2=>by simp only[map_add,h1,h2]) (fun _ i _=>(notMem_empty i.1 i.2).elim);rw[he p,map_eq_zero_iff _ (_g F E₀).injective] at hp;exact (MvPolynomial.isEmptyAlgEquiv F _).injective (by rwa[map_zero])⟩⟩
 obtain⟨I,hv,hH⟩:=exists_max_image h6 Finset.card h7
 have hB:AlgebraicIndependent F (fun i:I => ξ i.1):=(mem_filter.mp hv).2
 let IL:List (Fin k):=I.toList
 have ho:IL.Nodup:=I.nodup_toList
 set d:=IL.length
 let eI:Fin d ≃ I:=
  { toFun:=fun r=>⟨IL.get r,Finset.mem_toList.mp (IL.get_mem r)⟩
    invFun:=fun x=>⟨IL.idxOf x.1,List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr x.2)⟩
    left_inv:=fun r=>Fin.ext (List.Nodup.idxOf_getElem ho r.1 r.2)
    right_inv:=fun x=>_s (List.getElem_idxOf (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr x.2))) }
 let emb:Fin d → Fin k:=fun r=>(eI r).1
 have hI_ind':AlgebraicIndependent F (ξ ∘ emb):=hB.comp eI eI.injective
 set AF:=_M (Fin d) F
 set K:=_F AF
 let hR:AF →ₐ[F] E₀:=_a (ξ ∘ emb)
 have hl:Function.Injective hR:=hI_ind'
 let H1:K →+* E₀:=
  IsLocalization.lift (M:=nonZeroDivisors AF) (g:=hR.toRingHom) fun ⟨a,ha⟩=>
    Ne.isUnit ((map_ne_zero_iff _ hl).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
 have hc : ∀ a:AF,H1 (_g AF K a)=hR a:=fun a=>IsLocalization.lift_eq (M:=nonZeroDivisors AF) _ a
 let _:Algebra K E₀:=H1.toAlgebra
 have:CharZero K:=⟨fun a b h=>Nat.cast_injective (R:=E₀) (by have h':=congr_arg H1 h;rwa[map_natCast,map_natCast] at h')⟩
 have hA : ∀ c:F,Hb c=_g K E₀ (_g AF K (MvPolynomial.C c)):=fun c=>((hc _).trans (MvPolynomial.aeval_C (ξ ∘ emb) c)).symm
 have hξ_int : ∀ j:Fin k,IsIntegral K (ξ j):=
  bB ξ I
    (fun J hJ=>hH J (mem_filter.mpr ⟨mem_univ J,hJ⟩))
    eI hR rfl H1 hc
 have h4 : ∀ m ≤ k,∃ y₀:E₀,IsIntegral K y₀∧
    ∀ j:Fin k,j.val < m → ξ j∈adjoin K ({y₀}:Set E₀):=by
  intro m
  induction m with
  | zero=>exact fun _=>⟨0,isIntegral_zero,fun j hj=>nomatch hj⟩
  | succ m ih=>
     intro Hq
     obtain⟨y₁,Hp,hT⟩:=ih (by omega)
     let jm:Fin k:=⟨m,Hq⟩
     obtain⟨a,hC,hE⟩:=bm (K:=K) (L:=E₀) y₁ (ξ jm) Hp (hξ_int jm)
     set y₀:=y₁+(a:E₀) * ξ jm
     have hF:IsIntegral K (a:E₀):=by rw[← map_natCast (_g K E₀)];exact isIntegral_algebraMap
     refine⟨y₀,Hp.add (hF.mul (hξ_int jm)),fun j hj => ?_⟩
     rcases eq_or_lt_of_le (lt_succ_iff.mp hj) with heq | hlt
     · have:j=jm:=Fin.ext heq
       rw[this];exact hE
     · have Hr:adjoin K ({y₁}:Set E₀)≤
         adjoin K ({y₀}:Set E₀):=
        adjoin_le_iff.mpr fun u hu=>by
         rw[mem_singleton_iff.mp hu];exact hC
       exact Hr (hT j hlt)
 obtain⟨y₀,hh,hξ_in₀⟩:=h4 k le_rfl
 obtain⟨L₀,Ht,P,hX,hP,Hm,h3⟩:=aS (minpoly K y₀) (minpoly.monic hh)
 have hN:Irreducible (P.map (_g AF K)):=h3.mp (minpoly.irreducible hh)
 set D:=P.natDegree
 have Hs:1 ≤ D:=by rw[hP];exact minpoly.natDegree_pos hh
 set y:E₀:=hR L₀*y₀
 have He:_g AF K L₀≠0:=(map_ne_zero_iff _ (_q AF K)).mpr Ht
 have HB:eval₂ hR.toRingHom y P=0:=by
  rw[eval₂_eq_sum_range]
  have H3 : ∑ j∈range (D+1),hR (P.coeff j)*y^j=
     (_g K E₀ (_g AF K L₀))^D*aeval y₀ (minpoly K y₀):=by
    rw[aeval_def,eval₂_eq_sum_range,← hP,mul_sum];refine sum_congr rfl fun j hj => ?_
    have Hv:j ≤ D:=by have:=mem_range.mp hj;omega
    have h1:hR (P.coeff j)=_g K E₀ (_g AF K (P.coeff j)):=(hc _).symm
    have h2:hR L₀=_g K E₀ (_g AF K L₀):=(hc _).symm
    rw[h1,Hm j,← hP,map_mul,map_pow,show y=hR L₀*y₀ from rfl,h2,mul_pow]
    have hp:_g K E₀ (_g AF K L₀)^(D-j)*
       _g K E₀ (_g AF K L₀)^j=
       _g K E₀ (_g AF K L₀)^D:=by
     rw[← pow_add];exact congr_arg _ (by omega)
    calc
     _=(_g K E₀ (_g AF K L₀)^(D-j)*_g K E₀ (_g AF K L₀)^j)*
        (_g K E₀ ((minpoly K y₀).coeff j)*y₀^j):=by ring
     _=_:=by rw[hp]
  exact H3.trans (by rw[minpoly.aeval K y₀,mul_zero])
 have hm:IsIntegral K y:=⟨P.map (_g AF K),hX.map _,by
  rw[eval₂_map];have Ho:H1.comp (_g AF K)=hR.toRingHom:=_h hc;change eval₂ (H1.comp _) y P=0;rw[Ho];exact HB⟩
 have hn:minpoly K y=P.map (_g AF K):=
  (minpoly.eq_of_irreducible_of_monic hN (by
    rw[aeval_def,eval₂_map]
    have Ho:H1.comp (_g AF K)=hR.toRingHom:=_h hc
    change eval₂ (H1.comp _) y P=0;rw[Ho];exact HB) (hX.map _)).symm
 have ht:adjoin K ({y}:Set E₀) = ⊤ :=by
  set Ey:=adjoin K ({y}:Set E₀)
  have hI:y₀∈Ey:=by
    have:y₀=_g K E₀ (_g AF K L₀)⁻¹ * y:=by
     have h2:hR L₀=_g K E₀ (_g AF K L₀):=(hc _).symm
     calc
       y₀=1*y₀:=(one_mul _).symm
       _=_g K E₀ ((_g AF K L₀)⁻¹ * _g AF K L₀)*y₀:=by
         rw[inv_mul_cancel₀ He,map_one]
       _=_g K E₀ (_g AF K L₀)⁻¹ * y:=by
         rw[map_mul,mul_assoc,← h2]
    rw[this];exact Ey.mul_mem (Ey.algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self K y)
  have hξ_Ey : ∀ j:Fin k,ξ j∈Ey:=fun j=>
    (adjoin_le_iff.mpr fun u hu=>by
     rw[mem_singleton_iff.mp hu];exact hI) (hξ_in₀ j j.isLt)
  have hy : ∀ f:_M (Fin k) F,hW f∈Ey:=fun f=>by
    have hf:hW f=_a ξ f:=by
     change hW f=(_a ξ).toRingHom f
     congr 1;apply MvPolynomial.ringHom_ext
     · intro c;exact (MvPolynomial.aeval_C ξ c).symm
     · intro i;exact (MvPolynomial.aeval_X ξ i).symm
    rw[hf,f.as_sum,map_sum];refine Ey.sum_mem fun s _ => ?_
    rw[MvPolynomial.aeval_monomial]
    have hM:_g F E₀ (MvPolynomial.coeff s f)∈Ey:=by
     change Hb _∈Ey;rw[hA];exact Ey.algebraMap_mem _
    have hV:(s.prod fun i e => ξ i^e)∈Ey:=Ey.prod_mem fun i _=>Ey.pow_mem (hξ_Ey i) (s i)
    exact Ey.mul_mem hM hV
  rw[eq_top_iff];intro z _
  obtain⟨u,v,_,rfl⟩:=IsFractionRing.div_surjective (A:=_M (Fin k) F ⧸ 𝔭) z
  obtain⟨uf,rfl⟩:=Ideal.Quotient.mk_surjective u
  obtain⟨vf,rfl⟩:=Ideal.Quotient.mk_surjective v
  exact Ey.div_mem (hy uf) (hy vf)
 have _:Fact (Irreducible (P.map (_g AF K))):=⟨hN⟩
 have hi : ∃ pb:PowerBasis K E₀,pb.dim=D∧pb.gen=y:=by
  have hPy':aeval y (P.map (_g AF K))=0:=by
    rw[aeval_def,eval₂_map];exact (congr_arg₂ (fun f x=>eval₂ f x P) (_h hc) rfl).trans HB
  let φ : AdjoinRoot (P.map (_g AF K)) →ₐ[K] E₀:=AdjoinRoot.liftAlgHom _ (Algebra.ofId K E₀) y hPy'
  have hK:Function.Surjective φ := fun z=>by
    have H0:z ∈ φ.fieldRange:=by
     have H8 : φ.fieldRange = ⊤ := eq_top_iff.mpr (ht▸
       adjoin_le_iff.mpr fun u hu=>(mem_singleton_iff.mp hu)▸⟨root _,lift_root hPy'⟩)
     rw[H8];trivial
    exact H0
  let e0:=AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective,hK⟩
  exact⟨(powerBasis hN.ne_zero).map e0,(PowerBasis.map_dim _ e0).trans ((powerBasis_dim hN.ne_zero).trans (hX.natDegree_map _)),
    (PowerBasis.map_gen _ e0).trans (lift_root hPy')⟩
 obtain⟨HD,h9,h8⟩:=hi
 have hw:Module.finrank K E₀=D:=HD.finrank.trans h9
 have hξ_poly : ∀ j:Fin k,∃(δj:AF) (Gj:AF[X]),δj≠0∧hR δj * ξ j=eval₂ hR.toRingHom y Gj:=fun j=>by
  let Qj:K[X] := ∑ r:Fin HD.dim,monomial r.val (HD.basis.repr (ξ j) r)
  obtain⟨δj,hδj,Gj,Hh⟩:=aN Qj
  refine⟨δj,Gj,hδj,?_⟩
  have h1:eval₂ hR.toRingHom y Gj=
     eval₂ (_g K E₀) y (Gj.map (_g AF K)):=by
    rw[eval₂_map];congr 1;exact (_h hc).symm
  rw[h1,Hh,eval₂_mul,eval₂_C]
  have hd:hR δj=_g K E₀ (_g AF K δj):=(hc δj).symm
  rw[hd];congr 1;simp only[Qj,eval₂_finsetSum,Polynomial.eval₂_monomial,← h8,← HD.basis_eq_pow,← Algebra.smul_def]
  exact (HD.basis.sum_repr (ξ j)).symm
 choose δf Gf hδf hGf using hξ_poly
 let δ₀:AF := ∏ j:Fin k,δf j
 have hδ₀ : δ₀≠0:=prod_ne_zero_iff.mpr fun j _=>hδf j
 let G:Fin k → AF[X]:=fun j=>C (∏ i∈univ.erase j,δf i)*Gf j
 have hG : ∀ j:Fin k,hR δ₀ * ξ j=eval₂ hR.toRingHom y (G j):=fun j=>by
  simp only[G,eval₂_mul,eval₂_C,← hGf j]
  have hpr' : δ₀=(∏ i∈univ.erase j,δf i) * δf j:=(prod_erase_mul univ δf (mem_univ j)).symm
  rw[hpr',map_mul,mul_assoc];rfl
 obtain⟨Hj,Hd⟩:=(IsNoetherian.noetherian 𝔭)
 let hq:_M (Fin k) F → AF[X]:=fun f=>
  let N:=f.totalDegree
  ∑ s∈f.support,C (MvPolynomial.C (f.coeff s) * δ₀^(N-s.sum fun _ e=>e))* ∏ j:Fin k,G j^s j
 have h5 : ∀ f∈Hj,P∣hq f:=fun f hf=>by
  have Ha:eval₂ hR.toRingHom y (hq f)=0:=by
    set N:=f.totalDegree
    simp only[hq,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_finsetProd,eval₂_pow,← hG]
    have H3 : ∑ s∈f.support,hR (MvPolynomial.C (f.coeff s) * δ₀^(N-s.sum fun _ e=>e))*
        ∏ j:Fin k,(hR δ₀ * ξ j)^s j=
       hR δ₀^N*hW f:=by
     conv_rhs=>rw[f.as_sum]
     rw[map_sum,mul_sum];refine sum_congr rfl fun s hs => ?_
     have Hr:(s.sum fun _ e=>e) ≤ N:=le_totalDegree hs
     have hQ : ∏ j:Fin k,(hR δ₀ * ξ j)^s j=
        hR δ₀^(s.sum fun _ e=>e) * ∏ j:Fin k,ξ j^s j:=by
       simp_rw[mul_pow,prod_mul_distrib];congr 1
       rw[Finsupp.sum_fintype _ _ (fun _=>rfl),prod_pow_eq_pow_sum]
     rw[hQ,map_mul,map_pow,show hR (MvPolynomial.C (f.coeff s))=Hb (f.coeff s) from MvPolynomial.aeval_C (ξ ∘ emb) (f.coeff s)]
     have H4:hR δ₀^(N-s.sum fun _ e=>e)*hR δ₀^(s.sum fun _ e=>e)=hR δ₀^N:=by rw[← pow_add];exact congr_arg _ (by omega)
     have H6:hW (_n s (f.coeff s))=
        Hb (f.coeff s) * ∏ j:Fin k,ξ j^s j:=by
       rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (fun _=>by simp),map_prod];simp[Hb,ξ]
     rw[H6]
     calc
       _=(hR δ₀^(N-s.sum fun _ e=>e)*hR δ₀^(s.sum fun _ e=>e))*(Hb (f.coeff s) * ∏ j:Fin k,ξ j^s j):=by ring
       _=_:=by rw[H4]
    have Hl:hW f=0:=by
     simp only[hW,comp_apply];rw[Ideal.Quotient.eq_zero_iff_mem.mpr (Hd▸Submodule.subset_span hf),map_zero]
    exact H3.trans (by rw[Hl,mul_zero])
  exact bC hR.toRingHom H1 hc hX hN HB Ha
 have hS:=fun pq hp hno_pq=>
  bD (F:=F) Hs hR.toRingHom H1 hc P hX rfl y HB
    hN HD h9 h8 pq hp hno_pq
 have hb : ∀ L:List (ℕ×ℕ),(∀ pq∈L,pq.1.Prime ∧ ¬∃ z:E₀,z^pq.1=(pq.2:E₀))→
    ∃(Ms:List AF[X]) (DS:AF),DS≠0∧
     (∀ M∈Ms,M.Monic∧Irreducible (M.map (_g AF K)))∧
     (∀ c:Fin d→ℤ,
       let Hx:AF →+* F:=(_v (fun i=>_g ℚ F (c i:ℚ)))
       Hx DS≠0→(∀ M∈Ms,Irreducible (M.map Hx))→
       ∀(F':Type) [Field F'] [Algebra F F'] [_V F F'],Module.finrank F F' ≤ D→
        ∀ β : F',aeval β (P.map Hx)=0→
        ∀ pq∈L,¬∃ x:F',x^pq.1=(pq.2:F')):=by
  intro L hL
  induction L with
  | nil=>exact⟨[],1,one_ne_zero,by simp,by simp⟩
  | cons pq L ih=>
     obtain⟨hp,H5⟩:=hL pq (mem_cons_self ..)
     obtain⟨M,dM,Hg,Hy,_,Hk,Hu⟩:=hS pq hp H5
     obtain⟨Ms,DS,Hi,HC,Hf⟩:=ih (fun r hr=>hL r (mem_cons_of_mem _ hr))
     refine⟨M::Ms,dM*DS,mul_ne_zero Hg Hi,fun M' hM'=>(List.mem_cons.mp hM').elim (fun e=>e▸⟨Hy,Hk⟩) (HC M'),
       fun c hD hMc F' _ _ _ hrk β hβ r hr => ?_⟩
     rw[map_mul] at hD
     rcases List.mem_cons.mp hr with rfl | H0
     · exact @Hu c (left_ne_zero_of_mul hD) (hMc M (mem_cons_self ..)) F' _ _ _ hrk β hβ
     · exact Hf c (right_ne_zero_of_mul hD)
        (fun M' hM'=>hMc M' (mem_cons_of_mem _ hM')) F' hrk β hβ r H0
 obtain⟨Ms,DS,Hi,HC,H9⟩:=hb S (fun pq hpq=>⟨Hz pq hpq,Hn pq hpq⟩)
 obtain⟨c,hΔc,H2⟩:=bA F d Ms HC
  (δ₀*DS) (mul_ne_zero hδ₀ Hi)
 let Hx:AF →+* F:=(_v (fun i=>_g ℚ F (c i:ℚ)))
 change Hx (δ₀*DS)≠0 at hΔc
 rw[map_mul] at hΔc
 have hδ₀c:Hx δ₀≠0:=left_ne_zero_of_mul hΔc
 have H7:Hx DS≠0:=right_ne_zero_of_mul hΔc
 set Pc:F[X]:=P.map Hx
 have hk:Pc.Monic:=hX.map _
 have hg:Pc.natDegree=D:=hX.natDegree_map _
 obtain⟨g,hx,hz⟩:=exists_irreducible_of_degree_pos
  (by rw[degree_eq_natDegree hk.ne_zero,hg];exact_mod_cast Hs)
 have hO:g.natDegree ≤ D:=by
  rw[← hg];exact _w hz hk.ne_zero
 have:Fact (Irreducible g):=⟨hx⟩
 set F':=AdjoinRoot g
 let pbF':PowerBasis F F':=powerBasis hx.ne_zero
 have hfinF':_V F F':=pbF'.finite
 have hrkF':Module.finrank F F' ≤ D:=by
  rw[pbF'.finrank,powerBasis_dim hx.ne_zero];exact hO
 set β : F':=root g
 have hPc_β : aeval β Pc=0:=by
  obtain⟨U,hU⟩:=hz
  rw[hU,map_mul,show aeval β g=0 from eval₂_root g,zero_mul]
 let α : Fin k → F':=fun j=>_g F F' (Hx δ₀)⁻¹ * aeval β ((G j).map Hx)
 refine⟨F',inferInstance,inferInstance,hfinF',⟨α,?_⟩,H9 c H7 H2 F' hrkF' β hPc_β⟩
 have h0 : ∀ f∈Hj,_a α f=0:=fun f hf=>by
  have hδF':_g F F' (Hx δ₀)≠0:=(map_ne_zero_iff _ (_g F F').injective).mpr hδ₀c
  apply mul_left_cancel₀ (pow_ne_zero f.totalDegree hδF')
  rw[mul_zero,bF _ δ₀ hδ₀c G β f];change aeval β ((hq f).map Hx)=0
  obtain⟨U,hU⟩:=h5 f hf
  rw[hU,Polynomial.map_mul,map_mul,show P.map Hx=Pc from rfl,hPc_β,zero_mul]
 have Hr : 𝔭 ≤ RingHom.ker (_a α).toRingHom:=by
  rw[← Hd];exact Ideal.span_le.mpr fun f hf=>h0 f hf
 exact fun f hf=>Hr hf
private def bH(z:ℤ):Bool:=Int.casesOn z (fun n=>Nat.beq n 0) (fun _=>false)
private lemma bI(z:ℤ):bH z=true↔z=0:=by
 cases z with
 | ofNat n=>
  cases n with
  | zero=>simp[bH]
  | succ m=>exact Iff.intro (fun h=>nomatch h) (fun h=>nomatch h)
 | negSucc n=>simp[bH]
private def bJ(p:List ℤ)(i:ℕ):ℤ:=(p[i]?).getD 0
private def bK(p:List ℕ)(i:ℕ):ℕ:=(p[i]?).getD 0
private def bL(d:ℕ)(p q:List ℤ):List ℤ:=(List.range d).map fun i=>bJ p i+bJ q i
private def bM(c:ℤ)(d:ℕ)(p:List ℤ):List ℤ:=(List.range d).map fun i=>c*bJ p i
private def bN(d:ℕ)(c:ℤ):List ℤ:=(List.range d).map fun i=>if Nat.beq i 0 then c else 0
private def bO(cs p:List ℤ):List ℤ:=
 let top:=bJ p (cs.length-1)
 (List.range cs.length).map fun i=>(if Nat.beq i 0 then 0 else bJ p (i-1))-top*bJ cs i
private def bP(cs f:List ℤ):List ℤ:=
 f.foldr (fun c acc=>bL cs.length (bN cs.length c) (bO cs acc))
  (bN cs.length 0)
private def bQ(cs p q:List ℤ):List ℤ:=
 p.foldr (fun c acc=>bL cs.length (bM c cs.length q) (bO cs acc))
  (bN cs.length 0)
private def bR(p:List ℤ):Bool:=p.foldl (fun b c=>b&&bH c) true
private def bS(B k:ℕ):List (List ℤ):=
 (List.range k).foldl
  (fun acc _=>acc.foldr (fun tl out=>((List.range (2*B+1)).map fun(u:ℕ)=>((u:ℤ)-(B:ℤ))::tl)++out) [])
  [ [] ]
private def bT(cs:List ℤ):ℕ:=(2*(1+cs.foldl (fun s c=>s+c.natAbs) 0))^cs.length
private def bU(cs:List ℤ):Bool:=
 let d:=cs.length
 let B:=bT cs
 Nat.ble 1 d&&
  ((List.range d).drop 1).foldl
   (fun ok k=>ok&&(bS B k).foldl (fun ok2 gs=>ok2 && !(bR (bP gs (cs++[1])))) true)
   true
private def bV(u:List (List ℤ))(j:ℕ):List ℤ:=(u[j]?).getD []
private def bW(d p:ℕ)(u v:List (List ℤ)):List (List ℤ):=(List.range p).map fun j=>bL d (bV u j) (bV v j)
private def bX(cs:List ℤ)(p q:ℕ)(u:List (List ℤ)):List (List ℤ):=
 let top:=bV u (p-1)
 (List.range p).map fun j=>
  if Nat.beq j 0 then bM (q:ℤ) cs.length top else bL cs.length (bV u (j-1)) []
private def bY(cs:List ℤ)(p q:ℕ)(u v:List (List ℤ)):List (List ℤ):=
 u.foldr
  (fun c acc=>bW cs.length p ((List.range p).map fun j=>bQ cs c (bV v j)) (bX cs p q acc))
  []
private def b0(cs:List ℤ)(p:ℕ)(c:ℤ):List (List ℤ):=(List.range p).map fun j=>if Nat.beq j 0 then bP cs [c] else bN cs.length 0
private def b1(cs:List ℤ)(p q:ℕ)(w:ℕ × List ℤ):Bool:=
 let gen:List (List ℤ):=
  (List.range p).map fun j=>
   if Nat.beq j 0 then bP cs [0,(w.1:ℤ)]
   else if Nat.beq j 1 then bP cs [1]
   else bN cs.length 0
 let ev:List (List ℤ):=
  (w.2++[1]).foldr (fun c acc=>bW cs.length p (b0 cs p c) (bY cs p q gen acc))
   []
 Nat.ble 2 p&&Nat.beq w.2.length (cs.length*p)&&bU w.2&&
  ev.foldl (fun b row=>b&&bR (bP cs row)) true
private abbrev b2:Type:=ℕ × List ℤ
private def b3(x:b2):Bool:=Nat.ble 1 x.1
private def b4(d:ℕ):b2:=(1,bN d 0)
private def b5(cs:List ℤ):b2:=(1,bP cs [1])
private def b6(cs:List ℤ)(z:ℤ):b2:=(1,bP cs [z])
private def b7(d:ℕ)(x y:b2):b2:=(x.1*y.1,bL d (bM (y.1:ℤ) d x.2) (bM (x.1:ℤ) d y.2))
private def b8(cs:List ℤ)(x y:b2):b2:=(x.1*y.1,bQ cs x.2 y.2)
private def b9(cs:List ℤ)(x:b2)(e:ℕ):b2:=(List.range e).foldl (fun acc _=>b8 cs acc x) (b5 cs)
private def b_(cs:List ℤ)(x:b2):Bool:=Nat.ble 1 x.1&&bR (bP cs x.2)
private def b'(cs':List ℤ)(f:List ℤ)(x:b2):b2:=f.foldr (fun c acc=>b7 cs'.length (b6 cs' c) (b8 cs' x acc)) (b4 cs'.length)
private def ca(cs':List ℤ)(emb x:b2):b2:=
 let v:=b' cs' x.2 emb
 (x.1*v.1,v.2)
private abbrev cb:Type:=List (List ℕ × b2)
private def cc(f:cb):Bool:=f.foldl (fun b t=>b&&b3 t.2) true
private def cd(k:ℕ)(e:List ℕ):List ℕ:=(List.range k).map fun i=>bK e i
private def cg(_cs:List ℤ)(k:ℕ)(c:b2):cb:=[(cd k [],c)]
private def ci(cs:List ℤ)(k i:ℕ):cb:=[((List.range k).map fun j=>if Nat.beq j i then 1 else 0,b5 cs)]
private def cj(f:cb):cb:=f.map fun t=>(t.1,(t.2.1,t.2.2.map Neg.neg))
private def ck(cs:List ℤ)(k:ℕ)(f g:cb):cb:=
 f.foldr
  (fun t1 acc=>(g.map fun t2=>((List.range k).map fun i=>bK t1.1 i+bK t2.1 i,b8 cs t1.2 (t2.2.1,bP cs t2.2.2)))++acc)
  []
private def cm(cs:List ℤ)(k:ℕ)(f:cb)(n:ℕ):cb:=(List.range n).foldl (fun acc _=>ck cs k acc f) (cg cs k (b5 cs))
private def cn(a b:List ℕ):Bool:=
 Nat.beq a.length b.length&&
  (List.range a.length).foldl (fun ok i=>ok&&Nat.beq (bK a i) (bK b i)) true
private lemma co(a b:List ℕ):cn a b=true↔a=b:=by
 simp only[cn,and_eq_true,beq_eq]
 have h0 : ∀(n:ℕ) (init:Bool),(List.range n).foldl (fun ok i=>ok&&Nat.beq (bK a i) (bK b i)) init=true↔
    init=true ∧ ∀ i < n,bK a i=bK b i:=by
  intro n;induction n with
  | zero=>simp
  | succ n ih=>
    intro init
    rw[range_succ,foldl_append,foldl_cons,foldl_nil,and_eq_true,ih,beq_eq]
    exact⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨h1,fun i hi=>by
      rcases eq_or_lt_of_le (lt_succ_iff.mp hi) with rfl | hlt
      · exact h3
      · exact h2 i hlt⟩,
     fun ⟨h1,h2⟩=>⟨⟨h1,fun i hi=>h2 i (by omega)⟩,h2 n (Nat.lt_succ_self n)⟩⟩
 rw[h0 a.length true];simp only[true_and]
 refine⟨fun ⟨hlen,hall⟩=>List.ext_getElem hlen fun i hia hib => ?_,fun h=>by subst h;exact⟨rfl,fun _ _=>rfl⟩⟩
 have:=hall i hia
 simpa [bK,hia,hib] using this
private def cp(cs:List ℤ)(k:ℕ)(f:cb)(e:List ℕ):b2:=
 f.foldl
  (fun acc t=>
   if cn (cd k t.1) e then b7 cs.length acc (t.2.1,bP cs t.2.2) else acc)
  (b4 cs.length)
private def cq(cs:List ℤ)(k:ℕ)(f:cb):Bool:=f.foldl (fun b t=>b&&b_ cs (cp cs k f (cd k t.1))) true
private def ct(cs:List ℤ)(k:ℕ)(f g:cb):Bool:=cq cs k (f++cj g)
private def cu(cs:List ℤ)(k:ℕ)(as fs:List cb):cb:=(List.zip as fs).foldl (fun acc af=>ck cs k af.1 af.2++acc) []
private def cv(cs':List ℤ)(emb:b2)(k:ℕ)(αs:List b2)(f:cb):b2:=
 f.foldl
  (fun acc t=>
   let mon:=(List.range k).foldl
    (fun pr i=>b8 cs' pr (b9 cs' ((αs[i]?).getD (b4 cs'.length)) (bK t.1 i)))
    (b5 cs')
   b7 cs'.length acc (b8 cs' (ca cs' emb t.2) mon))
  (b4 cs'.length)
private abbrev cw:Type:=ℕ × List cb × cb × cb×ℕ×ℕ×ℕ
private abbrev cx:Type:=List (List cb × cw)
private def cy{α : Type}[DecidableEq α] (x : α)(l:List α):Bool:=l.foldl (fun b y=>b||if x=y then true else false) false
private lemma cz{α : Type}[DecidableEq α] (x : α)(l:List α) : cy x l=true↔x∈l:=by
 unfold cy
 have h : ∀(m:List α) (init:Bool),m.foldl (fun b y=>b||if x=y then true else false) init=true↔
    init=true∨x∈m:=by
  intro m;induction m with
  | nil=>simp
  | cons y m ih=>
    intro init;rw[foldl_cons,ih]
    by_cases h0:x=y <;> [simp[h0];simp[h0] ]
 simpa using h l false
private def cA(fs:List cb):Bool:=fs.foldl (fun ok f=>ok&&cc f) true
private def cB(cs:List ℤ)(S:List (ℕ×ℕ))(k:ℕ)
  (proved:List (List cb))(step:List cb × cw):List (List cb):=
 let gs:=step.1
 let tag:=step.2.1
 let as:=step.2.2.1
 let u:=step.2.2.2.1
 let v:=step.2.2.2.2.1
 let m:=step.2.2.2.2.2.1
 let pq:=step.2.2.2.2.2.2
 let ok:Bool:=
  if Nat.beq tag 0 then
   cA gs&&cA as&&
    ct cs k (cg cs k (b6 cs 1)) (cu cs k as gs)
  else if Nat.beq tag 1 then
   cA gs&&cc u&&cc v&&cA as&&
    ct cs k (cm cs k (ck cs k u v) (m+1)) (cu cs k as gs)&&
    cy (u::gs) proved&&cy (v::gs) proved
  else
   cy pq S&&
    cA gs&&cc u&&cc v&&cA as&&
    ct cs k
     (cm cs k ((cm cs k u pq.1)++(cj (ck cs k (cg cs k (b6 cs (pq.2:ℤ))) (cm cs k v pq.1)))) (m+1))
     (cu cs k as gs)&&
    cy (v::gs) proved
 if ok then gs::proved else proved
private def cC(cs:List ℤ)(S:List (ℕ×ℕ))(k:ℕ)(fs:List cb)
  (cert:cx):Bool:=
 cy fs (cert.foldl (cB cs S k) [])
private abbrev cD:Type:=List ℤ × b2 × List b2 × List (ℕ × List ℤ)
private def cE(d:ℕ)(x:b2):Bool:=b3 x&&Nat.ble x.2.length d
private def cF(cs:List ℤ)(S:List (ℕ×ℕ))(k:ℕ)(fs:List cb)
  (w:cD):Bool:=
 let cs':=w.1
 let emb:=w.2.1
 let αs:=w.2.2.1
 let ws:=w.2.2.2
 bU cs'&&b3 emb&&b_ cs' (b' cs' (cs++[1]) emb)&&
  Nat.beq αs.length k && αs.foldl (fun b x=>b&&cE cs'.length x) true&&
  fs.foldl (fun b f=>b&&b_ cs' (cv cs' emb k αs f)) true&&
  Nat.beq ws.length S.length&&
  (List.zip S ws).foldl (fun b sw=>b&&b1 cs' sw.1.1 sw.1.2 sw.2) true
private lemma cG{α β γ : Type}[_y α] [_y β] [_y γ]
  {f : α → List β}{g : α × β → γ}(hf:Primrec f)(hg:Primrec g) :
  Primrec (fun a=>(f a).map fun b=>g (a,b)):=
 _Y hf hg.to₂
private lemma cH{α β γ : Type}[_y α] [_y β] [_y γ]
  {f : α → List β}{z : α → γ}{g : α × γ × β → γ}
  (hf:Primrec f)(hz:Primrec z)(hg:Primrec g) :
  Primrec (fun a=>(f a).foldl (fun acc b=>g (a,acc,b)) (z a)):=
 _X hf hz hg.to₂
private lemma cI{α β γ : Type}[_y α] [_y β] [_y γ]
  {f : α → List β}{z : α → γ}{g : α × β × γ → γ}
  (hf:Primrec f)(hz:Primrec z)(hg:Primrec g) :
  Primrec (fun a=>(f a).foldr (fun b acc=>g (a,b,acc)) (z a)):=
 Primrec.list_foldr hf hz hg.to₂
private lemma cJ{α β : Type}[_y α] [_y β]
  {c : α → Bool}{t f : α → β}(hc:Primrec c)(ht:Primrec t)(hf:Primrec f) :
  Primrec (fun a=>if c a=true then t a else f a):=
 (_c hc ht hf).of_eq fun a=>by cases c a <;> rfl
private lemma cK{α β γ : Type}[_y α] [_y β] [_y γ]
  {o : α → Option β}{h1 : α → γ}{h2 : α × β → γ}
  (ho:Primrec o)(h0:Primrec h1)(h3:Primrec h2) :
  Primrec (fun a => @Option.casesOn β (fun _ => γ) (o a) (h1 a) fun b=>h2 (a,b)):=
 Primrec.option_casesOn ho h0 h3.to₂
private lemma cL{α β : Type}[_y α] [_y β]
  {f : α → ℕ}{z : α → β}{s : α × ℕ → β}
  (hf:Primrec f)(hz:Primrec z)(hs:Primrec s) :
  Primrec (fun a => @Nat.casesOn (fun _ => β) (f a) (z a) fun n=>s (a,n)):=
 Primrec.nat_casesOn hf hz hs.to₂
private lemma cM(n:ℕ):encode (Int.ofNat n)=2*n:=by
 change Nat.bit false n=2*n;simp[Nat.bit]
private lemma cN(m:ℕ):encode (Int.negSucc m)=2*m+1:=by
 change Nat.bit true m=2*m+1;simp[Nat.bit]
private lemma cO{α β : Type}[_y α] [_y β] {f : α → ℤ}{h1 : α × ℕ → β}{h2 : α × ℕ → β} (hf:Primrec f)(h5:Primrec h1)(h6:Primrec h2) :
  Primrec (fun a => @Int.casesOn (fun _ => β) (f a) (fun n=>h1 (a,n)) fun m=>h2 (a,m)):=by
 have h4:Primrec (fun a=>encode (f a)):=_U.comp hf
 have h0:Primrec (fun a=>encode (f a)/2):=Primrec.nat_div.comp h4 (_k 2)
 have h3:Primrec (fun a=>encode (f a) % 2):=Primrec.nat_mod.comp h4 (_k 2)
 refine (Primrec.ite (Primrec.eq.comp h3 (_k 0)) (h5.comp (_p _i h0)) (h6.comp (_p _i h0))).of_eq fun a => ?_
 cases f a with
 | ofNat n=>
   have he:=cM n
   show (if encode (Int.ofNat n) % 2=0 then h1 (a,encode (Int.ofNat n)/2) else h2 (a,encode (Int.ofNat n)/2))=h1 (a,n)
   rw[he,Nat.mul_mod_right,if_pos rfl,Nat.mul_div_right n (by omega:0<2)]
 | negSucc m=>
   have he:=cN m
   show (if encode (Int.negSucc m) % 2=0 then h1 (a,encode (Int.negSucc m)/2) else h2 (a,encode (Int.negSucc m)/2))=h2 (a,m)
   rw[he,if_neg (by omega),show (2*m+1)/2=m by omega]
private lemma cP:Primrec Int.ofNat:=
 (_N.comp (_W.comp (_S.comp (_k 2) _i))
  (_k 0)).of_eq fun n=>by
   change (decode (α := ℤ) (2*n)).getD 0=Int.ofNat n
   rw[← cM n,encodek];rfl
private lemma cQ:Primrec Int.negSucc:=
 (_N.comp (_W.comp (_P.comp (_S.comp (_k 2) _i)))
  (_k 0)).of_eq fun m=>by
   change (decode (α := ℤ) (2*m+1)).getD 0=Int.negSucc m
   rw[← cN m,encodek];rfl
private lemma cR:Primrec (Neg.neg:ℤ→ℤ):=by
 have h:(Neg.neg:ℤ→ℤ)=fun z=>
   Int.casesOn z (fun n=>Nat.casesOn n (Int.ofNat 0) (fun m=>Int.negSucc m))
    (fun m=>Int.ofNat (m+1)):=by
  ext z;cases z with
  | ofNat n=>cases n <;> rfl
  | negSucc m=>rfl
 exact (cO (α := ℤ) (β := ℤ) _i (cL (α := ℤ×ℕ) (β := ℤ) _2 (_k (Int.ofNat 0)) (cQ.comp _2))
  (cP.comp (_P.comp _2))).of_eq fun z=>by
  cases z with | ofNat n=>cases n <;> rfl | negSucc _=>rfl
private lemma cT:Primrec Int.natAbs:=by
 exact (cO (α := ℤ) (β := ℕ) _i _2 (_P.comp _2)).of_eq fun z=>by cases z <;> rfl
private lemma cU:Primrec₂ ((· + ·):ℤ→ℤ→ℤ):=by
 have h:(fun p:ℤ×ℤ=>p.1+p.2)=fun p=>
   Int.casesOn p.1
     (fun a=>Int.casesOn p.2 (fun b=>Int.ofNat (a+b)) (fun b=>Int.subNatNat a (b+1)))
     (fun a=>Int.casesOn p.2 (fun b=>Int.subNatNat b (a+1))
      (fun b=>Int.negSucc (a+b+1))):=by
  ext ⟨x,y⟩;cases x <;> cases y <;> rfl
 have h0:Primrec₂ Int.subNatNat:=by
  have hs:(fun p:ℕ×ℕ=>Int.subNatNat p.1 p.2)=fun p=>
     if p.2 ≤ p.1 then Int.ofNat (p.1-p.2) else Int.negSucc (p.2-p.1-1):=by
   ext ⟨a,b⟩;simp only[Int.subNatNat]
   by_cases h1:b ≤ a
   · rw[if_pos h1,show b-a=0 by omega]
   · rw[if_neg h1];obtain⟨k,hk⟩ : ∃ k,b-a=k+1:=⟨b-a-1,by omega⟩
     simp[hk]
  change Primrec (fun p:ℕ×ℕ=>Int.subNatNat p.1 p.2);rw[hs]
  exact Primrec.ite (Primrec.nat_le.comp _2 _1)
   (cP.comp (_R.comp _1 _2))
   (cQ.comp (_R.comp (_R.comp _2 _1) (_k 1)))
 exact (cO (α := ℤ×ℤ) (β := ℤ) _1 (cO (α := (ℤ×ℤ)×ℕ) (β := ℤ) _B (cP.comp (_Q.comp _B _2)) (h0.comp _B (_P.comp _2)))
  (cO (α := (ℤ×ℤ)×ℕ) (β := ℤ) _B (h0.comp _2 (_P.comp _B)) (cQ.comp (_P.comp (_Q.comp _B _2))))).of_eq
  fun p=>(congr_fun h p).symm
private lemma cV:Primrec₂ ((· - ·):ℤ→ℤ→ℤ):=by
 have h:(fun p:ℤ×ℤ=>p.1-p.2)=fun p=>p.1 + -p.2:=by ext ⟨a,b⟩;exact sub_eq_add_neg a b
 change Primrec (fun p:ℤ×ℤ=>p.1-p.2);rw[h]
 exact cU.comp _1 (cR.comp _2)
private lemma cW:Primrec₂ ((· * ·):ℤ→ℤ→ℤ):=by
 have h:(fun p:ℤ×ℤ=>p.1*p.2)=fun p=>
   Int.casesOn p.1
    (fun a=>Int.casesOn p.2 (fun b=>Int.ofNat (a*b)) (fun b => -(Int.ofNat (a*(b+1)))))
    (fun a=>Int.casesOn p.2 (fun b => -(Int.ofNat ((a+1)*b)))
     (fun b=>Int.ofNat ((a+1)*(b+1)))):=by
  ext ⟨x,y⟩;cases x <;> cases y <;> simp only[Int.ofNat_eq_natCast,Int.negSucc_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_one] <;> ring
 exact (cO (α := ℤ×ℤ) (β := ℤ) _1 (cO (α := (ℤ×ℤ)×ℕ) (β := ℤ) _B (cP.comp (_S.comp _B _2)) (cR.comp (cP.comp (_S.comp _B (_P.comp _2)))))
  (cO (α := (ℤ×ℤ)×ℕ) (β := ℤ) _B (cR.comp (cP.comp (_S.comp (_P.comp _B) _2))) (cP.comp (_S.comp (_P.comp _B) (_P.comp _2))))).of_eq
  fun p=>(congr_fun h p).symm
private lemma cX:Primrec₂ ((· ^ ·):ℕ→ℕ→ℕ):=by
 have h:(fun p:ℕ×ℕ=>p.1^p.2)=
   fun p=>(List.range p.2).foldl (fun acc _=>acc*p.1) 1:=by
  ext ⟨a,b⟩;simp only
  induction b with
  | zero=>simp
  | succ b ih=>rw[range_succ,foldl_append,foldl_cons,foldl_nil,← ih,pow_succ]
 change Primrec (fun p:ℕ×ℕ=>p.1^p.2);rw[h]
 exact cH (_G.comp _2) (_k 1)
  (_S.comp _C _A)
private lemma cY:Primrec₂ Bool.and:=(cJ _1 _2 (_k false)).of_eq fun ⟨a,b⟩=>by cases a <;> rfl
private lemma c0:Primrec₂ Bool.or:=(cJ _1 (_k true) _2).of_eq fun ⟨a,b⟩=>by cases a <;> rfl
private lemma c3:Primrec₂ Nat.beq:=by
 have h:(fun p:ℕ×ℕ=>Nat.beq p.1 p.2)=fun p=>if p.1=p.2 then true else false:=by
  ext ⟨a,b⟩;by_cases h0:a=b;(subst h0;simp);(rw[if_neg h0];apply eq_false_iff.mpr;intro h;exact h0 (Nat.eq_of_beq_eq_true h))
 change Primrec (fun p:ℕ×ℕ=>Nat.beq p.1 p.2);rw[h]
 exact Primrec.ite (Primrec.eq.comp _1 _2)
  (_k true) (_k false)
private lemma c4:Primrec₂ Nat.ble:=by
 have h:(fun p:ℕ×ℕ=>Nat.ble p.1 p.2)=fun p=>if p.1 ≤ p.2 then true else false:=by
  ext ⟨a,b⟩;by_cases h0:a ≤ b
  · rw[if_pos h0,ble_eq.mpr h0]
  · rw[if_neg h0];exact eq_false_iff.mpr fun h=>h0 (ble_eq.mp h)
 change Primrec (fun p:ℕ×ℕ=>Nat.ble p.1 p.2);rw[h]
 exact Primrec.ite (Primrec.nat_le.comp _1 _2)
  (_k true) (_k false)
private lemma c5{α : Type}[_y α] (d : α) :
  Primrec₂ (fun(l:List α) (i:ℕ)=>(l[i]?).getD d):=
 _N.comp (Primrec.list_getElem?.comp _1 _2) (_k d)
private lemma c6:Primrec bH:=by
 have h:bH=fun z=>if z=0 then true else false:=by
  ext z;by_cases hz:z=0
  · rw[if_pos hz,(bI z).mpr hz]
  · rw[if_neg hz];exact eq_false_iff.mpr fun h=>hz ((bI z).mp h)
 rw[h]
 exact Primrec.ite (Primrec.eq.comp _i (_k 0))
  (_k true) (_k false)
private lemma c7{α : Type}[_y α] [DecidableEq α] :
  Primrec₂ (cy (α := α)):=
 cH _2 (_k false)
  (c0.comp _C (Primrec.ite (Primrec.eq.comp _A _D) (_k true) (_k false)))
private lemma c8{α β : Type}[_y α] [_y β] : Primrec₂ (List.zip (α := α) (β := β)):=by
 have h':(fun p:List α × List β => List.zip p.1 p.2)=fun p=>
   (List.range (if p.1.length ≤ p.2.length then p.1.length else p.2.length)).foldl
    (fun acc i=>Option.casesOn p.1[i]? acc fun a=>Option.casesOn p.2[i]? acc fun b=>acc++[(a,b)])
    []:=by
  ext ⟨l1,l2⟩;simp only
  have h4:(if l1.length ≤ l2.length then l1.length else l2.length)=min l1.length l2.length:=(min_def l1.length l2.length).symm
  rw[h4]
  have h3 : ∀ k ≤ min l1.length l2.length,(List.range k).foldl
     (fun acc i=>Option.casesOn l1[i]? acc fun a=>Option.casesOn l2[i]? acc fun b=>acc++[(a,b)]) []=
    (l1.take k).zip (l2.take k):=by
   intro k;induction k with
   | zero=>simp
   | succ k ih=>
     intro hk
     have h1:k < l1.length:=by omega
     have h2:k < l2.length:=by omega
     rw[range_succ,foldl_append,foldl_cons,foldl_nil,ih (by omega)];simp only[List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2]
     rw[List.take_succ_eq_append_getElem h1,List.take_succ_eq_append_getElem h2,
      List.zip_append (by simp;omega),List.zip_cons_cons,List.zip_nil_left]
  rw[h3 _ le_rfl]
  have h5 : ∀(a:List α) (b:List β),(a.take (min a.length b.length)).zip (b.take (min a.length b.length))=a.zip b:=by
   intro a;induction a with
   | nil=>simp
   | cons x a ih=>
     intro b;cases b with
     | nil=>simp
     | cons y b=>simp[Nat.succ_min_succ,ih b]
  rw[h5 l1 l2]
 change Primrec (fun p:List α × List β => List.zip p.1 p.2);rw[h']
 have h0:Primrec (fun p:List α × List β =>
   if p.1.length ≤ p.2.length then p.1.length else p.2.length):=
  Primrec.ite (Primrec.nat_le.comp (_E.comp _1) (_E.comp _2))
   (_E.comp _1) (_E.comp _2)
 exact (cH (_G.comp h0) (_k []) (cK (Primrec.list_getElem?.comp _A _D) _C (cK (Primrec.list_getElem?.comp (_2.comp _A) _4) _3 (_J.comp
     (_1.comp (_2.comp _A))
     (_H.comp (_p _B _2) (_k [])))))).of_eq fun _=>rfl
private lemma c9{α : Type}[_y α] :
 Primrec (fun l:List α => l.drop 1):=Primrec.list_tail.of_eq fun l=>by cases l <;> rfl
private lemma c_{σ : Type}[_y σ]{d : σ → ℕ}{p q : σ → List ℤ}
  (hd:Primrec d)(hp:Primrec p)(hq:Primrec q) :
  Primrec (fun s=>bL (d s) (p s) (q s)):=
 cG (_G.comp hd)
  (cU.comp ((c5 0).comp (hp.comp _1) _2) ((c5 0).comp (hq.comp _1) _2))
private lemma da{σ : Type}[_y σ]{c : σ → ℤ}{d : σ → ℕ}
  {p : σ → List ℤ}(hc:Primrec c)(hd:Primrec d)(hp:Primrec p) :
  Primrec (fun s=>bM (c s) (d s) (p s)):=
 cG (_G.comp hd)
  (cW.comp (hc.comp _1) ((c5 0).comp (hp.comp _1) _2))
private lemma db{σ : Type}[_y σ]{d : σ → ℕ}{c : σ → ℤ}
  (hd:Primrec d)(hc:Primrec c):Primrec (fun s=>bN (d s) (c s)):=
 cG (_G.comp hd)
  (cJ (c3.comp _2 (_k 0)) (hc.comp _1) (_k 0))
private lemma dc{σ : Type}[_y σ]{cs p : σ → List ℤ} (h1:Primrec cs)(hp:Primrec p):Primrec (fun s=>bO (cs s) (p s)):=by
 have h0:Primrec (fun s=>bJ (p s) ((cs s).length-1)):=(c5 0).comp hp (_R.comp (_E.comp h1) (_k 1))
 exact cG (β := ℕ) (γ := ℤ) (_G.comp (_E.comp h1)) <|
  cV.comp
  (cJ (c3.comp _2 (_k 0)) (_k 0) ((c5 0).comp (hp.comp _1) (_R.comp _2 (_k 1))))
  (cW.comp (h0.comp _1) ((c5 0).comp (h1.comp _1) _2))
private lemma dd{σ : Type}[_y σ]{cs f : σ → List ℤ}
  (h0:Primrec cs)(hf:Primrec f):Primrec (fun s=>bP (cs s) (f s)):=
 cI hf (db (_E.comp h0) (_k 0))
  (c_ (_E.comp (h0.comp _1)) (db (_E.comp (h0.comp _1)) _C) (dc (h0.comp _1) _D))
private lemma de{σ : Type}[_y σ]{cs p q : σ → List ℤ}
  (h0:Primrec cs)(hp:Primrec p)(hq:Primrec q) :
  Primrec (fun s=>bQ (cs s) (p s) (q s)):=
 cI hp (db (_E.comp h0) (_k 0))
  (c_ (_E.comp (h0.comp _1)) (da _C (_E.comp (h0.comp _1)) (hq.comp _1)) (dc (h0.comp _1) _D))
private lemma dg:Primrec bR:=
 cH _i (_k true)
  (cY.comp _C (c6.comp _D))
private lemma dh:Primrec (Nat.cast:ℕ→ℤ):=cP.of_eq fun _=>rfl
private lemma di:Primrec bU:=by
 have h1:Primrec bT:=
  cX.comp
   (_S.comp (_k 2) (_Q.comp (_k 1) (cH _i (_k 0) (_Q.comp _C (cT.comp _D)))))
   _E
 have h0:Primrec (fun q:ℕ × List (List ℤ)=>
   q.2.foldr (fun tl out=>((List.range (2*q.1+1)).map fun(u:ℕ)=>((u:ℤ)-(q.1:ℤ))::tl)++out) []):=
  Primrec.list_foldr _2 (_k [])
   (_J.comp (_Y (_G.comp (_Q.comp (_S.comp (_k 2) _A) (_k 1))) (_H.comp (cV.comp (dh.comp _2) (dh.comp (_1.comp _A))) _3).to₂) _D).to₂
 have h2:Primrec (fun p:ℕ×ℕ=>bS p.1 p.2):=
  _X (_G.comp _2) (_k [ [] ])
   (h0.comp (_p _A _C)).to₂
 refine cY.comp (c4.comp (_k 1) _E) ?_
 have h3:Primrec (fun q:List ℤ×ℕ=>
   (bS (bT q.1) q.2).foldl
    (fun ok2 gs=>ok2 && !(bR (bP gs (q.1++[1])))) true):=
  _X
   (h2.comp (_p (h1.comp _1) _2))
   (_k true)
   (cY.comp _C (_T.comp (dg.comp (dd _D (_J.comp _A (_k [1])))))).to₂
 exact _X
  ((c9 (α := ℕ)).comp (_G.comp (_E (α := ℤ))))
  (_k true)
  (cY.comp _C (h3.comp (_p _1 _D))).to₂
private lemma dj : Primrec (fun t:List ℤ×ℕ×ℕ×(ℕ × List ℤ)=> b1 t.1 t.2.1 t.2.2.1 t.2.2.2):=by
 have h1:Primrec (fun s:ℕ×ℕ × List (List ℤ) × List (List ℤ)=>
   bW s.1 s.2.1 s.2.2.1 s.2.2.2):=
  cG (_G.comp _C)
   (c_ _A ((c5 []).comp (_1.comp _4) _2) ((c5 []).comp (_2.comp _4) _2))
 have h0:Primrec (fun s:List ℤ×ℕ×ℕ × List (List ℤ)=>
   bX s.1 s.2.1 s.2.2.1 s.2.2.2):=
  cG (_G.comp _C)
   (cJ (c3.comp _2 (_k 0)) (da (cP.comp (_1.comp _4)) (_E.comp _A) ((c5 []).comp (_2.comp _4) (_R.comp _3 (_k 1)))) (c_ (_E.comp _A)
     ((c5 []).comp (_2.comp _4) (_R.comp _2 (_k 1)))
     (_k [])))
 have h2:Primrec (fun s:List ℤ×ℕ×ℕ × List (List ℤ) × List (List ℤ)=>
   bY s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2):=
  cI
   (_1.comp _6)
   (_k [])
   (h1.comp (_p (_E.comp _A) (_p _3 (_p (cG (_G.comp _3) (de (_1.comp _A) _3 ((c5 []).comp (_2.comp (_2.comp (_2.comp (_2.comp _A)))) _2)))
      (h0.comp (_p _A (_p _3 (_p (_1.comp _4) _D))))))))
 have h5:Primrec (fun t:List ℤ×ℕ×ℕ×(ℕ × List ℤ)=>t.1):=_1
 have hp:Primrec (fun t:List ℤ×ℕ×ℕ×(ℕ × List ℤ)=>t.2.1):=_C
 have hq:Primrec (fun t:List ℤ×ℕ×ℕ×(ℕ × List ℤ)=>t.2.2.1):=_5
 have ha:Primrec (fun t:List ℤ×ℕ×ℕ×(ℕ × List ℤ)=>t.2.2.2.1):=_1.comp _6
 have h6:Primrec (fun t:List ℤ×ℕ×ℕ×(ℕ × List ℤ)=>t.2.2.2.2):=_2.comp _6
 have h3:Primrec (fun t:List ℤ×ℕ×ℕ×(ℕ × List ℤ)=>
   (List.range t.2.1).map fun j=>
    if Nat.beq j 0 then bP t.1 [0,(t.2.2.2.1:ℤ)]
    else if Nat.beq j 1 then bP t.1 [1]
    else bN t.1.length 0):=
  cG (_G.comp hp)
   (cJ (c3.comp _2 (_k 0)) (dd (h5.comp _1) (_H.comp (_k 0) (_H.comp (cP.comp (ha.comp _1)) (_k [])))) (cJ (c3.comp _2 (_k 1))
     (dd (h5.comp _1) (_k [1]))
     (db (_E.comp (h5.comp _1)) (_k 0))))
 have h4:=cI
  (_J.comp h6 (_k [1])) (_k [])
  (h1.comp (_p (_E.comp (h5.comp _1)) (_p (hp.comp _1) (_p (cG (_G.comp (hp.comp _1)) (cJ (c3.comp _2 (_k 0)) (dd (h5.comp _A) (_H.comp _3
         (_k [])))
       (db (_E.comp (h5.comp _A)) (_k 0))))
     (h2.comp (_p (h5.comp _1) (_p (hp.comp _1) (_p (hq.comp _1) (_p (h3.comp _1) _D)))))))))
 exact cY.comp
  (cY.comp (cY.comp (c4.comp (_k 2) hp) (c3.comp (_E.comp h6) (_S.comp (_E.comp h5) hp))) (di.comp h6))
  (cH h4 (_k true) (cY.comp _C (dg.comp (dd (h5.comp _1) _D))))
private lemma dk:Primrec (fun s:ℕ × b2 × b2=>b7 s.1 s.2.1 s.2.2):=by
 have hd:Primrec (fun s:ℕ × b2 × b2=>s.1):=_1
 have hx:Primrec (fun s:ℕ × b2 × b2=>s.2.1):=_C
 have hy:Primrec (fun s:ℕ × b2 × b2=>s.2.2):=_D
 exact _p (_S.comp (_1.comp hx) (_1.comp hy))
  (c_ hd (da (cP.comp (_1.comp hy)) hd (_2.comp hx)) (da (cP.comp (_1.comp hx)) hd (_2.comp hy)))
private lemma dl:Primrec (fun s:List ℤ × b2 × b2=>b8 s.1 s.2.1 s.2.2):=by
 have h0:Primrec (fun s:List ℤ × b2 × b2=>s.1):=_1
 have hx:Primrec (fun s:List ℤ × b2 × b2=>s.2.1):=_C
 have hy:Primrec (fun s:List ℤ × b2 × b2=>s.2.2):=_D
 exact _p (_S.comp (_1.comp hx) (_1.comp hy))
  (de h0 (_2.comp hx) (_2.comp hy))
private lemma dm:Primrec (fun s:List ℤ × b2×ℕ=>b9 s.1 s.2.1 s.2.2):=
 cH
  (_G.comp _D)
  (_p (_k 1) (dd _1 (_k [1])))
  (dl.comp (_p _A (_p _C _3)))
private lemma dn:Primrec₂ b_:=
 cY.comp (c4.comp (_k 1) _C)
  (dg.comp (dd _1 _D))
private lemma dp :
  Primrec (fun s:List ℤ × List ℤ × b2=>b' s.1 s.2.1 s.2.2):=
 cI _C
  (_p (_k 1) (db (_E.comp _1) (_k 0)))
  (dk.comp (_p (_E.comp _A) (_p (_p (_k 1) (dd _A (_H.comp _C (_k [])))) (dl.comp (_p _A (_p _4 _D))))))
private lemma dq:Primrec cc:=
 cH _i (_k true)
  (cY.comp _C (c4.comp (_k 1) (_1.comp _6)))
private lemma dr:Primrec cA:=
 cH _i (_k true)
  (cY.comp _C (dq.comp _D))
private lemma ds{σ : Type}[_y σ]{cs : σ → List ℤ}{z : σ → ℤ}
  (h0:Primrec cs)(hz:Primrec z):Primrec (fun s=>b6 (cs s) (z s)):=
 _p (_k 1)
  (dd h0 (_H.comp hz (_k [])))
private lemma dt{σ : Type}[_y σ]{cs : σ → List ℤ}
  {k : σ → ℕ}{c : σ → b2}(_hcs:Primrec cs)(hk:Primrec k)(hc:Primrec c) :
  Primrec (fun s=>cg (cs s) (k s) (c s)):=
 _H.comp
  (_p (_Y (_G.comp hk) (_k 0).to₂) hc)
  (_k [])
private lemma dx :
  Primrec (fun s:List ℤ×ℕ×ℕ=>ci s.1 s.2.1 s.2.2):=
 _H.comp
  (_p (cG (_G.comp _C) (cJ (c3.comp _2 _4) (_k 1) (_k 0))) (_p (_k 1) (dd _1 (_k [1]))))
  (_k [])
private lemma dy:Primrec cj:=
 cG _i
  (_p _C (_p _5 (cG _6 (cR.comp _2))))
private lemma dz :
  Primrec (fun u:(List ℤ×ℕ)×(List ℕ × b2)×(List ℕ × b2)=>
   ((List.range u.1.2).map (fun i=>bK u.2.1.1 i+bK u.2.2.1 i),b8 u.1.1 u.2.1.2 (u.2.2.2.1,bP u.1.1 u.2.2.2.2))):=
 _p
  (cG (_G.comp _B) (_Q.comp ((c5 0).comp (_1.comp _3) _2) ((c5 0).comp (_1.comp _4) _2)))
  (dl.comp (_p _A (_p (_2.comp _C) (_p (_1.comp _6) (dd _A (_2.comp _6))))))
private lemma dA :
  Primrec (fun s:List ℤ×ℕ × cb × cb=>ck s.1 s.2.1 s.2.2.1 s.2.2.2):=
 (cI _5 (_k []) (_J.comp (cG (_2.comp _4) (dz.comp (_p (_p (_1.comp _A) (_1.comp (_2.comp _A))) (_p _3 _2)))) _D)).of_eq fun _=>rfl
private lemma dB :
  Primrec (fun s:List ℤ×ℕ × cb×ℕ=>cm s.1 s.2.1 s.2.2.1 s.2.2.2):=
 cH
  (_G.comp _6)
  (dt _1 _C (_p (_k 1) (dd _1 (_k [1]))))
  (dA.comp (_p _A (_p _3 (_p _C (_1.comp _4)))))
private lemma dC:Primrec₂ cd:=
 cG (_G.comp _1)
  ((c5 0).comp _B _2)
private lemma dD{σ : Type}[_y σ]{cs : σ → List ℤ}{k : σ → ℕ} {f : σ → cb}{e : σ → List ℕ}(h2:Primrec cs)(hk:Primrec k)(hf:Primrec f)
  (he:Primrec e):Primrec (fun s=>cp (cs s) (k s) (f s) (e s)):=by
 have h0:Primrec₂ cn:=by
  have h:(fun p:List ℕ × List ℕ=>cn p.1 p.2)=
     fun p=>if p.1=p.2 then true else false:=by
   ext ⟨a,b⟩;by_cases h1:a=b
   · rw[if_pos h1,(co a b).mpr h1]
   · rw[if_neg h1];exact eq_false_iff.mpr fun h=>h1 ((co a b).mp h)
  change Primrec (fun p:List ℕ × List ℕ=>cn p.1 p.2);rw[h]
  exact Primrec.ite (Primrec.eq.comp _1 _2) (_k true) (_k false)
 exact _X hf
  (_p (_k 1) (db (_E.comp h2) (_k 0)))
  (cJ (h0.comp (dC.comp (hk.comp _1) _5) (he.comp _1)) (dk.comp (_p (_E.comp (h2.comp _1)) (_p _C (_p (_1.comp _6)
       (dd (h2.comp _1) (_2.comp _6))))))
   _C).to₂
private lemma dE{σ : Type}[_y σ]{cs : σ → List ℤ}{k : σ → ℕ}
  {f : σ → cb}(h0:Primrec cs)(hk:Primrec k)(hf:Primrec f) :
  Primrec (fun s=>cq (cs s) (k s) (f s)):=
 _X hf (_k true)
  (cY.comp _C (dn.comp (h0.comp _1) (dD (h0.comp _1) (hk.comp _1) (hf.comp _1) (dC.comp (hk.comp _1) _5)))).to₂
private lemma dF{σ : Type}[_y σ]{cs : σ → List ℤ}{k : σ → ℕ}
  {f g : σ → cb}(h0:Primrec cs)(hk:Primrec k)(hf:Primrec f)(hg:Primrec g) :
  Primrec (fun s=>ct (cs s) (k s) (f s) (g s)):=
 dE h0 hk (_J.comp hf (dy.comp hg))
private lemma dG :
  Primrec (fun s:List ℤ×ℕ × cb × cb=>ct s.1 s.2.1 s.2.2.1 s.2.2.2):=
 dF _1 _C
  _5
  _6
private lemma dH :
  Primrec (fun s:List ℤ×ℕ × List cb × List cb=>cu s.1 s.2.1 s.2.2.1 s.2.2.2):=
 cH
  (c8.comp _5 _6)
  (_k [])
  (_J.comp (dA.comp (_p _A (_p _3 _D))) _C)
private lemma dI : Primrec (fun t:(List ℤ × List (ℕ×ℕ)×ℕ) × List (List cb)×(List cb × cw)=> cB t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2):=by
 let σ : Type:=(List ℤ × List (ℕ×ℕ)×ℕ) × List (List cb)×(List cb × cw)
 have h7:Primrec (fun t : σ => t.1.1):=_A
 have hS:Primrec (fun t : σ => t.1.2.1):=_3
 have hk:Primrec (fun t : σ => t.1.2.2):=_4
 have h8:Primrec (fun t : σ => t.2.1):=_C
 have hb:Primrec (fun t : σ => t.2.2.1):=_5
 have he:Primrec (fun t : σ => t.2.2.2):=_6
 have h4:=_1.comp he
 have h5:=_1.comp (_2.comp he)
 have hu:=_1.comp (_2.comp (_2.comp he))
 have hv:=_1.comp (_2.comp (_2.comp (_2.comp he)))
 have hm:=_1.comp (_2.comp (_2.comp
  (_2.comp (_2.comp he))))
 have h6:=_2.comp (_2.comp (_2.comp
  (_2.comp (_2.comp he))))
 have ha:=dH.comp (_p h7 (_p hk (_p h5 hb)))
 have h0:=cY.comp
  (cY.comp (dr.comp hb) (dr.comp h5))
  (dG.comp (_p h7 (_p hk (_p (dt h7 hk (ds h7 (_k 1))) ha))))
 have h2:=cY.comp
  (cY.comp (cY.comp (cY.comp (cY.comp (cY.comp (dr.comp hb) (dq.comp hu)) (dq.comp hv)) (dr.comp h5)) (dG.comp (_p h7 (_p hk (_p
     (dB.comp (_p h7 (_p hk (_p (dA.comp (_p h7 (_p hk (_p hu hv)))) (_P.comp hm)))))
     ha)))))
   ((c7 (α := List cb)).comp (_H.comp hu hb) h8))
  ((c7 (α := List cb)).comp (_H.comp hv hb) h8)
 have hf:=dB.comp (_p h7 (_p hk
  (_p hu (_1.comp h6))))
 have hd:=dB.comp (_p h7 (_p hk
  (_p hv (_1.comp h6))))
 have hc:=dt h7 hk
  (ds h7 (cP.comp (_2.comp h6)))
 have h1:=_J.comp hf
  (dy.comp (dA.comp (_p h7 (_p hk (_p hc hd)))))
 have h3:=cY.comp
  (cY.comp (cY.comp (cY.comp (cY.comp (cY.comp ((c7 (α := ℕ×ℕ)).comp h6 hS) (dr.comp hb)) (dq.comp hu)) (dq.comp hv)) (dr.comp h5))
   (dG.comp (_p h7 (_p hk (_p (dB.comp (_p h7 (_p hk (_p h1 (_P.comp hm))))) ha)))))
  ((c7 (α := List cb)).comp (_H.comp hv hb) h8)
 have h9:=cJ (c3.comp h4 (_k 0)) h0
  (cJ (c3.comp h4 (_k 1)) h2 h3)
 exact cJ h9 (_H.comp hb h8) h8
private lemma dJ :
  Primrec (fun s:(List ℤ × List (ℕ×ℕ)×ℕ × List cb) × cx=>cC s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2):=
 (c7 (α := List cb)).comp
  (_2.comp _4)
  (_X _2 (_k []) (dI.comp (_p (_p (_1.comp _A) (_p (_1.comp (_2.comp _A)) (_1.comp (_2.comp (_2.comp _A))))) _2)).to₂)
private lemma dK{σ : Type}[_y σ]{cs' : σ → List ℤ} {emb x : σ → b2}(h1:Primrec cs')(h0:Primrec emb)(hx:Primrec x) :
  Primrec (fun s=>ca (cs' s) (emb s) (x s)):=by
 have hv:Primrec (fun s=>b' (cs' s) (x s).2 (emb s)):=
  Primrec.list_foldr (_2.comp hx)
   (_p (_k 1) (db (_E.comp h1) (_k 0)))
   (dk.comp (_p (_E.comp (h1.comp _1)) (_p (ds (h1.comp _1) _C) (dl.comp (_p (h1.comp _1) (_p (h0.comp _1) _D)))))).to₂
 exact _p (_S.comp (_1.comp hx) (_1.comp hv))
  (_2.comp hv)
private lemma dL{σ : Type}[_y σ]{cs' : σ → List ℤ}
  {emb : σ → b2}{k : σ → ℕ}{αs : σ → List b2}{f : σ → cb}
  (h1:Primrec cs')(h0:Primrec emb)(hk:Primrec k)
  (hαs:Primrec αs)(hf:Primrec f) :
  Primrec (fun s=>cv (cs' s) (emb s) (k s) (αs s) (f s)):=
 _X hf
  (_p (_k 1) (db (_E.comp h1) (_k 0)))
  (dk.comp (_p (_E.comp (h1.comp _1)) (_p _C (dl.comp (_p (h1.comp _1) (_p (dK (h1.comp _1) (h0.comp _1) _6) (_X (_G.comp (hk.comp _1))
       (_p (_k 1) (dd (h1.comp _1) (_k [1])))
       (dl.comp (_p (h1.comp _A) (_p _C (dm.comp (_p (h1.comp _A) (_p (_N.comp (Primrec.list_getElem?.comp (hαs.comp _A) _D) (_p (_k 1)
             (db (_E.comp (h1.comp _A)) (_k 0))))
           ((c5 0).comp (_1.comp _4) _D))))))).to₂))))))).to₂
private lemma dN{σ : Type}[_y σ]{cs : σ → List ℤ} {S : σ → List (ℕ×ℕ)}{k : σ → ℕ}{fs : σ → List cb}{w : σ → cD}
  (h5:Primrec cs)(hS:Primrec S)(hk:Primrec k)(h6:Primrec fs)(hw:Primrec w) :
  Primrec (fun s=>cF (cs s) (S s) (k s) (fs s) (w s)):=by
 have hcs':=_1.comp hw
 have h0:=_1.comp (_2.comp hw)
 have hαs:=_1.comp (_2.comp (_2.comp hw))
 have h7:=_2.comp (_2.comp (_2.comp hw))
 have h1:=cY.comp
  (cY.comp (cY.comp (di.comp hcs') (c4.comp (_k 1) (_1.comp h0))) (dn.comp hcs' (dp.comp (_p hcs' (_p (_J.comp h5 (_k [1])) h0)))))
  (c3.comp (_E.comp hαs) hk)
 have h2:=_X hαs (_k true)
  (cY.comp _C (cY.comp (c4.comp (_k 1) _5) (c4.comp (_E.comp _6) (_E.comp (hcs'.comp _1))))).to₂
 have h3:=_X h6 (_k true)
  (cY.comp _C (dn.comp (hcs'.comp _1) (dL (hcs'.comp _1) (h0.comp _1) (hk.comp _1) (hαs.comp _1) _D))).to₂
 have h4:=_X (c8.comp hS h7) (_k true)
  (cY.comp _C (dj.comp (_p (hcs'.comp _1) (_p (_1.comp _5) (_p (_2.comp _5) _6))))).to₂
 exact cY.comp
  (cY.comp (cY.comp (cY.comp h1 h2) h3) (c3.comp (_E.comp h7) (_E.comp hS)))
  h4
private def dO(q:ℕ):Bool:=
 Nat.ble 2 q&&
  ((List.range q).drop 2).foldl (fun ok d=>ok && !(Nat.beq (q % d) 0)) true
private lemma dQ(q:ℕ):dO q=true↔q.Prime:=by
 simp only[dO,and_eq_true,ble_eq]
 have h4 : ∀(l:List ℕ) (init:Bool),l.foldl (fun ok d=>ok && !(Nat.beq (q % d) 0)) init=true↔
     init=true ∧ ∀ d∈l,q % d≠0:=by
   intro l;induction l with
   | nil=>simp
   | cons d l ih=>
     intro init;rw[foldl_cons,ih]
     have h6:(!(Nat.beq (q % d) 0))=true↔q % d≠0:=by
      cases hb:Nat.beq (q % d) 0
      · simp;intro h0;rw[h0] at hb;simp at hb
      · simp[Nat.eq_of_beq_eq_true hb]
     simp only[and_eq_true,h6,List.mem_cons]
     exact⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨h1,fun x hx=>hx.elim (fun e=>e▸h2) (h3 x)⟩,fun ⟨h1,h2⟩=>⟨⟨h1,h2 d (Or.inl rfl)⟩,fun x hx=>h2 x (Or.inr hx)⟩⟩
 rw[h4];simp only[true_and];refine⟨fun ⟨hq2,hnd⟩=>Nat.prime_def_lt'.mpr ⟨hq2,fun m hm2 hlt hm => ?_⟩,fun hp=>⟨hp.two_le,fun d hd h0 => ?_⟩⟩
 · have h5:m∈(List.range q).drop 2:=by
    rw[List.mem_drop_iff_getElem];exact⟨m-2,by simp;omega,by simp[show 2+(m-2)=m by omega]⟩
   exact hnd m h5 (Nat.mod_eq_zero_of_dvd hm)
 · have h5:d∈(List.range q).drop 2:=hd
   rw[List.mem_drop_iff_getElem] at h5
   obtain⟨i,hi,rfl⟩:=h5
   have h7:(List.range q)[2+i]=i+2:=by rw[List.getElem_range];omega
   rw[h7] at h0;simp only[length_range] at hi
   rcases hp.eq_one_or_self_of_dvd (i+2) (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
private lemma dR:Primrec dO:=
 (cY.comp (c4.comp (_k 2) _i) (cH (c9.comp (c9.comp (_G.comp _i))) (_k true) (cY.comp _C (_T.comp (c3.comp (Primrec.nat_mod.comp _1 _D)
     (_k 0)))))).of_eq fun q=>by
  simp only[dO,id,List.drop_drop]
private def dT(m:ℕ):ℕ:=
 ((List.range (Nat.factorial m+2)).foldl (fun found k=>
   match found with
   | some p=>some p
   | none=>if dO (m+k) then some (m+k) else none)
  none).getD m
private lemma dU(m:ℕ) : m ≤ dT m∧(dT m).Prime:=by
 obtain⟨p,hf,hp⟩:=Nat.exists_infinite_primes m
 have h1:m.factorial+1≠1:=by have:=Nat.factorial_pos m;omega
 have hq:(m.factorial+1).minFac.Prime:=Nat.minFac_prime h1
 have ha:m≤(m.factorial+1).minFac:=by
  by_contra hb
  have hd:(m.factorial+1).minFac∣m.factorial:=Nat.dvd_factorial hq.pos (by omega)
  have h8:(m.factorial+1).minFac∣m.factorial+1:=Nat.minFac_dvd _
  have h9:(m.factorial+1).minFac∣1:=(Nat.dvd_add_right hd).mp h8
  exact hq.not_dvd_one h9
 have h5:(m.factorial+1).minFac ≤ m.factorial+1:=Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)
 set k₀:=(m.factorial+1).minFac-m
 have he:k₀ < m.factorial+2:=by omega
 have h7:dO (m+k₀)=true:=(dQ _).mpr (by rwa[show m+k₀=(m.factorial+1).minFac by omega])
 have h2 : ∀(n:ℕ),(∀ p,(List.range n).foldl (fun found k=>
    match found with
    | some p=>some p
    | none=>if dO (m+k) then some (m+k) else none) none=some p→
    m ≤ p∧p.Prime)∧
   (k₀ < n→((List.range n).foldl (fun found k=>
    match found with
    | some p=>some p
    | none=>if dO (m+k) then some (m+k) else none) none).isSome=true):=by
  intro n;induction n with
  | zero=>simp
  | succ n ih=>
    rw[range_succ,foldl_append,foldl_cons,foldl_nil]
    set h6:=(List.range n).foldl (fun found k=>
     match found with
     | some p=>some p
     | none=>if dO (m+k) then some (m+k) else none) none
    cases hprev:h6 with
    | some q=>exact⟨fun p hp=>Option.some.inj hp▸ih.1 q hprev,fun _=>rfl⟩
    | none=>
      constructor
      · intro p hp
        by_cases hc:dO (m+n)=true
        · rw[if_pos hc] at hp;cases hp
          exact⟨by omega,(dQ _).mp hc⟩
        · simp[hc] at hp
      · intro hb
        rcases eq_or_lt_of_le (lt_succ_iff.mp hb) with rfl | hlt'
        · simp[h7]
        · have:=ih.2 hlt';rw[hprev] at this;simp at this
 obtain⟨h0,h4⟩:=h2 (m.factorial+2)
 obtain⟨q,h3⟩:=isSome_iff_exists.mp (h4 he)
 unfold dT;rw[h3,getD_some];exact h0 q h3
private def dV(e:ℕ):ℕ:=(List.range e).foldl (fun p _=>dT (p+1)) 3
private lemma dW(e:ℕ):(dV e).Prime:=by
 unfold dV
 induction e with
 | zero=>exact Nat.prime_three
 | succ e _=>
  rw[range_succ,foldl_append,foldl_cons,foldl_nil];exact (dU _).2
private lemma dX:StrictMono dV:= strictMono_nat_of_lt_succ fun e=>by
  have hs:dV (e+1)=dT (dV e+1):=by
   simp[dV,range_succ]
  rw[hs]
  have:=(dU (dV e+1)).1;omega
private lemma dY:Primrec dV:=by
 have h2:Primrec Nat.factorial:=by
  have hf:Nat.factorial=fun m=>(List.range m).foldl (fun acc i=>acc*(i+1)) 1:=by
   ext m;induction m with
   | zero=>rfl
   | succ m ih=>
     rw[range_succ,foldl_append,foldl_cons,foldl_nil,← ih,Nat.factorial_succ,mul_comm]
  rw[hf]
  exact cH (_G.comp _i) (_k 1)
   (_S.comp _C (_P.comp _D))
 have h0:Primrec dT:=
  (_N.comp (cH (_G.comp (_P.comp (_P.comp h2))) (_k none) (cK _C (cJ (dR.comp (_Q.comp _1 _D)) (_L.comp (_Q.comp _1 _D)) (_k none))
     (_L.comp _2)))
   _i).of_eq fun m=>by
    unfold dT;dsimp only;refine congr_arg (fun x=>Option.getD x m) ?_
    exact congr_arg₂ (fun f x=>List.foldl f x _) (funext fun h1=>funext fun k=>by cases h1 <;> rfl) rfl
 exact cH (_G.comp _i) (_k 3)
  (h0.comp (_P.comp _C))
private noncomputable def dZ:List ℤ→ℤ[X]
 | []=>0
 | c::cs=>C c+X*dZ cs
private noncomputable def d3(cs:List ℤ):ℤ[X]:=dZ (cs++[1])
private noncomputable def d4(cs:List ℤ):ℚ[X]:=(d3 cs).map (_Z ℚ)
private lemma d5{α : Type*}(p : α → Bool)(l:List α)(init:Bool) : l.foldl (fun b a=>b&&p a) init=true↔init=true ∧ ∀ a∈l,p a=true:=by
 induction l generalizing init with
 | nil=>simp
 | cons a l ih=>
   rw[foldl_cons,ih,and_eq_true,List.forall_mem_cons]
   tauto
private lemma d6(p:List ℤ)(i:ℕ) : (dZ p).coeff i=bJ p i:=by
 induction p generalizing i with
 | nil=>simp[dZ,bJ]
 | cons c p ih=>
   cases i with
   | zero=>simp[dZ,bJ]
   | succ i=>rw[dZ,coeff_add,coeff_C_succ,zero_add,Polynomial.coeff_X_mul,ih i];rfl
private lemma d7(cs:List ℤ)(c:ℤ) : dZ (cs++[c])=dZ cs+monomial cs.length c:=by
 induction cs with
 | nil=>simp[dZ]
 | cons a cs ih=>
   simp only[List.cons_append,dZ,ih,List.length_cons,mul_add,← add_assoc,← C_mul_X_pow_eq_monomial];rw[pow_succ'];ring
private lemma d8(cs:List ℤ) : d3 cs=X^cs.length+dZ cs:=by
 rw[d3,d7,Polynomial.monomial_one_right_eq_X_pow,add_comm]
private lemma d9(cs:List ℤ) : (dZ cs).degree<(cs.length:WithBot ℕ):=by
 rw[Polynomial.degree_lt_iff_coeff_zero]
 intro m hm;rw[d6,bJ]
 have:cs.length ≤ m:=hm
 simp[List.getElem?_eq_none this]
private lemma d_(cs:List ℤ):(d3 cs).Monic:=by
 rw[d8];exact Polynomial.monic_X_pow_add (d9 cs)
private lemma ea(cs:List ℤ) : (d3 cs).natDegree=cs.length:=by
 rw[d8,Polynomial.natDegree_add_eq_left_of_degree_lt
  (by rw[degree_X_pow];exact d9 cs),
  natDegree_X_pow]
private lemma eb(cs:List ℤ)(i:ℕ) : (d3 cs).coeff i=
    if i < cs.length then bJ cs i else if i=cs.length then 1 else 0:=by
 rw[d8,coeff_add,coeff_X_pow,d6]
 rcases lt_trichotomy i cs.length with hlt | rfl | hgt
 · simp[hlt,hlt.ne]
 · simp[bJ]
 · simp[not_lt.mpr hgt.le,hgt.ne',bJ]
private lemma ec(d:ℕ)(p q:List ℤ)(hp:p.length ≤ d)(hq:q.length ≤ d) : dZ (bL d p q)=dZ p+dZ q:=by
 ext i
 rw[d6,coeff_add,d6,d6]
 by_cases hi:i < d
 · simp[bL,bJ,hi]
 · have h0:d ≤ i:=by omega
   have hd':(List.range d).length ≤ i:=by simpa using h0
   simp[bL,bJ,List.getElem?_eq_none hd',List.getElem?_eq_none (hp.trans h0),List.getElem?_eq_none (hq.trans h0)]
private lemma ed(c:ℤ)(d:ℕ)(p:List ℤ)(hp:p.length ≤ d) : dZ (bM c d p)=C c*dZ p:=by
 ext i
 rw[d6,coeff_C_mul,d6]
 by_cases hi:i < d
 · simp[bM,bJ,hi]
 · have h0:d ≤ i:=by omega
   have hd':(List.range d).length ≤ i:=by simpa using h0
   simp[bM,bJ,List.getElem?_eq_none hd',List.getElem?_eq_none (hp.trans h0)]
private lemma ee{d:ℕ}(hd:1 ≤ d)(c:ℤ) : dZ (bN d c)=C c:=by
 ext i;rw[d6,coeff_C]
 cases i with
 | zero=>have:0 < d:=hd;simp[bN,bJ,this]
 | succ i=>
   by_cases hi:i+1 < d <;> simp[bN,bJ,hi]
private lemma ef{cs:List ℤ}(hd:1 ≤ cs.length)(p:List ℤ) (hp:p.length ≤ cs.length) : dZ (bO cs p)= X*dZ p - C (bJ p (cs.length-1))*d3 cs:=by
 ext i
 rw[d6,coeff_sub,coeff_C_mul,d8,coeff_add,coeff_X_pow,d6]
 have h3:(X*dZ p).coeff i=if i=0 then 0 else bJ p (i-1):=by
   cases i <;> simp[d6]
 rw[h3]
 rcases lt_trichotomy i cs.length with hlt | rfl | hgt
 · cases i with
   | zero=>simp[bO,bJ,hlt,hlt.ne]
   | succ j=>simp[bO,bJ,hlt,hlt.ne]
 · have h1:(bO cs p)[cs.length]? = none:=
    List.getElem?_eq_none (by simp[bO])
   have h2:cs[cs.length]? = none:=List.getElem?_eq_none le_rfl
   have h0:cs.length≠0:=by omega
   simp only[bJ,h1,h2,Option.getD_none,if_neg h0,↓reduceIte];ring
 · have h1:(bO cs p)[i]? = none:=
    List.getElem?_eq_none (by simp[bO];omega)
   have h2:p[i-1]? = none:=List.getElem?_eq_none (by omega)
   have h4:cs[i]? = none:=List.getElem?_eq_none hgt.le
   have h0:i≠0:=by omega
   simp[bJ,h1,h2,h4,h0,hgt.ne']
private lemma eg{cs:List ℤ}(hd:1 ≤ cs.length)(f:List ℤ) : (bP cs f).length=cs.length∧ dZ (bP cs f)=dZ f %ₘ d3 cs:=by
 have hm:(d3 cs).Monic:=d_ cs
 have h2 : ∀ r g:ℤ[X],(∀ i≥cs.length,r.coeff i=0)→
   d3 cs∣g-r → r=g %ₘ d3 cs:=fun r g hr ⟨q,hq⟩=>by
  have h5:r.degree<(d3 cs).degree:=by
   rw[degree_eq_natDegree hm.ne_zero,ea,Polynomial.degree_lt_iff_coeff_zero];exact fun m hm'=>hr m hm'
  have hg:g=r+d3 cs*q:=by linear_combination hq
  have h4:d3 cs∣g-r:=⟨q,hq⟩
  have h0:(g-r) %ₘ d3 cs=0:=(modByMonic_eq_zero_iff_dvd hm).mpr h4
  have h1:g %ₘ d3 cs=r %ₘ d3 cs:=sub_eq_zero.mp (by rw[← Polynomial.sub_modByMonic,h0])
  rw[h1,(Polynomial.modByMonic_eq_self_iff hm).mpr h5]
 suffices h:(bP cs f).length=cs.length∧
   d3 cs∣dZ f-dZ (bP cs f) by
  refine⟨h.1,h2 _ _ (fun i hi => ?_) h.2⟩
  rw[d6,bJ,List.getElem?_eq_none (h.1▸hi),Option.getD_none]
 induction f with
 | nil=>
   refine⟨by simp[bP,bN],?_⟩
   simp[bP,dZ,ee hd]
 | cons c f ih=>
   have h3:(bP cs (c::f)).length=cs.length:=by simp[bP,bL]
   refine⟨h3,?_⟩
   change d3 cs∣C c+X*dZ f -
    dZ (bL cs.length (bN cs.length c) (bO cs (bP cs f)))
   rw[ec _ _ _ (by simp[bN]) (by simp[bO]),ee hd,ef hd _ ih.1.le]
   obtain⟨q,hq⟩:=ih.2
   refine⟨X*q+C (bJ (bP cs f) (cs.length-1)),?_⟩
   linear_combination X*hq
private lemma eh{cs:List ℤ}(hd:1 ≤ cs.length)(p q:List ℤ) (hq:q.length ≤ cs.length) : (bQ cs p q).length=cs.length∧
   d3 cs∣dZ p*dZ q-dZ (bQ cs p q):=by
 induction p with
 | nil=>exact⟨by simp[bQ,bN],by simp[bQ,dZ,ee hd]⟩
 | cons c p ih=>
   refine⟨by simp[bQ,bL],?_⟩
   change d3 cs∣(C c+X*dZ p)*dZ q -
    dZ (bL cs.length (bM c cs.length q) (bO cs (bQ cs p q)))
   rw[ec _ _ _ (by simp[bM]) (by simp[bO]),ed _ _ _ hq,ef hd _ ih.1.le]
   obtain⟨u,hu⟩:=ih.2
   refine⟨X*u+C (bJ (bQ cs p q) (cs.length-1)),?_⟩
   linear_combination X*hu
private lemma ei(p:List ℤ):bR p=true↔dZ p=0:=by
 rw[bR,d5];simp only[true_and,bI];refine⟨fun h=>Polynomial.ext fun i => ?_,fun h c hc => ?_⟩
 · rw[d6,coeff_zero,bJ]
   cases hget:p[i]? with
   | none=>rfl
   | some c=>exact h c (List.mem_of_getElem? hget)
 · obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hc
   have:=congr_arg (fun q=>q.coeff i) h
   simpa [d6,bJ,hi] using this
private lemma ej{cs:List ℤ}(hd:1 ≤ cs.length)(f:List ℤ) : bR (bP cs f)=true↔d3 cs∣dZ f:=by
 rw[ei,(eg hd f).2,modByMonic_eq_zero_iff_dvd (d_ cs)]
private lemma ek(B k:ℕ)(gs:List ℤ) : gs∈bS B k↔gs.length=k ∧ ∀ c∈gs,c.natAbs ≤ B:=by
 have h2 : ∀ n (x:List ℤ),x∈(List.range n).foldl (fun acc _=>
     acc.foldr (fun tl out=>((List.range (2*B+1)).map fun(u:ℕ)=>((u:ℤ)-(B:ℤ))::tl)++out) []) [ [] ]↔
     x.length=n ∧ ∀ c∈x,c.natAbs ≤ B:=by
  intro n;induction n with
  | zero=>intro x;simp;exact fun h=>by subst h;simp
  | succ k ih=>
   intro gs
   rw[range_succ (n:=k),foldl_append,foldl_cons,foldl_nil]
   have h4 : ∀(L:List (List ℤ)),gs∈L.foldr (fun tl out=>
        ((List.range (2*B+1)).map fun(u:ℕ)=>((u:ℤ)-(B:ℤ))::tl)++out) []↔
       ∃ tl∈L,∃ u<2*B+1,((u:ℤ)-(B:ℤ))::tl=gs:=by
     intro L;induction L with
     | nil=>simp
     | cons tl L ihL=>
        rw[List.foldr_cons,List.mem_append,ihL]
        constructor
        · rintro (hm | ⟨t,ht,u,hu,he⟩)
          · obtain⟨u,hu,he⟩:=List.mem_map.mp hm
            exact⟨tl,mem_cons_self ..,u,List.mem_range.mp hu,he⟩
          · exact⟨t,mem_cons_of_mem _ ht,u,hu,he⟩
        · rintro⟨t,ht,u,hu,he⟩
          rcases List.mem_cons.mp ht with rfl | hm
          · exact Or.inl (List.mem_map.mpr ⟨u,List.mem_range.mpr hu,he⟩)
          · exact Or.inr ⟨t,hm,u,hu,he⟩
   rw[h4]
   constructor
   · rintro⟨tl,h3,u,hu,rfl⟩
     obtain⟨h1,h0⟩:=(ih tl).mp h3
     refine⟨by simp[h1],fun c hc => ?_⟩
     rcases List.mem_cons.mp hc with rfl | hmem
     · omega
     · exact h0 c hmem
   · rintro⟨h1,h0⟩
     cases gs with
     | nil=>simp at h1
     | cons c tl=>
        refine⟨tl,(ih tl).mpr ⟨by simpa using h1,fun x hx=>h0 x (mem_cons_of_mem c hx)⟩,(c+(B:ℤ)).toNat,?_,?_⟩
        · have:=h0 c (mem_cons_self ..);omega
        · have:=h0 c (mem_cons_self ..);congr 1;omega
 exact h2 k gs
private lemma el(cs:List ℤ) : bU cs=true↔1 ≤ cs.length∧Irreducible (d4 cs):=by
 simp only[bU,and_eq_true,ble_eq,d5,true_and,not_eq_true',eq_false_iff,ne_eq]
 set d:=cs.length
 set P:=d3 cs
 have hX:P.Monic:=d_ cs
 have H0:P.natDegree=d:=ea cs
 constructor
 · rintro⟨hO,hJ⟩
   refine⟨hO,?_⟩
   rw[d4,← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hX.isPrimitive]
   refine⟨not_isUnit_of_natDegree_pos _ (by omega),fun g₀ h₀ hgh => ?_⟩
   by_contra hh
   have H6:g₀≠0:=fun h=>by simp[h] at hgh;exact hX.ne_zero hgh
   have hT:h₀≠0:=fun h=>by simp[h] at hgh;exact hX.ne_zero hgh
   have H8:g₀.leadingCoeff*h₀.leadingCoeff=1:=by
    rw[← leadingCoeff_mul,← hgh];exact hX.leadingCoeff
   have H5:IsUnit g₀.leadingCoeff:=IsUnit.of_mul_eq_one _ H8
   have ht:g₀.leadingCoeff*g₀.leadingCoeff=1:=by
    rcases Int.isUnit_iff.mp H5 with h1 | h1 <;> simp[h1]
   set G:ℤ[X]:=C g₀.leadingCoeff*g₀
   have Ha:G.Monic:=by
    rw[Monic,leadingCoeff_mul,leadingCoeff_C,ht]
   have hl:G∣P:=⟨C g₀.leadingCoeff*h₀,by
    calc
      P=C (g₀.leadingCoeff*g₀.leadingCoeff)*(g₀*h₀):=by
         rw[ht,C_1,one_mul,hgh]
      _=_:=by rw[C_mul];simp only[G];ring⟩
   set k:=G.natDegree
   have hR:k=g₀.natDegree:=by
    rcases Int.isUnit_iff.mp H5 with h1 | h1 <;> simp[k,G,h1]
   have hP:1 ≤ k:=by
    by_contra h0
    have hM:G.natDegree=0:=by omega
    have hL:G=1:=eq_one_of_monic_natDegree_zero Ha hM
    exact hh (Or.inl (IsUnit.of_mul_eq_one (C g₀.leadingCoeff)
      (by rw[mul_comm];exact hL)))
   have H4:k < d:=by
    have hF:1 ≤ h₀.natDegree:=by
      by_contra h0
      obtain⟨c,hc⟩:=natDegree_eq_zero.mp (by omega:h₀.natDegree=0)
      have hK:IsUnit c:=IsUnit.of_mul_eq_one g₀.leadingCoeff
        (by rw[mul_comm,← leadingCoeff_C c,hc];exact H8)
      exact hh (Or.inr (hc▸isUnit_C.mpr hK))
    have hC:=congr_arg natDegree hgh
    rw[H0,natDegree_mul H6 hT] at hC;omega
   let he:ℕ:=cs.foldl (fun s c=>s+c.natAbs) 0
   have h6:he=(cs.map Int.natAbs).sum:=by
    have : ∀(l:List ℤ) (a:ℕ),l.foldl (fun s c=>s+c.natAbs) a=
        a+(l.map Int.natAbs).sum:=by
      intro l;induction l with
      | nil=>simp
      | cons c l ih=>intro a;simp[ih,add_assoc]
    simpa [he] using this cs 0
   have h3 : ∑ j∈range d,((bJ cs j).natAbs:ℝ)=(he:ℝ):=by
    rw[h6]
    have hp : ∀ l:List ℤ,∑ j∈range l.length,((bJ l j).natAbs:ℝ)=
        ((l.map Int.natAbs).sum:ℝ):=fun l=>by
      induction l with
      | nil=>simp
      | cons c l ih=>
         rw[show (c::l).length=l.length+1 from rfl,Finset.sum_range_succ']
         simp only[bJ,List.getElem?_cons_succ,List.getElem?_cons_zero,getD_some,List.map_cons,List.sum_cons,Nat.cast_add]
         change (∑ k∈range l.length,((bJ l k).natAbs:ℝ))+_=_
         rw[ih];ring
    exact hp cs
   set R:ℕ:=1+he
   have h4 : ∀ z : ℂ,(P.map (_Z ℂ)).eval z=0 → ‖z‖ ≤ (R:ℝ):=by
    intro z hz
    by_contra H2
    have hgt':(R:ℝ) < ‖z‖ := lt_of_not_ge H2
    have hN:(1:ℝ)≤(R:ℝ):=by exact_mod_cast (by omega:1 ≤ R)
    have hI:1 < ‖z‖ := lt_of_le_of_lt hN hgt'
    have hZ:0 < ‖z‖ :=by linarith
    rw[show P=X^d+dZ cs from d8 cs,Polynomial.map_add,Polynomial.map_pow,map_X,eval_add,eval_pow,eval_X] at hz
    have H3:z^d = -(∑ j∈range d,((bJ cs j:ℤ) : ℂ)*z^j):=by
      rw[eq_neg_of_add_eq_zero_left hz];congr 1;rw[eval_map,Polynomial.eval₂_eq_sum_range']
      · exact sum_congr rfl fun j _=>by simp[d6]
      · have hG:(dZ cs).natDegree < d:=by
         by_cases h0:dZ cs=0
         · simp[h0];exact hO
         · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (d9 cs)
        exact hG
    have hg : ‖z‖ ^ d≤(he:ℝ) * ‖z‖ ^ (d-1):=by
      rw[← Complex.norm_pow,H3,norm_neg]
      calc
        ‖∑ j∈range d,((bJ cs j:ℤ) : ℂ)*z^j‖
         ≤ ∑ j∈range d,‖((bJ cs j:ℤ) : ℂ)*z^j‖ := norm_sum_le _ _
        _ ≤ ∑ j∈range d,((bJ cs j).natAbs:ℝ) * ‖z‖ ^ (d-1):=
           sum_le_sum fun j hj=>by
            rw[norm_mul,Complex.norm_pow,show ‖((bJ cs j:ℤ) : ℂ)‖ =
             ((bJ cs j).natAbs:ℝ) by
             simp[Complex.norm_intCast] ]
            exact mul_le_mul_of_nonneg_left
             (pow_le_pow_right₀ hI.le (by have:=mem_range.mp hj;omega))
             (Nat.cast_nonneg _)
        _=(he:ℝ) * ‖z‖ ^ (d-1):=by rw[← sum_mul,h3]
    have hq : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d-1):=by
      conv_lhs=>rw[show d=d-1+1 by omega,pow_succ']
    have H1:(he:ℝ) * ‖z‖ ^ (d-1) < ‖z‖ * ‖z‖ ^ (d-1):=mul_lt_mul_of_pos_right (by push_cast [R] at hgt';linarith) (pow_pos hZ _)
    linarith
   have h2 : ∀(m:ℕ) (Q : ℂ[X]),Q.Monic → Q.natDegree=m→
      (∀ z : ℂ,Q.eval z=0 → ‖z‖ ≤ (R:ℝ))→
      ∀ j,‖Q.coeff j‖ ≤ (1+(R:ℝ))^m:=by
    intro m;induction m with
    | zero=>
        intro Q hQm hQd _ j
        rw[eq_one_of_monic_natDegree_zero hQm hQd,coeff_one]
        split_ifs <;> simp
    | succ m ih=>
        intro Q hQm hQd hr j
        obtain⟨z,hz⟩:=IsAlgClosed.exists_root Q
         (by rw[degree_eq_natDegree hQm.ne_zero,hQd];exact_mod_cast Nat.succ_ne_zero m)
        obtain⟨Q₁,hS⟩:=dvd_iff_isRoot.mpr hz
        have hu:(X-C z).Monic:=monic_X_sub_C z
        have hv:Q₁.Monic:=hu.of_mul_monic_left (hS▸hQm)
        have hB:Q₁.natDegree=m:=by
         have:=congr_arg natDegree hS
         rw[hQd,hu.natDegree_mul hv,natDegree_X_sub_C] at this;omega
        have hD:=ih Q₁ hv hB (fun w hw=>hr w (by rw[hS,eval_mul,hw,mul_zero]))
        have hV : ‖z‖ ≤ (R:ℝ):=hr z hz
        have H9:(X*Q₁).coeff j=if j=0 then 0 else Q₁.coeff (j-1):=by
         cases j with | zero=>simp | succ j=>simp
        rw[hS,sub_mul,coeff_sub,H9,coeff_C_mul]
        have h1 : ‖if j=0 then (0 : ℂ) else Q₁.coeff (j-1)‖ ≤ (1+(R:ℝ))^m:=by
         split_ifs
         · rw[norm_zero];positivity
         · exact hD (j-1)
        calc
         ‖(if j=0 then 0 else Q₁.coeff (j-1))-z*Q₁.coeff j‖
           ≤ ‖if j=0 then (0 : ℂ) else Q₁.coeff (j-1)‖ + ‖z‖ * ‖Q₁.coeff j‖ :=by
            rw[← norm_mul];exact norm_sub_le _ _
         _≤1*(1+(R:ℝ))^m+(R:ℝ)*(1+(R:ℝ))^m:=by
            rw[one_mul];exact add_le_add h1 (mul_le_mul hV (hD j) (norm_nonneg _) (Nat.cast_nonneg R))
         _=(1+(R:ℝ))^(m+1):=by rw[pow_succ'];ring
   have hY:=h2 k (G.map (_Z ℂ)) (Ha.map _) (Ha.natDegree_map _)
    (fun z hz=>h4 z (by
      obtain⟨U,hU⟩:=hl
      rw[hU,Polynomial.map_mul,eval_mul,hz,zero_mul]))
   let gs:List ℤ:=(List.range k).map fun j=>G.coeff j
   have h8:d3 gs=G:=by
    ext j;rw[eb]
    rcases lt_trichotomy j k with H1 | rfl | H2
    · simp[gs,bJ,H1]
    · simp[gs,show G.coeff k=1 from Ha.leadingCoeff]
    · simp[gs,not_lt.mpr H2.le,H2.ne',_z H2]
   have h7:gs∈bS (bT cs) k:=by
    rw[ek];refine⟨by simp[gs],fun c hc => ?_⟩
    obtain⟨j,_,rfl⟩:=List.mem_map.mp hc
    have hj:=hY j
    rw[coeff_map] at hj
    have hn : ‖(_Z ℂ (G.coeff j))‖ = ((G.coeff j).natAbs:ℝ):=by
      change ‖((G.coeff j:ℤ) : ℂ)‖ = _;rw[Complex.norm_intCast,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    rw[hn] at hj
    have hE:(1+(R:ℝ))^k≤((bT cs:ℕ):ℝ):=by
      have hx:cs.foldl (fun acc c=>acc+c.natAbs) 0=he:=by
        have hf : ∀(l:List ℤ) (a:ℕ),l.foldl (fun acc c=>acc+c.natAbs) a=
           a+(l.map Int.natAbs).sum:=by
         intro l;induction l with
         | nil=>simp
         | cons c l ih=>intro a;simp only[foldl_cons,List.map_cons,List.sum_cons,ih];omega
        simp[he,hf cs 0]
      have hy:bT cs=(2*R)^d:=by simp[bT,hx,R,d]
      rw[hy,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
      have hN:(1:ℝ)≤(R:ℝ):=by exact_mod_cast (show 1 ≤ R by omega)
      calc
        (1+(R:ℝ))^k≤(2*(R:ℝ))^k:=pow_le_pow_left₀ (by positivity) (by linarith) k
        _≤(2*(R:ℝ))^d:=pow_le_pow_right₀ (by linarith) H4.le
    exact_mod_cast hj.trans hE
   have hb:k∈(List.range d).drop 1:=by
    rw[List.mem_drop_iff_getElem];exact⟨k-1,by simp;omega,by simp[show 1+(k-1)=k by omega]⟩
   exact hJ k hb gs h7 ((ej (by simp[gs];omega) (cs++[1])).mpr
    (by rwa[h8]))
 · rintro⟨hO,ho⟩
   refine⟨hO,fun k hk gs hgs hrem => ?_⟩
   rw[List.mem_drop_iff_getElem] at hk
   obtain⟨i,hi,hm⟩:=hk
   have h9:k=i+1:=by simp at hm;omega
   subst h9
   have H7:i+1 < d:=by simp at hi;omega
   obtain⟨h5,_⟩:=(ek _ _ gs).mp hgs
   have hA:d3 gs∣P:=(ej (by omega) (cs++[1])).mp hrem
   obtain⟨H,hH⟩:=hA
   have hQ:=congr_arg (Polynomial.map (_Z ℚ)) hH
   rw[Polynomial.map_mul] at hQ
   have hd:((d3 gs).map (_Z ℚ)).Monic:=(d_ gs).map _
   have ha:(H.map (_Z ℚ)).Monic:=hd.of_mul_monic_left (hQ▸hX.map _)
   have hW:((d3 gs).map (_Z ℚ)).natDegree=i+1:=by
    rw[(d_ gs).natDegree_map,ea,h5]
   have hF:(H.map (_Z ℚ)).natDegree=d-(i+1):=by
    have hs:=congr_arg natDegree hQ
    rw[hX.natDegree_map,H0,hd.natDegree_mul ha,hW] at hs;omega
   exact (ho.isUnit_or_isUnit hQ).elim
    (not_isUnit_of_natDegree_pos _ (by omega))
    (not_isUnit_of_natDegree_pos _ (by omega))
private noncomputable abbrev en(cs:List ℤ):Type:=AdjoinRoot (d4 cs)
private noncomputable def eo(cs:List ℤ)(x:b2):en cs:=
 _g ℚ (en cs) (x.1:ℚ)⁻¹ *AdjoinRoot.mk (d4 cs) ((dZ x.2).map (_Z ℚ))
private lemma ep{cs:List ℤ}{P Q:ℤ[X]} (h:d3 cs∣P-Q) : AdjoinRoot.mk (d4 cs) (P.map (_Z ℚ))= AdjoinRoot.mk (d4 cs) (Q.map (_Z ℚ)):=by
 rw[← sub_eq_zero,← map_sub,← Polynomial.map_sub,mk_eq_zero];exact map_dvd (_Z ℚ) h
private lemma er{cs:List ℤ}(hd:1 ≤ cs.length):eo cs (b4 cs.length)=0:=by
 simp[eo,b4,ee hd]
private lemma es{cs:List ℤ}(hd:1 ≤ cs.length):eo cs (b5 cs)=1:=by
 simp only[eo,b5,Nat.cast_one,inv_one,map_one,one_mul];rw[(eg hd [1]).2]
 have:dZ [1]=1:=by simp[dZ]
 rw[this]
 have h0:d3 cs∣(1:ℤ[X])-(1:ℤ[X]) %ₘ d3 cs:=
  ⟨(1:ℤ[X]) /ₘ d3 cs,by
   have:=modByMonic_add_div (1:ℤ[X]) (d3 cs);linear_combination -this⟩
 rw[← ep h0,Polynomial.map_one,map_one]
private lemma et{cs:List ℤ}(hd:1 ≤ cs.length)(z:ℤ) : eo cs (b6 cs z)=(z:en cs):=by
 simp only[eo,b6,Nat.cast_one,inv_one,map_one,one_mul];rw[(eg hd [z]).2]
 have hz:dZ [z]=C z:=by simp[dZ]
 have h0:d3 cs∣C z-C z %ₘ d3 cs:=
  ⟨C z /ₘ d3 cs,by
   have:=modByMonic_add_div (C z) (d3 cs)
   linear_combination -this⟩
 rw[hz,← ep h0,map_C];simp
private lemma eu{d:ℕ}{x y:b2}(hx:b3 x=true)(hy:b3 y=true) : b3 (b7 d x y)=true∧(b7 d x y).2.length ≤ d:=by
 simp only[b3,ble_eq] at hx hy ⊢;exact⟨Nat.mul_pos hx hy,by simp[b7,bL]⟩
private lemma ew{cs:List ℤ}{x y:b2} (hx:b3 x=true)(hy:b3 y=true) : b3 (b8 cs x y)=true∧(b8 cs x y).2.length ≤ cs.length:=by
 simp only[b3,ble_eq] at hx hy ⊢;refine⟨Nat.mul_pos hx hy,?_⟩
 cases hx2:x.2 <;> simp[b8,bQ,hx2,bN,bL]
private lemma ey{cs:List ℤ}{x y:b2} (hx:b3 x=true)(hy:b3 y=true) (h4:x.2.length ≤ cs.length)(h5:y.2.length ≤ cs.length) :
  eo cs (b7 cs.length x y)=eo cs x+eo cs y:=by
 simp only[b3,ble_eq] at hx hy
 have h6:(x.1:ℚ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have h7:(y.1:ℚ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have h3:dZ (bL cs.length (bM (y.1:ℤ) cs.length x.2)
   (bM (x.1:ℤ) cs.length y.2))=
   C (y.1:ℤ)*dZ x.2+C (x.1:ℤ)*dZ y.2:=by
  rw[ec _ _ _ (by simp[bM]) (by simp[bM]),ed _ _ _ h4,ed _ _ _ h5]
 dsimp only[eo,b7]
 rw[h3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,map_add,map_mul,map_mul,mk_C,mk_C,
  Nat.cast_mul,mul_inv,map_mul,mul_add]
 have h0 : ∀ n:ℕ,AdjoinRoot.of (d4 cs) ((_Z ℚ) (n:ℤ))=_g ℚ (en cs) (n:ℚ):=fun n=>by simp
 simp only[h0]
 have h1:_g ℚ (en cs) (x.1:ℚ)⁻¹ * _g ℚ (en cs) (y.1:ℚ)⁻¹ *
   _g ℚ (en cs) (y.1:ℚ)=_g ℚ (en cs) (x.1:ℚ)⁻¹ :=by
  rw[mul_assoc,← map_mul,inv_mul_cancel₀ h7,map_one,mul_one]
 have h2:_g ℚ (en cs) (x.1:ℚ)⁻¹ * _g ℚ (en cs) (y.1:ℚ)⁻¹ *
   _g ℚ (en cs) (x.1:ℚ)=_g ℚ (en cs) (y.1:ℚ)⁻¹ :=by
  rw[mul_right_comm,← map_mul,inv_mul_cancel₀ h6,map_one,one_mul]
 set rx:=AdjoinRoot.mk (d4 cs) (Polynomial.map (_Z ℚ) (dZ x.2))
 set ry:=AdjoinRoot.mk (d4 cs) (Polynomial.map (_Z ℚ) (dZ y.2))
 calc
  _=(_g ℚ (en cs) (x.1:ℚ)⁻¹ * _g ℚ (en cs) (y.1:ℚ)⁻¹ * _g ℚ (en cs) (y.1:ℚ))*rx+(_g ℚ (en cs) (x.1:ℚ)⁻¹ * _g ℚ (en cs) (y.1:ℚ)⁻¹ * _g ℚ (en cs) (x.1:ℚ))*ry:=by ring
  _=_:=by rw[h1,h2]
private lemma ez{cs:List ℤ}(hd:1 ≤ cs.length){x y:b2} (h0:y.2.length ≤ cs.length) : eo cs (b8 cs x y)=eo cs x*eo cs y:=by
 simp only[eo,b8,Nat.cast_mul,mul_inv,map_mul];rw[← ep (eh hd x.2 y.2 h0).2,Polynomial.map_mul,map_mul];ring
private lemma eA{cs:List ℤ}(hd:1 ≤ cs.length)(x:b2) : eo cs (x.1,bP cs x.2)=eo cs x∧(bP cs x.2).length=cs.length:=by
 refine⟨?_,(eg hd x.2).1⟩
 simp only[eo];congr 1
 rw[(eg hd x.2).2]
 exact (ep ⟨dZ x.2 /ₘ d3 cs,by
  have:=modByMonic_add_div (dZ x.2) (d3 cs)
  linear_combination -this⟩).symm
private lemma eB{cs:List ℤ}(h3:bU cs=true)(x:b2) : b_ cs x=true↔b3 x=true∧eo cs x=0:=by
 obtain⟨hd,h2⟩:=(el cs).mp h3
 have:Fact (Irreducible (d4 cs)):=⟨h2⟩
 simp only[b_,b3,and_eq_true,ble_eq,ej hd];refine⟨fun ⟨hx,hdv⟩=>⟨hx,?_⟩,fun ⟨hx,h0⟩=>⟨hx,?_⟩⟩
 · simp only[eo]
   have h5:AdjoinRoot.mk (d4 cs) ((dZ x.2).map (_Z ℚ))=0:=mk_eq_zero.mpr (map_dvd (_Z ℚ) hdv)
   rw[h5,mul_zero]
 · have h4:_g ℚ (en cs) (x.1:ℚ)⁻¹ ≠ 0:=
    (map_ne_zero_iff _ (_g ℚ (en cs)).injective).mpr
     (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
   have h5:=(mul_eq_zero.mp h0).resolve_left h4
   have h1:=mk_eq_zero.mp h5
   have hm:=d_ cs
   rw[← modByMonic_eq_zero_iff_dvd hm];apply Polynomial.map_injective (_Z ℚ) Int.cast_injective
   rw[Polynomial.map_zero,Polynomial.map_modByMonic _ hm];exact (modByMonic_eq_zero_iff_dvd (hm.map _)).mpr h1
private lemma eC{cs:List ℤ}(hd:1 ≤ cs.length)(z:en cs) : ∃ x:b2,b3 x=true∧x.2.length=cs.length∧eo cs x=z:=by
 obtain⟨Q,rfl⟩:=AdjoinRoot.mk_surjective z
 let den:ℕ := ∏ i∈range (Q.natDegree+1),(Q.coeff i).den
 have h3:1 ≤ den:=prod_pos fun _ _=>Rat.den_pos _
 let h0:List ℤ:=(List.range (Q.natDegree+1)).map fun i=>(Q.coeff i).num*((den:ℤ)/(Q.coeff i).den)
 have hP:(dZ h0).map (_Z ℚ)=C (den:ℚ)*Q:=by
  ext i
  rw[coeff_map,d6,coeff_C_mul]
  by_cases hi:i < Q.natDegree+1
  · simp only[h0,bJ,List.getElem?_map,List.getElem?_range hi,Option.map_some,getD_some]
    obtain⟨r_nat,hr_nat⟩:(Q.coeff i).den∣den:=Finset.dvd_prod_of_mem (fun j=>(Q.coeff j).den) (mem_range.mpr hi)
    have h6:((Q.coeff i).den:ℤ)≠0:=Nat.cast_ne_zero.mpr (Q.coeff i).den_nz
    have hr:(den:ℤ)=((Q.coeff i).den:ℤ)*(r_nat:ℤ):=by simp[hr_nat]
    rw[hr,Int.mul_ediv_cancel_left _ h6]
    have hQ:(den:ℚ)=((Q.coeff i).den:ℚ)*(r_nat:ℚ):=by simp[hr_nat]
    have h5:((Q.coeff i).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (Q.coeff i).den_nz
    have h7:((Q.coeff i).num:ℚ)*(r_nat:ℚ)=(den:ℚ)*Q.coeff i:=by
     rw[hQ];have h4:=mul_div_cancel₀ ((Q.coeff i).num:ℚ) h5;rw[Rat.num_div_den] at h4;linear_combination (r_nat:ℚ)*h4.symm
    change (((Q.coeff i).num*(r_nat:ℤ):ℤ):ℚ)=_;push_cast;exact h7
  · have h9:Q.natDegree < i:=by omega
    have h1:h0[i]? = none:=List.getElem?_eq_none (by rw[length_map,length_range];omega)
    rw[bJ,h1,Option.getD_none,map_zero,_z h9,mul_zero]
 refine⟨(den,bP cs h0),by simp only[b3,ble_eq];exact h3,(eg hd h0).1,?_⟩
 rw[(eA hd (den,h0)).1];dsimp only[eo]
 have h2:(den:ℚ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 rw[hP,map_mul,← mul_assoc];have h8:_g ℚ (en cs) (den:ℚ)⁻¹ * AdjoinRoot.mk (d4 cs) (C (den:ℚ))=1:=by change _g ℚ (en cs) (den:ℚ)⁻¹ * _g ℚ (en cs) (den:ℚ)=1;rw[← map_mul,inv_mul_cancel₀ h2,map_one]
 rw[h8,one_mul]
private lemma eD{cs':List ℤ}(h1:1 ≤ cs'.length)(f:List ℤ) {x:b2}(hx:b3 x=true) : b3 (b' cs' f x)=true∧ (b' cs' f x).2.length ≤ cs'.length∧
   eo cs' (b' cs' f x)= aeval (eo cs' x) ((dZ f).map (_Z ℚ)):=by
 induction f with
 | nil=>
   refine⟨by simp[b',b4,b3],
    by simp[b',b4,bN],?_⟩
   simp[b',dZ,er h1]
 | cons c f ih=>
   obtain⟨hv,hl,h2⟩:=ih
   have hm:=ew (cs:=cs') hx hv
   have h0:b3 (b6 cs' c)=true:=by simp[b6,b3]
   have ha:=eu (d:=cs'.length) h0 hm.1
   refine⟨ha.1,ha.2,?_⟩
   change eo cs' (b7 cs'.length (b6 cs' c) (b8 cs' x (b' cs' f x)))=_
   rw[ey h0 hm.1 (by simp[b6,(eg h1 [c]).1])
     hm.2,
    et h1,ez h1 hl,h2]
   simp[dZ,map_add,map_mul]
private noncomputable def eE{cs cs':List ℤ}{emb:b2}
  (hroot:aeval (eo cs' emb) (d4 cs)=0) :
  en cs →+* en cs':=
 lift (_g ℚ (en cs')) (eo cs' emb) (by rwa[← aeval_def])
private lemma eF{cs cs':List ℤ}(h3:1 ≤ cs'.length){emb:b2} (h2:b3 emb=true) (h1:aeval (eo cs' emb) (d4 cs)=0) {x:b2}(hx:b3 x=true) :
  b3 (ca cs' emb x)=true∧ (ca cs' emb x).2.length ≤ cs'.length∧ eo cs' (ca cs' emb x)=eE h1 (eo cs x):=by
 obtain⟨hv,hl,h4⟩:=eD h3 x.2 h2
 simp only[b3,ble_eq] at hx hv;refine⟨by simp only[ca,b3,ble_eq];exact Nat.mul_pos hx hv,hl,?_⟩
 change eo cs' (x.1*(b' cs' x.2 emb).1,(b' cs' x.2 emb).2)=_
 have h0:eo cs' (x.1*(b' cs' x.2 emb).1,(b' cs' x.2 emb).2)=
   _g ℚ (en cs') (x.1:ℚ)⁻¹ * eo cs' (b' cs' x.2 emb):=by
  simp only[eo,Nat.cast_mul,mul_inv,map_mul];ring
 rw[h0,h4];dsimp only[eo];rw[map_mul];congr 1;exact (AdjoinRoot.lift_of (h:=h1)).symm
private noncomputable abbrev eG(cs:List ℤ){A:Type}[CommRing A]
  [Algebra (en cs) A] (y:A)(u:List (List ℤ)):A:=
 u.foldr (fun row acc=>_g (en cs) A (AdjoinRoot.mk (d4 cs) ((dZ row).map (_Z ℚ)))+y*acc) 0
private lemma eH{cs:List ℤ}(hd:1 ≤ cs.length){p:ℕ}(hp:p.Prime)(q:ℕ) :
  (∀{A:Type} [CommRing A] [Algebra (en cs) A] (y:A) (u:List (List ℤ)),u.length ≤ p→
   eG cs y u = ∑ j∈range p,_g (en cs) A (AdjoinRoot.mk (d4 cs) ((dZ (bV u j)).map (_Z ℚ)))*y^j)∧
  ∀{A:Type} [CommRing A] [Algebra (en cs) A] (y:A), y^p=(q:A) → ∀(a:ℕ) (f:List ℤ),
   let gen:List (List ℤ):=(List.range p).map fun j=>
     if Nat.beq j 0 then bP cs [0,(a:ℤ)]
     else if Nat.beq j 1 then bP cs [1]
     else bN cs.length 0
   let ev:=f.foldr (fun c acc=>bW cs.length p (b0 cs p c) (bY cs p q gen acc)) []
   ev.length ≤ p∧(∀ r∈ev,r.length ≤ cs.length)∧ eG cs y ev=eval₂ (_Z A) (y+(a:A)*_g (en cs) A (root (d4 cs))) (dZ f):=by
 let h9 : ∀{A:Type} [CommRing A] [Algebra (en cs) A],A → List (List ℤ) → A:=fun {A} _ _ y u=>eG cs y u
 have h5 : ∀{A:Type} [CommRing A] [Algebra (en cs) A] (y:A) (u:List (List ℤ)),u.length ≤ p→
   h9 y u = ∑ j∈range p,_g (en cs) A (AdjoinRoot.mk (d4 cs)
      ((dZ (bV u j)).map (_Z ℚ)))*y^j:=by
  intro A _ _ y u
  have hf : ∀(m:ℕ) (u:List (List ℤ)),u.length ≤ m→
     h9 y u = ∑ j∈range m,_g (en cs) A (AdjoinRoot.mk (d4 cs)
       ((dZ (bV u j)).map (_Z ℚ)))*y^j:=by
   intro m;induction m with
   | zero=>intro u hu;have hx:u=[]:=List.eq_nil_of_length_eq_zero (by omega);subst hx;simp[h9]
   | succ m ih=>
      intro u hu
      cases u with
      | nil=>simp[h9,bV,dZ]
      | cons r u=>
        rw[Finset.sum_range_succ']
        simp only[h9,List.foldr_cons,bV,List.getElem?_cons_succ,List.getElem?_cons_zero,getD_some,pow_zero,mul_one];change _+y*h9 y u=_
        rw[ih u (by simp at hu;omega),mul_sum,add_comm];refine congr_arg₂ (· + ·) (sum_congr rfl fun j _ => ?_) rfl
        dsimp only[bV];rw[pow_succ'];ring
  exact hf p u
 have h6 : ∀{A:Type} [CommRing A] [Algebra (en cs) A] (y:A)
   (u v:List (List ℤ)),u.length ≤ p → v.length ≤ p→
   (∀ r∈u,r.length ≤ cs.length)→(∀ r∈v,r.length ≤ cs.length)→
   h9 y (bW cs.length p u v)=h9 y u+h9 y v:=by
  intro A _ _ y u v hu hv hru hrv
  have hq : ∀(w:List (List ℤ)),(∀ r∈w,r.length ≤ cs.length)→
     ∀ j,(bV w j).length ≤ cs.length:=fun w hrw j=>by
   simp only[bV]
   cases hg:w[j]? with
   | none=>simp
   | some r=>exact hrw r (List.mem_of_getElem? hg)
  rw[h5 y _ (by simp[bW]),h5 y u hu,h5 y v hv,← sum_add_distrib];refine sum_congr rfl fun j hj => ?_
  have hA:j < p:=mem_range.mp hj
  simp only[bW,bV,List.getElem?_map,List.getElem?_range hA,Option.map_some,getD_some]
  have ho:=ec cs.length (bV u j) (bV v j) (hq u hru j) (hq v hrv j)
  dsimp only[bV] at ho;rw[ho,Polynomial.map_add,map_add,map_add,add_mul]
 have h2 : ∀{A:Type} [CommRing A] [Algebra (en cs) A] (y:A),y^p=(q:A) → ∀(u:List (List ℤ)),u.length ≤ p→
   (∀ r∈u,r.length ≤ cs.length)→
   h9 y (bX cs p q u)=y*h9 y u:=by
  intro A _ _ y hs u hu hru
  have hq : ∀ j,(bV u j).length ≤ cs.length:=fun j=>by
   simp only[bV];cases hg:u[j]? with
   | none=>simp
   | some r=>exact hru r (List.mem_of_getElem? hg)
  have hH:1 ≤ p:=hp.pos
  rw[h5 y _ (by simp[bX]),h5 y u hu]
  obtain⟨p',rfl⟩ : ∃ p',p=p'+1:=⟨p-1,by omega⟩
  rw[Finset.sum_range_succ',sum_range_succ (f:=fun j=>_*y^j),mul_add,mul_sum]
  have h0:_g (en cs) A (AdjoinRoot.mk (d4 cs)
     ((dZ (bV (bX cs (p'+1) q u) 0)).map (_Z ℚ)))*y^0=
     y*(_g (en cs) A (AdjoinRoot.mk (d4 cs)
      ((dZ (bV u p')).map (_Z ℚ)))*y^p'):=by
   have hJ:bV (bX cs (p'+1) q u) 0=
      bM (q:ℤ) cs.length (bV u p'):=by
     simp[bX,bV]
   have hyp':y*y^p'=(q:A):=by rw[← pow_succ'];exact hs
   rw[hJ,ed _ _ _ (hq p'),Polynomial.map_mul,map_C,map_mul,map_mul,pow_zero,mul_one,show y*(_g (en cs) A (AdjoinRoot.mk (d4 cs)
      ((dZ (bV u p')).map (_Z ℚ)))*y^p')=
      (y*y^p')*_g (en cs) A (AdjoinRoot.mk (d4 cs)
      ((dZ (bV u p')).map (_Z ℚ))) by ring,hyp']
   congr 1
   rw[mk_C,show (_Z ℚ) (q:ℤ)=(q:ℚ) by simp,map_natCast,map_natCast]
  rw[h0];refine congr_arg₂ (· + ·) (sum_congr rfl fun j hj => ?_) rfl
  have hA:j+1 < p'+1:=Nat.succ_lt_succ (mem_range.mp hj)
  have hz:bV (bX cs (p'+1) q u) (j+1)=
     bL cs.length (bV u j) []:=by
   simp[bX,bV,List.getElem?_range hA]
  rw[hz,ec _ _ _ (hq j) (by simp),show dZ []=0 from rfl,add_zero,pow_succ'];ring
 have h3 : ∀ u v:List (List ℤ),(bW cs.length p u v).length ≤ p∧
     ∀ r∈bW cs.length p u v,r.length ≤ cs.length:=fun u v=>
  ⟨by simp[bW],fun r hr=>by
   obtain⟨_,_,rfl⟩:=List.mem_map.mp hr;simp[bL]⟩
 have h8 : ∀{A:Type} [CommRing A] [Algebra (en cs) A] (y:A),y^p=(q:A) → ∀(u v:List (List ℤ)),v.length ≤ p→
   (∀ r∈v,r.length ≤ cs.length)→
   (bY cs p q u v).length ≤ p∧
     (∀ r∈bY cs p q u v,r.length ≤ cs.length)∧
     h9 y (bY cs p q u v)=h9 y u*h9 y v:=by
  intro A _ _ y hs u v hv hrv
  have hG : ∀ j,(bV v j).length ≤ cs.length:=fun j=>by
   simp only[bV];cases hg:v[j]? with
   | none=>simp
   | some r=>exact hrv r (List.mem_of_getElem? hg)
  induction u with
  | nil=>simp[bY,h9]
  | cons c u ih=>
     obtain⟨hl,hq,hB⟩:=ih
     refine⟨(h3 _ _).1,(h3 _ _).2,?_⟩
     change h9 y (bW cs.length p _ (bX cs p q (bY cs p q u v)))=_
     rw[h6 y _ _ (by simp) (by simp[bX])
       (fun r hr=>by
        obtain⟨j,_,rfl⟩:=List.mem_map.mp hr;exact (eh hd c _ (hG j)).1.le)
       (fun r hr=>by
        obtain⟨j,_,rfl⟩:=List.mem_map.mp hr
        by_cases hK:j=0 <;> simp[hK,bM,bL]),
      h2 y hs _ hl hq,hB,
      h5 y ((List.range p).map fun j=>bQ cs c (bV v j)) (by simp),
      h5 y v hv]
     simp only[h9,List.foldr_cons,add_mul,mul_sum,sum_add_distrib]
     refine congr_arg₂ (· + ·) (sum_congr rfl fun j hj => ?_)
      (sum_congr rfl fun j _=>(mul_assoc _ _ _).symm)
     have hA:j < p:=mem_range.mp hj
     have hc:bV ((List.range p).map fun j=>bQ cs c (bV v j)) j=
       bQ cs c (bV v j):=by
      simp[bV,List.getElem?_range hA]
     rw[hc,← ep (eh hd c _ (hG j)).2,Polynomial.map_mul,map_mul,map_mul,mul_assoc]
 have h7 : ∀{A:Type} [CommRing A] [Algebra (en cs) A] (y:A) (a:ℕ),
   let gen:List (List ℤ):=(List.range p).map fun j=>
     if Nat.beq j 0 then bP cs [0,(a:ℤ)]
     else if Nat.beq j 1 then bP cs [1]
     else bN cs.length 0
   gen.length ≤ p∧(∀ r∈gen,r.length ≤ cs.length)∧h9 y gen=y+(a:A)*_g (en cs) A (root (d4 cs)):=by
  intro A _ _ y a gen
  have hD:2 ≤ p:=hp.two_le
  refine⟨by simp[gen],fun r hr=>by
   obtain⟨j,_,rfl⟩:=List.mem_map.mp hr
   by_cases h0:j=0
   · simp[h0,(eg hd _).1]
   · by_cases h1:j=1 <;> simp[h0,h1,(eg hd _).1,bN],?_⟩
  rw[h5 y gen (by simp[gen])]
  obtain⟨p',hp'⟩ : ∃ p',p=p'+2:=⟨p-2,by omega⟩
  rw[hp',Finset.sum_range_succ',Finset.sum_range_succ']
  have ha : ∑ k∈range p',_g (en cs) A (AdjoinRoot.mk (d4 cs)
      ((dZ (bV gen (k+1+1))).map (_Z ℚ)))*
      y^(k+1+1)=0:=
   sum_eq_zero fun k hk=>by
     have hC:k+1+1 < p:=by have:=mem_range.mp hk;omega
     simp[gen,bV,hC,ee hd]
  rw[ha,zero_add]
  have h0:bV gen 0=bP cs [0,(a:ℤ)]:=by simp[gen,bV,show 0 < p by omega]
  have h1:bV gen 1=bP cs [1]:=by simp[gen,bV,show 1 < p by omega]
  rw[h0,h1,(eg hd _).2,(eg hd _).2]
  have hh : ∀ f:ℤ[X],AdjoinRoot.mk (d4 cs)
     ((f %ₘ d3 cs).map (_Z ℚ))=
     AdjoinRoot.mk (d4 cs) (f.map (_Z ℚ)):=fun f=>
   by
     rw[← sub_eq_zero,← map_sub,← Polynomial.map_sub,mk_eq_zero];refine map_dvd (_Z ℚ) ⟨-(f /ₘ d3 cs),?_⟩
     have ht:=modByMonic_add_div f (d3 cs)
     calc
      f %ₘ d3 cs-f
       = (f %ₘ d3 cs+d3 cs*(f /ₘ d3 cs))-f -
        d3 cs*(f /ₘ d3 cs):=by ring
      _=d3 cs * -(f /ₘ d3 cs):=by rw[ht];ring
  rw[hh,hh]
  have hE:AdjoinRoot.mk (d4 cs) X=root (d4 cs):=rfl
  simp[dZ,hE];ring
 have h4 : ∀{A:Type} [CommRing A] [Algebra (en cs) A] (y:A),y^p=(q:A) → ∀(a:ℕ) (f:List ℤ),
   let gen:List (List ℤ):=(List.range p).map fun j=>
     if Nat.beq j 0 then bP cs [0,(a:ℤ)]
     else if Nat.beq j 1 then bP cs [1]
     else bN cs.length 0
   let ev:=f.foldr (fun c acc=>bW cs.length p (b0 cs p c)
     (bY cs p q gen acc)) []
   ev.length ≤ p∧(∀ r∈ev,r.length ≤ cs.length)∧
     h9 y ev=eval₂ (_Z A)
      (y+(a:A)*_g (en cs) A (root (d4 cs)))
      (dZ f):=by
  intro A _ _ y hs a f gen
  obtain⟨hI,hF,hi⟩:=h7 y a
  induction f with
  | nil=>simp[h9,dZ]
  | cons c f ih=>
     obtain⟨hl,hq,hB⟩:=ih
     have hm:=h8 y hs gen _ hl hq
     refine⟨(h3 _ _).1,(h3 _ _).2,?_⟩
     change h9 y (bW cs.length p (b0 cs p c) (bY cs p q gen _))=_
     have hy:(b0 cs p c).length ≤ p:=by simp[b0]
     have hn : ∀ r∈b0 cs p c,r.length ≤ cs.length:=fun r hr=>by
      obtain⟨j,_,rfl⟩:=List.mem_map.mp hr
      by_cases hj:j=0 <;> simp[hj,(eg hd _).1,bN]
     have he:h9 y (b0 cs p c)=(c:A):=by
      rw[h5 y _ hy]
      obtain⟨p',hp'⟩ : ∃ p',p=p'+1:=⟨p-1,by have:=hp.pos;omega⟩
      have hw : ∀ k < p,bV (b0 cs p c) k=
        if k=0 then bP cs [c] else bN cs.length 0:=fun k hk=>by
       cases k <;> simp[b0,bV,hk]
      rw[hp',Finset.sum_range_succ',sum_eq_zero fun k hk=>by
       have hC:k+1 < p:=by have:=mem_range.mp hk;omega
       rw[← hp',hw (k+1) hC,if_neg (Nat.succ_ne_zero k),ee hd];simp]
      have hb:d3 cs∣dZ (bP cs [c])-dZ [c]:=
       ⟨-(dZ [c] /ₘ d3 cs),by
        rw[(eg hd [c]).2]
        have ht:=modByMonic_add_div (dZ [c]) (d3 cs)
        calc
         dZ [c] %ₘ d3 cs-dZ [c]
          = (dZ [c] %ₘ d3 cs+d3 cs*(dZ [c] /ₘ d3 cs)) -
           dZ [c]-d3 cs*(dZ [c] /ₘ d3 cs):=by ring
         _=d3 cs * -(dZ [c] /ₘ d3 cs):=by rw[ht];ring⟩
      rw[zero_add,← hp',hw 0 hp.pos,if_pos rfl,pow_zero,mul_one,ep hb];simp[dZ]
     rw[h6 y _ _ hy hm.1 hn hm.2.1,he,hm.2.2,hi,hB];simp only[dZ,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom]
 exact⟨h5,h4⟩
private lemma eJ
 {cs:List ℤ}(hK:bU cs=true){p:ℕ}(hp:p.Prime)(q:ℕ) : (∃ w:ℕ × List ℤ,b1 cs p q w=true)↔ ¬∃ x:en cs,x^p=(q:en cs):=by
 obtain⟨hd,hz⟩:=(el cs).mp hK
 have:Fact (Irreducible (d4 cs)):=⟨hz⟩
 have:CharZero (en cs):=charZero_of_injective_algebraMap (algebraMap ℚ _).injective
 have hs:(d4 cs).Monic:=(d_ cs).map _
 have hi:(d4 cs).natDegree=cs.length:=((d_ cs).natDegree_map _).trans (ea cs)
 let hP:PowerBasis ℚ (en cs):=powerBasis hs.ne_zero
 have ht:_V ℚ (en cs):=hP.finite
 have hy:Module.finrank ℚ (en cs)=cs.length:=by
  rw[hP.finrank,powerBasis_dim hs.ne_zero,hi]
 let he : ∀{A:Type} [CommRing A] [Algebra (en cs) A],A → List (List ℤ) → A:=fun {A} _ _ y u=>eG cs y u
 obtain⟨h3,h2⟩:=eH hd hp q
 constructor
 ·
  rintro⟨⟨a,gs⟩,hw⟩ ⟨x,hxp⟩
  unfold b1 at hw;dsimp only at hw;rw[and_eq_true,and_eq_true,and_eq_true,beq_eq,d5] at hw
  obtain⟨⟨⟨_,hlen⟩,h9⟩,_,hrows⟩:=hw
  obtain⟨_,hr⟩:=(el gs).mp h9
  have hA:=(h2 (A:=en cs) x hxp a (gs++[1])).2.2
  have hE : ∀ l:List (List ℤ),(∀ hT∈l,bR (bP cs hT)=true) → he x l=0:=by
   intro l hl;induction l with
   | nil=>rfl
   | cons r l ih=>
      change algebraMap (en cs) (en cs)
       (AdjoinRoot.mk (d4 cs) ((dZ r).map (_Z ℚ)))+
       x*he x l=0
      rw[ih (fun r' hr'=>hl r' (mem_cons_of_mem r hr')),mul_zero,add_zero]
      have hI:AdjoinRoot.mk (d4 cs) ((dZ r).map (_Z ℚ))=0:=
       mk_eq_zero.mpr (map_dvd (_Z ℚ) ((ej hd r).mp (hl r (mem_cons_self ..))))
      rw[hI,map_zero]
  have ho:eval₂ (_Z (en cs))
     (x+(a:en cs)*algebraMap (en cs) (en cs) (root (d4 cs))) (dZ (gs++[1]))=0:=
   hA.symm.trans (hE _ hrows)
  set γ : en cs:=x+(a:en cs)*root (d4 cs)
  have hγ_root:aeval γ (d4 gs)=0:=by
   change eval₂ (algebraMap ℚ (en cs)) γ ((dZ (gs++[1])).map (_Z ℚ))=0
   rw[eval₂_map]
   have hk:(algebraMap ℚ (en cs)).comp (_Z ℚ)=_Z (en cs):=_h fun _=>by simp
   rw[hk];simpa [γ] using ho
  have hu:(d4 gs).Monic:=(d_ gs).map _
  have hγ_int:IsIntegral ℚ γ := ⟨d4 gs,hu,hγ_root⟩
  have hD:minpoly ℚ γ = d4 gs:=(minpoly.eq_of_irreducible_of_monic hr hγ_root hu).symm
  have hJ:Module.finrank ℚ (adjoin ℚ ({γ}:Set (en cs)))≤
     Module.finrank ℚ (en cs):=
   Submodule.finrank_le (adjoin ℚ ({γ}:Set (en cs))).toSubmodule
  rw[adjoin.finrank hγ_int,hD,d4,(d_ gs).natDegree_map,ea,hlen,hy] at hJ
  have hU:cs.length < cs.length*p:=lt_mul_of_one_lt_right hd hp.one_lt
  omega
 ·
  intro hN
  set Qp:(en cs)[X]:=X^p-C (q:en cs)
  have hb:Irreducible Qp:=(bl hp (q:en cs)).mpr hN
  have hc:Qp.Monic:=Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  have:Fact (Irreducible Qp):=⟨hb⟩
  set L:=AdjoinRoot Qp
  let hQ:PowerBasis (en cs) L:=powerBasis hc.ne_zero
  have hf:_V (en cs) L:=hQ.finite
  have hg:_V ℚ L:=Module.Finite.trans (en cs) L
  have hG:Module.finrank ℚ L=cs.length*p:=by
   rw[← Module.finrank_mul_finrank ℚ (en cs) L,hy,hQ.finrank,powerBasis_dim hc.ne_zero,Polynomial.natDegree_X_pow_sub_C]
  set y:L:=root Qp
  have hO:y^p=(q:L):=by
   have h0:aeval y Qp=0:=eval₂_root Qp
   simp only[Qp,map_sub,map_pow,aeval_X,map_natCast] at h0;exact sub_eq_zero.mp h0
  set θL:L:=algebraMap (en cs) L (root (d4 cs))
  obtain⟨a,hq,hθ_in⟩:=bm (K:=ℚ) (L:=L) y θL
   (Algebra.IsIntegral.isIntegral y) (Algebra.IsIntegral.isIntegral θL)
  set η : L:=y+(a:L) * θL
  have hη_top:adjoin ℚ ({η}:Set L) = ⊤ :=by
   set Eη := adjoin ℚ ({η}:Set L)
   have hn : ∀ w:en cs,algebraMap (en cs) L w∈Eη := fun w=>by
     obtain⟨r,rfl⟩:=AdjoinRoot.mk_surjective w
     rw[r.as_sum_range,map_sum,map_sum];refine Eη.sum_mem fun j _ => ?_
     rw[← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow];have h1:algebraMap (en cs) L (AdjoinRoot.mk (d4 cs) (C (r.coeff j)))=algebraMap ℚ L (r.coeff j):=by rw[mk_C];exact (algebraMap_apply ℚ (en cs) L (r.coeff j)).symm
     rw[h1];exact Eη.mul_mem (Eη.algebraMap_mem _) (pow_mem hθ_in j)
   rw[eq_top_iff];intro z _
   obtain⟨r,rfl⟩:=AdjoinRoot.mk_surjective z
   rw[r.as_sum_range,map_sum];refine Eη.sum_mem fun j _ => ?_
   rw[← C_mul_X_pow_eq_monomial,map_mul,map_pow];exact Eη.mul_mem (hn _) (pow_mem hq j)
  have h6:IsIntegral ℤ y:=
   ⟨X^p-C (q:ℤ),Polynomial.monic_X_pow_sub_C _ hp.ne_zero,by
     simp[hO]⟩
  have hθ_intZ:IsIntegral ℤ θL:=
   ⟨d3 cs,d_ cs,by
     have h1:=congr_arg (algebraMap (en cs) L) (eval₂_root (d4 cs))
     change (algebraMap (en cs) L) (eval₂ (algebraMap ℚ (en cs)) (root (d4 cs)) ((d3 cs).map (_Z ℚ)))=_ at h1
     rw[map_zero,eval₂_map,Polynomial.hom_eval₂] at h1
     have hM:(algebraMap (en cs) L).comp ((algebraMap ℚ (en cs)).comp (_Z ℚ))=algebraMap ℤ L:=_h fun z=>by simp
     rw[hM] at h1;exact h1⟩
  have hL:IsIntegral ℤ (a:L):=⟨X-C (a:ℤ),monic_X_sub_C _,by simp⟩
  have hη_intZ:IsIntegral ℤ η := h6.add (hL.mul hθ_intZ)
  set G:ℤ[X]:=minpoly ℤ η
  have hH:minpoly ℚ η = G.map (_Z ℚ):=minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hη_intZ
  have hW:G.Monic:=minpoly.monic hη_intZ
  have hS:G.natDegree=cs.length*p:=by
   have h1:=adjoin.finrank (Algebra.IsIntegral.isIntegral (R:=ℚ) η)
   have hB:Module.finrank ℚ (adjoin ℚ ({η}:Set L))=Module.finrank ℚ L:=
     ((IntermediateField.equivOfEq hη_top).trans IntermediateField.topEquiv).toLinearEquiv.finrank_eq
   have hV:(minpoly ℚ η).natDegree=G.natDegree:=by rw[hH];exact hW.natDegree_map _
   exact hV.symm.trans (h1.symm.trans (hB.trans hG))
  let gs:List ℤ:=(List.range (cs.length*p)).map fun j=>G.coeff j
  have h7:gs.length=cs.length*p:=by simp[gs]
  have h4:d3 gs=G:=by
   ext j;rw[eb,h7]
   rcases lt_trichotomy j (cs.length*p) with hlt | rfl | hU
   · simp[gs,bJ,hlt]
   · simp[show G.coeff (cs.length*p)=1 by rw[← hS];exact hW.leadingCoeff]
   · have hN:(List.range (cs.length*p))[j]? = none:=List.getElem?_eq_none (by simp;omega)
     simp[gs,bJ,hN,hU.ne',_z (hS▸hU)]
  have h9:bU gs=true:=(el gs).mpr
   ⟨by rw[h7];exact Nat.mul_pos hd hp.pos,by
     rw[d4,h4,← hH];exact minpoly.irreducible (Algebra.IsIntegral.isIntegral η)⟩
  refine⟨(a,gs),?_⟩
  simp only[b1,and_eq_true,ble_eq,beq_eq,d5,true_and];refine⟨⟨⟨hp.two_le,h7⟩,h9⟩,?_⟩
  obtain⟨hF,_,hh⟩:=h2 y hO a (gs++[1])
  rw[show dZ (gs++[1])=G from h4] at hh
  set ev:=(gs++[1]).foldr (fun c acc=>
   bW cs.length p (b0 cs p c) (bY cs p q ((List.range p).map fun j=>
      if Nat.beq j 0 then bP cs [0,(a:ℤ)]
      else if Nat.beq j 1 then bP cs [1]
      else bN cs.length 0) acc)) []
  have hE:he y ev=0:=hh.trans (minpoly.aeval ℤ η)
  have hevl':ev.length ≤ p:=hF
  change eG cs y ev=0 at *;rw[h3 y ev hevl'] at hE
  have h5:hQ.dim=p:=by
   rw[powerBasis_dim hc.ne_zero,Polynomial.natDegree_X_pow_sub_C]
  have ha : ∑ i:Fin hQ.dim,AdjoinRoot.mk (d4 cs)
      ((dZ (bV ev i.val)).map (_Z ℚ)) • hQ.basis i=0:=by
   refine (sum_congr rfl fun i _=>by
     rw[hQ.basis_eq_pow i,show hQ.gen=y from AdjoinRoot.powerBasis_gen hc.ne_zero,Algebra.smul_def]).trans ?_
   rw[Fin.sum_univ_eq_sum_range (fun j=>algebraMap (en cs) L (AdjoinRoot.mk (d4 cs) ((dZ (bV ev j)).map (_Z ℚ)))*y^j) hQ.dim,h5];exact hE
  have h8:=Fintype.linearIndependent_iff.mp hQ.basis.linearIndependent _ ha
  intro hT hx
  have hrow':hT∈ev:=by simpa only[ev,beq_eq] using hx
  obtain⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hrow'
  have hR:j < hQ.dim:=by rw[h5];omega
  have hC:=h8 ⟨j,hR⟩
  simp only[bV,List.getElem?_eq_getElem hj,getD_some] at hC;rw[ej hd]
  have hv:=mk_eq_zero.mp hC
  have hm:=d_ cs
  rw[← modByMonic_eq_zero_iff_dvd hm];apply Polynomial.map_injective (_Z ℚ) Int.cast_injective
  rw[Polynomial.map_zero,Polynomial.map_modByMonic _ hm];exact (modByMonic_eq_zero_iff_dvd (hm.map _)).mpr hv
private lemma eL:Primrec₂ bJ:=c5 0
private lemma eM:Primrec₂ bK:=c5 0
private lemma eN:Primrec₂ cn:=
 Primrec.to₂ (cY.comp (c3.comp (_E.comp _1) (_E.comp _2)) (cH (_G.comp (_E.comp _1)) (_k true) (cY.comp _C (c3.comp (eM.comp _A _D)
     (eM.comp _B _D)))))
private lemma eO:Primrec₂ (cy (α := ℕ)):=c7
private lemma eP:Primrec (fun p:List ℤ × List ℤ=>bP p.1 p.2):=dd _1 _2
private lemma eQ :
  Primrec (fun t:List ℤ×ℕ × b2=>cg t.1 t.2.1 t.2.2):=
 dt _1 _C _D
private lemma eR :
  Primrec (fun s:(List ℤ × List (ℕ×ℕ)×ℕ × List cb) × cD=>cF s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2):=
 dN _A
  _3
  (_1.comp _4)
  (_2.comp _4) _2
private lemma eS{cs:List ℤ}(hd:1 ≤ cs.length)(f:List ℤ) :
 (bP cs f).length=cs.length:=(eg hd f).1
private lemma eT{cs:List ℤ}(hd:1 ≤ cs.length)(f:List ℤ) :
 dZ (bP cs f)=dZ f %ₘ d3 cs:=(eg hd f).2
private noncomputable def eU(k:ℕ)(e:List ℕ):Fin k →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun i:Fin k=>bK e i.val
private def eV(k:ℕ)(s:Fin k →₀ ℕ):List ℕ:=(List.range k).map fun i=>if h:i < k then s ⟨i,h⟩ else 0
private lemma eW(k:ℕ)(e:List ℕ)(i:Fin k) :
 eU k e i=bK e i.val:=rfl
private lemma eX(k:ℕ)(e:List ℕ)(s:Fin k →₀ ℕ) : eU k e=s↔cd k e=eV k s:=by
 constructor
 · intro h;subst h
   apply List.ext_getElem (by simp[cd,eV])
   intro i h0 _
   have h1:i < k:=by simpa [cd] using h0
   simp[cd,eV,h1,eW]
 · intro h;ext i
   have hi:=congr_arg (fun l=>bK l i.val) h
   simpa [cd,eV,bK,i.isLt,eW] using hi
private lemma eY(k:ℕ)(e:List ℕ) :
  eV k (eU k e)=cd k e:=
 ((eX k e (eU k e)).mp rfl).symm
private noncomputable def eZ(cs:List ℤ)(k:ℕ)(f:cb) :
  _M (Fin k) (en cs):=
 f.foldl (fun acc t=>acc+_n (eU k t.1) (eo cs t.2)) 0
private lemma e3{α : Type*}(p : α → Bool)(l:List α) : l.foldl (fun b x=>b&&p x) true=true ↔ ∀ x∈l,p x=true:=by
 have h : ∀ init,l.foldl (fun b x=>b&&p x) init=true↔
   init=true ∧ ∀ x∈l,p x=true:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    intro init;rw[foldl_cons,ih,and_eq_true];simp only[List.mem_cons]
    exact⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨h1,fun x hx=>hx.elim (fun e=>e▸h2) (h3 x)⟩,fun ⟨h1,h2⟩=>⟨⟨h1,h2 a (Or.inl rfl)⟩,fun x hx=>h2 x (Or.inr hx)⟩⟩
 simpa using h true
private lemma e4(f:cb):cc f=true ↔ ∀ t∈f,b3 t.2=true:=e3 _ f
private lemma e5(fs:List cb) :
  cA fs=true ↔ ∀ f∈fs,cc f=true:=
 e3 _ fs
private lemma e6{f g:cb}(hf:cc f=true)(hg:cc g=true) :
  cc (f++g)=true:=
 (e4 _).mpr fun t ht=>(List.mem_append.mp ht).elim ((e4 f).mp hf t) ((e4 g).mp hg t)
private lemma e7(cs:List ℤ)(k:ℕ):eZ cs k []=0:=rfl
private lemma e8(cs:List ℤ)(k:ℕ)(t:List ℕ × b2)(f:cb) : eZ cs k (t::f)=_n (eU k t.1) (eo cs t.2)+eZ cs k f:=by
 have h : ∀(l:cb) (init:_M (Fin k) (en cs)),l.foldl (fun acc s=>acc+_n (eU k s.1) (eo cs s.2)) init=
    init+eZ cs k l:=by
  intro l;induction l with
  | nil=>intro init;simp[eZ]
  | cons s l ih=>
    intro init;simp only[eZ,foldl_cons,zero_add] at ih ⊢
    rw[ih,ih (_n _ _),add_assoc]
 change List.foldl _ (0+_n _ _) f=_;rw[zero_add,h]
private lemma e9(cs:List ℤ)(k:ℕ)(f g:cb) : eZ cs k (f++g)=eZ cs k f+eZ cs k g:=by
 induction f with
 | nil=>simp[e7]
 | cons t f ih=>simp only[List.cons_append,e8,ih,add_assoc]
private lemma e_(cs:List ℤ)(k:ℕ)(f:cb)(s:Fin k →₀ ℕ) (hs:(eZ cs k f).coeff s≠0) : ∃ t∈f,eU k t.1=s:=by
 induction f with
 | nil=>simp[e7] at hs
 | cons t f ih=>
   rw[e8,MvPolynomial.coeff_add,MvPolynomial.coeff_monomial] at hs
   by_cases h0:eU k t.1=s
   · exact⟨t,mem_cons_self ..,h0⟩
   · rw[if_neg h0,zero_add] at hs
     obtain⟨t',ht',he⟩:=ih hs
     exact⟨t',mem_cons_of_mem _ ht',he⟩
private lemma e'{cs:List ℤ}(hd:1 ≤ cs.length)(k:ℕ){f:cb} (hf:cc f=true)(s:Fin k →₀ ℕ) : b3 (cp cs k f (eV k s))=true∧
   (cp cs k f (eV k s)).2.length ≤ cs.length∧
   eo cs (cp cs k f (eV k s))=(eZ cs k f).coeff s:=by
 have h5 : ∀(l:cb),(∀ t∈l,b3 t.2=true)→
   ∀(acc:b2) (p:_M (Fin k) (en cs)),b3 acc=true → acc.2.length ≤ cs.length → eo cs acc=p.coeff s→
    let r:=l.foldl (fun a t=>
      if cn (cd k t.1) (eV k s) then
       b7 cs.length a (t.2.1,bP cs t.2.2) else a) acc
    let q:=l.foldl (fun a t=>a+_n (eU k t.1) (eo cs t.2)) p
    b3 r=true∧r.2.length ≤ cs.length∧eo cs r=q.coeff s:=by
  intro l;induction l with
  | nil=>intro _ acc p h1 h2 h3;exact⟨h1,h2,h3⟩
  | cons t l ih=>
    intro hl acc p hv h4 h9
    have h8:b3 (t.2.1,bP cs t.2.2)=true:=hl t (mem_cons_self ..)
    have h7:=fun t' ht'=>hl t' (mem_cons_of_mem _ ht')
    have h6:=eA hd t.2
    simp only[foldl_cons]
    by_cases h0:cn (cd k t.1) (eV k s)=true
    · rw[if_pos h0]
      have hb:eU k t.1=s:=(eX k t.1 s).mpr ((co _ _).mp h0)
      have ha:=eu (d:=cs.length) hv h8
      refine ih h7 _ _ ha.1 ha.2 ?_
      rw[MvPolynomial.coeff_add,MvPolynomial.coeff_monomial,if_pos hb,← h9,ey hv h8 h4 (le_of_eq h6.2),h6.1]
    · rw[if_neg h0]
      have hb:eU k t.1≠s:=fun h=>h0 ((co _ _).mpr ((eX k t.1 s).mp h))
      refine ih h7 acc _ hv h4 ?_
      rw[MvPolynomial.coeff_add,MvPolynomial.coeff_monomial,if_neg hb,add_zero,h9]
 exact h5 f ((e4 f).mp hf) (b4 cs.length) 0
  (by simp[b4,b3]) (by simp[b4,bN])
  (by rw[er hd,MvPolynomial.coeff_zero])
private lemma fa{cs:List ℤ}(h4:bU cs=true)(k:ℕ){f:cb} (hf:cc f=true) : cq cs k f=true↔eZ cs k f=0:=by
 have hd:1 ≤ cs.length:=((el cs).mp h4).1
 unfold cq;rw[e3]
 constructor
 · intro h2;ext s;rw[MvPolynomial.coeff_zero]
   by_contra hs
   obtain⟨t,ht,rfl⟩:=e_ cs k f s hs
   have h1:=h2 t ht
   rw[← eY,eB h4] at h1;rw[← (e' hd k hf (eU k t.1)).2.2] at hs;exact hs h1.2
 · intro h0 t _
   have h3:=e' hd k hf (eU k t.1)
   rw[← eY,eB h4];exact⟨h3.1,by rw[h3.2.2,h0,MvPolynomial.coeff_zero]⟩
private lemma fb(p:List ℤ):dZ (p.map Neg.neg) = -dZ p:=by
 induction p with
 | nil=>simp[dZ]
 | cons c p ih=>simp only[List.map_cons,dZ,ih,map_neg];ring
private lemma fc(f:cb):cc (cj f)=cc f:=by
 simp only[cj,cc,List.foldl_map];rfl
private lemma fd(cs:List ℤ)(k:ℕ)(f:cb) : eZ cs k (cj f) = -eZ cs k f:=by
 induction f with
 | nil=>simp[cj,e7]
 | cons t f ih=>
   simp only[cj,List.map_cons,e8] at ih ⊢
   have hn:eo cs (t.2.1,t.2.2.map Neg.neg) = -eo cs t.2:=by
    simp only[eo,fb,Polynomial.map_neg,map_neg,mul_neg]
   rw[hn,map_neg,ih];ring
private lemma fe{cs:List ℤ}(h0:bU cs=true)(k:ℕ){f g:cb} (hf:cc f=true)(hg:cc g=true) : ct cs k f g=true↔eZ cs k f=eZ cs k g:=by
 unfold ct;rw[fa h0 k (e6 hf (by rwa[fc])),e9,fd,add_neg_eq_zero]
private lemma ff(cs:List ℤ)(k:ℕ){c:b2}(hc:b3 c=true) :
 cc (cg cs k c)=true:=by simp[cg,cc,hc]
private lemma fg(cs:List ℤ)(k:ℕ)(c:b2) : eZ cs k (cg cs k c)=MvPolynomial.C (eo cs c):=by
 have h0:eU k (cd k [])=0:=by ext i;simp[eW,cd,bK,i.isLt]
 simp[cg,e8,e7,h0]
private lemma fh{cs:List ℤ}(hd:1 ≤ cs.length)(k:ℕ)(i:Fin k) : cc (ci cs k i.val)=true∧ eZ cs k (ci cs k i.val)=MvPolynomial.X i:=by
 refine⟨by simp[ci,cc,b5,b3],?_⟩
 have he:eU k ((List.range k).map fun j=>if Nat.beq j i.val then 1 else 0)=
    Finsupp.single i 1:=by
  ext j
  simp only[eW,bK,List.getElem?_map,List.getElem?_range j.isLt,Option.map_some,getD_some,Finsupp.single_apply]
  by_cases h0:j=i
  · subst h0;simp
  · have h1:j.val≠i.val:=fun h=>h0 (Fin.ext h)
    have hne':i≠j:=fun h=>h0 h.symm
    simp[h1,hne']
 simp only[ci,e8,e7,add_zero,he,es hd,MvPolynomial.X]
private lemma fi{cs:List ℤ}(hd:1 ≤ cs.length)(k:ℕ){f g:cb} (hf:cc f=true)(hg:cc g=true) :
  cc (ck cs k f g)=true∧eZ cs k (ck cs k f g)=eZ cs k f*eZ cs k g:=by
 have h0 : ∀(t1:List ℕ × b2),b3 t1.2=true→
   let h9:cb:=g.map fun t2=>
    ((List.range k).map fun i=>bK t1.1 i+bK t2.1 i,b8 cs t1.2 (t2.2.1,bP cs t2.2.2))
   cc h9=true∧eZ cs k h9=_n (eU k t1.1) (eo cs t1.2)*eZ cs k g:=by
  intro t1 ha
  have h7:=(e4 g).mp hg
  refine⟨(e4 _).mpr fun s hs=>by
   obtain⟨t2,h3,rfl⟩:=List.mem_map.mp hs
   exact (ew (cs:=cs) ha (h7 t2 h3)).1,?_⟩
  clear hg
  induction g with
  | nil=>simp[e7]
  | cons t2 g ih=>
    have h3:b3 (t2.2.1,bP cs t2.2.2)=true:=h7 t2 (mem_cons_self ..)
    have h4:=eA hd t2.2
    simp only[List.map_cons,e8,mul_add,ih (fun s hs=>h7 s (mem_cons_of_mem _ hs))];congr 1
    have h1:eU k ((List.range k).map fun i=>bK t1.1 i+bK t2.1 i)=
      eU k t1.1+eU k t2.1:=by
     ext i;simp[eW,bK,i.isLt]
    rw[h1,ez hd (x:=t1.2) (le_of_eq h4.2),h4.1,MvPolynomial.monomial_mul]
 have h2:=(e4 f).mp hf
 clear hf;unfold ck
 induction f with
 | nil=>simp[e7,cc]
 | cons t1 f ih=>
   obtain⟨h6,h8⟩:=h0 t1 (h2 t1 (mem_cons_self ..))
   obtain⟨h5,hb⟩:=ih (fun s hs=>h2 s (mem_cons_of_mem _ hs))
   simp only[List.foldr_cons];exact⟨e6 h6 h5,by rw[e9,h8,hb,e8,add_mul]⟩
private lemma fj{cs:List ℤ}(hd:1 ≤ cs.length)(k:ℕ){f:cb} (hf:cc f=true)(n:ℕ) : cc (cm cs k f n)=true∧eZ cs k (cm cs k f n)=eZ cs k f^n:=by
 unfold cm
 induction n with
 | zero=>
   simp only[List.range_zero,foldl_nil,pow_zero]
   exact⟨ff cs k (by simp[b5,b3]),
    by rw[fg,es hd,map_one]⟩
 | succ n ih=>
   rw[range_succ,foldl_append,foldl_cons,foldl_nil,pow_succ]
   obtain⟨h1,h0⟩:=fi hd k ih.1 hf
   exact⟨h1,by rw[h0,ih.2]⟩
private lemma fl{cs:List ℤ}(hd:1 ≤ cs.length)(k:ℕ){as gs:List cb} (h4:cA as=true)(h8:cA gs=true) : cc (cu cs k as gs)=true∧
   eZ cs k (cu cs k as gs)∈Ideal.span {p | p∈gs.map (eZ cs k)}:=by
 set I:=Ideal.span {p | p∈gs.map (eZ cs k)}
 have h0 : ∀ af∈List.zip as gs,cc af.1=true∧cc af.2=true∧eZ cs k af.2∈I:=by
  intro ⟨a,g⟩ hmem
  exact⟨(e5 as).mp h4 a (List.of_mem_zip hmem).1,(e5 gs).mp h8 g (List.of_mem_zip hmem).2,
   Ideal.subset_span (List.mem_map_of_mem (List.of_mem_zip hmem).2)⟩
 have h3 : ∀(l:List (cb × cb)),(∀ af∈l,cc af.1=true∧cc af.2=true∧eZ cs k af.2∈I)→
   ∀(acc:cb),cc acc=true → eZ cs k acc∈I→
    let r:=l.foldl (fun b af=>ck cs k af.1 af.2++b) acc
    cc r=true∧eZ cs k r∈I:=by
  intro l;induction l with
  | nil=>intro _ acc h1 h2;exact⟨h1,h2⟩
  | cons af l ih=>
    intro hl acc h1 h2
    obtain⟨ha,hg,h5⟩:=hl af (mem_cons_self ..)
    obtain⟨h7,h6⟩:=fi hd k ha hg
    refine ih (fun x hx=>hl x (mem_cons_of_mem _ hx)) _ (e6 h7 h1) ?_
    rw[e9,h6];exact I.add_mem (I.mul_mem_left _ h5) h2
 exact h3 (List.zip as gs) h0 [] (by simp[cc]) (by rw[e7];exact I.zero_mem)
private lemma fm{cs:List ℤ}(hd:1 ≤ cs.length)(k:ℕ) (p:_M (Fin k) (en cs)) : ∃ f:cb,cc f=true∧eZ cs k f=p:=by
 have h0 : ∀(L:List (Fin k →₀ ℕ)),∃ f:cb,cc f=true∧
    eZ cs k f=(L.map fun s=>_n s (p.coeff s)).sum:=by
  intro L;induction L with
  | nil=>exact⟨[],by simp[cc],rfl⟩
  | cons s L ih=>
    obtain⟨f,hf,h6⟩:=ih
    obtain⟨c,h1,_,h5⟩:=eC hd (p.coeff s)
    refine⟨(eV k s,c)::f,(e4 _).mpr fun t ht=>(List.mem_cons.mp ht).elim (fun e=>e▸h1) ((e4 f).mp hf t),?_⟩
    have hs:eU k (eV k s)=s:=
     (eX k (eV k s) s).mpr (by
      apply List.ext_getElem (by simp[cd,eV])
      intro i h3 _
      have h4:i < k:=by simpa [cd] using h3
      simp[cd,eV,bK,h4])
    simp only[e8,hs,h5,h6,List.map_cons,List.sum_cons]
 obtain⟨f,hf,h6⟩:=h0 p.support.toList
 refine⟨f,hf,h6.trans ?_⟩
 have h2:(p.support.toList.map fun s=>_n s (p.coeff s)).sum=
   ∑ s∈p.support,_n s (p.coeff s):=by
  rw[← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList];rfl
 rw[h2];exact p.as_sum.symm
private lemma fo{cs:List ℤ}(hd:1 ≤ cs.length)(k:ℕ) {gs:List cb}(ha:cA gs=true)
  {q:_M (Fin k) (en cs)}(hq:q∈Ideal.span {p | p∈gs.map (eZ cs k)}) :
  ∃ as:List cb,cA as=true∧eZ cs k (cu cs k as gs)=q:=by
 have h0 : ∀(l:List (cb × cb)) (init:cb),eZ cs k (l.foldl (fun b af=>ck cs k af.1 af.2++b) init)=
    eZ cs k (l.foldl (fun b af=>ck cs k af.1 af.2++b) [])+eZ cs k init:=by
  intro l;induction l with
  | nil=>intro init;simp[e7]
  | cons af l ih=>
    intro init;simp only[foldl_cons]
    rw[ih,ih (ck cs k af.1 af.2++[]),e9,e9,e7,add_zero,add_assoc]
 induction gs generalizing q with
 | nil=>
   have h9:q=0:=by
    have:{p:_M (Fin k) (en cs) | p∈([]:List _)} = ∅ :=by ext;simp
    rw[List.map_nil,this,Ideal.span_empty,Ideal.mem_bot] at hq;exact hq
   exact⟨[],by simp[cA],by simp[cu,e7,h9]⟩
 | cons g gs ih=>
   have h6:cc g=true:=(e5 _).mp ha g (mem_cons_self ..)
   have h1:cA gs=true:=
    (e5 _).mpr fun x hx=>(e5 _).mp ha x (mem_cons_of_mem _ hx)
   have h4:{p | p∈(g::gs).map (eZ cs k)}=
     insert (eZ cs k g) {p | p∈gs.map (eZ cs k)}:=by
    ext p;simp
   rw[h4,Ideal.span_insert,Submodule.mem_sup] at hq
   obtain⟨q₁,h7,q₂,hb,rfl⟩:=hq
   rw[Ideal.mem_span_singleton] at h7
   obtain⟨r,rfl⟩:=h7
   obtain⟨a,h5,h8⟩:=fm hd k r
   obtain⟨as,h2,h3⟩:=ih h1 hb
   refine⟨a::as,(e5 _).mpr fun x hx=>(List.mem_cons.mp hx).elim (fun e=>e▸h5) ((e5 as).mp h2 x),?_⟩
   unfold cu at h3 ⊢;rw[List.zip_cons_cons,foldl_cons,h0,h3,e9,e7,add_zero,(fi hd k h5 h6).2,h8,mul_comm (eZ cs k g) r,add_comm]
private lemma fp{cs:List ℤ}(hb:bU cs=true) (S:List (ℕ×ℕ))(k:ℕ)(proved:List (List cb))(step:List cb × cw)
   : let _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp hb).2⟩
   (∀ gs∈proved,br (en cs) S k (gs.map (eZ cs k)))→
   ∀ gs∈cB cs S k proved step,br (en cs) S k (gs.map (eZ cs k)):=by
 have hd:1 ≤ cs.length:=((el cs).mp hb).1
 have _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp hb).2⟩
 intro _ hprev
 have h6 : ∀(c:Bool) {a b:List (List cb)},(c=true → ∀ gs∈a,br (en cs) S k (gs.map (eZ cs k)))→
     (∀ gs∈b,br (en cs) S k (gs.map (eZ cs k)))→
     ∀ gs∈(if c=true then a else b),br (en cs) S k (gs.map (eZ cs k)):=by
   intro c a b ht hf;cases c;exact hf;exact ht rfl
 unfold cB;dsimp only;refine h6 _ (fun hok hs hmem => ?_) hprev
 rcases List.mem_cons.mp hmem with rfl | hold
 · set gs:=step.1;set hl:=step.2.1;set as:=step.2.2.1
   set u:=step.2.2.2.1;set v:=step.2.2.2.2.1
   set m:=step.2.2.2.2.2.1;set pq:=step.2.2.2.2.2.2
   by_cases hi:Nat.beq hl 0=true
   · rw[if_pos hi] at hok
     simp only[and_eq_true] at hok
     obtain⟨⟨hgs,has⟩,heq⟩:=hok
     obtain⟨hj,hh⟩:=fl hd k has hgs
     have h1:=(fe hb k (ff cs k (by simp[b6,b3])) hj).mp heq
     rw[fg,et hd 1,Int.cast_one,map_one] at h1;exact br.one_mem (by rwa[h1])
   · rw[if_neg hi] at hok
     by_cases hc:Nat.beq hl 1=true
     · rw[if_pos hc] at hok
       simp only[and_eq_true,cz] at hok
       obtain⟨⟨⟨⟨⟨⟨hgs,hu⟩,hv⟩,has⟩,heq⟩,hup⟩,hvp⟩:=hok
       obtain⟨hj,hh⟩:=fl hd k has hgs
       obtain⟨h8,h7⟩:=fi hd k hu hv
       obtain⟨he,hg⟩:=fj hd k h8 (m+1)
       have h1:=(fe hb k he hj).mp heq
       rw[hg,h7] at h1
       exact br.split (eZ cs k u) (eZ cs k v) m (by rwa[h1])
        (hprev _ hup) (hprev _ hvp)
     · rw[if_neg hc] at hok
       simp only[and_eq_true,cz] at hok
       obtain⟨⟨⟨⟨⟨⟨hS,hgs⟩,hu⟩,hv⟩,has⟩,heq⟩,hvp⟩:=hok
       obtain⟨hj,hh⟩:=fl hd k has hgs
       obtain⟨h4,h5⟩:=fj hd k hu pq.1
       obtain⟨ha,h3⟩:=fj hd k hv pq.1
       have hk:cc (cg cs k (b6 cs (pq.2:ℤ)))=true:=ff cs k (by simp[b6,b3])
       obtain⟨h2,h9⟩:=fi hd k hk ha
       have h0:cc (cm cs k u pq.1++
         cj (ck cs k (cg cs k (b6 cs (pq.2:ℤ))) (cm cs k v pq.1)))=
         true:=e6 h4 (by rwa[fc])
       obtain⟨he,hg⟩:=fj hd k h0 (m+1)
       have h1:=(fe hb k he hj).mp heq
       rw[hg,e9,fd,h5,h9,fg,et hd (pq.2:ℤ),Int.cast_natCast,h3,← sub_eq_add_neg] at h1
       exact br.root pq.1 pq.2 (eZ cs k u) (eZ cs k v) m hS (by rwa[h1])
        (hprev _ hvp)
 · exact hprev hs hold
private lemma fq{cs:List ℤ}(hn:bU cs=true) (S:List (ℕ×ℕ))(k:ℕ){fs:List cb}(hy:cA fs=true) : (∃ hj:cx,cC cs S k fs hj=true)↔
    let _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp hn).2⟩
    br (en cs) S k (fs.map (eZ cs k)):=by
 have hd:1 ≤ cs.length:=((el cs).mp hn).1
 have _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp hn).2⟩
 constructor
 · rintro⟨hj,h0⟩
   unfold cC at h0;rw[cz] at h0
   have he : ∀(c:cx) (init:List (List cb)),(∀ gs∈init,br (en cs) S k (gs.map (eZ cs k)))→
     ∀ gs∈c.foldl (cB cs S k) init,br (en cs) S k (gs.map (eZ cs k)):=by
    intro c;induction c with
    | nil=>intro init h;exact h
    | cons st c ih=>intro init h;exact ih _ (fp hn S k init st h)
   exact he hj [] (fun _ h=>nomatch h) fs h0
 · have h3 : ∀(c:cx) (init:List (List cb)) (x:List cb),x∈init → x∈c.foldl (cB cs S k) init:=by
    intro c;induction c with
    | nil=>intro _ _ h;exact h
    | cons st c ih=>
      intro init x hx
      have h8 : ∀{p:Prop} [Decidable p] {a b:List (List cb)},x∈c.foldl (cB cs S k) a → x∈c.foldl (cB cs S k) b→
        x∈c.foldl (cB cs S k) (if p then a else b):=by
       intro p _ a b ha hb;split_ifs;exact ha;exact hb
      unfold cB;dsimp only;exact h8 (ih _ x (mem_cons_of_mem _ hx)) (ih _ x hx)
   have hh : ∀(P:List (_M (Fin k) (en cs))),br (en cs) S k P→
     ∀(gs:List cb),cA gs=true → gs.map (eZ cs k)=P→
     ∀(init:List (List cb)),∃ hj:cx,gs∈hj.foldl (cB cs S k) init:=by
    intro P hf
    induction hf with
    | one_mem h1=>
      intro gs hC hw init;subst hw
      obtain⟨as,hB,hl⟩:=fo hd k hC h1
      obtain⟨hz,_⟩:=fl hd k hB hC
      refine⟨[(gs,(0,as,[],[],0,(0,0)))],?_⟩
      simp only[foldl_cons,foldl_nil,cB]
      have ho:(cA gs&&cA as&&
        ct cs k (cg cs k (b6 cs 1)) (cu cs k as gs))=true:=by
       simp only[and_eq_true,hC,hB,true_and];rw[fe hn k (ff cs k (by simp[b6,b3])) hz,fg,et hd 1,Int.cast_one,map_one,hl]
      simp[ho]
    | split g h m hpow _ _ ihg ihh=>
      intro gs hC hw init;subst hw
      obtain⟨u,hu,rfl⟩:=fm hd k g
      obtain⟨v,hv,rfl⟩:=fm hd k h
      have ht:cA (u::gs)=true:=(e5 _).mpr fun x hx=>(List.mem_cons.mp hx).elim (fun e=>e▸hu) ((e5 gs).mp hC x)
      have hp:cA (v::gs)=true:=(e5 _).mpr fun x hx=>(List.mem_cons.mp hx).elim (fun e=>e▸hv) ((e5 gs).mp hC x)
      obtain⟨c1,hr⟩:=ihg (u::gs) ht rfl init
      obtain⟨c2,hm⟩:=ihh (v::gs) hp rfl (c1.foldl (cB cs S k) init)
      have hc1':=h3 c2 _ _ hr
      obtain⟨as,hB,hl⟩:=fo hd k hC hpow
      obtain⟨hz,_⟩:=fl hd k hB hC
      obtain⟨hc,h9⟩:=fi hd k hu hv
      obtain⟨hq,hs⟩:=fj hd k hc (m+1)
      refine⟨c1++c2++[(gs,(1,as,u,v,m,(0,0)))],?_⟩
      simp only[foldl_append,foldl_cons,foldl_nil,cB]
      have hk:ct cs k (cm cs k (ck cs k u v) (m+1))
        (cu cs k as gs)=true:=by
       rw[fe hn k hq hz,hs,h9,hl]
      have hu':cy (u::gs)
        (c2.foldl (cB cs S k) (c1.foldl (cB cs S k) init))=true:=
       (cz _ _).mpr hc1'
      have hv':cy (v::gs)
        (c2.foldl (cB cs S k) (c1.foldl (cB cs S k) init))=true:=
       (cz _ _).mpr hm
      simp[hC,hu,hv,hB,hk,hu',hv']
    | root p q u₀ v₀ m hS hpow _ ihv=>
      intro gs hC hw init;subst hw
      obtain⟨u,hu,rfl⟩:=fm hd k u₀
      obtain⟨v,hv,rfl⟩:=fm hd k v₀
      have hp:cA (v::gs)=true:=(e5 _).mpr fun x hx=>(List.mem_cons.mp hx).elim (fun e=>e▸hv) ((e5 gs).mp hC x)
      obtain⟨c1,hr⟩:=ihv (v::gs) hp rfl init
      obtain⟨as,hB,hl⟩:=fo hd k hC hpow
      obtain⟨hz,_⟩:=fl hd k hB hC
      obtain⟨h6,h7⟩:=fj hd k hu p
      obtain⟨hi,h5⟩:=fj hd k hv p
      have hA:cc (cg cs k (b6 cs (q:ℤ)))=true:=ff cs k (by simp[b6,b3])
      obtain⟨h4,hg⟩:=fi hd k hA hi
      have h2:cc (cm cs k u p++
        cj (ck cs k (cg cs k (b6 cs (q:ℤ))) (cm cs k v p)))=true:=
       e6 h6 (by rwa[fc])
      obtain⟨hq,hs⟩:=fj hd k h2 (m+1)
      have hk:ct cs k
        (cm cs k (cm cs k u p++cj (ck cs k (cg cs k (b6 cs (q:ℤ))) (cm cs k v p))) (m+1))
        (cu cs k as gs)=true:=by
       rw[fe hn k hq hz,hs,e9,fd,h7,hg,fg,et hd (q:ℤ),Int.cast_natCast,h5,← sub_eq_add_neg,hl]
      refine⟨c1++[(gs,(2,as,u,v,m,(p,q)))],?_⟩
      simp only[foldl_append,foldl_cons,foldl_nil,cB]
      have hS':cy (p,q) S=true:=(cz _ _).mpr hS
      have hv':cy (v::gs) (c1.foldl (cB cs S k) init)=true:=(cz _ _).mpr hr
      simp[hS',hC,hu,hv,hB,hk,hv']
   intro hf
   obtain⟨hj,h0⟩:=hh _ hf fs hy rfl []
   exact⟨hj,(cz _ _).mpr h0⟩
private lemma fr{cs:List ℤ}(hd:1 ≤ cs.length){x:b2} (hx:b3 x=true)(h0:x.2.length ≤ cs.length)(n:ℕ) :
  b3 (b9 cs x n)=true∧(b9 cs x n).2.length ≤ cs.length∧ eo cs (b9 cs x n)=eo cs x^n:=by
 unfold b9
 induction n with
 | zero=>
   simp only[List.range_zero,foldl_nil,pow_zero];exact⟨by simp[b5,b3],le_of_eq (eS hd [1]),es hd⟩
 | succ n ih=>
   rw[range_succ,foldl_append,foldl_cons,foldl_nil,pow_succ]
   have hm:=ew (cs:=cs) ih.1 hx
   exact⟨hm.1,hm.2,by rw[ez hd (x:=_) h0,ih.2.2]⟩
private lemma ft{cs cs':List ℤ}(hc:1 ≤ cs'.length){emb:b2} (h7:b3 emb=true)(h0:aeval (eo cs' emb) (d4 cs)=0)
  (k:ℕ){αs:List b2}(hαlen : αs.length=k)
  (hαv : ∀ a ∈ αs,b3 a=true∧a.2.length ≤ cs'.length)
  {f:cb}(hf:cc f=true) :
  b3 (cv cs' emb k αs f)=true∧ (cv cs' emb k αs f).2.length ≤ cs'.length∧ eo cs' (cv cs' emb k αs f)= MvPolynomial.eval₂ (eE h0)
     (fun i:Fin k=>eo cs' (αs[i.val]'(by omega))) (eZ cs k f):=by
 have h8 : ∀(e:List ℕ) (m:ℕ) (ht:m ≤ k),
   let r:=(List.range m).foldl
    (fun pr i=>b8 cs' pr (b9 cs' ((αs[i]?).getD (b4 cs'.length)) (bK e i)))
    (b5 cs')
   b3 r=true∧r.2.length ≤ cs'.length∧
    eo cs' r = ∏ i:Fin m,eo cs' (αs[i.val]'(by omega))^bK e i.val:=by
  intro e m;induction m with
  | zero=>
    intro _
    exact⟨by simp[b5,b3],le_of_eq (eS hc [1]),by simp[es hc]⟩
  | succ m ih=>
    intro ht
    obtain⟨hh,hq,hr⟩:=ih (by omega)
    have hp:m < αs.length:=by omega
    have h6:(αs[m]?).getD (b4 cs'.length) = αs[m]'hp:=by simp[hp]
    have ha:=hαv (αs[m]'hp) (getElem_mem hp)
    obtain⟨h9,hi,hk⟩:=fr hc ha.1 ha.2
     (bK e m)
    simp only[range_succ,foldl_append,foldl_cons,foldl_nil,h6]
    have hm:=ew (cs:=cs') hh h9
    refine⟨hm.1,hm.2,?_⟩
    rw[ez hc (x:=_) hi,hr,hk,Fin.prod_univ_castSucc];rfl
 have h5 : ∀(l:cb),(∀ t∈l,b3 t.2=true)→
   ∀(acc:b2) (p:_M (Fin k) (en cs)),b3 acc=true → acc.2.length ≤ cs'.length→
    eo cs' acc=MvPolynomial.eval₂ (eE h0)
     (fun i:Fin k=>eo cs' (αs[i.val]'(by omega))) p→
    let r:=l.foldl (fun a t=>
     let hj:=(List.range k).foldl
      (fun pr i=>b8 cs' pr (b9 cs' ((αs[i]?).getD (b4 cs'.length)) (bK t.1 i)))
      (b5 cs')
     b7 cs'.length a (b8 cs' (ca cs' emb t.2) hj)) acc
    let q:=l.foldl (fun a t=>a+_n (eU k t.1) (eo cs t.2)) p
    b3 r=true∧r.2.length ≤ cs'.length∧
     eo cs' r=MvPolynomial.eval₂ (eE h0)
      (fun i:Fin k=>eo cs' (αs[i.val]'(by omega))) q:=by
  intro l;induction l with
  | nil=>intro _ acc p h1 h2 h3;exact⟨h1,h2,h3⟩
  | cons t l ih=>
    intro hl acc p hv h4 ho
    obtain⟨hb,hw,hn⟩:=h8 t.1 k (le_refl k)
    obtain⟨he,_,hg⟩:=eF hc h7 h0 (hl t (mem_cons_self ..))
    have hd:=ew (cs:=cs') he hb
    have hu:=eu (d:=cs'.length) hv hd.1
    refine ih (fun s hs=>hl s (mem_cons_of_mem _ hs)) _ _ hu.1 hu.2 ?_
    rw[MvPolynomial.eval₂_add,← ho,ey hv hd.1 h4 hd.2,ez hc (x:=_) hw,hg,hn,MvPolynomial.eval₂_monomial];congr 2
    rw[Finsupp.prod_fintype _ _ (fun _=>by simp)];rfl
 exact h5 f ((e4 f).mp hf) (b4 cs'.length) 0
  (by simp[b4,b3]) (by simp[b4,bN])
  (by rw[er hc,MvPolynomial.eval₂_zero])
private lemma fu{cs:List ℤ} {S:List (ℕ×ℕ)}(h5 : ∀ pq∈S,pq.1.Prime)(k:ℕ) {fs:List cb}(h7:cA fs=true) {w:cD}(hw:cF cs S k fs w=true) :
   bU w.1=true∧b3 w.2.1=true∧ ∃(h2:aeval (eo w.1 w.2.1) (d4 cs)=0) (hαlen:w.2.2.1.length=k), (∀ f∈fs,MvPolynomial.eval₂ (eE h2)
      (fun i:Fin k=>eo w.1 (w.2.2.1[i.val]'(by omega))) (eZ cs k f)=0)∧
     (∀ pq∈S,¬∃ x:en w.1,x^pq.1=(pq.2:en w.1)):=by
 set cs':=w.1;set emb:=w.2.1;set αs:=w.2.2.1;set ws:=w.2.2.2
 unfold cF at hw;simp only[and_eq_true,e3,beq_eq] at hw
 obtain⟨⟨⟨⟨⟨⟨⟨hcs',hemb⟩,hev0⟩,hαlen⟩,hαv⟩,hfs0⟩,hwlen⟩,hws⟩:=hw
 have hd':1 ≤ cs'.length:=((el cs').mp hcs').1
 have h2:aeval (eo cs' emb) (d4 cs)=0:=by
   have h0:=((eB hcs' _).mp hev0).2
   rwa[(eD hd' (cs++[1]) hemb).2.2] at h0
 have hαv' : ∀ a ∈ αs,b3 a=true∧a.2.length ≤ cs'.length:=fun a ha=>by
   have h:=hαv a ha;simp only[cE,and_eq_true,ble_eq] at h;exact h
 refine⟨hcs',hemb,h2,hαlen,fun f hf => ?_,fun pq hpq => ?_⟩
 · have h0:=((eB hcs' _).mp (hfs0 f hf)).2
   rwa[(ft hd' hemb h2 k hαlen hαv' ((e5 fs).mp h7 f hf)).2.2] at h0
 · obtain⟨h6,h4,rfl⟩:=List.getElem_of_mem hpq
   have h1:h6 < ws.length:=hwlen.symm▸h4
   have h3:(S[h6],ws[h6])∈List.zip S ws:=by
    rw[List.mem_iff_getElem];exact⟨h6,by simp[h4,h1],by simp⟩
   exact (eJ hcs' (h5 _ hpq) S[h6].2).mp ⟨ws[h6],hws _ h3⟩
private lemma fv{cs:List ℤ}(hv:bU cs=true) (F':Type)[Field F'] :
  let _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp hv).2⟩
  ∀ [Algebra (en cs) F'] [_V (en cs) F'], ∃(cs':List ℤ) (hr:bU cs'=true),
      let _:Fact (Irreducible (d4 cs')):=⟨((el cs').mp hr).2⟩
      ∃(e:F' ≃+* en cs') (emb:b2), b3 emb=true∧ ∃(hd:aeval (eo cs' emb) (d4 cs)=0), ∀ x:en cs,eE hd x=e (_g (en cs) F' x):=by
 intro hb hq hm
 have:CharZero (en cs):=charZero_of_injective_algebraMap (_g ℚ (en cs)).injective
 have:CharZero F':=charZero_of_injective_algebraMap (_g (en cs) F').injective
 let _:IsScalarTower ℚ (en cs) F':=IsScalarTower.of_algebraMap_eq fun q=>by
  change _g ℚ F' q=_g (en cs) F' (_g ℚ (en cs) q)
  rw[eq_ratCast,eq_ratCast,map_ratCast]
 have _:_V ℚ (en cs):=(powerBasis ((el cs).mp hv).2.ne_zero).finite
 have _:_V ℚ F':=Module.Finite.trans (en cs) F'
 obtain⟨γ₀,hγ₀⟩:=Field.exists_primitive_element ℚ F'
 have hγ₀_int:IsIntegral ℚ γ₀:=Algebra.IsIntegral.isIntegral γ₀
 set Q₀:Polynomial ℚ:=minpoly ℚ γ₀
 let ht:_F ℤ ≃+* ℚ:=IsLocalization.ringEquivOfRingEquiv (_F ℤ) ℚ (RingEquiv.refl ℤ) (Submonoid.map_id (nonZeroDivisors ℤ))
 have h8 : ∀ z:ℤ,ht (_g ℤ (_F ℤ) z)=(z:ℚ):=fun z=>by
  simp[ht]
 obtain⟨L,hL,P,hg,hc,hw,h0⟩:=aS (A:=ℤ) (Q₀.map ht.symm.toRingHom) ((minpoly.monic hγ₀_int).map _)
 have h2:(P.map (_g ℤ (_F ℤ))).map ht.toRingHom=
    P.map (_Z ℚ):=by
  rw[Polynomial.map_map];congr 1;ext z;exact h8 z
 have ha:Irreducible (P.map (_Z ℚ)):=by
  rw[← h2]
  have h1:Irreducible (Q₀.map ht.symm.toRingHom):=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv ht.symm).toMulEquiv).mpr (minpoly.irreducible hγ₀_int)
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv ht).toMulEquiv).mpr (h0.mp h1)
 set D:=P.natDegree
 have hf:D=Q₀.natDegree:=by
  simpa [D,natDegree_map_eq_of_injective ht.symm.injective] using hc
 have hx:1 ≤ D:=by rw[hf];exact minpoly.natDegree_pos hγ₀_int
 let cs':List ℤ:=(List.range D).map fun i=>P.coeff i
 have h4:cs'.length=D:=by simp[cs']
 have h5:d3 cs'=P:=by
  ext i
  rw[eb cs' i,h4]
  by_cases hi:i < D
  · simp[hi,cs',bJ]
  · rw[if_neg hi]
    by_cases hA:i=D
    · subst hA;rw[if_pos rfl];exact hg.leadingCoeff.symm
    · rw[if_neg hA];exact (_z (by omega)).symm
 have h7:d4 cs'=P.map (_Z ℚ):=by
  unfold d4;rw[h5]
 have h3:bU cs'=true:=(el cs').mpr ⟨by omega,h7▸ha⟩
 have _:Fact (Irreducible (d4 cs')):=⟨((el cs').mp h3).2⟩
 set γ : F':=(L:F') * γ₀
 have hs:(L:ℚ)≠0:=Int.cast_ne_zero.mpr hL
 have hγ_root:aeval γ (d4 cs')=0:=by
  rw[h7,aeval_def,eval₂_map,eval₂_eq_sum_range]
  have hk : ∑ j∈range (D+1),((_g ℚ F').comp (_Z ℚ)) (P.coeff j) * γ ^ j=
      _g ℚ F' ((L:ℚ)^D)*aeval γ₀ Q₀:=by
    rw[aeval_def,eval₂_eq_sum_range,← hf,mul_sum];refine sum_congr rfl fun j hj => ?_
    have hB:j ≤ D:=by have:=mem_range.mp hj;omega
    have hC:(P.coeff j:ℚ)=(L:ℚ)^(D-j)*Q₀.coeff j:=by
      have hd':(Q₀.map ht.symm.toRingHom).natDegree=D:=(natDegree_map_eq_of_injective ht.symm.injective Q₀).trans hf.symm
      have h:=congr_arg ht (hw j)
      rw[hd',h8,map_mul,map_pow,h8,coeff_map] at h
      simpa using h
    simp only[comp_apply,Int.coe_castRingHom,hC,map_mul,map_pow,map_intCast,γ,mul_pow]
    have hp:(L:F')^(D-j)*(L:F')^j=(L:F')^D:=by
      rw[← pow_add];exact congr_arg _ (by omega)
    calc
      _=((L:F')^(D-j)*(L:F')^j)*(_g ℚ F' (Q₀.coeff j) * γ₀^j):=by ring
      _=_:=by rw[hp]
  exact (by rw[hk,minpoly.aeval ℚ γ₀,mul_zero])
 let φ : en cs' →ₐ[ℚ] F':=AdjoinRoot.liftAlgHom (d4 cs') (Algebra.ofId ℚ F') γ hγ_root
 have hφ_surj:Function.Surjective φ :=by
  intro z
  have hγ_in : γ ∈ φ.fieldRange:=⟨root (d4 cs'),lift_root hγ_root⟩
  have hγ₀_in : γ₀ ∈ φ.fieldRange:=by
    have : γ₀=_g ℚ F' (L:ℚ)⁻¹ * γ :=by
      simp only[γ,eq_ratCast,Rat.cast_inv,Rat.cast_intCast];rw[← mul_assoc,inv_mul_cancel₀ (Int.cast_ne_zero.mpr hL),one_mul]
    rw[this];exact φ.fieldRange.mul_mem (φ.fieldRange.algebraMap_mem _) hγ_in
  have hl : φ.fieldRange = ⊤ := eq_top_iff.mpr (hγ₀▸
    adjoin_le_iff.mpr fun u hu=>(mem_singleton_iff.mp hu)▸hγ₀_in)
  have hz:z ∈ φ.fieldRange:=by rw[hl];trivial
  exact hz
 let e:F' ≃+* en cs':=(RingEquiv.ofBijective φ.toRingHom ⟨RingHom.injective φ.toRingHom,hφ_surj⟩).symm
 have h9 : ∀ q:ℚ,e (_g ℚ F' q)=_g ℚ (en cs') q:=fun q=>by
  apply e.symm.injective;change φ (e (_g ℚ F' q)) = φ (_g ℚ (en cs') q)
  have hD : φ (e (_g ℚ F' q))=_g ℚ F' q:=e.symm_apply_apply _
  rw[hD];exact (φ.commutes q).symm
 obtain⟨emb,hn,_,h6⟩:=
  eC (by omega:1 ≤ cs'.length)
    (e (_g (en cs) F' (root (d4 cs))))
 have hd:aeval (eo cs' emb) (d4 cs)=0:=by
  rw[h6,aeval_def]
  have he:_g ℚ (en cs')=
      e.toRingHom.comp ((_g (en cs) F').comp (_g ℚ (en cs))):=by
    ext q;simp[← h9,eq_ratCast]
  have hh:=Polynomial.hom_eval₂ (d4 cs) (_g ℚ (en cs))
    (e.toRingHom.comp (_g (en cs) F')) (root (d4 cs))
  rw[RingHom.comp_assoc,← he] at hh
  have hy:eval₂ (_g ℚ (en cs)) (root (d4 cs)) (d4 cs)=0:=eval₂_root _
  exact hh.symm.trans (by rw[hy,map_zero])
 refine⟨cs',h3,e,emb,hn,hd,fun x => ?_⟩
 have ho:eE hd=e.toRingHom.comp (_g (en cs) F'):=by
  apply AdjoinRoot.ringHom_ext
  · ext q;dsimp only[comp_apply];refine (AdjoinRoot.lift_of hd).trans ?_;change _g ℚ (en cs') q=_;rw[← h9];exact congr_arg e ((eq_ratCast _ q).trans ((map_ratCast (_g (en cs) F') q).symm.trans (congr_arg _ (eq_ratCast _ q).symm)))
  · simp[eE,h6]
 exact congr_arg (fun ψ : en cs →+* en cs' => ψ x) ho
private lemma fw{cs:List ℤ}(hd:bU cs=true) {S:List (ℕ×ℕ)}(hi : ∀ pq∈S,pq.1.Prime)(k:ℕ) {fs:List cb}(hm:cA fs=true)(F':Type)[Field F'] :
   let _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp hd).2⟩
   ∀ [Algebra (en cs) F'] [_V (en cs) F'] (α : Fin k → F'), (∀ f∈fs,MvPolynomial.eval₂ (_g (en cs) F') α (eZ cs k f)=0)→
    (∀ pq∈S,¬∃ x:F',x^pq.1=(pq.2:F'))→
    ∃ w:cD,cF cs S k fs w=true:=by
 intro h0 h9 h7 α hα hj
 obtain⟨cs',hcs',hh⟩:=fv hd F'
 have _:Fact (Irreducible (d4 cs')):=⟨((el cs').mp hcs').2⟩
 obtain⟨e,emb,h8,h2,h4⟩:=hh
 have hd':1 ≤ cs'.length:=((el cs').mp hcs').1
 have hα_ex : ∀ i:Fin k,∃ a:b2,b3 a=true∧a.2.length=cs'.length∧eo cs' a=e (α i):=fun i=>eC hd' (e (α i))
 choose αf hαf using hα_ex
 let αs:List b2:=(List.finRange k).map αf
 have hαlen : αs.length=k:=by simp[αs]
 have hαv : ∀ a ∈ αs,b3 a=true∧a.2.length ≤ cs'.length:=by
   intro a ha;obtain⟨i,_,rfl⟩:=List.mem_map.mp ha
   exact⟨(hαf i).1,le_of_eq (hαf i).2.1⟩
 have hno' : ∀ pq∈S,¬∃ x:en cs',x^pq.1=(pq.2:en cs'):=by
   intro pq hb ⟨x,hx⟩
   refine hj pq hb ⟨e.symm x,?_⟩
   apply e.injective;simp only[map_pow,map_natCast,RingEquiv.apply_symm_apply];exact hx
 have h5 : ∀(L:List (ℕ×ℕ)),(∀ pq∈L,pq.1.Prime ∧ ¬∃ x:en cs',x^pq.1=(pq.2:en cs'))→
    ∃ ws:List (ℕ × List ℤ),ws.length=L.length∧ ∀ sw∈List.zip L ws,b1 cs' sw.1.1 sw.1.2 sw.2=true:=by
   intro L;induction L with
   | nil=>exact fun _=>⟨[],rfl,fun _ h=>nomatch h⟩
   | cons pq L ih=>
     intro hL
     have h1:=hL pq (mem_cons_self ..)
     obtain⟨w0,ho⟩:=(eJ hcs' h1.1 pq.2).mpr h1.2
     obtain⟨ws,h3,hn⟩:=ih (fun x hx=>hL x (mem_cons_of_mem _ hx))
     exact⟨w0::ws,by simp[h3],fun sw hsw=>(List.mem_cons.mp hsw).elim (fun he=>he▸ho) (hn sw)⟩
 obtain⟨ws,h3,hn⟩:=h5 S (fun pq hb=>⟨hi pq hb,hno' pq hb⟩)
 refine⟨(cs',emb,αs,ws),?_⟩
 unfold cF;simp only[and_eq_true,e3,beq_eq];refine⟨⟨⟨⟨⟨⟨⟨hcs',h8⟩,?_⟩,hαlen⟩,?_⟩,?_⟩,h3⟩,hn⟩
 · have hk:=eD hd' (cs++[1]) h8
   exact (eB hcs' _).mpr ⟨hk.1,hk.2.2.trans h2⟩
 · intro a ha;have h:=hαv a ha
   simp only[cE,and_eq_true,ble_eq];exact h
 · intro f hf
   have hg:=ft hd' h8 h2 k hαlen hαv ((e5 fs).mp hm f hf)
   refine (eB hcs' _).mpr ⟨hg.1,hg.2.2.trans ?_⟩
   have hl:(fun i:Fin k=>eo cs' (αs[i.val]'(by omega)))=fun i=>e (α i):=by
    ext i;simp[αs,(hαf i).2.2]
   have hc:eE h2=e.toRingHom.comp (_g (en cs) F'):=_h h4
   have h6:MvPolynomial.eval₂ (e.toRingHom.comp (_g (en cs) F'))
     (fun i=>e (α i)) (eZ cs k f)=
     e (MvPolynomial.eval₂ (_g (en cs) F') α (eZ cs k f)):=by
    rw[eval₂_eq',eval₂_eq',map_sum];refine sum_congr rfl fun d _ => ?_
    rw[map_mul,comp_apply];congr 1;simp only[map_prod,map_pow]
   rw[hl,hc,h6,hα f hf,map_zero]
private lemma fx{cs:List ℤ}(h3:bU cs=true) {S:List (ℕ×ℕ)}(h6 : ∀ pq∈S,pq.1.Prime)(k:ℕ) {fs:List cb}(h5:cA fs=true) :
   (∃ w:cD,cF cs S k fs w=true)∨ (∃ cert:cx,cC cs S k fs cert=true):=by
 have _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp h3).2⟩
 by_cases h1:br (en cs) S k (fs.map (eZ cs k))
 · exact Or.inr ((fq h3 S k h5).mpr h1)
 · left
   have _:_V ℚ (en cs):=(powerBasis ((el cs).mp h3).2.ne_zero).finite
   obtain⟨𝔭,h4,h0,h2⟩:=bu h1
   obtain⟨F',fF',alg,hfin,⟨α,hα⟩,hno'⟩:=bG (en cs) S h6 k 𝔭 h4 h2
   let _:Field F':=fF'
   let _:Algebra (en cs) F':=alg
   have _:_V (en cs) F':=hfin
   exact fw h3 h6 k h5 F' α
    (fun f hf=>hα _ (h0 _ (List.mem_map_of_mem hf))) hno'
private lemma fy{cs:List ℤ}(h3:bU cs=true) (S:List (ℕ×ℕ))(k:ℕ){fs:List cb}(h4:cA fs=true) {cert:cx}(h0:cC cs S k fs cert=true)
  (E:Type)[Field E] :
  let _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp h3).2⟩
  ∀(ι : en cs →+* E), (∀ pq∈S,¬∃ x:E,x^pq.1=(pq.2:E))→ ¬∃ y:Fin k → E,∀ f∈fs,MvPolynomial.eval₂ ι y (eZ cs k f)=0:=by
 intro h1 ι hno ⟨y,hy⟩
 have h2:=(fq h3 S k h4).mp ⟨cert,h0⟩
 let _:Algebra (en cs) E := ι.toAlgebra
 refine bt h2 hno y ?_
 intro g hg;obtain⟨f,hf,rfl⟩:=List.mem_map.mp hg
 rw[MvPolynomial.aeval_def];exact hy f hf
private def fz(cs:List ℤ)(p:ℕ)(β : b2):List cb:=[cm cs 1 (ci cs 1 0) p++cj (cg cs 1 β)]
private lemma fA{cs:List ℤ}(hh:bU cs=true) {S:List (ℕ×ℕ)}(hj : ∀ pq∈S,pq.1.Prime) :
  let _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp hh).2⟩
  (∀ pq∈S,¬∃ x:en cs,x^pq.1=(pq.2:en cs))→
  ∀{p:ℕ},p.Prime → p∉S.map Prod.fst→
  ∀{β : b2},b3 β = true→ cA (fz cs p β)=true∧ ∃ w:cD, cF cs S 1 (fz cs p β) w=true∧ ∃(h4:aeval (eo w.1 w.2.1) (d4 cs)=0) (r:en w.1),
      r^p=eE h4 (eo cs β):=by
 have hd:1 ≤ cs.length:=((el cs).mp hh).1
 have _:Fact (Irreducible (d4 cs)):=⟨((el cs).mp hh).2⟩
 have:CharZero (en cs):=charZero_of_injective_algebraMap (_g ℚ (en cs)).injective
 intro _ hno p hp hp_not β hβ
 have hk:=fh hd 1 (0:Fin 1)
 have hq:=fj hd 1 hk.1 p
 have h3:cA (fz cs p β)=true:=by
  unfold fz
  exact (e5 _).mpr fun f hf=>by
    rw[List.mem_singleton.mp hf];exact e6 hq.1 (by rw[fc];exact ff cs 1 hβ)
 have h1:eZ cs 1 (cm cs 1 (ci cs 1 0) p++cj (cg cs 1 β))=
    MvPolynomial.X (0:Fin 1)^p-MvPolynomial.C (eo cs β):=by
  change eZ cs 1 (cm cs 1 (ci cs 1 (0:Fin 1).val) p++_)=_
  rw[e9,hq.2,hk.2,fd,fg];ring
 have hg : ∃ w:cD,cF cs S 1 (fz cs p β) w=true:=by
  by_cases hl : ∃ r:en cs,r^p=eo cs β
  · obtain⟨r,hr⟩:=hl
    exact fw hh hj 1 h3 (en cs) (fun _=>r)
     (fun f hf=>by
      rw[List.mem_singleton.mp hf,h1,sub_eq_add_neg,MvPolynomial.eval₂_add,MvPolynomial.eval₂_neg,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_X,MvPolynomial.eval₂_C,← sub_eq_add_neg,show _g (en cs) (en cs) (eo cs β)=eo cs β from rfl,hr,sub_self])
     hno
  · set Q:Polynomial (en cs):=X^p-C (eo cs β)
    have h6:Irreducible Q:=(bl hp (eo cs β)).mpr hl
    have h8:Q.Monic:=Polynomial.monic_X_pow_sub_C _ hp.ne_zero
    have _:Fact (Irreducible Q):=⟨h6⟩
    set F':=AdjoinRoot Q
    let pb:PowerBasis (en cs) F':=powerBasis h8.ne_zero
    have _:_V (en cs) F':=pb.finite
    have hn:Module.finrank (en cs) F'=p:=by
     rw[pb.finrank,powerBasis_dim h8.ne_zero];exact Polynomial.natDegree_X_pow_sub_C
    have ho:(root Q)^p=_g (en cs) F' (eo cs β):=by
     have h0:aeval (root Q) Q=0:=eval₂_root Q
     simp only[Q,map_sub,map_pow,aeval_X,aeval_C] at h0;exact sub_eq_zero.mp h0
    refine fw hh hj 1 h3 F' (fun _=>root Q)
     (fun f hf=>by
      rw[List.mem_singleton.mp hf,h1,sub_eq_add_neg,MvPolynomial.eval₂_add,MvPolynomial.eval₂_neg,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_X,MvPolynomial.eval₂_C,← sub_eq_add_neg,ho,sub_self])
     (fun pq hpq ⟨y,hy⟩ => ?_)
    have hp':pq.1.Prime:=hj pq hpq
    have hm:pq.1≠p:=fun he=>hp_not (he▸List.mem_map_of_mem hpq)
    set R:Polynomial (en cs):=X^pq.1-C (pq.2:en cs)
    have h7:Irreducible R:=(bl hp' (pq.2:en cs)).mpr (hno pq hpq)
    have h5:R.Monic:=Polynomial.monic_X_pow_sub_C _ hp'.ne_zero
    have hi:aeval y R=0:=by
     simp only[R,map_sub,map_pow,aeval_X,aeval_C,hy];rw[map_natCast,sub_self]
    have h2:IsIntegral (en cs) y:=⟨R,h5,hi⟩
    have hc:minpoly (en cs) y=R:=(minpoly.eq_of_irreducible_of_monic h7 hi h5).symm
    have hb:pq.1∣p:=by
     have h9:=Module.finrank_mul_finrank (en cs)
      (adjoin (en cs) ({y}:Set F')) F'
     rw[adjoin.finrank h2,hc,Polynomial.natDegree_X_pow_sub_C,hn] at h9;exact⟨_,h9.symm⟩
    exact hm ((hp.dvd_iff_eq hp'.ne_one).mp hb).symm
 obtain⟨w,hw⟩:=hg
 refine⟨h3,w,hw,?_⟩
 obtain⟨hcs',_,h4,hαlen,ha,_⟩:=fu hj 1 h3 hw
 have h0:=ha _ (List.mem_singleton_self _)
 rw[h1,show MvPolynomial.X (0:Fin 1)^p-MvPolynomial.C (eo cs β)=MvPolynomial.X 0^p + -MvPolynomial.C (eo cs β) from sub_eq_add_neg _ _,MvPolynomial.eval₂_add,MvPolynomial.eval₂_neg,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_X,MvPolynomial.eval₂_C,← sub_eq_add_neg] at h0
 exact⟨h4,eo w.1 (w.2.2.1[0]'(by omega)),sub_eq_zero.mp h0⟩
private def fB(cs:List ℤ):b2:=(1,bP cs [0,1])
private lemma fC{n:ℕ}(t:Language.ring.Term (Empty ⊕ Fin n)) : termCode t≠[]:=by
 cases t with
 | var v=>cases v with | inl e=>exact e.elim | inr i=>simp[termCode]
 | func f _=>cases f <;> simp[termCode]
private lemma fD{n:ℕ} :
  ∀(t₁ t₂:Language.ring.Term (Empty ⊕ Fin n)) (r₁ r₂:List ℕ),termCode t₁++r₁=termCode t₂++r₂ → t₁=t₂∧r₁=r₂
 | .var  (.inl e),_,_,_,_=>e.elim
 | _,.var  (.inl e),_,_,_=>e.elim
 | .var  (.inr i),t₂,r₁,r₂,h=>by
   cases t₂ with
   | var v=>cases v with
    | inl e=>exact e.elim
    | inr j=>
      simp only[termCode,List.cons_append,List.nil_append,List.cons.injEq,true_and] at h;exact⟨by rw[Fin.ext h.1],h.2⟩
   | func f _=>cases f <;> simp[termCode] at h
 | .func .zero a₁,t₂,r₁,r₂,h=>by
   cases t₂ with
   | var v=>cases v with | inl e=>exact e.elim | inr _=>simp[termCode] at h
   | func f a₂=>
     cases f <;> simp only[termCode,List.cons_append,List.nil_append,List.cons.injEq,true_and] at h
      <;> first | (exfalso;omega) | exact⟨by congr 1;funext i;exact Fin.elim0 i,h⟩
 | .func .one a₁,t₂,r₁,r₂,h=>by
   cases t₂ with
   | var v=>cases v with | inl e=>exact e.elim | inr _=>simp[termCode] at h
   | func f a₂=>
     cases f <;> simp only[termCode,List.cons_append,List.nil_append,List.cons.injEq,true_and] at h
      <;> first | (exfalso;omega) | exact⟨by congr 1;funext i;exact Fin.elim0 i,h⟩
 | .func .neg a₁,t₂,r₁,r₂,h=>by
   cases t₂ with
   | var v=>cases v with | inl e=>exact e.elim | inr _=>simp[termCode] at h
   | func f a₂=>
     cases f <;> simp only[termCode,List.cons_append,List.nil_append,List.cons.injEq,true_and] at h
      <;> first | (exfalso;omega) | skip
     obtain⟨h0,hr⟩:=fD (a₁ 0) (a₂ 0) r₁ r₂ h
     refine⟨by congr 1;funext ⟨j,hj⟩;rcases j with _ | j;exact h0;omega,hr⟩
 | .func .add a₁,t₂,r₁,r₂,h=>by
   cases t₂ with
   | var v=>cases v with | inl e=>exact e.elim | inr _=>simp[termCode] at h
   | func f a₂=>
     cases f <;> simp only[termCode,List.cons_append,List.nil_append,List.append_assoc,List.cons.injEq,true_and] at h
      <;> first | (exfalso;omega) | skip
     obtain⟨h0,h'⟩:=fD (a₁ 0) (a₂ 0) _ _ h
     obtain⟨h1,hr⟩:=fD (a₁ 1) (a₂ 1) r₁ r₂ h'
     refine⟨by congr 1;funext ⟨j,hj⟩;rcases j with _ | _ | j;exact h0;exact h1;omega,hr⟩
 | .func .mul a₁,t₂,r₁,r₂,h=>by
   cases t₂ with
   | var v=>cases v with | inl e=>exact e.elim | inr _=>simp[termCode] at h
   | func f a₂=>
     cases f <;> simp only[termCode,List.cons_append,List.nil_append,List.append_assoc,List.cons.injEq,true_and] at h
      <;> first | (exfalso;omega) | skip
     obtain⟨h0,h'⟩:=fD (a₁ 0) (a₂ 0) _ _ h
     obtain⟨h1,hr⟩:=fD (a₁ 1) (a₂ 1) r₁ r₂ h'
     refine⟨by congr 1;funext ⟨j,hj⟩;rcases j with _ | _ | j;exact h0;exact h1;omega,hr⟩
private lemma fE :
  ∀{n:ℕ} (φ₁ φ₂:Language.ring.BoundedFormula Empty n) (r₁ r₂:List ℕ),formulaCode φ₁++r₁=formulaCode φ₂++r₂ → φ₁ = φ₂∧r₁=r₂
 | _,.rel s _,_,_,_,_=>nomatch s
 | _,_,.rel s _,_,_,_=>nomatch s
 | _,.falsum,φ₂,r₁,r₂,h=>by
   cases φ₂ with
   | rel s _=>exact nomatch s
   | falsum=>simpa [formulaCode] using h
   | _=>simp[formulaCode] at h
 | _,.equal l₁ s₁,φ₂,r₁,r₂,h=>by
   cases φ₂ with
   | rel s _=>exact nomatch s
   | equal l₂ s₂=>
    simp only[formulaCode,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at h
    obtain⟨hl,h'⟩:=fD l₁ l₂ _ _ h
    obtain⟨hs,hr⟩:=fD s₁ s₂ r₁ r₂ h'
    exact⟨by rw[hl,hs],hr⟩
   | _=>simp[formulaCode] at h
 | _,.imp a₁ b₁,φ₂,r₁,r₂,h=>by
   cases φ₂ with
   | rel s _=>exact nomatch s
   | imp a₂ b₂=>
    simp only[formulaCode,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at h
    obtain⟨ha,h'⟩:=fE a₁ a₂ _ _ h
    obtain⟨hb,hr⟩:=fE b₁ b₂ r₁ r₂ h'
    exact⟨by rw[ha,hb],hr⟩
   | _=>simp[formulaCode] at h
 | _,.all a₁,φ₂,r₁,r₂,h=>by
   cases φ₂ with
   | rel s _=>exact nomatch s
   | all a₂=>
    simp only[formulaCode,List.cons_append,List.cons.injEq,true_and] at h
    obtain⟨ha,hr⟩:=fE a₁ a₂ r₁ r₂ h
    exact⟨by rw[ha],hr⟩
   | _=>simp[formulaCode] at h
private lemma fF{n:ℕ} :
  Function.Injective (formulaCode (n:=n)):=fun φ₁ φ₂ h=>
 (fE φ₁ φ₂ [] [] (by simp[h])).1
private def fG(k:ℕ)(code:List ℕ)(pos:ℕ)
  (tab:List (Option (cb×ℕ))):Option (cb×ℕ):=
 let c:=bK code pos
 if Nat.beq c 0 then
  let v:=bK code (pos+1)
  if Nat.ble (pos+2) code.length&&Nat.ble (v+1) k then
   some (ci [0] k v,2)
  else none
 else if Nat.beq c 1 then some ([],1)
 else if Nat.beq c 2 then some (cg [0] k (b5 [0]),1)
 else if Nat.beq c 3 then
  (tab[0]?.getD none).map fun r=>(cj r.1,r.2+1)
 else if Nat.beq c 4 then
  (tab[0]?.getD none).bind fun r1=>(tab[r1.2]?.getD none).map fun r2=>(r1.1++r2.1,r1.2+r2.2+1)
 else if Nat.beq c 5 then
  (tab[0]?.getD none).bind fun r1=>(tab[r1.2]?.getD none).map fun r2=>(ck [0] k r1.1 r2.1,r1.2+r2.2+1)
 else none
private def fH(k:ℕ)(code:List ℕ):List (Option (cb×ℕ)):=
 (List.range code.length).foldl
  (fun tab step=>fG k code (code.length-1-step) tab::tab) []
private abbrev fI:Type:=List (List (Bool × cb))
private def fJ(d:fI):fI:=
 d.foldr
  (fun cl acc=>cl.foldr (fun lit out=>(acc.map fun c2=>(!lit.1,lit.2)::c2)++out) [])
  [ [] ]
private def fK(code:List ℕ)(tt:List (Option (cb×ℕ)))(pos:ℕ)
  (qtab:List (Option (fI×ℕ))):Option (fI×ℕ):=
 let c:=bK code pos
 if Nat.beq c 6 then some ([],1)
 else if Nat.beq c 7 then
  (tt[pos+1]?.getD none).bind fun r1=>
   (tt[pos+1+r1.2]?.getD none).map fun r2=>([ [(true,r1.1++cj r2.1)] ],r1.2+r2.2+1)
 else if Nat.beq c 8 then
  (qtab[0]?.getD none).bind fun r1=>(qtab[r1.2]?.getD none).map fun r2=>(fJ r1.1++r2.1,r1.2+r2.2+1)
 else none
private def fL(k:ℕ)(code:List ℕ):List (Option (fI×ℕ)):=
 let tt:=fH k code
 (List.range code.length).foldl
  (fun qtab step=>fK code tt (code.length-1-step) qtab::qtab) []
private def fM(k:ℕ)(code:List ℕ):Option fI:=
 ((fL k code)[0]?.getD none).bind fun r=>
  if Nat.beq r.2 code.length then some r.1 else none
private def fN(st:ℕ × List ℕ):ℕ × List ℕ:=
 let k:=st.1;let r:=st.2
 if Nat.ble 5 r.length&&cn (r.take 3) [8,9,8]&&
   cn (r.drop (r.length-2)) [6,6] then
  (k+1,(r.drop 3).take (r.length-5))
 else st
private def fO(code:List ℕ):Option (ℕ × fI):=
 let st:=(List.range code.length).foldl (fun acc _=>fN acc) (0,code)
 (fM st.1 st.2).map fun d=>(st.1,d)
private lemma fP:d3 [0]=X:=by
 simp[d3,dZ]
private lemma fR:d4 [0]=X:=by
 simp[d4,fP]
private lemma fS:bU [0]=true:=(el [0]).mpr ⟨by simp,by rw[fR];exact Polynomial.irreducible_X⟩
private noncomputable def fT{E:Type}[Field E]{k:ℕ}
  (t:Language.ring.Term (Empty ⊕ Fin k))(xs:Fin k → E):E:=
 let _:Language.ring.Structure E:=(FirstOrder.Ring.compatibleRingOfRing E).toStructure
 t.realize (Sum.elim Empty.elim xs)
private noncomputable def fU{E:Type}[Field E]{k:ℕ}
  (φ : Language.ring.BoundedFormula Empty k)(xs:Fin k → E):Prop:=
 let _:Language.ring.Structure E:=(FirstOrder.Ring.compatibleRingOfRing E).toStructure
 φ.Realize Empty.elim xs
private def fV(k:ℕ)(code:List ℕ)(pos:ℕ)(res:Option (cb×ℕ)):Prop:=
 (∀ p len,res=some (p,len)→1 ≤ len∧pos+len ≤ code.length∧cc p=true∧
  ∃ t:Language.ring.Term (Empty ⊕ Fin k),termCode t=(code.drop pos).take len∧
   ∀(E:Type) [Field E] (ι : en [0] →+* E) (xs:Fin k → E),fT t xs=MvPolynomial.eval₂ ι xs (eZ [0] k p))∧
 (∀(t:Language.ring.Term (Empty ⊕ Fin k)) (rest:List ℕ),code.drop pos=termCode t++rest → ∃ p,res=some (p,(termCode t).length))
private lemma fW(k:ℕ)(code:List ℕ) : (fH k code).length=code.length∧ ∀ pos (h:pos<(fH k code).length),fV k code pos (fH k code)[pos]:=by
 have hL:1≤([0]:List ℤ).length:=by simp
 have hd : ∀ m ≤ code.length,
   let hY:=(List.range m).foldl
    (fun tb step=>fG k code (code.length-1-step) tb::tb) []
   hY.length=m∧ ∀ j (hj:j < hY.length),fV k code (code.length-m+j) hY[j]:=by
  intro m;induction m with
  | zero=>intro _;exact⟨rfl,fun _ h=>nomatch h⟩
  | succ m ih=>
    intro hm
    obtain⟨hb,h8⟩:=ih (by omega)
    set hY:=(List.range m).foldl
     (fun tb step=>fG k code (code.length-1-step) tb::tb) []
    set pos:=code.length-(m+1)
    have h5:code.length-1-m=pos:=by omega
    have h6:pos < code.length:=by omega
    have h4 : ∀ j,pos+1+j < code.length→
       ∃ o,hY[j]? = some o∧fV k code (pos+1+j) o:=fun j hj=>by
     have hK:j < hY.length:=by rw[hb];omega
     refine⟨hY[j],List.getElem?_eq_getElem hK,?_⟩
     have hS:code.length-m+j=pos+1+j:=by omega
     exact hS▸h8 j hK
    have h0 : ∀ j,code.length ≤ pos+1+j → hY[j]? = none:=fun j hj=>List.getElem?_eq_none (by omega)
    have hw:fV k code pos (fG k code pos hY):=by
     have hq : ∀(i:ℕ) (hi:i < code.length),bK code i=code[i]:=fun i hi=>by
       simp[bK,hi]
     have ha:code.drop pos=code[pos]::code.drop (pos+1):=List.drop_eq_getElem_cons h6
     constructor
     · intro p len hn
       dsimp only[fG] at hn;rw[hq pos h6] at hn
       by_cases hJ:Nat.beq code[pos] 0=true
       · rw[if_pos hJ] at hn
         have hc0':code[pos]=0:=Nat.eq_of_beq_eq_true hJ
         split_ifs at hn with hok
         simp only[Option.some.injEq,Prod.mk.injEq] at hn
         obtain⟨rfl,rfl⟩:=hn
         simp only[and_eq_true,ble_eq] at hok
         have hX:pos+1 < code.length:=by omega
         rw[hq (pos+1) hX] at hok ⊢
         let hM:Fin k:=⟨code[pos+1],by omega⟩
         have hv:=fh hL k hM
         refine⟨by omega,hok.1,hv.1,.var  (.inr hM),?_,fun E _ ι xs => ?_⟩
         · rw[ha,List.drop_eq_getElem_cons hX,hc0'];rfl
         · rw[hv.2,MvPolynomial.eval₂_X];rfl
       · rw[if_neg hJ] at hn
         by_cases hG:Nat.beq code[pos] 1=true
         · rw[if_pos hG] at hn
           simp only[Option.some.injEq,Prod.mk.injEq] at hn;obtain⟨rfl,rfl⟩:=hn
           refine⟨by omega,by omega,rfl,.func .zero Fin.elim0,?_,fun E _ ι xs => ?_⟩
           · rw[ha,Nat.eq_of_beq_eq_true hG];rfl
           · rw[e7,MvPolynomial.eval₂_zero];rfl
         · rw[if_neg hG] at hn
           by_cases hA:Nat.beq code[pos] 2=true
           · rw[if_pos hA] at hn
             simp only[Option.some.injEq,Prod.mk.injEq] at hn;obtain⟨rfl,rfl⟩:=hn
             refine⟨by omega,by omega,by simp[cg,cc,b5,b3],.func .one Fin.elim0,?_,fun E _ ι xs => ?_⟩
             · rw[ha,Nat.eq_of_beq_eq_true hA];rfl
             · rw[fg,es hL,MvPolynomial.eval₂_C,map_one];rfl
           · rw[if_neg hA] at hn
             by_cases hD:Nat.beq code[pos] 3=true
             · rw[if_pos hD,Option.map_eq_some_iff] at hn
               obtain⟨⟨p1,l1⟩,h1,rfl,rfl⟩:=hn
               have hX:pos+1 < code.length:=by
                 by_contra hZ;rw[h0 0 (by omega)] at h1;simp at h1
               obtain⟨o,ho,hF⟩:=h4 0 (by omega)
               rw[ho,getD_some] at h1
               obtain⟨hV,hu,hH,t1,hr,hg⟩:=hF.1 p1 l1 h1
               have hB:cc (cj p1)=true:=by
                 unfold cj cc;rw[List.foldl_map];exact hH
               refine⟨by omega,by omega,hB,.func .neg fun _=>t1,?_,fun E _ ι xs => ?_⟩
               · rw[ha,Nat.eq_of_beq_eq_true hD,List.take_succ_cons,← hr];rfl
               · rw[fd,MvPolynomial.eval₂_neg,← hg E ι xs];rfl
             · rw[if_neg hD] at hn
               by_cases hP:Nat.beq code[pos] 4=true
               · rw[if_pos hP,bind_eq_some_iff] at hn
                 obtain⟨⟨p1,l1⟩,h1,h2⟩:=hn
                 rw[Option.map_eq_some_iff] at h2
                 obtain⟨⟨p2,l2⟩,h2,rfl,rfl⟩:=h2
                 have hX:pos+1 < code.length:=by
                   by_contra hZ;rw[h0 0 (by omega)] at h1;simp at h1
                 obtain⟨o1,hN,hf⟩:=h4 0 (by omega)
                 rw[hN,getD_some] at h1
                 obtain⟨hV,hu,hH,t1,hr,hg⟩:=hf.1 p1 l1 h1
                 have hT:pos+1+l1 < code.length:=by
                   by_contra hZ;rw[h0 l1 (by omega)] at h2;simp at h2
                 obtain⟨o2,hU,he⟩:=h4 l1 hT
                 rw[hU,getD_some] at h2
                 obtain⟨hO,hs,hz,t2,ht,hh⟩:=he.1 p2 l2 h2
                 have hW:cc (p1++p2)=true:=(e3 _ _).mpr fun x hx=>
                   (List.mem_append.mp hx).elim ((e3 _ _).mp hH x)
                     ((e3 _ _).mp hz x)
                 refine⟨by omega,by omega,hW,.func .add ![t1,t2],?_,fun E _ ι xs => ?_⟩
                 · rw[ha,Nat.eq_of_beq_eq_true hP,show l1+l2+1=(l1+l2)+1 from rfl,List.take_succ_cons,
                     List.take_add,List.drop_drop,show pos+1+l1=pos+1+l1 from rfl,← hr,← ht];rfl
                 · rw[e9,MvPolynomial.eval₂_add,← hg E ι xs,← hh E ι xs];rfl
               · rw[if_neg hP] at hn
                 by_cases hQ:Nat.beq code[pos] 5=true
                 · rw[if_pos hQ,bind_eq_some_iff] at hn
                   obtain⟨⟨p1,l1⟩,h1,h2⟩:=hn
                   rw[Option.map_eq_some_iff] at h2
                   obtain⟨⟨p2,l2⟩,h2,rfl,rfl⟩:=h2
                   have hX:pos+1 < code.length:=by
                     by_contra hZ;rw[h0 0 (by omega)] at h1;simp at h1
                   obtain⟨o1,hN,hf⟩:=h4 0 (by omega)
                   rw[hN,getD_some] at h1
                   obtain⟨hV,hu,hH,t1,hr,hg⟩:=hf.1 p1 l1 h1
                   have hT:pos+1+l1 < code.length:=by
                     by_contra hZ;rw[h0 l1 (by omega)] at h2;simp at h2
                   obtain⟨o2,hU,he⟩:=h4 l1 hT
                   rw[hU,getD_some] at h2
                   obtain⟨hO,hs,hz,t2,ht,hh⟩:=he.1 p2 l2 h2
                   obtain⟨hC,hR⟩:=fi hL k hH hz
                   refine⟨by omega,by omega,hC,.func .mul ![t1,t2],?_,fun E _ ι xs => ?_⟩
                   · rw[ha,Nat.eq_of_beq_eq_true hQ,show l1+l2+1=(l1+l2)+1 from rfl,List.take_succ_cons,
                      List.take_add,List.drop_drop,show pos+1+l1=pos+1+l1 from rfl,← hr,← ht];rfl
                   · rw[hR,MvPolynomial.eval₂_mul,← hg E ι xs,← hh E ι xs];rfl
                 · rw[if_neg hQ] at hn;simp at hn
     · intro t hk h9
       have h3:(code.drop pos).length=(termCode t).length+hk.length:=by
         rw[h9,length_append]
       rw[List.length_drop] at h3
       cases t with
       | var v=>cases v with
         | inl e=>exact e.elim
         | inr hM=>
             simp only[termCode,List.cons_append,List.nil_append,List.length_cons,List.length_nil] at h9 h3;rw[ha,List.cons.injEq] at h9
             have hX:pos+1 < code.length:=by omega
             have hG:code[pos+1]=hM.val:=by
               have:=h9.2;rw[List.drop_eq_getElem_cons hX] at this
               exact (List.cons.inj this).1
             refine⟨ci [0] k hM.val,?_⟩
             simp[fG,termCode,hq pos h6,h9.1,hq (pos+1) hX,hG,ble_eq,show pos+2 ≤ code.length by omega,show hM.val+1 ≤ k from hM.isLt]
       | func f args=>
           cases f with
           | zero=>
               rw[ha] at h9
               have hc:=(List.cons.inj h9).1
               exact⟨[],by simp[fG,hq pos h6,hc,termCode]⟩
           | one=>
               rw[ha] at h9
               have hc:=(List.cons.inj h9).1
               exact⟨cg [0] k (b5 [0]),by simp[fG,hq pos h6,hc,termCode]⟩
           | neg=>
               simp only[termCode,List.cons_append,List.length_cons] at h9 h3;rw[ha,List.cons.injEq] at h9
               have h7:1≤(termCode (args 0)).length:=List.length_pos_of_ne_nil (fC _)
               obtain⟨o,ho,hF⟩:=h4 0 (by omega)
               obtain⟨p1,hX⟩:=hF.2 (args 0) hk (by simpa using h9.2)
               exact⟨cj p1,by
                 simp[fG,hq pos h6,h9.1,ho,hX,termCode]⟩
           | add=>
               simp only[termCode,List.cons_append,List.append_assoc] at h9 h3;rw[ha,List.cons.injEq] at h9
               have hI:1≤(termCode (args 0)).length:=List.length_pos_of_ne_nil (fC _)
               have hE:1≤(termCode (args 1)).length:=List.length_pos_of_ne_nil (fC _)
               simp only[List.length_cons,length_append] at h3
               obtain⟨o1,hN,hf⟩:=h4 0 (by omega)
               obtain⟨p1,hX⟩:=hf.2 (args 0) _ (by simpa using h9.2)
               obtain⟨o2,hU,he⟩:=h4 (termCode (args 0)).length (by omega)
               have hy:code.drop (pos+1+(termCode (args 0)).length)=
                   termCode (args 1)++hk:=by
                 rw[← List.drop_drop,h9.2,List.drop_left]
               obtain⟨p2,hT⟩:=he.2 (args 1) hk hy
               exact⟨p1++p2,by
                 simp[fG,hq pos h6,h9.1,hN,hX,hU,hT,termCode,Nat.add_assoc]⟩
           | mul=>
               simp only[termCode,List.cons_append,List.append_assoc] at h9 h3;rw[ha,List.cons.injEq] at h9
               have hI:1≤(termCode (args 0)).length:=List.length_pos_of_ne_nil (fC _)
               have hE:1≤(termCode (args 1)).length:=List.length_pos_of_ne_nil (fC _)
               simp only[List.length_cons,length_append] at h3
               obtain⟨o1,hN,hf⟩:=h4 0 (by omega)
               obtain⟨p1,hX⟩:=hf.2 (args 0) _ (by simpa using h9.2)
               obtain⟨o2,hU,he⟩:=h4 (termCode (args 0)).length (by omega)
               have hy:code.drop (pos+1+(termCode (args 0)).length)=
                   termCode (args 1)++hk:=by
                 rw[← List.drop_drop,h9.2,List.drop_left]
               obtain⟨p2,hT⟩:=he.2 (args 1) hk hy
               exact⟨ck [0] k p1 p2,by
                 simp[fG,hq pos h6,h9.1,hN,hX,hU,hT,termCode,Nat.add_assoc]⟩
    simp only[range_succ,foldl_append,foldl_cons,foldl_nil,h5];refine⟨by simp[hY,hb],fun j hj => ?_⟩
    cases j with
    | zero=>simpa [pos] using hw
    | succ j=>
       have hK:j < hY.length:=by simp[hY,hb] at hj;omega
       have hS:code.length-(m+1)+(j+1)=code.length-m+j:=by omega
       rw[hS];exact h8 j hK
 obtain⟨hl,hp⟩:=hd code.length le_rfl
 exact⟨hl,fun pos h=>by have:=hp pos h;rwa[Nat.sub_self,Nat.zero_add] at this⟩
private def fX(d:fI):Bool:=d.foldl (fun b cl=>b&&cl.foldl (fun ok lit=>ok&&cc lit.2) true) true
private def fY{E:Type}[Field E]{k:ℕ}(ι : en [0] →+* E)(xs:Fin k → E)
  (lit:Bool × cb):Prop:=
 if lit.1 then MvPolynomial.eval₂ ι xs (eZ [0] k lit.2)=0
 else MvPolynomial.eval₂ ι xs (eZ [0] k lit.2)≠0
private def fZ{E:Type}[Field E]{k:ℕ}(ι : en [0] →+* E)(xs:Fin k → E)
  (cl:List (Bool × cb)):Prop:=
 ∀ lit∈cl,fY ι xs lit
private def f0{E:Type}[Field E]{k:ℕ}(ι : en [0] →+* E)(xs:Fin k → E)
  (d:fI):Prop:=
 ∃ cl∈d,fZ ι xs cl
private lemma f1{k:ℕ}(d:fI) : (fX d=true → fX (fJ d)=true)∧ ∀(E:Type) [Field E] (ι : en [0] →+* E) (xs:Fin k → E),
     f0 ι xs (fJ d) ↔ ¬f0 ι xs d:=by
 have h0 : ∀ e:fI,fX e=true ↔ ∀ cl∈e,∀ lit∈cl,cc lit.2=true:=fun e=>by simp only[fX,e3]
 induction d with
 | nil=>
   refine And.intro (fun _=>(h0 _).mpr fun cl hcl lit hlit=>by
     rw[List.mem_singleton.mp hcl] at hlit;exact nomatch hlit) (fun E _ ι xs => ?_)
   simp only[fJ,List.foldr_nil,f0,List.mem_singleton,exists_eq_left,fZ,List.not_mem_nil,IsEmpty.forall_iff,implies_true,true_iff]
   rintro⟨_,h,_⟩;exact nomatch h
 | cons cl d ih=>
   have h1 : ∀(l acc:List (Bool × cb)) (L:fI),L=l.foldr (fun lit out=>
        ((fJ d).map fun c2=>(!lit.1,lit.2)::c2)++out) []→
       ((∀ lit∈l,cc lit.2=true) → fX (fJ d)=true→ ∀ c∈L,∀ x∈c,cc x.2=true)∧
       (∀(E:Type) [Field E] (ι : en [0] →+* E) (xs:Fin k → E),f0 ι xs L↔(∃ lit∈l,¬fY ι xs lit)∧f0 ι xs (fJ d)):=by
     intro l _
     induction l with
     | nil=>intro L hL;subst hL;simp[f0]
     | cons lit l ihl=>
        intro L hL;subst hL
        obtain⟨hf,h7⟩:=ihl _ rfl
        refine⟨fun hl hd c hc x hx => ?_,fun E _ ι xs => ?_⟩
        · rcases List.mem_append.mp hc with hm | hr
          · obtain⟨c2,h5,rfl⟩:=List.mem_map.mp hm
            rcases List.mem_cons.mp hx with rfl | hx2
            · exact hl lit (mem_cons_self ..)
            · exact (h0 _).mp hd c2 h5 x hx2
          · exact hf (fun a ha=>hl a (mem_cons_of_mem _ ha)) hd c hr x hx
        · have h3:fY ι xs (!lit.1,lit.2) ↔ ¬fY ι xs lit:=by
            rcases lit with ⟨_ | _,p⟩ <;> simp[fY]
          dsimp only[List.foldr_cons];simp only[f0,List.mem_append,List.mem_map]
          constructor
          · rintro⟨c,(⟨c2,h5,rfl⟩ | hr),hc⟩
            · exact⟨⟨lit,mem_cons_self ..,h3.mp (hc _ (mem_cons_self ..))⟩,⟨c2,h5,fun a ha=>hc a (mem_cons_of_mem _ ha)⟩⟩
            · obtain⟨⟨a,ha,h9⟩,h2⟩:=(h7 E ι xs).mp ⟨c,hr,hc⟩
              exact⟨⟨a,mem_cons_of_mem _ ha,h9⟩,h2⟩
          · rintro⟨⟨a,ha,h9⟩,⟨c2,h5,hc2e⟩⟩
            rcases List.mem_cons.mp ha with rfl | hal
            · refine⟨(!a.1,a.2)::c2,Or.inl ⟨c2,h5,rfl⟩,fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx2
              · exact h3.mpr h9
              · exact hc2e x hx2
            · obtain⟨c,hc,he⟩:=(h7 E ι xs).mpr ⟨⟨a,hal,h9⟩,⟨c2,h5,hc2e⟩⟩
              exact⟨c,Or.inr hc,he⟩
   obtain⟨hb,h6⟩:=h1 cl [] (fJ (cl::d)) rfl
   refine⟨fun h8=>(h0 _).mpr (hb ((h0 _).mp h8 cl (mem_cons_self ..)) (ih.1 ((h0 _).mpr fun c hc=>(h0 _).mp h8 c (mem_cons_of_mem _ hc)))),
     fun E _ ι xs => ?_⟩
   rw[h6 E ι xs,ih.2 E ι xs];simp only[f0,List.mem_cons,fZ]
   constructor
   · rintro⟨⟨a,ha,h9⟩,hnd⟩ ⟨c,rfl | hc,he⟩
     · exact h9 (he a ha)
     · exact hnd ⟨c,hc,he⟩
   · intro hn
     refine⟨?_,fun ⟨c,hc,he⟩=>hn ⟨c,Or.inr hc,he⟩⟩
     by_contra h4
     exact hn ⟨cl,Or.inl rfl,fun a ha=>by
       by_contra h9;exact h4 ⟨a,ha,h9⟩⟩
private def f2(k:ℕ)(code:List ℕ)(pos:ℕ)(res:Option (fI×ℕ)):Prop:=
 (∀ d len,res=some (d,len)→1 ≤ len∧pos+len ≤ code.length∧fX d=true∧
  ∃ φ : Language.ring.BoundedFormula Empty k,φ.IsQF∧formulaCode φ = (code.drop pos).take len∧
   ∀(E:Type) [Field E] (ι : en [0] →+* E) (xs:Fin k → E),fU φ xs↔f0 ι xs d)∧
 (∀(φ : Language.ring.BoundedFormula Empty k),φ.IsQF → ∀(rest:List ℕ),
  code.drop pos=formulaCode φ ++ rest → ∃ d,res=some (d,(formulaCode φ).length))
private lemma f3{n:ℕ}(φ : Language.ring.BoundedFormula Empty n) : formulaCode φ ≠ []:=by
 cases φ with
 | rel s _=>exact nomatch s
 | _=>simp[formulaCode]
private lemma f4(k:ℕ)(code:List ℕ) : (∀ d,fM k code=some d→ fX d=true∧ ∃ φ : Language.ring.BoundedFormula Empty k,
      φ.IsQF∧formulaCode φ = code∧
      ∀(E:Type) [Field E] (ι : en [0] →+* E) (xs:Fin k → E), fU φ xs↔f0 ι xs d)∧
   (∀ φ : Language.ring.BoundedFormula Empty k,φ.IsQF→ ∃ d,fM k code=some d∨formulaCode φ ≠ code):=by
 set tt:=fH k code
 obtain⟨h4,h3⟩:=fW k code
 have h8 : ∀ e:fI,fX e=true ↔ ∀ cl∈e,∀ lit∈cl,cc lit.2=true:=fun e=>by simp only[fX,e3]
 have hk : ∀ m ≤ code.length,
     let hw:=(List.range m).foldl
      (fun tb step=>fK code tt (code.length-1-step) tb::tb) []
     hw.length=m∧ ∀ j (hj:j < hw.length),f2 k code (code.length-m+j) hw[j]:=by
   intro m;induction m with
   | zero=>intro _;exact⟨rfl,fun _ h=>nomatch h⟩
   | succ m ih=>
      intro hm
      obtain⟨hf,hb⟩:=ih (by omega)
      set hw:=(List.range m).foldl
       (fun tb step=>fK code tt (code.length-1-step) tb::tb) []
      set pos:=code.length-(m+1)
      have h6:code.length-1-m=pos:=by omega
      have h7:pos < code.length:=by omega
      have hs:bK code pos=code[pos]:=by simp[bK,h7]
      have he:code.drop pos=code[pos]::code.drop (pos+1):=List.drop_eq_getElem_cons h7
      have ha : ∀ j,pos+1+j < code.length→
         ∃ o,hw[j]? = some o∧f2 k code (pos+1+j) o:=fun j hj=>by
       have hL:j < hw.length:=by rw[hf];omega
       refine⟨hw[j],List.getElem?_eq_getElem hL,?_⟩
       exact (show code.length-m+j=pos+1+j by omega)▸hb j hL
      have h5 : ∀ j,code.length ≤ pos+1+j → hw[j]? = none:=fun j hj=>List.getElem?_eq_none (by omega)
      have hC:f2 k code pos (fK code tt pos hw):=by
       constructor
       · intro d len hq
         dsimp only[fK] at hq;rw[hs] at hq
         by_cases H3:Nat.beq code[pos] 6=true
         · rw[if_pos H3] at hq
           simp only[Option.some.injEq,Prod.mk.injEq] at hq;obtain⟨rfl,rfl⟩:=hq
           refine⟨by omega,by omega,rfl,.falsum,Language.BoundedFormula.IsQF.falsum,?_,
             fun E _ ι xs=>⟨fun h=>False.elim h,fun ⟨_,h,_⟩=>nomatch h⟩⟩
           rw[he,Nat.eq_of_beq_eq_true H3];rfl
         · rw[if_neg H3] at hq
           by_cases H4:Nat.beq code[pos] 7=true
           · rw[if_pos H4,bind_eq_some_iff] at hq
             obtain⟨⟨p1,l1⟩,h1,h2⟩:=hq
             rw[Option.map_eq_some_iff] at h2
             obtain⟨⟨p2,l2⟩,h2,rfl,rfl⟩:=h2
             have H0:pos+1 < tt.length:=by
               by_contra H7
               rw[List.getElem?_eq_none (Nat.le_of_not_lt H7)] at h1;simp at h1
             rw[List.getElem?_eq_getElem H0,getD_some] at h1
             obtain⟨hX,hB,hI,t1,hy,hl⟩:=(h3 _ H0).1 p1 l1 h1
             have hU:pos+1+l1 < tt.length:=by
               by_contra H7
               rw[List.getElem?_eq_none (Nat.le_of_not_lt H7)] at h2;simp at h2
             rw[List.getElem?_eq_getElem hU,getD_some] at h2
             obtain⟨hM,hz,hF,t2,hA,ho⟩:=(h3 _ hU).1 p2 l2 h2
             have hS:fX [ [(true,p1++cj p2)] ]=true:=by
               apply (h8 _).mpr;intro cl hQ lit hh
               rw[List.mem_singleton.mp hQ] at hh;rw[List.mem_singleton.mp hh]
               exact (e3 _ _).mpr fun x hx=>(List.mem_append.mp hx).elim
                 ((e3 _ _).mp hI x)
                 (fun hV=>by obtain⟨t,ht,rfl⟩:=List.mem_map.mp hV;exact (e3 _ _).mp hF t ht)
             refine⟨by omega,by omega,hS,t1.bdEqual t2,
               Language.BoundedFormula.IsQF.of_isAtomic (Language.BoundedFormula.IsAtomic.equal t1 t2),?_,
               fun E _ ι xs => ?_⟩
             · rw[he,Nat.eq_of_beq_eq_true H4,show l1+l2+1=(l1+l2)+1 from rfl,List.take_succ_cons,
                 List.take_add,List.drop_drop,show pos+1+l1=pos+1+l1 from rfl,← hy,← hA];rfl
             · simp only[fU,Language.BoundedFormula.realize_bdEqual,f0,List.mem_singleton,exists_eq_left,fZ,forall_eq,fY,ite_true,
                 e9,fd,MvPolynomial.eval₂_add,MvPolynomial.eval₂_neg,add_neg_eq_zero]
               rw[← hl E ι xs,← ho E ι xs];rfl
           · rw[if_neg H4] at hq
             by_cases H2:Nat.beq code[pos] 8=true
             · rw[if_pos H2,bind_eq_some_iff] at hq
               obtain⟨⟨d1,l1⟩,h1,h2⟩:=hq
               rw[Option.map_eq_some_iff] at h2
               obtain⟨⟨d2,l2⟩,h2,rfl,rfl⟩:=h2
               have H0:pos+1 < code.length:=by
                 by_contra H7;rw[h5 0 (by omega)] at h1;simp at h1
               obtain⟨o1,hN,hr⟩:=ha 0 (by omega)
               rw[hN,getD_some] at h1
               obtain⟨hX,hB,hI,φ1,hn,hv,hl⟩:=hr.1 d1 l1 h1
               have hU:pos+1+l1 < code.length:=by
                 by_contra H7;rw[h5 l1 (by omega)] at h2;simp at h2
               obtain⟨o2,hW,hi⟩:=ha l1 hU
               rw[hW,getD_some] at h2
               obtain⟨hM,hz,hF,φ2,hu,hp,ho⟩:=hi.1 d2 l2 h2
               have hY:=f1 (k:=k) d1
               have hS:fX (fJ d1++d2)=true:=(h8 _).mpr fun cl hQ=>
                 (List.mem_append.mp hQ).elim ((h8 _).mp (hY.1 hI) cl)
                  ((h8 _).mp hF cl)
               refine⟨by omega,by omega,hS,φ1.imp φ2,hn.imp hu,?_,fun E _ ι xs => ?_⟩
               · rw[he,Nat.eq_of_beq_eq_true H2,show l1+l2+1=(l1+l2)+1 from rfl,List.take_succ_cons,
                  List.take_add,List.drop_drop,← hv,← hp];rfl
               · have hg:f0 ι xs (fJ d1++d2)↔
                   f0 ι xs (fJ d1)∨f0 ι xs d2:=by
                  simp only[f0,List.mem_append]
                  exact⟨fun ⟨c,h,hc⟩=>h.elim (fun l=>Or.inl ⟨c,l,hc⟩) (fun r=>Or.inr ⟨c,r,hc⟩),fun h=>h.elim (fun ⟨c,l,hc⟩=>⟨c,Or.inl l,hc⟩)
                    (fun ⟨c,r,hc⟩=>⟨c,Or.inr r,hc⟩)⟩
                 simp only[fU,Language.BoundedFormula.realize_imp];rw[hg,hY.2 E ι xs,← hl E ι xs,← ho E ι xs,imp_iff_not_or];rfl
             · rw[if_neg H2] at hq;simp at hq
       · intro φ hD rest hcode
         have hR:code.length-pos=(formulaCode φ).length+rest.length:=by
           rw[← List.length_drop,hcode,length_append]
         cases hD with
         | falsum=>
             rw[he] at hcode;exact⟨[],by simp[fK,hs,(List.cons.inj hcode).1,formulaCode]⟩
         | of_isAtomic hat=>
             cases hat with
             | rel s _=>exact nomatch s
             | equal t1 t2=>
                 simp only[Language.Term.bdEqual,formulaCode,List.cons_append,List.append_assoc] at hcode hR;rw[he,List.cons.injEq] at hcode
                 have hJ:1≤(termCode t1).length:=List.length_pos_of_ne_nil (fC t1)
                 have hG:1≤(termCode t2).length:=List.length_pos_of_ne_nil (fC t2)
                 simp only[List.length_cons,length_append] at hR
                 have H6:pos+1 < tt.length:=by rw[h4];omega
                 have hZ:pos+1+(termCode t1).length < tt.length:=by rw[h4];omega
                 obtain⟨p1,H0⟩:=(h3 _ H6).2 t1 _ hcode.2
                 have hE:code.drop (pos+1+(termCode t1).length)=
                   termCode t2++rest:=by
                  rw[← List.drop_drop,hcode.2,List.drop_left]
                 obtain⟨p2,hU⟩:=(h3 _ hZ).2 t2 rest hE
                 refine⟨[ [(true,p1++cj p2)] ],?_⟩
                 unfold fK;rw[hs,hcode.1];change (tt[pos+1]?.getD none).bind _=_
                 rw[List.getElem?_eq_getElem H6,H0];dsimp only[Option.getD,Option.bind]
                 rw[List.getElem?_eq_getElem hZ,hU];dsimp only[Option.getD,Option.bind]
                 refine congr_arg some (Prod.ext rfl ?_);dsimp only[Language.Term.bdEqual,formulaCode];simp only[List.length_cons,length_append]
         | imp h1 h2=>
             rename_i φ1 φ2
             simp only[formulaCode,List.cons_append,List.append_assoc] at hcode hR;rw[he,List.cons.injEq] at hcode
             have hJ:1≤(formulaCode φ1).length:=List.length_pos_of_ne_nil (f3 φ1)
             have hG:1≤(formulaCode φ2).length:=List.length_pos_of_ne_nil (f3 φ2)
             simp only[List.length_cons,length_append] at hR
             obtain⟨o1,hN,hr⟩:=ha 0 (by omega)
             obtain⟨d1,hO⟩:=hr.2 φ1 h1 _ (by simpa using hcode.2)
             obtain⟨o2,hW,hi⟩:=ha (formulaCode φ1).length (by omega)
             have h9:code.drop (pos+1+(formulaCode φ1).length)=
                 formulaCode φ2++rest:=by
               rw[← List.drop_drop,hcode.2,List.drop_left]
             obtain⟨d2,hE⟩:=hi.2 φ2 h2 rest h9
             refine⟨fJ d1++d2,?_⟩
             simp[fK,hs,hcode.1,hN,hO,hW,hE,formulaCode]
      simp only[range_succ,foldl_append,foldl_cons,foldl_nil,h6];refine⟨by simp[hw,hf],fun j hj => ?_⟩
      cases j with
      | zero=>simpa [pos] using hC
      | succ j=>
         have hL:j < hw.length:=by simp[hw,hf] at hj;omega
         exact (show code.length-(m+1)+(j+1)=code.length-m+j by omega)▸
           hb j hL
 obtain⟨hP,H1⟩:=hk code.length le_rfl
 constructor
 · intro d hd
   unfold fM at hd;rw[bind_eq_some_iff] at hd
   obtain⟨⟨d0,len⟩,h0,hlen_eq⟩:=hd
   split_ifs at hlen_eq with hbeq
   simp only[Option.some.injEq] at hlen_eq;subst hlen_eq
   have hK:0<(fL k code).length:=by
     by_contra H7
     rw[List.getElem?_eq_none (Nat.le_of_not_lt H7)] at h0;simp at h0
   rw[List.getElem?_eq_getElem hK,getD_some] at h0
   have H5:f2 k code 0 (fL k code)[0]:=by have:=H1 0 hK;rwa[Nat.sub_self,Nat.zero_add] at this
   obtain⟨_,_,hS,φ,hD,hT,hH⟩:=H5.1 d0 len h0
   have hlen':len=code.length:=Nat.eq_of_beq_eq_true hbeq
   rw[hlen'] at hT;simp only[List.drop_zero,List.take_length] at hT;exact⟨hS,φ,hD,hT,hH⟩
 · intro φ hD
   by_cases hT:formulaCode φ = code
   · subst hT
     have hK:0<(fL k (formulaCode φ)).length:=by
      change 0<(List.foldl _ [] _).length;rw[hP]
      exact List.length_pos_of_ne_nil (f3 φ)
     have H5:f2 k (formulaCode φ) 0 (fL k (formulaCode φ))[0]:=by have:=H1 0 hK;rwa[Nat.sub_self,Nat.zero_add] at this
     obtain⟨d,hd⟩:=H5.2 φ hD [] (by simp)
     refine⟨d,Or.inl ?_⟩
     unfold fM;simp[List.getElem?_eq_getElem hK,hd]
   · exact⟨[],Or.inr hT⟩
private lemma f5{n:ℕ}{φ : Language.ring.BoundedFormula Empty n} (h : φ.IsQF):(formulaCode φ).take 3≠[8,9,8]:=by
 cases h with
 | falsum=>simp[formulaCode]
 | of_isAtomic hat=>cases hat with | rel s _=>exact nomatch s | equal _ _=>simp[Language.Term.bdEqual,formulaCode]
 | imp h1 _=>
   cases h1 with
   | falsum=>simp[formulaCode]
   | of_isAtomic hat=>
    cases hat with | rel s _=>exact nomatch s | equal _ _=>simp[Language.Term.bdEqual,formulaCode]
   | imp _ _=>simp[formulaCode]
private lemma f6{n:ℕ}(φ : Language.ring.BoundedFormula Empty (n+1)) : formulaCode φ.ex=8::9::8::(formulaCode φ ++ [6,6]):=by
 simp[formulaCode]
private lemma f7(code:List ℕ) : (∀ k d,fO code=some (k,d)→ fX d=true∧ ∃ sentence:Language.ring.Sentence,
     sentence.IsExistential∧formulaCode sentence=code∧
     ∀(E:Type) [Field E] (ι : en [0] →+* E), (let _:Language.ring.Structure E:= (FirstOrder.Ring.compatibleRingOfRing E).toStructure;
         sentence.Realize E) ↔ ∃ xs:Fin k → E,f0 ι xs d)∧
   (∀ sentence:Language.ring.Sentence,sentence.IsExistential→ formulaCode sentence=code → ∃ k d,fO code=some (k,d)):=by
 let h7:ℕ→ℕ × List ℕ→ℕ × List ℕ:=fun m st=>(List.range m).foldl (fun acc _=>fN acc) st
 have h0 : ∀ m st,h7 (m+1) st=h7 m (fN st):=by
   intro m;induction m with
   | zero=>intro st;rfl
   | succ m ih=>
     intro st
     simp only[h7,range_succ,foldl_append,foldl_cons,foldl_nil] at ih ⊢;rw[ih]
 have h4 : ∀ st,fN st=st → ∀ m,h7 m st=st:=by
   intro st hl m;induction m with
   | zero=>rfl
   | succ m ih=>rw[h0,hl,ih]
 have h2 : ∀ m k₀ (r:List ℕ) k d,(fM (h7 m (k₀,r)).1 (h7 m (k₀,r)).2).map (fun d=>((h7 m (k₀,r)).1,d))=
     some (k,d)→
    fX d=true∧
    ∃ φ : Language.ring.BoundedFormula Empty k₀,φ.IsExistential∧formulaCode φ = r∧
     ∀(E:Type) [Field E] (ι : en [0] →+* E),(∃ xs:Fin k₀ → E,fU φ xs) ↔ ∃ ys:Fin k → E,f0 ι ys d:=by
   intro m;induction m with
   | zero=>
     intro k₀ r k d h
     simp only[h7,List.range_zero,foldl_nil,Option.map_eq_some_iff,Prod.mk.injEq] at h
     obtain⟨d',hd',rfl,rfl⟩:=h
     obtain⟨hp,φ,hf,ho,hj⟩:=(f4 k₀ r).1 d' hd'
     exact⟨hp,φ,hf.isExistential,ho,fun E _ ι =>⟨fun ⟨xs,hx⟩=>⟨xs,(hj E ι xs).mp hx⟩,fun ⟨xs,hx⟩=>⟨xs,(hj E ι xs).mpr hx⟩⟩⟩
   | succ m ih=>
     intro k₀ r k d h
     rw[h0] at h
     have h1:fN (k₀,r)=(k₀,r)∨
         (5 ≤ r.length∧r.take 3=[8,9,8]∧r.drop (r.length-2)=[6,6]∧fN (k₀,r)=(k₀+1,(r.drop 3).take (r.length-5))):=by
       unfold fN;dsimp only
       split_ifs with hc
       · simp only[and_eq_true,ble_eq,co] at hc
         exact Or.inr ⟨hc.1.1,hc.1.2,hc.2,rfl⟩
       · exact Or.inl rfl
     rcases h1 with h9 | ⟨h5,ht,hg,h8⟩
     · rw[h9] at h;exact ih k₀ r k d h
     · rw[h8] at h
       obtain⟨hp,ψ,hi,ho,hj⟩:=ih (k₀+1) _ k d h
       refine⟨hp,ψ.ex,hi.ex,?_,fun E _ ι => ?_⟩
       · rw[f6,ho]
         have hk:r=r.take 3++r.drop 3:=(List.take_append_drop 3 r).symm
         have hh:r.drop 3=(r.drop 3).take (r.length-5)++(r.drop 3).drop (r.length-5):=(List.take_append_drop _ _).symm
         have hn:(r.drop 3).drop (r.length-5)=r.drop (r.length-2):=by
          rw[List.drop_drop,show 3+(r.length-5)=r.length-2 by omega]
         conv_rhs=>rw[hk,hh,hn,ht,hg]
         simp
       · rw[← hj E ι]
         simp only[fU,Language.BoundedFormula.realize_ex]
         exact⟨fun ⟨xs,a,ha⟩=>⟨Fin.snoc xs a,ha⟩,fun ⟨ys,hy⟩=>⟨Fin.init ys,ys (Fin.last k₀),by rwa[Fin.snoc_init_self]⟩⟩
 have h3 : ∀{k₀:ℕ} (φ : Language.ring.BoundedFormula Empty k₀),φ.IsExistential → ∀ m,(formulaCode φ).length ≤ m→
    ∃ k d,(fM (h7 m (k₀,formulaCode φ)).1 (h7 m (k₀,formulaCode φ)).2).map
     (fun d=>((h7 m (k₀,formulaCode φ)).1,d))=some (k,d):=by
   intro k₀ φ hi
   induction hi with
   | of_isQF hf=>
     rename_i n ψ
     intro m _
     have h9:fN (n,formulaCode ψ)=(n,formulaCode ψ):=by
       unfold fN;dsimp only
       split_ifs with hc
       · simp only[and_eq_true,co] at hc
         exact absurd hc.1.2 (f5 hf)
       · rfl
     rw[h4 _ h9 m]
     obtain⟨d,hd | hq⟩:=(f4 n (formulaCode ψ)).2 ψ hf
     · exact⟨n,d,by simp[hd]⟩
     · exact absurd rfl hq
   | ex hex' ih=>
     rename_i n ψ
     intro m hm
     have h6:(formulaCode ψ.ex).length=(formulaCode ψ).length+5:=by
       simp[f6]
     obtain⟨m',rfl⟩ : ∃ m',m=m'+1:=⟨m-1,by omega⟩
     rw[h0]
     have h8:fN (n,formulaCode ψ.ex)=(n+1,formulaCode ψ):=by
       unfold fN;dsimp only
       have h5:Nat.ble 5 (formulaCode ψ.ex).length=true:=by
         rw[ble_eq,h6];omega
       have ht:cn ((formulaCode ψ.ex).take 3) [8,9,8]=true:=by
         rw[co,f6];rfl
       have hg:cn ((formulaCode ψ.ex).drop ((formulaCode ψ.ex).length-2))
          [6,6]=true:=by
         rw[co,h6,show (formulaCode ψ).length+5-2=3+(formulaCode ψ).length by omega,f6]
         rw[← List.drop_drop];change ((formulaCode ψ ++ [6,6]).drop (formulaCode ψ).length)=[6,6];rw[List.drop_left]
       have hb:((formulaCode ψ.ex).drop 3).take ((formulaCode ψ.ex).length-5)=
          formulaCode ψ :=by
         rw[h6,Nat.add_sub_cancel,f6];simp
       simp[h5,ht,hg,hb]
     rw[h8];exact ih m' (by omega)
 refine⟨fun k d h => ?_,fun s hs ho => ?_⟩
 · obtain⟨hp,s,hs,ho,hj⟩:=h2 code.length 0 code k d h
   refine⟨hp,s,hs,ho,fun E _ ι => ?_⟩
   rw[← hj E ι]
   have he:(default:Empty → E)=Empty.elim:=funext fun e=>e.elim
   exact⟨fun hr=>⟨default,by simpa [fU,Language.Sentence.Realize,Language.Formula.Realize,he] using hr⟩,
    fun ⟨xs,hr⟩=>by rw[Subsingleton.elim xs default] at hr;simpa [fU,Language.Sentence.Realize,Language.Formula.Realize,he] using hr⟩
 · subst ho;exact h3 s hs (formulaCode s).length le_rfl
private def f8(cs:List ℤ)(k m:ℕ)(p:cb):cb:=p.map fun t=>(cd m (cd k t.1),(t.2.1,bP cs [bJ t.2.2 0]))
private def f9(cs:List ℤ)(k:ℕ)(cl:List (Bool × cb)):ℕ × List cb:=
 let m:=k+cl.length
 (m,(List.range cl.length).map fun i=>
  let lit:=(cl[i]?).getD (true,[])
  let p:=f8 cs k m lit.2
  if lit.1 then p
  else ck cs m (ci cs m (k+i)) p++cj (cg cs m (b5 cs)))
private lemma f_{cs:List ℤ}(hd:1 ≤ cs.length){k m:ℕ}(hf:k ≤ m) {p:cb}(hp:cc p=true) : cc (f8 cs k m p)=true∧
   ∀(E:Type) [Field E] [CharZero E] (ι : en cs →+* E) (ι₀:en [0] →+* E) (ys:Fin m → E), MvPolynomial.eval₂ ι ys (eZ cs m (f8 cs k m p))=
     MvPolynomial.eval₂ ι₀ (fun i:Fin k=>ys ⟨i.val,by omega⟩) (eZ [0] k p):=by
 have he : ∀ t∈p,b3 t.2=true:=(e3 _ p).mp hp
 refine⟨(e3 _ _).mpr fun s hs=>by
  obtain⟨t,ht,rfl⟩:=List.mem_map.mp hs;exact he t ht,
  fun E _ _ ι ι₀ ys => ?_⟩
 have h4 : ∀ x:b2,ι (eo cs (x.1,bP cs [bJ x.2 0])) = ι₀ (eo [0] x):=fun ⟨a,l⟩=>by
  have h9:AdjoinRoot.mk (d4 cs)
    ((dZ (bP cs [bJ l 0])).map (_Z ℚ))=
    _g ℚ (en cs) (bJ l 0:ℚ):=by
   have h6:d3 cs∣dZ (bP cs [bJ l 0]) -
     C (bJ l 0):=by
    rw[eT hd [bJ l 0] ]
    have h1:dZ [bJ l 0]=C (bJ l 0):=by simp[dZ]
    rw[h1];refine⟨-(C (bJ l 0) /ₘ d3 cs),?_⟩
    have h2:=modByMonic_add_div (C (bJ l 0)) (d3 cs)
    calc
     _=(C (bJ l 0) %ₘ d3 cs+d3 cs*(C (bJ l 0) /ₘ d3 cs)) -
       C (bJ l 0) -
       d3 cs*(C (bJ l 0) /ₘ d3 cs):=by ring
     _=_:=by rw[h2];ring
   change AdjoinRoot.mk _ _=AdjoinRoot.mk _ (C _)
   rw[← sub_eq_zero,← map_sub,show (C (bJ l 0:ℚ):Polynomial ℚ)=(C (bJ l 0)).map (_Z ℚ) by simp,← Polynomial.map_sub,mk_eq_zero]
   simpa [d4] using map_dvd (_Z ℚ) h6
  have h0:AdjoinRoot.mk (d4 [0]) ((dZ l).map (_Z ℚ))=
    _g ℚ (en [0]) (bJ l 0:ℚ):=by
   change AdjoinRoot.mk _ _=AdjoinRoot.mk _ (C _)
   rw[← sub_eq_zero,← map_sub,fR,mk_eq_zero]
   cases l with
   | nil=>simp[dZ,bJ]
   | cons c l'=>exact⟨(dZ l').map (_Z ℚ),by simp[dZ,bJ]⟩
  have h7 : ∀{R:Type} [CommRing R] [Algebra ℚ R] (φ : R →+* E) (q:ℚ),φ (_g ℚ R q)=(q:E):=fun {R} _ _ φ q=>eq_ratCast (φ.comp (_g ℚ R)) q
  simp only[eo,h9,h0,← map_mul,h7]
 clear hp he
 induction p with
 | nil=>simp[f8,e7]
 | cons t p ih=>
   unfold f8 at ih ⊢;rw[List.map_cons,e8,e8,MvPolynomial.eval₂_add,MvPolynomial.eval₂_add,ih];congr 1
   rw[MvPolynomial.eval₂_monomial,MvPolynomial.eval₂_monomial,h4 t.2];congr 1
   rw[Finsupp.prod_fintype _ _ (fun _=>by simp),Finsupp.prod_fintype _ _ (fun _=>by simp)]
   have h3 : ∏ j:Fin m,ys j^eU m (cd m (cd k t.1)) j=
     ∏ i:Fin k,ys ⟨i.val,by omega⟩^bK t.1 i.val:=by
    have h8 : ∀ j:Fin m,eU m (cd m (cd k t.1)) j=
       if j.val < k then bK t.1 j.val else 0:=fun j=>by
     by_cases ha:j.val < k
     · simp[eU,cd,bK,ha]
     · simp[eU,cd,bK,ha]
    simp_rw[h8]
    let emb:Fin k ↪ Fin m:=⟨fun i=>⟨i.val,by omega⟩,fun a b h=>Fin.ext (Fin.mk.inj h)⟩
    have hg:=Finset.prod_map (univ:Finset (Fin k)) emb
     (fun j:Fin m=>ys j^(if j.val < k then bK t.1 j.val else 0))
    have h5:(∏ j:Fin m,ys j^(if j.val < k then bK t.1 j.val else 0))=
       ∏ j∈univ.map emb,ys j^(if j.val < k then bK t.1 j.val else 0):=
     (Finset.prod_subset (Finset.subset_univ _) fun j _ hjm=>by
       have hb : ¬j.val < k:=fun hc=>hjm (Finset.mem_map.mpr ⟨⟨j.val,hc⟩,mem_univ _,rfl⟩)
       simp[hb]).symm
    rw[h5,hg];exact prod_congr rfl fun i _=>by change ys ⟨i.val,_⟩^(if i.val < k then _ else _)=_;rw[if_pos i.isLt];rfl
   rw[h3];rfl
private lemma ga{cs:List ℤ}(hd:1 ≤ cs.length)(k:ℕ) {cl:List (Bool × cb)}(h4 : ∀ lit∈cl,cc lit.2=true) : cA (f9 cs k cl).2=true∧
     ∀(E:Type) [Field E] [CharZero E] (ι : en cs →+* E) (ι₀:en [0] →+* E), (∃ ys:Fin (f9 cs k cl).1 → E, ∀ f∈(f9 cs k cl).2,
         MvPolynomial.eval₂ ι ys (eZ cs (f9 cs k cl).1 f)=0)↔
       (∃ xs:Fin k → E,fZ ι₀ xs cl):=by
 set m:=k+cl.length
 refine⟨(e3 _ _).mpr fun f hf => ?_,fun E _ _ ι ι₀ => ?_⟩
 · obtain⟨i,hi,rfl⟩:=List.mem_map.mp hf
   have hj:i < cl.length:=List.mem_range.mp hi
   simp only[List.getElem?_eq_getElem hj,getD_some]
   have hc:=(f_ hd (by omega:k ≤ m)
     (h4 cl[i] (getElem_mem hj))).1
   split_ifs
   · exact hc
   · have h8:=(fh hd m ⟨k+i,by omega⟩).1
     have h7:=(fi hd m h8 hc).1
     have h3:cc (cj (cg cs m (b5 cs)))=true:=by
       simp[cj,cg,cc,b5,b3]
     exact (e3 _ _).mpr fun x hx=>(List.mem_append.mp hx).elim ((e3 _ _).mp h7 x) ((e3 _ _).mp h3 x)
 · constructor
   · rintro⟨ys,ha⟩
     refine⟨fun i=>ys ⟨i.val,lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩,fun lit hlit => ?_⟩
     obtain⟨i,hj,rfl⟩:=List.getElem_of_mem hlit
     have hh:=ha _ (List.mem_map_of_mem (List.mem_range.mpr hj))
     simp only[List.getElem?_eq_getElem hj,getD_some] at hh
     have h6:=(f_ hd (by omega:k ≤ m)
       (h4 cl[i] (getElem_mem hj))).2 E ι ι₀ ys
     unfold fY
     cases hb:cl[i].1
     · simp only[hb,Bool.false_eq_true,↓reduceIte] at hh ⊢
       have hv:=fh hd m ⟨k+i,by omega⟩
       have hc:=(f_ hd (by omega:k ≤ m)
        (h4 cl[i] (getElem_mem hj))).1
       have h2:MvPolynomial.eval₂ ι ys (eZ cs m (ck cs m (ci cs m (k+i))
         (f8 cs k m cl[i].2)++cj (cg cs m (b5 cs))))=
         ys ⟨k+i,Nat.add_lt_add_left hj k⟩*MvPolynomial.eval₂ ι₀ (fun j:Fin k=>ys ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right k cl.length)⟩) (eZ [0] k cl[i].2) + -1:=by
        let ys':Fin m → E:=ys
        change MvPolynomial.eval₂ ι ys' _=_
        rw[e9,(fi hd m hv.1 hc).2,show ci cs m (k+i)=ci cs m (⟨k+i,Nat.add_lt_add_left hj k⟩:Fin m).val from rfl,
         hv.2,fd,fg,es hd,map_one,← coe_eval₂Hom,
         map_add,map_mul,eval₂Hom_X',map_neg,map_one]
        exact congr_arg (fun z=>ys' ⟨k+i,Nat.add_lt_add_left hj k⟩*z + -1) h6
       intro h0
       have he:=h2.symm.trans hh
       rw[h0,mul_zero,zero_add] at he;exact one_ne_zero (neg_eq_zero.mp he)
     · simp only[hb,↓reduceIte] at hh ⊢
       exact h6.symm.trans hh
   · rintro⟨xs,h5⟩
     let ys:Fin m → E:=fun j=>
       if hjk:j.val < k then xs ⟨j.val,hjk⟩
       else (MvPolynomial.eval₂ ι₀ xs (eZ [0] k (cl[j.val-k]'(by omega)).2))⁻¹
     have h1:(fun i:Fin k=>ys ⟨i.val,by omega⟩)=xs:=by
       ext i;simp[ys,i.isLt]
     refine⟨ys,fun f hf => ?_⟩
     obtain⟨i,hi,rfl⟩:=List.mem_map.mp hf
     have hj:i < cl.length:=List.mem_range.mp hi
     simp only[List.getElem?_eq_getElem hj,getD_some]
     have hk:=f_ hd (by omega:k ≤ m)
       (h4 cl[i] (getElem_mem hj))
     have h6:=hk.2 E ι ι₀ ys
     rw[h1] at h6
     have hg:=h5 cl[i] (getElem_mem hj)
     unfold fY at hg
     cases hb:cl[i].1
     · simp only[hb,Bool.false_eq_true,↓reduceIte] at hg ⊢
       have hv:=fh hd m ⟨k+i,by omega⟩
       have h2:eZ cs m (ck cs m (ci cs m (k+i)) (f8 cs k m cl[i].2)++
         cj (cg cs m (b5 cs)))=
         MvPolynomial.X ⟨k+i,Nat.add_lt_add_left hj k⟩*eZ cs m (f8 cs k m cl[i].2) + -1:=by
        rw[e9,(fi hd m hv.1 hk.1).2,show ci cs m (k+i)=ci cs m (⟨k+i,Nat.add_lt_add_left hj k⟩:Fin m).val from rfl,hv.2,fd,fg,es hd,map_one]
       change MvPolynomial.eval₂ ι ys (eZ cs m _)=0
       rw[h2,MvPolynomial.eval₂_add,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,MvPolynomial.eval₂_neg,MvPolynomial.eval₂_one,h6]
       have h9:ys ⟨k+i,Nat.add_lt_add_left hj k⟩=
         (MvPolynomial.eval₂ ι₀ xs (eZ [0] k cl[i].2))⁻¹ :=by
        simp[ys,show ¬(k+i < k) by omega]
       rw[h9,inv_mul_cancel₀ hg,add_neg_cancel]
     · simp only[hb,↓reduceIte] at hg ⊢
       exact h6.trans hg
private lemma gb{α β : Type}[_y α] [_y β]{c : α → Bool}{t f : α → β}
  (hc:Primrec c)(ht:Primrec t)(hf:Primrec f) :
  Primrec (fun a=>if c a=true then t a else f a):=
 (_c hc ht hf).of_eq fun a=>by cases c a <;> rfl
private lemma gd : Primrec fO∧ Primrec (fun s:List ℤ×ℕ × List (Bool × cb)=>f9 s.1 s.2.1 s.2.2):=by
 have hi:Primrec (fun s:(ℕ × List ℕ)×ℕ × List (Option (cb×ℕ))=>
   fG s.1.1 s.1.2 s.2.1 s.2.2):=by
  let σ := (ℕ × List ℕ)×ℕ × List (Option (cb×ℕ))
  have hk:Primrec (fun s : σ => s.1.1):=_A
  have hB:Primrec (fun s : σ => s.1.2):=_B
  have hh:Primrec (fun s : σ => s.2.1):=_C
  have hy:Primrec (fun s : σ => s.2.2):=_D
  have hc:=eM.comp hB hh
  have hv:=eM.comp hB (_P.comp hh)
  have hA:Primrec (fun s : σ => s.2.2[0]?.getD none):=
   _N.comp (Primrec.list_getElem?.comp hy (_k 0))
    (_k none)
  have h7:=gb
   (cY.comp (c4.comp (_P.comp (_P.comp hh)) (_E.comp hB)) (c4.comp (_P.comp hv) hk))
   (_L.comp (_p (dx.comp (_p (_k [0]) (_p hk hv))) (_k 2)))
   (_k none)
  have h9:Primrec (fun _ : σ => some (([]:cb),1)):=_k (some ([],1))
  have hb:Primrec (fun s : σ => some (cg [0] s.1.1 (b5 [0]),1)):=
   _L.comp (_p (eQ.comp (_p (_k [0]) (_p hk (_k (b5 [0]))))) (_k 1))
  have hj:=_o hA
   (_p (dy.comp _C) (_P.comp _D).to₂).to₂
  have ho:=Primrec.option_bind hA
   (_o (_N.comp (Primrec.list_getElem?.comp (hy.comp _1) _D) (_k none)) (_p (_J.comp _3 _C) (_P.comp (_Q.comp _4 _D))).to₂).to₂
  have hd:=Primrec.option_bind hA
   (_o (_N.comp (Primrec.list_getElem?.comp (hy.comp _1) _D) (_k none)) (_p (dA.comp (_p (_k [0]) (_p (hk.comp _A) (_p _3 _C))))
     (_P.comp (_Q.comp _4 _D))).to₂).to₂
  exact (gb (c3.comp hc (_k 0)) h7 (gb (c3.comp hc (_k 1)) h9 (gb (c3.comp hc (_k 2)) hb (gb (c3.comp hc (_k 3)) hj
      (gb (c3.comp hc (_k 4)) ho (gb (c3.comp hc (_k 5)) hd (_k none)))))))
 have he:Primrec₂ fH:=
  _X (_G.comp (_E.comp _2))
   (_k [])
   (_H.comp (hi.comp (_p _1 (_p (_R.comp (_R.comp (_E.comp _B) (_k 1)) _D) _C))) _C).to₂
 have h6:Primrec fJ:=
  Primrec.list_foldr _i (_k [ [] ])
   (Primrec.list_foldr _C (_k []) (_J.comp (_Y _4 (_H.comp (_p (_T.comp (_1.comp _3)) (_2.comp _3)) _2).to₂) _D).to₂).to₂
 have hf:Primrec (fun s:(List ℕ × List (Option (cb×ℕ)))×
   ℕ × List (Option (fI×ℕ))=>fK s.1.1 s.1.2 s.2.1 s.2.2):=by
  let σ := (List ℕ × List (Option (cb×ℕ)))×ℕ × List (Option (fI×ℕ))
  have hB:Primrec (fun s : σ => s.1.1):=_A
  have hw:Primrec (fun s : σ => s.1.2):=_B
  have hh:Primrec (fun s : σ => s.2.1):=_C
  have hx:Primrec (fun s : σ => s.2.2):=_D
  have hc:=eM.comp hB hh
  have hg:Primrec (fun _ : σ => some (([]:fI),1)):=_k (some ([],1))
  have hs:=Primrec.option_bind
   (_N.comp (Primrec.list_getElem?.comp hw (_P.comp hh)) (_k none))
   (_o (_N.comp (Primrec.list_getElem?.comp (hw.comp _1) (_Q.comp (_P.comp (hh.comp _1)) _D)) (_k none)) (_p (_H.comp (_H.comp (_p (_k true)
        (_J.comp _3 (dy.comp _C)))
       (_k []))
      (_k []))
     (_P.comp (_Q.comp _4 _D))).to₂).to₂
  have ht:=Primrec.option_bind
   (_N.comp (Primrec.list_getElem?.comp hx (_k 0)) (_k none))
   (_o (_N.comp (Primrec.list_getElem?.comp (hx.comp _1) _D) (_k none)) (_p (_J.comp (h6.comp _3) _C) (_P.comp (_Q.comp _4 _D))).to₂).to₂
  exact (gb (c3.comp hc (_k 6)) hg (gb (c3.comp hc (_k 7)) hs (gb (c3.comp hc (_k 8)) ht (_k none))))
 have ha:Primrec₂ fL:=
  _X (_G.comp (_E.comp _2))
   (_k [])
   (_H.comp (hf.comp (_p (_p _B (he.comp _A _B)) (_p (_R.comp (_R.comp (_E.comp _B) (_k 1)) _D) _C))) _C).to₂
 have h5:Primrec₂ fM:=
  Primrec.option_bind
   (_N.comp (Primrec.list_getElem?.comp ha (_k 0)) (_k none))
   (gb (c3.comp _D (_E.comp _B)) (_L.comp _C) (_k none)).to₂
 have h0:Primrec₂ (List.drop (α := ℕ)):=
  (_X (_G.comp _1) _2
   (Primrec.list_tail.comp _C).to₂).of_eq fun ⟨n,l⟩=>by
   induction n generalizing l with
   | zero=>simp
   | succ n ih=>
     rw[range_succ,foldl_append,foldl_cons,foldl_nil,ih];rw[← List.drop_one,List.drop_drop,Nat.add_comm]
 have h2:Primrec₂ (List.take (α := ℕ)):=
  (_K.comp (h0.comp (_R.comp (_E.comp _2) _1)
   (_K.comp _2))).of_eq fun ⟨n,l⟩=>by
   rw[← List.reverse_take,List.reverse_reverse]
 have h1:Primrec fN:=by
  have hk:Primrec (fun s:ℕ × List ℕ=>s.1):=_1
  have hr:Primrec (fun s:ℕ × List ℕ=>s.2):=_2
  have hl:=_E.comp hr
  exact gb
   (cY.comp (cY.comp (c4.comp (_k 5) hl) (eN.comp (h2.comp (_k 3) hr) (_k [8,9,8]))) (eN.comp (h0.comp (_R.comp hl (_k 2)) hr) (_k [6,6])))
   (_p (_P.comp hk) (h2.comp (_R.comp hl (_k 5)) (h0.comp (_k 3) hr)))
   _i
 have hn:Primrec (fun code:List ℕ=>
   (List.range code.length).foldl (fun acc _=>fN acc) (0,code)):=
  _X (_G.comp _E)
   (_p (_k 0) _i)
   (h1.comp _C).to₂
 have h3:Primrec fO:=
  _o (h5.comp (_1.comp hn) (_2.comp hn))
   (_p (_1.comp (hn.comp _1)) _2).to₂
 have hq:Primrec (fun s:List ℤ×ℕ×ℕ × cb=>
   f8 s.1 s.2.1 s.2.2.1 s.2.2.2):=
  _Y _6
   (_p (dC.comp (_1.comp _4) (dC.comp _3 _C)) (_p _5 (eP.comp (_p _A (_H.comp (eL.comp _6 (_k 0)) (_k [])))))).to₂
 have h4:Primrec (fun s:List ℤ×ℕ × List (Bool × cb)=>
   f9 s.1 s.2.1 s.2.2):=by
  let τ := List ℤ×ℕ × List (Bool × cb)
  have hu:Primrec (fun s : τ => s.1):=_1
  have hk:Primrec (fun s : τ => s.2.1):=_C
  have hz:Primrec (fun s : τ => s.2.2):=_D
  have hm:=_Q.comp hk (_E.comp hz)
  have h8:Primrec (fun u : τ × ℕ=>(u.1.2.2[u.2]?).getD (true,[])):=
   _N.comp (Primrec.list_getElem?.comp (hz.comp _1) _2)
    (_k (true,[]))
  have hp:=hq.comp (_p (hu.comp _1)
   (_p (hk.comp _1) (_p (hm.comp _1) (_2.comp h8))))
  exact _p hm
   (_Y (_G.comp (_E.comp hz)) (gb (_1.comp h8) hp (_J.comp (dA.comp (_p (hu.comp _1) (_p (hm.comp _1) (_p (dx.comp (_p (hu.comp _1)
          (_p (hm.comp _1) (_Q.comp (hk.comp _1) _2))))
         hp))))
      (dy.comp (eQ.comp (_p (hu.comp _1) (_p (hm.comp _1) (_p (_k 1) (eP.comp (_p (hu.comp _1) (_k [1])))))))))).to₂)
 exact⟨h3,h4⟩
private abbrev gf:Type:=List ℤ × List (ℕ×ℕ) × List (List ℤ × b2) × Bool
private def gg:gf:=([0],[],[],false)
private def gh(chain:List (List ℤ × b2))(x:b2):b2:=chain.foldl (fun acc ce=>ca ce.1 ce.2 acc) x
private def gj(p:ℕ → Bool)(n:ℕ):Bool:=p n&&(List.range n).foldl (fun b j=>b && !(p j)) true
private lemma gk(p:ℕ → Bool)(n:ℕ) : gj p n=true↔p n=true ∧ ∀ j < n,p j=false:=by
 unfold gj
 have hf : ∀ m init,(List.range m).foldl (fun b j=>b && !(p j)) init=true↔
   init=true ∧ ∀ j < m,p j=false:=by
  intro m;induction m with
  | zero=>simp
  | succ m ih=>
    intro init
    rw[range_succ,foldl_append,foldl_cons,foldl_nil,and_eq_true,ih,not_eq_true']
    exact⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨h1,fun j hj=>by
      rcases eq_or_lt_of_le (lt_succ_iff.mp hj) with rfl | hlt
      · exact h3
      · exact h2 j hlt⟩,
     fun ⟨h1,h2⟩=>⟨⟨h1,fun j hj=>h2 j (by omega)⟩,h2 m (Nat.lt_succ_self m)⟩⟩
 simp only[and_eq_true,hf n true,true_and]
private lemma gl{p:ℕ → Bool}{a b:ℕ} (ha:gj p a=true)(hb:gj p b=true):a=b:=by
 rw[gk] at ha hb
 rcases lt_trichotomy a b with h | rfl | h
 · rw[hb.2 a h] at ha;cases ha.1
 · rfl
 · rw[ha.2 b h] at hb;cases hb.1
private lemma gm{p:ℕ → Bool}(h : ∃ k,p k=true) : ∃ n,gj p n=true:=by
 classical
 refine⟨Nat.find h,(gk p _).mpr ⟨Nat.find_spec h,fun j hj => ?_⟩⟩
 exact eq_false_iff.mpr (Nat.find_min h hj)
private def gn(cs:List ℤ)(S:List (ℕ×ℕ))(k:ℕ)(dnf:fI)(n:ℕ) :
  Option (List ℤ × b2 × Bool):=
 if Nat.beq (n % 2) 0 then
  (decode (α := ℕ × cD) (n/2)).bind fun iw=>
   (dnf[iw.1]?).bind fun cl=>
    let sys:=f9 cs k cl
    if cF cs S sys.1 sys.2 iw.2 then
     some (iw.2.1,iw.2.2.1,true)
    else none
 else
  (decode (α := List cx) (n/2)).bind fun rcs=>
   if Nat.beq rcs.length dnf.length&&
     (List.zip dnf rcs).foldl
      (fun b cr=>
       let sys:=f9 cs k cr.1
       b&&cC cs S sys.1 sys.2 cr.2)
      true then
    some (cs,fB cs,false)
   else none
private def gq(m:ℕ)(cs:List ℤ)(S:List (ℕ×ℕ))(nA:ℕ) :
  Option (List ℤ × b2 × Bool):=
 match (decode (α := List ℕ) m).bind fO with
 | none=>if Nat.beq nA 0 then some (cs,fB cs,false) else none
 | some (k,dnf)=>
   if Nat.beq dnf.length 0 then
    if Nat.beq nA 0 then some (cs,fB cs,false) else none
   else if gj (fun j=>(gn cs S k dnf j).isSome) nA
   then gn cs S k dnf nA
   else none
private def gr(cs₁:List ℤ)(emb₁:b2)(S:List (ℕ×ℕ))(pe:ℕ)(β : b2)
  (n:ℕ):Option (List ℤ × b2):=
 (decode (α := cD) n).bind fun sw=>
  if cF cs₁ S 1 (fz cs₁ pe β) sw then
   some (sw.1,ca sw.1 sw.2.1 emb₁)
  else none
private def gu(m:ℕ)(S:List (ℕ×ℕ))(hist:List (List ℤ × b2))
  (cs₁:List ℤ)(emb₁:b2)(nB:ℕ):Option (List ℤ × b2):=
 let e:=m.unpair.1
 let j:=m.unpair.2.unpair.1
 let xc:=m.unpair.2.unpair.2
 let pe:=dV e
 if !(cy pe (S.map Prod.fst))&&Nat.ble j hist.length then
  match decode (α := b2) xc with
  | none=>if Nat.beq nB 0 then some (cs₁,emb₁) else none
  | some x₀=>
   if b3 x₀ then
    let β := ca cs₁ emb₁ (gh (hist.drop j) x₀)
    if gj (fun t=>(gr cs₁ emb₁ S pe β t).isSome) nB then
     gr cs₁ emb₁ S pe β nB
    else none
   else if Nat.beq nB 0 then some (cs₁,emb₁) else none
 else if Nat.beq nB 0 then some (cs₁,emb₁) else none
private def gv(cs₂:List ℤ)(S:List (ℕ×ℕ))(pe n:ℕ) :
  Option (List (ℕ×ℕ)):=
 (decode (α := ℕ×(ℕ × List ℤ)) n).bind fun qw=>
  if dO qw.1&&b1 cs₂ pe qw.1 qw.2 then
   some ((pe,qw.1)::S)
  else none
private def gw(e s:ℕ):Bool:=(Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) 0).isSome
private def gx(m:ℕ)(cs₂:List ℤ)(S:List (ℕ×ℕ))(nC:ℕ) :
  Option (List (ℕ×ℕ)):=
 let e:=m.unpair.1
 let s:=m.unpair.2
 let pe:=dV e
 if gw e s && !(cy pe (S.map Prod.fst)) then
  if gj
    (fun t=>(gv cs₂ S pe t).isSome) nC then
   gv cs₂ S pe nC
  else none
 else if Nat.beq nC 0 then some S else none
private def gy(m:ℕ)(st:gf)(w:ℕ×ℕ×ℕ):Option gf:=
 (gq m st.1 st.2.1 w.1).bind fun a=>
  (gu m st.2.1 st.2.2.1 a.1 a.2.1 w.2.1).bind fun b=>
   (gx m b.1 st.2.1 w.2.2).map fun S'=>(b.1,S',st.2.2.1++[(b.1,b.2)],a.2.2)
private def gz(tr:List (ℕ×ℕ×ℕ)):Option gf:=
 tr.foldl
  (fun acc w=>acc.bind fun st=>gy st.2.2.1.length st w)
  (some gg)
private lemma gA{α : Type}[_y α]{p : α × ℕ → Bool}
  (hp:Primrec p):Primrec (fun x : α × ℕ=>gj (fun j=>p (x.1,j)) x.2):=
 cY.comp hp
  (_X (_G.comp _2) (_k true) (cY.comp _C (_T.comp (hp.comp (_p _A _D)))).to₂)
private lemma gB:Primrec (fun s:ℕ × List ℤ × List (ℕ×ℕ)×ℕ=>gq s.1 s.2.1 s.2.2.1 s.2.2.2):=by
 obtain⟨h3,h4⟩:=gd
 have h0:Primrec fB:=_p (_k 1) (eP.comp (_p _i (_k [0,1])))
 have h8:Primrec (fun s:(List ℤ × List (ℕ×ℕ)×ℕ × fI)×ℕ=>
   gn s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2):=by
  have he:Primrec (fun s:(List ℤ × List (ℕ×ℕ)×ℕ × fI)×ℕ=>s.1.1):=_A
  have hS:Primrec (fun s:(List ℤ × List (ℕ×ℕ)×ℕ × fI)×ℕ=>s.1.2.1):=_3
  have hk:Primrec (fun s:(List ℤ × List (ℕ×ℕ)×ℕ × fI)×ℕ=>s.1.2.2.1):=_1.comp _4
  have h9:Primrec (fun s:(List ℤ × List (ℕ×ℕ)×ℕ × fI)×ℕ=>s.1.2.2.2):=_2.comp _4
  have hq:Primrec (fun s:(List ℤ × List (ℕ×ℕ)×ℕ × fI)×ℕ=>s.2/2):=Primrec.nat_div.comp _2 (_k 2)
  have h1:Primrec (fun u:(((List ℤ × List (ℕ×ℕ)×ℕ × fI)×ℕ)×(ℕ × cD)) × List (Bool × cb)=>
    if cF u.1.1.1.1 u.1.1.1.2.1 (f9 u.1.1.1.1 u.1.1.1.2.2.1 u.2).1
      (f9 u.1.1.1.1 u.1.1.1.2.2.1 u.2).2 u.1.2.2=true then
     some (u.1.2.2.1,u.1.2.2.2.1,true) else none):=
   let hd:=h4.comp (_p (he.comp _A)
    (_p (hk.comp _A) _2))
   gb
    (dN (he.comp _A) (hS.comp _A) (_1.comp hd) (_2.comp hd) _4)
    (_L.comp (_p (_1.comp _4) (_p (_1.comp (_2.comp _4)) (_k true))))
    (_k none)
  have h6:=Primrec.option_bind ((_W (α := ℕ × cD)).comp hq)
   (Primrec.option_bind (Primrec.list_getElem?.comp (h9.comp _1) _C) h1.to₂).to₂
  have h2:Primrec (fun u:(List ℤ × List (ℕ×ℕ)×ℕ)×(List (Bool × cb) × cx)=>
    cC u.1.1 u.1.2.1 (f9 u.1.1 u.1.2.2 u.2.1).1
     (f9 u.1.1 u.1.2.2 u.2.1).2 u.2.2):=
   dJ.comp (_p (_p _A (_p _3 (h4.comp (_p _A (_p _4 _C))))) _D)
  have h5 : ∀{τ : Type} [_y τ] {g : τ → List ℤ × List (ℕ×ℕ)×ℕ}
    {l : τ → List (List (Bool × cb) × cx)},Primrec g → Primrec l→
    Primrec (fun s=>(l s).foldl (fun b cr=>b&&cC (g s).1 (g s).2.1 (f9 (g s).1 (g s).2.2 cr.1).1 (f9 (g s).1 (g s).2.2 cr.1).2 cr.2) true):=
   fun hg hl=>_X hl (_k true)
    (cY.comp _C (h2.comp (_p (hg.comp _1) _D))).to₂
  have ha:=Primrec.option_bind ((_W (α := List cx)).comp hq)
   (gb (cY.comp (c3.comp (_E.comp _2) (_E.comp (h9.comp _1))) (h5 (_p (he.comp _1) (_p (hS.comp _1) (hk.comp _1)))
      (c8.comp (h9.comp _1) _2)))
    (_L.comp (_p (he.comp _1) (_p (h0.comp (he.comp _1)) (_k false))))
    (_k none)).to₂
  exact (gb (c3.comp (Primrec.nat_mod.comp _2 (_k 2)) (_k 0)) h6 ha).of_eq fun _=>rfl
 have h7:Primrec (fun s:ℕ × List ℤ × List (ℕ×ℕ)×ℕ=>
   gq s.1 s.2.1 s.2.2.1 s.2.2.2):=by
  let σ := ℕ × List ℤ × List (ℕ×ℕ)×ℕ
  have hm:Primrec (fun s : σ => s.1):=_1
  have he:Primrec (fun s : σ => s.2.1):=_C
  have hS:Primrec (fun s : σ => s.2.2.1):=_5
  have hf:Primrec (fun s : σ => s.2.2.2):=_6
  have hb:=gb (c3.comp hf (_k 0))
   (_L.comp (_p he (_p (h0.comp he) (_k false))))
   (_k none)
  have hc:Primrec (fun u : σ × (ℕ × fI)=>
    ((u.1.2.1,u.1.2.2.1,u.2.1,u.2.2),u.1.2.2.2)):=
   _p (_p (he.comp _1) (_p (hS.comp _1) _2)) (hf.comp _1)
  exact (Primrec.option_casesOn (Primrec.option_bind ((_W (α := List ℕ)).comp hm) (h3.comp _2).to₂) hb (gb (c3.comp (_E.comp _D) (_k 0))
    (hb.comp _1)
    (gb ((gA (Primrec.option_isSome.comp h8)).comp hc) (h8.comp hc)
     (_k none))).to₂).of_eq fun s=>by
   unfold gq
   cases ((decode (α := List ℕ) s.1).bind fO) <;> rfl
 exact h7
private lemma gC:Primrec (fun s:ℕ × List (ℕ×ℕ) × List (List ℤ × b2) × List ℤ × b2×ℕ=>gu s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2):=by
 have h7:Primrec (fun s:(List ℤ × b2 × List (ℕ×ℕ)×ℕ × b2)×ℕ=>
   gr s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2 s.2):=by
  let σ := (List ℤ × b2 × List (ℕ×ℕ)×ℕ × b2)×ℕ
  have h3:Primrec (fun s : σ => s.1.1):=_A
  have h2:Primrec (fun s : σ => s.1.2.1):=_3
  have hS:Primrec (fun s : σ => s.1.2.2.1):=_1.comp _4
  have hb:Primrec (fun s : σ => s.1.2.2.2.1):=_1.comp (_2.comp _4)
  have hβ : Primrec (fun s : σ => s.1.2.2.2.2):=_2.comp (_2.comp _4)
  have h6:Primrec (fun s : σ => fz s.1.1 s.1.2.2.2.1 s.1.2.2.2.2):=
   _H.comp
     (_J.comp (dB.comp (_p h3 (_p (_k 1) (_p (dx.comp (_p h3 (_p (_k 1) (_k 0)))) hb)))) (dy.comp (eQ.comp (_p h3 (_p (_k 1) hβ)))))
     (_k [])
  exact Primrec.option_bind ((_W (α := cD)).comp _2)
   (gb (eR.comp (_p (_p (h3.comp _1) (_p (hS.comp _1) (_p (_k 1) (h6.comp _1)))) _2)) (_L.comp (_p _C (dK _C _5 (h2.comp _1))))
     (_k none)).to₂
 have h0:Primrec₂ (List.drop (α := List ℤ × b2)):=
  (_X (_G.comp _1) _2
   (Primrec.list_tail.comp _C).to₂).of_eq fun ⟨n,l⟩=>by
   induction n generalizing l with
   | zero=>simp
   | succ n ih=>
      rw[range_succ,foldl_append,foldl_cons,foldl_nil,ih];rw[← List.drop_one,List.drop_drop,Nat.add_comm]
 have h1:Primrec₂ gh:=
  _X _1 _2
   (dK _5 _6 _C).to₂
 have h4:Primrec (fun s:ℕ × List (ℕ×ℕ) × List (List ℤ × b2) × List ℤ × b2×ℕ=>
   gu s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2):=by
  let σ := ℕ × List (ℕ×ℕ) × List (List ℤ × b2) × List ℤ × b2×ℕ
  have hm:Primrec (fun s : σ => s.1):=_1
  have hS:Primrec (fun s : σ => s.2.1):=_C
  have hd:Primrec (fun s : σ => s.2.2.1):=_5
  have h3:Primrec (fun s : σ => s.2.2.2.1):=_1.comp _6
  have h2:Primrec (fun s : σ => s.2.2.2.2.1):=_1.comp (_2.comp _6)
  have ha:Primrec (fun s : σ => s.2.2.2.2.2):=_2.comp (_2.comp _6)
  have hf:=Primrec.unpair.comp hm
  have h8:=Primrec.unpair.comp (_2.comp hf)
  have hb:=dY.comp (_1.comp hf)
  have hj:=_1.comp h8
  have he:=_2.comp h8
  have h5:=gb (c3.comp ha (_k 0))
   (_L.comp (_p h3 h2)) (_k none)
  have hβu:Primrec (fun u : σ × b2=>
     ca u.1.2.2.2.1 u.1.2.2.2.2.1
      (gh (u.1.2.2.1.drop u.1.1.unpair.2.unpair.1) u.2)):=
   dK (h3.comp _1) (h2.comp _1)
     (h1.comp (h0.comp (hj.comp _1) (hd.comp _1)) _2)
  have h9:Primrec (fun u : σ × b2=>
     ((u.1.2.2.2.1,u.1.2.2.2.2.1,u.1.2.1,dV u.1.1.unpair.1,ca u.1.2.2.2.1 u.1.2.2.2.2.1 (gh (u.1.2.2.1.drop u.1.1.unpair.2.unpair.1) u.2)),
      u.1.2.2.2.2.2)):=
   _p (_p (h3.comp _1) (_p (h2.comp _1) (_p (hS.comp _1) (_p (hb.comp _1) hβu))))
     (ha.comp _1)
  exact (gb (cY.comp (_T.comp (eO.comp hb (_Y hS _C.to₂))) (c4.comp hj (_E.comp hd))) (Primrec.option_casesOn ((_W (α := b2)).comp he) h5
     (gb (c4.comp (_k 1) _C) (gb ((gA (Primrec.option_isSome.comp h7)).comp h9) (h7.comp h9) (_k none)) (h5.comp _1)).to₂)
   h5).of_eq fun s=>by
   unfold gu
   by_cases hc:(!(cy (dV s.1.unpair.1) (s.2.1.map Prod.fst))&& Nat.ble s.1.unpair.2.unpair.1 s.2.2.1.length)=true
   · simp only[hc];cases (decode (α := b2) s.1.unpair.2.unpair.2) <;> rfl
   · simp[hc]
 exact h4
private lemma gD:Primrec (gz):=by
 have h3:=gB
 have h4:=gC
 have h1:Primrec₂ gw:=
  Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp (_p (_p _2 ((Primrec.ofNat Nat.Partrec.Code).comp _1)) (_k 0)))
 have h2:Primrec (fun u:(List ℤ × List (ℕ×ℕ)×ℕ)×ℕ=>
   gv u.1.1 u.1.2.1 u.1.2.2 u.2):=
  Primrec.option_bind ((_W (α := ℕ×ℕ × List ℤ)).comp _2)
   (gb (cY.comp (dR.comp _C) (dj.comp (_p (_1.comp _A) (_p (_2.comp (_2.comp _A)) _2)))) (_L.comp (_H.comp (_p (_2.comp (_2.comp _A)) _C)
     (_1.comp (_2.comp _A))))
    (_k none)).to₂
 have h5:Primrec (fun s:ℕ × List ℤ × List (ℕ×ℕ)×ℕ=>
   gx s.1 s.2.1 s.2.2.1 s.2.2.2):=by
  have hc:Primrec (fun s:ℕ × List ℤ × List (ℕ×ℕ)×ℕ=>s.1.unpair):=Primrec.unpair.comp _1
  have h8:=dY.comp (_1.comp hc)
  have hS:Primrec (fun s:ℕ × List ℤ × List (ℕ×ℕ)×ℕ=>s.2.2.1):=_5
  have hb:Primrec (fun s:ℕ × List ℤ × List (ℕ×ℕ)×ℕ=>s.2.2.2):=_6
  have h6:Primrec (fun s:ℕ × List ℤ × List (ℕ×ℕ)×ℕ=>(s.2.1,s.2.2.1,dV s.1.unpair.1)):=_p _C (_p hS h8)
  have h7:Primrec (fun u:(List ℤ × List (ℕ×ℕ)×ℕ)×ℕ=>
    (gv u.1.1 u.1.2.1 u.1.2.2 u.2).isSome):=
   Primrec.option_isSome.comp h2
  have ha:Primrec (fun u:(List ℤ × List (ℕ×ℕ)×ℕ)×ℕ=>
    gj (fun t=>(gv u.1.1 u.1.2.1 u.1.2.2 t).isSome) u.2):=
   cY.comp h7 (_X (_G.comp _2) (_k true) (cY.comp _C (_T.comp (h7.comp (_p _A _D)))).to₂)
  exact (_c (cY.comp (h1.comp (_1.comp hc) (_2.comp hc)) (_T.comp (eO.comp h8 (_Y hS _C.to₂))))
   (_c (ha.comp (_p h6 hb)) (h2.comp (_p h6 hb)) (_k none))
   (_c (c3.comp hb (_k 0)) (_L.comp hS)
    (_k none))).of_eq fun s=>by
   unfold gx;dsimp only
   cases (gw s.1.unpair.1 s.1.unpair.2 && !cy (dV s.1.unpair.1) (s.2.2.1.map Prod.fst)) <;>
    simp[Bool.cond_eq_ite]
 have h0:Primrec (fun s:ℕ × gf×(ℕ×ℕ×ℕ)=>
   gy
    s.1 s.2.1 s.2.2):=by
  let σ := ℕ × gf×(ℕ×ℕ×ℕ)
  have hm:Primrec (fun s : σ => s.1):=_1
  have h9:Primrec (fun s : σ => s.2.1):=_C
  have hw:Primrec (fun s : σ => s.2.2):=_D
  exact Primrec.option_bind
   (h3.comp (_p hm (_p (_1.comp h9) (_p (_1.comp (_2.comp h9)) (_1.comp hw)))))
   (Primrec.option_bind (h4.comp (_p (hm.comp _1) (_p (_1.comp (_2.comp (h9.comp _1))) (_p (_1.comp (_2.comp (_2.comp (h9.comp _1)))) (_p _C
        (_p _5 (_1.comp (_2.comp (hw.comp _1)))))))))
    (_o (h5.comp (_p (hm.comp _A) (_p _C (_p (_1.comp (_2.comp (h9.comp _A))) (_2.comp (_2.comp (hw.comp _A))))))) (_p _3 (_p _2 (_p
        (_J.comp (_1.comp (_2.comp (_2.comp (h9.comp (_1.comp _A))))) (_H.comp _B (_k [])))
        (_2.comp (_2.comp (_2.comp _A)))))).to₂).to₂).to₂
 exact _X _i (_k (some gg))
  (Primrec.option_bind _C (h0.comp (_p (_E.comp (_1.comp _6)) (_p _2 _4))).to₂).to₂
private lemma gE{cs:List ℤ}(hd:1 ≤ cs.length) : b3 (fB cs)=true∧ eo cs (fB cs)=root (d4 cs)∧ aeval (eo cs (fB cs)) (d4 cs)=0:=by
 have h1:eo cs (fB cs)=root (d4 cs):=by
  simp only[eo,fB,Nat.cast_one,inv_one,map_one,one_mul]
  have h0:dZ [0,1]=X:=by simp[dZ]
  have h3:d3 cs∣dZ (bP cs [0,1])-X:=by
   rw[eT hd [0,1],h0];refine⟨-(X /ₘ d3 cs),?_⟩
   have h2:=modByMonic_add_div X (d3 cs)
   calc
    _=(X %ₘ d3 cs+d3 cs*(X /ₘ d3 cs))-X -
     d3 cs*(X /ₘ d3 cs):=by ring
    _=_:=by rw[h2];ring
  rw[← AdjoinRoot.mk_X,← sub_eq_zero,← map_sub,mk_eq_zero]
  simpa [d4] using map_dvd (_Z ℚ) h3
 exact⟨rfl,h1,by rw[h1];exact eval₂_root _⟩
private lemma gF{cs₀ cs₁ cs₂:List ℤ}(h2:1 ≤ cs₂.length) {e₁ e₂:b2}(h4:b3 e₁=true)(h6:b3 e₂=true) (h1:aeval (eo cs₁ e₁) (d4 cs₀)=0)
  (h5:aeval (eo cs₂ e₂) (d4 cs₁)=0) :
  b3 (ca cs₂ e₂ e₁)=true∧ ∃ hr:aeval (eo cs₂ (ca cs₂ e₂ e₁)) (d4 cs₀)=0, ∀ x:en cs₀,eE hr x=eE h5 (eE h1 x):=by
 obtain⟨hv,_,h3⟩:=eF h2 h6 h5 h4
 have hr:aeval (eo cs₂ (ca cs₂ e₂ e₁)) (d4 cs₀)=0:=by
  rw[h3,aeval_def]
  have hc:eval₂ (_g ℚ (en cs₂)) (eE h5 (eo cs₁ e₁)) (d4 cs₀)=
     eval₂ ((eE h5).comp (_g ℚ (en cs₁))) (eE h5 (eo cs₁ e₁)) (d4 cs₀):=
    congr_fun (congr_fun (congr_arg eval₂ (_h fun q=>by simp[eE])) _) _
  rw[hc,← Polynomial.hom_eval₂,← aeval_def,h1,map_zero]
 refine⟨hv,hr,fun x => ?_⟩
 have h0:eE hr=(eE h5).comp (eE h1):=by
  apply AdjoinRoot.ringHom_ext
  · ext q;simp[eE]
  · simp[eE,h3]
 exact congr_arg (fun φ : en cs₀ →+* en cs₂ => φ x) h0
private def gG(st:gf):Prop:=
 bU st.1=true∧
  (∀ pq∈st.2.1,pq.1.Prime∧ ¬∃ x:en st.1,x^pq.1=(pq.2:en st.1))∧
  ∀ ce∈st.2.2.1,b3 ce.2=true
private lemma gH(m:ℕ)(st:gf){w₁ w₂:ℕ×ℕ×ℕ} {s₁ s₂:gf} (h1:gy m st w₁=some s₁) (h2:gy m st w₂=some s₂) : w₁=w₂∧s₁=s₂:=by
 have h0 : ∀{x:Type} {v:x} {n₁ n₂:ℕ} {r₁ r₂:x},(if Nat.beq n₁ 0 then some v else none)=some r₁→
    (if Nat.beq n₂ 0 then some v else none)=some r₂ → n₁=n₂:=by
  intro _ _ n₁ n₂ _ _ a b
  have e1:n₁=0:=by cases c:Nat.beq n₁ 0 <;> simp[c] at a;exact Nat.eq_of_beq_eq_true c
  have e2:n₂=0:=by cases c:Nat.beq n₂ 0 <;> simp[c] at b;exact Nat.eq_of_beq_eq_true c
  exact e1.trans e2.symm
 have h3 : ∀{x:Type} {f:ℕ → Option x} {n₁ n₂:ℕ} {r₁ r₂:x},(if gj (fun j=>(f j).isSome) n₁ then f n₁ else none)=some r₁→
    (if gj (fun j=>(f j).isSome) n₂ then f n₂ else none)=some r₂ → n₁=n₂:=by
  intro _ f n₁ n₂ _ _ a b
  cases c1:gj (fun j=>(f j).isSome) n₁ <;> simp[c1] at a
  cases c2:gj (fun j=>(f j).isSome) n₂ <;> simp[c2] at b
  exact gl c1 c2
 unfold gy at h1 h2;rw[bind_eq_some_iff] at h1 h2
 obtain⟨a₁,hb,h1⟩:=h1;obtain⟨a₂,h5,h2⟩:=h2
 have h7:w₁.1=w₂.1:=by
  unfold gq at hb h5
  cases hx:(decode (α := List ℕ) m).bind fO <;> rw[hx] at hb h5
  · exact h0 hb h5
  · rename_i kd;cases hy:Nat.beq kd.2.length 0 <;> simp only[hy] at hb h5
    · exact h3 hb h5
    · exact h0 hb h5
 rw[h7] at hb;obtain rfl:=Option.some.inj (hb.symm.trans h5);rw[bind_eq_some_iff] at h1 h2
 obtain⟨b₁,ha,h1⟩:=h1;obtain⟨b₂,h4,h2⟩:=h2
 have h9:w₁.2.1=w₂.2.1:=by
  unfold gu at ha h4;dsimp only at ha h4
  cases hx:(!(cy (dV m.unpair.1) (st.2.1.map Prod.fst))&& Nat.ble m.unpair.2.unpair.1 st.2.2.1.length) <;> simp only[hx] at ha h4
  · exact h0 ha h4
  · cases hy:decode (α := b2) m.unpair.2.unpair.2 <;> simp only[hy] at ha h4
    · exact h0 ha h4
    · rename_i x₀;cases hz:b3 x₀ <;> simp only[hz] at ha h4
      · exact h0 ha h4
      · exact h3 ha h4
 rw[h9] at ha;obtain rfl:=Option.some.inj (ha.symm.trans h4);rw[Option.map_eq_some_iff] at h1 h2
 obtain⟨S₁,hc,rfl⟩:=h1;obtain⟨S₂,h6,rfl⟩:=h2
 have h8:w₁.2.2=w₂.2.2:=by
  unfold gx at hc h6;dsimp only at hc h6
  cases hx:(gw m.unpair.1 m.unpair.2&& !(cy (dV m.unpair.1) (st.2.1.map Prod.fst))) <;> simp only[hx] at hc h6
  · exact h0 hc h6
  · exact h3 hc h6
 rw[h8] at hc;obtain rfl:=Option.some.inj (hc.symm.trans h6);exact⟨Prod.ext h7 (Prod.ext h9 h8),rfl⟩
private lemma gI(m:ℕ)(st:gf)(hh:gG st) (_hmlen:st.2.2.1.length=m) : ∃(w:ℕ×ℕ×ℕ) (st':gf), gy m st w= some st'∧ gG st'∧
     st'.2.2.1=st.2.2.1++[(st'.1,(st'.2.2.1.getLastD ([0],(1,[]))).2)]∧
     (∀ pq∈st.2.1,pq∈st'.2.1)∧
     ∃(emb:b2),b3 emb=true∧ st'.2.2.1=st.2.2.1++[(st'.1,emb)]∧ aeval (eo st'.1 emb) (d4 st.1)=0:=by
 obtain⟨hM,hS,h4⟩:=hh
 have hd:1 ≤ st.1.length:=((el st.1).mp hM).1
 have hP : ∀ pq∈st.2.1,pq.1.Prime:=fun pq hp=>(hS pq hp).1
 have h5 : ∀ pq∈st.2.1,
     let _:Fact (Irreducible (d4 st.1)):=⟨((el st.1).mp hM).2⟩
     ¬∃ x:en st.1,x^pq.1=(pq.2:en st.1):=fun pq hp=>(hS pq hp).2
 have hz : ∃ nA a,gq m st.1 st.2.1 nA=some a∧
     bU a.1=true∧b3 a.2.1=true∧
     aeval (eo a.1 a.2.1) (d4 st.1)=0∧
     (∀ pq∈st.2.1,¬∃ x:en a.1,x^pq.1=(pq.2:en a.1)):=by
   have hQ:=gE hd
   cases hpe:(decode (α := List ℕ) m).bind fO with
   | none=>exact⟨0,(st.1,fB st.1,false),by unfold gq;rw[hpe];rfl,hM,hQ.1,hQ.2.2,h5⟩
   | some kd=>
       rcases kd with ⟨k,dnf⟩
       by_cases H2:dnf.length=0
       · exact⟨0,(st.1,fB st.1,false),by unfold gq;rw[hpe];simp[H2],hM,hQ.1,hQ.2.2,h5⟩
       · obtain⟨code,_,hu⟩:=bind_eq_some_iff.mp hpe
         have H0:fX dnf=true:=by
           have:=(f4)
           unfold fO at hu;rw[Option.map_eq_some_iff] at hu
           obtain⟨d',hd',h8⟩:=hu
           obtain⟨rfl,rfl⟩:=Prod.mk.inj h8
           exact ((this _ _).1 _ hd').1
         have h1 : ∀ cl∈dnf,cA (f9 st.1 k cl).2=true:=
           fun cl H5=>(ga hd k
             (by simp only[fX,e3] at H0;exact H0 cl H5)).1
         have h0 : ∃ j,(gn st.1 st.2.1 k dnf j).isSome=true:=by
           by_cases he : ∃(hZ:ℕ) (h:hZ < dnf.length) (sw:cD),cF st.1 st.2.1 (f9 st.1 k dnf[hZ]).1
                (f9 st.1 k dnf[hZ]).2 sw=true
           · obtain⟨hZ,hj,sw,Hc⟩:=he
             refine⟨2*encode (hZ,sw),?_⟩
             have Hd:Nat.beq (2*encode (hZ,sw) % 2) 0=true:=by
              rw[Nat.mul_mod_right];rfl
             unfold gn;rw[if_pos Hd,Nat.mul_div_right _ (by omega:0<2),encodek];simp[List.getElem?_eq_getElem hj,Hc]
           · have hw : ∀(L:fI),(∀ cl∈L,∃ rc,cC st.1 st.2.1 (f9 st.1 k cl).1
                 (f9 st.1 k cl).2 rc=true)→
                ∃ hK:List cx,hK.length=L.length∧
                 ∀ cr∈List.zip L hK,cC st.1 st.2.1 (f9 st.1 k cr.1).1
                   (f9 st.1 k cr.1).2 cr.2=true:=by
              intro L;induction L with
              | nil=>exact fun _=>⟨[],rfl,fun _ h=>nomatch h⟩
              | cons cl L ih=>
                 intro hL
                 obtain⟨rc,hU⟩:=hL cl (mem_cons_self ..)
                 obtain⟨hK,hl,hY⟩:=ih (fun c hc=>hL c (mem_cons_of_mem _ hc))
                 exact⟨rc::hK,by simp[hl],fun cr hcr=>(List.mem_cons.mp hcr).elim (fun e=>e▸hU) (hY cr)⟩
             obtain⟨hK,hV,hA⟩:=hw dnf fun cl H5=>by
              rcases fx hM hP (f9 st.1 k cl).1 (h1 cl H5) with ⟨sw,Hc⟩ | hU
              · obtain⟨hZ,hj,rfl⟩:=List.getElem_of_mem H5
                exact absurd ⟨hZ,hj,sw,Hc⟩ he
              · exact hU
             refine⟨2*encode hK+1,?_⟩
             have hD:(2*encode hK+1)/2=encode hK:=by omega
             have ho:Nat.beq ((2*encode hK+1) % 2) 0=false:=by
              rw[show (2*encode hK+1) % 2=1 by omega];rfl
             have H9:(List.zip dnf hK).foldl (fun b cr=>
                b&&cC st.1 st.2.1 (f9 st.1 k cr.1).1
                 (f9 st.1 k cr.1).2 cr.2) true=true:=
              (e3 _ _).mpr hA
             unfold gn;rw[if_neg (by rw[ho];exact Bool.false_ne_true),hD,encodek,Option.bind_some]
             rw[if_pos (and_eq_true_iff.mpr ⟨beq_eq.mpr hV,H9⟩)];rfl
         obtain⟨nA,hN⟩:=gm h0
         have hR:=((gk _ nA).mp hN).1
         obtain⟨a,ha⟩:=isSome_iff_exists.mp hR
         refine⟨nA,a,by unfold gq;rw[hpe];simp[beq_eq,H2,hN,ha],?_⟩
         unfold gn at ha
         by_cases hX:Nat.beq (nA % 2) 0=true
         · rw[if_pos hX,bind_eq_some_iff] at ha
           obtain⟨⟨hZ,sw⟩,_,ha⟩:=ha
           rw[bind_eq_some_iff] at ha
           obtain⟨cl,H5,ha⟩:=ha
           dsimp only at ha
           split_ifs at ha with Hc
           simp only[Option.some.injEq] at ha;subst ha
           obtain⟨hE,hC,He,_,_,hno'⟩:=fu hP _ (h1 cl (List.mem_of_getElem? H5)) Hc
           exact⟨hE,hC,He,hno'⟩
         · rw[if_neg hX,bind_eq_some_iff] at ha
           obtain⟨hK,_,ha⟩:=ha
           split_ifs at ha
           simp only[Option.some.injEq] at ha;subst ha;exact⟨hM,hQ.1,hQ.2.2,h5⟩
 obtain⟨nA,a,ha,hF,hf,hB,hm⟩:=hz
 have Hb:1 ≤ a.1.length:=((el a.1).mp hF).1
 have h3 : ∀(ch:List (List ℤ × b2)),(∀ ce∈ch,b3 ce.2=true)→
     ∀{x:b2},b3 x=true → b3 (gh ch x)=true:=by
   intro ch;induction ch with
   | nil=>intro _ _ h;exact h
   | cons ce ch ih=>
       intro hJ x hx
       have hO:b3 (ca ce.1 ce.2 x)=true:=by
         have H8:1 ≤ ce.2.1:=ble_eq.mp (hJ ce (mem_cons_self ..))
         have H3:1 ≤ x.1:=ble_eq.mp hx
         have h2 : ∀ f:List ℤ,1≤(b' ce.1 f ce.2).1:=by
           intro f;induction f with
           | nil=>simp[b',b4]
           | cons c f ihf=>
              change 1≤1*(ce.2.1*(b' ce.1 f ce.2).1)
              rw[one_mul];simpa using Nat.mul_le_mul H8 ihf
         simp only[ca,b3,ble_eq];exact succ_le_iff.mpr (Nat.mul_pos (by omega) (h2 x.2))
       exact ih (fun y hy=>hJ y (mem_cons_of_mem _ hy)) hO
 have ht : ∃ nB b,gu m st.2.1 st.2.2.1 a.1 a.2.1 nB=some b∧
     bU b.1=true∧b3 b.2=true∧
     aeval (eo b.1 b.2) (d4 st.1)=0∧
     (∀ pq∈st.2.1,¬∃ x:en b.1,x^pq.1=(pq.2:en b.1)):=by
   set e:=m.unpair.1;set j:=m.unpair.2.unpair.1;set xc:=m.unpair.2.unpair.2
   set pe:=dV e
   by_cases h6:(!(cy pe (st.2.1.map Prod.fst))&&Nat.ble j st.2.2.1.length)=true
   · cases hdec:decode (α := b2) xc with
     | none=>
         exact⟨0,(a.1,a.2.1),by unfold gu;dsimp only;rw[if_pos h6,hdec];rfl,hF,hf,hB,hm⟩
     | some x₀=>
         by_cases hI:b3 x₀=true
         · have hs:pe∉st.2.1.map Prod.fst:=by
             simp only[and_eq_true,not_eq_true',← Bool.not_eq_true,cz] at h6;exact h6.1
           have hT:b3 (gh (st.2.2.1.drop j) x₀)=true:=h3 _ (fun ce H8=>h4 ce (List.mem_of_mem_drop H8)) hI
           have hβv:b3 (ca a.1 a.2.1 (gh (st.2.2.1.drop j) x₀))=true:=(eF (cs:=st.1) Hb hf hB hT).1
           obtain⟨hg,w₀,H6,_⟩:=fA hF hP hm (dW e) hs hβv
           obtain⟨nB,H4⟩:=gm (p:=fun t=>(gr a.1 a.2.1 st.2.1 pe (ca a.1 a.2.1 (gh (st.2.2.1.drop j) x₀)) t).isSome)
             ⟨encode w₀,by unfold gr;rw[encodek];dsimp only[Option.bind];rw[if_pos H6];rfl⟩
           obtain⟨b,hb⟩:=isSome_iff_exists.mp ((gk _ nB).mp H4).1
           refine⟨nB,b,by unfold gu;dsimp only;rw[if_pos h6,hdec];dsimp only;rw[if_pos hI,if_pos H4];exact hb,?_⟩
           unfold gr at hb;rw[bind_eq_some_iff] at hb
           obtain⟨sw,_,hb⟩:=hb
           split_ifs at hb with Hc
           simp only[Option.some.injEq] at hb;subst hb
           obtain⟨hG,h7,hk,_,_,hn⟩:=fu hP 1 hg Hc
           obtain⟨h9,hH,_⟩:=gF ((el sw.1).mp hG).1 hf h7 hB hk
           exact⟨hG,h9,hH,hn⟩
         · exact⟨0,(a.1,a.2.1),by unfold gu;dsimp only;rw[if_pos h6,hdec];dsimp only;rw[if_neg hI];rfl,hF,hf,hB,hm⟩
   · exact⟨0,(a.1,a.2.1),by unfold gu;dsimp only;rw[if_neg h6];rfl,hF,hf,hB,hm⟩
 obtain⟨nB,b,hb,hG,h9,hH,hn⟩:=ht
 have hq : ∃ nC S',gx m b.1 st.2.1 nC=some S'∧
     (∀ pq∈st.2.1,pq∈S')∧
     (∀ pq∈S',pq.1.Prime∧
       let _:Fact (Irreducible (d4 b.1)):=⟨((el b.1).mp hG).2⟩
       ¬∃ x:en b.1,x^pq.1=(pq.2:en b.1)):=by
   set e:=m.unpair.1;set s:=m.unpair.2;set pe:=dV e
   have _:Fact (Irreducible (d4 b.1)):=⟨((el b.1).mp hG).2⟩
   by_cases h6:(gw e s && !(cy pe (st.2.1.map Prod.fst)))=true
   · have:CharZero (en b.1):=charZero_of_injective_algebraMap (_g ℚ (en b.1)).injective
     have _:_V ℚ (en b.1):=(powerBasis ((el b.1).mp hG).2.ne_zero).finite
     obtain⟨q,Ha,hi⟩:=bq (en b.1) (dW e)
     obtain⟨nw,H1⟩:=(eJ hG (dW e) q).mpr hi
     obtain⟨nC,H7⟩:=gm (p:=fun t=>(gv b.1 st.2.1 pe t).isSome)
       ⟨encode (q,nw),
         by unfold gv;rw[encodek];dsimp only[Option.bind];rw[(dQ q).mpr Ha,H1];rfl⟩
     obtain⟨S',hS'⟩:=isSome_iff_exists.mp ((gk _ nC).mp H7).1
     refine⟨nC,S',by unfold gx;dsimp only;rw[if_pos h6,if_pos H7];exact hS',?_⟩
     unfold gv at hS';rw[bind_eq_some_iff] at hS'
     obtain⟨⟨q',nw'⟩,_,hS'⟩:=hS'
     split_ifs at hS' with hok
     simp only[Option.some.injEq] at hS';subst hS';simp only[and_eq_true] at hok;refine⟨fun pq hp=>mem_cons_of_mem _ hp,fun pq hp => ?_⟩
     rcases List.mem_cons.mp hp with rfl | hold
     · exact⟨dW e,(eJ hG (dW e) q').mp ⟨nw',hok.2⟩⟩
     · exact⟨hP pq hold,hn pq hold⟩
   · exact⟨0,st.2.1,by simp[gx,e,s,pe,h6],fun _ h=>h,fun pq hp=>⟨hP pq hp,hn pq hp⟩⟩
 obtain⟨nC,S',hc,hv,hS'⟩:=hq
 refine⟨(nA,nB,nC),(b.1,S',st.2.2.1++[(b.1,b.2)],a.2.2),?_,?_,?_,hv,b.2,h9,rfl,hH⟩
 · simp[gy,ha,hb,hc]
 · refine⟨hG,hS',fun ce H8 => ?_⟩
   rcases List.mem_append.mp H8 with hl | hr
   · exact h4 ce hl
   · rw[List.mem_singleton.mp hr];exact h9
 · simp
private noncomputable def gJ :
  ∀ m:ℕ,{ p:List (ℕ×ℕ×ℕ) × gf //
   p.1.length=m∧p.2.2.2.1.length=m∧
   gz p.1=some p.2∧
   gG p.2 }
 | 0=>⟨([],gg),rfl,rfl,rfl,fS,
   fun _ h=>by simp[gg] at h,fun _ h=>by simp[gg] at h⟩
 | m+1=>
   let prev:=gJ m
   let hex:=gI m prev.1.2 prev.2.2.2.2 prev.2.2.1
   let w:=Classical.choose hex
   let hws:=Classical.choose_spec hex
   let st':=Classical.choose hws
   let hs:=Classical.choose_spec hws
   ⟨(prev.1.1++[w],st'),by simp[prev.2.1],
    by obtain⟨_,_,hhi,_⟩:=hs.2.2.2.2;rw[hhi,length_append,List.length_singleton,prev.2.2.1],
    by
     unfold gz;rw[foldl_append,foldl_cons,foldl_nil];change (gz prev.1.1).bind _=some st'
     rw[prev.2.2.2.1];dsimp only[Option.bind];rw[prev.2.2.1,hs.1],
    hs.2.1⟩
private lemma gM : ∀(tr:List (ℕ×ℕ×ℕ)) (st:gf), gz tr=some st→ st=(gJ tr.length).1.2:=by
 intro tr;induction tr using List.reverseRecOn with
 | nil=>intro st h;exact (Option.some.inj h).symm
 | append_singleton tr w ih=>
   intro st h
   unfold gz at h;rw[foldl_append,foldl_cons,foldl_nil,bind_eq_some_iff] at h
   obtain⟨h5,h0,h3⟩:=h
   have h4:=ih h5 h0
   subst h4
   set sp:=gJ
   rw[(sp tr.length).2.2.1] at h3
   have h2 : ∃ wc,gy tr.length (sp tr.length).1.2 wc=some (sp (tr.length+1)).1.2:=by
    have h1:=(sp (tr.length+1)).2.2.2.1
    dsimp only[sp,gJ] at h1 ⊢
    let h7:=gI tr.length (sp tr.length).1.2
     (sp tr.length).2.2.2.2 (sp tr.length).2.2.1
    exact⟨Classical.choose h7,(Classical.choose_spec (Classical.choose_spec h7)).1⟩
   obtain⟨wc,h6⟩:=h2
   rw[length_append,List.length_singleton];exact (gH tr.length (sp tr.length).1.2 h3 h6).2
private def gN:ℕ → Language.ring.Term (Empty ⊕ Fin 2)
 | 0 => .func .one Fin.elim0
 | n+1 => .func .mul ![.var  (.inr 1),gN n]
private def gO(p:ℕ):Language.ring.Sentence:=Language.BoundedFormula.all (Language.BoundedFormula.ex ((gN p).bdEqual  (.var  (.inr 0))))
private def gP(p:ℕ):List ℕ:=(List.range p).foldr (fun _ acc=>5::0::1::acc) [2]
private lemma gQ(p:ℕ) : formulaCode (gO p)=[9,8,9,8,7]++gP p++[0,0,6,6]:=by
 have h0 : ∀ n,termCode (gN n)=gP n:=by
  intro n;induction n with
  | zero=>rfl
  | succ n ih=>
   have hr : ∀ k,(List.range (k+1)).foldr (fun _ acc=>5::0::1::acc) [2]=
     5::0::1::(List.range k).foldr (fun _ acc=>5::0::1::acc) [2]:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ihk=>
      clear ihk
      have hg : ∀(r:ℕ) (bs:List ℕ),(List.range r).foldr (fun _ acc=>5::0::1::acc) (5::0::1::bs)=
        5::0::1::(List.range r).foldr (fun _ acc=>5::0::1::acc) bs:=by
       intro r;induction r with
       | zero=>intro _;rfl
       | succ m ihm=>intro bs;rw[range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil,List.foldr_append,List.foldr_cons,List.foldr_nil,ihm]
      rw[range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil];exact hg (k+1) [2]
   unfold gP at ih ⊢;rw[hr];simp[gN,termCode,ih]
 unfold gO;rw[formulaCode,f6];simp[Language.Term.bdEqual,formulaCode,termCode,h0]
private lemma gR(K:Type)[Field K] (p:ℕ) : (let _:Language.ring.Structure K:=(FirstOrder.Ring.compatibleRingOfRing K).toStructure;
   (gO p).Realize K) ↔ ∀ a:K,∃ x:K,x^p=a:=by
 let _:Language.ring.Structure K:=(FirstOrder.Ring.compatibleRingOfRing K).toStructure
 have h2 : ∀(n:ℕ) (v:Fin 2 → K),(gN n).realize (Sum.elim Empty.elim v)=(v 1)^n:=by
  intro n v;induction n with
  | zero=>simp[gN];rfl
  | succ n ih=>
    change v 1*(gN n).realize (Sum.elim Empty.elim v)=(v 1)^(n+1)
    rw[ih,pow_succ']
 have h3:(default:Empty → K)=Empty.elim:=funext fun e=>e.elim
 simp only[gO,Language.Sentence.Realize,Language.Formula.Realize,h3,Language.BoundedFormula.realize_all,Language.BoundedFormula.realize_ex,
  Language.BoundedFormula.realize_bdEqual,h2]
 refine forall_congr' fun a=>exists_congr fun x => ?_
 have h1:(Fin.snoc (Fin.snoc (default:Fin 0 → K) a) x:Fin 2 → K) 1=x:=by simp[Fin.snoc]
 have h0:(Fin.snoc (Fin.snoc (default:Fin 0 → K) a) x:Fin 2 → K) 0=a:=rfl
 change x^p=(Fin.snoc (Fin.snoc (default:Fin 0 → K) a) x:Fin 2 → K) 0↔x^p=a;rw[h0]
private lemma gT : ∃(K:Type) (field:Field K),
    let _:=field
    ∃(algebra:Algebra ℚ K),
      let _:=algebra
      Algebra.IsAlgebraic ℚ K∧ ComputablePred (trueSentenceCodes K (fun hF=>hF.IsExistential))∧
        ¬ ComputablePred (trueSentenceCodes K (fun _=>True)):=by
 let sp:=gJ
 let st:ℕ → gf:=fun m=>(sp m).1.2
 let g5:ℕ→ℕ×ℕ×ℕ:=fun m=>Classical.choose (gI m (st m) (sp m).2.2.2.2 (sp m).2.2.1)
 have H3 : ∀ m,gy
    m (st m) (g5 m)=some (st (m+1)):=fun m=>
  (Classical.choose_spec (Classical.choose_spec (gI m (st m) (sp m).2.2.2.2 (sp m).2.2.1))).1
 have HJ : ∀ m,gG (st m):=fun m=>(sp m).2.2.2.2
 have G1 : ∀ m,bU (st m).1=true:=fun m=>(HJ m).1
 have hd : ∀ m,1≤(st m).1.length:=fun m=>((el _).mp (G1 m)).1
 have Hl : ∀ m,Fact (Irreducible (d4 (st m).1)):=fun m=>⟨((el _).mp (G1 m)).2⟩
 have H1 : ∀ m,(st m).2.2.1.length=m:=fun m=>(sp m).2.2.1
 have ho : ∀ m,∃ emb:b2,b3 emb=true∧
    (st (m+1)).2.2.1=(st m).2.2.1++[((st (m+1)).1,emb)]∧
    aeval (eo (st (m+1)).1 emb) (d4 (st m).1)=0∧
    (∀ pq∈(st m).2.1,pq∈(st (m+1)).2.1):=fun m=>by
  have hs:=Classical.choose_spec (Classical.choose_spec (gI m (st m)
    (sp m).2.2.2.2 (sp m).2.2.1))
  obtain⟨emb,hv,Gh,Gi⟩:=hs.2.2.2.2
  exact⟨emb,hv,Gh,Gi,hs.2.2.2.1⟩
 let He:ℕ → b2:=fun m=>Classical.choose (ho m)
 have hi:=fun m=>Classical.choose_spec (ho m)
 let hJ : ∀ m,en (st m).1 →+* en (st (m+1)).1:=fun m=>eE (hi m).2.2.1
 have hN : ∀{j m},j ≤ m → ∀ pq∈(st j).2.1,pq∈(st m).2.1:=by
  intro j m h;induction h with
  | refl=>exact fun _ hp=>hp
  | @step r _ ih=>exact fun pq hp=>(hi r).2.2.2 pq (ih pq hp)
 let Ω := _O ℚ
 have hB : ∀(m:ℕ) (ι : en (st m).1 →+* Ω),∃ ι':en (st (m+1)).1 →+* Ω,∀ x,ι' (hJ m x) = ι x:=by
  intro m ι
  have _:=Hl m;have _:=Hl (m+1)
  let _:Algebra (en (st m).1) Ω := ι.toAlgebra
  let _:Algebra (en (st m).1) (en (st (m+1)).1):=(hJ m).toAlgebra
  have _:_V ℚ (en (st (m+1)).1):=(powerBasis ((el _).mp (G1 (m+1))).2.ne_zero).finite
  have _:IsScalarTower ℚ (en (st m).1) (en (st (m+1)).1):=
    IsScalarTower.of_algebraMap_eq fun q=>by
      change _g ℚ _ q=hJ m (_g ℚ _ q)
      simp[hJ,eE]
  have _:_V (en (st m).1) (en (st (m+1)).1):=Module.Finite.of_restrictScalars_finite ℚ _ _
  let φ : en (st (m+1)).1 →ₐ[en (st m).1] Ω := IsAlgClosed.lift
  exact⟨φ.toRingHom,φ.commutes⟩
 let hP : ∀ m,en (st m).1 →+* Ω :=
  Nat.rec (lift (_g ℚ Ω) 0 (by change eval₂ _ 0 (d4 [0])=0;rw[fR,eval₂_X]))
    (fun m ι => Classical.choose (hB m ι))
 have h5 : ∀ m x,hP (m+1) (hJ m x)=hP m x:=fun m=>Classical.choose_spec (hB m (hP m))
 have hA : ∀ j m,j ≤ m→
    ∃ φ : en (st j).1 →+* en (st m).1,(∀ x,hP m (φ x)=hP j x)∧
      (∀{x₀:b2},b3 x₀=true→b3 (gh ((st m).2.2.1.drop j) x₀)=true∧
        eo (st m).1 (gh ((st m).2.2.1.drop j) x₀) = φ (eo (st j).1 x₀)):=by
  intro j m h;induction h with
  | refl=>
      refine⟨RingHom.id _,fun _=>rfl,fun {x₀} hx=>⟨?_,?_⟩⟩
      · simp[gh,List.drop_eq_nil_of_le (H1 j).le,hx]
      · simp[gh,List.drop_eq_nil_of_le (H1 j).le]
  | @step r G8 ih=>
      obtain⟨φ,hφe,hφc⟩:=ih
      refine⟨(hJ r).comp φ,fun x=>(h5 r _).trans (hφe x),fun {x₀} hx => ?_⟩
      obtain⟨hv,gU⟩:=hφc hx
      have H0:(st (r+1)).2.2.1.drop j=
          (st r).2.2.1.drop j++[((st (r+1)).1,He r)]:=by
        rw[(hi r).2.1,List.drop_append_of_le_length (by rw[H1];exact G8)]
      unfold gh at gU ⊢;rw[H0,foldl_append,foldl_cons,foldl_nil]
      have hp:=eF (hd (r+1)) (hi r).1 (hi r).2.2.1 hv
      exact⟨hp.1,hp.2.2.trans (congr_arg (hJ r) gU)⟩
 let hK : ∀ j m,j ≤ m→(en (st j).1 →+* en (st m).1):=fun j m h=>Classical.choose (hA j m h)
 have hg : ∀ j m (h:j ≤ m) x,hP m (hK j m h x)=hP j x:=fun j m h=>(Classical.choose_spec (hA j m h)).1
 have h4 : ∀ j m (h:j ≤ m) {x₀:b2},b3 x₀=true→
    b3 (gh ((st m).2.2.1.drop j) x₀)=true∧
      eo (st m).1 (gh ((st m).2.2.1.drop j) x₀)=hK j m h (eo (st j).1 x₀):=
  fun j m h=>(Classical.choose_spec (hA j m h)).2
 let Ksub:Subfield Ω :=
  { carrier:={z | ∃ m x,hP m x=z}
    mul_mem':=by
      rintro _ _ ⟨m₁,x₁,rfl⟩ ⟨m₂,x₂,rfl⟩
      refine⟨max m₁ m₂,hK m₁ (max m₁ m₂) (le_max_left m₁ m₂) x₁*hK m₂ (max m₁ m₂) (le_max_right m₁ m₂) x₂,?_⟩
      rw[map_mul,hg m₁ _ (le_max_left m₁ m₂),hg m₂ _ (le_max_right m₁ m₂)]
    one_mem':=⟨0,1,map_one _⟩
    add_mem':=by
      rintro _ _ ⟨m₁,x₁,rfl⟩ ⟨m₂,x₂,rfl⟩
      refine⟨max m₁ m₂,hK m₁ (max m₁ m₂) (le_max_left m₁ m₂) x₁+hK m₂ (max m₁ m₂) (le_max_right m₁ m₂) x₂,?_⟩
      rw[map_add,hg m₁ _ (le_max_left m₁ m₂),hg m₂ _ (le_max_right m₁ m₂)]
    zero_mem':=⟨0,0,map_zero _⟩
    neg_mem':=by rintro _ ⟨m,x,rfl⟩;exact⟨m,-x,map_neg _ _⟩
    inv_mem':=by
      rintro _ ⟨m,x,rfl⟩;have _:=Hl m;exact⟨m,x⁻¹,map_inv₀ _ _⟩ }
 let Hw : ∀ m,en (st m).1 →+* Ksub:=fun m=>
  { toFun:=fun x=>⟨hP m x,m,x,rfl⟩
    map_one':=_s (map_one _)
    map_mul':=fun a b=>_s (map_mul _ a b)
    map_zero':=_s (map_zero _)
    map_add':=fun a b=>_s (map_add _ a b) }
 have h8 : ∀ m x,Hw (m+1) (hJ m x)=Hw m x:=fun m x=>_s (h5 m x)
 have h7 : ∀ j m (h:j ≤ m) x,Hw m (hK j m h x)=Hw j x:=fun j m h x=>_s (hg j m h x)
 have hu : ∀ m,∀ pq∈(st m).2.1,¬∃ z:Ksub,z^pq.1=(pq.2:Ksub):=by
  rintro m pq gZ ⟨⟨_,⟨n,x,rfl⟩⟩,hz⟩
  let M:=max m n
  have _:Fact (Irreducible (d4 (st M).1)):=Hl M
  refine ((HJ M).2.1 pq (hN (le_max_left m n) pq gZ)).2
    ⟨hK n M (le_max_right m n) x,?_⟩
  apply (hP M).injective
  rw[map_pow,hg n M (le_max_right m n),map_natCast];exact congr_arg Subtype.val hz
 have hR:Algebra.IsAlgebraic ℚ Ksub:=⟨fun z=>by
  obtain⟨p,Gf,HW⟩:=(AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z.1
  refine⟨p,Gf,_s ?_⟩
  simpa [aeval_def,eval₂_eq_sum_range] using HW⟩
 have hI : ∀ code:List ℕ,trueSentenceCodes Ksub (fun s=>s.IsExistential) code↔
      (st (encode code+1)).2.2.2=true:=by
  intro code
  set m:=encode code
  have hs:=H3 m
  unfold gy at hs;rw[bind_eq_some_iff] at hs;obtain⟨a,ha,hs⟩:=hs;rw[bind_eq_some_iff] at hs;obtain⟨b,hb,hs⟩:=hs
  rw[Option.map_eq_some_iff] at hs;obtain⟨S',_,hO⟩:=hs
  have H2:(st (m+1)).2.2.2=a.2.2:=by rw[← hO]
  rw[H2]
  have Hx:=f7 code
  unfold gq at ha;rw[show decode (α := List ℕ) m=some code from encodek code,] at ha;dsimp only[Option.bind] at ha
  cases HQ:fO code with
  | none=>
      rw[HQ] at ha;dsimp only at ha;split_ifs at ha;simp only[Option.some.injEq] at ha;rw[← ha];simp only[Bool.false_eq_true,iff_false]
      rintro⟨s,g4,gp,_⟩
      obtain⟨k,d,Ge⟩:=Hx.2 s gp g4
      rw[HQ] at Ge;cases Ge
  | some kd=>
      rcases kd with ⟨k,dnf⟩
      rw[HQ] at ha;dsimp only at ha
      obtain⟨HY,s₀,HC,Hy,H7⟩:=Hx.1 k dnf HQ
      have hG:trueSentenceCodes Ksub (fun s=>s.IsExistential) code↔
          ∃ xs:Fin k → Ksub,f0 (Hw 0) xs dnf:=by
        rw[← H7 Ksub (Hw 0)];exact⟨fun ⟨s,g4,_,hr⟩=>(fF (g4.trans Hy.symm))▸hr,fun hr=>⟨s₀,Hy,HC,hr⟩⟩
      rw[hG]
      have hE:=fun cl (g3:cl∈dnf)=>
        ga (hd m) k
          (by simp only[fX,e3] at HY;exact HY cl g3)
      by_cases HZ:dnf.length=0
      · rw[show Nat.beq dnf.length 0=true from beq_eq.mpr HZ,if_pos rfl] at ha
        split_ifs at ha;simp only[Option.some.injEq] at ha;rw[← ha]
        simp[List.eq_nil_of_length_eq_zero HZ,f0]
      · rw[show Nat.beq dnf.length 0=false from eq_false_iff.mpr fun h=>HZ (beq_eq.mp h)] at ha
        simp only[Bool.false_eq_true,↓reduceIte] at ha
        split_ifs at ha with hl
        unfold gn at ha
        have Ga : ∀ pq∈(st m).2.1,pq.1.Prime:=fun pq hp=>((HJ m).2.1 pq hp).1
        by_cases Gd:Nat.beq ((g5 m).1 % 2) 0=true
        · rw[if_pos Gd,bind_eq_some_iff] at ha
          obtain⟨⟨Gg,sw⟩,_,ha⟩:=ha
          rw[bind_eq_some_iff] at ha
          obtain⟨cl,g3,ha⟩:=ha
          dsimp only at ha
          split_ifs at ha with hsw
          simp only[Option.some.injEq] at ha
          have Hh:a=(sw.1,sw.2.1,true):=ha.symm
          rw[Hh];simp only[iff_true]
          have hQ:cl∈dnf:=List.mem_of_getElem? g3
          obtain⟨HG,hZ,HR,hαlen,Ht,_⟩:=fu Ga (f9 (st m).1 k cl).1 (hE cl hQ).1 hsw
          have Hd : ∃ φ : en sw.1 →+* en (st (m+1)).1,∀ x,φ (eE HR x)=hJ m x:=by
            rw[Hh] at hb
            have HN:b.1=(st (m+1)).1∧b.2=He m:=by
              have Gh:(st (m+1)).2.2.1=(st m).2.2.1++[(b.1,b.2)]:=by rw[← hO]
              rw[(hi m).2.1] at Gh
              have hp:=List.singleton_injective (List.append_cancel_left Gh)
              exact⟨(Prod.mk.inj hp).1.symm,(Prod.mk.inj hp).2.symm⟩
            have Hi:b=(sw.1,sw.2.1)→
               ∃ φ : en sw.1 →+* en (st (m+1)).1,∀ x,φ (eE HR x)=hJ m x:=fun HS=>by
              rcases sw with ⟨sw1,sw2,swr⟩
              have h1:sw1=(st (m+1)).1:=(congr_arg Prod.fst HS).symm.trans HN.1
              have h2:sw2=He m:=(congr_arg Prod.snd HS).symm.trans HN.2
              subst h1;subst h2
              exact⟨RingHom.id _,fun x=>by
               simp only[RingHom.id_apply,hJ]⟩
            unfold gu at hb;dsimp only at hb
            by_cases Hu:(!(cy (dV m.unpair.1) ((st m).2.1.map Prod.fst))&& Nat.ble m.unpair.2.unpair.1 (st m).2.2.1.length)=true
            · rw[if_pos Hu] at hb
              cases HD:decode (α := b2) m.unpair.2.unpair.2 with
              | none=>rw[HD] at hb;dsimp only at hb;split_ifs at hb;exact Hi (Option.some.inj hb).symm
              | some x₀=>
               rw[HD] at hb;dsimp only at hb
               by_cases HA:b3 x₀=true
               · rw[if_pos HA] at hb;split_ifs at hb
                 unfold gr at hb;rw[bind_eq_some_iff] at hb
                 obtain⟨gL,_,hb⟩:=hb;split_ifs at hb with hswB
                 have HS:=(Option.some.inj hb).symm
                 have H9:gL.1=(st (m+1)).1:=(congr_arg Prod.fst HS).symm.trans HN.1
                 have Hb:ca gL.1 gL.2.1 sw.2.1=He m:=(congr_arg Prod.snd HS).symm.trans HN.2
                 have gS:cA (fz sw.1 (dV m.unpair.1) (ca sw.1 sw.2.1 (gh ((st m).2.2.1.drop m.unpair.2.unpair.1) x₀)))=true:=by
                   have HL:=(fu Ga _ (hE cl hQ).1 hsw).2.2.2.2.2
                   have Gb : ∀(ch:List (List ℤ × b2)) (y:b2),(∀ ce∈ch,b3 ce.2=true) → b3 y=true→
                     b3 (gh ch y)=true:=by
                    intro ch;induction ch with
                    | nil=>exact fun _ _ h=>h
                    | cons ce ch ihc=>
                      intro y HV hy
                      have gY : ∀ f:List ℤ,1≤(b' ce.1 f ce.2).1:=by
                       intro f;induction f with
                       | nil=>simp[b',b4]
                       | cons _ f ihf=>
                        change 1≤1*(ce.2.1*(b' ce.1 f ce.2).1)
                        rw[one_mul];exact succ_le_iff.mpr (Nat.mul_pos (ble_eq.mp (HV ce (mem_cons_self ..))) ihf)
                      exact ihc _ (fun z hz=>HV z (mem_cons_of_mem _ hz))
                       (ble_eq.mpr (succ_le_iff.mpr (Nat.mul_pos (ble_eq.mp hy) (gY y.2))))
                   have Hv:dV m.unpair.1∉(st m).2.1.map Prod.fst:=
                    mt (cz _ _).mpr (eq_false_iff.mp ((not_eq_true' _).mp (and_eq_true_iff.mp Hu).1))
                   exact (fA HG Ga HL (dW _) Hv ((eF (cs:=(st m).1) ((el sw.1).mp HG).1 hZ HR
                     (Gb _ _ (fun ce hce=>(HJ m).2.2 ce (List.mem_of_mem_drop hce)) ‹_›)).1)).1
                 rcases gL with ⟨swB1,swB2,swBr⟩
                 obtain⟨HT,hW,Hz,_⟩:=fu Ga 1 gS hswB
                 dsimp only at H9 Hb HT hW Hz;subst H9
                 obtain⟨_,Hk,Hf⟩:=gF
                   ((el (st (m+1)).1).mp HT).1 hZ hW HR Hz
                 refine⟨eE Hz,fun x=>(Hf x).symm.trans ?_⟩
                 dsimp only[hJ];refine RingHom.congr_fun ?_ x
                 apply AdjoinRoot.ringHom_ext
                 · ext q;simp[eE]
                 · exact (lift_root Hk).trans
                    ((congr_arg (eo (st (m+1)).1) Hb).trans (lift_root (hi m).2.2.1).symm)
               · rw[if_neg HA] at hb;split_ifs at hb;exact Hi (Option.some.inj hb).symm
            · rw[if_neg Hu] at hb;split_ifs at hb;exact Hi (Option.some.inj hb).symm
          obtain⟨φB,hφB⟩:=Hd
          let ι₁:en sw.1 →+* Ksub:=(Hw (m+1)).comp φB
          have hι_eq : ι₁.comp (eE HR)=Hw m:=_h fun x=>(congr_arg (Hw (m+1)) (hφB x)).trans (h8 m x)
          obtain⟨xs,g0⟩:=((hE cl hQ).2 Ksub (Hw m) (Hw 0)).mp
            ⟨fun i => ι₁ (eo sw.1 (sw.2.2.1[i.val]'(by rw[hαlen];exact i.isLt))),fun f hf=>by
              rw[← hι_eq]
              have hh:MvPolynomial.eval₂ (ι₁.comp (eE HR))
                 (fun i => ι₁ (eo sw.1 (sw.2.2.1[i.val]'(by rw[hαlen];exact i.isLt)))) (eZ (st m).1 _ f)=
                 ι₁ (MvPolynomial.eval₂ (eE HR)
                   (fun i=>eo sw.1 (sw.2.2.1[i.val]'(by rw[hαlen];exact i.isLt))) (eZ (st m).1 _ f)):=by
               rw[eval₂_eq',eval₂_eq',map_sum];refine sum_congr rfl fun d _ => ?_
               rw[map_mul,comp_apply];congr 1;simp only[map_prod,map_pow]
              rw[hh,Ht f hf,map_zero]⟩
          exact⟨xs,cl,hQ,g0⟩
        · rw[if_neg Gd,bind_eq_some_iff] at ha
          obtain⟨g9,_,ha⟩:=ha
          split_ifs at ha with G2
          simp only[Option.some.injEq] at ha;rw[← ha];simp only[Bool.false_eq_true,iff_false];simp only[and_eq_true,beq_eq,e3] at G2
          rintro⟨xs,cl,g3,g0⟩
          obtain⟨Gg,Ho,rfl⟩:=List.getElem_of_mem g3
          have Ha:Gg < g9.length:=by omega
          have HH:(dnf[Gg],g9[Gg])∈List.zip dnf g9:=by
            rw[List.mem_iff_getElem];exact⟨Gg,by simp[Ho,Ha],by simp⟩
          have G4:=G2.2 _ HH
          obtain⟨ys,gW⟩:=((hE dnf[Gg] g3).2 Ksub (Hw m) (Hw 0)).mpr ⟨xs,g0⟩
          exact fy (G1 m) (st m).2.1 _ (hE dnf[Gg] g3).1 G4 Ksub (Hw m)
            (hu m) ⟨ys,gW⟩
 have hk:ComputablePred (trueSentenceCodes Ksub (fun s=>s.IsExistential)):=by
  let HK:=gD
  let h9:List ℕ×ℕ → Option Bool:=fun p=>
    (decode (α := List (ℕ×ℕ×ℕ)) p.2).bind fun tr=>
      if Nat.beq tr.length (encode p.1+1) then
        (gz tr).map
          fun s=>s.2.2.2
      else none
  have HO:Primrec h9:=
    Primrec.option_bind ((_W (α := List (ℕ×ℕ×ℕ))).comp _2)
      (gb (c3.comp (_E.comp _2) (_P.comp (_U.comp _A))) (_o (HK.comp _2) (_2.comp _6).to₂) (_k none)).to₂
  have H4:Partrec (fun code:List ℕ=>
      Part.some (st (encode code+1)).2.2.2):=by
    refine (Partrec.rfindOpt HO.to₂.to_comp).of_eq fun code => ?_
    apply Part.ext;intro v
    rw[Nat.rfindOpt,Part.mem_bind_iff,Part.mem_some_iff]
    constructor
    · rintro⟨n,_,hn⟩
      rw[Part.mem_coe,Option.mem_def] at hn;dsimp only[h9] at hn;rw[bind_eq_some_iff] at hn;obtain⟨tr,_,hn⟩:=hn
      split_ifs at hn with htl
      rw[Option.map_eq_some_iff] at hn;obtain⟨s,hs,rfl⟩:=hn
      have gU:=gM tr s hs
      rw[gU,Nat.eq_of_beq_eq_true htl]
    · rintro rfl
      let gV:=(sp (encode code+1)).1.1
      have G2:h9 (code,encode gV)=
          some (st (encode code+1)).2.2.2:=by
        simp[h9,(sp (encode code+1)).2.1,(sp (encode code+1)).2.2.2.1,gV,st]
      classical
      have Gc : ∃ n,(h9 (code,n)).isSome=true:=⟨encode gV,by simp[G2]⟩
      obtain⟨b,hb⟩:=isSome_iff_exists.mp (Nat.find_spec Gc)
      refine⟨Nat.find Gc,Nat.mem_rfind.mpr ⟨by rw[Part.mem_coe,Option.mem_def,Nat.find_spec Gc],
        fun {j} hj=>by rw[Part.mem_coe,Option.mem_def,eq_false_iff.mpr (Nat.find_min Gc hj)]⟩,?_⟩
      have HS:b=(st (encode code+1)).2.2.2:=by
        dsimp only[h9] at hb;rw[bind_eq_some_iff] at hb;obtain⟨tr,_,hb⟩:=hb
        split_ifs at hb with htl
        rw[Option.map_eq_some_iff] at hb;obtain⟨s,hs,rfl⟩:=hb;rw[gM tr s hs,Nat.eq_of_beq_eq_true htl]
      rw[Part.mem_coe,Option.mem_def,← HS];exact hb
  exact ComputablePred.computable_iff.mpr
    ⟨fun code=>(st (encode code+1)).2.2.2,H4,Set.ext fun c=>hI c⟩
 have hw : ∀ e:ℕ,((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom ↔ ∃ s,gw e s=true:=by
  intro e;unfold gw
  simp only[Part.dom_iff_mem,isSome_iff_exists,← Option.mem_def,Nat.Partrec.Code.evaln_complete]
  exact⟨fun ⟨x,s,h⟩=>⟨s,x,h⟩,fun ⟨s,x,h⟩=>⟨x,s,h⟩⟩
 have hC : ∀ e:ℕ,(∀ z:Ksub,∃ x:Ksub,x^dV e=z)↔
      ¬((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom:=by
  intro e
  set pe:=dV e
  constructor
  · intro Hp HP
    obtain⟨s,hs⟩:=(hw e).mp HP
    let m:=Nat.pair e s
    have gX:m.unpair=(e,s):=Nat.unpair_pair e s
    have H5:=H3 m
    unfold gy at H5;rw[bind_eq_some_iff] at H5;obtain⟨a,_,H5⟩:=H5;rw[bind_eq_some_iff] at H5;obtain⟨b,_,H5⟩:=H5
    rw[Option.map_eq_some_iff] at H5;obtain⟨S',hc,hO⟩:=H5
    have hT:(st (m+1)).2.1=S':=by rw[← hO]
    have Hr:pe∈(st (m+1)).2.1.map Prod.fst:=by
      by_cases g1:pe∈(st m).2.1.map Prod.fst
      · obtain⟨pq,gZ,Hs⟩:=List.mem_map.mp g1
        exact Hs▸List.mem_map_of_mem (hN (Nat.le_succ m) pq gZ)
      · rw[hT];unfold gx at hc
        have g8:cy pe ((st m).2.1.map Prod.fst)=false:=eq_false_iff.mpr fun h=>g1 ((cz _ _).mp h)
        simp only[gX,show dV e=pe from rfl,hs,g8,Bool.not_false,Bool.and_self,↓reduceIte] at hc
        split_ifs at hc
        unfold gv at hc;rw[bind_eq_some_iff] at hc
        obtain⟨qw,_,hc⟩:=hc;split_ifs at hc
        simp only[Option.some.injEq] at hc;rw[← hc];simp
    obtain⟨⟨p',q⟩,gZ,Hs⟩:=List.mem_map.mp Hr
    dsimp only at Hs;subst Hs;exact hu (m+1) (pe,q) gZ (Hp (q:Ksub))
  · intro Hc
    have Hj : ∀ s,gw e s=false:=fun s=>eq_false_iff.mpr fun hs=>Hc ((hw e).mpr ⟨s,hs⟩)
    have hS : ∀ n,pe∉(st n).2.1.map Prod.fst:=by
      intro n;induction n with
      | zero=>simp[st,sp,gJ,gg]
      | succ n ih=>
          have HX:=H3 n
          unfold gy at HX;rw[bind_eq_some_iff] at HX;obtain⟨a,_,HX⟩:=HX;rw[bind_eq_some_iff] at HX;obtain⟨b,_,HX⟩:=HX
          rw[Option.map_eq_some_iff] at HX;obtain⟨S',hc,hO⟩:=HX
          have hT:(st (n+1)).2.1=S':=by rw[← hO]
          rw[hT];unfold gx at hc;dsimp only at hc
          by_cases hY:(gw n.unpair.1 n.unpair.2 && !(cy (dV n.unpair.1) ((st n).2.1.map Prod.fst)))=true
          · rw[if_pos hY] at hc;split_ifs at hc
            unfold gv at hc;rw[bind_eq_some_iff] at hc
            obtain⟨qw,_,hc⟩:=hc;split_ifs at hc
            simp only[Option.some.injEq] at hc;rw[← hc];simp only[List.map_cons,List.mem_cons,not_or];refine⟨fun hU => ?_,ih⟩
            have hX:e=n.unpair.1:=dX.injective hU
            simp only[and_eq_true,← hX,Hj] at hY;exact Bool.false_ne_true hY.1
          · rw[if_neg hY] at hc;split_ifs at hc;simp only[Option.some.injEq] at hc;rwa[← hc]
    rintro⟨_,j,z₀,rfl⟩
    obtain⟨x₀,G0,_,gK⟩:=eC (hd j) z₀
    let m:=Nat.pair e (Nat.pair j (encode x₀))
    have Hm:m.unpair=(e,Nat.pair j (encode x₀)):=Nat.unpair_pair ..
    have HB:m.unpair.2.unpair=(j,encode x₀):=by
      rw[Hm,Nat.unpair_pair]
    have G8:j ≤ m:=le_trans (Nat.left_le_pair ..) (Nat.right_le_pair ..)
    have G9:=H3 m
    unfold gy at G9;rw[bind_eq_some_iff] at G9;obtain⟨a,ha,G9⟩:=G9;rw[bind_eq_some_iff] at G9;obtain⟨b,hb,G9⟩:=G9
    rw[Option.map_eq_some_iff] at G9;obtain⟨S',_,hO⟩:=G9
    have Ga : ∀ pq∈(st m).2.1,pq.1.Prime:=fun pq hp=>((HJ m).2.1 pq hp).1
    have hL:bU a.1=true∧b3 a.2.1=true∧
        aeval (eo a.1 a.2.1) (d4 (st m).1)=0∧
        (∀ pq∈(st m).2.1,¬∃ x:en a.1,x^pq.1=(pq.2:en a.1)):=by
      have G5:=gE (hd m)
      unfold gq at ha
      cases hpe:(decode (α := List ℕ) m).bind fO with
      | none=>
          rw[hpe] at ha;dsimp only at ha;split_ifs at ha
          obtain rfl:=(Option.some.inj ha).symm
          exact⟨G1 m,G5.1,G5.2.2,fun pq hp=>((HJ m).2.1 pq hp).2⟩
      | some kd=>
          rcases kd with ⟨k,dnf⟩
          rw[hpe] at ha;dsimp only at ha
          split_ifs at ha with h0 hl
          · obtain rfl:=(Option.some.inj ha).symm
            exact⟨G1 m,G5.1,G5.2.2,fun pq hp=>((HJ m).2.1 pq hp).2⟩
          · unfold gn at ha
            split_ifs at ha with Gd
            · rw[bind_eq_some_iff] at ha;obtain⟨⟨Gg,sw⟩,_,ha⟩:=ha
              rw[bind_eq_some_iff] at ha;obtain⟨cl,g3,ha⟩:=ha;dsimp only at ha;split_ifs at ha with hsw
              obtain rfl:=(Option.some.inj ha).symm
              rw[bind_eq_some_iff] at hpe;obtain⟨code,_,HQ⟩:=hpe
              have HY:=((f7 code).1 k dnf HQ).1
              have g7:=(ga (hd m) k
               (by simp only[fX,e3] at HY
                   exact HY cl (List.mem_of_getElem? g3))).1
              obtain⟨h1,h2,h3,_,_,h6⟩:=fu Ga _ g7 hsw
              exact⟨h1,h2,h3,h6⟩
            · rw[bind_eq_some_iff] at ha;obtain⟨g9,_,ha⟩:=ha
              split_ifs at ha;obtain rfl:=(Option.some.inj ha).symm
              exact⟨G1 m,G5.1,G5.2.2,fun pq hp=>((HJ m).2.1 pq hp).2⟩
    obtain⟨HG,hZ,HR,HL⟩:=hL
    have HN:b.1=(st (m+1)).1∧b.2=He m:=by
      have Gh:(st (m+1)).2.2.1=(st m).2.2.1++[(b.1,b.2)]:=by rw[← hO]
      rw[(hi m).2.1] at Gh
      have hp:=List.singleton_injective (List.append_cancel_left Gh)
      exact⟨(Prod.mk.inj hp).1.symm,(Prod.mk.inj hp).2.symm⟩
    unfold gu at hb
    have g8:cy pe ((st m).2.1.map Prod.fst)=false:=eq_false_iff.mpr fun h=>hS m ((cz _ _).mp h)
    have HM:Nat.ble j (st m).2.2.1.length=true:=ble_eq.mpr (by rw[H1];exact G8)
    dsimp only at hb
    have G3:(!(cy (dV m.unpair.1) ((st m).2.1.map Prod.fst))&&
        Nat.ble m.unpair.2.unpair.1 (st m).2.2.1.length)=true:=by
      rw[congr_arg Prod.fst Hm,congr_arg Prod.fst HB,show dV e=pe from rfl,g8,HM];rfl
    have Hn:m.unpair.2.unpair.2=encode x₀:=congr_arg Prod.snd HB
    rw[if_pos G3,Hn,encodek] at hb;change (if b3 x₀=true then _ else _)=some b at hb
    rw[if_pos G0] at hb;split_ifs at hb;unfold gr at hb;rw[bind_eq_some_iff] at hb
    obtain⟨sw,_,hb⟩:=hb;split_ifs at hb with hsw
    rw[show dV m.unpair.1=pe from congr_arg dV (congr_arg Prod.fst Hm),show m.unpair.2.unpair.1=j from congr_arg Prod.fst HB] at hsw
    have HS:=(Option.some.inj hb).symm
    have HF:sw.1=(st (m+1)).1:=(congr_arg Prod.fst HS).symm.trans HN.1
    have HE:ca sw.1 sw.2.1 a.2.1=He m:=(congr_arg Prod.snd HS).symm.trans HN.2
    obtain⟨Gb,HU⟩:=h4 j m G8 G0
    have hV:=eF ((el a.1).mp HG).1 hZ HR Gb
    set β := ca a.1 a.2.1 (gh ((st m).2.2.1.drop j) x₀)
    have H6:=(fA HG Ga HL (dW e) (hS m) hV.1).1
    obtain⟨HT,hW,Hz,hαlen,Ht,_⟩:=fu Ga 1 H6 hsw
    have h0:=Ht _ (List.mem_singleton_self _)
    have g6:1 ≤ a.1.length:=((el a.1).mp HG).1
    have hM : ∀ n,cc (cm a.1 1 (ci a.1 1 0) n)=true∧
        eZ a.1 1 (cm a.1 1 (ci a.1 1 0) n)=MvPolynomial.X (0:Fin 1)^n:=by
      intro n;unfold cm;induction n with
      | zero=>
          simp only[List.range_zero,foldl_nil,pow_zero]
          exact⟨by simp[cg,cc,b5,b3],
            by rw[fg,es g6,map_one]⟩
      | succ n ihn=>
          rw[range_succ,foldl_append,foldl_cons,foldl_nil,pow_succ]
          have G6:cc (ci a.1 1 0)=true∧
              eZ a.1 1 (ci a.1 1 0)=MvPolynomial.X (0:Fin 1):=
            fh g6 1 (0:Fin 1)
          have hm:=fi g6 1 ihn.1 G6.1
          exact⟨hm.1,by rw[hm.2,ihn.2,G6.2]⟩
    rw[e9,(hM pe).2,fd,fg,← coe_eval₂Hom,map_add,map_pow,eval₂Hom_X',map_neg,eval₂Hom_C,add_neg_eq_zero] at h0;rw[hV.2.2,HU,gK] at h0
    rcases sw with ⟨sw1,sw2,sw3,sw4⟩
    dsimp only at HT hW Hz hαlen HF HE h0
    obtain⟨_,Hk,Hf⟩:=gF ((el sw1).mp HT).1 hZ hW HR Hz
    let r:en sw1:=eo sw1 (sw3[0]'(by omega))
    have G7:r^pe=eE Hz (eE HR (hK j m G8 z₀)):=h0
    subst HF
    have hD:eE Hz (eE HR (hK j m G8 z₀))=
        hJ m (hK j m G8 z₀):=by
      rw[← Hf]
      have Hq:eE Hk=hJ m:=by
        apply AdjoinRoot.ringHom_ext
        · ext q;simp[eE]
        · exact (lift_root Hk).trans
            ((congr_arg (eo (st (m+1)).1) HE).trans (lift_root (hi m).2.2.1).symm)
      exact DFunLike.congr_fun Hq _
    rw[hD] at G7;refine⟨Hw (m+1) r,?_⟩
    rw[← map_pow,G7,h8,h7 j m G8];rfl
 have hH : ¬ComputablePred (trueSentenceCodes Ksub (fun _=>True)):=by
  intro HD
  obtain⟨f,hf,HI⟩:=ComputablePred.computable_iff.mp HD
  have H8:Primrec gP:=
    Primrec.list_foldr (_G.comp _i) (_k [2])
      (_H.comp (_k 5) (_H.comp (_k 0) (_H.comp (_k 1) _D))).to₂
  have Hg:Primrec (fun e:ℕ=>formulaCode (gO (dV e))):=
    (_J.comp (_J.comp (_k [9,8,9,8,7]) (H8.comp dY)) (_k [0,0,6,6])).of_eq fun e=>(gQ _).symm
  have he : ∀ e:ℕ,trueSentenceCodes Ksub (fun _=>True) (formulaCode (gO (dV e)))↔
        ¬((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom:=fun e=>by
    rw[← hC e,← gR Ksub (dV e)];exact⟨fun ⟨s,g4,_,hr⟩=>(fF g4)▸hr,fun hr=>⟨gO (dV e),rfl,trivial,hr⟩⟩
  have hq:ComputablePred (fun c:Nat.Partrec.Code=>(c.eval 0).Dom):=
    ComputablePred.computable_iff.mpr
      ⟨fun c => !(f (formulaCode (gO (dV (encode c))))),_T.to_comp.comp (hf.comp (Hg.to_comp.comp Computable.encode)),Set.ext fun c=>by
          have h1:=he (encode c)
          rw[Denumerable.ofNat_encode,HI] at h1
          exact⟨fun hd=>(not_eq_true' _).mpr (eq_false_iff.mpr fun ht=>h1.mp ht hd),fun hn=>Classical.byContradiction fun g2=>
              Bool.false_ne_true (((not_eq_true' _).mp hn).symm.trans (h1.mpr g2))⟩⟩
  exact ComputablePred.halting_problem 0 hq
 exact⟨Ksub,inferInstance,inferInstance,hR,hk,hH⟩
theorem OMA.solution : type_of% @OMA.S_mo_386452.main := gT
